module

public import BipartiteProofs.CompletionCore
public import BipartiteProofs.CompletionSpectral

@[expose] public section

/-!
# Vertex completion, Section 5: the integral Gram factorization
-/

namespace Erdos558Completion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {C : V → V → ℤ} {s : V → ℤ} {Z : Finset V}
  {c r Q : ℤ}

lemma int_sq_ge (n : ℤ) : n ≤ n ^ 2 := by
  rcases le_or_gt n 0 with h | h <;> nlinarith

namespace Core

lemma dsym (h : Core C s Z c r Q) (i j : V) : defect c Q C i j = defect c Q C j i :=
  defect_symm c Q C h.sym i j

lemma coord (h : Core C s Z c r Q) (y : V → ℝ) (i : V) :
    (∑ j, (defect c Q C i j : ℝ) * y j) ^ 2 ≤
      (defect c Q C i i : ℝ) * ∑ l, y l * ∑ j, (defect c Q C l j : ℝ) * y j :=
  psd_coord (fun i j => (defect c Q C i j : ℝ)) (fun i j => by rw [h.dsym]) h.psd y i

/-- Cauchy-Schwarz against `e_i + σ e_j`. -/
lemma two (h : Core C s Z c r Q) (σ : ℤ) (i j l : V) :
    (defect c Q C l i + σ * defect c Q C l j) ^ 2 ≤ defect c Q C l l *
      (defect c Q C i i + 2 * σ * defect c Q C i j + σ ^ 2 * defect c Q C j j) := by
  have h1 := h.coord (fun k => (if k = i then (1 : ℝ) else 0) + (σ : ℝ) * (if k = j then 1 else 0)) l
  have h2 : ∀ m, ∑ k, (defect c Q C m k : ℝ) *
      ((if k = i then (1 : ℝ) else 0) + (σ : ℝ) * (if k = j then 1 else 0)) =
      (defect c Q C m i : ℝ) + σ * defect c Q C m j := by
    intro m
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  simp only [h2] at h1
  have h3 : ∑ m, ((if m = i then (1 : ℝ) else 0) + (σ : ℝ) * (if m = j then 1 else 0)) *
      ((defect c Q C m i : ℝ) + σ * defect c Q C m j) =
      defect c Q C i i + 2 * σ * defect c Q C i j + σ ^ 2 * defect c Q C j j := by
    simp only [add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h.dsym j i]; ring
  rw [h3] at h1
  exact_mod_cast h1

lemma diag_le (h : Core C s Z c r Q) (i : V) :
    0 ≤ defect c Q C i i ∧ defect c Q C i i ≤ sv Q C i := by
  constructor
  · have h1 := h.psd (fun k => if k = i then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h1
    exact_mod_cast h1
  · unfold defect sv
    have h2 : ∑ l, C i l ≤ ∑ l, C i l * C l i :=
      Finset.sum_le_sum (fun l _ => by rw [h.sym l i, ← sq]; exact int_sq_ge _)
    simp only [if_true]; linarith

lemma row_zero (h : Core C s Z c r Q) {i : V} (hi : defect c Q C i i = 0) (l : V) :
    defect c Q C i l = 0 := by
  have h1 := h.two 0 l l i
  rw [hi] at h1
  have : defect c Q C i l ^ 2 ≤ 0 := by simpa using h1
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))

lemma nd (h : Core C s Z c r Q) {x : V} (hx : x ∈ Z) (i : V) :
    ∑ j, C x j * defect c Q C j i = c * sv Q C i := by
  have h1 := commutator c Q C h.sym x i
  rw [Finset.sum_eq_zero (s := univ) (f := fun l => defect c Q C x l * C l i)
    (fun l _ => by rw [h.dz x hx l, zero_mul]), h.uz x hx] at h1
  linarith

/-- Unit vectors. -/
def units (c Q : ℤ) (C : V → V → ℤ) (s : V → ℤ) : Finset V :=
  univ.filter (fun i => s i = 1 ∧ defect c Q C i i = 1)

lemma unit_u (h : Core C s Z c r Q) {i : V} (hi : i ∈ units c Q C s) : sv Q C i = 1 := by
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi
  have h3 := h.diag_le i
  have h4 := h.us i
  omega

lemma unit_pair (h : Core C s Z c r Q) {i j : V} (hi : i ∈ units c Q C s)
    (hj : j ∈ units c Q C s) : defect c Q C i j = 0 ∨
      (defect c Q C i j = 1 ∧ ∀ l, defect c Q C i l = defect c Q C j l) := by
  have ui := h.unit_u hi
  have uj := h.unit_u hj
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, h3, h4⟩ := Finset.mem_filter.mp hj
  have h5 := h.two 0 j j i
  rw [h2, h4] at h5
  have h6 : defect c Q C i j ^ 2 ≤ 1 := by simpa using h5
  have h7 : -1 ≤ defect c Q C i j ∧ defect c Q C i j ≤ 1 := by constructor <;> nlinarith
  rcases (show defect c Q C i j = 0 ∨ defect c Q C i j = 1 ∨ defect c Q C i j = -1 by omega)
    with h8 | h8 | h8
  · exact Or.inl h8
  · refine Or.inr ⟨h8, fun l => ?_⟩
    have h9 := h.two (-1) i j l
    rw [h2, h4, h8] at h9
    have h10 : (defect c Q C l i + -1 * defect c Q C l j) ^ 2 ≤ 0 := by simpa using h9
    have h11 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h10 (sq_nonneg _))
    rw [h.dsym i l, h.dsym j l]; linarith
  · exfalso
    have h9 : ∀ l, defect c Q C l i + defect c Q C l j = 0 := by
      intro l
      have h9 := h.two 1 i j l
      rw [h2, h4, h8] at h9
      have h10 : (defect c Q C l i + 1 * defect c Q C l j) ^ 2 ≤ 0 := by simpa using h9
      have h11 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h10 (sq_nonneg _))
      linarith
    obtain ⟨x, hx⟩ := h.zne
    have h10 := h.nd hx i
    have h11 := h.nd hx j
    have h12 : ∑ l, C x l * defect c Q C l i + ∑ l, C x l * defect c Q C l j = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun l _ => by rw [← mul_add, h9 l, mul_zero])
    rw [h10, h11, ui, uj] at h12
    have := h.hc
    linarith

/-- If all rows outside the exceptional set are reproduced by `I`, then `D = W W^T`. -/
lemma factor (h : Core C s Z c r Q) (I : Finset V)
    (hrow : ∀ i, ¬ 2 ≤ s i → ∀ j,
      defect c Q C i j = ∑ l ∈ I, defect c Q C i l * defect c Q C l j) (i j : V) :
    defect c Q C i j = ∑ l ∈ I, defect c Q C i l * defect c Q C l j := by
  let y : V → ℝ := fun k => (if k = j then 1 else 0) -
    (if k ∈ I then (defect c Q C k j : ℝ) else 0)
  have hy : ∀ m, ∑ k, (defect c Q C m k : ℝ) * y k =
      ((defect c Q C m j - ∑ l ∈ I, defect c Q C m l * defect c Q C l j : ℤ) : ℝ) := by
    intro m
    simp only [y, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    push_cast
    congr 1
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hq0 := h.psd y
  have hgap := h.gap y
  have hco := h.coord y
  simp only [hy] at hq0 hgap hco
  set q := ∑ i, y i *
    ((defect c Q C i j - ∑ l ∈ I, defect c Q C i l * defect c Q C l j : ℤ) : ℝ) with hqdef
  have hz : ∀ i, ¬ 2 ≤ s i →
      ((defect c Q C i j - ∑ l ∈ I, defect c Q C i l * defect c Q C l j : ℤ) : ℝ) = 0 := by
    intro i hi
    rw [← hrow i hi j, sub_self, Int.cast_zero]
  have hQ : (64 : ℝ) ≤ Q := by exact_mod_cast h.hQ
  have hexc : 16 * ∑ i ∈ univ.filter (fun i => 2 ≤ s i), (s i : ℝ) ≤ Q := by exact_mod_cast h.exc
  have hsum : ∑ i, ((defect c Q C i j - ∑ l ∈ I, defect c Q C i l * defect c Q C l j : ℤ) : ℝ) ^ 2 ≤
      (∑ i ∈ univ.filter (fun i => 2 ≤ s i), (s i : ℝ)) * q := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs with hi
    · refine (hco i).trans (mul_le_mul_of_nonneg_right ?_ hq0)
      exact_mod_cast (h.diag_le i).2.trans (h.us i)
    · rw [hz i hi]; norm_num
  have hq : q = 0 := by nlinarith
  have h1 := hco i
  rw [hq, mul_zero] at h1
  have h2 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h1 (sq_nonneg _))
  have h3 : defect c Q C i j - ∑ l ∈ I, defect c Q C i l * defect c Q C l j = 0 := by
    exact_mod_cast h2
  linarith

theorem gram [LinearOrder V] (h : Core C s Z c r Q) : ∃ I : Finset V, Gram C I c r Q := by
  let U := units c Q C s
  let I := U.filter (fun i => ∀ j ∈ U, defect c Q C i j ≠ 0 → i ≤ j)
  have hIU : ∀ i ∈ I, i ∈ U := fun i hi => (Finset.mem_filter.mp hi).1
  have horth : ∀ i ∈ I, ∀ j ∈ I, defect c Q C i j = if i = j then 1 else 0 := by
    intro i hi j hj
    split_ifs with hij
    · subst hij; exact (Finset.mem_filter.mp (hIU i hi)).2.2
    · by_contra hne
      have h1 := (Finset.mem_filter.mp hi).2 j (hIU j hj) hne
      have h2 := (Finset.mem_filter.mp hj).2 i (hIU i hi) (by rw [h.dsym]; exact hne)
      exact hij (le_antisymm h1 h2)
  have hrep : ∀ i ∈ U, ∃ m ∈ I, ∀ l, defect c Q C i l = defect c Q C m l := by
    intro i hi
    have hne : (U.filter (fun j => defect c Q C i j ≠ 0)).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨hi, by rw [(Finset.mem_filter.mp hi).2.2]; norm_num⟩⟩
    obtain ⟨hmU, hm0⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    set m := (U.filter (fun j => defect c Q C i j ≠ 0)).min' hne with hmdef
    obtain ⟨_, hrows⟩ := (h.unit_pair hi hmU).resolve_left hm0
    refine ⟨m, Finset.mem_filter.mpr ⟨hmU, fun l hl hl0 => ?_⟩, hrows⟩
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hl, by rw [hrows l]; exact hl0⟩)
  have hfac := h.factor I (by
    intro i hi j
    by_cases hd : defect c Q C i i = 0
    · rw [h.row_zero hd j]
      exact (Finset.sum_eq_zero (fun l _ => by rw [h.row_zero hd l, zero_mul])).symm
    · have hiZ : i ∉ Z := fun hiZ => hd (h.dz i hiZ i)
      have h1 := h.sz i hiZ
      have h2 := h.diag_le i
      have h3 := h.us i
      obtain ⟨m, hm, hrows⟩ := hrep i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, by omega, by omega⟩)
      rw [hrows j, Finset.sum_congr rfl (fun l hl => by rw [hrows l, horth m hm l hl])]
      simp [hm])
  have hone : ∀ i ∈ I, sv Q C i = 1 := fun i hi => h.unit_u (hIU i hi)
  obtain ⟨x, hx⟩ := h.zne
  have hc0 : (0 : ℤ) < c := by have := h.hc; linarith
  have hrowW : ∀ i, ∑ l ∈ I, defect c Q C i l = sv Q C i := by
    intro i
    have h1 := h.nd hx i
    have h2 : ∑ j, C x j * defect c Q C j i = c * ∑ l ∈ I, defect c Q C i l := by
      calc ∑ j, C x j * defect c Q C j i
          = ∑ j, ∑ l ∈ I, C x j * defect c Q C j l * defect c Q C l i := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hfac j i, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun l _ => by ring)
        _ = ∑ l ∈ I, (∑ j, C x j * defect c Q C j l) * defect c Q C l i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun l _ => (Finset.sum_mul _ _ _).symm)
        _ = ∑ l ∈ I, c * defect c Q C i l := by
            refine Finset.sum_congr rfl (fun l hl => ?_)
            rw [h.nd hx l, hone l hl, h.dsym l i]; ring
        _ = _ := (Finset.mul_sum _ _ _).symm
    rw [h2] at h1
    exact mul_left_cancel₀ hc0.ne' h1
  have hdiag : ∀ i, defect c Q C i i = ∑ l ∈ I, defect c Q C i l ^ 2 := by
    intro i
    rw [hfac i i]
    exact Finset.sum_congr rfl (fun l _ => by rw [h.dsym l i]; ring)
  have hdu : ∀ i, defect c Q C i i = sv Q C i := by
    intro i
    refine le_antisymm (h.diag_le i).2 ?_
    rw [hdiag i, ← hrowW i]
    exact Finset.sum_le_sum (fun l _ => int_sq_ge _)
  have hbin : ∀ n : ℤ, n ^ 2 - n = 0 → n = 0 ∨ n = 1 := by
    intro n hn
    have : n * (n - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hbinW : ∀ i, ∀ l ∈ I, defect c Q C i l = 0 ∨ defect c Q C i l = 1 := by
    intro i l hl
    have h1 : ∑ l ∈ I, (defect c Q C i l ^ 2 - defect c Q C i l) = 0 := by
      rw [Finset.sum_sub_distrib, ← hdiag, hrowW, hdu]; ring
    exact hbin _ ((Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => by linarith [int_sq_ge (defect c Q C i l)])).mp h1 l hl)
  have hbinC : ∀ i j, C i j = 0 ∨ C i j = 1 := by
    intro i j
    have h1 : ∑ l, (C i l ^ 2 - C i l) = 0 := by
      have h2 := hdu i
      unfold defect sv at h2
      have h3 : ∑ l, C i l * C l i = ∑ l, C i l ^ 2 :=
        Finset.sum_congr rfl (fun l _ => by rw [h.sym l i]; ring)
      rw [h3] at h2
      simp only [if_true] at h2
      rw [Finset.sum_sub_distrib]; linarith
    exact hbin _ ((Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => by linarith [int_sq_ge (C i l)])).mp h1 j (Finset.mem_univ j))
  refine ⟨I, h.hc, h.hm, h.sym, hfac, horth, hone, hrowW, ?_, hbinW, hbinC, ?_, h.even_cQ⟩
  · have h1 := defect_row c (c * r) Q C (by rw [h.hm]; ring) x
    rw [Finset.sum_eq_zero (fun j _ => h.dz x hx j), h.uz x hx] at h1
    have h2 : ∑ j, C x j * sv Q C j = c * #I := by
      calc ∑ j, C x j * sv Q C j = ∑ j, ∑ l ∈ I, C x j * defect c Q C j l :=
            Finset.sum_congr rfl (fun j _ => by rw [← hrowW j, Finset.mul_sum])
        _ = ∑ l ∈ I, ∑ j, C x j * defect c Q C j l := Finset.sum_comm
        _ = ∑ _l ∈ I, c := Finset.sum_congr rfl (fun l hl => by
            rw [h.nd hx l, hone l hl, mul_one])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at h1
    exact mul_left_cancel₀ hc0.ne' (by linarith)
  · intro i
    obtain ⟨e, he⟩ := h.even_diag i
    rcases hbinC i i with h1 | h1
    · exact h1
    · omega

end Core

end Erdos558Completion
