module

public import BipartiteProofs.CompletionRepair
public import BipartiteProofs.CompletionCore
public import BipartiteProofs.CompletionPerron

@[expose] public section

/-!
# Vertex completion, Section 4: the spectral gap on the remaining block
-/

namespace Erdos558Completion

open Finset

/-- Completing the square for the constant block. -/
lemma gap_num (b c z κ t v X Q : ℝ) (hQ : 64 ≤ Q) (hcQ : 32 * c ≤ Q)
    (hbQ : 16 * b ^ 2 ≤ Q) (hz : 0 < z) (hX : 0 ≤ X)
    (hκ : z * κ = (Q - b) * t - v) (hv : c * v ^ 2 ≤ b ^ 2 * Q * X)
    (hg : 9 / 10 * Q ≤ c * z - (Q - b) ^ 2) (R : ℝ) (hR : R ≤ 8281 / 10000 * Q * X + z * κ ^ 2) :
    7 / 100 * Q * X ≤ (Q - c) * X + c * t ^ 2 - R := by
  set g := c * z - (Q - b) ^ 2 with hgdef
  have h1 : z * (g * (z * κ ^ 2 - c * t ^ 2)) = z * (c * v ^ 2) - (g * t + (Q - b) * v) ^ 2 := by
    have h2 : z * (g * (z * κ ^ 2 - c * t ^ 2)) = g * ((z * κ) ^ 2 - (c * z) * t ^ 2) := by ring
    have h3 : c * z = g + (Q - b) ^ 2 := by rw [hgdef]; ring
    rw [h2, hκ, show z * (c * v ^ 2) = (c * z) * v ^ 2 by ring, h3]; ring
  have h4 : g * (z * κ ^ 2 - c * t ^ 2) ≤ c * v ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hz
    rw [h1]; linarith [sq_nonneg (g * t + (Q - b) * v)]
  have hQX : 0 ≤ Q * X := mul_nonneg (by linarith) hX
  have h5 : 16 * (c * v ^ 2) ≤ Q * (Q * X) := by
    have := mul_le_mul_of_nonneg_right hbQ hQX
    linarith
  have h6 : z * κ ^ 2 - c * t ^ 2 ≤ 10 / 144 * (Q * X) := by
    by_contra hcon
    push Not at hcon
    have hW : 0 < z * κ ^ 2 - c * t ^ 2 := by linarith
    have h7 : 9 / 10 * Q * (z * κ ^ 2 - c * t ^ 2) ≤ g * (z * κ ^ 2 - c * t ^ 2) :=
      mul_le_mul_of_nonneg_right hg hW.le
    have h8 : (9 / 10 * Q) * (10 / 144 * (Q * X)) < (9 / 10 * Q) * (z * κ ^ 2 - c * t ^ 2) :=
      mul_lt_mul_of_pos_left hcon (by linarith)
    linarith
  have h9 : 32 * c * X ≤ Q * X := mul_le_mul_of_nonneg_right hcQ hX
  linarith

lemma small_int (n s : ℤ) (h : 632 * n ≤ 800 * s + 193) (hs : 1 ≤ s) : 2 * n ≤ 3 * s - 1 := by
  by_contra hcon
  have h1 : s ≤ 1 := by omega
  have h2 : s = 1 := by omega
  subst h2; omega

variable {V : Type*} [Fintype V] [DecidableEq V] {A H : V → V → ℤ} {c r Q : ℤ}

/-- Quadratic form of the defect matrix over the reals. -/
lemma defect_form (c Q : ℤ) (C : V → V → ℤ) (hsym : ∀ i j, C i j = C j i) (x : V → ℝ) :
    ∑ i, x i * ∑ j, (defect c Q C i j : ℝ) * x j =
      ((Q : ℝ) - c) * ∑ i, x i ^ 2 + c * (∑ i, x i) ^ 2 -
        ∑ l, (∑ j, (C l j : ℝ) * x j) ^ 2 := by
  have h1 : ∀ i, x i * ∑ j, (defect c Q C i j : ℝ) * x j =
      ((Q : ℝ) - c) * x i ^ 2 + c * (x i * ∑ j, x j) -
        ∑ l, ((C l i : ℝ) * x i) * ∑ j, (C l j : ℝ) * x j := by
    intro i
    have h2 : ∑ j, (defect c Q C i j : ℝ) * x j =
        ((Q : ℝ) - c) * x i + c * ∑ j, x j - ∑ l, (C l i : ℝ) * ∑ j, (C l j : ℝ) * x j := by
      have h3 : ∀ j, (defect c Q C i j : ℝ) * x j =
          (if i = j then ((Q : ℝ) - c) * x j else 0) + c * x j -
            ∑ l, (C l i : ℝ) * ((C l j : ℝ) * x j) := by
        intro j
        have h4 : ∑ l, (C l i : ℝ) * ((C l j : ℝ) * x j) =
            (∑ l, (C i l : ℝ) * (C l j : ℝ)) * x j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun l _ => by rw [hsym i l]; ring)
        rw [h4]; unfold defect; push_cast; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun j _ => h3 j), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq, ← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mem_univ, if_true, Finset.mul_sum]
    rw [h2, mul_sub, Finset.mul_sum (s := univ) (a := x i)
      (f := fun l => (C l i : ℝ) * ∑ j, (C l j : ℝ) * x j)]
    congr 1
    · ring
    · exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_comm]
  congr 1
  · ring
  · exact Finset.sum_congr rfl (fun l _ => by rw [← Finset.sum_mul]; ring)

namespace Rep

lemma dz (h : Ctx A c r Q) (R : Rep A c r Q H) {x : V} (hx : x ∈ zers (sv Q A)) (i : V) :
    defect c Q (fun i j => A i j + H i j) x i = 0 := by
  have h1 := R.rep x hx i
  have h2 : ∑ l, (A x l + H x l) * (A l i + H l i) =
      ∑ l, A x l * A l i + ∑ l, A x l * H l i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by rw [R.zero x hx l]; ring)
  have _ := h.hc
  rw [← h1] at h2
  unfold defect at h2 ⊢
  rw [h2]; ring

omit [DecidableEq V] in
lemma sv_eq (i : V) : sv Q (fun i j => A i j + H i j) i = sv Q A i - ∑ j, H i j := by
  unfold sv; rw [Finset.sum_add_distrib]; ring

/-- The row sums of the correction. -/
lemma row_small (h : Ctx A c r Q) (m : Mom A c r Q) (R : Rep A c r Q H) (i : V)
    (hi : 1 ≤ sv Q A i) : 2 * ∑ j, H i j ≤ 3 * sv Q A i - 1 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have h1 := R.row i
  have h2 : ∑ x ∈ zers (sv Q A), defect c Q A x i ≤ ∑ x, defect c Q A i x := by
    rw [Finset.sum_congr rfl (fun x _ => defect_symm c Q A h.sym x i)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => ?_)
    by_cases hx : i = x
    · subst hx; rw [h.defect_diag]; linarith
    · exact (h.defect_off hx).1
  rw [h.row i] at h2
  have h3 : ∑ j, A i j * sv Q A j ≤
      ∑ j ∈ poss (sv Q A), A i j + (∑ j, sv Q A j - #(poss (sv Q A))) := by
    rw [split2 m.cap (fun j => A i j * sv Q A j), split2 m.cap (sv Q A),
      Finset.sum_eq_zero (s := zers (sv Q A)) (f := fun j => A i j * sv Q A j)
        (fun j hj => by rw [mem_zers.mp hj, mul_zero]),
      Finset.sum_eq_zero (s := zers (sv Q A)) (f := sv Q A) (fun j hj => mem_zers.mp hj)]
    have h4 : ∑ j ∈ poss (sv Q A), A i j + (∑ j ∈ poss (sv Q A), sv Q A j + 0 -
        #(poss (sv Q A))) = ∑ j ∈ poss (sv Q A), (A i j + (sv Q A j - 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp
    rw [h4, add_zero]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have h5 := mem_poss.mp hj
    rcases h.bin i j with h6 | h6 <;> rw [h6] <;> linarith
  have h4 : ∑ j ∈ poss (sv Q A), A i j = Q - sv Q A i - dZ Q A i := by
    have h5 := split2 m.cap (fun j => A i j)
    have h6 : ∑ j, A i j = Q - sv Q A i := by unfold sv; ring
    have h7 : dZ Q A i = ∑ x ∈ zers (sv Q A), A i x := rfl
    linarith
  have h5 := m.dz_ge i
  have h6 := m.p_ge
  have h7 := h.defle
  have h8 : Q * (632 * ∑ j, H i j) ≤ Q * (800 * sv Q A i + 193) := by linarith
  exact small_int _ _ (le_of_mul_le_mul_left h8 (by linarith)) hi

end Rep

lemma opnorm_app (h : Ctx A c r Q) (m : Mom A c r Q) (R : Rep A c r Q H) (x : V → ℝ) :
    ∑ i, (∑ j, (if i ∈ poss (sv Q A) ∧ j ∈ poss (sv Q A) then (A i j : ℝ) + (H i j : ℝ) else 0)
      * x j) ^ 2 ≤ (8281 / 10000 * (Q : ℝ)) * ∑ i, x i ^ 2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have hdP : ∀ j, ∑ i ∈ poss (sv Q A), A i j = Q - sv Q A j - dZ Q A j := by
    intro j
    have h5 := split2 m.cap (fun i => A j i)
    rw [Finset.sum_congr rfl (fun i _ => h.sym i j)]
    have h6 : ∑ i, A j i = Q - sv Q A j := by unfold sv; ring
    have h7 : dZ Q A j = ∑ x ∈ zers (sv Q A), A j x := rfl
    linarith
  have hHP : ∀ j, ∑ i ∈ poss (sv Q A), H i j = ∑ i, H j i := by
    intro j
    rw [split2 m.cap (fun i => H j i), Finset.sum_eq_zero (s := zers (sv Q A))
      (fun i hi => by rw [R.sym]; exact R.zero i hi j), add_zero]
    exact Finset.sum_congr rfl (fun i _ => R.sym i j)
  refine perron_bound (fun i j => (A i j : ℝ)) (fun i j => (H i j : ℝ)) (poss (sv Q A))
    (fun j => (Q : ℝ) - dZ Q A j) (fun j => ((sv Q A j : ℝ) - 1) / 2) (c * r : ℝ) c r Q
    ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro i j; exact_mod_cast h.nn i j
  · intro i j; exact_mod_cast R.nn i j
  · intro i j; rw [h.sym]
  · intro i j; rw [R.sym]
  · exact_mod_cast n3
  · exact_mod_cast h.hc
  · exact_mod_cast h.hr
  · exact_mod_cast h.hQ
  · exact_mod_cast n6
  · intro j hj
    have h1 := R.row_small h m j (mem_poss.mp hj)
    have h2 := hdP j
    have h3 := hHP j
    have h4 : 2 * ∑ i ∈ poss (sv Q A), (A i j + H i j) ≤
        2 * (Q - dZ Q A j) + (sv Q A j - 1) := by
      rw [Finset.sum_add_distrib, h2, h3]; linarith
    have h5 : (2 : ℝ) * ∑ i ∈ poss (sv Q A), ((A i j : ℝ) + (H i j : ℝ)) ≤
        2 * ((Q : ℝ) - dZ Q A j) + ((sv Q A j : ℝ) - 1) := by exact_mod_cast h4
    linarith
  · intro j hj
    have h1 : (1 : ℝ) ≤ sv Q A j := by exact_mod_cast mem_poss.mp hj
    linarith
  · have h1 : ∑ j ∈ poss (sv Q A), (sv Q A j - 1) ≤ r * (c * r) := by
      rw [Finset.sum_sub_distrib]
      have h2 := split2 m.cap (sv Q A)
      rw [Finset.sum_eq_zero (s := zers (sv Q A)) (f := sv Q A)
        (fun j hj => mem_zers.mp hj)] at h2
      have h3 := h.defle
      have h4 := m.p_ge
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    have h2 : ∑ j ∈ poss (sv Q A), ((sv Q A j : ℝ) - 1) ≤ r * (c * r) := by exact_mod_cast h1
    rw [← Finset.sum_div]; linarith
  · have h1 : ∑ j ∈ poss (sv Q A), (Q - dZ Q A j - c * r) ^ 2 ≤ r * (c * r) * Q := by
      have h2 : ∑ j ∈ poss (sv Q A), (Q - dZ Q A j - c * r) ^ 2 ≤
          ∑ j, (Q - dZ Q A j - c * r) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      have h3 := m.moment
      have hc := h.hc
      refine h2.trans (le_of_mul_le_mul_left ?_ (show 0 < c by linarith))
      linarith
    exact_mod_cast h1
  · exact_mod_cast R.frob
  · intro j hj l hl
    split_ifs with hjl
    · subst hjl
      have h1 : 100 * ∑ i ∈ poss (sv Q A), A i j * A i j ≤ 21 * Q := by
        rw [Finset.sum_congr rfl (fun i _ => h.sq_eq i j), hdP j]
        have := m.dz_ge j; have := mem_poss.mp hj; linarith
      have h2 : (100 : ℝ) * ∑ i ∈ poss (sv Q A), (A i j : ℝ) * (A i j : ℝ) ≤ 21 * Q := by
        exact_mod_cast h1
      have h3 : (2 : ℝ) ≤ c := by exact_mod_cast h.hc
      linarith
    · have h1 : ∑ i ∈ poss (sv Q A), A i j * A i l ≤ c := by
        calc _ ≤ ∑ i, A i j * A i l := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun i _ _ => mul_nonneg (h.nn _ _) (h.nn _ _))
          _ = ∑ i, A j i * A i l := Finset.sum_congr rfl (fun i _ => by rw [h.sym i j])
          _ ≤ c := h.cod j l hjl
      rw [zero_add]
      exact_mod_cast h1

lemma range_gap (h : Ctx A c r Q) (m : Mom A c r Q) (R : Rep A c r Q H) (w x : V → ℝ)
    (hxw : ∀ i, x i = ∑ j, (defect c Q (fun i j => A i j + H i j) i j : ℝ) * w j) :
    7 / 100 * (Q : ℝ) * ∑ i, x i ^ 2 ≤
      ∑ i, x i * ∑ j, (defect c Q (fun i j => A i j + H i j) i j : ℝ) * x j := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have hCs : ∀ i j, (fun i j => A i j + H i j) i j = (fun i j => A i j + H i j) j i :=
    fun i j => by dsimp only; rw [h.sym, R.sym]
  have hx0 : ∀ i ∈ zers (sv Q A), x i = 0 := by
    intro i hi
    rw [hxw i]
    exact Finset.sum_eq_zero (fun j _ => by rw [R.dz h hi j]; simp)
  have hκ : ∀ z ∈ zers (sv Q A), ∑ j, ((A z j + H z j : ℤ) : ℝ) * x j =
      ∑ i, ((c * sv Q (fun i j => A i j + H i j) i : ℤ) : ℝ) * w i := by
    intro z hz
    have h1 : ∀ i, ∑ j, (A z j + H z j) * defect c Q (fun i j => A i j + H i j) j i =
        c * sv Q (fun i j => A i j + H i j) i := by
      intro i
      have h2 := commutator c Q (fun i j => A i j + H i j) hCs z i
      rw [Finset.sum_eq_zero (s := univ)
        (f := fun l => defect c Q (fun i j => A i j + H i j) z l * (fun i j => A i j + H i j) l i)
        (fun l _ => by rw [R.dz h hz l, zero_mul]), Rep.sv_eq (H := H) z, mem_zers.mp hz,
        Finset.sum_eq_zero (fun j _ => R.zero z hz j)] at h2
      linarith
    calc ∑ j, ((A z j + H z j : ℤ) : ℝ) * x j
        = ∑ j, ∑ i, (((A z j + H z j) * defect c Q (fun i j => A i j + H i j) j i : ℤ) : ℝ) *
            w i := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hxw j, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)
      _ = ∑ i, ∑ j, (((A z j + H z j) * defect c Q (fun i j => A i j + H i j) j i : ℤ) : ℝ) *
            w i := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← h1 i, ← Finset.sum_mul]; push_cast; rfl
  set κ := ∑ i, ((c * sv Q (fun i j => A i j + H i j) i : ℤ) : ℝ) * w i with hκdef
  rw [defect_form c Q _ hCs x]
  have hsplit : ∑ l, (∑ j, ((A l j + H l j : ℤ) : ℝ) * x j) ^ 2 =
      ∑ l ∈ poss (sv Q A), (∑ j, ((A l j + H l j : ℤ) : ℝ) * x j) ^ 2 +
        (#(zers (sv Q A)) : ℝ) * κ ^ 2 := by
    have h1 : negs (sv Q A) = ∅ := by
      ext i; simp only [mem_negs, Finset.notMem_empty, iff_false, not_lt]; exact m.cap i
    have h2 : (univ : Finset V) = poss (sv Q A) ∪ zers (sv Q A) := by
      ext i
      have := m.cap i
      simp only [Finset.mem_univ, Finset.mem_union, mem_poss, mem_zers, true_iff]
      omega
    have h3 : Disjoint (poss (sv Q A)) (zers (sv Q A)) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      have := mem_poss.mp hi; have := mem_zers.mp hj; omega
    have h4 : ∑ l, (∑ j, ((A l j + H l j : ℤ) : ℝ) * x j) ^ 2 =
        ∑ l ∈ poss (sv Q A) ∪ zers (sv Q A), (∑ j, ((A l j + H l j : ℤ) : ℝ) * x j) ^ 2 := by
      rw [← h2]
    rw [h4, Finset.sum_union h3]
    congr 1
    rw [Finset.sum_congr rfl (fun l hl => by rw [hκ l hl]), Finset.sum_const, nsmul_eq_mul]
  have hP : ∑ l ∈ poss (sv Q A), (∑ j, ((A l j + H l j : ℤ) : ℝ) * x j) ^ 2 ≤
      8281 / 10000 * (Q : ℝ) * ∑ i, x i ^ 2 := by
    refine le_trans ?_ (opnorm_app h m R x)
    calc _ = ∑ i ∈ poss (sv Q A), (∑ j, (if i ∈ poss (sv Q A) ∧ j ∈ poss (sv Q A) then
          (A i j : ℝ) + (H i j : ℝ) else 0) * x j) ^ 2 := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          congr 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : j ∈ poss (sv Q A)
          · simp only [hi, hj, and_self, if_true]; push_cast; ring
          · have : x j = 0 := hx0 j (mem_zers.mpr (by
              have h1 := m.cap j
              have h2 : ¬ 0 < sv Q A j := fun h2 => hj (mem_poss.mpr h2)
              omega))
            rw [this]; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
  have hsum : (#(zers (sv Q A)) : ℝ) * κ = ((Q : ℝ) - (c * r : ℤ)) * ∑ i, x i -
      ∑ j, ((Q - dZ Q A j - c * r : ℤ) : ℝ) * x j := by
    calc (#(zers (sv Q A)) : ℝ) * κ
        = ∑ z ∈ zers (sv Q A), ∑ j, ((A z j + H z j : ℤ) : ℝ) * x j := by
          rw [Finset.sum_congr rfl (fun l hl => hκ l hl), Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j, (dZ Q A j : ℝ) * x j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.sum_mul]
          congr 1
          unfold dZ
          push_cast
          refine Finset.sum_congr rfl (fun z hz => ?_)
          rw [R.zero z hz j, h.sym z j]; simp
      _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)
  have hv : (c : ℝ) * (∑ j, ((Q - dZ Q A j - c * r : ℤ) : ℝ) * x j) ^ 2 ≤
      ((c * r : ℤ) : ℝ) ^ 2 * Q * ∑ i, x i ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun j => ((Q - dZ Q A j - c * r : ℤ) : ℝ)) x
    have h2 : (c : ℝ) * ∑ j, ((Q - dZ Q A j - c * r : ℤ) : ℝ) ^ 2 ≤ ((c * r : ℤ) : ℝ) ^ 2 * Q := by
      exact_mod_cast m.moment
    have h3 : (0 : ℝ) ≤ c := by exact_mod_cast (show 0 ≤ c by have := h.hc; linarith)
    calc _ ≤ (c : ℝ) * ((∑ j, ((Q - dZ Q A j - c * r : ℤ) : ℝ) ^ 2) * ∑ i, x i ^ 2) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ = ((c : ℝ) * ∑ j, ((Q - dZ Q A j - c * r : ℤ) : ℝ) ^ 2) * ∑ i, x i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hzpos : (0 : ℝ) < #(zers (sv Q A)) := by
    have h1 := m.z_ge
    have h2 : 0 < Q ^ 2 := by nlinarith
    have h3 : (0 : ℤ) < #(zers (sv Q A)) := by
      by_contra hcon
      push Not at hcon
      have h4 : (0 : ℤ) ≤ #(zers (sv Q A)) := by positivity
      have h5 : (#(zers (sv Q A)) : ℤ) = 0 := le_antisymm hcon h4
      rw [h5] at h1; linarith
    exact_mod_cast h3
  have hg : 9 * Q ≤ 10 * (c * #(zers (sv Q A)) - (Q - c * r) ^ 2) := by
    have h1 := h.hm
    rw [m.card] at h1
    have h2 := mul_le_mul_of_nonneg_left (m.p_le.trans h.defle)
      (show 0 ≤ c by have := h.hc; linarith)
    have h3 := h.hQ
    have h4 : 0 ≤ (c * r - 2) * Q := mul_nonneg (by linarith) (by linarith)
    have h5 := h.hc
    linarith
  have hg' : (9 : ℝ) * Q ≤ 10 * (c * #(zers (sv Q A)) - ((Q : ℝ) - (c * r : ℤ)) ^ 2) := by
    exact_mod_cast hg
  refine gap_num ((c * r : ℤ) : ℝ) c (#(zers (sv Q A)) : ℝ) κ (∑ i, x i) _ (∑ i, x i ^ 2) Q
    (by exact_mod_cast n3) (by exact_mod_cast (show 32 * c ≤ Q by linarith))
    (by exact_mod_cast h.hQ) hzpos (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hsum hv
    (by linarith) _ ?_
  rw [hsplit]; linarith

theorem Rep.core (h : Ctx A c r Q) (m : Mom A c r Q) (R : Rep A c r Q H) :
    Core (fun i j => A i j + H i j) (sv Q A) (zers (sv Q A)) c r Q := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have hCs : ∀ i j, (fun i j => A i j + H i j) i j = (fun i j => A i j + H i j) j i :=
    fun i j => by dsimp only; rw [h.sym, R.sym]
  have hQ0 : (0 : ℝ) < 7 / 100 * (Q : ℝ) := by
    have : (64 : ℝ) ≤ Q := by exact_mod_cast n3
    linarith
  obtain ⟨g1, g2⟩ := gap_transfer
    (fun i j => (defect c Q (fun i j => A i j + H i j) i j : ℝ))
    (fun i j => by rw [defect_symm c Q _ hCs]) (7 / 100 * (Q : ℝ)) hQ0
    (fun w x hw => range_gap h m R w x hw)
  obtain ⟨w, hw, _⟩ := h.exists_zero_row m
  refine ⟨h.hc, h.hr, n3, h.hm, hCs, ⟨w, hw⟩, fun x hx i => R.dz h hx i, ?_, ?_, ?_, ?_,
    R.even_cQ, ?_, g1, g2⟩
  · intro x hx
    rw [Rep.sv_eq, mem_zers.mp hx, Finset.sum_eq_zero (fun j _ => R.zero x hx j), sub_zero]
  · intro i hi
    have h1 := m.cap i
    have h2 : sv Q A i ≠ 0 := fun h2 => hi (mem_zers.mpr h2)
    omega
  · intro i
    rw [Rep.sv_eq]
    have := Finset.sum_nonneg (fun j (_ : j ∈ univ) => R.nn i j)
    linarith
  · have h1 : ∑ i ∈ univ.filter (fun i => 2 ≤ sv Q A i), sv Q A i ≤
        2 * (∑ i, sv Q A i - #(poss (sv Q A))) := by
      have h2 : 2 * (∑ i, sv Q A i - #(poss (sv Q A))) =
          ∑ i ∈ poss (sv Q A), 2 * (sv Q A i - 1) := by
        rw [split2 m.cap (sv Q A), Finset.sum_eq_zero (s := zers (sv Q A)) (f := sv Q A)
          (fun j hj => mem_zers.mp hj), ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp
      rw [h2]
      calc _ ≤ ∑ i ∈ univ.filter (fun i => 2 ≤ sv Q A i), 2 * (sv Q A i - 1) :=
            Finset.sum_le_sum (fun i hi => by
              have := (Finset.mem_filter.mp hi).2; linarith)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => mem_poss.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
            (fun i hi _ => by have := mem_poss.mp hi; omega)
    have h3 := m.p_ge
    have h4 := h.defle
    linarith
  · intro i
    obtain ⟨e, he⟩ := R.even_diag i
    exact ⟨e, by rw [h.diag, he, zero_add]⟩

end Erdos558Completion
