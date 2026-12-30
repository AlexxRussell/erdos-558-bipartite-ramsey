module

public import BipartiteProofs.CompletionBasics
public import BipartiteProofs.CompletionCapNum
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Vertex completion, Section 7: the degree cap is automatic
-/

namespace Erdos558Completion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℤ} {c r Q : ℤ}

namespace Ctx

omit [DecidableEq V] in
lemma deg_eq (h : Ctx A c r Q) (i : V) :
    ∑ x ∈ negs (sv Q A), A i x + ∑ x ∈ poss (sv Q A), A i x + ∑ x ∈ zers (sv Q A), A i x =
      Q - sv Q A i := by
  have := split3 (sv Q A) (fun j => A i j)
  have h2 : ∑ j, A i j = Q - sv Q A i := by unfold sv; ring
  have _ := h.hc
  linarith

omit [DecidableEq V] in
lemma part_nn (h : Ctx A c r Q) (I : Finset V) (i : V) : 0 ≤ ∑ x ∈ I, A i x :=
  Finset.sum_nonneg (fun x _ => h.nn i x)

lemma cap_row_zero (h : Ctx A c r Q) {w x : V} (hw : sv Q A w < 0) (hx : sv Q A x = 0) :
    1 ≤ ∑ j, defect c Q A x j := by
  have hcm := commutator c Q A h.sym w x
  have h1 : ∑ l, A w l * defect c Q A l x ≤ ∑ l, defect c Q A x l := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    rw [defect_symm c Q A h.sym x l]
    have : 0 ≤ defect c Q A l x := by
      by_cases hl : l = x
      · subst hl; rw [h.defect_diag, hx]
      · exact (h.defect_off hl).1
    nlinarith [h.le_one w l, h.nn w l]
  have h2 : sv Q A w ≤ ∑ l, defect c Q A w l * A l x := by
    have : ∑ l, (if w = l then sv Q A w else 0) = sv Q A w := by simp
    rw [← this]
    refine Finset.sum_le_sum (fun l _ => ?_)
    split_ifs with hl
    · subst hl; rw [h.defect_diag]; nlinarith [h.le_one w x, h.nn w x]
    · exact mul_nonneg (h.defect_off hl).1 (h.nn _ _)
  rw [hx] at hcm
  nlinarith [h.hc]

lemma cap_row_ge (h : Ctx A c r Q) (w : V) : sv Q A w ≤ ∑ j, defect c Q A w j := by
  have : ∑ l, (if w = l then sv Q A w else 0) = sv Q A w := by simp
  rw [← this]
  refine Finset.sum_le_sum (fun l _ => ?_)
  split_ifs with hl
  · subst hl; rw [h.defect_diag]
  · exact (h.defect_off hl).1

/-- Section 7: the degree cap. -/
theorem degree_cap (h : Ctx A c r Q) (w0 : V) : 0 ≤ sv Q A w0 := by
  by_contra hneg
  push Not at hneg
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have hcard := split3 (sv Q A) (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hcard
  have hSs := split3 (sv Q A) (sv Q A)
  have hS := h.defle
  have hdeg := h.deg_eq
  set s := sv Q A with hsdef
  have hn1 : 1 ≤ (#(negs s) : ℤ) := by
    have : 0 < #(negs s) := Finset.card_pos.mpr ⟨w0, mem_negs.mpr hneg⟩
    omega
  have hZ0 : ∀ f : V → ℤ, ∑ i ∈ zers s, s i * f i = 0 := fun f =>
    Finset.sum_eq_zero (fun i hi => by rw [mem_zers.mp hi, zero_mul])
  have hz0 : ∑ i ∈ zers s, s i = 0 := Finset.sum_eq_zero (fun i hi => mem_zers.mp hi)
  -- Z rows
  have hGZ : (c * r + 1) * (#(zers s) : ℤ) ≤ ∑ x ∈ zers s, ∑ j, A x j * s j := by
    have : ∑ _x ∈ zers s, (c * r + 1) = (c * r + 1) * (#(zers s) : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [← this]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have h1 := h.cap_row_zero hneg (mem_zers.mp hx)
    have h2 := h.row x
    have h3 : sv Q A x = 0 := mem_zers.mp hx
    rw [h3] at h2; linarith
  have hGU : c * r * (#(negs s) : ℤ) - (Q - 1) * ∑ w ∈ negs s, s w ≤
      ∑ x ∈ negs s, ∑ j, A x j * s j := by
    have : ∑ w ∈ negs s, (c * r - (Q - 1) * s w) =
        c * r * (#(negs s) : ℤ) - (Q - 1) * ∑ w ∈ negs s, s w := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]; ring
    rw [← this]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have h1 := h.cap_row_ge x
    have h2 := h.row x
    rw [← hsdef] at h1 h2; linarith
  rw [h.swap_weight, split3 s, hZ0, add_zero] at hGZ hGU
  have hUZ : ∑ i ∈ negs s, s i * ∑ x ∈ zers s, A i x ≤ - ∑ i ∈ negs s, ∑ x ∈ zers s, A i x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have h1 := mem_negs.mp hi
    have h2 := h.part_nn (zers s) i
    nlinarith
  have hUU : ∑ i ∈ negs s, s i * ∑ x ∈ negs s, A i x ≤ - ∑ i ∈ negs s, ∑ x ∈ negs s, A i x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have h1 := mem_negs.mp hi
    have h2 := h.part_nn (negs s) i
    nlinarith
  have hUd : ∑ i ∈ negs s, ∑ x ∈ negs s, A i x + ∑ i ∈ negs s, ∑ x ∈ poss s, A i x +
      ∑ i ∈ negs s, ∑ x ∈ zers s, A i x = Q * (#(negs s) : ℤ) - ∑ i ∈ negs s, s i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun i _ => hdeg i), Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]; ring
  have hEsw : ∑ i ∈ negs s, ∑ x ∈ poss s, A i x = ∑ i ∈ poss s, ∑ x ∈ negs s, A i x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => h.sym x i))
  have hFE : ∑ i ∈ poss s, s i * ∑ x ∈ negs s, A i x - ∑ i ∈ poss s, ∑ x ∈ negs s, A i x ≤
      (Q - 2) * (∑ i ∈ poss s, s i - #(poss s)) := by
    have : ∑ i ∈ poss s, (Q - 2) * (s i - 1) = (Q - 2) * (∑ i ∈ poss s, s i - #(poss s)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have h1 := mem_poss.mp hi
    have h2 := h.part_nn (negs s) i
    have h3 := h.part_nn (poss s) i
    have h4 := h.part_nn (zers s) i
    have h5 := hdeg i
    rcases (show s i = 1 ∨ 2 ≤ s i by omega) with h6 | h6
    · rw [h6]; linarith
    · nlinarith
  have hFG : ∑ i ∈ poss s, s i * ∑ x ∈ negs s, A i x + ∑ i ∈ poss s, s i * ∑ x ∈ zers s, A i x ≤
      (Q - 1) * ∑ i ∈ poss s, s i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have h1 := mem_poss.mp hi
    have h3 := h.part_nn (poss s) i
    have h5 := hdeg i
    nlinarith
  have hEE : (∑ i ∈ poss s, ∑ x ∈ negs s, A i x) ^ 2 ≤
      #(poss s) * (∑ i ∈ poss s, ∑ x ∈ negs s, A i x + c * (#(negs s) : ℤ) ^ 2) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := poss s) (f := fun i => ∑ x ∈ negs s, A i x)
    have h2 := h.pair_count (poss s) (negs s)
    rw [Finset.sum_comm] at h2
    have h3 : (0 : ℤ) ≤ #(poss s) := by positivity
    have h4 : (0 : ℤ) ≤ c * #(negs s) := by have := h.hc; positivity
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h3
  rw [hEsw] at hUd
  have hUU0 : 0 ≤ ∑ i ∈ negs s, ∑ x ∈ negs s, A i x :=
    Finset.sum_nonneg (fun i _ => h.part_nn _ i)
  have hUZ0 : 0 ≤ ∑ i ∈ negs s, ∑ x ∈ zers s, A i x :=
    Finset.sum_nonneg (fun i _ => h.part_nn _ i)
  have hneg0 : ∑ i ∈ negs s, s i ≤ 0 :=
    Finset.sum_nonpos (fun i hi => (mem_negs.mp hi).le)
  have hz1 : (0 : ℤ) ≤ #(zers s) := by positivity
  have hp1 : (0 : ℤ) ≤ #(poss s) := by positivity
  rw [hz0] at hSs
  have hm := h.hm
  rw [hcard] at hm
  generalize ∑ i ∈ negs s, ∑ x ∈ negs s, A i x = eUU at *
  generalize ∑ i ∈ negs s, ∑ x ∈ zers s, A i x = eUZ at *
  generalize ∑ i ∈ poss s, ∑ x ∈ negs s, A i x = E at *
  generalize ∑ i ∈ poss s, s i * ∑ x ∈ negs s, A i x = F at *
  generalize ∑ i ∈ poss s, s i * ∑ x ∈ zers s, A i x = G at *
  generalize ∑ i ∈ negs s, s i * ∑ x ∈ negs s, A i x = F' at *
  generalize ∑ i ∈ negs s, s i * ∑ x ∈ zers s, A i x = G' at *
  generalize ∑ i ∈ poss s, s i = SP at *
  generalize ∑ i ∈ negs s, s i = SN at *
  generalize ∑ i, s i = S at *
  generalize (#(negs s) : ℤ) = n at *
  generalize (#(poss s) : ℤ) = p at *
  generalize (#(zers s) : ℤ) = z at *
  generalize hb : c * r = b at *
  have hQ := h.hQ
  rw [hb] at hQ
  exact cap_linear b c r Q n p z E F G F' G' eUU eUZ SP SN hb.symm h.hc h.hr n1 n2 hQ hm hn1 hz1 hp1
    hUU0 hUZ0 hneg0 (by linarith) (by linarith) (by linarith) hUZ hUU hUd hFE hFG hEE

end Ctx

end Erdos558Completion
