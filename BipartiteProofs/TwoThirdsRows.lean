module

public import BipartiteProofs.TwoThirdsBasics

@[expose] public section

/-!
# The two weighted incidence estimates

U consists of the negative deficits. Taking I = U controls the size of the
positive support. Taking I = U ∪ Z bounds the defect mass on zero rows.
-/

namespace Erdos558TwoThirds

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def excess (s : V → ℤ) : ℤ := -∑ i ∈ negs s, s i

def low (s : V → ℤ) : Finset V := negs s ∪ zers s

def d (A : V → V → ℤ) (I : Finset V) (i : V) := ∑ x ∈ I, A i x

omit [DecidableEq V] in
lemma disjoint_nz (s : V → ℤ) : Disjoint (negs s) (zers s) := by
  refine Finset.disjoint_left.mpr (fun _ hn hz => ?_)
  exact (mem_negs.mp hn).ne (mem_zers.mp hz)

lemma sum_low (s : V → ℤ) : ∑ i ∈ low s, s i = -excess s := by
  rw [low, Finset.sum_union (disjoint_nz s), Finset.sum_eq_zero
    (show ∀ i ∈ zers s, s i = 0 from fun _ hi => mem_zers.mp hi), add_zero, excess, neg_neg]

omit [DecidableEq V] in
lemma sum_poss (s : V → ℤ) : ∑ i ∈ poss s, s i = ∑ i, s i + excess s := by
  have h := split3 s s
  have hz : ∑ i ∈ zers s, s i = 0 := Finset.sum_eq_zero (fun _ hi => mem_zers.mp hi)
  unfold excess
  linarith

omit [DecidableEq V] in
lemma card_negs (s : V → ℤ) : (#(negs s) : ℤ) ≤ excess s := by
  have h : ∑ _i ∈ negs s, (1 : ℤ) ≤ ∑ i ∈ negs s, -s i :=
    Finset.sum_le_sum (fun i hi => by have := mem_negs.mp hi; omega)
  simpa [excess] using h

namespace Ctx

variable {A : V → V → ℤ} {c r Q : ℤ}

omit [DecidableEq V] in
lemma incidence (h : Ctx A c r Q) (I : Finset V) :
    ∑ i, d A I i = Q * (#I : ℤ) - ∑ i ∈ I, sv Q A i := by
  unfold d
  rw [Finset.sum_comm]
  have h1 : ∀ x, ∑ i, A i x = Q - sv Q A x := by
    intro x
    rw [Finset.sum_congr rfl (fun i _ => h.sym i x)]
    unfold sv
    ring
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_comm Q]

omit [DecidableEq V] in
lemma weight_bound (h : Ctx A c r Q) (I : Finset V) (B : ℤ) (hB : Q - 2 ≤ B) :
    ∑ i ∈ I, ∑ j, A i j * sv Q A j ≤
      ∑ i ∈ poss (sv Q A), d A I i + B * (∑ i, sv Q A i + excess (sv Q A) - #(poss (sv Q A))) := by
  rw [h.swap_weight, ← sum_poss]
  set s := sv Q A
  change ∑ j, s j * d A I j ≤ _
  rw [split3 s]
  have hn : ∑ i ∈ negs s, s i * d A I i ≤ 0 :=
    Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonpos_of_nonneg
      (mem_negs.mp hi).le (h.part_nn I i))
  have hz : ∑ i ∈ zers s, s i * d A I i = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [mem_zers.mp hi, zero_mul])
  have hp : ∑ i ∈ poss s, s i * d A I i ≤ ∑ i ∈ poss s, (d A I i + B * (s i - 1)) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hs := mem_poss.mp hi
    by_cases he : s i = 1
    · simp [he]
    have hu : d A I i ≤ ∑ j, A i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => h.nn i j)
    have ht : s i = Q - ∑ j, A i j := rfl
    have hle : d A I i ≤ B := by omega
    linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ s i - 1 by omega)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hp
  linarith only [hn, hz, hp]

lemma row_sum_bound (h : Ctx A c r Q) (I : Finset V) (B : ℤ) (hB : Q - 2 ≤ B) :
    ∑ i ∈ I, ∑ j, defect c Q A i j ≤ Q * ∑ i ∈ I, sv Q A i +
      (∑ i ∈ poss (sv Q A), d A I i + B * (∑ i, sv Q A i + excess (sv Q A) - #(poss (sv Q A)))) -
      (#I : ℤ) * (c * r) := by
  rw [Finset.sum_congr rfl (fun i _ => h.row i), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  linarith only [h.weight_bound I B hB]

lemma support (h : Ctx A c r Q) (hb : 2 ≤ c * r) :
    (#(poss (sv Q A)) : ℤ) ≤ ∑ i, sv Q A i + #(negs (sv Q A)) := by
  have hu := h.row_sum_bound (negs (sv Q A)) (Q - 2) le_rfl
  have hl := Finset.sum_le_sum (s := negs (sv Q A)) (fun i _ => h.cap_row_ge i)
  have he := h.incidence (negs (sv Q A))
  set s := sv Q A
  have hx : ∑ i ∈ poss s, d A (negs s) i ≤ ∑ i, d A (negs s) i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h.part_nn _ i)
  have hbn := mul_le_mul_of_nonneg_left hb (show (0 : ℤ) ≤ #(negs s) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < Q - 2 by have := h.hQ; omega)
  unfold excess at hu
  linarith only [hu, hl, he, hx, hbn]

lemma mass (h : Ctx A c r Q) (hz : ∀ x, sv Q A x = 0 → 1 ≤ ∑ j, defect c Q A x j) :
    (#(zers (sv Q A)) : ℤ) ≤ Q * ∑ i, sv Q A i - c * r * #(low (sv Q A)) +
      excess (sv Q A) - Q * #(poss (sv Q A)) +
      ∑ i ∈ poss (sv Q A), d A (low (sv Q A)) i := by
  have hu := h.row_sum_bound (low (sv Q A)) Q (by omega)
  rw [sum_low] at hu
  set s := sv Q A
  have he : ∑ i ∈ low s, ∑ j, defect c Q A i j =
      ∑ i ∈ negs s, ∑ j, defect c Q A i j + ∑ i ∈ zers s, ∑ j, defect c Q A i j :=
    Finset.sum_union (disjoint_nz s)
  have hl := Finset.sum_le_sum (s := negs s) (fun i _ => h.cap_row_ge i)
  have hzl : ∑ _i ∈ zers s, (1 : ℤ) ≤ ∑ i ∈ zers s, ∑ j, defect c Q A i j :=
    Finset.sum_le_sum (fun i hi => hz i (mem_zers.mp hi))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hzl
  have hneg : ∑ i ∈ negs s, sv Q A i = -excess s := by simp [excess, s]
  linarith only [hu, he, hl, hzl, hneg]

end Ctx

end Erdos558TwoThirds
