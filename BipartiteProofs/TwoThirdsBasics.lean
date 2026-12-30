module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# Defect identities for the uniform two-thirds bound

Defect matrix `B = L I + c J - A^2`, its row sums, the commutator identity, parity of
symmetric double sums and the ordered pair count for sets of neighbourhoods.
-/

namespace Erdos558TwoThirds

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The defect matrix `(Q - c) I + c J - C^2`. -/
def defect (c Q : ℤ) (C : V → V → ℤ) (i j : V) : ℤ :=
  (if i = j then Q - c else 0) + c - ∑ l, C i l * C l j

/-- The row deficit `Q - (C 1)_i`. -/
def sv (Q : ℤ) (C : V → V → ℤ) (i : V) : ℤ := Q - ∑ j, C i j

/-- Graph and order assumptions for the signed count. -/
structure Ctx (A : V → V → ℤ) (c r Q : ℤ) : Prop where
  hc : 2 ≤ c
  hr : 1 ≤ r
  hQ : 6 * (c * r) + 1 ≤ Q
  hm : c * (Fintype.card V : ℤ) = Q ^ 2 - Q - c * (r - 1)
  sym : ∀ i j, A i j = A j i
  bin : ∀ i j, A i j = 0 ∨ A i j = 1
  diag : ∀ i, A i i = 0
  cod : ∀ i j, i ≠ j → ∑ l, A i l * A l j ≤ c

lemma sum_mul_defect (c Q : ℤ) (C : V → V → ℤ) (i j : V) :
    ∑ l, C i l * defect c Q C l j =
      (Q - c) * C i j + c * ∑ l, C i l - ∑ l, ∑ k, C i l * C l k * C k j := by
  have h : ∀ l, C i l * defect c Q C l j =
      (if l = j then (Q - c) * C i l else 0) + c * C i l - ∑ k, C i l * C l k * C k j := by
    intro l
    have h2 : ∑ k, C i l * C l k * C k j = C i l * ∑ k, C l k * C k j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h2]; unfold defect; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ← Finset.mul_sum]
  simp

lemma sum_defect_mul (c Q : ℤ) (C : V → V → ℤ) (i j : V) :
    ∑ l, defect c Q C i l * C l j =
      (Q - c) * C i j + c * ∑ l, C l j - ∑ l, ∑ k, C i l * C l k * C k j := by
  have h : ∀ l, defect c Q C i l * C l j =
      (if i = l then (Q - c) * C l j else 0) + c * C l j - ∑ k, C i k * C k l * C l j := by
    intro l
    have h2 : ∑ k, C i k * C k l * C l j = (∑ k, C i k * C k l) * C l j := by
      rw [Finset.sum_mul]
    rw [h2]; unfold defect; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, ← Finset.mul_sum, Finset.sum_comm (f := fun l k => C i k * C k l * C l j)]
  simp

/-- Commutator identity (1). -/
lemma commutator (c Q : ℤ) (C : V → V → ℤ) (hsym : ∀ i j, C i j = C j i) (i j : V) :
    ∑ l, C i l * defect c Q C l j - ∑ l, defect c Q C i l * C l j =
      c * (sv Q C j - sv Q C i) := by
  rw [sum_mul_defect, sum_defect_mul]
  have h : ∑ l, C l j = ∑ l, C j l := Finset.sum_congr rfl (fun l _ => hsym l j)
  rw [h]; unfold sv; ring

/-- Row sums of the defect matrix. -/
lemma defect_row (c b Q : ℤ) (C : V → V → ℤ)
    (hm : c * (Fintype.card V : ℤ) = Q ^ 2 - Q + c - b) (i : V) :
    ∑ j, defect c Q C i j = Q * sv Q C i + ∑ j, C i j * sv Q C j - b := by
  unfold defect
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const,
    Finset.sum_comm]
  have h : ∀ l, ∑ j, C i l * C l j = Q * C i l - C i l * sv Q C l := by
    intro l; rw [← Finset.mul_sum]; unfold sv; ring
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : ∑ l, C i l = Q - sv Q C i := by unfold sv; ring
  rw [h2]
  simp only [Finset.mem_univ, if_true, Finset.card_univ, nsmul_eq_mul]
  linarith

lemma defect_symm (c Q : ℤ) (C : V → V → ℤ) (hsym : ∀ i j, C i j = C j i) (i j : V) :
    defect c Q C i j = defect c Q C j i := by
  unfold defect
  have h : ∑ l, C i l * C l j = ∑ l, C j l * C l i :=
    Finset.sum_congr rfl (fun l _ => by rw [hsym i l, hsym l j]; ring)
  rw [h]; simp only [eq_comm]

/-- A symmetric double sum is congruent to its diagonal modulo two. -/
lemma double_sum_parity [LinearOrder V] (f : V → V → ℤ) (hf : ∀ i j, f i j = f j i) :
    ∃ e : ℤ, ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * e := by
  refine ⟨∑ i, ∑ j, if i < j then f i j else 0, ?_⟩
  have h : ∀ i j, f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
      (if j < i then f j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt, hf i j]
  have h3 : ∑ i, ∑ j, (if j < i then f j i else 0) = ∑ i, ∑ j, if i < j then f i j else 0 :=
    Finset.sum_comm
  calc ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i = j then f i j else 0) + (if i < j then f i j else 0) +
      (if j < i then f j i else 0)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h i j))
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [h3]; ring

namespace Ctx

variable {A : V → V → ℤ} {c r Q : ℤ}

omit [DecidableEq V] in
lemma nn (h : Ctx A c r Q) (i j : V) : 0 ≤ A i j := by
  rcases h.bin i j with h | h <;> omega

omit [DecidableEq V] in
lemma le_one (h : Ctx A c r Q) (i j : V) : A i j ≤ 1 := by
  rcases h.bin i j with h | h <;> omega

omit [DecidableEq V] in
lemma sq_eq (h : Ctx A c r Q) (i j : V) : A i j * A i j = A i j := by
  rcases h.bin i j with h | h <;> simp [h]

lemma defect_diag (h : Ctx A c r Q) (i : V) : defect c Q A i i = sv Q A i := by
  unfold defect sv
  have : ∑ l, A i l * A l i = ∑ l, A i l :=
    Finset.sum_congr rfl (fun l _ => by rw [h.sym l i, h.sq_eq])
  rw [this]; simp

lemma defect_off (h : Ctx A c r Q) {i j : V} (hij : i ≠ j) :
    0 ≤ defect c Q A i j ∧ defect c Q A i j ≤ c := by
  unfold defect
  have h1 := h.cod i j hij
  have h2 : 0 ≤ ∑ l, A i l * A l j :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (h.nn i l) (h.nn l j))
  simp only [hij, if_false]; constructor <;> linarith

lemma row (h : Ctx A c r Q) (i : V) :
    ∑ j, defect c Q A i j = Q * sv Q A i + ∑ j, A i j * sv Q A j - c * r :=
  defect_row c (c * r) Q A (by rw [h.hm]; ring) i

/-- Ordered pair count: for finite sets `I`, `J`. -/
lemma pair_count (h : Ctx A c r Q) (I J : Finset V) :
    ∑ i ∈ I, (∑ w ∈ J, A i w) ^ 2 ≤
      ∑ w ∈ J, ∑ i ∈ I, A i w + c * ((#J : ℤ) ^ 2 - #J) := by
  have h1 : ∑ i ∈ I, (∑ w ∈ J, A i w) ^ 2 =
      ∑ w ∈ J, ∑ w' ∈ J, ∑ i ∈ I, A i w * A i w' := by
    calc ∑ i ∈ I, (∑ w ∈ J, A i w) ^ 2 = ∑ i ∈ I, ∑ w ∈ J, ∑ w' ∈ J, A i w * A i w' :=
          Finset.sum_congr rfl (fun i _ => by rw [sq, Finset.sum_mul_sum])
      _ = ∑ w ∈ J, ∑ i ∈ I, ∑ w' ∈ J, A i w * A i w' := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
  have h2 : ∀ w ∈ J, ∀ w' ∈ J, ∑ i ∈ I, A i w * A i w' ≤
      (if w = w' then ∑ i ∈ I, A i w - c else 0) + c := by
    intro w _ w' _
    by_cases hw : w = w'
    · subst hw
      rw [Finset.sum_congr rfl (fun i _ => h.sq_eq i w)]; simp
    · simp only [hw, if_false, zero_add]
      calc ∑ i ∈ I, A i w * A i w' ≤ ∑ i, A i w * A i w' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => mul_nonneg (h.nn _ _) (h.nn _ _))
        _ = ∑ i, A w i * A i w' := Finset.sum_congr rfl (fun i _ => by rw [h.sym i w])
        _ ≤ c := h.cod w w' hw
  rw [h1]
  calc _ ≤ ∑ w ∈ J, ∑ w' ∈ J, ((if w = w' then ∑ i ∈ I, A i w - c else 0) + c) :=
        Finset.sum_le_sum (fun w hw => Finset.sum_le_sum (fun w' hw' => h2 w hw w' hw'))
    _ = ∑ w ∈ J, (∑ i ∈ I, A i w - c + (#J : ℤ) * c) := by
        refine Finset.sum_congr rfl (fun w hw => ?_)
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hw, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const]
        simp only [nsmul_eq_mul]; ring

omit [DecidableEq V] in
/-- Swap a weighted row sum over a set of rows. -/
lemma swap_weight (h : Ctx A c r Q) (I : Finset V) (f : V → ℤ) :
    ∑ x ∈ I, ∑ j, A x j * f j = ∑ j, f j * ∑ x ∈ I, A j x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by rw [h.sym x j]; ring)

end Ctx

/-- Vertices with negative, positive and zero value. -/
def negs (s : V → ℤ) : Finset V := Finset.univ.filter (fun i => s i < 0)
/-- Vertices with positive value. -/
def poss (s : V → ℤ) : Finset V := Finset.univ.filter (fun i => 0 < s i)
/-- Vertices with zero value. -/
def zers (s : V → ℤ) : Finset V := Finset.univ.filter (fun i => s i = 0)

omit [DecidableEq V] in
lemma mem_negs {s : V → ℤ} {i : V} : i ∈ negs s ↔ s i < 0 := by simp [negs]
omit [DecidableEq V] in
lemma mem_poss {s : V → ℤ} {i : V} : i ∈ poss s ↔ 0 < s i := by simp [poss]
omit [DecidableEq V] in
lemma mem_zers {s : V → ℤ} {i : V} : i ∈ zers s ↔ s i = 0 := by simp [zers]

omit [DecidableEq V] in
lemma split3 (s f : V → ℤ) :
    ∑ i, f i = ∑ i ∈ negs s, f i + ∑ i ∈ poss s, f i + ∑ i ∈ zers s, f i := by
  unfold negs poss zers
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases lt_trichotomy (s i) 0 with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

namespace Ctx

variable {A : V → V → ℤ} {c r Q : ℤ}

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

/-- On a zero-deficit row the sum restricted to neighbours is odd when cQ is odd. -/
lemma parity_row_zero [LinearOrder V] (h : Ctx A c r Q) (ho : Odd (c * Q))
    {x : V} (hx : sv Q A x = 0) : 1 ≤ ∑ j, defect c Q A x j := by
  let f : V → V → ℤ := fun i j => A x i * A i j * A j x
  obtain ⟨e, he⟩ := double_sum_parity f (by
    intro i j
    unfold f
    rw [h.sym x i, h.sym i j, h.sym j x]
    ring)
  have hd : ∑ i, f i i = 0 := Finset.sum_eq_zero (fun i _ => by simp [f, h.diag])
  rw [hd, zero_add] at he
  have hdegree : ∑ i, A x i = Q := sub_eq_zero.mp hx |>.symm
  have hE := sum_mul_defect c Q A x x
  rw [h.diag, hdegree, mul_zero, zero_add, he] at hE
  have hn : ∀ i, 0 ≤ defect c Q A i x := by
    intro i
    by_cases hi : i = x
    · subst i; rw [h.defect_diag, hx]
    · exact (h.defect_off hi).1
  have h0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (h.nn x i) (hn i))
  have hle : ∑ i, A x i * defect c Q A i x ≤ ∑ i, defect c Q A x i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [defect_symm c Q A h.sym x i]
    exact mul_le_of_le_one_left (hn i) (h.le_one x i)
  obtain ⟨a, ha⟩ := ho
  omega

end Ctx

end Erdos558TwoThirds
