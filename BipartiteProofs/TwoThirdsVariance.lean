module

public import BipartiteProofs.TwoThirdsRows
public import BipartiteProofs.TwoThirdsNumbers
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# The signed variance bound

Centre the degrees into W at Qw/m. Scaling first by m avoids division.
The term H in the second moment accounts for the diagonal of the pair count.
-/

namespace Erdos558TwoThirds

open Finset

variable {V : Type*} [Fintype V]

private lemma centred_bound (f : V → ℤ) (P : Finset V) (m Q w c b H g : ℤ)
    (hcard : (Fintype.card V : ℤ) = m) (hm : 0 < m)
    (hp : m = w + (#P : ℤ)) (hc : c * m = Q ^ 2 - Q + c - b)
    (hd : ∑ i, f i = Q * w + H)
    (h2 : ∑ i, f i ^ 2 ≤ Q * w + H + c * (w ^ 2 - w))
    (hg : g = w * ((Q + b - c) * #P - b * m) - (2 * Q * w - m) * H) :
    0 ≤ g ∧ (m * ∑ i ∈ P, f i - Q * w * #P) ^ 2 ≤ (#P : ℤ) * m * g := by
  let F := fun i => m * f i - Q * w
  have hvar : ∑ i, F i ^ 2 ≤ m * g := by
    have he : ∀ i, F i ^ 2 = m ^ 2 * f i ^ 2 - (2 * m * Q * w) * f i + (Q * w) ^ 2 :=
      fun i => by unfold F; ring
    rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
    rw [hg, show (#P : ℤ) = m - w by omega]
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg m),
      congrArg (fun y => m * w ^ 2 * y) hc]
  have h0 : 0 ≤ ∑ i, F i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum : ∑ i ∈ P, F i = m * ∑ i ∈ P, f i - Q * w * #P := by
    unfold F
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (#P : ℤ)]
  refine ⟨nonneg_of_mul_nonneg_right (h0.trans hvar) hm, ?_⟩
  rw [← hsum, mul_assoc]
  refine (sq_sum_le_card_mul_sum_sq (s := P) (f := F)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)) hvar

namespace Ctx

variable [DecidableEq V] {A : V → V → ℤ} {c r Q : ℤ}

/-- The two-path estimate forbids a unit lower bound on all the zero rows. -/
theorem zero_rows (h : Ctx A c r Q) (k : ℤ) (hQ : Q = c * k + 1) (h6 : 6 * r ≤ k)
    (hkr : 9 * (c * r) * r ^ 2 ≤ k ^ 2) (hm : 0 < (Fintype.card V : ℤ))
    (hs : k * ∑ i, sv Q A i ≤ r * (Fintype.card V : ℤ))
    (hz : ∀ x, sv Q A x = 0 → 1 ≤ ∑ j, defect c Q A x j) : False := by
  let s := sv Q A
  let W := low s
  let m : ℤ := Fintype.card V
  let w : ℤ := #W
  let p : ℤ := #(poss s)
  let b := c * r
  let g := w * ((Q + b - c) * p - b * m) - (2 * Q * w - m) * excess s
  have hw : w = (#(negs s) : ℤ) + #(zers s) := by
    unfold w W low
    rw [Finset.card_union_of_disjoint (disjoint_nz s), Nat.cast_add]
  have hmw : m = w + p := by
    have hcard := split3 s (fun _ => (1 : ℤ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hcard
    unfold m p
    linarith only [hw, hcard]
  have hd : ∑ i, d A W i = Q * w + excess s := by
    rw [h.incidence, sum_low, sub_neg_eq_add]
  have h2 : ∑ i, d A W i ^ 2 ≤ Q * w + excess s + c * (w ^ 2 - w) := by
    have hpair := h.pair_count Finset.univ W
    rw [Finset.sum_comm (s := W)] at hpair
    rw [← hd]
    exact hpair
  have hcm : c * m = Q ^ 2 - Q + c - b := by
    unfold m b
    rw [h.hm]
    ring
  obtain ⟨hg0, hT⟩ := centred_bound (d A W) (poss s) m Q w c b (excess s) g
    rfl hm hmw hcm hd h2 rfl
  have hr := h.hr
  have hc := h.hc
  have hcb : c ≤ b := by unfold b; nlinarith only [hr, hc]
  have hb : 2 ≤ b := hc.trans hcb
  have hq : 6 * b + 1 ≤ Q := h.hQ
  exact signed_contradiction Q b c k r m (∑ i, s i) p (#(negs s)) (#(zers s)) w (excess s) g
    (∑ i ∈ poss s, d A W i) hc hb hr h6 hq (by unfold b; rw [hQ]; ring)
    (by omega) hm hkr hs (by unfold p; positivity) (by positivity) (by positivity)
    (card_negs s) hw hmw (h.support hb) rfl hg0 hT (h.mass hz)

end Ctx

end Erdos558TwoThirds
