module

public import Mathlib.Tactic

@[expose] public section

/-!
# Integer estimates for the signed two-path count

The centred sum T and the variance numerator g are scaled by m. Cancelling
positive factors keeps the entire calculation over the integers.
-/

namespace Erdos558TwoThirds

/-- The small endpoint uses integrality of k when r = 1 and c = 3. -/
lemma six_mul_le (c k r : ℕ) (hc : 2 ≤ c) (hr : 1 ≤ r) (he : 3 ≤ c ∨ 2 ≤ r)
    (hkr : 9 * c * r ^ 3 ≤ k ^ 2) : 6 * r ≤ k := by
  by_cases hb : 4 ≤ c * r
  · have h := Nat.mul_le_mul_right (r ^ 2) hb
    nlinarith only [h, hkr]
  · have h : 2 * r ≤ c * r := Nat.mul_le_mul_right _ hc
    have hr1 : r = 1 := by omega
    subst r
    norm_num at hkr
    have hc3 : 3 ≤ c := by omega
    nlinarith

/-- Substitution of the support bound into the signed variance estimate. -/
private lemma variance_budget (Q b c k r m p w H g : ℤ)
    (hc : 2 ≤ c) (hb : 2 ≤ b) (hk : 0 < k) (hr : 0 < r)
    (hq : 6 * b + 1 ≤ Q) (hq' : Q * r = b * k + r)
    (ha : 0 ≤ Q + b - c) (hm : 0 < m) (hw : m ≤ 3 * w) (hwm : w ≤ m)
    (hH : 0 ≤ H) (hp : k * (p - H) ≤ r * m)
    (hg : g = w * ((Q + b - c) * p - b * m) - (2 * Q * w - m) * H)
    (hg0 : 0 ≤ g) :
    5 * k * H ≤ r * m ∧ k * g ≤ b * r * m ^ 2 ∧ b * m ≤ (Q + b - c) * p := by
  have hw0 : 0 < w := by omega
  have hcost : w * (Q + b - c + 5 * b) ≤ 2 * Q * w - m := by
    linarith only [hw, mul_le_mul_of_nonneg_left (show 6 * b + 3 ≤ Q + c by omega) hw0.le]
  have hlo : b * m ≤ (Q + b - c) * p := by
    have hd : 0 ≤ 2 * Q * w - m :=
      le_trans (mul_nonneg hw0.le (by omega)) hcost
    apply le_of_mul_le_mul_left _ hw0
    linarith only [hg0, hg, mul_nonneg hd hH]
  have hupper : g ≤ w * ((Q + b - c) * (p - H) - b * m - 5 * b * H) := by
    linarith only [hg, mul_le_mul_of_nonneg_right hcost hH]
  have hfactor : (Q + b - c) * r ≤ b * k + b * r := by
    linarith only [hq', mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) hr.le]
  have hscaled : k * ((Q + b - c) * (p - H) - b * m - 5 * b * H) ≤
      b * (r * m - 5 * k * H) := by
    linarith only [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_right hfactor hm.le]
  have hkg : k * g ≤ w * b * (r * m - 5 * k * H) := by
    linarith only [mul_le_mul_of_nonneg_left hupper hk.le, mul_le_mul_of_nonneg_left hscaled hw0.le]
  have hb0 : 0 < b := by omega
  refine ⟨?_, ?_, hlo⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hw0 hb0)
    linarith only [hkg, mul_nonneg hk.le hg0]
  · calc
      k * g ≤ w * b * (r * m - 5 * k * H) := hkg
      _ ≤ m * b * (r * m) := mul_le_mul (mul_le_mul_of_nonneg_right hwm hb0.le)
        (by linarith only [mul_nonneg hk.le hH]) (by
          apply nonneg_of_mul_nonneg_right ((mul_nonneg hk.le hg0).trans hkg) (mul_pos hw0 hb0))
        (mul_nonneg hm.le hb0.le)
      _ = _ := by ring

/-- Cauchy and the cubic hypothesis bound both error terms in the row sum. -/
private lemma row_errors (Q b c k r m p g T : ℤ)
    (hc : 2 ≤ c) (hb : 2 ≤ b) (hk : 0 < k) (hr : 0 < r)
    (hm : 0 < m) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hkr : 9 * b * r ^ 2 ≤ k ^ 2)
    (hpk : 5 * k * p ≤ 6 * r * m) (hgk : k * g ≤ b * r * m ^ 2)
    (hlo : b * m ≤ (Q + b - c) * p) (hT : T ^ 2 ≤ p * m * g) :
    25 * ((b * m - Q * p) * p) ≤ 4 * m ^ 2 ∧ 5 * T ≤ 2 * m ^ 2 := by
  have hb0 : 0 < b := by omega
  constructor
  · have hp2 : (5 * k * p) ^ 2 ≤ (6 * r * m) ^ 2 := pow_le_pow_left₀ (by positivity) hpk 2
    have hbp : 25 * (b * p ^ 2) ≤ 4 * m ^ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < k ^ 2 by positivity)
      linarith only [mul_le_mul_of_nonneg_left hp2 hb0.le,
        mul_le_mul_of_nonneg_right hkr (sq_nonneg m)]
    have hgap : b * m - Q * p ≤ b * p := by
      linarith only [hlo, mul_nonneg (show 0 ≤ c by omega) hp]
    linarith only [hbp, mul_le_mul_of_nonneg_right hgap hp]
  · have hprod : 5 * k * p * (k * g) ≤ 6 * r * m * (b * r * m ^ 2) :=
      mul_le_mul hpk hgk (by positivity) (by positivity)
    have hsq : 15 * T ^ 2 ≤ 2 * (m ^ 2) ^ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < k ^ 2 by positivity)
      linarith only [mul_le_mul_of_nonneg_right hprod hm.le,
        mul_le_mul_of_nonneg_right hkr (show 0 ≤ m ^ 4 by positivity),
        mul_le_mul_of_nonneg_left hT (sq_nonneg k)]
    by_contra! hbad
    have ht := pow_lt_pow_left₀ hbad (by positivity) (show 2 ≠ (0 : ℕ) by decide)
    linarith only [ht, hsq, sq_nonneg (m ^ 2)]

/-- If every zero row contributes at least one, the lower bound 23/30
on z/m contradicts the upper bound 19/25 from the row count. -/
theorem signed_contradiction (Q b c k r m S p n z w H g X : ℤ)
    (hc : 2 ≤ c) (hb : 2 ≤ b) (hr : 0 < r) (h6 : 6 * r ≤ k)
    (hq : 6 * b + 1 ≤ Q) (hq' : Q * r = b * k + r)
    (ha : 0 ≤ Q + b - c) (hm : 0 < m)
    (hkr : 9 * b * r ^ 2 ≤ k ^ 2) (hs : k * S ≤ r * m)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hz : 0 ≤ z) (hnH : n ≤ H)
    (hw : w = n + z) (hmw : m = w + p) (hsup : p ≤ S + n)
    (hg : g = w * ((Q + b - c) * p - b * m) - (2 * Q * w - m) * H)
    (hg0 : 0 ≤ g) (hT : (m * X - Q * w * p) ^ 2 ≤ p * m * g)
    (hmass : z ≤ Q * S - b * w + H - Q * p + X) : False := by
  have hk : 0 < k := by omega
  have hrm : 6 * (r * m) ≤ k * m := by
    linarith only [mul_le_mul_of_nonneg_right h6 hm.le]
  have hs6 : 6 * S ≤ m := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hs, hrm]
  have hpH : k * (p - H) ≤ r * m :=
    (mul_le_mul_of_nonneg_left (show p - H ≤ S by omega) hk.le).trans hs
  obtain ⟨hHk, hgk, hlo⟩ := variance_budget Q b c k r m p w H g hc hb hk hr hq hq' ha hm
    (by omega) (by omega) (by omega) hpH hg hg0
  have hpk : 5 * k * p ≤ 6 * r * m := by linarith only [hpH, hHk]
  have hH : 30 * H ≤ m := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hrm, hHk]
  have hlower : 23 * m ≤ 30 * z := by omega
  have hQS : 6 * (Q * S - b * m) ≤ m := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ Q by omega),
      congrArg (fun y => y * m) hq', hrm]
  obtain ⟨he1, he2⟩ := row_errors Q b c k r m p g (m * X - Q * w * p) hc hb hk hr hm hp
    hg0 hkr hpk hgk hlo hT
  have hbound : m * z ≤ m * (Q * S - b * m + H) + (b * m - Q * p) * p +
      (m * X - Q * w * p) := by
    refine (mul_le_mul_of_nonneg_left hmass hm.le).trans ?_
    rw [hmw]
    exact le_of_eq (by ring)
  have hupper : 25 * (m * z) ≤ 19 * m ^ 2 := by
    linarith only [hbound, he1, he2, mul_le_mul_of_nonneg_left hQS hm.le,
      mul_le_mul_of_nonneg_left hH hm.le]
  linarith only [hupper, mul_le_mul_of_nonneg_left hlower hm.le, mul_pos hm hm]

end Erdos558TwoThirds
