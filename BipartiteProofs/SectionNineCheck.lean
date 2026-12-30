module

public import BipartiteProofs.TwoThirdsNumbers
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Real constants in Section 9

This gives the square-root estimate in its original units alongside the
integer proof. In particular no use of b ≥ 4 is needed at r = 1, c = 3.
-/

namespace Erdos558TwoThirds

theorem section_nine_range (c k r : ℕ) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (he : 3 ≤ c ∨ 2 ≤ r) (hkr : 9 * c * r ^ 3 ≤ k ^ 2) :
    let b := (c : ℝ) * r
    let u := (r : ℝ) / k
    let x := u * Real.sqrt b
    2 ≤ b ∧ u ≤ 1 / 6 ∧ x ≤ 1 / 3 ∧
      x ^ 2 + x * Real.sqrt (1 - u) + u ^ 2 + 3 * u ≤ 35 / 36 ∧
      (u + x ^ 2) / (1 - u) + x / Real.sqrt (1 - u) <
        1 - u * (1 + u) / (1 - u) := by
  intro b u x
  have h6 := six_mul_le c k r hc hr he hkr
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hb : 2 ≤ b := by
    unfold b
    exact_mod_cast (show 2 ≤ c * r by nlinarith)
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hu : u ≤ 1 / 6 := by
    unfold u
    apply (div_le_div_iff₀ hk (by norm_num : (0 : ℝ) < 6)).mpr
    linarith only [show 6 * (r : ℝ) ≤ k by exact_mod_cast h6]
  have hx0 : 0 ≤ x := mul_nonneg hu0 (Real.sqrt_nonneg _)
  have hx2 : x ^ 2 ≤ 1 / 9 := by
    unfold x u
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ b), div_pow, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 9)).mpr
    unfold b
    linarith only [show 9 * (c : ℝ) * (r : ℝ) ^ 3 ≤ (k : ℝ) ^ 2 by exact_mod_cast hkr]
  have hx : x ≤ 1 / 3 := by nlinarith only [hx2]
  have hv : 0 < 1 - u := by linarith only [hu]
  have hv2 := Real.sq_sqrt hv.le
  have hv1 : Real.sqrt (1 - u) ≤ 1 := by nlinarith only [hv2, hu0]
  have hs : x ^ 2 + x * Real.sqrt (1 - u) + u ^ 2 + 3 * u ≤ 35 / 36 := by
    linarith only [hx2, hx, hu, mul_le_mul_of_nonneg_left hv1 hx0,
      pow_le_pow_left₀ hu0 hu 2]
  refine ⟨hb, hu, hx, hs, ?_⟩
  have hdiv : x / Real.sqrt (1 - u) = x * Real.sqrt (1 - u) / (1 - u) := by
    apply (div_eq_div_iff (Real.sqrt_pos.2 hv).ne' hv.ne').2
    linarith only [congrArg (fun y => x * y) hv2]
  rw [hdiv, ← add_div]
  rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hv]
  linarith only [hs]

/-- Divide the counts, variance and row mass by m. Here u = r/k, w = 1-p,
and H is the normalized negative mass. The assumptions are the support,
variance and row estimates of Sections 1 and 9 in these units. -/
theorem section_nine_mass (c b Q u S p n z w H V M : ℝ)
    (hc : 2 ≤ c) (hbc : c ≤ b) (hQ : Q * u = b + u)
    (hu : 0 < u) (hu6 : u ≤ 1 / 6) (hS : S ≤ u)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hz : 0 ≤ z) (hnH : n ≤ H)
    (hw : w = n + z) (hpw : p + w = 1) (hsup : p ≤ S + n)
    (hV : 0 ≤ V) (hv : V ≤ w * ((Q + b - c) * p - b - 2 * Q * H) + H)
    (hm : M ≤ Q * S - b + H + (b - Q * p) * p + Real.sqrt (p * V)) :
    let x := u * Real.sqrt b
    M ≤ (u + x ^ 2) / (1 - u) + x / Real.sqrt (1 - u) ∧
      1 - u * (1 + u) / (1 - u) ≤ z := by
  intro x
  have h1 : 0 < 1 - u := by linarith only [hu6]
  have hb : 0 < b := by linarith only [hc, hbc]
  have hq : 0 < Q := pos_of_mul_pos_left (hQ.symm ▸ add_pos hb hu) hu.le
  have ha : 0 < Q + b - c := by linarith only [hq, hbc]
  have hH := hn.trans hnH
  have hL : 0 < 1 + b - c := by linarith only [hbc]
  have h2w : 1 - u ≤ 2 * w := by linarith only [hsup, hS, hw, hpw, hz]
  have hw0 : 0 < w := by linarith only [h1, h2w]
  have hinv : 1 / w ≤ 2 / (1 - u) := by
    rw [div_le_div_iff₀ hw0 h1, one_mul]
    exact h2w
  have hinv3 : 1 / w ≤ 3 := hinv.trans ((div_le_iff₀ h1).2 (by linarith only [hu6]))
  let D := Q - b + c - 1 / w
  have hD : (1 - u) * (1 + b - c) < u * D := by
    unfold D
    linarith only [hc, hQ, hu6, mul_le_mul_of_nonneg_left hinv3 hu.le]
  have hD0 : 0 < D := pos_of_mul_pos_right ((mul_pos h1 hL).trans hD) hu.le
  have hv' : V ≤ w * ((1 + b - c) * u - D * H) := by
    have ht : p ≤ u + H := by linarith only [hsup, hS, hnH]
    have hi : w * (1 / w) = 1 := by field_simp
    unfold D
    linarith only [hv, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht ha.le) hw0.le,
      congrArg (fun y => w * y) hQ, congrArg (fun y => y * H) hi]
  have hbudget : D * H ≤ (1 + b - c) * u :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (hV.trans hv') hw0)
  have hVb : V ≤ b * u := by
    refine hv'.trans ((mul_le_of_le_one_left (sub_nonneg.mpr hbudget)
      (show w ≤ 1 by linarith only [hp, hpw])).trans ?_)
    linarith only [mul_nonneg hD0.le hH,
      mul_le_mul_of_nonneg_right (show 1 ≤ c by linarith only [hc]) hu.le]
  have hHu : H ≤ u ^ 2 / (1 - u) := by
    apply (le_div_iff₀ h1).2
    apply le_of_mul_le_mul_left _ hL
    linarith only [mul_le_mul_of_nonneg_right hD.le hH,
      mul_le_mul_of_nonneg_left hbudget hu.le]
  have hpu : p ≤ u / (1 - u) := by
    apply (le_div_iff₀ h1).2
    linarith only [(le_div_iff₀ h1).mp hHu,
      mul_le_mul_of_nonneg_right (show p ≤ u + H by linarith only [hsup, hS, hnH]) h1.le]
  have hlo : b ≤ (Q + b - c) * p := by
    have hi : w * (1 / w) = 1 := by field_simp
    have hcoef : 0 ≤ 2 * Q * w - 1 := by
      have hpos : 0 ≤ w * (D + (Q + b - c)) := mul_nonneg hw0.le (add_pos hD0 ha).le
      unfold D at hpos
      linarith only [hi, hpos]
    apply le_of_mul_le_mul_left _ hw0
    linarith only [hV, hv, mul_nonneg hcoef hH]
  have hmu : b - Q * p ≤ b * u := by
    have hu' : b - c ≤ (Q + b - c) * u := by
      linarith only [hQ, hu, hc, mul_nonneg (sub_nonneg.mpr hbc) hu.le]
    apply le_of_mul_le_mul_left _ ha
    linarith only [mul_le_mul_of_nonneg_left hlo hq.le, mul_le_mul_of_nonneg_left hu' hb.le]
  have hx : x ^ 2 = u ^ 2 * b := by unfold x; rw [mul_pow, Real.sq_sqrt hb.le]
  have hroot : Real.sqrt (p * V) ≤ x / Real.sqrt (1 - u) := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 h1)).2
    rw [← Real.sqrt_mul (mul_nonneg hp hV)]
    apply (Real.sqrt_le_iff).2
    refine ⟨by unfold x; positivity, ?_⟩
    rw [hx]
    linarith only [mul_le_mul ((le_div_iff₀ h1).mp hpu) hVb hV hu.le]
  constructor
  · refine hm.trans (add_le_add ?_ hroot)
    apply (le_div_iff₀ h1).2
    rw [hx]
    have hQS : Q * S - b ≤ u := by
      linarith only [hQ, mul_le_mul_of_nonneg_left hS hq.le]
    linarith only [mul_le_mul_of_nonneg_right hQS h1.le, (le_div_iff₀ h1).mp hHu,
      mul_le_mul hmu ((le_div_iff₀ h1).mp hpu) (mul_nonneg hp h1.le) (mul_nonneg hb.le hu.le)]
  · rw [sub_le_comm, le_div_iff₀ h1]
    have hz' : 1 - z ≤ p + H := by linarith only [hpw, hw, hnH]
    linarith only [mul_le_mul_of_nonneg_right hz' h1.le, (le_div_iff₀ h1).mp hpu,
      (le_div_iff₀ h1).mp hHu]

/-- The strict row-mass comparison in the stated range, including r = 1 for c ≥ 3. -/
theorem section_nine_strict (c k r : ℕ) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (he : 3 ≤ c ∨ 2 ≤ r) (hkr : 9 * c * r ^ 3 ≤ k ^ 2) :
    let b := (c : ℝ) * r
    let u := (r : ℝ) / k
    let Q := (c : ℝ) * k + 1
    ∀ S p n z w H V M : ℝ, S ≤ u → 0 ≤ p → 0 ≤ n → 0 ≤ z → n ≤ H →
      w = n + z → p + w = 1 → p ≤ S + n → 0 ≤ V →
      V ≤ w * ((Q + b - c) * p - b - 2 * Q * H) + H →
      M ≤ Q * S - b + H + (b - Q * p) * p + Real.sqrt (p * V) → M < z := by
  intro b u Q S p n z w H V M hS hp hn hz hnH hw hpw hsup hV hv hm
  obtain ⟨_, hu6, _, _, hgap⟩ := section_nine_range c k r hc hr he hkr
  have h6 := six_mul_le c k r hc hr he hkr
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hbc : (c : ℝ) ≤ b := by
    unfold b
    exact_mod_cast (show c ≤ c * r by nlinarith)
  have hQ : Q * u = b + u := by unfold Q u b; field_simp
  obtain ⟨hlo, hhi⟩ := section_nine_mass c b Q u S p n z w H V M (by exact_mod_cast hc)
    hbc hQ (by unfold u; positivity) hu6 hS hp hn hz hnH hw hpw hsup hV hv hm
  exact lt_of_le_of_lt hlo (lt_of_lt_of_le hgap hhi)

end Erdos558TwoThirds
