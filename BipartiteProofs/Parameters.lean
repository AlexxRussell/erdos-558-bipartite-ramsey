module

public import BipartiteProofs.Majorant

@[expose] public section

namespace Erdos558K3t

noncomputable def upperRoot (a k : ℝ) : ℝ :=
  (a * k + 3 + Real.sqrt ((a * k + 3) ^ 2 - 4 * (a + 2))) / 2

/-- The discriminant exceeds the square of ak + 1 by 4a(k - 1). -/
lemma root_properties {a k : ℝ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    a * k + 2 < upperRoot a k ∧
    upperRoot a k * (a * k + 3 - upperRoot a k) = a + 2 ∧
    upperRoot a k < a * k + 3 := by
  let s := Real.sqrt ((a * k + 3) ^ 2 - 4 * (a + 2))
  have hp : (a * k + 1) ^ 2 < (a * k + 3) ^ 2 - 4 * (a + 2) := by
    linarith only [mul_pos (show 0 < a by linarith) (show 0 < k - 1 by linarith)]
  have hs : s ^ 2 = (a * k + 3) ^ 2 - 4 * (a + 2) :=
    Real.sq_sqrt ((sq_nonneg _).trans hp.le)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hlo : a * k + 1 < s := by
    by_contra! h
    linarith only [hp, hs, pow_le_pow_left₀ hs0 h 2]
  have hhi : s < a * k + 3 := by
    by_contra! h
    have hh : 0 ≤ a * k + 3 := by nlinarith
    linarith only [hs, ha, pow_le_pow_left₀ hh h 2]
  change a * k + 2 < (a * k + 3 + s) / 2 ∧
    (a * k + 3 + s) / 2 * (a * k + 3 - (a * k + 3 + s) / 2) = a + 2 ∧
    (a * k + 3 + s) / 2 < a * k + 3
  exact ⟨by linarith, by linarith, by linarith⟩

lemma root_gap {a k r : ℝ} (ha : 1 ≤ a) (hk : 2 ≤ k) (hr : upperRoot a k < r) :
    0 < r ^ 2 - (a * k + 3) * r + a + 2 := by
  obtain ⟨hl, he, _⟩ := root_properties ha hk
  have h : 0 < r + upperRoot a k - (a * k + 3) := by nlinarith
  linarith only [he, mul_pos (sub_pos.mpr hr) h]

/-- The strict gap at the mean factors through the quadratic defining the root. -/
lemma mean_gap {a k r m X : ℝ} (ha : 1 ≤ a) (hk : 2 ≤ k) (hr : upperRoot a k < r)
    (hX : X = k * r) (hm : m = k * (X + 1)) :
    a * cubic X < m * cubic (r - 1) := by
  have hl := (root_properties ha hk).1.trans hr
  have hx : 0 < X := by rw [hX]; exact mul_pos (by linarith) (by nlinarith)
  rw [← sub_pos, show m * cubic (r - 1) - a * cubic X =
      (X + 1) * X * (r ^ 2 - (a * k + 3) * r + a + 2) by
        rw [hm, hX]; unfold cubic; ring]
  exact mul_pos (mul_pos (by linarith) hx) (root_gap ha hk hr)

/-- The quadratic part equals the degree term up to a linear deviation. -/
lemma deviation_identity {m X y B C L w d : ℝ}
    (hy : m * (1 + y) = (X + 1) * X) (hC : m * C = X ^ 2)
    (hL : L * X = m * (y - B)) (hd : X * w = d - 1) :
    m * (1 + majorant y B C w) =
      d * (d - 1) + (L - (2 * X + 1)) * (d - (X + 1)) := by
  rw [show d = X * w + 1 by linarith]
  unfold majorant
  linear_combination hy + (w - 1) ^ 2 * hC - (w - 1) * hL

/-- One slope works for every degree and every color. -/
theorem uniform_majorant {a k m : ℝ} (ha : 1 ≤ a) (hk : 2 ≤ k)
    (hm : k ^ 2 * upperRoot a k + k < m) :
    ∃ D L : ℝ, k * D = m ∧ ∀ d : ℝ, ∃ h : ℝ, 1 < h ∧
      a * cubic (d - 1) < m * cubic h ∧
      m * (1 + h) = d * (d - 1) + L * (d - D) := by
  let r := (m - k) / k ^ 2
  let X := k * r
  let y := r - 1
  let R := a / m
  let C := X ^ 2 / m
  let B := 2 * (y - R * X) / (3 * y ^ 2 - 1)
  have hk0 : 0 < k := by linarith
  have hr : upperRoot a k < r := by
    apply (lt_div_iff₀ (pow_pos hk0 2)).mpr
    linarith only [hm]
  have hmX : m = k * (X + 1) := by
    dsimp only [X, r]
    field_simp
    ring
  have hrl := (root_properties ha hk).1.trans hr
  have hr4 : 4 < r := by nlinarith
  have hy : 3 ≤ y := by unfold y; linarith
  have hx : 4 ≤ X := by unfold X; nlinarith
  have hxm : X ≤ m := by nlinarith only [hmX, hk, hx]
  have hm0 : 0 < m := by linarith
  have hR : 0 ≤ R := div_nonneg (by linarith) hm0.le
  have hRX : R * X ≤ y := by
    calc
      _ ≤ R * m := mul_le_mul_of_nonneg_left hxm hR
      _ = a := div_mul_cancel₀ _ hm0.ne'
      _ ≤ y := by unfold y; nlinarith
  have hC : y ≤ C := by
    apply (le_div_iff₀ hm0).mpr
    rw [hmX]
    unfold y X
    linarith only [mul_nonneg hk0.le (show 0 ≤ (k - 1) * r + 1 by nlinarith)]
  have hden : 0 < 3 * y ^ 2 - 1 := by nlinarith
  have hB : B * (3 * y ^ 2 - 1) = 2 * (y - R * X) := div_mul_cancel₀ _ hden.ne'
  have hB0 : 0 ≤ B := div_nonneg (by linarith) hden.le
  have hBy : B ≤ y := by
    apply (div_le_iff₀ hden).mpr
    linarith only [mul_nonneg hR (show 0 ≤ X by linarith),
      mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ y ^ 2 - 1 by nlinarith)]
  have hgap : R * cubic X < cubic y := by
    rw [show R = a / m from rfl, div_mul_eq_mul_div]
    apply (div_lt_iff₀ hm0).mpr
    rw [mul_comm (cubic y)]
    exact mean_gap ha hk hr rfl hmX
  refine ⟨X + 1, m * (y - B) / X - (2 * X + 1), hmX.symm, fun d => ?_⟩
  let w := (d - 1) / X
  have hx0 : X ≠ 0 := by linarith
  have hd : X * w = d - 1 := mul_div_cancel₀ _ hx0
  obtain ⟨hlo, hstrict⟩ := majorant_strict hx hy hR hgap hB hB0 hBy hC w
  refine ⟨majorant y B C w, hlo, ?_, ?_⟩
  · rw [hd] at hstrict
    have h := mul_lt_mul_of_pos_left hstrict hm0
    rwa [← mul_assoc, show m * R = a from mul_div_cancel₀ _ hm0.ne'] at h
  · apply deviation_identity _ (mul_div_cancel₀ _ hm0.ne') (div_mul_cancel₀ _ hx0) hd
    rw [hmX]
    unfold X y
    ring

end Erdos558K3t
