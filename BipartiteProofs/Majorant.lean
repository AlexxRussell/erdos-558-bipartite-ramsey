module

public import BipartiteProofs.Cubic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Erdos558K3t

noncomputable def majorant (y B C w : ℝ) : ℝ :=
  y * w + B * (1 - w) + C * (w - 1) ^ 2

/-- Monotonicity up to a sufficiently large endpoint, even for negative inputs. -/
lemma cubic_le_endpoint {u v : ℝ} (hu : u ≤ v) (hv : 2 ≤ v) :
    cubic u ≤ cubic v := by
  have hp : 0 ≤ u ^ 2 + u * v + v ^ 2 - 1 := by
    nlinarith [sq_nonneg (u + v / 2)]
  unfold cubic
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hp]

/-- A uniform lower bound by completing the square on the left of one. -/
lemma majorant_lower {y B C : ℝ} (hy : 3 ≤ y) (hB : 0 ≤ B) (hBy : B ≤ y)
    (hC : y ≤ C) (w : ℝ) : 3 * y / 4 ≤ majorant y B C w := by
  unfold majorant
  have hquad := mul_le_mul_of_nonneg_right hC (sq_nonneg (w - 1))
  rcases le_total w 1 with hw | hw
  · linarith only [hquad, mul_nonneg hB (sub_nonneg.mpr hw),
      mul_nonneg (show 0 ≤ y by linarith) (sq_nonneg (w - 1 / 2))]
  · linarith only [hy, mul_nonneg (sub_nonneg.mpr hBy) (sub_nonneg.mpr hw),
      mul_nonneg (show 0 ≤ C by linarith) (sq_nonneg (w - 1))]

/-- On the lower half use endpoint bounds. This also covers an isolated root. -/
lemma majorant_small {X y R h w : ℝ} (hX : 4 ≤ X) (hy : 3 ≤ y) (hR : 0 ≤ R)
    (hgap : R * cubic X < cubic y) (hw : w ≤ 1 / 2) (hh : 3 * y / 4 ≤ h) :
    R * cubic (X * w) < cubic h := by
  have hlow : cubic y / 8 < cubic (3 * y / 4) := by
    have hpos : 0 < y * (19 * y ^ 2 - 40) :=
      mul_pos (by linarith) (by nlinarith)
    unfold cubic
    linarith only [hpos]
  calc
    _ ≤ R * cubic (X / 2) := mul_le_mul_of_nonneg_left
      (cubic_le_endpoint (by nlinarith) (by linarith)) hR
    _ ≤ R * (cubic X / 8) := mul_le_mul_of_nonneg_left (by unfold cubic; linarith) hR
    _ < cubic y / 8 := by linarith only [hgap]
    _ < cubic (3 * y / 4) := hlow
    _ ≤ cubic h := cubic_le_endpoint hh (by linarith)

/-- The choice of B removes the linear remainder at w = 1. -/
lemma majorant_identity {X y R B : ℝ} (C w : ℝ)
    (hB : B * (3 * y ^ 2 - 1) = 2 * (y - R * X)) :
    let h := majorant y B C w
    cubic h - R * cubic (X * w) =
      w ^ 3 * (cubic y - R * cubic X) +
      (w - 1) ^ 2 * (C * (3 * y ^ 2 * w ^ 2 - 1) - ((y - R * X) + B) * w - B) +
      (h - y * w) ^ 2 * (2 * y * w + h) := by
  dsimp only [majorant, cubic]
  linear_combination -(w - 1) * w ^ 2 * hB

lemma majorant_bracket {y E B C w : ℝ} (hy : 3 ≤ y) (hE : E ≤ y)
    (hB : B ≤ y) (hC : y ≤ C) (hw : 1 / 2 ≤ w) :
    0 ≤ C * (3 * y ^ 2 * w ^ 2 - 1) - (E + B) * w - B := by
  have hpoly : 0 ≤ 3 * y ^ 2 * w ^ 2 - 2 * w - 2 := by
    have h9 : 9 ≤ y ^ 2 := by nlinarith
    nlinarith only [hw, sq_nonneg (w - 1 / 2), mul_le_mul_of_nonneg_right h9 (sq_nonneg w)]
  linarith only [mul_nonneg (show 0 ≤ C by linarith) hpoly,
    mul_le_mul_of_nonneg_right (show E + B ≤ 2 * C by linarith) (show 0 ≤ w by linarith),
    hC, hB]

/-- The strict majorization holds for all real w. -/
lemma majorant_strict {X y R B C : ℝ} (hX : 4 ≤ X) (hy : 3 ≤ y)
    (hR : 0 ≤ R) (hgap : R * cubic X < cubic y)
    (hB : B * (3 * y ^ 2 - 1) = 2 * (y - R * X))
    (hB0 : 0 ≤ B) (hBy : B ≤ y) (hC : y ≤ C) (w : ℝ) :
    1 < majorant y B C w ∧ R * cubic (X * w) < cubic (majorant y B C w) := by
  have hl := majorant_lower hy hB0 hBy hC w
  refine ⟨by linarith, ?_⟩
  rcases le_total w (1 / 2) with hw | hw
  · exact majorant_small hX hy hR hgap hw hl
  have hw0 : 0 < w := by linarith
  have hE : y - R * X ≤ y := sub_le_self _ (mul_nonneg hR (by linarith))
  rw [← sub_pos, majorant_identity C w hB]
  refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (pow_pos hw0 3) (sub_pos.mpr hgap))
    (mul_nonneg (sq_nonneg _) (majorant_bracket hy hE hBy hC hw))) ?_
  exact mul_nonneg (sq_nonneg _) (by nlinarith)

end Erdos558K3t
