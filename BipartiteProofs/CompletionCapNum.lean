module

public import Mathlib.Tactic

@[expose] public section

/-!
# Vertex completion, Section 7: integer arithmetic for the degree cap
-/

namespace Erdos558Completion

lemma cap_num_a (b c r Q m : ℤ) (hb : b = c * r) (hc : 2 ≤ c)
    (hb2 : 2 ≤ b) (hbQ : 32 * b ≤ Q) (hQ : 16 * b ^ 2 ≤ Q)
    (hm : c * m = Q ^ 2 - Q - c * (r - 1)) :
    4 * ((b + 1) * (r * Q) + b * (r - 1)) ≤ m ∧ 5 * (r * Q) ≤ m := by
  have h2 : (16 * b ^ 2) * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hQ (by linarith)
  have h3 : (32 * b) * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hbQ (by linarith)
  have h4 : 64 * Q ≤ Q * Q := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : 0 ≤ b * c := by positivity
  constructor
  · have h1 : c * (4 * ((b + 1) * (r * Q) + b * (r - 1))) =
        4 * ((b + 1) * b * Q + b * (b - c)) := by rw [hb]; ring
    refine le_of_mul_le_mul_left ?_ (show 0 < c by linarith)
    rw [h1, hm]; linarith
  · have h1 : c * (5 * (r * Q)) = 5 * (b * Q) := by rw [hb]; ring
    refine le_of_mul_le_mul_left ?_ (show 0 < c by linarith)
    rw [h1, hm]; linarith

lemma cap_num_b (c Q m n p E : ℤ) (hc : 2 ≤ c) (hQ : 64 ≤ Q) (hm0 : 0 ≤ m)
    (hcm : c * m ≤ Q ^ 2) (hn : 1 ≤ n) (hpm : 5 * p ≤ 3 * m)
    (hEl : 18 * (Q * n) + 15 * m ≤ 20 * E)
    (hE2 : E ^ 2 ≤ p * (E + c * n ^ 2)) : False := by
  have hQn1 : 1 ≤ Q * n := by nlinarith
  have hE0 : 0 ≤ E := by linarith
  have h1 : (5 * p) * E ≤ (3 * m) * E := mul_le_mul_of_nonneg_right hpm hE0
  have h21 : 0 ≤ c * n ^ 2 := by positivity
  have h2 : (5 * p) * (c * n ^ 2) ≤ (3 * m) * (c * n ^ 2) := mul_le_mul_of_nonneg_right hpm h21
  have h22 : (c * m) * (3 * n ^ 2) ≤ Q ^ 2 * (3 * n ^ 2) :=
    mul_le_mul_of_nonneg_right hcm (by positivity)
  have h4 : 9 * (Q * n) ≤ 2 * (5 * E - 3 * m) := by linarith
  have h5 : 9 * (Q * n) ≤ 10 * E := by linarith
  have h6 : (9 * (Q * n)) * (9 * (Q * n)) ≤ (10 * E) * (2 * (5 * E - 3 * m)) :=
    mul_le_mul h5 h4 (by linarith) (by linarith)
  have h7 : 1 ≤ (Q * n) * (Q * n) := by nlinarith
  linarith

lemma cap_linear (b c r Q n p z E F G F' G' eUU eUZ SP SN : ℤ) (hb : b = c * r) (hc : 2 ≤ c)
    (hr : 1 ≤ r) (hb2 : 2 ≤ b) (hbQ : 32 * b ≤ Q) (hQ : 16 * b ^ 2 ≤ Q)
    (hm : c * (n + p + z) = Q ^ 2 - Q - c * (r - 1)) (hn : 1 ≤ n) (hz : 0 ≤ z) (hp0 : 0 ≤ p)
    (hUU0 : 0 ≤ eUU) (hUZ0 : 0 ≤ eUZ) (hneg0 : SN ≤ 0)
    (hS : SN + SP ≤ r * Q)
    (hGZ : (b + 1) * z ≤ G' + G) (hGU : b * n - (Q - 1) * SN ≤ F' + F)
    (hUZ : G' ≤ -eUZ) (hUU : F' ≤ -eUU)
    (hUd : eUU + E + eUZ = Q * n - SN)
    (hFE : F - E ≤ (Q - 2) * (SP - p)) (hFG : F + G ≤ (Q - 1) * SP)
    (hEE : E ^ 2 ≤ p * (E + c * n ^ 2)) : False := by
  have hpS : (Q - 2) * (p - (SN + SP)) ≤ (Q - b) * n := by linarith
  have hbn : 0 ≤ (b - 2) * n := mul_nonneg (by linarith) (by linarith)
  have hpn : p ≤ (SN + SP) + n := by
    have h1 : (Q - 2) * (p - (SN + SP)) ≤ (Q - 2) * n := by linarith
    have := le_of_mul_le_mul_left h1 (by linarith)
    linarith
  have h7 : (b + 1) * p ≤ (b + 1) * ((SN + SP) + n) :=
    mul_le_mul_of_nonneg_left hpn (by linarith)
  have h8 : (Q + b) * (SN + SP) ≤ (Q + b) * (r * Q) :=
    mul_le_mul_of_nonneg_left hS (by linarith)
  have hbm : b * (n + p + z) = r * (Q ^ 2 - Q) - b * (r - 1) := by
    have : b * (n + p + z) = r * (c * (n + p + z)) := by rw [hb]; ring
    rw [this, hm, hb]; ring
  have hE : (Q - b - 2) * n + (n + p + z) - (b + 1) * (r * Q) - b * (r - 1) ≤ E := by linarith
  obtain ⟨ha, hb5⟩ := cap_num_a b c r Q (n + p + z) hb hc hb2 hbQ hQ hm
  have hQn : 0 ≤ (Q - 10 * (b + 2)) * n := mul_nonneg (by linarith) (by linarith)
  have hcr : 0 ≤ c * (r - 1) := mul_nonneg (by linarith) (by linarith)
  exact cap_num_b c Q (n + p + z) n p E hc (by linarith) (by linarith) (by rw [hm]; linarith) hn
    (by linarith) (by linarith) hEE

end Erdos558Completion
