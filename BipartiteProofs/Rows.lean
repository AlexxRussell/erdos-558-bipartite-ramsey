module

public import BipartiteProofs.Rooted
public import BipartiteProofs.Parameters

@[expose] public section

namespace Erdos558K3t

open Finset SimpleGraph

/-- Tangent inequality at h valid down to z = -1. -/
lemma cubic_tangent {x h : ℝ} (hx : 0 ≤ x) (hh : 1 < h) :
    cubic h + (3 * h ^ 2 - 1) * (x - (1 + h)) ≤ cubic (x - 1) := by
  have hp := mul_nonneg (sq_nonneg (x - 1 - h)) (show 0 ≤ x - 1 + 2 * h by linarith)
  unfold cubic
  linarith only [hp]

lemma row_tangent {m : ℕ} (i : Fin (m + 1)) (c : Fin (m + 1) → ℕ)
    {h : ℝ} (hh : 1 < h)
    (hs : ∑ j ∈ univ.erase i, cubic ((c j : ℝ) - 1) < m * cubic h) :
    ∑ j ∈ univ.erase i, (c j : ℝ) < m * (1 + h) := by
  have hcard : (univ.erase i).card = m := by simp
  have hsum : ∑ j ∈ univ.erase i, (cubic h + (3 * h ^ 2 - 1) * ((c j : ℝ) - (1 + h))) <
      m * cubic h :=
    lt_of_le_of_lt (sum_le_sum fun j _ => cubic_tangent (Nat.cast_nonneg (c j)) hh) hs
  rw [sum_add_distrib, sum_const, hcard, nsmul_eq_mul, ← mul_sum, sum_sub_distrib,
    sum_const, hcard, nsmul_eq_mul] at hsum
  by_contra! hc
  linarith only [hsum, mul_nonneg (show 0 ≤ 3 * h ^ 2 - 1 by nlinarith) (sub_nonneg.mpr hc)]

/-- Summing over roots cancels exactly the degree quadratic in one color. -/
lemma graph_strict {t m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (hfree : K3tFree t G) {D L : ℝ}
    (hbound : ∀ d : ℝ, ∃ h : ℝ, 1 < h ∧
      ((t - 2 : ℕ) : ℝ) * cubic (d - 1) < m * cubic h ∧
      (m : ℝ) * (1 + h) = d * (d - 1) + L * (d - D)) :
    0 < ∑ i : Fin (m + 1), L * ((G.degree i : ℝ) - D) := by
  have hrow (i : Fin (m + 1)) :
      ∑ j ∈ univ.erase i, (codeg G i j : ℝ) <
      (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) + L * ((G.degree i : ℝ) - D) := by
    obtain ⟨h, hh, hc, heq⟩ := hbound (G.degree i)
    rw [← heq]
    exact row_tangent i (codeg G i) hh ((rooted_cubic G hfree i).trans_lt hc)
  have hsum := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hrow i)
  rw [codeg_sum, sum_add_distrib] at hsum
  linarith only [hsum]

/-- All linear deviations sum to zero since the colors partition each vertex star. -/
theorem force_copy {t k m : ℕ} (ha : 1 ≤ ((t - 2 : ℕ) : ℝ)) (hk : 2 ≤ (k : ℝ))
    (hm : (k : ℝ) ^ 2 * upperRoot (t - 2 : ℕ) k + k < m)
    (C : TopEdgeLabeling (Fin (m + 1)) (Fin k)) :
    ∃ c : Fin k, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph c := by
  obtain ⟨D, L, hD, hbound⟩ := uniform_majorant ha hk hm
  let : ∀ c : Fin k, DecidableRel (C.labelGraph c).Adj := fun _ => Classical.decRel _
  by_contra hno
  have hfree (c : Fin k) : K3tFree t (C.labelGraph c) := fun h => hno ⟨c, h⟩
  have hk' : 2 ≤ k := by exact_mod_cast hk
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hpos := sum_lt_sum_of_nonempty hne
    (fun c _ => graph_strict (C.labelGraph c) (hfree c) hbound)
  rw [sum_const_zero, sum_comm] at hpos
  have hz (i : Fin (m + 1)) :
      (∑ c : Fin k, L * (((C.labelGraph c).degree i : ℝ) - D)) = 0 := by
    rw [← mul_sum, sum_sub_distrib, color_degree_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hD, sub_self, mul_zero]
  simp_rw [hz, sum_const_zero] at hpos
  exact lt_irrefl _ hpos

end Erdos558K3t
