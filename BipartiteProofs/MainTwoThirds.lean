module

public import BipartiteProofs.CommonCoreK2t
public import BipartiteProofs.TwoThirdsVariance
public import BipartiteProofs.SectionNineCheck
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section

/-!
# Explicit uniform two-thirds saving for Erdős 558

For r positive and 9 c r³ ≤ k² the signed variance argument applies if
c ≥ 3 or r ≥ 2, with c ≥ 2 throughout. It forces a degree cap and rules out
the whole graph when c and ck + 1 are odd. At r = 0 use the common core.
-/

namespace Erdos558TwoThirds

open Finset SimpleGraph Erdos558Proof

/-- Integer adjacency matrix. -/
def adjZ {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i j : Fin m) : ℤ :=
  if G.Adj i j then 1 else 0

lemma adjZ_row {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i : Fin m) :
    ∑ j, adjZ G i j = G.degree i := by
  unfold adjZ
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  ext j; simp

lemma adjZ_sq {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i j : Fin m) :
    ∑ l, adjZ G i l * adjZ G l j = ((G.neighborFinset i ∩ G.neighborFinset j).card : ℤ) := by
  have h1 : ∀ l, adjZ G i l * adjZ G l j = if G.Adj i l ∧ G.Adj j l then 1 else 0 := by
    intro l
    unfold adjZ
    by_cases h1 : G.Adj i l <;> by_cases h2 : G.Adj j l <;> simp [h1, h2, G.adj_comm l j]
  rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_boole]
  congr 2
  ext l; simp

/-- A negative deficit or odd cQ would force all the zero rows to contribute. -/
theorem twothirds_graph (c k r m : ℕ) (hc : 2 ≤ c) (hr : 1 ≤ r) (he : 3 ≤ c ∨ 2 ≤ r)
    (hkr : 9 * c * r ^ 3 ≤ k ^ 2)
    (hm : (m : ℤ) = (k : ℤ) * ((c : ℤ) * k + 1) + 1 - r)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hFree : K2tFree c G)
    (hkS : (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * m) :
    (∀ v : Fin m, G.degree v ≤ c * k + 1) ∧ ¬Odd ((c : ℤ) * ((c : ℤ) * k + 1)) := by
  have h6 : 6 * (r : ℤ) ≤ k := by exact_mod_cast six_mul_le c k r hc hr he hkr
  have hctx : Ctx (adjZ G) c r ((c : ℤ) * k + 1) := by
    refine ⟨by exact_mod_cast hc, by exact_mod_cast hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left h6 (Int.natCast_nonneg c)]
    · rw [Fintype.card_fin, hm]; ring
    · intro i j; unfold adjZ; simp only [G.adj_comm i j]
    · intro i j; unfold adjZ; split_ifs <;> simp
    · intro i; unfold adjZ; simp
    · intro i j hij; rw [adjZ_sq]; exact_mod_cast hFree i j hij
  have hsv : ∀ i, sv ((c : ℤ) * k + 1) (adjZ G) i = sVal G (c * k) i := by
    intro i; unfold sv sVal; rw [adjZ_row]; push_cast; ring
  have hcube : 9 * ((c : ℤ) * r) * (r : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 := by
    have h1 : 9 * (c : ℤ) * (r : ℤ) ^ 3 ≤ (k : ℤ) ^ 2 := by exact_mod_cast hkr
    linarith only [h1]
  have hm0 : (0 : ℤ) < Fintype.card (Fin m) := by
    rw [Fintype.card_fin, hm]
    linarith only [h6, Int.natCast_nonneg r, show 0 ≤ (k : ℤ) * ((c : ℤ) * k) by positivity]
  have hs : (k : ℤ) * ∑ i, sv ((c : ℤ) * k + 1) (adjZ G) i ≤
      (r : ℤ) * Fintype.card (Fin m) := by
    rw [Finset.sum_congr rfl (fun i _ => hsv i), Fintype.card_fin]
    exact hkS
  have hzero := hctx.zero_rows k rfl h6 hcube hm0 hs
  constructor
  · intro v
    have hv : 0 ≤ sv ((c : ℤ) * k + 1) (adjZ G) v := by
      by_contra! hneg
      exact hzero (fun _ hx => hctx.cap_row_zero hneg hx)
    rw [hsv, sVal] at hv
    omega
  · exact fun ho => hzero (fun _ hx => hctx.parity_row_zero ho hx)

/-- Uniform degree cap for all parities. -/
theorem twothirds_degree_cap (c k r m : ℕ) (hc : 2 ≤ c) (hr : 2 ≤ r)
    (hkr : 9 * c * r ^ 3 ≤ k ^ 2)
    (hm : (m : ℤ) = (k : ℤ) * ((c : ℤ) * k + 1) + 1 - r)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hFree : K2tFree c G)
    (hkS : (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * m) :
    ∀ v : Fin m, G.degree v ≤ c * k + 1 :=
  (twothirds_graph c k r m hc (by omega) (.inr hr) hkr hm G hFree hkS).1

/-- Supplied even parities make the product of the codegree cap and Q odd. -/
private lemma odd_product (c k : ℕ) (ht : Even (c + 1)) (hk : Even k) :
    Odd ((c : ℤ) * ((c : ℤ) * k + 1)) := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨u, hu⟩ := hk
  refine ⟨(c : ℤ) ^ 2 * u + a - 1, ?_⟩
  have hc : (c : ℤ) = 2 * a - 1 := by omega
  rw [hu]
  push_cast
  linarith only [hc]

/-- The same positive-r argument includes the endpoint r = 1. -/
private lemma color_aux (c k r : ℕ) (hc : 3 ≤ c) (ht_even : Even (c + 1))
    (hk : 2 ≤ k) (hk_even : Even k) (hkr : 9 * c * r ^ 3 ≤ k ^ 2)
    (C : TopEdgeLabeling (Fin (c * k ^ 2 + k + 1 - r)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i := by
  have hle : r ≤ c * k ^ 2 + k + 1 := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · omega
    · have := six_mul_le c k r (by omega) h0 (.inl hc) hkr
      omega
  have hm : ((c * k ^ 2 + k + 1 - r : ℕ) : ℤ) =
      (k : ℤ) * ((c : ℤ) * k + 1) + 1 - r := by
    rw [Int.ofNat_sub hle]; push_cast; ring
  by_contra hno
  have hno' : ∀ i : Fin k,
      ¬(completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i) :=
    fun i hi => hno ⟨i, hi⟩
  obtain ⟨G, hdec, hFree, hkS, _⟩ := exists_color_class_k2t c k r (by omega) hm C hno'
  let := hdec
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst r
    refine base_r0_no_small_S c k (by omega) hk G hFree ?_
    simpa using hkS
  · exact (twothirds_graph c k r _ (by omega) hr (.inl hc) hkr hm G hFree hkS).2
      (odd_product c k ht_even hk_even)

/-- Coloring bound throughout the cubic range, including r = 0 and r = 1. -/
theorem erdos558_twothirds_coloring_all (t k r : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hkr : 9 * (t - 1) * r ^ 3 ≤ k ^ 2)
    (C : TopEdgeLabeling (Fin ((t - 1) * k ^ 2 + k + 1 - r)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i := by
  obtain ⟨c, rfl⟩ : ∃ c, t = c + 1 := ⟨t - 1, by omega⟩
  exact color_aux c k r (by omega) ht_even hk hk_even hkr C

/-- The explicit two-thirds coloring theorem for r ≥ 2. -/
theorem erdos558_twothirds_coloring (t k r : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hr : 2 ≤ r) (hkr : 9 * (t - 1) * r ^ 3 ≤ k ^ 2)
    (C : TopEdgeLabeling (Fin ((t - 1) * k ^ 2 + k + 1 - r)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i := by
  have _ := hr
  exact erdos558_twothirds_coloring_all t k r ht ht_even hk hk_even hkr C

/-- IsLeast form of the stated coloring theorem. -/
theorem erdos558_twothirds_ramsey (t k r R : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hr : 2 ≤ r) (hkr : 9 * (t - 1) * r ^ 3 ≤ k ^ 2)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ (t - 1) * k ^ 2 + k + 1 - r :=
  hR.2 (erdos558_twothirds_coloring t k r ht ht_even hk hk_even hr hkr)

/-- Every integer saving in the cube-root range is valid, with no lower cutoff. -/
theorem erdos558_twothirds_cuberoot (t k r R : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hkr : 9 * (t - 1) * r ^ 3 ≤ k ^ 2)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ (t - 1) * k ^ 2 + k + 1 - r :=
  hR.2 (erdos558_twothirds_coloring_all t k r ht ht_even hk hk_even hkr)

/-- Existence and the full simultaneous family of upper bounds. -/
theorem Proof.erdos558_twothirds_sInf (t k : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ ∀ r : ℕ, 9 * (t - 1) * r ^ 3 ≤ k ^ 2 →
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - r := by
  intro S
  have hne : S.Nonempty := ⟨(t - 1) * k ^ 2 + k + 1 - 0,
    erdos558_twothirds_coloring_all t k 0 ht ht_even hk hk_even (by simp)⟩
  have hleast : IsLeast S (sInf S) := ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩
  exact ⟨hleast, fun r hkr =>
    erdos558_twothirds_cuberoot t k r (sInf S) ht ht_even hk hk_even hkr hleast⟩

/-- Characterization of the largest integer saving allowed by the cubic hypothesis. -/
theorem saving_le_nthRoot_iff (t k r : ℕ) (ht : 4 ≤ t) :
    r ≤ Nat.nthRoot 3 (k ^ 2 / (9 * (t - 1))) ↔ 9 * (t - 1) * r ^ 3 ≤ k ^ 2 := by
  rw [Nat.le_nthRoot_iff (by decide : 3 ≠ 0),
    Nat.le_div_iff_mul_le (show 0 < 9 * (t - 1) by omega), mul_comm]

/-- The closed, unconditional integer cube-root bound. -/
theorem Proof.erdos558_twothirds_sInf_cuberoot (t k : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - Nat.nthRoot 3 (k ^ 2 / (9 * (t - 1))) := by
  obtain ⟨hR, h⟩ := Proof.erdos558_twothirds_sInf t k ht ht_even hk hk_even
  exact ⟨hR, h _ ((saving_le_nthRoot_iff t k _ ht).mp le_rfl)⟩

end Erdos558TwoThirds
