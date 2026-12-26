import MainTwoThirds

/-!
# Signature checks

The final example takes the complete Ramsey predicate at the locally pinned
statement of problem 558 and specializes it to the two-vertex side.
-/

namespace Erdos558TwoThirds

open SimpleGraph Erdos558Proof

example (c k r m : ℕ) (hc : 2 ≤ c) (hr : 2 ≤ r) (hkr : 9 * c * r ^ 3 ≤ k ^ 2)
    (hm : (m : ℤ) = (k : ℤ) * ((c : ℤ) * k + 1) + 1 - r)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hFree : K2tFree c G)
    (hkS : (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * m) :
    ∀ v : Fin m, G.degree v ≤ c * k + 1 :=
  twothirds_degree_cap c k r m hc hr hkr hm G hFree hkS

example (t k r : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hr : 2 ≤ r) (hkr : 9 * (t - 1) * r ^ 3 ≤ k ^ 2)
    (C : TopEdgeLabeling (Fin ((t - 1) * k ^ 2 + k + 1 - r)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i :=
  erdos558_twothirds_coloring t k r ht ht_even hk hk_even hr hkr C

example (t k : ℕ) (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hkr : 9 * (t - 1) ≤ k ^ 2)
    (C : TopEdgeLabeling (Fin ((t - 1) * k ^ 2 + k)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i :=
  erdos558_twothirds_coloring_all t k 1 ht ht_even hk hk_even (by simpa using hkr) C

example (t k : ℕ) (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ ∀ r : ℕ, 9 * (t - 1) * r ^ 3 ≤ k ^ 2 →
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - r :=
  erdos558_twothirds_sInf t k ht ht_even hk hk_even

example (R : ℕ → ℕ → ℕ → ℕ)
    (hR : ∀ k ≥ 1, ∀ s ≥ 1, ∀ t ≥ 1,
      IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
        ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i} (R k s t))
    (t k : ℕ) (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    R k 2 t ≤ (t - 1) * k ^ 2 + k + 1 - Nat.nthRoot 3 (k ^ 2 / (9 * (t - 1))) ∧
    ∀ r : ℕ, 9 * (t - 1) * r ^ 3 ≤ k ^ 2 →
      R k 2 t ≤ (t - 1) * k ^ 2 + k + 1 - r := by
  have h := hR k (by omega) 2 (by omega) t (by omega)
  have hall := fun r hkr => erdos558_twothirds_cuberoot t k r _ ht ht_even hk hk_even hkr h
  exact ⟨hall _ ((saving_le_nthRoot_iff t k _ ht).mp le_rfl), hall⟩

end Erdos558TwoThirds
