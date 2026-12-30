module

public import BipartiteProofs

@[expose] public section

noncomputable section

namespace Erdos558Completion
open SimpleGraph

theorem erdos558_completion_sInf (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - Nat.sqrt (k / (16 * (t - 1))) :=
  Proof.erdos558_completion_sInf t k ht hk

end Erdos558Completion

namespace Erdos558Main
open SimpleGraph

theorem erdos558_theorem_a2_sInf (t k : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - (Nat.sqrt (4 * (t - 1) * k + 1) - 1) / (2 * (t - 1)) :=
  Proof.erdos558_theorem_a2_sInf t k ht ht_even hk hk_even

end Erdos558Main

namespace Erdos558TwoThirds
open SimpleGraph

theorem erdos558_twothirds_sInf (t k : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ ∀ r : ℕ, 9 * (t - 1) * r ^ 3 ≤ k ^ 2 →
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - r :=
  Proof.erdos558_twothirds_sInf t k ht ht_even hk hk_even

theorem erdos558_twothirds_sInf_cuberoot (t k : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - Nat.nthRoot 3 (k ^ 2 / (9 * (t - 1))) :=
  Proof.erdos558_twothirds_sInf_cuberoot t k ht ht_even hk hk_even

end Erdos558TwoThirds

namespace Erdos558K3t
open SimpleGraph

theorem erdos558_k3t_sInf (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ sInf S ≤ k3t_bound t k ∧
      sInf S ≤ (t - 2) * k ^ 3 + 3 * k ^ 2 + 1 :=
  Proof.erdos558_k3t_sInf t k ht hk

theorem erdos558_k33_sInf (k : ℕ) (hk : 3 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin 3) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ sInf S ≤ k ^ 3 + 3 * k ^ 2 :=
  Proof.erdos558_k33_sInf k hk

end Erdos558K3t

#print axioms Erdos558Completion.erdos558_completion_sInf
#print axioms Erdos558Main.erdos558_theorem_a2_sInf
#print axioms Erdos558TwoThirds.erdos558_twothirds_sInf
#print axioms Erdos558TwoThirds.erdos558_twothirds_sInf_cuberoot
#print axioms Erdos558K3t.erdos558_k3t_sInf
#print axioms Erdos558K3t.erdos558_k33_sInf
