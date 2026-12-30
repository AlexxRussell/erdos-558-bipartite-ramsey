module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

noncomputable section

/-!
# Upper bounds for multicolour Ramsey numbers of K(2,t) and K(3,t)

For k colours, S is the set of all m such that every edge colouring of the complete
graph on m vertices has a colour class containing a copy of the bipartite graph. The
copy need not be induced. Every theorem proves that S has a least element, which is
the Ramsey number, and bounds it from above. Subtraction and division of natural
numbers are truncated, and `Nat.sqrt` and `Nat.nthRoot` round down.
-/

namespace Erdos558Completion
open SimpleGraph

/-- For all t ≥ 3 and k ≥ 2, of either parity, the bound (t-1)k² + k + 1 improves by ⌊√(k / (16(t-1)))⌋. -/
theorem erdos558_completion_sInf (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - Nat.sqrt (k / (16 * (t - 1))) := by
  sorry

end Erdos558Completion

namespace Erdos558Main
open SimpleGraph

/-- For even t ≥ 4 and even k ≥ 2 it improves by the largest r with (t-1)r² + r ≤ k, written with an integer square root. -/
theorem erdos558_theorem_a2_sInf (t k : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - (Nat.sqrt (4 * (t - 1) * k + 1) - 1) / (2 * (t - 1)) := by
  sorry

end Erdos558Main

namespace Erdos558TwoThirds
open SimpleGraph

/-- For even t ≥ 4 and even k ≥ 2 it improves by every r with 9(t-1)r³ ≤ k². -/
theorem erdos558_twothirds_sInf (t k : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ ∀ r : ℕ, 9 * (t - 1) * r ^ 3 ≤ k ^ 2 →
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - r := by
  sorry

/-- The closed form of the previous bound with an integer cube root. -/
theorem erdos558_twothirds_sInf_cuberoot (t k : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - Nat.nthRoot 3 (k ^ 2 / (9 * (t - 1))) := by
  sorry

end Erdos558TwoThirds

namespace Erdos558K3t
open SimpleGraph

/-- The coefficient a k + 3, where a = t - 2. -/
noncomputable def K_val (t k : ℕ) : ℝ := ((t - 2 : ℕ) : ℝ) * (k : ℝ) + 3

/-- The larger root of the quadratic x² - (a k + 3) x + (a + 2). -/
noncomputable def rho_val (t k : ℕ) : ℝ :=
  (K_val t k + Real.sqrt ((K_val t k) ^ 2 - 4 * (((t - 2 : ℕ) : ℝ) + 2))) / 2

/-- The explicit integer bound 2 + ⌊k² ρ + k⌋. -/
noncomputable def k3t_bound (t k : ℕ) : ℕ :=
  2 + Nat.floor ((k : ℝ) ^ 2 * rho_val t k + (k : ℝ))

/-- For all t ≥ 3 and k ≥ 2, the explicit bound and its polynomial consequence. -/
theorem erdos558_k3t_sInf (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ sInf S ≤ k3t_bound t k ∧
      sInf S ≤ (t - 2) * k ^ 3 + 3 * k ^ 2 + 1 := by
  sorry

/-- For K(3,3) and k ≥ 3 colours the bound is k³ + 3k². -/
theorem erdos558_k33_sInf (k : ℕ) (hk : 3 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin 3) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ sInf S ≤ k ^ 3 + 3 * k ^ 2 := by
  sorry

end Erdos558K3t
