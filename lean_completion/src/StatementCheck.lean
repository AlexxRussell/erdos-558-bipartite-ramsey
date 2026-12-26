import MainCompletion

/-!
# Statement check: the three requested signatures, restated verbatim and closed by the exports
-/

namespace Erdos558Completion

open SimpleGraph

example (t k r : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hQ : 16 * (t - 1)^2 * r^2 ≤ (t - 1) * k + 1)
    (C : TopEdgeLabeling (Fin ((t - 1) * k^2 + k + 1 - r)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i :=
  erdos558_completion_coloring t k r ht hk hr hQ C

/-- In the form of the `IsLeast` predicate of `FormalConjectures/ErdosProblems/558.lean` with
`s = 2`: any function `R` with that property obeys the bound. -/
example (R : ℕ → ℕ → ℕ → ℕ)
    (hR : ∀ k ≥ 1, ∀ s ≥ 1, ∀ t ≥ 1,
      IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
        ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i} (R k s t))
    (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    R k 2 t ≤ (t - 1) * k^2 + k + 1 - Nat.sqrt (k / (16 * (t - 1))) ∧
      ∀ r : ℕ, 1 ≤ r → 16 * (t - 1)^2 * r^2 ≤ (t - 1) * k + 1 →
        R k 2 t ≤ (t - 1) * k^2 + k + 1 - r :=
  have h := hR k (by omega) 2 (by omega) t (by omega)
  ⟨erdos558_completion_natsqrt t k _ ht hk h,
    fun r hr hQ => erdos558_completion_ramsey t k r _ ht hk hr hQ h⟩

end Erdos558Completion
