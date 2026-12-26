import MainK3t

/-!
# Specialization of the pinned Ramsey predicate

The full quantified premise in pinned_specialization is taken verbatim from
the pinned statement. The other checks use the same predicate directly.
-/

namespace Erdos558K3t

open SimpleGraph

theorem pinned_specialization (R : ℕ → ℕ → ℕ → ℕ)
    (hR : ∀ k ≥ 1, ∀ s ≥ 1, ∀ t ≥ 1,
      IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
        ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i} (R k s t))
    (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    R k 3 t ≤ k3t_bound t k ∧ R k 3 t ≤ (t - 2) * k ^ 3 + 3 * k ^ 2 + 1 := by
  have h := hR k (by omega) 3 (by omega) t (by omega)
  exact ⟨erdos558_k3t_ramsey t k _ ht hk h, erdos558_k3t_poly_bound t k _ ht hk h⟩

theorem check_coloring (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k)
    (C : TopEdgeLabeling (Fin (k3t_bound t k)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i :=
  erdos558_k3t_coloring t k ht hk C

theorem check_ramsey (t k R : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ 2 + Nat.floor ((k : ℝ) ^ 2 *
      ((((t - 2 : ℕ) : ℝ) * k + 3 +
        Real.sqrt (((((t - 2 : ℕ) : ℝ) * k + 3) ^ 2) - 4 * (((t - 2 : ℕ) : ℝ) + 2))) / 2) + k) :=
  erdos558_k3t_ramsey t k R ht hk hR

theorem check_existence (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ sInf S ≤ k3t_bound t k ∧
      sInf S ≤ (t - 2) * k ^ 3 + 3 * k ^ 2 + 1 :=
  erdos558_k3t_sInf t k ht hk

theorem check_k33 (k R : ℕ) (hk : 3 ≤ k)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i, completeBipartiteGraph (Fin 3) (Fin 3) ⊑ C.labelGraph i} R) :
    R ≤ k ^ 3 + 3 * k ^ 2 :=
  erdos558_k33_poly_bound k R hk hR

theorem bound_three_two : k3t_bound 3 2 = 21 := by
  have hu := k3t_bound_le_poly 3 2 le_rfl le_rfl
  norm_num at hu
  refine le_antisymm hu ?_
  unfold k3t_bound
  refine Nat.add_le_add_left (n := 19) ?_ 2
  apply Nat.le_floor
  norm_num [rho_val, K_val]
  linarith [show (7 / 2 : ℝ) ≤ Real.sqrt 13 from Real.le_sqrt_of_sq_le (by norm_num)]

theorem bound_three_three : k3t_bound 3 3 = 54 := by
  have hu := k33_bound_le_poly 3 le_rfl
  norm_num at hu
  refine le_antisymm hu ?_
  unfold k3t_bound
  refine Nat.add_le_add_left (n := 52) ?_ 2
  apply Nat.le_floor
  norm_num [rho_val, K_val]
  linarith [show (44 / 9 : ℝ) ≤ Real.sqrt 24 from Real.le_sqrt_of_sq_le (by norm_num)]

end Erdos558K3t
