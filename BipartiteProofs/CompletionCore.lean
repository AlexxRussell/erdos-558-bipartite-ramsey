module

public import BipartiteProofs.CompletionBasics
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Vertex completion: interface between the repair, the spectral gap and the completion
-/

namespace Erdos558Completion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Properties of the repaired matrix `C = A + H` used in Sections 5 and 6. -/
structure Core (C : V → V → ℤ) (s : V → ℤ) (Z : Finset V) (c r Q : ℤ) : Prop where
  hc : 2 ≤ c
  hr : 1 ≤ r
  hQ : 64 ≤ Q
  hm : c * (Fintype.card V : ℤ) = Q ^ 2 - Q - c * (r - 1)
  sym : ∀ i j, C i j = C j i
  zne : Z.Nonempty
  dz : ∀ x ∈ Z, ∀ i, defect c Q C x i = 0
  uz : ∀ x ∈ Z, sv Q C x = 0
  sz : ∀ i, i ∉ Z → 1 ≤ s i
  us : ∀ i, sv Q C i ≤ s i
  exc : 16 * ∑ i ∈ univ.filter (fun i => 2 ≤ s i), s i ≤ Q
  even_cQ : ∃ e, c * Q = 2 * e
  even_diag : ∀ i, ∃ e, C i i = 2 * e
  psd : ∀ y : V → ℝ, 0 ≤ ∑ i, y i * ∑ j, (defect c Q C i j : ℝ) * y j
  gap : ∀ y : V → ℝ, 7 / 100 * (Q : ℝ) * ∑ i, y i * ∑ j, (defect c Q C i j : ℝ) * y j ≤
    ∑ i, (∑ j, (defect c Q C i j : ℝ) * y j) ^ 2

/-- Output of Section 5: `D = W W^T` with `W` the columns of `D` in `I`. -/
structure Gram (C : V → V → ℤ) (I : Finset V) (c r Q : ℤ) : Prop where
  hc : 2 ≤ c
  hm : c * (Fintype.card V : ℤ) = Q ^ 2 - Q - c * (r - 1)
  sym : ∀ i j, C i j = C j i
  fac : ∀ i j, defect c Q C i j = ∑ l ∈ I, defect c Q C i l * defect c Q C l j
  orth : ∀ i ∈ I, ∀ j ∈ I, defect c Q C i j = if i = j then 1 else 0
  one : ∀ i ∈ I, sv Q C i = 1
  rowW : ∀ i, ∑ l ∈ I, defect c Q C i l = sv Q C i
  card : (#I : ℤ) = r
  binW : ∀ i, ∀ l ∈ I, defect c Q C i l = 0 ∨ defect c Q C i l = 1
  binC : ∀ i j, C i j = 0 ∨ C i j = 1
  diagC : ∀ i, C i i = 0
  even_cQ : ∃ e, c * Q = 2 * e

/-- Parity of symmetric double sums without an order. -/
lemma double_sum_parity' {W : Type*} [Fintype W] (f : W → W → ℤ) (hf : ∀ i j, f i j = f j i) :
    ∃ e : ℤ, ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * e := by
  let g := (Fintype.equivFin W).symm
  obtain ⟨e, he⟩ := double_sum_parity (fun i j => f (g i) (g j)) (fun i j => hf _ _)
  refine ⟨e, ?_⟩
  rw [← Equiv.sum_comp g, ← Equiv.sum_comp g (fun i => f i i), ← he]
  exact Finset.sum_congr rfl (fun i _ => (Equiv.sum_comp g (fun j => f (g i) j)).symm)

end Erdos558Completion
