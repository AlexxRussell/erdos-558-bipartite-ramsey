module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic

@[expose] public section

/-!
# Vertex completion: real symmetric matrices

Spectral expansion, an operator norm bound for symmetric nonnegative matrices from
subinvariant nonnegative vectors, and the passage from a gap on the range of `D` to
positivity of `D` and `D^2 >= g D`.
-/

namespace Erdos558Completion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exists_diag (M : V → V → ℝ) (hM : ∀ i j, M i j = M j i) :
    ∃ (e : V → V → ℝ) (μ : V → ℝ), (∀ i, ∑ j, e i j ^ 2 = 1) ∧
      (∀ i j, ∑ k, M j k * e i k = μ i * e i j) ∧
      (∀ x y : V → ℝ, ∑ j, x j * y j = ∑ i, (∑ j, e i j * x j) * (∑ j, e i j * y j)) := by
  have hH : (Matrix.of M).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hM i j]
  have hpars : ∀ x y : V → ℝ, ∑ j, x j * y j =
      ∑ i, (∑ j, hH.eigenvectorBasis i j * x j) * (∑ j, hH.eigenvectorBasis i j * y j) := by
    intro x y
    have h := OrthonormalBasis.sum_inner_mul_inner hH.eigenvectorBasis
      (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    calc ∑ j, x j * y j = ∑ j, y j * x j := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := h.symm
      _ = _ := Finset.sum_congr rfl (fun i _ => by
          congr 1
          exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  refine ⟨fun i j => hH.eigenvectorBasis i j, hH.eigenvalues, ?_, ?_, hpars⟩
  · intro i
    have h := hH.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa using h2
  · intro i j
    have h := congrFun (hH.mulVec_eigenvectorBasis i) j
    simpa [Matrix.mulVec, dotProduct] using h

omit [DecidableEq V] in
lemma coef_apply (M : V → V → ℝ) (hM : ∀ i j, M i j = M j i) (e : V → V → ℝ) (μ : V → ℝ)
    (he : ∀ i j, ∑ k, M j k * e i k = μ i * e i j) (x : V → ℝ) (i : V) :
    ∑ j, e i j * ∑ k, M j k * x k = μ i * ∑ j, e i j * x j := by
  calc ∑ j, e i j * ∑ k, M j k * x k = ∑ j, ∑ k, e i j * (M j k * x k) :=
        Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
    _ = ∑ k, ∑ j, e i j * (M j k * x k) := Finset.sum_comm
    _ = ∑ k, μ i * (e i k * x k) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have := he i k
        calc ∑ j, e i j * (M j k * x k) = (∑ j, M k j * e i j) * x k := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun j _ => by rw [hM j k]; ring)
          _ = _ := by rw [this]; ring
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Operator norm bound from absence of a subinvariant nonnegative unit vector. -/
lemma opnorm_bound (M : V → V → ℝ) (hM : ∀ i j, M i j = M j i) (h0 : ∀ i j, 0 ≤ M i j)
    (τ : ℝ)
    (hno : ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i ^ 2 = 1 →
      (∀ i, τ * y i ≤ ∑ j, M i j * y j) → False) (x : V → ℝ) :
    ∑ i, (∑ j, M i j * x j) ^ 2 ≤ τ ^ 2 * ∑ i, x i ^ 2 := by
  obtain ⟨e, μ, h1, h2, h3⟩ := exists_diag M hM
  have hμ : ∀ i, |μ i| < τ := by
    intro i
    by_contra hcon
    push Not at hcon
    refine hno (fun j => |e i j|) (fun j => abs_nonneg _) (by simpa using h1 i) (fun j => ?_)
    calc τ * |e i j| ≤ |μ i| * |e i j| := mul_le_mul_of_nonneg_right hcon (abs_nonneg _)
      _ = |∑ k, M j k * e i k| := by rw [h2, abs_mul]
      _ ≤ ∑ k, |M j k * e i k| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl (fun k _ => by rw [abs_mul, abs_of_nonneg (h0 j k)])
  have h4 : ∑ i, (∑ j, M i j * x j) ^ 2 = ∑ i, (μ i * ∑ j, e i j * x j) ^ 2 := by
    have := h3 (fun i => ∑ j, M i j * x j) (fun i => ∑ j, M i j * x j)
    simp only [coef_apply M hM e μ h2 x] at this
    simpa only [sq] using this
  have h5 : ∑ i, x i ^ 2 = ∑ i, (∑ j, e i j * x j) ^ 2 := by
    simpa only [sq] using h3 x x
  rw [h4, h5, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs (μ i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hμ i).le 2

/-- A gap on the range gives positivity and `D^2 >= g D`. -/
lemma gap_transfer (D : V → V → ℝ) (hD : ∀ i j, D i j = D j i) (g : ℝ) (hg : 0 < g)
    (hgap : ∀ w x : V → ℝ, (∀ i, x i = ∑ j, D i j * w j) →
      g * ∑ i, x i ^ 2 ≤ ∑ i, x i * ∑ j, D i j * x j) :
    (∀ y : V → ℝ, 0 ≤ ∑ i, y i * ∑ j, D i j * y j) ∧
    (∀ y : V → ℝ, g * ∑ i, y i * ∑ j, D i j * y j ≤ ∑ i, (∑ j, D i j * y j) ^ 2) := by
  obtain ⟨e, μ, h1, h2, h3⟩ := exists_diag D hD
  have hμ : ∀ i, μ i = 0 ∨ g ≤ μ i := by
    intro i
    have h4 := hgap (e i) (fun j => μ i * e i j) (fun j => (h2 i j).symm)
    have h5 : ∑ j, (μ i * e i j) ^ 2 = μ i ^ 2 := by
      simp only [mul_pow]; rw [← Finset.mul_sum, h1, mul_one]
    have h6 : ∀ j, ∑ k, D j k * (μ i * e i k) = μ i ^ 2 * e i j := by
      intro j
      calc ∑ k, D j k * (μ i * e i k) = μ i * ∑ k, D j k * e i k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [h2]; ring
    have h7 : ∑ j, μ i * e i j * ∑ k, D j k * (μ i * e i k) = μ i ^ 3 := by
      calc _ = ∑ j, μ i ^ 3 * e i j ^ 2 :=
            Finset.sum_congr rfl (fun j _ => by rw [h6]; ring)
        _ = _ := by rw [← Finset.mul_sum, h1, mul_one]
    rw [h5, h7] at h4
    by_cases h8 : μ i = 0
    · exact Or.inl h8
    · right
      have h9 : 0 < μ i ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ h9
      linarith
  have h4 : ∀ y : V → ℝ, ∑ i, y i * ∑ j, D i j * y j = ∑ i, μ i * (∑ j, e i j * y j) ^ 2 := by
    intro y
    rw [h3 y (fun i => ∑ j, D i j * y j)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [coef_apply D hD e μ h2 y]; ring
  have h5 : ∀ y : V → ℝ, ∑ i, (∑ j, D i j * y j) ^ 2 =
      ∑ i, μ i ^ 2 * (∑ j, e i j * y j) ^ 2 := by
    intro y
    have := h3 (fun i => ∑ j, D i j * y j) (fun i => ∑ j, D i j * y j)
    simp only [coef_apply D hD e μ h2 y] at this
    simp only [sq] at this ⊢
    rw [this]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  constructor
  · intro y
    rw [h4]
    refine Finset.sum_nonneg (fun i _ => ?_)
    rcases hμ i with h | h
    · rw [h]; simp
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  · intro y
    rw [h4, h5, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rcases hμ i with h | h
    · rw [h]; simp
    · have : g * μ i ≤ μ i ^ 2 := by nlinarith
      nlinarith [sq_nonneg (∑ j, e i j * y j)]

/-- Cauchy-Schwarz for a positive semidefinite form against a coordinate vector. -/
lemma psd_coord (D : V → V → ℝ) (hD : ∀ i j, D i j = D j i)
    (hpsd : ∀ y : V → ℝ, 0 ≤ ∑ i, y i * ∑ j, D i j * y j) (y : V → ℝ) (i : V) :
    (∑ j, D i j * y j) ^ 2 ≤ D i i * ∑ l, y l * ∑ j, D l j * y j := by
  have h : ∀ t : ℝ, 0 ≤ D i i * (t * t) + (2 * ∑ j, D i j * y j) * t +
      ∑ l, y l * ∑ j, D l j * y j := by
    intro t
    have h1 := hpsd (fun l => y l + if l = i then t else 0)
    have h2 : ∀ l, ∑ j, D l j * (y j + if j = i then t else 0) =
        ∑ j, D l j * y j + D l i * t := by
      intro l; simp [mul_add, Finset.sum_add_distrib]
    simp only [h2] at h1
    simp only [add_mul, Finset.sum_add_distrib, mul_add, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    have h3 : ∑ l, y l * (D l i * t) = t * ∑ j, D i j * y j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by rw [hD l i]; ring)
    rw [h3] at h1
    linarith
  have h4 := discrim_le_zero h
  unfold discrim at h4
  linarith

end Erdos558Completion
