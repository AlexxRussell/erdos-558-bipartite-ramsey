module

public import BipartiteProofs.CompletionBasics
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Vertex completion, Section 2: two-path bounds
-/

namespace Erdos558Completion

open Finset

/-- Lower bound for the support size, from Cauchy-Schwarz. `y = c * z`. -/
lemma moment_num_p (b c Q p z M : ℤ) (hc : 2 ≤ c) (hbc : c ≤ b) (hbQ : 32 * b ≤ Q)
    (hM : M = Q ^ 2 - Q - (b - c)) (hz : c * z = M - c * p) (hz0 : 0 < c * z)
    (hcs : (Q * z) ^ 2 * c ≤ M * (Q * z + c * (z ^ 2 - z))) : b * (Q - b) ≤ c * p := by
  have hzpos : 0 < z := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h1 : z * (Q ^ 2 * (c * z)) ≤ z * (M * (Q - c + c * z)) := by linarith
  have h2 := le_of_mul_le_mul_left h1 hzpos
  rw [hz] at h2
  have h3 : b * M ≤ (c * p) * (Q + b - c) := by
    have : Q ^ 2 = M + (Q + b - c) := by rw [hM]; ring
    rw [this] at h2; nlinarith
  by_contra hcon
  push Not at hcon
  have h4 : (c * p) * (Q + b - c) < (b * (Q - b)) * (Q + b - c) :=
    mul_lt_mul_of_pos_right hcon (by linarith)
  have h5 : 0 ≤ b * ((c - 1) * Q + (b - 1) * (b - c)) := by
    apply mul_nonneg (by linarith)
    apply add_nonneg <;> apply mul_nonneg <;> linarith
  have h6 : b * M - (b * (Q - b)) * (Q + b - c) = b * ((c - 1) * Q + (b - 1) * (b - c)) := by
    rw [hM]; ring
  linarith

/-- The second moment about `b`. -/
lemma moment_num_v (b c Q M y g : ℤ) (hc : 2 ≤ c) (hbc : c ≤ b) (hbQ : 32 * b ≤ Q)
    (hQ : 16 * b ^ 2 ≤ Q)
    (hM : M = Q ^ 2 - Q - (b - c)) (hy : y = M - b * Q + g) (hg0 : 0 ≤ g) (hg : g ≤ b ^ 2) :
    M * (Q - b) ^ 2 - 2 * (Q - b) * (Q * y) + (Q - c) * y + y ^ 2 ≤ b ^ 2 * Q := by
  have key : M * (Q - b) ^ 2 - 2 * (Q - b) * (Q * y) + (Q - c) * y + y ^ 2 =
      b * (1 + b - c) * Q - b * (b - 1) * (b - c) - g * (Q + 2 * b - c - g) := by
    rw [hy, hM]; ring
  rw [key]
  have h1 : 0 ≤ g * (Q + 2 * b - c - g) := mul_nonneg hg0 (by nlinarith)
  have h2 : 0 ≤ b * (b - 1) * (b - c) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h3 : 0 ≤ b * Q * (c - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℤ} {c r Q : ℤ}

omit [DecidableEq V] in
lemma split2 {s : V → ℤ} (hs : ∀ i, 0 ≤ s i) (f : V → ℤ) :
    ∑ i, f i = ∑ i ∈ poss s, f i + ∑ i ∈ zers s, f i := by
  rw [split3 s f]
  have : negs s = ∅ := by
    ext i; simp only [mem_negs, Finset.notMem_empty, iff_false, not_lt]; exact hs i
  rw [this]; simp

/-- Number of neighbours in the full-degree set. -/
def dZ (Q : ℤ) (A : V → V → ℤ) (i : V) : ℤ := ∑ x ∈ zers (sv Q A), A i x

/-- Consequences of the two-path count. -/
structure Mom (A : V → V → ℤ) (c r Q : ℤ) : Prop where
  cap : ∀ i, 0 ≤ sv Q A i
  p_le : (#(poss (sv Q A)) : ℤ) ≤ ∑ i, sv Q A i
  p_ge : r * Q - r * (c * r) ≤ #(poss (sv Q A))
  card : (Fintype.card V : ℤ) = #(poss (sv Q A)) + #(zers (sv Q A))
  moment : c * ∑ i, (Q - dZ Q A i - c * r) ^ 2 ≤ (c * r) ^ 2 * Q
  dz_ge : ∀ i, 79 * Q ≤ 100 * dZ Q A i
  z_ge : Q ^ 2 ≤ 2 * (c * #(zers (sv Q A)))
  tau : ∑ x ∈ zers (sv Q A), ∑ j, defect c Q A x j ≤ r * (c * r) * (Q + 2)

omit [DecidableEq V] in
lemma Ctx.mom_dz (h : Ctx A c r Q)
    (hmoment : c * ∑ i, (Q - dZ Q A i - c * r) ^ 2 ≤ (c * r) ^ 2 * Q) (i : V) :
    79 * Q ≤ 100 * dZ Q A i := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have hQ := h.hQ
  have hc := h.hc
  have h1 : (Q - dZ Q A i - c * r) ^ 2 ≤ ∑ i, (Q - dZ Q A i - c * r) ^ 2 :=
    Finset.single_le_sum (f := fun i => (Q - dZ Q A i - c * r) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : 0 ≤ (Q - dZ Q A i - c * r) ^ 2 := sq_nonneg _
  have h3 : 2 * (Q - dZ Q A i - c * r) ^ 2 ≤ (c * r) ^ 2 * Q := by nlinarith
  have h4 : (16 * (c * r) ^ 2) * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hQ (by linarith)
  by_contra hcon
  push Not at hcon
  have h5 : 143 * Q ≤ 800 * (Q - dZ Q A i - c * r) := by linarith
  have h6 : (143 * Q) * (143 * Q) ≤
      (800 * (Q - dZ Q A i - c * r)) * (800 * (Q - dZ Q A i - c * r)) :=
    mul_le_mul h5 h5 (by linarith) (by linarith)
  have h7 : 0 < Q * Q := by nlinarith
  linarith

lemma Ctx.mom_tau (h : Ctx A c r Q) (hcap : ∀ i, 0 ≤ sv Q A i)
    (hcz : c * (#(zers (sv Q A)) : ℤ) = (Q ^ 2 - Q - (c * r - c)) - c * #(poss (sv Q A)))
    (hcp : c * (#(poss (sv Q A)) : ℤ) ≤ (c * r) * Q) :
    ∑ x ∈ zers (sv Q A), ∑ j, defect c Q A x j ≤ r * (c * r) * (Q + 2) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have hc := h.hc
  have hr := h.hr
  have hS := h.defle
  have h1 : ∑ x ∈ zers (sv Q A), ∑ j, defect c Q A x j =
      ∑ x ∈ zers (sv Q A), ∑ j, A x j * sv Q A j - (c * r) * #(zers (sv Q A)) := by
    have : ∀ x ∈ zers (sv Q A), ∑ j, defect c Q A x j = ∑ j, A x j * sv Q A j - c * r := by
      intro x hx
      rw [h.row x, mem_zers.mp hx]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ j, sv Q A j * ∑ x ∈ zers (sv Q A), A j x ≤ (Q - 1) * ∑ j, sv Q A j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have h3 : ∑ x ∈ zers (sv Q A), A j x ≤ ∑ x, A j x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => h.nn j x)
    have h4 : ∑ x, A j x = Q - sv Q A j := by unfold sv; ring
    have h5 := hcap j
    rcases (show sv Q A j = 0 ∨ 1 ≤ sv Q A j by omega) with h6 | h6
    · rw [h6]; simp
    · nlinarith
  rw [h1, h.swap_weight]
  have h3 : (Q - 1) * ∑ j, sv Q A j ≤ (Q - 1) * (r * Q) :=
    mul_le_mul_of_nonneg_left hS (by linarith)
  have h4 : (c * r) * (#(zers (sv Q A)) : ℤ) =
      r * ((Q ^ 2 - Q - (c * r - c)) - c * #(poss (sv Q A))) := by rw [← hcz]; ring
  have h5 : r * (c * (#(poss (sv Q A)) : ℤ)) ≤ r * ((c * r) * Q) :=
    mul_le_mul_of_nonneg_left hcp (by linarith)
  have h6 : 0 ≤ r * (c * r) := by positivity
  have h7 : 0 ≤ r * c := by positivity
  linarith

lemma Ctx.mom (h : Ctx A c r Q) (hcap : ∀ i, 0 ≤ sv Q A i) : Mom A c r Q := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have hQ := h.hQ
  have hc := h.hc
  have hr := h.hr
  have hS := h.defle
  have hpS : (#(poss (sv Q A)) : ℤ) ≤ ∑ i, sv Q A i := by
    rw [split2 hcap (sv Q A), Finset.sum_eq_zero (s := zers (sv Q A))
      (fun i hi => mem_zers.mp hi), add_zero]
    have : ∑ _i ∈ poss (sv Q A), (1 : ℤ) = #(poss (sv Q A)) := by simp
    rw [← this]
    exact Finset.sum_le_sum (fun i hi => mem_poss.mp hi)
  have hcard : (Fintype.card V : ℤ) = #(poss (sv Q A)) + #(zers (sv Q A)) := by
    have := split2 hcap (fun _ => (1 : ℤ))
    simpa using this
  have hcz : c * (#(zers (sv Q A)) : ℤ) = (Q ^ 2 - Q - (c * r - c)) - c * #(poss (sv Q A)) := by
    have := h.hm; rw [hcard] at this; linarith
  have hcp : c * (#(poss (sv Q A)) : ℤ) ≤ (c * r) * Q := by
    have := mul_le_mul_of_nonneg_left (hpS.trans hS) (show 0 ≤ c by linarith)
    linarith
  have hz2 : Q ^ 2 ≤ 2 * (c * #(zers (sv Q A))) := by rw [hcz]; nlinarith
  have hsumd : ∑ i, dZ Q A i = Q * #(zers (sv Q A)) := by
    unfold dZ
    rw [Finset.sum_comm]
    have : ∀ x ∈ zers (sv Q A), ∑ i, A i x = Q := by
      intro x hx
      have h1 := mem_zers.mp hx
      unfold sv at h1
      rw [Finset.sum_congr rfl (fun i _ => h.sym i x)]; linarith
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  have hsumd2 : ∑ i, dZ Q A i ^ 2 ≤
      Q * #(zers (sv Q A)) + c * ((#(zers (sv Q A)) : ℤ) ^ 2 - #(zers (sv Q A))) := by
    have h1 := h.pair_count Finset.univ (zers (sv Q A))
    rw [Finset.sum_comm] at h1
    unfold dZ at hsumd ⊢
    rw [hsumd] at h1; exact h1
  have hcs : (∑ i, dZ Q A i) ^ 2 ≤ (Fintype.card V : ℤ) * ∑ i, dZ Q A i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := dZ Q A)
    simpa using this
  have hm' : c * (Fintype.card V : ℤ) = Q ^ 2 - Q - (c * r - c) := by rw [h.hm]; ring
  have hpge : (c * r) * (Q - c * r) ≤ c * #(poss (sv Q A)) := by
    refine moment_num_p (c * r) c Q _ _ _ hc n4 n2 rfl hcz (by nlinarith) ?_
    rw [← hm']
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left hsumd2 (Int.natCast_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c by linarith)
    rw [hsumd] at h2
    linarith
  have hpge' : r * Q - r * (c * r) ≤ #(poss (sv Q A)) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < c by linarith)
    linarith
  have hmoment : c * ∑ i, (Q - dZ Q A i - c * r) ^ 2 ≤ (c * r) ^ 2 * Q := by
    have h1 : ∑ i, (Q - dZ Q A i - c * r) ^ 2 =
        (Fintype.card V : ℤ) * (Q - c * r) ^ 2 - 2 * (Q - c * r) * ∑ i, dZ Q A i +
          ∑ i, dZ Q A i ^ 2 := by
      have : ∀ i, (Q - dZ Q A i - c * r) ^ 2 =
          (Q - c * r) ^ 2 - 2 * (Q - c * r) * dZ Q A i + dZ Q A i ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum]
      simp
    have h2 := moment_num_v (c * r) c Q _ (c * #(zers (sv Q A)))
      (c * r * Q - c * #(poss (sv Q A))) hc n4 n2 hQ rfl (by rw [hcz]; ring) (by linarith)
      (by linarith)
    rw [h1, hsumd]
    have h3 := mul_le_mul_of_nonneg_left hsumd2 (show 0 ≤ c by linarith)
    rw [← hm'] at h2
    linarith
  refine ⟨hcap, hpS, hpge', hcard, hmoment, ?_, hz2, ?_⟩
  · exact h.mom_dz hmoment
  · exact h.mom_tau hcap hcz hcp

end Erdos558Completion
