module

public import BipartiteProofs.CompletionSpectral

@[expose] public section

/-!
# Vertex completion, Section 4: the Perron vector estimate
-/

namespace Erdos558Completion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma perron_num (b c r Q q l v1 v2 : ℝ) (hq0 : 0 < q) (hqQ : q ^ 2 = Q)
    (hQ : 64 ≤ Q) (hb : b = c * r) (hc : 2 ≤ c) (hr : 1 ≤ r) (hbq : 4 * b ≤ q)
    (hrb : 32 * (r * b) ≤ Q) (hl0 : 0 ≤ l)
    (h2 : (91 / 100 * q - b) * l ≤ v1 + v2) (h3 : v1 ^ 2 ≤ r * b * Q)
    (h4 : 2 * v2 ≤ r * b) (h40 : 0 ≤ v2) :
    4356 / 10000 * (c * l ^ 2) ≤ (12 / 11 + 12 / 128) * b ^ 2 := by
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hrb0 : 0 ≤ r * b := by positivity
  have h5 : 66 / 100 * q * l ≤ v1 + v2 := by nlinarith
  have h6 : (66 / 100 * q * l) ^ 2 ≤ (v1 + v2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h5 2
  have h7 : (v1 + v2) ^ 2 ≤ 12 / 11 * v1 ^ 2 + 12 * v2 ^ 2 := by
    nlinarith [sq_nonneg (v1 - 11 * v2)]
  have h81 : (2 * v2) ^ 2 ≤ (r * b) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
  have h82 : (r * b) * (32 * (r * b)) ≤ (r * b) * Q := mul_le_mul_of_nonneg_left hrb hrb0
  have h8 : v2 ^ 2 ≤ r * b * Q / 128 := by linarith
  have h9 : 4356 / 10000 * (Q * l ^ 2) ≤ (12 / 11 + 12 / 128) * (r * b * Q) := by
    have : (66 / 100 * q * l) ^ 2 = 4356 / 10000 * (Q * l ^ 2) := by rw [← hqQ]; ring
    linarith
  have h10 : 4356 / 10000 * l ^ 2 ≤ (12 / 11 + 12 / 128) * (r * b) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < Q by linarith)
    linarith
  have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ c by linarith)
  have h12 : c * ((12 / 11 + 12 / 128) * (r * b)) = (12 / 11 + 12 / 128) * b ^ 2 := by
    rw [hb]; ring
  linarith

omit [Fintype V] in
lemma perron_gram (A : V → V → ℝ) (P : Finset V) (c Q : ℝ) (y : V → ℝ) (hy0 : ∀ i, 0 ≤ y i)
    (hyP : ∑ i ∈ P, y i ^ 2 = 1)
    (hgram : ∀ j ∈ P, ∀ l ∈ P, ∑ i ∈ P, A i j * A i l ≤
      (if j = l then 21 / 100 * Q else 0) + c) :
    ∑ i ∈ P, (∑ j ∈ P, A i j * y j) ^ 2 ≤ 21 / 100 * Q + c * (∑ i ∈ P, y i) ^ 2 := by
  set l := ∑ i ∈ P, y i with hl
  calc ∑ i ∈ P, (∑ j ∈ P, A i j * y j) ^ 2
      = ∑ i ∈ P, ∑ j ∈ P, ∑ k ∈ P, (y j * y k) * (A i j * A i k) :=
        Finset.sum_congr rfl (fun i _ => by
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring)))
    _ = ∑ j ∈ P, ∑ k ∈ P, (y j * y k) * ∑ i ∈ P, A i j * A i k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ j ∈ P, ∑ k ∈ P, (y j * y k) * ((if j = k then 21 / 100 * Q else 0) + c) :=
        Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun k hk =>
          mul_le_mul_of_nonneg_left (hgram j hj k hk) (mul_nonneg (hy0 j) (hy0 k))))
    _ = ∑ j ∈ P, (21 / 100 * Q * y j ^ 2 + c * (y j * l)) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
          hj, if_true]
        rw [hl, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hyP]
        ring

omit [DecidableEq V] in
lemma perron_frob (H : V → V → ℝ) (P : Finset V) (Q : ℝ) (y : V → ℝ)
    (hyP : ∑ i ∈ P, y i ^ 2 = 1) (hHF : 10000 * ∑ i, ∑ j, H i j ^ 2 ≤ 841 * Q) :
    10000 * ∑ i ∈ P, (∑ j ∈ P, H i j * y j) ^ 2 ≤ 841 * Q := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hHF
  calc ∑ i ∈ P, (∑ j ∈ P, H i j * y j) ^ 2 ≤ ∑ i ∈ P, ∑ j ∈ P, H i j ^ 2 :=
        Finset.sum_le_sum (fun i _ => by
          have := Finset.sum_mul_sq_le_sq_mul_sq P (fun j => H i j) y
          rwa [hyP, mul_one] at this)
    _ ≤ ∑ i ∈ P, ∑ j, H i j ^ 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The Perron vector estimate of Section 4. -/
lemma perron_bound (A H : V → V → ℝ) (P : Finset V) (a w : V → ℝ) (b c r Q : ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (hH0 : ∀ i j, 0 ≤ H i j)
    (hAs : ∀ i j, A i j = A j i) (hHs : ∀ i j, H i j = H j i)
    (hQ : 64 ≤ Q) (hb : b = c * r) (hc : 2 ≤ c) (hr : 1 ≤ r) (hbQ : 16 * b ^ 2 ≤ Q)
    (hrb : 32 * (r * b) ≤ Q)
    (hcol : ∀ j ∈ P, ∑ i ∈ P, (A i j + H i j) ≤ a j + w j)
    (hw0 : ∀ j ∈ P, 0 ≤ w j) (hw : 2 * ∑ j ∈ P, w j ≤ r * b)
    (hmom : ∑ j ∈ P, (a j - b) ^ 2 ≤ r * b * Q)
    (hHF : 10000 * ∑ i, ∑ j, H i j ^ 2 ≤ 841 * Q)
    (hgram : ∀ j ∈ P, ∀ l ∈ P, ∑ i ∈ P, A i j * A i l ≤ (if j = l then 21 / 100 * Q else 0) + c)
    (x : V → ℝ) :
    ∑ i, (∑ j, (if i ∈ P ∧ j ∈ P then A i j + H i j else 0) * x j) ^ 2 ≤
      (8281 / 10000 * Q) * ∑ i, x i ^ 2 := by
  obtain ⟨q, hq0, hqQ⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  have hfin : 8281 / 10000 * Q = (91 / 100 * q) ^ 2 := by rw [← hqQ]; ring
  rw [hfin]
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hbq : 4 * b ≤ q := by
    refine abs_le_of_sq_le_sq' ?_ hq0.le |>.2
    rw [hqQ]; linarith
  refine opnorm_bound (fun i j => if i ∈ P ∧ j ∈ P then A i j + H i j else 0) ?_ ?_
    (91 / 100 * q) ?_ x
  · intro i j; rw [hAs i j, hHs i j]; simp only [and_comm]
  · intro i j; split_ifs
    · exact add_nonneg (hA0 i j) (hH0 i j)
    · exact le_rfl
  · intro y hy0 hy1 hsub
    have hrow : ∀ i ∈ P, ∑ j, (if i ∈ P ∧ j ∈ P then A i j + H i j else 0) * y j =
        ∑ j ∈ P, A i j * y j + ∑ j ∈ P, H i j * y j := by
      intro i hi
      rw [← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ P)]
      have h1 : ∑ j ∈ univ.filter (fun j => ¬ j ∈ P),
          (if i ∈ P ∧ j ∈ P then A i j + H i j else 0) * y j = 0 :=
        Finset.sum_eq_zero (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
      rw [h1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl (fun j hj => by simp [hi, hj]; ring)
    have hoff : ∀ i, i ∉ P → y i = 0 := by
      intro i hi
      have h1 := hsub i
      simp only [hi, false_and, if_false, zero_mul, Finset.sum_const_zero] at h1
      have h2 := hy0 i
      nlinarith
    have hyP : ∑ i ∈ P, y i ^ 2 = 1 := by
      rw [← hy1]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      rw [hoff i hi]; norm_num
    have hsub' : ∀ i ∈ P, 91 / 100 * q * y i ≤ ∑ j ∈ P, A i j * y j + ∑ j ∈ P, H i j * y j :=
      fun i hi => (hrow i hi) ▸ hsub i
    set l := ∑ i ∈ P, y i with hl
    have hl0 : 0 ≤ l := Finset.sum_nonneg (fun i _ => hy0 i)
    have h1 : 91 / 100 * q * l ≤ ∑ j ∈ P, (a j + w j) * y j := by
      calc 91 / 100 * q * l = ∑ i ∈ P, 91 / 100 * q * y i := by rw [hl, Finset.mul_sum]
        _ ≤ ∑ i ∈ P, (∑ j ∈ P, A i j * y j + ∑ j ∈ P, H i j * y j) := Finset.sum_le_sum hsub'
        _ = ∑ i ∈ P, ∑ j ∈ P, (A i j + H i j) * y j :=
            Finset.sum_congr rfl (fun i _ => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun j _ => by ring))
        _ = ∑ j ∈ P, ∑ i ∈ P, (A i j + H i j) * y j := Finset.sum_comm
        _ = ∑ j ∈ P, (∑ i ∈ P, (A i j + H i j)) * y j :=
            Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
        _ ≤ _ := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hcol j hj) (hy0 j))
    have hy_le : ∀ j ∈ P, y j ≤ 1 := by
      intro j hj
      have h2 := Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) hj
      simp only [hyP] at h2
      have := hy0 j
      nlinarith
    set v1 := ∑ j ∈ P, (a j - b) * y j with hv1
    set v2 := ∑ j ∈ P, w j * y j with hv2
    have h2 : (91 / 100 * q - b) * l ≤ v1 + v2 := by
      have : ∑ j ∈ P, (a j + w j) * y j = v1 + v2 + b * l := by
        rw [hv1, hv2, hl, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [this] at h1; linarith
    have h3 : v1 ^ 2 ≤ r * b * Q := by
      have := Finset.sum_mul_sq_le_sq_mul_sq P (fun j => a j - b) y
      rw [hyP, mul_one] at this
      exact this.trans hmom
    have h4 : 2 * v2 ≤ r * b := by
      refine le_trans ?_ hw
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj => ?_)) (by norm_num)
      have := hw0 j hj; have := hy_le j hj; nlinarith
    have h40 : 0 ≤ v2 := Finset.sum_nonneg (fun j hj => mul_nonneg (hw0 j hj) (hy0 j))
    have h11 := perron_num b c r Q q l v1 v2 hq0 hqQ hQ hb hc hr hbq hrb hl0 h2 h3 h4 h40
    have g1 := perron_gram A P c Q y hy0 hyP hgram
    rw [← hl] at g1
    have g2 := perron_frob H P Q y hyP hHF
    have g3 : 8281 / 10000 * Q ≤ 91 / 62 * ∑ i ∈ P, (∑ j ∈ P, A i j * y j) ^ 2 +
        91 / 29 * ∑ i ∈ P, (∑ j ∈ P, H i j * y j) ^ 2 := by
      calc 8281 / 10000 * Q = ∑ i ∈ P, (91 / 100 * q * y i) ^ 2 := by
            simp only [mul_pow, ← Finset.mul_sum, hyP, hqQ]; norm_num
        _ ≤ ∑ i ∈ P, (91 / 62 * (∑ j ∈ P, A i j * y j) ^ 2 +
              91 / 29 * (∑ j ∈ P, H i j * y j) ^ 2) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have k1 := pow_le_pow_left₀ (by have := hy0 i; positivity) (hsub' i hi) 2
            nlinarith [sq_nonneg (29 * ∑ j ∈ P, A i j * y j - 62 * ∑ j ∈ P, H i j * y j)]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith

end Erdos558Completion
