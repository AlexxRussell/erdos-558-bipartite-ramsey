module

public import BipartiteProofs.CompletionMoment

@[expose] public section

/-!
# Vertex completion, Section 3: repairing the defects touching the full-degree set
-/

namespace Erdos558Completion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℤ} {c r Q : ℤ}

/-- Columns with a nonzero defect in a full-degree row. -/
def Ys (c Q : ℤ) (A : V → V → ℤ) : Finset V :=
  univ.filter (fun i => ∃ x ∈ zers (sv Q A), defect c Q A x i ≠ 0)

/-- Full-degree rows with a nonzero defect. -/
def Ts (c Q : ℤ) (A : V → V → ℤ) : Finset V :=
  (zers (sv Q A)).filter (fun x => ∃ i, defect c Q A x i ≠ 0)

lemma mem_Ys {i : V} : i ∈ Ys c Q A ↔ ∃ x ∈ zers (sv Q A), defect c Q A x i ≠ 0 := by
  simp [Ys]

lemma Ctx.zrow (h : Ctx A c r Q) {x : V} (hx : x ∈ zers (sv Q A)) (j : V) :
    0 ≤ defect c Q A x j ∧ defect c Q A x j ≤ c := by
  by_cases hj : x = j
  · subst hj; rw [h.defect_diag, mem_zers.mp hx]
    exact ⟨le_rfl, by have := h.hc; linarith⟩
  · exact h.defect_off hj

lemma Ctx.zcomm (h : Ctx A c r Q) {x y : V} (hx : x ∈ zers (sv Q A)) (hy : y ∈ zers (sv Q A)) :
    ∑ l, A x l * defect c Q A l y = ∑ l, defect c Q A x l * A l y := by
  have := commutator c Q A h.sym x y
  rw [mem_zers.mp hx, mem_zers.mp hy] at this
  linarith

lemma Ctx.card_Ts (h : Ctx A c r Q) (m : Mom A c r Q) :
    (#(Ts c Q A) : ℤ) ≤ r * (c * r) * (Q + 2) := by
  refine le_trans ?_ m.tau
  have h1 : ∑ x ∈ Ts c Q A, (1 : ℤ) = #(Ts c Q A) := by simp
  rw [← h1]
  calc ∑ x ∈ Ts c Q A, (1 : ℤ) ≤ ∑ x ∈ Ts c Q A, ∑ j, defect c Q A x j := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        obtain ⟨hxZ, i, hi⟩ := Finset.mem_filter.mp hx
        have h2 := Finset.single_le_sum (f := fun j => defect c Q A x j)
          (fun j _ => (h.zrow hxZ j).1) (Finset.mem_univ i)
        have h3 := (h.zrow hxZ i).1
        have h4 : 1 ≤ defect c Q A x i := by omega
        exact h4.trans h2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x hx _ => Finset.sum_nonneg (fun j _ => (h.zrow hx j).1))

lemma Ctx.exists_zero_row (h : Ctx A c r Q) (m : Mom A c r Q) :
    ∃ w ∈ zers (sv Q A), ∀ j, defect c Q A w j = 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : zers (sv Q A) ⊆ Ts c Q A := fun x hx => by
    obtain ⟨j, hj⟩ := hcon x hx
    exact Finset.mem_filter.mpr ⟨hx, j, hj⟩
  have h2 : (#(zers (sv Q A)) : ℤ) ≤ #(Ts c Q A) := by exact_mod_cast Finset.card_le_card h1
  have h3 := h2.trans (h.card_Ts m)
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * c by have := h.hc; linarith)
  have h5 := m.z_ge
  have h6 := h.hQ
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have h7 : (16 * (c * r) ^ 2) * (Q + 2) ≤ Q * (Q + 2) :=
    mul_le_mul_of_nonneg_right h6 (by linarith)
  have h8 : 64 * Q ≤ Q * Q := mul_le_mul_of_nonneg_right n3 (by linarith)
  linarith

/-- Neighbours in `Z` of a member of `Y` are defective rows. -/
lemma Ctx.nbr_Ts (h : Ctx A c r Q) {i y : V} (hi : i ∈ Ys c Q A) (hy : y ∈ zers (sv Q A))
    (hAy : A y i = 1) : y ∈ Ts c Q A := by
  obtain ⟨x, hx, hxi⟩ := mem_Ys.mp hi
  refine Finset.mem_filter.mpr ⟨hy, ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := h.zcomm hy hx
  have h2 : ∑ l, defect c Q A y l * A l x = 0 :=
    Finset.sum_eq_zero (fun l _ => by rw [hcon l, zero_mul])
  rw [h2] at h1
  have h3 : ∀ l ∈ (univ : Finset V), 0 ≤ A y l * defect c Q A l x := fun l _ => by
    rw [defect_symm c Q A h.sym l x]; exact mul_nonneg (h.nn y l) (h.zrow hx l).1
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg h3).mp h1 i (Finset.mem_univ i)
  rw [hAy, one_mul, defect_symm c Q A h.sym i x] at h4
  exact hxi h4

lemma Ctx.card_Ys (h : Ctx A c r Q) (m : Mom A c r Q) : (#(Ys c Q A) : ℤ) < 2 * (r * (c * r)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have hrb : 0 < r * (c * r) := by have := h.hr; positivity
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = 2 * (r * (c * r)) :=
    ⟨(2 * (r * (c * r))).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hle : N ≤ #(Ys c Q A) := by rw [← hN] at hcon; exact_mod_cast hcon
  obtain ⟨Y', hY', hcY⟩ := Finset.exists_subset_card_eq hle
  have h1 := h.pair_count (Ts c Q A) Y'
  have h2 : ∑ i ∈ Ts c Q A, ∑ w ∈ Y', A i w = ∑ w ∈ Y', ∑ i ∈ Ts c Q A, A i w := Finset.sum_comm
  have h3 : ∀ w ∈ Y', dZ Q A w ≤ ∑ i ∈ Ts c Q A, A i w := by
    intro w hw
    unfold dZ
    have h31 : ∑ i ∈ Ts c Q A, A i w = ∑ i ∈ zers (sv Q A), A w i := by
      rw [Finset.sum_congr rfl (fun i _ => h.sym i w)]
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hni => ?_)
      rcases h.bin w i with h32 | h32
      · exact h32
      · exact absurd (h.nbr_Ts (hY' hw) hi (by rw [h.sym]; exact h32)) hni
    rw [h31]
  have h4 : 79 * Q * (N : ℤ) ≤ 100 * ∑ w ∈ Y', ∑ i ∈ Ts c Q A, A i w := by
    have h41 : ∑ _w ∈ Y', 79 * Q = 79 * Q * (N : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcY]; ring
    rw [← h41, Finset.mul_sum]
    exact Finset.sum_le_sum (fun w hw => (m.dz_ge w).trans
      (mul_le_mul_of_nonneg_left (h3 w hw) (by norm_num)))
  have h5 : ∑ i ∈ Ts c Q A, (3 * (∑ w ∈ Y', A i w) - (∑ w ∈ Y', A i w) ^ 2) ≤
      2 * (#(Ts c Q A) : ℤ) := by
    have h51 : ∑ _i ∈ Ts c Q A, (2 : ℤ) = 2 * (#(Ts c Q A) : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [← h51]
    refine Finset.sum_le_sum (fun i _ => ?_)
    generalize ∑ w ∈ Y', A i w = f
    rcases le_or_gt f 1 with hf | hf
    · nlinarith
    · nlinarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h2] at h5
  rw [hcY] at h1
  have h6 := h.card_Ts m
  have h7 : c * (N : ℤ) = 2 * (c * r) ^ 2 := by rw [hN]; ring
  have h8 : (N : ℤ) * (8 * (2 * (c * r) ^ 2)) ≤ N * Q :=
    mul_le_mul_of_nonneg_left (by have := h.hQ; linarith) (by positivity)
  rw [← h7] at h8
  have h9 : 0 ≤ c * (N : ℤ) := by rw [h7]; positivity
  have h10 : 64 * (r * (c * r)) ≤ Q * (r * (c * r)) := mul_le_mul_of_nonneg_right n3 hrb.le
  have h11 : (N : ℤ) * Q = 2 * (r * (c * r)) * Q := by rw [hN]
  generalize ∑ w ∈ Y', ∑ i ∈ Ts c Q A, A i w = e at *
  generalize ∑ i ∈ Ts c Q A, (∑ w ∈ Y', A i w) ^ 2 = f2 at *
  linarith

/-- Private neighbours. -/
lemma Ctx.private_nbr (h : Ctx A c r Q) (m : Mom A c r Q) (i : V) :
    ∃ x, i ∈ Ys c Q A → x ∈ zers (sv Q A) ∧ x ∉ Ys c Q A ∧ A x i = 1 ∧
      ∀ j ∈ Ys c Q A, A x j ≠ 0 → j = i := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ x ∈ zers (sv Q A), x ∉ Ys c Q A → A x i = 1 →
      ∃ j ∈ Ys c Q A, A x j ≠ 0 ∧ j ≠ i := fun x => (hcon x).2
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
  have h1 : dZ Q A i ≤ ∑ x, ((if x ∈ Ys c Q A then (1 : ℤ) else 0) +
      ∑ j ∈ (Ys c Q A).erase i, A i x * A x j) := by
    unfold dZ
    refine le_trans (Finset.sum_le_sum (fun x hx => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => ?_))
    · have h0 : 0 ≤ ∑ j ∈ (Ys c Q A).erase i, A i x * A x j :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (h.nn _ _) (h.nn _ _))
      by_cases hxY : x ∈ Ys c Q A
      · simp only [hxY, if_true]; linarith [h.le_one i x]
      · simp only [hxY, if_false, zero_add]
        rcases h.bin i x with h2 | h2
        · rw [h2]; simp
        · obtain ⟨j, hj, hj1, hji⟩ := hall x hx hxY (by rw [h.sym]; exact h2)
          have h3 : A x j = 1 := (h.bin x j).resolve_left hj1
          have h4 := Finset.single_le_sum (f := fun j => A i x * A x j)
            (fun j _ => mul_nonneg (h.nn i x) (h.nn x j)) (Finset.mem_erase.mpr ⟨hji, hj⟩)
          simp only [h2, h3] at h4 ⊢
          linarith
    · have h0 : 0 ≤ ∑ j ∈ (Ys c Q A).erase i, A i x * A x j :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (h.nn _ _) (h.nn _ _))
      split_ifs <;> linarith
  have h2 : ∑ x, ((if x ∈ Ys c Q A then (1 : ℤ) else 0) +
      ∑ j ∈ (Ys c Q A).erase i, A i x * A x j) ≤ (1 + c) * #(Ys c Q A) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h3 : ∑ x, (if x ∈ Ys c Q A then (1 : ℤ) else 0) = #(Ys c Q A) := by simp
    have h4 : ∑ j ∈ (Ys c Q A).erase i, ∑ x, A i x * A x j ≤ c * #(Ys c Q A) := by
      calc _ ≤ ∑ _j ∈ (Ys c Q A).erase i, c :=
            Finset.sum_le_sum (fun j hj => h.cod i j (Finset.ne_of_mem_erase hj).symm)
        _ = c * #((Ys c Q A).erase i) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by have := h.hc; linarith)
            exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    rw [h3]; linarith
  have h3 := h.card_Ys m
  have h4 := m.dz_ge i
  have h5 : (1 + c) * (#(Ys c Q A) : ℤ) ≤ (1 + c) * (2 * (r * (c * r))) :=
    mul_le_mul_of_nonneg_left h3.le (by have := h.hc; linarith)
  have h6 := h.hQ
  linarith

/-- The correction matrix produced by Section 3. -/
structure Rep (A : V → V → ℤ) (c r Q : ℤ) (H : V → V → ℤ) : Prop where
  sym : ∀ i j, H i j = H j i
  nn : ∀ i j, 0 ≤ H i j
  zero : ∀ x ∈ zers (sv Q A), ∀ j, H x j = 0
  rep : ∀ x ∈ zers (sv Q A), ∀ i, defect c Q A x i = ∑ j, A x j * H j i
  even_cQ : ∃ e, c * Q = 2 * e
  even_diag : ∀ i, ∃ e, H i i = 2 * e
  row : ∀ i, 79 * Q * ∑ j, H i j ≤ 100 * ∑ x ∈ zers (sv Q A), defect c Q A x i
  frob : 10000 * ∑ i, ∑ j, H i j ^ 2 ≤ 841 * Q

/-- Parity at a full-degree row. -/
lemma Ctx.row_parity [LinearOrder V] (h : Ctx A c r Q) {x : V} (hx : x ∈ zers (sv Q A)) :
    ∃ e, ∑ j, A x j * defect c Q A x j = c * Q - 2 * e := by
  obtain ⟨e, he⟩ := double_sum_parity (fun j l => A x j * A x l * A l j)
    (fun i j => by rw [h.sym j i]; ring)
  refine ⟨e, ?_⟩
  have h1 : ∑ j, A x j * A x j * A j j = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [h.diag j, mul_zero])
  rw [h1, zero_add] at he
  rw [← he]
  have h2 : ∀ j, A x j * defect c Q A x j = c * A x j - ∑ l, A x j * A x l * A l j := by
    intro j
    have h3 : ∑ l, A x j * A x l * A l j = A x j * ∑ l, A x l * A l j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h3]; unfold defect
    by_cases hj : x = j
    · subst hj; rw [h.diag]; ring
    · simp only [hj, if_false]; ring
  rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h4 : ∑ j, A x j = Q := by
    have := mem_zers.mp hx; unfold sv at this; linarith
  rw [h4]

theorem Ctx.repair [LinearOrder V] (h : Ctx A c r Q) (m : Mom A c r Q) :
    ∃ H : V → V → ℤ, Rep A c r Q H := by
  choose f hf using h.private_nbr m
  have hsupp : ∀ x ∈ zers (sv Q A), ∀ j, j ∉ Ys c Q A → defect c Q A x j = 0 := by
    intro x hx j hj
    by_contra hcon
    exact hj (mem_Ys.mpr ⟨x, hx, hcon⟩)
  have hsupp' : ∀ x ∈ zers (sv Q A), ∀ j, j ∉ Ys c Q A → defect c Q A j x = 0 := by
    intro x hx j hj; rw [defect_symm c Q A h.sym]; exact hsupp x hx j hj
  -- equation (3)
  have h3 : ∀ i ∈ Ys c Q A, ∀ x ∈ zers (sv Q A),
      defect c Q A x i = ∑ j, defect c Q A (f i) j * A j x := by
    intro i hi x hx
    obtain ⟨f1, f2, f3, f4⟩ := hf i hi
    rw [← h.zcomm f1 hx, Finset.sum_eq_single i]
    · rw [f3, one_mul, defect_symm c Q A h.sym]
    · intro j _ hji
      by_cases hj : j ∈ Ys c Q A
      · have : A (f i) j = 0 := by
          by_contra h5; exact hji (f4 j hj h5)
        rw [this, zero_mul]
      · rw [hsupp' x hx j hj, mul_zero]
    · intro h5; exact absurd (Finset.mem_univ i) h5
  have hsymY : ∀ i ∈ Ys c Q A, ∀ j ∈ Ys c Q A,
      defect c Q A (f j) i = defect c Q A (f i) j := by
    intro i hi j hj
    obtain ⟨f1, f2, f3, f4⟩ := hf j hj
    rw [h3 i hi (f j) f1, Finset.sum_eq_single j]
    · rw [h.sym j, f3, mul_one]
    · intro l _ hlj
      by_cases hl : l ∈ Ys c Q A
      · have : A l (f j) = 0 := by
          rw [h.sym]; by_contra h5; exact hlj (f4 l hl h5)
        rw [this, mul_zero]
      · rw [hsupp _ (hf i hi).1 l hl, zero_mul]
    · intro h5; exact absurd (Finset.mem_univ j) h5
  have hYZ : ∀ i ∈ Ys c Q A, i ∉ zers (sv Q A) := by
    intro i hi hiZ
    obtain ⟨x, hx, hxi⟩ := mem_Ys.mp hi
    apply hxi
    rw [h3 i hi x hx]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : j ∈ Ys c Q A
    · rw [← hsymY i hi j hj, defect_symm c Q A h.sym, hsupp i hiZ _ (hf j hj).2.1, zero_mul]
    · rw [hsupp _ (hf i hi).1 j hj, zero_mul]
  let H : V → V → ℤ := fun i j =>
    if i ∈ Ys c Q A ∧ j ∈ Ys c Q A then defect c Q A (f i) j else 0
  have Hsym : ∀ i j, H i j = H j i := by
    intro i j
    by_cases hij : i ∈ Ys c Q A ∧ j ∈ Ys c Q A
    · simp only [H, hij]; exact (hsymY i hij.1 j hij.2).symm
    · have hji : ¬ (j ∈ Ys c Q A ∧ i ∈ Ys c Q A) := fun h => hij h.symm
      simp only [H, hij, hji, if_false]
  have Hnn : ∀ i j, 0 ≤ H i j ∧ H i j ≤ c := by
    intro i j
    by_cases hij : i ∈ Ys c Q A ∧ j ∈ Ys c Q A
    · simp only [H, hij, and_self, if_true]; exact h.zrow (hf i hij.1).1 j
    · simp only [H, hij, if_false]; exact ⟨le_rfl, by have := h.hc; linarith⟩
  have Hzero : ∀ x ∈ zers (sv Q A), ∀ j, H x j = 0 := by
    intro x hx j
    have : ¬ (x ∈ Ys c Q A ∧ j ∈ Ys c Q A) := fun h5 => hYZ x h5.1 hx
    simp only [H, this, if_false]
  have Hrep : ∀ x ∈ zers (sv Q A), ∀ i, defect c Q A x i = ∑ j, A x j * H j i := by
    intro x hx i
    by_cases hi : i ∈ Ys c Q A
    · rw [h3 i hi x hx]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Hsym j i, h.sym x j]
      by_cases hj : j ∈ Ys c Q A
      · simp only [H, hi, hj, and_self, if_true]; ring
      · simp only [H, hj, and_false, if_false]; rw [hsupp _ (hf i hi).1 j hj]; ring
    · rw [hsupp x hx i hi]
      refine (Finset.sum_eq_zero (fun j _ => ?_)).symm
      simp only [H, hi, and_false, if_false, mul_zero]
  have Hrow : ∀ i, 79 * Q * ∑ j, H i j ≤ 100 * ∑ x ∈ zers (sv Q A), defect c Q A x i := by
    intro i
    have h5 : ∑ x ∈ zers (sv Q A), defect c Q A x i = ∑ j, H j i * dZ Q A j := by
      rw [Finset.sum_congr rfl (fun x hx => Hrep x hx i)]
      exact h.swap_weight _ (fun j => H j i)
    rw [h5, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [Hsym i j]
    have := mul_le_mul_of_nonneg_left (m.dz_ge j) (Hnn j i).1
    linarith
  obtain ⟨w, hwZ, hw⟩ := h.exists_zero_row m
  have hcQ : ∃ e, c * Q = 2 * e := by
    obtain ⟨e, he⟩ := h.row_parity hwZ
    refine ⟨e, ?_⟩
    rw [Finset.sum_eq_zero (fun j _ => by rw [hw j, mul_zero])] at he
    linarith
  refine ⟨H, Hsym, fun i j => (Hnn i j).1, Hzero, Hrep, hcQ, ?_, Hrow, ?_⟩
  · intro i
    by_cases hi : i ∈ Ys c Q A
    · obtain ⟨f1, f2, f3, f4⟩ := hf i hi
      obtain ⟨e, he⟩ := h.row_parity f1
      obtain ⟨e', he'⟩ := hcQ
      refine ⟨e' - e, ?_⟩
      have h5 : ∑ j, A (f i) j * defect c Q A (f i) j = defect c Q A (f i) i := by
        rw [Finset.sum_eq_single i]
        · rw [f3, one_mul]
        · intro j _ hji
          by_cases hj : j ∈ Ys c Q A
          · have : A (f i) j = 0 := by
              by_contra h5; exact hji (f4 j hj h5)
            rw [this, zero_mul]
          · rw [hsupp _ f1 j hj, mul_zero]
        · intro h5; exact absurd (Finset.mem_univ i) h5
      simp only [H, hi, and_self, if_true]
      linarith
    · exact ⟨0, by simp only [H, hi, false_and, if_false, mul_zero]⟩
  · have h5 : ∑ i, ∑ j, H i j ^ 2 ≤ c * ∑ i, ∑ j, H i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have := Hnn i j
      nlinarith
    have h6 : 79 * Q * ∑ i, ∑ j, H i j ≤ 100 * (r * (c * r) * (Q + 2)) := by
      have h7 := m.tau
      rw [Finset.sum_comm] at h7
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h7 (by norm_num))
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => Hrow i)
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h.nums
    have hc := h.hc
    have hQ := h.hQ
    generalize ∑ i, ∑ j, H i j = σ at *
    generalize ∑ i, ∑ j, H i j ^ 2 = φ at *
    have h8 : 79 * (Q * φ) ≤ 100 * ((c * r) ^ 2 * (Q + 2)) := by
      have k1 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 79 * Q by linarith)
      have k2 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ c by linarith)
      linarith
    have h9 : (16 * (c * r) ^ 2) * (Q + 2) ≤ Q * (Q + 2) :=
      mul_le_mul_of_nonneg_right hQ (by linarith)
    have h10 : 64 * Q ≤ Q * Q := mul_le_mul_of_nonneg_right n3 (by linarith)
    refine le_of_mul_le_mul_left ?_ (show 0 < Q by linarith)
    linarith

end Erdos558Completion
