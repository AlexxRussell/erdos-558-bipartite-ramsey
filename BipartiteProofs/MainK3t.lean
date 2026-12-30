module

public import BipartiteProofs.Rows
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Finite multicolor Ramsey bound for K_{3,t}

The parameter m in the strict threshold is one less than the number of vertices.
The least forcing order is therefore at most two plus the floor of the threshold.
-/

namespace Erdos558K3t

open SimpleGraph

noncomputable def K_val (t k : ℕ) : ℝ := ((t - 2 : ℕ) : ℝ) * (k : ℝ) + 3

noncomputable def rho_val (t k : ℕ) : ℝ :=
  (K_val t k + Real.sqrt ((K_val t k) ^ 2 - 4 * (((t - 2 : ℕ) : ℝ) + 2))) / 2

noncomputable def k3t_bound (t k : ℕ) : ℕ :=
  2 + Nat.floor ((k : ℝ) ^ 2 * rho_val t k + (k : ℝ))

theorem erdos558_k3t_coloring_of_gt (t k m : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k)
    (hm : (m : ℝ) > (k : ℝ) ^ 2 * rho_val t k + (k : ℝ))
    (C : TopEdgeLabeling (Fin (m + 1)) (Fin k)) :
    ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i := by
  have ha : 1 ≤ t - 2 := by omega
  exact force_copy (by exact_mod_cast ha) (by exact_mod_cast hk) hm C

theorem erdos558_k3t_coloring (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k)
    (C : SimpleGraph.TopEdgeLabeling (Fin (k3t_bound t k)) (Fin k)) :
    ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i := by
  revert C
  rw [k3t_bound, Nat.add_comm 2]
  intro C
  exact erdos558_k3t_coloring_of_gt t k _ ht hk (Nat.lt_succ_floor _) C

theorem erdos558_k3t_ramsey (t k R : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k)
    (hR : IsLeast {m : ℕ | ∀ C : SimpleGraph.TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ k3t_bound t k :=
  hR.2 (erdos558_k3t_coloring t k ht hk)

/-- A sufficient integer condition for an additional saving b in the polynomial bound. -/
lemma k3t_bound_with_saving (t k b : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k)
    (hb : (k + b) * ((t - 2) * k + 3) ≤ k ^ 2 * ((t - 2) + 2)) :
    k3t_bound t k + b ≤ (t - 2) * k ^ 3 + 3 * k ^ 2 + 1 := by
  let a : ℝ := (t - 2 : ℕ)
  let r := rho_val t k
  let z := (k : ℝ) ^ 2 * r + k
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (show 1 ≤ t - 2 by omega)
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : a * k + 2 < r ∧ r * (a * k + 3 - r) = a + 2 ∧ r < a * k + 3 :=
    root_properties ha hk'
  have hr0 : 0 < r := by nlinarith [hr.1]
  have hb' : ((k : ℝ) + b) * (a * k + 3) ≤ (k : ℝ) ^ 2 * (a + 2) := by
    unfold a
    exact_mod_cast hb
  have hs : (k : ℝ) + b < (k : ℝ) ^ 2 * (a * k + 3 - r) := by
    apply lt_of_mul_lt_mul_left _ hr0.le
    calc
      r * ((k : ℝ) + b) < (k + (b : ℝ)) * (a * k + 3) := by
        rw [mul_comm r]
        exact mul_lt_mul_of_pos_left hr.2.2 (by positivity)
      _ ≤ (k : ℝ) ^ 2 * (a + 2) := hb'
      _ = r * ((k : ℝ) ^ 2 * (a * k + 3 - r)) := by
        rw [← hr.2.1]
        ring
  have hz : 0 ≤ z := by unfold z; positivity
  have hfloor : (Nat.floor z : ℝ) + b < a * k ^ 3 + 3 * (k : ℝ) ^ 2 := by
    have h := Nat.floor_le hz
    unfold z at *
    linarith only [h, hs]
  unfold a at hfloor
  have hn : Nat.floor z + b < (t - 2) * k ^ 3 + 3 * k ^ 2 := by exact_mod_cast hfloor
  change 2 + Nat.floor z + b ≤ _
  omega

theorem k3t_bound_le_poly (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    k3t_bound t k ≤ (t - 2) * k ^ 3 + 3 * k ^ 2 + 1 := by
  apply k3t_bound_with_saving t k 0 ht hk
  nlinarith

theorem k33_bound_le_poly (k : ℕ) (hk : 3 ≤ k) :
    k3t_bound 3 k ≤ k ^ 3 + 3 * k ^ 2 := by
  have h := k3t_bound_with_saving 3 k 1 le_rfl (by omega) (by norm_num; nlinarith)
  simpa using h

theorem erdos558_k3t_poly_bound (t k R : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ (t - 2) * k ^ 3 + 3 * k ^ 2 + 1 :=
  (erdos558_k3t_ramsey t k R ht hk hR).trans (k3t_bound_le_poly t k ht hk)

theorem erdos558_k33_poly_bound (k R : ℕ) (hk : 3 ≤ k)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin 3) ⊑ C.labelGraph i} R) :
    R ≤ k ^ 3 + 3 * k ^ 2 :=
  (erdos558_k3t_ramsey 3 k R le_rfl (by omega) hR).trans (k33_bound_le_poly k hk)

theorem Proof.erdos558_k3t_sInf (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ sInf S ≤ k3t_bound t k ∧
      sInf S ≤ (t - 2) * k ^ 3 + 3 * k ^ 2 + 1 := by
  intro S
  have hne : S.Nonempty := ⟨k3t_bound t k, erdos558_k3t_coloring t k ht hk⟩
  have hR : IsLeast S (sInf S) := ⟨Nat.sInf_mem hne, fun _ h => Nat.sInf_le h⟩
  exact ⟨hR, erdos558_k3t_ramsey t k _ ht hk hR, erdos558_k3t_poly_bound t k _ ht hk hR⟩

theorem Proof.erdos558_k33_sInf (k : ℕ) (hk : 3 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 3) (Fin 3) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧ sInf S ≤ k ^ 3 + 3 * k ^ 2 := by
  have hR := (Proof.erdos558_k3t_sInf 3 k le_rfl (by omega)).1
  exact ⟨hR, erdos558_k33_poly_bound k _ hk hR⟩

/-- Explicit uniform remainder in the expansion of the real threshold. -/
lemma threshold_error {a k : ℝ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    let e := k ^ 2 * upperRoot a k + k - (a * k ^ 3 + 3 * k ^ 2 - 2 * k / a)
    0 < e ∧ e < 9 := by
  intro e
  let r := upperRoot a k
  have hr : a * k + 2 < r ∧ r * (a * k + 3 - r) = a + 2 ∧ r < a * k + 3 :=
    root_properties ha hk
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  have hkr : k < r := by nlinarith [hr.1]
  have har : 0 < a * r := mul_pos ha0 (hk0.trans hkr)
  have he : a * r * e = k * (a + 2) * (r - a * k) := by
    change a * r * (k ^ 2 * r + k - (a * k ^ 3 + 3 * k ^ 2 - 2 * k / a)) = _
    field_simp
    linear_combination -a * k * hr.2.1
  constructor
  · apply pos_of_mul_pos_right _ har.le
    rw [he]
    exact mul_pos (by positivity) (by linarith [hr.1])
  · apply lt_of_mul_lt_mul_left _ har.le
    rw [he]
    calc
      _ < k * (a + 2) * 3 := mul_lt_mul_of_pos_left (by linarith [hr.2.2]) (by positivity)
      _ ≤ k * (3 * a) * 3 := by nlinarith
      _ ≤ a * r * 9 := by nlinarith

/-- In particular the O(1) remainder for the integer upper bound is uniform in t. -/
theorem k3t_bound_expansion (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    let a : ℝ := (t - 2 : ℕ)
    let e := (k3t_bound t k : ℝ) - (a * k ^ 3 + 3 * k ^ 2 - 2 * k / a)
    1 < e ∧ e < 11 := by
  intro a e
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (show 1 ≤ t - 2 by omega)
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 0 < upperRoot a k := by nlinarith [(root_properties ha hk').1]
  let z := (k : ℝ) ^ 2 * upperRoot a k + k
  have h0 : 0 ≤ z := by unfold z; positivity
  have hB : (k3t_bound t k : ℝ) = 2 + (Nat.floor z : ℝ) := by
    change ((2 + Nat.floor z : ℕ) : ℝ) = _
    push_cast
    rfl
  obtain ⟨hlo, hhi⟩ := threshold_error ha hk'
  unfold e
  rw [hB]
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one z
  unfold z at *
  constructor <;> linarith only [hlo, hhi, h1, h2]

end Erdos558K3t
