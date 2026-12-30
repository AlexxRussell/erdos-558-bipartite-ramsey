module

public import BipartiteProofs.CommonCoreK2t
public import BipartiteProofs.TheoremA2Core
public import BipartiteProofs.TheoremA2LargeK
public import BipartiteProofs.TheoremA2SmallK
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# Canonical Export Module for Erdos Problem #558 (Theorem A2, `K_{2,t}`)

Exports unconditional Theorem A2 matching the exact `SimpleGraph.TopEdgeLabeling`
and non-induced `SimpleGraph.completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i`
formulation from `FormalConjectures/ErdosProblems/558.lean`:

1. Self-contained base case `r = 0` (`R_k(K_{2,t}) <= (t - 1) * k^2 + k + 1` for all
   `t >= 2`, `k >= 2`; prior art: Chung-Graham 1975, Omar 7 Dec 2026, theslyprofessor 23 Dec 2026).
2. Theorem A2 (`R_k(K_{2,t}) <= (t - 1) * k^2 + k + 1 - r` for ALL even `t >= 4`,
   ALL even `k >= 2`, and ALL `r >= 1` with `(t - 1) * r^2 + r <= k`, zero exceptions).
3. Equivalent `Nat.sqrt`, `Real.sqrt` (`Nat.floor`), and `sInf` Ramsey forms.

-/

namespace Erdos558Main

open SimpleGraph Erdos558Proof

private lemma has_mono_k2t_of_no_small_S (m c k r : ℕ) (hk : 1 ≤ k)
    (hm : (m : ℤ) = (k : ℤ) * ((c : ℤ) * (k : ℤ) + 1) + 1 - (r : ℤ))
    (hkill : ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      K2tFree c G →
      (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * (m : ℤ) →
      Even ((m : ℤ) * ((c * k : ℤ) + 1) - totS G (c * k)) → False)
    (C : TopEdgeLabeling (Fin m) (Fin k)) :
    ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i := by
  by_contra hno
  have hno' : ∀ i : Fin k, ¬(completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i) :=
    fun i hi => hno ⟨i, hi⟩
  obtain ⟨G, hdec, hFree, hkS, hpar⟩ := exists_color_class_k2t c k r hk hm C hno'
  let := hdec
  exact hkill G hFree hkS hpar

private lemma pullback_copy {m1 m2 k t : ℕ} (hle : m1 ≤ m2)
    (h1 : ∀ C : TopEdgeLabeling (Fin m1) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i)
    (C : TopEdgeLabeling (Fin m2) (Fin k)) :
    ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i := by
  let emb : Fin m1 ↪ Fin m2 := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  obtain ⟨i, ⟨f⟩⟩ := h1 (C.pullback emb)
  refine ⟨i, ⟨⟨⟨fun x => emb (f x), ?_⟩, emb.injective.comp f.injective⟩⟩⟩
  intro a b hab
  have hadj := f.toHom.map_rel hab
  obtain ⟨hne, hcol⟩ := (TopEdgeLabeling.labelGraph_adj (f a) (f b)).mp hadj
  exact (TopEdgeLabeling.labelGraph_adj (emb (f a)) (emb (f b))).mpr
    ⟨fun heq => hne (emb.injective heq), hcol⟩

/-- Maximal `r` with `c * r^2 + r <= k` for the 14 small `(c, k)` pairs with `c * k < 64`. -/
private def rMaxSmall (c k : ℕ) : ℕ :=
  if c = 3 then
    if k ≤ 12 then 1 else 2
  else 1

/-- **Base Case (`r = 0`, Coloring Form):**
For all `t >= 2` and `k >= 2`, every `k`-edge-coloring of `K_{(t-1)k^2 + k + 1}` contains
a monochromatic non-induced copy of `K_{2,t}`. -/
theorem erdos558_k2t_base_coloring (t k : ℕ) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (C : TopEdgeLabeling (Fin ((t - 1) * k ^ 2 + k + 1)) (Fin k)) :
    ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i := by
  obtain ⟨c, rfl⟩ : ∃ c, t = c + 1 := ⟨t - 1, by omega⟩
  have hc : 1 ≤ c := by omega
  refine has_mono_k2t_of_no_small_S (c * k ^ 2 + k + 1) c k 0 (by omega)
    (by push_cast; ring) ?_ C
  intro G _ hFree hkS _
  simp only [Nat.cast_zero, zero_mul] at hkS
  exact base_r0_no_small_S c k hc hk G hFree hkS

/-- **Base Case (`r = 0`, `IsLeast` Ramsey Form):**
For all `t >= 2` and `k >= 2`, `R_k(K_{2,t}) <= (t - 1) * k^2 + k + 1`. -/
theorem erdos558_k2t_base_ramsey (t k R : ℕ) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ (t - 1) * k ^ 2 + k + 1 :=
  hR.2 (erdos558_k2t_base_coloring t k ht hk)

/-- **Theorem A2 (Coloring Form, Inclusive `c * r^2 + r <= k`):**
For every even `t >= 4`, every even `k >= 2`, and every `r >= 1` with
`(t - 1) * r^2 + r <= k`, every `k`-edge-coloring of `K_{(t-1)k^2 + k + 1 - r}` contains
a monochromatic non-induced copy of `K_{2,t}`. -/
theorem erdos558_theorem_a2_coloring (t k r : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hr : 1 ≤ r) (hkr : (t - 1) * r ^ 2 + r ≤ k)
    (C : TopEdgeLabeling (Fin ((t - 1) * k ^ 2 + k + 1 - r)) (Fin k)) :
    ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i := by
  obtain ⟨c, rfl⟩ : ∃ c, t = c + 1 := ⟨t - 1, by omega⟩
  have hc3 : 3 ≤ c := by omega
  have hc_odd : Odd c := by
    obtain ⟨j, hj⟩ := ht_even
    exact ⟨j - 1, by omega⟩
  change ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i
  have hkr' : c * r ^ 2 + r ≤ k := by simpa using hkr
  by_cases hck : 64 ≤ c * k
  · have hm : ((c * k ^ 2 + k + 1 - r : ℕ) : ℤ) =
        (k : ℤ) * ((c : ℤ) * (k : ℤ) + 1) + 1 - (r : ℤ) := by
      have hle : r ≤ c * k ^ 2 + k + 1 := by nlinarith
      rw [Int.ofNat_sub hle]; push_cast; ring
    exact has_mono_k2t_of_no_small_S _ c k r (by omega) hm
      (fun G _ hFree hkS hpar =>
        theorem_a2_large_k c k r hc_odd hc3 hk_even hk hr hkr' hck G hFree hkS hpar) C
  · have hck_lt : c * k < 64 := by omega
    let rm := rMaxSmall c k
    have hrm1 : 1 ≤ rm := by dsimp [rm, rMaxSmall]; split_ifs <;> omega
    have hrm_le : r ≤ rm := by
      dsimp [rm, rMaxSmall]
      obtain ⟨a, ha⟩ := hc_odd
      obtain ⟨b, hb⟩ := hk_even
      split_ifs with h1 h2
      · subst h1; by_contra hgt; push Not at hgt; nlinarith
      · subst h1; by_contra hgt; push Not at hgt; nlinarith
      · have hc5 : 5 ≤ c := by omega
        have hk_le : k ≤ 12 := by nlinarith
        by_contra hgt; push Not at hgt; nlinarith
    have hrm_kr : c * rm ^ 2 + rm ≤ k := by
      dsimp [rm, rMaxSmall]
      obtain ⟨b, hb⟩ := hk_even
      split_ifs with h1 h2
      · subst h1
        have hsq : 3 ≤ 3 * r ^ 2 := Nat.le_mul_of_pos_right 3 (by nlinarith [hr])
        simp only [one_pow, mul_one]; omega
      · subst h1; omega
      · have hsq : c ≤ c * r ^ 2 := Nat.le_mul_of_pos_right c (by nlinarith [hr])
        simp only [one_pow, mul_one]; omega
    have hcol_rm : ∀ C' : TopEdgeLabeling (Fin (c * k ^ 2 + k + 1 - rm)) (Fin k),
        ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C'.labelGraph i := by
      intro C'
      have hm : ((c * k ^ 2 + k + 1 - rm : ℕ) : ℤ) =
          (k : ℤ) * ((c : ℤ) * (k : ℤ) + 1) + 1 - (rm : ℤ) := by
        have hle : rm ≤ c * k ^ 2 + k + 1 := by nlinarith
        rw [Int.ofNat_sub hle]; push_cast; ring
      exact has_mono_k2t_of_no_small_S _ c k rm (by omega) hm
        (fun G _ hFree hkS hpar =>
          theorem_a2_small_k_rmax c k rm hc_odd hc3 hk_even hk hrm1 hrm_kr hck_lt rfl
            G hFree hkS hpar) C'
    exact pullback_copy (by omega : c * k ^ 2 + k + 1 - rm ≤ c * k ^ 2 + k + 1 - r) hcol_rm C

/-- **Theorem A2 (`IsLeast` Ramsey Form, Inclusive `c * r^2 + r <= k`):**
For every even `t >= 4`, every even `k >= 2`, and every `r >= 1` with
`(t - 1) * r^2 + r <= k`, `R_k(K_{2,t}) <= (t - 1) * k^2 + k + 1 - r`. -/
theorem erdos558_theorem_a2_ramsey (t k r R : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hr : 1 ≤ r) (hkr : (t - 1) * r ^ 2 + r ≤ k)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ (t - 1) * k ^ 2 + k + 1 - r :=
  hR.2 (erdos558_theorem_a2_coloring t k r ht ht_even hk hk_even hr hkr)

/-- **Theorem A2 (`Nat.sqrt` Closed Form, All Even `t >= 4`, All Even `k >= 2`):**
`R_k(K_{2,t}) <= (t - 1) * k^2 + k + 1 - (Nat.sqrt (4 * (t - 1) * k + 1) - 1) / (2 * (t - 1))`. -/
theorem erdos558_theorem_a2_natsqrt (t k R : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ (t - 1) * k ^ 2 + k + 1 - (Nat.sqrt (4 * (t - 1) * k + 1) - 1) / (2 * (t - 1)) := by
  let c := t - 1
  let r := (Nat.sqrt (4 * c * k + 1) - 1) / (2 * c)
  change R ≤ c * k ^ 2 + k + 1 - r
  by_cases hr0 : r = 0
  · rw [hr0, Nat.sub_zero]
    exact erdos558_k2t_base_ramsey t k R (by omega) hk hR
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hsqrt_pos : 1 ≤ Nat.sqrt (4 * c * k + 1) := by
      have : 1 ≤ 4 * c * k + 1 := by omega
      exact (Nat.le_sqrt).mpr (by simp [this])
    have hmul_le : 2 * c * r ≤ Nat.sqrt (4 * c * k + 1) - 1 := Nat.mul_div_le _ _
    have hle_sqrt : 2 * c * r + 1 ≤ Nat.sqrt (4 * c * k + 1) := by omega
    have hsq_le : (2 * c * r + 1) * (2 * c * r + 1) ≤ 4 * c * k + 1 :=
      (Nat.le_sqrt).mp hle_sqrt
    have hkr : c * r ^ 2 + r ≤ k := by
      have hc1 : 1 ≤ c := by omega
      nlinarith [hsq_le, hc1]
    exact erdos558_theorem_a2_ramsey t k r R ht ht_even hk hk_even hr1 hkr hR

/-- **Theorem A2 (`Real.sqrt` Floor Closed Form, All Even `t >= 4`, All Even `k >= 2`):**
`R_k(K_{2,t}) <= (t - 1) * k^2 + k + 1 - floor ((sqrt(4*(t-1)*k + 1) - 1) / (2*(t-1)))`. -/
theorem erdos558_theorem_a2_realsqrt (t k R : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ (t - 1) * k ^ 2 + k + 1 -
      Nat.floor ((Real.sqrt (4 * ((t - 1 : ℕ) : ℝ) * (k : ℝ) + 1) - 1) /
        (2 * ((t - 1 : ℕ) : ℝ))) := by
  let c := t - 1
  let r := Nat.floor ((Real.sqrt (4 * (c : ℝ) * (k : ℝ) + 1) - 1) / (2 * (c : ℝ)))
  change R ≤ c * k ^ 2 + k + 1 - r
  by_cases hr0 : r = 0
  · rw [hr0, Nat.sub_zero]
    exact erdos558_k2t_base_ramsey t k R (by omega) hk hR
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    have hnn : 0 ≤ (Real.sqrt (4 * (c : ℝ) * (k : ℝ) + 1) - 1) / (2 * (c : ℝ)) := by
      refine div_nonneg ?_ (by positivity)
      have h4ck_nn : (0 : ℝ) ≤ 4 * (c : ℝ) * (k : ℝ) := by positivity
      have : (1 : ℝ) ≤ Real.sqrt (4 * (c : ℝ) * (k : ℝ) + 1) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith
    have hle : (r : ℝ) ≤ (Real.sqrt (4 * (c : ℝ) * (k : ℝ) + 1) - 1) / (2 * (c : ℝ)) :=
      Nat.floor_le hnn
    have h2cr : 2 * (c : ℝ) * (r : ℝ) + 1 ≤ Real.sqrt (4 * (c : ℝ) * (k : ℝ) + 1) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (c : ℝ))).mp hle
      linarith
    have hsq : (2 * (c : ℝ) * (r : ℝ) + 1) ^ 2 ≤ 4 * (c : ℝ) * (k : ℝ) + 1 := by
      have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * (c : ℝ) * (k : ℝ) + 1)
      have h2 : (2 * (c : ℝ) * (r : ℝ) + 1) ^ 2 ≤
          (Real.sqrt (4 * (c : ℝ) * (k : ℝ) + 1)) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ 2 * (c : ℝ) * (r : ℝ) + 1 by positivity, h2cr]
      linarith
    have hkr_r : (c : ℝ) * (r : ℝ) ^ 2 + (r : ℝ) ≤ (k : ℝ) := by
      nlinarith [hsq, hc_pos]
    have hkr : c * r ^ 2 + r ≤ k := by exact_mod_cast hkr_r
    exact erdos558_theorem_a2_ramsey t k r R ht ht_even hk hk_even hr1 hkr hR

/-- **Theorem A2 (`sInf` Unconditional Existence & Bound Form):**
For every even `t >= 4` and every even `k >= 2`, the minimal Ramsey number `R = sInf S`
both satisfies the exact `IsLeast` predicate of `FormalConjectures/ErdosProblems/558.lean`
and obeys `R <= (t - 1) * k^2 + k + 1 - (Nat.sqrt (4 * (t - 1) * k + 1) - 1) / (2 * (t - 1))`. -/
theorem Proof.erdos558_theorem_a2_sInf (t k : ℕ)
    (ht : 4 ≤ t) (ht_even : Even t) (hk : 2 ≤ k) (hk_even : Even k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - (Nat.sqrt (4 * (t - 1) * k + 1) - 1) / (2 * (t - 1)) := by
  intro S
  have hne : S.Nonempty := ⟨(t - 1) * k ^ 2 + k + 1, erdos558_k2t_base_coloring t k (by omega) hk⟩
  have hleast : IsLeast S (sInf S) := ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩
  exact ⟨hleast, erdos558_theorem_a2_natsqrt t k (sInf S) ht ht_even hk hk_even hleast⟩

end Erdos558Main
