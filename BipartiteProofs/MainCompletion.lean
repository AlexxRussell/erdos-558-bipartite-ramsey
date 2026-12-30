module

public import BipartiteProofs.CommonCoreK2t
public import BipartiteProofs.CompletionDegree
public import BipartiteProofs.CompletionGap
public import BipartiteProofs.CompletionGram
public import BipartiteProofs.CompletionTrace

@[expose] public section

/-!
# Canonical export module: the Vertex Completion Theorem for Erdos Problem #558

For all `t >= 3`, `k >= 2`, `r >= 1` with `16 (t - 1)^2 r^2 <= (t - 1) k + 1` and no parity
restriction, `R_k(K_{2,t}) <= (t - 1) k^2 + k + 1 - r`, stated for `SimpleGraph.TopEdgeLabeling`
and the non-induced copy relation `completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i`
exactly as in `FormalConjectures/ErdosProblems/558.lean`.

-/

namespace Erdos558Completion

open Finset SimpleGraph Erdos558Proof

/-- No matrix satisfies the hypotheses of the Vertex Completion Theorem. -/
theorem vertex_completion {m : ℕ} (A : Fin m → Fin m → ℤ) (c k : ℕ) (r Q : ℤ) (hk : 2 ≤ k)
    (hQ : Q = c * k + 1) (h : Ctx A c r Q) : False := by
  have m1 := h.mom h.degree_cap
  obtain ⟨H, R⟩ := h.repair m1
  obtain ⟨I, g⟩ := (R.core h m1).gram
  exact g.absurd_of c k rfl hk hQ

/-- Integer adjacency matrix. -/
def adjZ {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i j : Fin m) : ℤ :=
  if G.Adj i j then 1 else 0

lemma adjZ_row {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i : Fin m) :
    ∑ j, adjZ G i j = G.degree i := by
  unfold adjZ
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  ext j; simp

lemma adjZ_sq {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i j : Fin m) :
    ∑ l, adjZ G i l * adjZ G l j = ((G.neighborFinset i ∩ G.neighborFinset j).card : ℤ) := by
  have h1 : ∀ l, adjZ G i l * adjZ G l j = if G.Adj i l ∧ G.Adj j l then 1 else 0 := by
    intro l
    unfold adjZ
    by_cases h1 : G.Adj i l <;> by_cases h2 : G.Adj j l <;> simp [h1, h2, G.adj_comm l j]
  rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_boole]
  congr 2
  ext l; simp

/-- The graph form: no `K_{2,c+1}`-free graph on `m = k Q + 1 - r` vertices has small deficit. -/
theorem no_small_deficit (c k r m : ℕ) (hc : 2 ≤ c) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hQ : 16 * c ^ 2 * r ^ 2 ≤ c * k + 1)
    (hm : (m : ℤ) = (k : ℤ) * ((c : ℤ) * (k : ℤ) + 1) + 1 - (r : ℤ))
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hFree : K2tFree c G)
    (hkS : (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * (m : ℤ)) : False := by
  have hsv : ∀ i, sv ((c : ℤ) * k + 1) (adjZ G) i = sVal G (c * k) i := by
    intro i; unfold sv sVal; rw [adjZ_row]; push_cast; ring
  refine vertex_completion (adjZ G) c k r ((c : ℤ) * k + 1) hk rfl
    ⟨by exact_mod_cast hc, by exact_mod_cast hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 16 * (c : ℤ) ^ 2 * (r : ℤ) ^ 2 ≤ c * k + 1 := by exact_mod_cast hQ
    linarith
  · rw [Fintype.card_fin, hm]; ring
  · intro i j; unfold adjZ; simp only [G.adj_comm i j]
  · intro i j; unfold adjZ; split_ifs <;> simp
  · intro i; unfold adjZ; simp
  · intro i j hij; rw [adjZ_sq]; exact_mod_cast hFree i j hij
  · rw [Finset.sum_congr rfl (fun i _ => hsv i)]
    change totS G (c * k) ≤ _
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
    have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
    refine le_of_mul_le_mul_left (hkS.trans ?_) hk0
    have h1 : (r : ℤ) * m ≤ r * (k * ((c : ℤ) * k + 1)) :=
      mul_le_mul_of_nonneg_left (by rw [hm]; linarith) (by linarith)
    linarith

/-- Coloring form in terms of `c = t - 1`. -/
theorem completion_coloring_aux (c k r : ℕ) (hc : 2 ≤ c) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hQ : 16 * c ^ 2 * r ^ 2 ≤ c * k + 1)
    (C : TopEdgeLabeling (Fin (c * k ^ 2 + k + 1 - r)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i := by
  have hm : ((c * k ^ 2 + k + 1 - r : ℕ) : ℤ) =
      (k : ℤ) * ((c : ℤ) * (k : ℤ) + 1) + 1 - (r : ℤ) := by
    have hle : r ≤ c * k ^ 2 + k + 1 := by
      have h1 : r ≤ 16 * c ^ 2 * r ^ 2 := by
        have h2 : 1 ≤ 16 * c ^ 2 * r := Nat.mul_pos (by positivity) hr
        calc r = 1 * r := (one_mul r).symm
          _ ≤ (16 * c ^ 2 * r) * r := Nat.mul_le_mul_right r h2
          _ = _ := by ring
      have h3 : c * k ≤ c * k ^ 2 := Nat.mul_le_mul_left c (by nlinarith)
      omega
    rw [Int.ofNat_sub hle]; push_cast; ring
  by_contra hno
  have hno' : ∀ i : Fin k,
      ¬(completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i) :=
    fun i hi => hno ⟨i, hi⟩
  obtain ⟨G, hdec, hFree, hkS, _⟩ := exists_color_class_k2t c k r (by omega) hm C hno'
  let := hdec
  exact no_small_deficit c k r _ hc hk hr hQ hm G hFree hkS

/-- **Vertex Completion Theorem (coloring form, all parities).** -/
theorem erdos558_completion_coloring (t k r : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hQ : 16 * (t - 1) ^ 2 * r ^ 2 ≤ (t - 1) * k + 1)
    (C : TopEdgeLabeling (Fin ((t - 1) * k ^ 2 + k + 1 - r)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i := by
  obtain ⟨c, rfl⟩ : ∃ c, t = c + 1 := ⟨t - 1, by omega⟩
  exact completion_coloring_aux c k r (by omega) hk hr hQ C

/-- **Vertex Completion Theorem (`IsLeast` Ramsey form, all parities).** -/
theorem erdos558_completion_ramsey (t k r R : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hQ : 16 * (t - 1) ^ 2 * r ^ 2 ≤ (t - 1) * k + 1)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ (t - 1) * k ^ 2 + k + 1 - r :=
  hR.2 (erdos558_completion_coloring t k r ht hk hr hQ)

/-- The base bound `r = 0` in terms of `c = t - 1`. -/
theorem completion_base_aux (c k : ℕ) (hc : 1 ≤ c) (hk : 2 ≤ k)
    (C : TopEdgeLabeling (Fin (c * k ^ 2 + k + 1)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i := by
  by_contra hno
  have hno' : ∀ i : Fin k,
      ¬(completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i) :=
    fun i hi => hno ⟨i, hi⟩
  obtain ⟨G, hdec, hFree, hkS, _⟩ :=
    exists_color_class_k2t c k 0 (by omega) (by push_cast; ring) C hno'
  let := hdec
  refine base_r0_no_small_S c k hc hk G hFree ?_
  simpa using hkS

/-- The base bound `r = 0` in coloring form. -/
theorem erdos558_completion_base (t k : ℕ) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (C : TopEdgeLabeling (Fin ((t - 1) * k ^ 2 + k + 1)) (Fin k)) :
    ∃ i, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i := by
  obtain ⟨c, rfl⟩ : ∃ c, t = c + 1 := ⟨t - 1, by omega⟩
  exact completion_base_aux c k (by omega) hk C

/-- **Closed form for all `t >= 3`, `k >= 2`, with no parity restriction.** -/
theorem erdos558_completion_natsqrt (t k R : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k)
    (hR : IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i} R) :
    R ≤ (t - 1) * k ^ 2 + k + 1 - Nat.sqrt (k / (16 * (t - 1))) := by
  rcases Nat.eq_zero_or_pos (Nat.sqrt (k / (16 * (t - 1)))) with h0 | h0
  · rw [h0, Nat.sub_zero]
    exact hR.2 (erdos558_completion_base t k (by omega) hk)
  · refine erdos558_completion_ramsey t k _ R ht hk h0 ?_ hR
    set r := Nat.sqrt (k / (16 * (t - 1)))
    have h1 : r * r ≤ k / (16 * (t - 1)) := Nat.sqrt_le _
    have h2 : 16 * (t - 1) * (r * r) ≤ k :=
      (Nat.mul_le_mul_left _ h1).trans (Nat.mul_div_le _ _)
    calc 16 * (t - 1) ^ 2 * r ^ 2 = (t - 1) * (16 * (t - 1) * (r * r)) := by ring
      _ ≤ (t - 1) * k := Nat.mul_le_mul_left _ h2
      _ ≤ _ := Nat.le_succ _

/-- **Unconditional `sInf` form**: the Ramsey number exists and obeys the closed bound. -/
theorem Proof.erdos558_completion_sInf (t k : ℕ) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i : Fin k, completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i}
    IsLeast S (sInf S) ∧
      sInf S ≤ (t - 1) * k ^ 2 + k + 1 - Nat.sqrt (k / (16 * (t - 1))) := by
  intro S
  have hne : S.Nonempty :=
    ⟨(t - 1) * k ^ 2 + k + 1, erdos558_completion_base t k (by omega) hk⟩
  have hleast : IsLeast S (sInf S) := ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩
  exact ⟨hleast, erdos558_completion_natsqrt t k (sInf S) ht hk hleast⟩

end Erdos558Completion
