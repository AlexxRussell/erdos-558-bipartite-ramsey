module

public import BipartiteProofs.Cubic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Erdos558K3t

open SimpleGraph Finset

variable {n t : ℕ}

def K3tFree (t : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ¬ (completeBipartiteGraph (Fin 3) (Fin t) ⊑ G)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def codeg (i j : Fin n) : ℕ := (G.neighborFinset i ∩ G.neighborFinset j).card

/-- Each triple in the root neighborhood already has the root as one common neighbor. -/
lemma other_neighbors (h : K3tFree t G) (i : Fin n) (T : Finset (Fin n))
    (hT : T ∈ (G.neighborFinset i).powersetCard 3) :
    ((univ.erase i).filter fun j => T ⊆ G.neighborFinset j).card ≤ t - 2 := by
  let U := (univ.erase i).filter fun j => T ⊆ G.neighborFinset j
  have hi : i ∉ U := by simp [U]
  have ht : (insert i U).card < t := by
    by_contra! hge
    obtain ⟨V, hV, hcard⟩ := exists_subset_card_eq hge
    apply h
    apply completeBipartiteGraph_isContained_iff.mpr
    refine ⟨T, V, by simpa using (mem_powersetCard.mp hT).2, by simpa using hcard, ?_⟩
    intro x hx j hj
    have hsub : T ⊆ G.neighborFinset j := by
      rcases mem_insert.mp (hV hj) with rfl | hU
      · exact (mem_powersetCard.mp hT).1
      · exact (mem_filter.mp hU).2
    exact ((G.mem_neighborFinset _ _).mp (hsub hx)).symm
  rw [card_insert_of_notMem hi] at ht
  change U.card ≤ t - 2
  omega

/-- Count incidences of other vertices with three-element subsets of N(i). -/
lemma rooted_choose (h : K3tFree t G) (i : Fin n) :
    ∑ j ∈ univ.erase i, (codeg G i j).choose 3 ≤ (t - 2) * (G.degree i).choose 3 := by
  let S := (G.neighborFinset i).powersetCard 3
  let r := fun (j : Fin n) (T : Finset (Fin n)) => T ⊆ G.neighborFinset j
  have heq (j : Fin n) :
      S.bipartiteAbove r j = (G.neighborFinset i ∩ G.neighborFinset j).powersetCard 3 := by
    ext T
    simp only [S, mem_bipartiteAbove, r, mem_powersetCard, subset_inter_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  calc
    _ = ∑ j ∈ univ.erase i, (S.bipartiteAbove r j).card := by
      apply sum_congr rfl
      intro j _
      rw [heq, card_powersetCard, codeg]
    _ = ∑ T ∈ S, ((univ.erase i).bipartiteBelow r T).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _T ∈ S, (t - 2) := sum_le_sum fun T hT => other_neighbors G h i T hT
    _ = _ := by
      rw [sum_const, smul_eq_mul, mul_comm]
      simp [S]

lemma cubic_choose (u : ℕ) : cubic ((u : ℝ) - 1) = 6 * (u.choose 3 : ℝ) := by
  have hd : u.descFactorial 3 = 6 * u.choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose u 3
  rw [← show (u.descFactorial 3 : ℝ) = 6 * (u.choose 3 : ℝ) by exact_mod_cast hd,
    Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_descFactorial_two]
  by_cases hu : 2 ≤ u
  · rw [Nat.cast_sub hu]
    norm_num [cubic]
    ring
  · have : u = 0 ∨ u = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [cubic]

lemma rooted_cubic (h : K3tFree t G) (i : Fin n) :
    ∑ j ∈ univ.erase i, cubic ((codeg G i j : ℝ) - 1) ≤
      ((t - 2 : ℕ) : ℝ) * cubic ((G.degree i : ℝ) - 1) := by
  simp_rw [cubic_choose]
  rw [← mul_sum, mul_left_comm ((t - 2 : ℕ) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast rooted_choose G h i

lemma codeg_row (i : Fin n) :
    ∑ j : Fin n, (codeg G i j : ℝ) = ∑ x ∈ G.neighborFinset i, (G.degree x : ℝ) := by
  have ha (j : Fin n) : (G.neighborFinset i).bipartiteAbove G.Adj j =
      G.neighborFinset i ∩ G.neighborFinset j := by
    ext x
    simp
  have hb (x : Fin n) : univ.bipartiteBelow G.Adj x = G.neighborFinset x := by
    ext j
    simp [adj_comm]
  have hc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ) (t := G.neighborFinset i) G.Adj
  simp_rw [ha, hb, card_neighborFinset_eq_degree] at hc
  unfold codeg
  exact_mod_cast hc

/-- Count ordered length two walks by their middle vertex and remove the diagonal. -/
lemma codeg_sum :
    ∑ i : Fin n, ∑ j ∈ univ.erase i, (codeg G i j : ℝ) =
    ∑ i : Fin n, (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) := by
  have heq : ∑ i : Fin n, ∑ x ∈ G.neighborFinset i, (G.degree x : ℝ) =
      ∑ x : Fin n, (G.degree x : ℝ) * (G.degree x : ℝ) := by
    have hh (i : Fin n) : G.neighborFinset i = univ.filter (G.Adj i) := by ext; simp
    simp_rw [hh, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, show univ.filter (fun i => G.Adj i x) = G.neighborFinset x by
      ext i; simp [adj_comm]]
    rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hd (i : Fin n) : codeg G i i = G.degree i := by simp [codeg]
  simp_rw [sum_erase_eq_sub (mem_univ _), codeg_row, hd, mul_sub, mul_one]
  rw [sum_sub_distrib, heq, sum_sub_distrib]

/-- The color classes partition all edges incident to a fixed vertex. -/
lemma color_degree_sum {m k : ℕ} (C : TopEdgeLabeling (Fin (m + 1)) (Fin k))
    [∀ c : Fin k, DecidableRel (C.labelGraph c).Adj] (i : Fin (m + 1)) :
    ∑ c : Fin k, ((C.labelGraph c).degree i : ℝ) = m := by
  have hf (c : Fin k) : (C.labelGraph c).neighborFinset i =
      (univ.erase i).filter (fun j => (C.labelGraph c).Adj i j) := by
    ext j
    simp only [mem_neighborFinset, mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨fun h => ⟨h.ne.symm, h⟩, And.right⟩
  simp_rw [← card_neighborFinset_eq_degree, hf, card_eq_sum_ones, sum_filter]
  rw [← Nat.cast_sum, sum_comm]
  have hc (j : Fin (m + 1)) (hj : j ∈ univ.erase i) :
      (∑ c : Fin k, if (C.labelGraph c).Adj i j then 1 else 0) = (1 : ℕ) := by
    have hne := (mem_erase.mp hj).1.symm
    have he (c : Fin k) : (C.labelGraph c).Adj i j ↔ C.get i j hne = c := by
      rw [TopEdgeLabeling.labelGraph_adj]
      exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
    simp only [he]
    simp
  rw [sum_congr rfl hc]
  simp

end Erdos558K3t
