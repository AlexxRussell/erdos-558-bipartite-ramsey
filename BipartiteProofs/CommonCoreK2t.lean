module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# Common Core for Erdos Problem #558 (`K_{2,t}` Upper Bounds)

Defines `K2tFree c G` (`c := t - 1`), proves exact equivalence with the non-induced
subgraph copy predicate `completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ G` used in
`FormalConjectures/ErdosProblems/558.lean`, proves the KST pigeonhole color-class
extraction directly on `SimpleGraph.TopEdgeLabeling (Fin m) (Fin k)`, and proves
the self-contained pure-rational base case `r = 0`:
`R_k(K_{2,t}) <= (t - 1) * k^2 + k + 1` for all `t >= 2, k >= 2`
(prior art: Chung-Graham 1975, Omar 7 Dec 2026, theslyprofessor 23 Dec 2026).
-/

namespace Erdos558Proof

open Finset SimpleGraph

section K2tBasics

variable {m : ℕ} (c : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]

/-- A simple graph is `K_{2, c+1}`-free when every pair of distinct vertices shares at most `c`
common neighbors. -/
def K2tFree : Prop :=
  ∀ u v : Fin m, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ c

/-- Absence of a non-induced copy of `completeBipartiteGraph (Fin 2) (Fin (c + 1))` implies
`K2tFree c G`. -/
lemma k2tFree_of_not_copy
    (hno : ¬(completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ G)) :
    K2tFree c G := by
  intro u v huv
  by_contra hgt
  push Not at hgt
  let S : Finset (Fin m) := G.neighborFinset u ∩ G.neighborFinset v
  have hScard : c + 1 ≤ S.card := hgt
  let e : Fin S.card ≃ S := S.equivFin.symm
  let emb : Fin 2 ⊕ Fin (c + 1) → Fin m := fun x =>
    match x with
    | Sum.inl 0 => u
    | Sum.inl 1 => v
    | Sum.inr j => (e ⟨j.val, lt_of_lt_of_le j.isLt hScard⟩).1
  have hnot_u : ∀ j : Fin (c + 1), (e ⟨j.val, lt_of_lt_of_le j.isLt hScard⟩).1 ≠ u := by
    intro j heq
    have hm := (e ⟨j.val, lt_of_lt_of_le j.isLt hScard⟩).2
    rw [heq] at hm
    have ha := (G.mem_neighborFinset u u).mp (Finset.mem_inter.mp hm).1
    exact G.loopless.irrefl u ha
  have hnot_v : ∀ j : Fin (c + 1), (e ⟨j.val, lt_of_lt_of_le j.isLt hScard⟩).1 ≠ v := by
    intro j heq
    have hm := (e ⟨j.val, lt_of_lt_of_le j.isLt hScard⟩).2
    rw [heq] at hm
    have ha := (G.mem_neighborFinset v v).mp (Finset.mem_inter.mp hm).2
    exact G.loopless.irrefl v ha
  have hinj : Function.Injective emb := by
    intro a b hab
    cases a with
    | inl i =>
        cases b with
        | inl j =>
            fin_cases i <;> fin_cases j <;> dsimp [emb] at hab
            · rfl
            · exact absurd hab huv
            · exact absurd hab huv.symm
            · rfl
        | inr j =>
            fin_cases i <;> dsimp [emb] at hab
            · exact absurd hab.symm (hnot_u j)
            · exact absurd hab.symm (hnot_v j)
    | inr i =>
        cases b with
        | inl j =>
            fin_cases j <;> dsimp [emb] at hab
            · exact absurd hab (hnot_u i)
            · exact absurd hab (hnot_v i)
        | inr j =>
            dsimp [emb] at hab
            have hs : e ⟨i.val, lt_of_lt_of_le i.isLt hScard⟩ =
                e ⟨j.val, lt_of_lt_of_le j.isLt hScard⟩ := Subtype.ext hab
            have hfin := e.injective hs
            have hval : i.val = j.val := congrArg (fun z : Fin S.card => z.val) hfin
            exact congrArg Sum.inr (Fin.ext hval)
  have hmap : ∀ {a b : Fin 2 ⊕ Fin (c + 1)},
      (completeBipartiteGraph (Fin 2) (Fin (c + 1))).Adj a b → G.Adj (emb a) (emb b) := by
    intro a b hadj
    cases a with
    | inl i =>
        cases b with
        | inl j => simp [completeBipartiteGraph] at hadj
        | inr j =>
            have hm := (e ⟨j.val, lt_of_lt_of_le j.isLt hScard⟩).2
            rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hm
            fin_cases i <;> dsimp [emb]
            · exact hm.1
            · exact hm.2
    | inr i =>
        cases b with
        | inl j =>
            have hm := (e ⟨i.val, lt_of_lt_of_le i.isLt hScard⟩).2
            rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hm
            fin_cases j <;> dsimp [emb]
            · exact G.symm.symm _ _ hm.1
            · exact G.symm.symm _ _ hm.2
        | inr j => simp [completeBipartiteGraph] at hadj
  exact hno ⟨⟨⟨emb, hmap⟩, hinj⟩⟩

/-- Degree deficit relative to `Q = K + 1` (where `K = c * k`). -/
def sVal (K : ℕ) (x : Fin m) : ℤ :=
  (K : ℤ) + 1 - (G.degree x : ℤ)

/-- Total degree deficit `S = m * (K + 1) - sum_x d(x)`. -/
def totS (K : ℕ) : ℤ :=
  ∑ x : Fin m, sVal G K x

lemma totS_eq_sub_two_edges (K : ℕ) :
    totS G K = (m : ℤ) * ((K : ℤ) + 1) - 2 * (G.edgeFinset.card : ℤ) := by
  unfold totS sVal
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  have hdeg : (∑ x : Fin m, (G.degree x : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  linarith

lemma totS_parity (K : ℕ) :
    Even ((m : ℤ) * ((K : ℤ) + 1) - totS G K) := by
  rw [totS_eq_sub_two_edges]
  refine ⟨(G.edgeFinset.card : ℤ), ?_⟩
  ring

/-- Pigeonhole color-class lemma on `TopEdgeLabeling (Fin m) (Fin k)` at
`m = c * k^2 + k + 1 - r = k * (c * k + 1) + 1 - r`. -/
lemma exists_color_class_k2t (c k r : ℕ) (hk : 1 ≤ k)
    (hm : (m : ℤ) = (k : ℤ) * ((c : ℤ) * (k : ℤ) + 1) + 1 - (r : ℤ))
    (C : TopEdgeLabeling (Fin m) (Fin k))
    (hno : ∀ i : Fin k, ¬(completeBipartiteGraph (Fin 2) (Fin (c + 1)) ⊑ C.labelGraph i)) :
    ∃ (G : SimpleGraph (Fin m)) (_ : DecidableRel G.Adj),
      K2tFree c G ∧
      (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * (m : ℤ) ∧
      Even ((m : ℤ) * ((c * k : ℤ) + 1) - totS G (c * k)) := by
  let : ∀ i : Fin k, DecidableRel (C.labelGraph i).Adj := fun i => Classical.decRel _
  have hsum_deg : ∑ i : Fin k, ∑ v : Fin m, ((C.labelGraph i).degree v : ℤ) =
      (m : ℤ) * ((m : ℤ) - 1) := by
    have hnat : ∑ i : Fin k, ∑ v : Fin m, (C.labelGraph i).degree v = m * (m - 1) := by
      rw [Finset.sum_comm]
      have hrow : ∀ v : Fin m, ∑ i : Fin k, (C.labelGraph i).degree v = m - 1 := by
        intro v
        have h1 : ∀ i : Fin k, (C.labelGraph i).degree v =
            ((Finset.univ.erase v).filter (fun u => (C.labelGraph i).Adj v u)).card := by
          intro i
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext u
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_univ, and_true]
          exact ⟨fun h => ⟨((C.labelGraph i).ne_of_adj h).symm, h⟩, fun h => h.2⟩
        rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.card_biUnion]
        · have hu : (Finset.univ : Finset (Fin k)).biUnion
              (fun i => (Finset.univ.erase v).filter (fun u => (C.labelGraph i).Adj v u)) =
              Finset.univ.erase v := by
            ext u
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨_, hu', _⟩; exact hu'
            · intro hu'
              have hne : v ≠ u := (Finset.mem_erase.mp hu').1.symm
              refine ⟨C.get v u hne, hu', ?_⟩
              exact (TopEdgeLabeling.labelGraph_adj v u).mpr ⟨hne, rfl⟩
          rw [hu, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
        · intro i1 _ i2 _ hne
          change Disjoint ((Finset.univ.erase v).filter (fun u => (C.labelGraph i1).Adj v u))
            ((Finset.univ.erase v).filter (fun u => (C.labelGraph i2).Adj v u))
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [Finset.mem_filter] at hu1 hu2
          obtain ⟨hvu1, hc1⟩ := (TopEdgeLabeling.labelGraph_adj v u).mp hu1.2
          obtain ⟨_, hc2⟩ := (TopEdgeLabeling.labelGraph_adj v u).mp hu2.2
          exact hne (hc1.symm.trans hc2)
      rw [Finset.sum_congr rfl (fun v _ => hrow v), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcast : ((∑ i : Fin k, ∑ v : Fin m, (C.labelGraph i).degree v : ℕ) : ℤ) =
        ((m * (m - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [Nat.cast_sum] at hcast
    have hrhs : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      cases m with
      | zero => simp
      | succ n => simp [Nat.cast_mul]
    rw [← hrhs, ← hcast]
    exact Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_sum])
  have hsum_S : ∑ i : Fin k, totS (C.labelGraph i) (c * k) = (r : ℤ) * (m : ℤ) := by
    have h1 : ∀ i : Fin k, totS (C.labelGraph i) (c * k) =
        (m : ℤ) * ((c * k : ℤ) + 1) - ∑ v : Fin m, ((C.labelGraph i).degree v : ℤ) := by
      intro i
      unfold totS sVal
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [Nat.cast_mul]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsum_deg]
    simp only [nsmul_eq_mul]
    rw [hm]; ring
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ :=
    Finset.exists_min_image Finset.univ (fun i => totS (C.labelGraph i) (c * k)) hne
  have hkS : (k : ℤ) * totS (C.labelGraph i0) (c * k) ≤ (r : ℤ) * (m : ℤ) := by
    calc (k : ℤ) * totS (C.labelGraph i0) (c * k)
        = ∑ _i : Fin k, totS (C.labelGraph i0) (c * k) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, totS (C.labelGraph i) (c * k) :=
            Finset.sum_le_sum (fun i hi => hi0 i hi)
      _ = (r : ℤ) * (m : ℤ) := hsum_S
  have hpar := totS_parity (C.labelGraph i0) (c * k)
  push_cast at hpar
  exact ⟨C.labelGraph i0, inferInstance, k2tFree_of_not_copy c _ (hno i0), hkS, hpar⟩

end K2tBasics

section BaseCaseR0

private lemma rat_sq_ne_nat {q : ℕ} (hnsq : ¬∃ s : ℕ, s * s = q) (x : ℚ) :
    x * x ≠ (q : ℚ) := by
  intro hx
  have hq : x.num * x.num = (q : ℤ) * (x.den : ℤ) * (x.den : ℤ) := by
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
    have hrat : ((x.num : ℚ) / (x.den : ℚ)) * ((x.num : ℚ) / (x.den : ℚ)) = (q : ℚ) := by
      rwa [Rat.num_div_den]
    have hmul : (x.num : ℚ) * (x.num : ℚ) = (q : ℚ) * (x.den : ℚ) * (x.den : ℚ) := by
      field_simp [hd] at hrat
      linarith
    exact_mod_cast hmul
  have hnat : x.num.natAbs * x.num.natAbs = q * x.den * x.den := by
    have hz : ((x.num.natAbs * x.num.natAbs : ℕ) : ℤ) = ((q * x.den * x.den : ℕ) : ℤ) := by
      push_cast
      have hsq : |x.num| * |x.num| = x.num * x.num := by rw [← sq, sq_abs, sq]
      rw [hsq, hq]
    exact_mod_cast hz
  have hden_dvd : x.den ∣ x.num.natAbs * x.num.natAbs := ⟨q * x.den, by linarith⟩
  have hcop : Nat.Coprime x.den (x.num.natAbs * x.num.natAbs) :=
    x.reduced.symm.mul_right x.reduced.symm
  have hden1 : x.den = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hden_dvd
  rw [hden1] at hnat
  exact hnsq ⟨x.num.natAbs, by linarith⟩

/-- Generalized pure-rational Friendship Theorem: for all `c >= 1`, `k >= 2`, setting
`K = c * k`, `Q = K + 1`, `n = k * Q + 1 = c * k^2 + k + 1`, there is no `Q`-regular simple
graph on `Fin n` in which every distinct pair of vertices has exactly `c` common neighbors. -/
theorem no_regular_k2t_friendship_graph (c k : ℕ) (hc : 1 ≤ c) (hk : 2 ≤ k)
    (G : SimpleGraph (Fin (c * k ^ 2 + k + 1))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (c * k ^ 2 + k + 1), G.degree v = c * k + 1)
    (hcodeg : ∀ u v : Fin (c * k ^ 2 + k + 1), u ≠ v →
      (G.neighborFinset u ∩ G.neighborFinset v).card = c) : False := by
  let n : ℕ := c * k ^ 2 + k + 1
  let Q : ℕ := c * k + 1
  let q : ℕ := c * (k - 1) + 1
  have hq2 : 2 ≤ q := by
    dsimp [q]
    have hk1 : 1 ≤ k - 1 := by omega
    nlinarith
  have hQ_eq : (Q : ℚ) = (q : ℚ) + (c : ℚ) := by
    dsimp [Q, q]
    have h1 : c * k + 1 = c * (k - 1) + 1 + c := by
      cases k with
      | zero => omega
      | succ d => simp [Nat.mul_succ]; ring
    exact_mod_cast h1
  let dot : (Fin n → ℚ) → (Fin n → ℚ) → ℚ := fun u v => ∑ i : Fin n, u i * v i
  let one : Fin n → ℚ := fun _ => 1
  let T : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := {
    toFun := fun v i => ∑ j ∈ G.neighborFinset i, v j
    map_add' := fun u v => by ext i; simp [Finset.sum_add_distrib]
    map_smul' := fun a v => by ext i; simp [Finset.mul_sum]
  }
  have hdot_comm : ∀ u v : Fin n → ℚ, dot u v = dot v u := fun u v =>
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hdot_add_left : ∀ u v w : Fin n → ℚ, dot (u + v) w = dot u w + dot v w := fun u v w => by
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hdot_smul_left : ∀ (a : ℚ) (u v : Fin n → ℚ), dot (a • u) v = a * dot u v := fun a u v => by
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hdot_add_right : ∀ u v w : Fin n → ℚ, dot u (v + w) = dot u v + dot u w := fun u v w => by
    rw [hdot_comm, hdot_add_left, hdot_comm v u, hdot_comm w u]
  have hdot_smul_right : ∀ (a : ℚ) (u v : Fin n → ℚ), dot u (a • v) = a * dot u v := fun a u v => by
    rw [hdot_comm, hdot_smul_left, hdot_comm v u]
  have hdot_sub_left : ∀ u v w : Fin n → ℚ, dot (u - v) w = dot u w - dot v w := fun u v w => by
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hdot_self_pos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < dot v v := by
    intro v hv
    have hnn : 0 ≤ dot v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
    have hne : dot v v ≠ 0 := by
      intro hz
      apply hv; ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).mp hz i
        (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    exact lt_of_le_of_ne hnn hne.symm
  have hdot_self_eq_zero : ∀ v : Fin n → ℚ, dot v v = 0 → v = 0 := by
    intro v hz; by_contra hv; exact (hdot_self_pos v hv).ne' hz
  have hT_symm : ∀ u v : Fin n → ℚ, dot (T u) v = dot u (T v) := by
    intro u v
    have h1 : dot (T u) v = ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then u j * v i else 0 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp [SimpleGraph.mem_neighborFinset]
    have h2 : dot u (T v) = ∑ j : Fin n, ∑ i : Fin n, if G.Adj j i then u j * v i else 0 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp [SimpleGraph.mem_neighborFinset]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    have hadj : G.Adj i j ↔ G.Adj j i := ⟨fun h => G.symm.symm _ _ h, fun h => G.symm.symm _ _ h⟩
    simp [hadj]
  have hT_one : T one = (Q : ℚ) • one := by
    ext i
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, one, Pi.smul_apply, smul_eq_mul, mul_one,
      Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, hreg i, Q]
  have hT_T : ∀ v : Fin n → ℚ, T (T v) = (q : ℚ) • v + ((c : ℚ) * ∑ j : Fin n, v j) • one := by
    intro v; ext i
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      one, mul_one]
    have hswap : ∑ z ∈ G.neighborFinset i, ∑ j ∈ G.neighborFinset z, v j =
        ∑ j : Fin n, ((G.neighborFinset i ∩ G.neighborFinset j).card : ℚ) * v j := by
      have h1 : ∀ z ∈ G.neighborFinset i, ∑ j ∈ G.neighborFinset z, v j =
          ∑ j : Fin n, if G.Adj z j then v j else 0 := fun z _ => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp [SimpleGraph.mem_neighborFinset]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_filter]
      have hf : (G.neighborFinset i).filter (fun z => G.Adj z j) =
          G.neighborFinset i ∩ G.neighborFinset j := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact and_congr_right (fun _ => ⟨fun h => G.symm.symm _ _ h, fun h => G.symm.symm _ _ h⟩)
      rw [hf, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hcoeff : ∀ j : Fin n,
        ((G.neighborFinset i ∩ G.neighborFinset j).card : ℚ) * v j =
        (c : ℚ) * v j + if j = i then (q : ℚ) * v i else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [ite_true, Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree, hreg j]
        change (Q : ℚ) * v j = (c : ℚ) * v j + (q : ℚ) * v j
        rw [hQ_eq]; ring
      · simp only [hj, ite_false, add_zero, hcodeg i j (Ne.symm hj)]
    rw [Finset.sum_congr rfl (fun j _ => hcoeff j), Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.mul_sum]
    simp only [Finset.mem_univ, ite_true]
    ring
  have htrace_zero : LinearMap.trace ℚ (Fin n → ℚ) T = 0 := by
    let b := Pi.basisFun ℚ (Fin n)
    rw [LinearMap.trace_eq_matrix_trace ℚ b T, Matrix.trace]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp only [Matrix.diag, LinearMap.toMatrix_apply, b, Pi.basisFun_repr, Pi.basisFun_apply,
      T, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hne : j ≠ i := by
      rw [SimpleGraph.mem_neighborFinset] at hj
      exact fun heq => G.loopless.irrefl i (heq ▸ hj)
    simp [Pi.single_eq_of_ne hne]
  let sumLin : (Fin n → ℚ) →ₗ[ℚ] ℚ := {
    toFun := fun v => ∑ i : Fin n, v i
    map_add' := fun _ _ => Finset.sum_add_distrib
    map_smul' := fun a _ => by simp [Finset.mul_sum]
  }
  let V0 : Submodule ℚ (Fin n → ℚ) := LinearMap.ker sumLin
  have hT_V0 : ∀ v ∈ V0, T v ∈ V0 := by
    intro v hv
    have hs : sumLin v = 0 := hv
    show sumLin (T v) = 0
    have h1 : sumLin (T v) = dot (T v) one := by simp [sumLin, dot, one]
    rw [h1, hT_symm, hT_one, hdot_smul_right]
    have h2 : dot v one = sumLin v := by simp [sumLin, dot, one]
    rw [h2, hs, mul_zero]
  have hTT_V0 : ∀ v ∈ V0, T (T v) = (q : ℚ) • v := by
    intro v hv
    have hs : ∑ j : Fin n, v j = 0 := hv
    rw [hT_T v, hs, mul_zero, zero_smul, add_zero]
  have hone_sum : ∑ i : Fin n, one i = (n : ℚ) := by simp [one, n]
  have hn_pos : (n : ℚ) ≠ 0 := by
    have : 0 < n := by dsimp [n]; positivity
    exact_mod_cast this.ne'
  have hdecomp : ∀ x : Fin n → ℚ, ∃ a : ℚ, ∃ v ∈ V0, x = a • one + v := by
    intro x
    let a := (∑ i : Fin n, x i) / (n : ℚ)
    refine ⟨a, x - a • one, ?_, by abel⟩
    show ∑ i : Fin n, (x i - a * one i) = 0
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hone_sum]
    dsimp [a]; field_simp [hn_pos]; ring
  have hT_sum_one : ∀ a : ℚ, ∀ v ∈ V0, a • one + v = 0 → a = 0 ∧ v = 0 := by
    intro a v hv h0
    have hs := congrArg sumLin h0
    have hv0 : sumLin v = 0 := hv
    simp only [map_add, map_smul, map_zero, hv0, add_zero, smul_eq_mul] at hs
    have hso : sumLin one = (n : ℚ) := hone_sum
    rw [hso] at hs
    have ha : a = 0 := (mul_eq_zero.mp hs).resolve_right hn_pos
    subst ha; simp only [zero_smul, zero_add] at h0; exact ⟨rfl, h0⟩
  by_cases hsq : ∃ s : ℕ, s * s = q
  · obtain ⟨s, hs⟩ := hsq
    have hs2 : 2 ≤ s := by nlinarith
    have hs_pos : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
    let Vp : Submodule ℚ (Fin n → ℚ) := {
      carrier := {v | v ∈ V0 ∧ T v = (s : ℚ) • v}
      zero_mem' := ⟨V0.zero_mem, by simp⟩
      add_mem' := fun ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨V0.add_mem h1 h2, by rw [map_add, e1, e2, smul_add]⟩
      smul_mem' := fun a _ ⟨h1, e1⟩ => ⟨V0.smul_mem a h1, by rw [map_smul, e1, smul_comm]⟩
    }
    let Vm : Submodule ℚ (Fin n → ℚ) := {
      carrier := {v | v ∈ V0 ∧ T v = -(s : ℚ) • v}
      zero_mem' := ⟨V0.zero_mem, by simp⟩
      add_mem' := fun ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨V0.add_mem h1 h2, by rw [map_add, e1, e2, smul_add]⟩
      smul_mem' := fun a _ ⟨h1, e1⟩ => ⟨V0.smul_mem a h1, by rw [map_smul, e1, smul_comm]⟩
    }
    let bp := Module.finBasis ℚ Vp
    let bm := Module.finBasis ℚ Vm
    let ι := Option (Fin (Module.finrank ℚ Vp) ⊕ Fin (Module.finrank ℚ Vm))
    let f : ι → (Fin n → ℚ) := fun i =>
      match i with
      | none => one
      | some (Sum.inl j) => (bp j).1
      | some (Sum.inr j) => (bm j).1
    have hli : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g none • one +
          (∑ j, g (some (Sum.inl j)) • (bp j).1 +
           ∑ j, g (some (Sum.inr j)) • (bm j).1) = 0 := by
        rw [← hg, Fintype.sum_option, Fintype.sum_sum_type]
      let vp : Fin n → ℚ := ∑ j, g (some (Sum.inl j)) • (bp j).1
      let vm : Fin n → ℚ := ∑ j, g (some (Sum.inr j)) • (bm j).1
      have hvp_mem : vp ∈ Vp := Submodule.sum_mem Vp (fun j _ => Vp.smul_mem _ (bp j).2)
      have hvm_mem : vm ∈ Vm := Submodule.sum_mem Vm (fun j _ => Vm.smul_mem _ (bm j).2)
      have h0 := hT_sum_one (g none) (vp + vm) (V0.add_mem hvp_mem.1 hvm_mem.1) hsum
      have hT0 : T (vp + vm) = 0 := by rw [h0.2, map_zero]
      rw [map_add, hvp_mem.2, hvm_mem.2] at hT0
      have hvp0 : vp = 0 := by
        have h2s : (2 * (s : ℚ)) • vp = 0 := by
          ext i
          have h1 := congrFun h0.2 i
          have h2 := congrFun hT0 i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
          nlinarith
        exact (smul_eq_zero.mp h2s).resolve_left (mul_ne_zero (by norm_num) hs_pos)
      have hvm0 : vm = 0 := by have := h0.2; rw [hvp0, zero_add] at this; exact this
      have hcp : ∀ j, g (some (Sum.inl j)) = 0 :=
        Fintype.linearIndependent_iff.mp bp.linearIndependent _
          (Subtype.ext (by simpa [vp] using hvp0))
      have hcm : ∀ j, g (some (Sum.inr j)) = 0 :=
        Fintype.linearIndependent_iff.mp bm.linearIndependent _
          (Subtype.ext (by simpa [vm] using hvm0))
      intro i
      cases i with
      | none => exact h0.1
      | some e => cases e with
        | inl j => exact hcp j
        | inr j => exact hcm j
    have hspan : ⊤ ≤ Submodule.span ℚ (Set.range f) := by
      intro x _
      obtain ⟨a, v, hv, rfl⟩ := hdecomp x
      have hq_eq : (s : ℚ) * (s : ℚ) = (q : ℚ) := by exact_mod_cast hs
      let vp : Fin n → ℚ := (2 * (s : ℚ))⁻¹ • (T v + (s : ℚ) • v)
      let vm : Fin n → ℚ := (2 * (s : ℚ))⁻¹ • ((s : ℚ) • v - T v)
      have hvp_mem : vp ∈ Vp := by
        refine ⟨V0.smul_mem _ (V0.add_mem (hT_V0 v hv) (V0.smul_mem _ hv)), ?_⟩
        ext i
        have h1 := congrFun (hTT_V0 v hv) i
        simp only [vp, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 ⊢
        rw [← hq_eq] at h1
        linarith [congrArg (fun z => (2 * (s : ℚ))⁻¹ * z) h1]
      have hvm_mem : vm ∈ Vm := by
        refine ⟨V0.smul_mem _ (V0.sub_mem (V0.smul_mem _ hv) (hT_V0 v hv)), ?_⟩
        ext i
        have h1 := congrFun (hTT_V0 v hv) i
        simp only [vm, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 ⊢
        rw [← hq_eq] at h1
        linarith [congrArg (fun z => (2 * (s : ℚ))⁻¹ * z) h1]
      have hvs : v = vp + vm := by
        ext i
        simp only [vp, vm, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [hs_pos]; ring
      have h1_mem : a • one ∈ Submodule.span ℚ (Set.range f) :=
        Submodule.smul_mem _ a (Submodule.subset_span ⟨none, rfl⟩)
      have h2_mem : vp ∈ Submodule.span ℚ (Set.range f) := by
        have hrep : (⟨vp, hvp_mem⟩ : Vp) ∈ Submodule.span ℚ (Set.range bp) := by
          rw [bp.span_eq]; exact Submodule.mem_top
        have hmap := Submodule.mem_map_of_mem (f := Vp.subtype) hrep
        rw [Submodule.map_span] at hmap
        refine Submodule.span_mono ?_ hmap
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨some (Sum.inl j), rfl⟩
      have h3_mem : vm ∈ Submodule.span ℚ (Set.range f) := by
        have hrep : (⟨vm, hvm_mem⟩ : Vm) ∈ Submodule.span ℚ (Set.range bm) := by
          rw [bm.span_eq]; exact Submodule.mem_top
        have hmap := Submodule.mem_map_of_mem (f := Vm.subtype) hrep
        rw [Submodule.map_span] at hmap
        refine Submodule.span_mono ?_ hmap
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨some (Sum.inr j), rfl⟩
      rw [hvs]
      exact Submodule.add_mem _ h1_mem (Submodule.add_mem _ h2_mem h3_mem)
    let B := Module.Basis.mk hli hspan
    have htr : LinearMap.trace ℚ (Fin n → ℚ) T =
        (Q : ℚ) + (s : ℚ) * (Module.finrank ℚ Vp : ℚ) -
          (s : ℚ) * (Module.finrank ℚ Vm : ℚ) := by
      rw [LinearMap.trace_eq_matrix_trace ℚ B T, Matrix.trace]
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have hnone : Matrix.diag (LinearMap.toMatrix B B T) none = (Q : ℚ) := by
        have hb0 : B none = one := Module.Basis.mk_apply hli hspan none
        simp only [Matrix.diag, LinearMap.toMatrix_apply]
        rw [hb0, hT_one, ← hb0, map_smul, Finsupp.smul_apply, smul_eq_mul,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      have hinl : ∀ j, Matrix.diag (LinearMap.toMatrix B B T) (some (Sum.inl j)) = (s : ℚ) := by
        intro j
        have heig : T (B (some (Sum.inl j))) = (s : ℚ) • B (some (Sum.inl j)) := by
          simpa [B, f] using (bp j).2.2
        simp only [Matrix.diag, LinearMap.toMatrix_apply]
        rw [heig, map_smul, Finsupp.smul_apply, smul_eq_mul,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      have hinr : ∀ j, Matrix.diag (LinearMap.toMatrix B B T) (some (Sum.inr j)) = -(s : ℚ) := by
        intro j
        have heig : T (B (some (Sum.inr j))) = -(s : ℚ) • B (some (Sum.inr j)) := by
          simpa [B, f] using (bm j).2.2
        simp only [Matrix.diag, LinearMap.toMatrix_apply]
        rw [heig, map_smul, Finsupp.smul_apply, smul_eq_mul,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      change Matrix.diag (LinearMap.toMatrix B B T) none +
          ((∑ j, Matrix.diag (LinearMap.toMatrix B B T) (some (Sum.inl j))) +
           (∑ j, Matrix.diag (LinearMap.toMatrix B B T) (some (Sum.inr j)))) = _
      rw [hnone]
      simp only [hinl, hinr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [htrace_zero] at htr
    have hint : (Q : ℤ) = (s : ℤ) * ((Module.finrank ℚ Vm : ℤ) - (Module.finrank ℚ Vp : ℤ)) := by
      have : (Q : ℚ) = (s : ℚ) * ((Module.finrank ℚ Vm : ℚ) - (Module.finrank ℚ Vp : ℚ)) := by
        linarith
      exact_mod_cast this
    have hq_int : (q : ℤ) = (s : ℤ) * (s : ℤ) := by exact_mod_cast hs.symm
    have hQ_int : (Q : ℤ) = (q : ℤ) + (c : ℤ) := by exact_mod_cast hQ_eq
    have hdvd_c : (s : ℤ) ∣ (c : ℤ) := by
      refine ⟨(Module.finrank ℚ Vm : ℤ) - (Module.finrank ℚ Vp : ℤ) - (s : ℤ), ?_⟩
      linarith
    have hq_def : (q : ℤ) = (c : ℤ) * ((k : ℤ) - 1) + 1 := by
      dsimp [q]
      cases k with
      | zero => omega
      | succ d => push_cast; ring
    obtain ⟨w, hw⟩ := hdvd_c
    have hdvd_1 : (s : ℤ) ∣ 1 := by
      refine ⟨(s : ℤ) - w * ((k : ℤ) - 1), ?_⟩
      have hsub : (c : ℤ) * ((k : ℤ) - 1) = (s : ℤ) * (w * ((k : ℤ) - 1)) := by rw [hw]; ring
      linarith
    have hle : (s : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd_1
    omega
  · have hblocks : ∀ d : ℕ, ∀ U : Submodule ℚ (Fin n → ℚ), Module.finrank ℚ U = d →
        (∀ v ∈ U, T v ∈ U) → (∀ v ∈ U, T (T v) = (q : ℚ) • v) →
        ∃ (r : ℕ) (b : Fin r × Bool → U),
          LinearIndependent ℚ b ∧
          Submodule.span ℚ (Set.range b) = ⊤ ∧
          (∀ j, T (b (j, false)).1 = (b (j, true)).1) ∧
          (∀ j, T (b (j, true)).1 = (q : ℚ) • (b (j, false)).1) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
          intro U hrank hTU hTTU
          by_cases hbot : U = ⊥
          · refine ⟨0, fun p => Fin.elim0 p.1, ?_, ?_, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
            · rw [Fintype.linearIndependent_iff]; intro _ _ p; exact Fin.elim0 p.1
            · rw [eq_top_iff]; intro x _
              have hx0 : x = 0 := Subtype.ext (by
                have hx : x.1 ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := hbot ▸ x.2; exact hx)
              rw [hx0]; exact Submodule.zero_mem _
          · have hne_bot : ∃ u ∈ U, u ≠ 0 := by
              by_contra hall; push Not at hall; apply hbot
              ext u; simp only [Submodule.mem_bot]
              exact ⟨hall u, fun h => h ▸ U.zero_mem⟩
            obtain ⟨u, huU, hu0⟩ := hne_bot
            have hTuU : T u ∈ U := hTU u huU
            let a := dot u u
            let bval := dot u (T u)
            let D := (q : ℚ) * a ^ 2 - bval ^ 2
            have ha_pos : 0 < a := hdot_self_pos u hu0
            have hTTu : T (T u) = (q : ℚ) • u := hTTU u huU
            have hTuTu : dot (T u) (T u) = (q : ℚ) * a := by
              rw [hT_symm, hTTu, hdot_smul_right]
            have hD_ne : D ≠ 0 := by
              intro hDz
              let w : Fin n → ℚ := (-bval) • u + a • T u
              have hww : dot w w = a * D := by
                simp only [w, hdot_add_left, hdot_add_right, hdot_smul_left, hdot_smul_right,
                  hTuTu, hdot_comm (T u) u]
                dsimp [a, bval, D]; ring
              rw [hDz, mul_zero] at hww
              have hw0 : w = 0 := hdot_self_eq_zero w hww
              have hTu_eq : T u = (bval / a) • u := by
                have h1 : a • T u = bval • u := by
                  ext i
                  have hi := congrFun hw0 i
                  simp only [w, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
                  linarith
                calc T u = a⁻¹ • (a • T u) := (inv_smul_smul₀ ha_pos.ne' (T u)).symm
                  _ = a⁻¹ • (bval • u) := by rw [h1]
                  _ = (bval / a) • u := by rw [smul_smul, div_eq_inv_mul]
              have hsq_eq : ((bval / a) * (bval / a)) • u = (q : ℚ) • u := by
                calc ((bval / a) * (bval / a)) • u
                    = (bval / a) • ((bval / a) • u) := mul_smul _ _ _
                  _ = (bval / a) • T u := by rw [← hTu_eq]
                  _ = T ((bval / a) • u) := (map_smul T _ _).symm
                  _ = T (T u) := by rw [← hTu_eq]
                  _ = (q : ℚ) • u := hTTu
              have hsub0 : ((bval / a) * (bval / a) - (q : ℚ)) • u = 0 := by
                rw [sub_smul, hsq_eq, sub_self]
              have hrat := sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hu0)
              exact rat_sq_ne_nat hsq (bval / a) hrat
            let U' : Submodule ℚ (Fin n → ℚ) := {
              carrier := {w | w ∈ U ∧ dot w u = 0 ∧ dot w (T u) = 0}
              zero_mem' := ⟨U.zero_mem, by simp [dot], by simp [dot]⟩
              add_mem' := fun ⟨h1, e1, f1⟩ ⟨h2, e2, f2⟩ =>
                ⟨U.add_mem h1 h2, by rw [hdot_add_left, e1, e2, add_zero],
                  by rw [hdot_add_left, f1, f2, add_zero]⟩
              smul_mem' := fun t _ ⟨h1, e1, f1⟩ =>
                ⟨U.smul_mem t h1, by rw [hdot_smul_left, e1, mul_zero],
                  by rw [hdot_smul_left, f1, mul_zero]⟩
            }
            have hTU' : ∀ w ∈ U', T w ∈ U' := by
              intro w ⟨hwU, hwu, hwTu⟩
              refine ⟨hTU w hwU, ?_, ?_⟩
              · rw [hT_symm, hwTu]
              · rw [hT_symm, hTTu, hdot_smul_right, hwu, mul_zero]
            have hU'lt : U' < U := by
              refine lt_of_le_of_ne (fun _ hw => hw.1) ?_
              intro heq
              have huU' : u ∈ U' := heq.symm ▸ huU
              exact ha_pos.ne' huU'.2.1
            have hrank_lt : Module.finrank ℚ U' < d := by
              rw [← hrank]; exact Submodule.finrank_lt_finrank_of_lt hU'lt
            obtain ⟨r, b', hb'_li, hb'_sp, hb'_f, hb'_t⟩ :=
              ih (Module.finrank ℚ U') hrank_lt U' rfl hTU' (fun w hw => hTTU w hw.1)
            let b : Fin (r + 1) × Bool → U := fun p =>
              Fin.cases
                (if p.2 then ⟨T u, hTuU⟩ else ⟨u, huU⟩)
                (fun j => ⟨(b' (j, p.2)).1, (b' (j, p.2)).2.1⟩)
                p.1
            have hb_li : LinearIndependent ℚ b := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              let α := g (0, false)
              let β := g (0, true)
              let w : Fin n → ℚ := ∑ j : Fin r, (g (j.succ, false) • (b' (j, false)).1 +
                g (j.succ, true) • (b' (j, true)).1)
              have hw_mem : w ∈ U' :=
                Submodule.sum_mem U' (fun j _ =>
                  U'.add_mem (U'.smul_mem _ (b' (j, false)).2)
                    (U'.smul_mem _ (b' (j, true)).2))
              have hval : α • u + β • T u + w = 0 := by
                have hgv : (∑ p : Fin (r + 1) × Bool, g p • (b p).1) = 0 := by
                  have := congrArg Subtype.val hg; simpa using this
                rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at hgv
                simp only [Fintype.sum_bool, b, Fin.cases_zero, Fin.cases_succ,
                  ite_true, Bool.false_eq_true, ite_false] at hgv
                ext i
                have hi := congrFun hgv i
                simp only [α, β, w, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
                  Pi.zero_apply, smul_eq_mul] at hi ⊢
                have hsw : ∑ x : Fin r, (g (x.succ, true) * (b' (x, true)).1 i +
                    g (x.succ, false) * (b' (x, false)).1 i) =
                    ∑ x : Fin r, (g (x.succ, false) * (b' (x, false)).1 i +
                    g (x.succ, true) * (b' (x, true)).1 i) :=
                  Finset.sum_congr rfl (fun _ _ => add_comm _ _)
                linarith
              have hdu : dot (α • u + β • T u + w) u = 0 := by rw [hval]; simp [dot]
              have hdTu : dot (α • u + β • T u + w) (T u) = 0 := by rw [hval]; simp [dot]
              simp only [hdot_add_left, hdot_smul_left, hw_mem.2.1, hw_mem.2.2, add_zero,
                hdot_comm (T u) u, hTuTu] at hdu hdTu
              have hα : α = 0 := by
                have h1 : D * α = 0 := by
                  dsimp [a, bval, D] at hdu hdTu ⊢
                  linarith [congrArg (fun z => (q : ℚ) * a * z) hdu,
                    congrArg (fun z => bval * z) hdTu]
                exact (mul_eq_zero.mp h1).resolve_left hD_ne
              have hβ : β = 0 := by
                have h1 : D * β = 0 := by
                  dsimp [a, bval, D] at hdu hdTu ⊢
                  linarith [congrArg (fun z => a * z) hdTu,
                    congrArg (fun z => bval * z) hdu]
                exact (mul_eq_zero.mp h1).resolve_left hD_ne
              have hw0 : w = 0 := by
                rw [hα, hβ, zero_smul, zero_smul, add_zero, zero_add] at hval; exact hval
              have hw_sub : (∑ p : Fin r × Bool, g (p.1.succ, p.2) • b' p : U') = 0 := by
                apply Subtype.ext
                simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
                rw [Fintype.sum_prod_type]
                convert hw0 using 2 with j _
                rw [Fintype.sum_bool, add_comm]
              have hrest := Fintype.linearIndependent_iff.mp hb'_li _ hw_sub
              rintro ⟨i, bl⟩
              refine Fin.cases ?_ ?_ i
              · cases bl
                · exact hα
                · exact hβ
              · intro j; exact hrest (j, bl)
            have hb_sp : Submodule.span ℚ (Set.range b) = ⊤ := by
              rw [eq_top_iff]; intro x _
              let xu := dot x.1 u
              let xTu := dot x.1 (T u)
              let α := ((q : ℚ) * a * xu - bval * xTu) / D
              let β := (a * xTu - bval * xu) / D
              let y : Fin n → ℚ := x.1 - α • u - β • T u
              have hyU' : y ∈ U' := by
                refine ⟨U.sub_mem (U.sub_mem x.2 (U.smul_mem _ huU)) (U.smul_mem _ hTuU), ?_, ?_⟩
                · simp only [y, hdot_sub_left, hdot_smul_left, hdot_comm (T u) u]
                  have hD' : (q : ℚ) * a ^ 2 - bval ^ 2 ≠ 0 := hD_ne
                  dsimp [α, β, D, xu, xTu]; field_simp [hD']; dsimp [a, bval]; ring
                · simp only [y, hdot_sub_left, hdot_smul_left, hTuTu]
                  have hD' : (q : ℚ) * a ^ 2 - bval ^ 2 ≠ 0 := hD_ne
                  dsimp [α, β, D, xu, xTu]; field_simp [hD']; dsimp [a, bval]; ring
              have hy_in_b' : (⟨y, hyU'⟩ : U') ∈ Submodule.span ℚ (Set.range b') := by
                rw [hb'_sp]; exact Submodule.mem_top
              let incl : U' →ₗ[ℚ] U := {
                toFun := fun z => ⟨z.1, z.2.1⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
              }
              have hy_in_b : (⟨y, hyU'.1⟩ : U) ∈ Submodule.span ℚ (Set.range b) := by
                have hmap := Submodule.mem_map_of_mem (f := incl) hy_in_b'
                rw [Submodule.map_span] at hmap
                refine Submodule.span_mono ?_ hmap
                rintro _ ⟨_, ⟨⟨j, bl⟩, rfl⟩, rfl⟩
                exact ⟨(j.succ, bl), by simp [b, incl]⟩
              have h0f : (⟨u, huU⟩ : U) ∈ Submodule.span ℚ (Set.range b) :=
                Submodule.subset_span ⟨(0, false), by simp [b]⟩
              have h0t : (⟨T u, hTuU⟩ : U) ∈ Submodule.span ℚ (Set.range b) :=
                Submodule.subset_span ⟨(0, true), by simp [b]⟩
              have hx_eq : x = α • ⟨u, huU⟩ + β • ⟨T u, hTuU⟩ + ⟨y, hyU'.1⟩ := by
                apply Subtype.ext; simp [y]
              rw [hx_eq]
              exact Submodule.add_mem _
                (Submodule.add_mem _ (Submodule.smul_mem _ _ h0f) (Submodule.smul_mem _ _ h0t))
                hy_in_b
            refine ⟨r + 1, b, hb_li, hb_sp, ?_, ?_⟩
            · intro j; refine Fin.cases ?_ ?_ j
              · simp [b]
              · intro j'; simpa [b] using hb'_f j'
            · intro j; refine Fin.cases ?_ ?_ j
              · simpa [b] using hTTu
              · intro j'; simpa [b] using hb'_t j'
    obtain ⟨r, b0, hb0_li, hb0_sp, hb0_f, hb0_t⟩ :=
      hblocks (Module.finrank ℚ V0) V0 rfl hT_V0 hTT_V0
    let ι := Option (Fin r × Bool)
    let f : ι → (Fin n → ℚ) := fun i =>
      match i with
      | none => one
      | some p => (b0 p).1
    have hli : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fintype.sum_option] at hg
      have hv_mem : (∑ p : Fin r × Bool, g (some p) • (b0 p).1) ∈ V0 :=
        Submodule.sum_mem V0 (fun p _ => V0.smul_mem _ (b0 p).2)
      have h0 := hT_sum_one (g none) _ hv_mem hg
      have hsub : (∑ p : Fin r × Bool, g (some p) • b0 p : V0) = 0 :=
        Subtype.ext (by simpa using h0.2)
      have hrest := Fintype.linearIndependent_iff.mp hb0_li _ hsub
      intro i; cases i with
      | none => exact h0.1
      | some p => exact hrest p
    have hspan : ⊤ ≤ Submodule.span ℚ (Set.range f) := by
      intro x _
      obtain ⟨a, v, hv, rfl⟩ := hdecomp x
      have h1 : a • one ∈ Submodule.span ℚ (Set.range f) :=
        Submodule.smul_mem _ a (Submodule.subset_span ⟨none, rfl⟩)
      have h2 : v ∈ Submodule.span ℚ (Set.range f) := by
        have hrep : (⟨v, hv⟩ : V0) ∈ Submodule.span ℚ (Set.range b0) := by
          rw [hb0_sp]; exact Submodule.mem_top
        have hmap := Submodule.mem_map_of_mem (f := V0.subtype) hrep
        rw [Submodule.map_span] at hmap
        refine Submodule.span_mono ?_ hmap
        rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨some p, rfl⟩
      exact Submodule.add_mem _ h1 h2
    let B := Module.Basis.mk hli hspan
    have htr : LinearMap.trace ℚ (Fin n → ℚ) T = (Q : ℚ) := by
      rw [LinearMap.trace_eq_matrix_trace ℚ B T, Matrix.trace, Fintype.sum_option]
      have hnone : Matrix.diag (LinearMap.toMatrix B B T) none = (Q : ℚ) := by
        have hb0 : B none = one := Module.Basis.mk_apply hli hspan none
        simp only [Matrix.diag, LinearMap.toMatrix_apply]
        rw [hb0, hT_one, ← hb0, map_smul, Finsupp.smul_apply, smul_eq_mul,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      have hsome : ∀ p : Fin r × Bool, Matrix.diag (LinearMap.toMatrix B B T) (some p) = 0 := by
        rintro ⟨j, bl⟩
        cases bl
        · have he : T (B (some (j, false))) = B (some (j, true)) := by
            simpa [B, f] using hb0_f j
          simp only [Matrix.diag, LinearMap.toMatrix_apply]
          rw [he, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
          intro h; cases h
        · have he : T (B (some (j, true))) = (q : ℚ) • B (some (j, false)) := by
            simpa [B, f] using hb0_t j
          simp only [Matrix.diag, LinearMap.toMatrix_apply]
          rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul,
            Module.Basis.repr_self, Finsupp.single_eq_of_ne, mul_zero]
          intro h; cases h
      change Matrix.diag (LinearMap.toMatrix B B T) none +
          ∑ p : Fin r × Bool, Matrix.diag (LinearMap.toMatrix B B T) (some p) = (Q : ℚ)
      rw [hnone, Finset.sum_eq_zero (fun p _ => hsome p), add_zero]
    rw [htrace_zero] at htr
    have : (0 : ℚ) < (Q : ℚ) := by dsimp [Q]; positivity
    linarith

/-- Base case `r = 0`: for all `c >= 1, k >= 2`, no `K_{2,c+1}`-free graph on
`c * k^2 + k + 1` vertices has `totS G (c * k) <= 0`. -/
theorem base_r0_no_small_S (c k : ℕ) (hc : 1 ≤ c) (hk : 2 ≤ k)
    (G : SimpleGraph (Fin (c * k ^ 2 + k + 1))) [DecidableRel G.Adj]
    (hFree : K2tFree c G)
    (hkS : (k : ℤ) * totS G (c * k) ≤ 0) : False := by
  let n : ℕ := c * k ^ 2 + k + 1
  let Q : ℕ := c * k + 1
  have hQ_eq : (Q : ℤ) = (c : ℤ) * (k : ℤ) + 1 := by simp [Q]
  have hS_le : totS G (c * k) ≤ 0 := by
    have hkpos : (0 : ℤ) < (k : ℤ) := by omega
    by_contra hgt; push Not at hgt
    linarith [mul_pos hkpos hgt]
  have hsum_deg_ge : (n : ℤ) * (Q : ℤ) ≤ ∑ v : Fin n, (G.degree v : ℤ) := by
    have hs : totS G (c * k) = (n : ℤ) * (Q : ℤ) - ∑ v : Fin n, (G.degree v : ℤ) := by
      unfold totS sVal
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [hQ_eq, n]
    linarith
  have hcs : (∑ v : Fin n, (G.degree v : ℤ)) ^ 2 ≤ (n : ℤ) * ∑ v : Fin n, (G.degree v : ℤ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℤ))
      (fun v => (G.degree v : ℤ))
    simpa [Fintype.card_fin] using h
  have hpair_eq : ∑ v : Fin n, (G.degree v : ℤ) * ((G.degree v : ℤ) - 1) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℤ) := by
    have hnat : ∑ v : Fin n, G.degree v * (G.degree v - 1) =
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
      have hl : ∑ v : Fin n, G.degree v * (G.degree v - 1) =
          (Finset.univ.sigma (fun v : Fin n => (G.neighborFinset v).offDiag)).card := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree]
        cases G.degree v with
        | zero => simp
        | succ d => simp [Nat.mul_succ]
      have hr : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card =
          ((Finset.univ : Finset (Fin n)).offDiag.sigma
            (fun p => G.neighborFinset p.1 ∩ G.neighborFinset p.2)).card :=
        (Finset.card_sigma _ _).symm
      rw [hl, hr]
      refine Finset.card_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_offDiag,
          Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx ⊢
        exact ⟨hx.2.2, G.symm.symm _ _ hx.1, G.symm.symm _ _ hx.2.1⟩
      · intro x1 _ x2 _ heq
        have h1 : x1.2 = x2.2 := by simpa using congrArg Sigma.fst heq
        have h2 : x1.1 = x2.1 := by
          have := congrArg (fun z : Σ p : Fin n × Fin n, Fin n => z.2) heq
          exact this
        exact Sigma.ext h2 (heq_of_eq h1)
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_offDiag,
          Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
        refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_offDiag,
          SimpleGraph.mem_neighborFinset]
        exact ⟨G.symm.symm _ _ hy.2.1, G.symm.symm _ _ hy.2.2, hy.1⟩
    have hcl : ∑ v : Fin n, (G.degree v : ℤ) * ((G.degree v : ℤ) - 1) =
        ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      cases G.degree v <;> simp [Nat.cast_mul]
    rw [hcl, hnat, Nat.cast_sum]
  have hpair_le : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℤ) ≤
      (c : ℤ) * (n : ℤ) * ((n : ℤ) - 1) := by
    have hcard : ((Finset.univ : Finset (Fin n)).offDiag.card : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      have : (Finset.univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        cases n with
        | zero => simp
        | succ d => simp [Nat.mul_succ]
      rw [this]
      cases n with
      | zero => simp
      | succ d => simp [Nat.cast_mul]
    calc ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℤ)
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, (c : ℤ) :=
            Finset.sum_le_sum (fun p hp => by
              exact_mod_cast hFree p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)
      _ = (c : ℤ) * (n : ℤ) * ((n : ℤ) - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hn_eq : (n : ℤ) - 1 = (k : ℤ) * (Q : ℤ) := by
    dsimp [n, Q]; ring
  have hsum_sq_eq : ∑ v : Fin n, (G.degree v : ℤ) ^ 2 =
      (∑ v : Fin n, (G.degree v : ℤ)) +
      ∑ v : Fin n, (G.degree v : ℤ) * ((G.degree v : ℤ) - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hdeg_ub : ∑ v : Fin n, (G.degree v : ℤ) ≤ (n : ℤ) * (Q : ℤ) := by
    have hnn_n : (0 : ℤ) < (n : ℤ) := by dsimp [n]; positivity
    have h1 : (∑ v : Fin n, (G.degree v : ℤ)) ^ 2 ≤
        (n : ℤ) * ((∑ v : Fin n, (G.degree v : ℤ)) + (c : ℤ) * (n : ℤ) * ((n : ℤ) - 1)) := by
      rw [hsum_sq_eq, hpair_eq] at hcs
      nlinarith [hcs, hpair_le, hnn_n]
    set Dsum := ∑ v : Fin n, (G.degree v : ℤ)
    have hnQ_nn : (0 : ℤ) ≤ (n : ℤ) * (Q : ℤ) := by positivity
    have hfac : (Dsum - (n : ℤ) * (Q : ℤ)) * (Dsum + (n : ℤ) * ((Q : ℤ) - 1)) ≤ 0 := by
      rw [hn_eq] at h1
      have hid : (c : ℤ) * (n : ℤ) * ((k : ℤ) * (Q : ℤ)) = (n : ℤ) * (Q : ℤ) * ((Q : ℤ) - 1) := by
        rw [hQ_eq]; ring
      nlinarith [h1, hid]
    have hpos : 0 < Dsum + (n : ℤ) * ((Q : ℤ) - 1) := by
      have hQ2 : (2 : ℤ) ≤ (Q : ℤ) := by dsimp [Q]; nlinarith
      nlinarith [hsum_deg_ge, hnn_n, hQ2]
    nlinarith [hfac, hpos]
  have hsum_deg_eq : ∑ v : Fin n, (G.degree v : ℤ) = (n : ℤ) * (Q : ℤ) :=
    le_antisymm hdeg_ub hsum_deg_ge
  have hvar_zero : ∑ v : Fin n, ((G.degree v : ℤ) - (Q : ℤ)) ^ 2 ≤ 0 := by
    have hexp : ∑ v : Fin n, ((G.degree v : ℤ) - (Q : ℤ)) ^ 2 =
        (∑ v : Fin n, (G.degree v : ℤ) ^ 2) - 2 * (Q : ℤ) * (∑ v : Fin n, (G.degree v : ℤ)) +
        (n : ℤ) * (Q : ℤ) ^ 2 := by
      calc ∑ v : Fin n, ((G.degree v : ℤ) - (Q : ℤ)) ^ 2
          = ∑ v : Fin n, ((G.degree v : ℤ) ^ 2 - 2 * (Q : ℤ) * (G.degree v : ℤ) + (Q : ℤ) ^ 2) :=
              Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp only [nsmul_eq_mul]
    rw [hexp, hsum_sq_eq, hpair_eq, hsum_deg_eq]
    rw [hn_eq] at hpair_le
    have hid : (c : ℤ) * (n : ℤ) * ((k : ℤ) * (Q : ℤ)) = (n : ℤ) * (Q : ℤ) * ((Q : ℤ) - 1) := by
      rw [hQ_eq]; ring
    linarith [hpair_le, hid]
  have hreg : ∀ v : Fin n, G.degree v = Q := by
    intro v
    have hsum0 : ∑ u : Fin n, ((G.degree u : ℤ) - (Q : ℤ)) ^ 2 = 0 :=
      le_antisymm hvar_zero (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 v
      (Finset.mem_univ v)
    have hdiff : (G.degree v : ℤ) - (Q : ℤ) = 0 := sq_eq_zero_iff.mp hv0
    omega
  have hpair_eq_full : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℤ) =
      (c : ℤ) * (n : ℤ) * ((n : ℤ) - 1) := by
    rw [← hpair_eq]
    simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hn_eq, hQ_eq]; ring
  have hcodeg : ∀ u v : Fin n, u ≠ v →
      (G.neighborFinset u ∩ G.neighborFinset v).card = c := by
    intro u v huv
    have hdiff0 : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ((c : ℤ) - ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, hpair_eq_full, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ : Finset (Fin n)).offDiag.card : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        have : (Finset.univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
          rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
          cases n with
          | zero => simp
          | succ d => simp [Nat.mul_succ]
        rw [this]; cases n with | zero => simp | succ d => simp [Nat.cast_mul]
      rw [hcard]; ring
    have hnn : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        0 ≤ (c : ℤ) - ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℤ) := fun p hp => by
      have := hFree p.1 p.2 (Finset.mem_offDiag.mp hp).2.2; omega
    have hmem : (u, v) ∈ (Finset.univ : Finset (Fin n)).offDiag := by
      simp [Finset.mem_offDiag, huv]
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 (u, v) hmem
    dsimp only at hp0
    have hle := hFree u v huv
    omega
  exact no_regular_k2t_friendship_graph c k hc hk G hreg hcodeg

end BaseCaseR0

end Erdos558Proof
