module

public import BipartiteProofs.CompletionCore
public import BipartiteProofs.CommonCoreK2t

@[expose] public section

/-!
# Vertex completion, Section 6: completing the matrix and the trace contradiction
-/

namespace Erdos558Completion

open Finset SimpleGraph

/-- A binary symmetric loopless matrix with the row sums and codegrees of a friendship type
graph does not exist. -/
lemma no_matrix {N : Type*} [Fintype N] [DecidableEq N] (X : N → N → ℤ) (c k : ℕ) (hc : 1 ≤ c)
    (hk : 2 ≤ k) (hcard : Fintype.card N = c * k ^ 2 + k + 1) (hsym : ∀ i j, X i j = X j i)
    (hbin : ∀ i j, X i j = 0 ∨ X i j = 1) (hdiag : ∀ i, X i i = 0)
    (hrow : ∀ i, ∑ j, X i j = (c : ℤ) * k + 1)
    (hsq : ∀ i j, i ≠ j → ∑ l, X i l * X l j = c) : False := by
  let e : Fin (c * k ^ 2 + k + 1) ≃ N := (Fintype.equivFinOfCardEq hcard).symm
  let G : SimpleGraph (Fin (c * k ^ 2 + k + 1)) :=
    { Adj := fun a b => X (e a) (e b) = 1
      symm := ⟨fun a b hab => by rw [hsym]; exact hab⟩
      loopless := ⟨fun a ha => by rw [hdiag] at ha; exact zero_ne_one ha⟩ }
  let : DecidableRel G.Adj := fun a b => decEq (X (e a) (e b)) 1
  have hadj : ∀ a b, G.Adj a b ↔ X (e a) (e b) = 1 := fun a b => Iff.rfl
  refine Erdos558Proof.no_regular_k2t_friendship_graph c k hc hk G ?_ ?_
  · intro a
    have h1 : (G.degree a : ℤ) = ∑ b, X (e a) (e b) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
      push_cast
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun b => X (e a) (e b) = 1)
        (fun b => X (e a) (e b))]
      rw [Finset.sum_eq_zero (s := univ.filter (fun b => ¬ X (e a) (e b) = 1))
        (fun b hb => (hbin _ _).resolve_right (Finset.mem_filter.mp hb).2), add_zero]
      refine Finset.sum_congr ?_ (fun b hb => ((Finset.mem_filter.mp hb).2).symm)
      ext b; simp [SimpleGraph.mem_neighborFinset, hadj]
    have h2 := Equiv.sum_comp e (fun j => X (e a) j)
    rw [h2, hrow] at h1
    exact_mod_cast h1
  · intro a b hab
    have h1 : ((G.neighborFinset a ∩ G.neighborFinset b).card : ℤ) =
        ∑ l, X (e a) (e l) * X (e l) (e b) := by
      rw [Finset.card_eq_sum_ones]
      push_cast
      rw [← Finset.sum_filter_add_sum_filter_not univ
        (fun l => X (e a) (e l) = 1 ∧ X (e b) (e l) = 1)
        (fun l => X (e a) (e l) * X (e l) (e b))]
      rw [Finset.sum_eq_zero
        (s := univ.filter (fun l => ¬ (X (e a) (e l) = 1 ∧ X (e b) (e l) = 1)))
        (fun l hl => by
          have h2 := (Finset.mem_filter.mp hl).2
          rw [hsym (e l) (e b)]
          rcases hbin (e a) (e l) with h3 | h3
          · rw [h3, zero_mul]
          · rcases hbin (e b) (e l) with h4 | h4
            · rw [h4, mul_zero]
            · exact absurd ⟨h3, h4⟩ h2), add_zero]
      refine Finset.sum_congr ?_ (fun l hl => ?_)
      · ext l; simp [SimpleGraph.mem_neighborFinset, hadj]
      · obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp hl).2
        rw [h3, hsym, h4]; norm_num
    have h2 := Equiv.sum_comp e (fun l => X (e a) l * X l (e b))
    rw [h2, hsq _ _ (fun h => hab (e.injective h))] at h1
    exact_mod_cast h1

variable {V : Type*} [Fintype V] [DecidableEq V] {C : V → V → ℤ} {I : Finset V} {c r Q : ℤ}

/-- The block `c J - C W`. -/
def Rb (c Q : ℤ) (C : V → V → ℤ) (i j : V) : ℤ := c - ∑ k, C i k * defect c Q C k j

namespace Gram

lemma dsym (g : Gram C I c r Q) (i j : V) : defect c Q C i j = defect c Q C j i :=
  defect_symm c Q C g.sym i j

lemma rb_sym (g : Gram C I c r Q) {i j : V} (hi : i ∈ I) (hj : j ∈ I) :
    Rb c Q C i j = Rb c Q C j i := by
  have h1 := commutator c Q C g.sym i j
  rw [g.one i hi, g.one j hj] at h1
  have h2 : ∑ l, defect c Q C i l * C l j = ∑ k, C j k * defect c Q C k i :=
    Finset.sum_congr rfl (fun l _ => by rw [g.dsym i l, g.sym l j]; ring)
  rw [h2] at h1
  unfold Rb; linarith

/-- `C W + W F = c J`. -/
lemma cw (g : Gram C I c r Q) (i : V) {j : V} (hj : j ∈ I) :
    ∑ l ∈ I, defect c Q C i l * Rb c Q C l j = Rb c Q C i j := by
  have h1 : ∑ l ∈ I, defect c Q C i l * Rb c Q C l j =
      c * ∑ l ∈ I, defect c Q C i l - ∑ k, C j k * defect c Q C k i := by
    calc _ = ∑ l ∈ I, (c * defect c Q C i l -
          ∑ k, C j k * (defect c Q C k l * defect c Q C l i)) := by
          refine Finset.sum_congr rfl (fun l hl => ?_)
          rw [g.rb_sym hl hj]
          unfold Rb
          rw [mul_sub, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl (fun k _ => by rw [g.dsym i l]; ring)
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl (fun k _ => by rw [← Finset.mul_sum, ← g.fac k i])
  rw [h1, g.rowW i]
  have h2 := commutator c Q C g.sym i j
  have h3 : ∑ l, defect c Q C i l * C l j = ∑ k, C j k * defect c Q C k i :=
    Finset.sum_congr rfl (fun l _ => by rw [g.dsym i l, g.sym l j]; ring)
  rw [h3, g.one j hj] at h2
  unfold Rb; linarith

lemma rb_sum (g : Gram C I c r Q) (i : V) :
    ∑ m ∈ I, Rb c Q C i m = c * r - ∑ k, C i k * sv Q C k := by
  unfold Rb
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, g.card, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun k _ => by rw [← Finset.mul_sum, g.rowW k])]
  ring

/-- Row sums at the new vertices. -/
lemma new_row (g : Gram C I c r Q) {j : V} (hj : j ∈ I) :
    ∑ k, defect c Q C k j + ∑ m ∈ I, Rb c Q C j m = Q := by
  rw [Finset.sum_congr rfl (fun k _ => g.dsym k j),
    defect_row c (c * r) Q C (by rw [g.hm]; ring) j, g.rb_sum, g.one j hj]
  ring

/-- The new principal block. -/
lemma new_block (g : Gram C I c r Q) {j m : V} (hj : j ∈ I) (hm : m ∈ I) :
    ∑ k, defect c Q C j k * defect c Q C k m + ∑ l ∈ I, Rb c Q C j l * Rb c Q C l m =
      (if j = m then Q - c else 0) + c := by
  have hsumR : ∑ l ∈ I, Rb c Q C l m = ∑ l ∈ I, Rb c Q C m l :=
    Finset.sum_congr rfl (fun l hl => g.rb_sym hl hm)
  have h1 : ∑ l ∈ I, Rb c Q C j l * Rb c Q C l m =
      c * ∑ l ∈ I, Rb c Q C m l - ∑ k, C j k * Rb c Q C k m := by
    calc _ = ∑ l ∈ I, (c * Rb c Q C l m -
          ∑ k, C j k * (defect c Q C k l * Rb c Q C l m)) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [show Rb c Q C j l = c - ∑ k, C j k * defect c Q C k l from rfl, sub_mul,
            Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm, hsumR]
          congr 1
          exact Finset.sum_congr rfl (fun k _ => by rw [← Finset.mul_sum, g.cw k hm])
  have h2 : ∑ k, C j k * Rb c Q C k m = c * ∑ k, C j k -
      ∑ n, (∑ k, C j k * C k n) * defect c Q C n m := by
    calc _ = ∑ k, (c * C j k - ∑ n, C j k * C k n * defect c Q C n m) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          unfold Rb
          rw [mul_sub, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl (fun n _ => by ring)
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl (fun n _ => (Finset.sum_mul _ _ _).symm)
  have h3 : ∑ n, (∑ k, C j k * C k n) * defect c Q C n m =
      (Q - c) * defect c Q C j m + c * ∑ n, defect c Q C n m -
        ∑ n, defect c Q C j n * defect c Q C n m := by
    have h4 : ∀ n, (∑ k, C j k * C k n) * defect c Q C n m =
        (if j = n then (Q - c) * defect c Q C n m else 0) + c * defect c Q C n m -
          defect c Q C j n * defect c Q C n m := by
      intro n
      have h5 : ∑ k, C j k * C k n = (if j = n then Q - c else 0) + c - defect c Q C j n := by
        unfold defect; ring
      rw [h5]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun n _ => h4 n), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, ← Finset.mul_sum]
    simp
  have h6 := g.new_row hm
  have h7 : ∑ k, C j k = Q - 1 := by
    have := g.one j hj; unfold sv at this; linarith
  have h8 : ∑ l ∈ I, Rb c Q C m l = Q - ∑ k, defect c Q C k m := by linarith
  rw [h1, h2, h3, h7, h8, g.orth j hj m hm]
  split_ifs <;> ring

/-- The completed matrix. -/
def X (c Q : ℤ) (C : V → V → ℤ) (I : Finset V) : V ⊕ I → V ⊕ I → ℤ
  | Sum.inl i, Sum.inl j => C i j
  | Sum.inl i, Sum.inr l => defect c Q C i l
  | Sum.inr l, Sum.inl i => defect c Q C l i
  | Sum.inr l, Sum.inr m => Rb c Q C l m

lemma X_sym (g : Gram C I c r Q) (a b : V ⊕ I) : X c Q C I a b = X c Q C I b a := by
  rcases a with i | l <;> rcases b with j | m
  · exact g.sym i j
  · exact g.dsym i m
  · exact g.dsym l j
  · exact g.rb_sym l.2 m.2

lemma X_row (g : Gram C I c r Q) (a : V ⊕ I) : ∑ b, X c Q C I a b = Q := by
  rw [Fintype.sum_sum_type]
  rcases a with i | l
  · simp only [X]
    rw [Finset.sum_coe_sort I (fun l => defect c Q C i l), g.rowW i]
    unfold sv; ring
  · simp only [X]
    rw [Finset.sum_coe_sort I (fun m => Rb c Q C l m)]
    have h1 := g.new_row l.2
    have h2 : ∑ k, defect c Q C l k = ∑ k, defect c Q C k l :=
      Finset.sum_congr rfl (fun k _ => g.dsym _ _)
    rw [h2]; exact h1

lemma X_sq (g : Gram C I c r Q) (a b : V ⊕ I) :
    ∑ n, X c Q C I a n * X c Q C I n b = (if a = b then Q - c else 0) + c := by
  rw [Fintype.sum_sum_type]
  have hold : ∀ i j : V, ∑ k, C i k * C k j + ∑ l ∈ I, defect c Q C i l * defect c Q C l j =
      (if i = j then Q - c else 0) + c := by
    intro i j; rw [← g.fac i j]; unfold defect; ring
  have hmix : ∀ (i : V), ∀ m ∈ I, ∑ k, C i k * defect c Q C k m +
      ∑ l ∈ I, defect c Q C i l * Rb c Q C l m = c := by
    intro i m hm; rw [g.cw i hm]; unfold Rb; ring
  rcases a with i | l <;> rcases b with j | m
  · simp only [X, Sum.inl.injEq]
    rw [Finset.sum_coe_sort I (fun l => defect c Q C i l * defect c Q C l j)]
    exact hold i j
  · simp only [X, reduceCtorEq, if_false, zero_add]
    rw [Finset.sum_coe_sort I (fun l => defect c Q C i l * Rb c Q C l m)]
    exact hmix i m m.2
  · simp only [X, reduceCtorEq, if_false, zero_add]
    rw [Finset.sum_coe_sort I (fun n => Rb c Q C l n * defect c Q C n j)]
    refine Eq.trans ?_ (hmix j l l.2)
    congr 1
    · exact Finset.sum_congr rfl (fun k _ => by rw [g.sym k j, g.dsym l k]; ring)
    · exact Finset.sum_congr rfl (fun n hn => by rw [g.rb_sym l.2 hn, g.dsym n j]; ring)
  · simp only [X, Sum.inr.injEq]
    rw [Finset.sum_coe_sort I (fun n => Rb c Q C l n * Rb c Q C n m), g.new_block l.2 m.2]
    simp only [Subtype.ext_iff]

lemma X_bin (g : Gram C I c r Q) (a b : V ⊕ I) : X c Q C I a b = 0 ∨ X c Q C I a b = 1 := by
  have h1 : ∑ n, (X c Q C I a n ^ 2 - X c Q C I a n) = 0 := by
    have h2 := g.X_sq a a
    have h3 := g.X_row a
    rw [Finset.sum_sub_distrib, h3]
    have h4 : ∑ n, X c Q C I a n ^ 2 = ∑ n, X c Q C I a n * X c Q C I n a :=
      Finset.sum_congr rfl (fun n _ => by rw [g.X_sym n a]; ring)
    rw [h4, h2]; simp
  have h5 : ∀ n ∈ (univ : Finset (V ⊕ I)), 0 ≤ X c Q C I a n ^ 2 - X c Q C I a n := by
    intro n _
    rcases le_or_gt (X c Q C I a n) 0 with h | h <;> nlinarith
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg h5).mp h1 b (Finset.mem_univ b)
  have h7 : X c Q C I a b * (X c Q C I a b - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h7 with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma X_diag (g : Gram C I c r Q) (a : V ⊕ I) : X c Q C I a a = 0 := by
  rcases a with i | l
  · exact g.diagC i
  · have hj : (l : V) ∈ I := l.2
    obtain ⟨e, he⟩ := double_sum_parity'
      (fun n n' => X c Q C I (Sum.inl (l : V)) n * X c Q C I (Sum.inl (l : V)) n' *
        X c Q C I n n') (fun n n' => by rw [g.X_sym n' n]; ring)
    have h1 : ∑ n, ∑ n', X c Q C I (Sum.inl (l : V)) n * X c Q C I (Sum.inl (l : V)) n' *
        X c Q C I n n' = c * Q := by
      have h2 : ∀ n, ∑ n', X c Q C I (Sum.inl (l : V)) n * X c Q C I (Sum.inl (l : V)) n' *
          X c Q C I n n' = (if Sum.inl (l : V) = n then
            X c Q C I (Sum.inl (l : V)) n * (Q - c) else 0) +
              c * X c Q C I (Sum.inl (l : V)) n := by
        intro n
        have h3 : ∑ n', X c Q C I (Sum.inl (l : V)) n * X c Q C I (Sum.inl (l : V)) n' *
            X c Q C I n n' = X c Q C I (Sum.inl (l : V)) n *
              ∑ n', X c Q C I (Sum.inl (l : V)) n' * X c Q C I n' n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun n' _ => by rw [g.X_sym n n']; ring)
        rw [h3, g.X_sq]; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun n _ => h2 n), Finset.sum_add_distrib, Finset.sum_ite_eq,
        ← Finset.mul_sum, g.X_row]
      simp [X, g.diagC]
    have h4 : ∑ n, X c Q C I (Sum.inl (l : V)) n * X c Q C I (Sum.inl (l : V)) n *
        X c Q C I n n = Rb c Q C l l := by
      rw [Fintype.sum_sum_type]
      simp only [X, g.diagC, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_coe_sort I (fun m => defect c Q C l m * defect c Q C l m * Rb c Q C m m),
        Finset.sum_eq_single (l : V)]
      · rw [g.orth l hj l hj]; simp
      · intro m hm hml
        rw [g.orth l hj m hm, if_neg (fun h => hml h.symm)]; ring
      · intro h; exact absurd hj h
    rw [h1, h4] at he
    obtain ⟨e', he'⟩ := g.even_cQ
    have h5 := g.X_bin (Sum.inr l) (Sum.inr l)
    simp only [X] at h5 ⊢
    omega

theorem absurd_of (g : Gram C I c r Q) (c' k : ℕ) (hc' : (c' : ℤ) = c) (hk : 2 ≤ k)
    (hQ : Q = c * k + 1) : False := by
  have hc := g.hc
  refine no_matrix (X c Q C I) c' k (by omega) hk ?_ g.X_sym g.X_bin g.X_diag ?_ ?_
  · have h1 : (Fintype.card (V ⊕ I) : ℤ) = Fintype.card V + r := by
      rw [Fintype.card_sum, Fintype.card_coe]; push_cast; rw [g.card]
    have h2 : (Fintype.card (V ⊕ I) : ℤ) = c' * k ^ 2 + k + 1 := by
      refine mul_left_cancel₀ (show c ≠ 0 by linarith) ?_
      rw [h1, mul_add, g.hm, hQ, hc']; ring
    exact_mod_cast h2
  · intro i; rw [g.X_row, hQ, hc']
  · intro i j hij; rw [g.X_sq, if_neg hij, zero_add, hc']

end Gram

end Erdos558Completion
