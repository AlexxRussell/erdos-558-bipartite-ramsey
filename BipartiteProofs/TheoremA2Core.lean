module

public import BipartiteProofs.CommonCoreK2t
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem A2 Core Identities and Normalized Real Setup (`K_{2, c+1}`)

For `c >= 1`, `k >= 1`, `r >= 0`, `K := c * k`, `Q := K + 1`, `R' := c * r`,
and `m = c * k^2 + k + 1 - r = k * Q + 1 - r`, proves:
- Deficit multigraph `degM c G x : ℤ` and master identity `(G_{2,t})`
- Master identity `(I1_{2,t})`: `2D + A2 + R = (2K + 1) S - R' m`
- Parity lemma `(MP_{2,t})`: for odd `c`, odd `d(x)` implies `degM c G x >= 1`
- `(I2_{2,t} + |Z|)` for odd `c`, even `k`
- `(S1)`, `(S11_{2,t})`, `(E_lo+_{2,t})`, `(BR_{2,t})`
- Normalized real setups `large_real_setup_k2t` and `small_real_setup_k2t`
-/

namespace Erdos558Proof

open Finset SimpleGraph

section DeficitCore

variable {m : ℕ} (c : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]

/-- Weighted codegree deficit at vertex `x`:
`sum_{y != x} (c - |N(x) cap N(y)|)`. Nonnegative whenever `K2tFree c G`. -/
def degM (x : Fin m) : ℤ :=
  ∑ y ∈ Finset.univ.erase x, ((c : ℤ) - ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ))

def partP (K : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x => 0 < sVal G K x)

def partZ (K : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x => sVal G K x = 0)

def partN (K : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x => sVal G K x < 0)

def aVal (K : ℕ) (x : Fin m) : ℤ :=
  -sVal G K x

def sPlus (K : ℕ) : ℤ :=
  ∑ x ∈ partP G K, sVal G K x

def totT (K : ℕ) : ℤ :=
  ∑ x ∈ partN G K, aVal G K x

def defP (K : ℕ) : ℤ :=
  sPlus G K - ((partP G K).card : ℤ)

def momA2 (K : ℕ) : ℤ :=
  ∑ x ∈ partP G K, (sVal G K x) ^ 2

def momR (K : ℕ) : ℤ :=
  ∑ x ∈ partN G K, (aVal G K x) ^ 2

def twoD : ℤ :=
  ∑ x : Fin m, degM c G x

def eNP (K : ℕ) : ℤ :=
  ∑ w ∈ partN G K, ((partP G K ∩ G.neighborFinset w).card : ℤ)

def eNZ (K : ℕ) : ℤ :=
  ∑ w ∈ partN G K, ((partZ G K ∩ G.neighborFinset w).card : ℤ)

def fNP (K : ℕ) : ℤ :=
  ∑ w ∈ partN G K, ∑ y ∈ partP G K ∩ G.neighborFinset w, sVal G K y

def fZP (K : ℕ) : ℤ :=
  ∑ x ∈ partZ G K, ∑ y ∈ partP G K ∩ G.neighborFinset x, sVal G K y

lemma degM_nonneg (hFree : K2tFree c G) (x : Fin m) : 0 ≤ degM c G x :=
  Finset.sum_nonneg (fun y hy => by
    have hle := hFree x y (Finset.mem_erase.mp hy).1.symm
    omega)

lemma twoD_nonneg (hFree : K2tFree c G) : 0 ≤ twoD c G :=
  Finset.sum_nonneg (fun x _ => degM_nonneg c G hFree x)

lemma card_parts_eq (K : ℕ) :
    ((partP G K).card : ℤ) + ((partZ G K).card : ℤ) + ((partN G K).card : ℤ) = (m : ℤ) := by
  have h1 : Disjoint (partP G K) (partZ G K) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partP, partZ, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
  have h2 : Disjoint (partP G K ∪ partZ G K) (partN G K) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy; omega
  have hu : partP G K ∪ partZ G K ∪ partN G K = Finset.univ := by
    ext x
    simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have hcard : (partP G K).card + (partZ G K).card + (partN G K).card = m := by
    calc (partP G K).card + (partZ G K).card + (partN G K).card
        = (partP G K ∪ partZ G K).card + (partN G K).card := by
            rw [Finset.card_union_of_disjoint h1]
      _ = (partP G K ∪ partZ G K ∪ partN G K).card := by
            rw [Finset.card_union_of_disjoint h2]
      _ = m := by rw [hu, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

lemma totS_eq_sPlus_sub_totT (K : ℕ) :
    totS G K = sPlus G K - totT G K := by
  have h1 : Disjoint (partP G K) (partZ G K) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partP, partZ, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
  have h2 : Disjoint (partP G K ∪ partZ G K) (partN G K) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy; omega
  have hu : partP G K ∪ partZ G K ∪ partN G K = Finset.univ := by
    ext x
    simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have hZ : ∑ x ∈ partZ G K, sVal G K x = 0 :=
    Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp hx).2)
  unfold totS sPlus totT aVal
  rw [← hu, Finset.sum_union h2, Finset.sum_union h1, hZ, add_zero, Finset.sum_neg_distrib]
  ring

lemma sPlus_eq (K : ℕ) : sPlus G K = totS G K + totT G K := by
  linarith [totS_eq_sPlus_sub_totT G K]

lemma defP_nonneg (K : ℕ) : 0 ≤ defP G K := by
  unfold defP sPlus
  have hcard : ((partP G K).card : ℤ) = ∑ _x ∈ partP G K, (1 : ℤ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)

lemma nm_le_totT (K : ℕ) : ((partN G K).card : ℤ) ≤ totT G K := by
  unfold totT aVal
  have hcard : ((partN G K).card : ℤ) = ∑ _x ∈ partN G K, (1 : ℤ) := by simp
  rw [hcard]
  exact Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)

lemma totT_nonneg (K : ℕ) : 0 ≤ totT G K :=
  le_trans (Int.natCast_nonneg _) (nm_le_totT G K)

/-- `(S1)`: `A2 >= S^+ + 2p = S + t + 2p`. -/
lemma s1_bound_S (K : ℕ) :
    totS G K + totT G K + 2 * defP G K ≤ momA2 G K := by
  have hdiff : 0 ≤ ∑ x ∈ partP G K, ((sVal G K x) ^ 2 - (3 * sVal G K x - 2)) :=
    Finset.sum_nonneg (fun x hx => by
      have hs : 1 ≤ sVal G K x := by have := (Finset.mem_filter.mp hx).2; omega
      have hfac : 0 ≤ (sVal G K x - 1) * (sVal G K x - 2) := by
        by_cases h1 : sVal G K x = 1
        · simp [h1]
        · have : 2 ≤ sVal G K x := by omega
          nlinarith
      linarith)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hdiff
  have h2 : ∑ _x ∈ partP G K, (2 : ℤ) = 2 * ((partP G K).card : ℤ) := by simp [mul_comm]
  rw [h2] at hdiff
  have hsp := sPlus_eq G K
  unfold momA2 defP sPlus at *
  linarith

/-- Exact neighborhood double count for common-neighbor sums:
`sum_{y != x} |N(x) cap N(y)| = sum_{z in N(x)} (d(z) - 1)`. -/
lemma sum_codeg_eq_sum_deg_sub_one (x : Fin m) :
    ∑ y ∈ Finset.univ.erase x, ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) =
      ∑ z ∈ G.neighborFinset x, ((G.degree z : ℤ) - 1) := by
  have hnat : ∑ y ∈ Finset.univ.erase x, (G.neighborFinset x ∩ G.neighborFinset y).card =
      ∑ z ∈ G.neighborFinset x, (G.degree z - 1) := by
    have hl : ∑ y ∈ Finset.univ.erase x, (G.neighborFinset x ∩ G.neighborFinset y).card =
        ((Finset.univ.erase x).sigma (fun y => G.neighborFinset x ∩ G.neighborFinset y)).card :=
      (Finset.card_sigma _ _).symm
    have hr : ∑ z ∈ G.neighborFinset x, (G.degree z - 1) =
        ((G.neighborFinset x).sigma (fun z => (G.neighborFinset z).erase x)).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      have hxz : x ∈ G.neighborFinset z := by
        rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact G.symm.symm _ _ hz
      rw [Finset.card_erase_of_mem hxz, SimpleGraph.card_neighborFinset_eq_degree]
    rw [hl, hr]
    refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hp ⊢
      exact ⟨hp.2.1, hp.1, G.symm.symm _ _ hp.2.2⟩
    · intro p1 _ p2 _ heq
      have h1 : p1.2 = p2.2 := by simpa using congrArg Sigma.fst heq
      have h2 : p1.1 = p2.1 := by
        have := congrArg (fun q : Σ z : Fin m, Fin m => q.2) heq; exact this
      exact Sigma.ext h2 (heq_of_eq h1)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨hq.2.1, hq.1, G.symm.symm _ _ hq.2.2⟩
  rw [← Nat.cast_sum, hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have hpos : 1 ≤ G.degree z := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_pos.mpr ⟨x, ?_⟩
    rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact G.symm.symm _ _ hz
  rw [Nat.cast_sub hpos, Nat.cast_one]

/-- Master identity `(G_{2,t})`: for `K = c * k`, `R' = c * r`, `m = k * (K + 1) + 1 - r` (`m >= 1`),
`degM c G x = (sum_{z in N(x)} s(z)) + K * s(x) - R'`. -/
lemma degM_eq_k2t (k r : ℕ)
    (hm : (m : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ))
    (hm1 : 1 ≤ m) (x : Fin m) :
    degM c G x =
      (∑ z ∈ G.neighborFinset x, sVal G (c * k) z) +
      (c * k : ℤ) * sVal G (c * k) x - (c * r : ℤ) := by
  have h1 : degM c G x = (c : ℤ) * ((m : ℤ) - 1) -
      ∑ z ∈ G.neighborFinset x, ((G.degree z : ℤ) - 1) := by
    unfold degM
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_codeg_eq_sum_deg_sub_one G x,
      Nat.cast_sub hm1, Nat.cast_one]
    ring
  have hs : ∑ z ∈ G.neighborFinset x, sVal G (c * k) z =
      (G.degree x : ℤ) * ((c * k : ℤ) + 1) - ∑ z ∈ G.neighborFinset x, (G.degree z : ℤ) := by
    unfold sVal
    rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree]
    simp [Nat.cast_mul]
  have hs1 : ∑ z ∈ G.neighborFinset x, ((G.degree z : ℤ) - 1) =
      (∑ z ∈ G.neighborFinset x, (G.degree z : ℤ)) - (G.degree x : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree]
    simp
  have hcm : (c : ℤ) * ((m : ℤ) - 1) = (c * k : ℤ) * ((c * k : ℤ) + 1) - (c * r : ℤ) := by
    rw [hm]; ring
  rw [h1, hcm, hs1, hs]
  unfold sVal; push_cast; ring

/-- Parity Lemma `(MP_{2,t})`: if `c` is odd, `d(x)` is odd, and `G` is `K_{2,c+1}`-free,
then `degM c G x >= 1`. -/
lemma parity_degM_ge_one_k2t (hFree : K2tFree c G) (hc_odd : Odd c)
    (x : Fin m) (hd_odd : Odd (G.degree x)) :
    1 ≤ degM c G x := by
  have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := by
    intro y hy
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ y⟩
    have ha := (G.mem_neighborFinset x y).mp hy
    exact fun heq => G.loopless.irrefl x (heq ▸ ha)
  have hle : ∑ y ∈ G.neighborFinset x,
      ((c : ℤ) - ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ)) ≤ degM c G x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y hy _ => by
      have := hFree x y (Finset.mem_erase.mp hy).1.symm; omega)
  let H : SimpleGraph (G.neighborFinset x) := {
    Adj := fun u v => G.Adj u.1 v.1
    symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩
  }
  let : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))
  have hdegH : ∀ u : G.neighborFinset x,
      H.degree u = (G.neighborFinset x ∩ G.neighborFinset u.1).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr ⟨w.2, (G.mem_neighborFinset u.1 w.1).mpr hw⟩
    · intro w1 _ w2 _ heq; exact Subtype.ext heq
    · intro y hy
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy
      refine ⟨⟨y, (G.mem_neighborFinset x y).mpr hy.1⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]; exact hy.2
  have hsum_eq : ∑ y ∈ G.neighborFinset x,
      ((c : ℤ) - ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ)) =
      (c : ℤ) * (G.degree x : ℤ) - 2 * (H.edgeFinset.card : ℤ) := by
    have hsum_deg : ∑ y ∈ G.neighborFinset x,
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) =
        2 * (H.edgeFinset.card : ℤ) := by
      have h1 : ∑ y ∈ G.neighborFinset x, (G.neighborFinset x ∩ G.neighborFinset y).card =
          ∑ u : G.neighborFinset x, H.degree u := by
        rw [← Finset.sum_attach (G.neighborFinset x)]
        refine Finset.sum_congr rfl (fun u _ => (hdegH u).symm)
      rw [← Nat.cast_sum, h1, H.sum_degrees_eq_twice_card_edges]
      push_cast; rfl
    rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul, hsum_deg, mul_comm]
  have hnn : 0 ≤ ∑ y ∈ G.neighborFinset x,
      ((c : ℤ) - ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ)) :=
    Finset.sum_nonneg (fun y hy => by
      have hne : x ≠ y := fun heq => G.loopless.irrefl x (heq ▸ (G.mem_neighborFinset x y).mp hy)
      have := hFree x y hne; omega)
  rw [hsum_eq] at hnn hle
  obtain ⟨a, ha⟩ := hc_odd
  obtain ⟨b, hb⟩ := hd_odd
  have hcd : (c : ℤ) * (G.degree x : ℤ) = 2 * (2 * (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ)) + 1 := by
    rw [ha, hb]; push_cast; ring
  omega

lemma sum_deg_mul_sVal (K : ℕ) :
    ∑ x : Fin m, (G.degree x : ℤ) * sVal G K x =
      ((K : ℤ) + 1) * totS G K - momA2 G K - momR G K := by
  have h1 : ∑ x : Fin m, (G.degree x : ℤ) * sVal G K x =
      ((K : ℤ) + 1) * totS G K - ∑ x : Fin m, (sVal G K x) ^ 2 := by
    unfold totS
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by unfold sVal; ring)
  have hd1 : Disjoint (partP G K) (partZ G K) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partP, partZ, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
  have hd2 : Disjoint (partP G K ∪ partZ G K) (partN G K) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy; omega
  have hu : partP G K ∪ partZ G K ∪ partN G K = Finset.univ := by
    ext x
    simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have hZ : ∑ x ∈ partZ G K, (sVal G K x) ^ 2 = 0 :=
    Finset.sum_eq_zero (fun x hx => by rw [(Finset.mem_filter.mp hx).2]; norm_num)
  have hsq : ∑ x : Fin m, (sVal G K x) ^ 2 = momA2 G K + momR G K := by
    rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1, hZ, add_zero]
    unfold momA2 momR aVal; congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  linarith

lemma sum_nbr_swap {A B : Finset (Fin m)} (f : Fin m → ℤ) :
    ∑ x ∈ A, ∑ z ∈ B ∩ G.neighborFinset x, f z =
      ∑ z ∈ B, ((A ∩ G.neighborFinset z).card : ℤ) * f z := by
  have h1 : ∀ x ∈ A, ∑ z ∈ B ∩ G.neighborFinset x, f z =
      ∑ z ∈ B, if G.Adj x z then f z else 0 := by
    intro x _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z; simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.sum_filter]
  have hf : A.filter (fun x => G.Adj x z) = A ∩ G.neighborFinset z := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact and_congr_right (fun _ => ⟨fun h => G.symm.symm _ _ h, fun h => G.symm.symm _ _ h⟩)
  rw [hf, Finset.sum_const, nsmul_eq_mul]

lemma sum_nbr_sVal_split (K : ℕ) (x : Fin m) :
    ∑ z ∈ G.neighborFinset x, sVal G K z =
      (∑ y ∈ partP G K ∩ G.neighborFinset x, sVal G K y) -
      (∑ w ∈ partN G K ∩ G.neighborFinset x, aVal G K w) := by
  have hd1 : Disjoint (partP G K ∩ G.neighborFinset x) (partZ G K ∩ G.neighborFinset x) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [partP, partZ, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hd2 : Disjoint ((partP G K ∩ G.neighborFinset x) ∪ (partZ G K ∩ G.neighborFinset x))
      (partN G K ∩ G.neighborFinset x) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2; omega
  have hu : (partP G K ∩ G.neighborFinset x) ∪ (partZ G K ∩ G.neighborFinset x) ∪
      (partN G K ∩ G.neighborFinset x) = G.neighborFinset x := by
    ext z
    simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases h1 : 0 < sVal G K z
      · exact Or.inl (Or.inl ⟨h1, h⟩)
      · by_cases h2 : sVal G K z = 0
        · exact Or.inl (Or.inr ⟨h2, h⟩)
        · exact Or.inr ⟨by omega, h⟩
  have hZ : ∑ z ∈ partZ G K ∩ G.neighborFinset x, sVal G K z = 0 :=
    Finset.sum_eq_zero (fun z hz => (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2)
  conv_lhs => rw [← hu]
  rw [Finset.sum_union hd2, Finset.sum_union hd1, hZ, add_zero]
  unfold aVal; rw [Finset.sum_neg_distrib]; ring

/-- Master identity `(I1_{2,t})`: `2D + A2 + R = (2K + 1)S - R'*m`. -/
lemma master_I1_k2t (k r : ℕ)
    (hm : (m : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ)) (hm1 : 1 ≤ m) :
    twoD c G + momA2 G (c * k) + momR G (c * k) =
      (2 * (c * k : ℤ) + 1) * totS G (c * k) - (c * r : ℤ) * (m : ℤ) := by
  have hsum : twoD c G = (∑ x : Fin m, ∑ z ∈ G.neighborFinset x, sVal G (c * k) z) +
      (c * k : ℤ) * totS G (c * k) - (c * r : ℤ) * (m : ℤ) := by
    unfold twoD totS
    calc ∑ x : Fin m, degM c G x
        = ∑ x : Fin m, ((∑ z ∈ G.neighborFinset x, sVal G (c * k) z) +
            (c * k : ℤ) * sVal G (c * k) x - (c * r : ℤ)) :=
            Finset.sum_congr rfl (fun x _ => degM_eq_k2t c G k r hm hm1 x)
      _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp [mul_comm]
  have hswap : ∑ x : Fin m, ∑ z ∈ G.neighborFinset x, sVal G (c * k) z =
      ∑ z : Fin m, (G.degree z : ℤ) * sVal G (c * k) z := by
    have h := sum_nbr_swap G (A := Finset.univ) (B := Finset.univ) (sVal G (c * k))
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using h
  rw [hswap, sum_deg_mul_sVal] at hsum
  push_cast at hsum ⊢
  linarith

lemma sum_degM_P_ge_k2t (k r : ℕ)
    (hm : (m : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ)) (hm1 : 1 ≤ m) :
    (c * k : ℤ) * totS G (c * k) - totT G (c * k) - momR G (c * k) -
      (c * r : ℤ) * ((partP G (c * k)).card : ℤ) ≤
      ∑ y ∈ partP G (c * k), degM c G y := by
  let K := c * k
  have hK : (K : ℤ) = (c * k : ℤ) := by simp [K]
  have hsum : ∑ y ∈ partP G K, degM c G y =
      (∑ y ∈ partP G K, ∑ z ∈ partP G K ∩ G.neighborFinset y, sVal G K z) -
      (∑ y ∈ partP G K, ∑ w ∈ partN G K ∩ G.neighborFinset y, aVal G K w) +
      (c * k : ℤ) * sPlus G K - (c * r : ℤ) * ((partP G K).card : ℤ) := by
    calc ∑ y ∈ partP G K, degM c G y
        = ∑ y ∈ partP G K, ((∑ z ∈ G.neighborFinset y, sVal G K z) +
            (c * k : ℤ) * sVal G K y - (c * r : ℤ)) :=
            Finset.sum_congr rfl (fun y _ => degM_eq_k2t c G k r hm hm1 y)
      _ = ∑ y ∈ partP G K, (((∑ z ∈ partP G K ∩ G.neighborFinset y, sVal G K z) -
            (∑ w ∈ partN G K ∩ G.neighborFinset y, aVal G K w)) +
            (c * k : ℤ) * sVal G K y - (c * r : ℤ)) :=
            Finset.sum_congr rfl (fun y _ => by rw [sum_nbr_sVal_split])
      _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, Finset.sum_const]
            unfold sPlus; simp [mul_comm]
  have hpp_nn : 0 ≤ ∑ y ∈ partP G K, ∑ z ∈ partP G K ∩ G.neighborFinset y, sVal G K z :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun z hz => by
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2; omega))
  have hpn_ub : ∑ y ∈ partP G K, ∑ w ∈ partN G K ∩ G.neighborFinset y, aVal G K w ≤
      ((c * k : ℤ) + 1) * totT G K + momR G K := by
    rw [sum_nbr_swap G (A := partP G K) (B := partN G K) (aVal G K)]
    have hRHS : ((c * k : ℤ) + 1) * totT G K + momR G K =
        ∑ w ∈ partN G K, (((c * k : ℤ) + 1) + aVal G K w) * aVal G K w := by
      unfold totT momR
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hRHS]
    refine Finset.sum_le_sum (fun w hw => ?_)
    have hpos : 0 ≤ aVal G K w := by
      have := (Finset.mem_filter.mp hw).2; unfold aVal; omega
    have hdw : ((partP G K ∩ G.neighborFinset w).card : ℤ) ≤ ((c * k : ℤ) + 1) + aVal G K w := by
      have hsub : (partP G K ∩ G.neighborFinset w).card ≤ G.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_right
      have : (G.degree w : ℤ) = ((c * k : ℤ) + 1) + aVal G K w := by
        unfold aVal sVal; rw [hK]; ring
      linarith [show ((partP G K ∩ G.neighborFinset w).card : ℤ) ≤ (G.degree w : ℤ) from
        by exact_mod_cast hsub]
    exact mul_le_mul_of_nonneg_right hdw hpos
  have hsp := sPlus_eq G K
  have hmul : (c * k : ℤ) * sPlus G K = (c * k : ℤ) * totS G K + (c * k : ℤ) * totT G K := by
    rw [hsp]; ring
  linarith

/-- Master inequality `(I2_{2,t} + |Z|)` for odd `c` and even `k`:
`A2 <= (K+1)*S - (R'+1)*m + (R'+1)*|P| + |N^-| + t`. -/
lemma master_I2_even_k2t (hFree : K2tFree c G) (k r : ℕ) (hc_odd : Odd c) (hk_even : Even k)
    (hm : (m : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ)) (hm1 : 1 ≤ m) :
    momA2 G (c * k) ≤ ((c * k : ℤ) + 1) * totS G (c * k) - ((c * r : ℤ) + 1) * (m : ℤ) +
      ((c * r : ℤ) + 1) * ((partP G (c * k)).card : ℤ) +
      ((partN G (c * k)).card : ℤ) + totT G (c * k) := by
  let K := c * k
  have h1 := master_I1_k2t c G k r hm hm1
  have h2 := sum_degM_P_ge_k2t c G k r hm hm1
  have hZge : ((partZ G K).card : ℤ) ≤ ∑ x ∈ partZ G K, degM c G x := by
    have hcard : ((partZ G K).card : ℤ) = ∑ _x ∈ partZ G K, (1 : ℤ) := by simp
    rw [hcard]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hs0 : sVal G K x = 0 := (Finset.mem_filter.mp hx).2
    have hdeg : G.degree x = c * k + 1 := by unfold sVal at hs0; dsimp [K] at hs0; omega
    have hd_odd : Odd (G.degree x) := by
      rw [hdeg]; obtain ⟨j, hj⟩ := hk_even
      exact ⟨c * j, by rw [hj]; ring⟩
    exact parity_degM_ge_one_k2t c G hFree hc_odd x hd_odd
  have hdisj : Disjoint (partP G K) (partZ G K) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partP, partZ, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
  have hsum_le : (∑ y ∈ partP G K, degM c G y) + (∑ x ∈ partZ G K, degM c G x) ≤ twoD c G := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg (fun x => degM_nonneg c G hFree x)
  have hcards := card_parts_eq G K
  linarith

lemma f_w_ge_k2t (hFree : K2tFree c G) (k r : ℕ)
    (hm : (m : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ)) (hm1 : 1 ≤ m)
    {w : Fin m} (_hw : w ∈ partN G (c * k)) :
    (c * k : ℤ) * aVal G (c * k) w + (c * r : ℤ) +
      ∑ u ∈ partN G (c * k) ∩ G.neighborFinset w, aVal G (c * k) u ≤
      ∑ y ∈ partP G (c * k) ∩ G.neighborFinset w, sVal G (c * k) y := by
  have hdm := degM_eq_k2t c G k r hm hm1 w
  have hs := sum_nbr_sVal_split G (c * k) w
  have hnn := degM_nonneg c G hFree w
  unfold aVal at *
  linarith

lemma fNP_eq_swap (K : ℕ) :
    fNP G K = ∑ y ∈ partP G K, ((partN G K ∩ G.neighborFinset y).card : ℤ) * sVal G K y :=
  sum_nbr_swap G (A := partN G K) (B := partP G K) (sVal G K)

lemma eNP_eq_swap (K : ℕ) :
    eNP G K = ∑ y ∈ partP G K, ((partN G K ∩ G.neighborFinset y).card : ℤ) := by
  simpa [eNP] using sum_nbr_swap G (A := partN G K) (B := partP G K) (fun _ => (1 : ℤ))

lemma fZP_eq_swap (K : ℕ) :
    fZP G K = ∑ y ∈ partP G K, ((partZ G K ∩ G.neighborFinset y).card : ℤ) * sVal G K y :=
  sum_nbr_swap G (A := partZ G K) (B := partP G K) (sVal G K)

lemma eNZ_eq_swap (K : ℕ) :
    eNZ G K = ∑ x ∈ partZ G K, ((partN G K ∩ G.neighborFinset x).card : ℤ) := by
  simpa [eNZ] using sum_nbr_swap G (A := partN G K) (B := partZ G K) (fun _ => (1 : ℤ))

/-- `(S11_{2,t})`: `K * t + R' * |N^-| - (K - 1) * p <= E_NP`. -/
lemma eNP_ge_s11_k2t (hFree : K2tFree c G) (k r : ℕ) (_hK1 : 1 ≤ c * k)
    (hm : (m : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ)) (hm1 : 1 ≤ m) :
    (c * k : ℤ) * totT G (c * k) + (c * r : ℤ) * ((partN G (c * k)).card : ℤ) -
      ((c * k : ℤ) - 1) * defP G (c * k) ≤ eNP G (c * k) := by
  let K := c * k
  have hK : (K : ℤ) = (c * k : ℤ) := by simp [K]
  have hf : (c * k : ℤ) * totT G K + (c * r : ℤ) * ((partN G K).card : ℤ) ≤ fNP G K := by
    unfold fNP totT
    have hRHS : (c * k : ℤ) * (∑ w ∈ partN G K, aVal G K w) + (c * r : ℤ) * ((partN G K).card : ℤ) =
        ∑ w ∈ partN G K, ((c * k : ℤ) * aVal G K w + (c * r : ℤ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]; simp [mul_comm]
    rw [hRHS]
    refine Finset.sum_le_sum (fun w hw => ?_)
    have hfw := f_w_ge_k2t c G hFree k r hm hm1 hw
    have hnn : 0 ≤ ∑ u ∈ partN G K ∩ G.neighborFinset w, aVal G K u :=
      Finset.sum_nonneg (fun u hu => by
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2; unfold aVal; omega)
    linarith
  have hsub : fNP G K - eNP G K ≤ ((c * k : ℤ) - 1) * defP G K := by
    rw [fNP_eq_swap, eNP_eq_swap, ← Finset.sum_sub_distrib]
    have hp : ((c * k : ℤ) - 1) * defP G K =
        ∑ y ∈ partP G K, ((c * k : ℤ) - 1) * (sVal G K y - 1) := by
      unfold defP sPlus; rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
    rw [hp]
    refine Finset.sum_le_sum (fun y hy => ?_)
    have hs : 1 ≤ sVal G K y := by have := (Finset.mem_filter.mp hy).2; omega
    have hd_le : ((partN G K ∩ G.neighborFinset y).card : ℤ) ≤ ((c * k : ℤ) + 1) - sVal G K y := by
      have hs' : (partN G K ∩ G.neighborFinset y).card ≤ G.degree y := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_right
      have heq : (G.degree y : ℤ) = ((c * k : ℤ) + 1) - sVal G K y := by
        unfold sVal; rw [hK]; ring
      linarith [show ((partN G K ∩ G.neighborFinset y).card : ℤ) ≤ (G.degree y : ℤ) from
        by exact_mod_cast hs']
    have hrew : ((partN G K ∩ G.neighborFinset y).card : ℤ) * sVal G K y -
        ((partN G K ∩ G.neighborFinset y).card : ℤ) =
        ((partN G K ∩ G.neighborFinset y).card : ℤ) * (sVal G K y - 1) := by ring
    rw [hrew]
    by_cases hs1 : sVal G K y = 1
    · simp [hs1]
    · have hs2 : 2 ≤ sVal G K y := by omega
      exact mul_le_mul_of_nonneg_right (by linarith) (by omega)
  linarith

lemma eNP_le_deg_k2t (K : ℕ) :
    eNP G K ≤ ((K : ℤ) + 1) * ((partN G K).card : ℤ) + totT G K := by
  unfold eNP totT
  have hRHS : ((K : ℤ) + 1) * ((partN G K).card : ℤ) + ∑ w ∈ partN G K, aVal G K w =
      ∑ w ∈ partN G K, (((K : ℤ) + 1) + aVal G K w) := by
    rw [Finset.sum_add_distrib, Finset.sum_const]; simp [mul_comm]
  rw [hRHS]
  refine Finset.sum_le_sum (fun w _ => ?_)
  have hs : (partP G K ∩ G.neighborFinset w).card ≤ G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_right
  have heq : (G.degree w : ℤ) = ((K : ℤ) + 1) + aVal G K w := by unfold aVal sVal; ring
  linarith [show ((partP G K ∩ G.neighborFinset w).card : ℤ) ≤ (G.degree w : ℤ) from
    by exact_mod_cast hs]

/-- `(E_lo+_{2,t})` for odd `c` and even `k`:
`K * |N^-| - (K + 1) * S + (R' + 1) * m - (R' + 1) * |P| + A2 <= E_NP`. -/
lemma eLo_even_k2t (hFree : K2tFree c G) (k r : ℕ) (hc_odd : Odd c) (hk_even : Even k)
    (hm : (m : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ)) (hm1 : 1 ≤ m) :
    (c * k : ℤ) * ((partN G (c * k)).card : ℤ) - ((c * k : ℤ) + 1) * totS G (c * k) +
      ((c * r : ℤ) + 1) * (m : ℤ) - ((c * r : ℤ) + 1) * ((partP G (c * k)).card : ℤ) +
      momA2 G (c * k) ≤ eNP G (c * k) := by
  let K := c * k
  have hK : (K : ℤ) = (c * k : ℤ) := by simp [K]
  have h2 : ((c * k : ℤ) + 1) * (totT G K + ((partN G K).card : ℤ)) +
      (c * r : ℤ) * ((partN G K).card : ℤ) ≤ fNP G K + eNP G K + eNZ G K := by
    have hpart : ∀ w : Fin m,
        ((partP G K ∩ G.neighborFinset w).card : ℤ) +
        ((partZ G K ∩ G.neighborFinset w).card : ℤ) +
        ((partN G K ∩ G.neighborFinset w).card : ℤ) = (G.degree w : ℤ) := by
      intro w
      have hd1 : Disjoint (partP G K ∩ G.neighborFinset w) (partZ G K ∩ G.neighborFinset w) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [partP, partZ, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2; omega
      have hd2 : Disjoint ((partP G K ∩ G.neighborFinset w) ∪ (partZ G K ∩ G.neighborFinset w))
          (partN G K ∩ G.neighborFinset w) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2; omega
      have hu : (partP G K ∩ G.neighborFinset w) ∪ (partZ G K ∩ G.neighborFinset w) ∪
          (partN G K ∩ G.neighborFinset w) = G.neighborFinset w := by
        ext z
        simp only [partP, partZ, partN, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
        · intro h
          by_cases h1 : 0 < sVal G K z
          · exact Or.inl (Or.inl ⟨h1, h⟩)
          · by_cases h2 : sVal G K z = 0
            · exact Or.inl (Or.inr ⟨h2, h⟩)
            · exact Or.inr ⟨by omega, h⟩
      have hc' : (partP G K ∩ G.neighborFinset w).card +
          (partZ G K ∩ G.neighborFinset w).card +
          (partN G K ∩ G.neighborFinset w).card = G.degree w := by
        calc _ = ((partP G K ∩ G.neighborFinset w) ∪ (partZ G K ∩ G.neighborFinset w)).card +
                (partN G K ∩ G.neighborFinset w).card := by rw [Finset.card_union_of_disjoint hd1]
          _ = ((partP G K ∩ G.neighborFinset w) ∪ (partZ G K ∩ G.neighborFinset w) ∪
                (partN G K ∩ G.neighborFinset w)).card := by rw [Finset.card_union_of_disjoint hd2]
          _ = G.degree w := by rw [hu, SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast hc'
    have hsum : fNP G K + eNP G K + eNZ G K =
        ∑ w ∈ partN G K, ((∑ y ∈ partP G K ∩ G.neighborFinset w, sVal G K y) +
          ((partP G K ∩ G.neighborFinset w).card : ℤ) +
          ((partZ G K ∩ G.neighborFinset w).card : ℤ)) := by
      unfold fNP eNP eNZ; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hRHS : ((c * k : ℤ) + 1) * (totT G K + ((partN G K).card : ℤ)) +
        (c * r : ℤ) * ((partN G K).card : ℤ) =
        ∑ w ∈ partN G K, (((c * k : ℤ) + 1) * (aVal G K w + 1) + (c * r : ℤ)) := by
      unfold totT
      calc _ = (∑ x ∈ partN G K, ((c * k : ℤ) + 1) * aVal G K x) +
              (∑ _x ∈ partN G K, ((c * k : ℤ) + 1)) +
              (∑ _x ∈ partN G K, (c * r : ℤ)) := by rw [← Finset.mul_sum]; simp; ring
        _ = _ := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsum, hRHS]
    refine Finset.sum_le_sum (fun w hw => ?_)
    have hfw := f_w_ge_k2t c G hFree k r hm hm1 hw
    have hnn : ((partN G K ∩ G.neighborFinset w).card : ℤ) ≤
        ∑ u ∈ partN G K ∩ G.neighborFinset w, aVal G K u := by
      have hc' : ((partN G K ∩ G.neighborFinset w).card : ℤ) =
          ∑ _u ∈ partN G K ∩ G.neighborFinset w, (1 : ℤ) := by simp
      rw [hc']
      exact Finset.sum_le_sum (fun u hu => by
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2; unfold aVal; omega)
    have hdw := hpart w
    have hd_eq : (G.degree w : ℤ) = ((c * k : ℤ) + 1) + aVal G K w := by
      unfold aVal sVal; rw [hK]; ring
    linarith
  have h3 : ((c * r : ℤ) + 1) * ((partZ G K).card : ℤ) ≤ fZP G K - eNZ G K := by
    rw [eNZ_eq_swap]; unfold fZP; rw [← Finset.sum_sub_distrib]
    have hLHS : ((c * r : ℤ) + 1) * ((partZ G K).card : ℤ) =
        ∑ _x ∈ partZ G K, ((c * r : ℤ) + 1) := by simp [mul_comm]
    rw [hLHS]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hs0 : sVal G K x = 0 := (Finset.mem_filter.mp hx).2
    have hdm := degM_eq_k2t c G k r hm hm1 x
    have hsp := sum_nbr_sVal_split G K x
    have hnn : ((partN G K ∩ G.neighborFinset x).card : ℤ) ≤
        ∑ u ∈ partN G K ∩ G.neighborFinset x, aVal G K u := by
      have hc' : ((partN G K ∩ G.neighborFinset x).card : ℤ) =
          ∑ _u ∈ partN G K ∩ G.neighborFinset x, (1 : ℤ) := by simp
      rw [hc']
      exact Finset.sum_le_sum (fun u hu => by
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2; unfold aVal; omega)
    have hdeg : G.degree x = c * k + 1 := by unfold sVal at hs0; dsimp [K] at hs0; omega
    have hd_odd : Odd (G.degree x) := by
      rw [hdeg]; obtain ⟨j, hj⟩ := hk_even
      exact ⟨c * j, by rw [hj]; ring⟩
    have hmp := parity_degM_ge_one_k2t c G hFree hc_odd x hd_odd
    rw [hs0] at hdm; linarith
  have h4 : fNP G K + fZP G K ≤ ((c * k : ℤ) + 1) * sPlus G K - momA2 G K := by
    rw [fNP_eq_swap, fZP_eq_swap, ← Finset.sum_add_distrib]
    have hRHS : ((c * k : ℤ) + 1) * sPlus G K - momA2 G K =
        ∑ y ∈ partP G K, (((c * k : ℤ) + 1) - sVal G K y) * sVal G K y := by
      unfold sPlus momA2; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hRHS]
    refine Finset.sum_le_sum (fun y hy => ?_)
    have hs : 0 ≤ sVal G K y := by have := (Finset.mem_filter.mp hy).2; omega
    have hd : Disjoint (partN G K ∩ G.neighborFinset y) (partZ G K ∩ G.neighborFinset y) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [partN, partZ, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2; omega
    have hc' : (partN G K ∩ G.neighborFinset y).card + (partZ G K ∩ G.neighborFinset y).card ≤
        G.degree y := by
      rw [← Finset.card_union_of_disjoint hd, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hd_eq : (G.degree y : ℤ) = ((c * k : ℤ) + 1) - sVal G K y := by
      unfold sVal; rw [hK]; ring
    have hle : ((partN G K ∩ G.neighborFinset y).card : ℤ) +
        ((partZ G K ∩ G.neighborFinset y).card : ℤ) ≤ ((c * k : ℤ) + 1) - sVal G K y := by
      linarith [show ((partN G K ∩ G.neighborFinset y).card : ℤ) +
        ((partZ G K ∩ G.neighborFinset y).card : ℤ) ≤ (G.degree y : ℤ) from by exact_mod_cast hc']
    linarith [mul_le_mul_of_nonneg_right hle hs]
  have hsp := sPlus_eq G K
  have hcp := card_parts_eq G K
  have hmul1 : ((c * k : ℤ) + 1) * sPlus G K =
      ((c * k : ℤ) + 1) * totS G K + ((c * k : ℤ) + 1) * totT G K := by rw [hsp]; ring
  have hmul2 : ((c * r : ℤ) + 1) * ((partZ G K).card : ℤ) =
      ((c * r : ℤ) + 1) * (m : ℤ) - ((c * r : ℤ) + 1) * ((partP G K).card : ℤ) -
      ((c * r : ℤ) + 1) * ((partN G K).card : ℤ) := by
    have : ((partZ G K).card : ℤ) = (m : ℤ) - ((partP G K).card : ℤ) - ((partN G K).card : ℤ) := by
      linarith
    rw [this]; ring
  linarith

/-- Bipartite Reiman `(BR_{2,t})` for any `K_{2, c+1}`-free graph:
`E_NP^2 <= |P| * (E_NP + c * |N^-| * (|N^-| - 1))`. -/
lemma br_PN_k2t (hFree : K2tFree c G) (K : ℕ) :
    (eNP G K) ^ 2 ≤ ((partP G K).card : ℤ) *
      (eNP G K + (c : ℤ) * ((partN G K).card : ℤ) * (((partN G K).card : ℤ) - 1)) := by
  let A := partP G K
  let B := partN G K
  let d : Fin m → ℤ := fun a => ((B ∩ G.neighborFinset a).card : ℤ)
  have hE : eNP G K = ∑ a ∈ A, d a := by
    simpa [eNP, A, B, d] using sum_nbr_swap G (A := B) (B := A) (fun _ => (1 : ℤ))
  have hcs : (∑ a ∈ A, d a) ^ 2 ≤ (A.card : ℤ) * ∑ a ∈ A, (d a) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℤ)) d
  have hpair : ∑ a ∈ A, d a * (d a - 1) ≤ (c : ℤ) * (B.card : ℤ) * ((B.card : ℤ) - 1) := by
    have hnat : ∑ a ∈ A, (B ∩ G.neighborFinset a).card * ((B ∩ G.neighborFinset a).card - 1) ≤
        c * (B.card * (B.card - 1)) := by
      have hl : ∑ a ∈ A, (B ∩ G.neighborFinset a).card * ((B ∩ G.neighborFinset a).card - 1) =
          (A.sigma (fun a => (B ∩ G.neighborFinset a).offDiag)).card := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.offDiag_card]
        cases (B ∩ G.neighborFinset a).card with
        | zero => simp
        | succ n => simp [Nat.mul_succ]
      have hcard_map : (A.sigma (fun a => (B ∩ G.neighborFinset a).offDiag)).card ≤
          ∑ p ∈ B.offDiag, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn
          (fun x => (⟨x.2, x.1⟩ : Σ p : Fin m × Fin m, Fin m)) ?_ ?_
        · intro x hx
          change x ∈ A.sigma (fun a => (B ∩ G.neighborFinset a).offDiag) at hx
          change (⟨x.2, x.1⟩ : Σ p : Fin m × Fin m, Fin m) ∈
            B.offDiag.sigma (fun p => G.neighborFinset p.1 ∩ G.neighborFinset p.2)
          simp only [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset] at hx ⊢
          exact ⟨⟨hx.2.1.1, hx.2.2.1.1, hx.2.2.2⟩, G.symm.symm _ _ hx.2.1.2,
            G.symm.symm _ _ hx.2.2.1.2⟩
        · intro x1 _ x2 _ heq
          have h1 : x1.2 = x2.2 := by simpa using congrArg Sigma.fst heq
          have h2 : x1.1 = x2.1 := by
            have := congrArg (fun q : Σ p : Fin m × Fin m, Fin m => q.2) heq; exact this
          exact Sigma.ext h2 (heq_of_eq h1)
      have hsum_le : ∑ p ∈ B.offDiag, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card ≤
          c * (B.card * (B.card - 1)) := by
        calc _ ≤ ∑ _p ∈ B.offDiag, c :=
                Finset.sum_le_sum (fun p hp => hFree p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)
          _ = B.offDiag.card * c := by rw [Finset.sum_const, smul_eq_mul]
          _ = c * (B.card * (B.card - 1)) := by
                rw [mul_comm, Finset.offDiag_card]
                cases B.card with
                | zero => simp
                | succ n =>
                    have : (n + 1) * (n + 1) - (n + 1) = (n + 1) * n := by
                      rw [Nat.mul_succ]; omega
                    simp [this]
      rw [hl]; exact le_trans hcard_map hsum_le
    have hcl : ∑ a ∈ A, d a * (d a - 1) =
        ((∑ a ∈ A, (B ∩ G.neighborFinset a).card * ((B ∩ G.neighborFinset a).card - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [d, Nat.cast_mul]
      cases (B ∩ G.neighborFinset a).card <;> simp
    have hcr : ((c * (B.card * (B.card - 1)) : ℕ) : ℤ) =
        (c : ℤ) * (B.card : ℤ) * ((B.card : ℤ) - 1) := by
      cases B.card with
      | zero => simp
      | succ n => simp [Nat.cast_mul]; ring
    rw [hcl, ← hcr]; exact_mod_cast hnat
  have hsq : ∑ a ∈ A, (d a) ^ 2 = (∑ a ∈ A, d a) + ∑ a ∈ A, d a * (d a - 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hE]
  calc (∑ a ∈ A, d a) ^ 2
      ≤ (A.card : ℤ) * ∑ a ∈ A, (d a) ^ 2 := hcs
    _ = (A.card : ℤ) * ((∑ a ∈ A, d a) + ∑ a ∈ A, d a * (d a - 1)) := by rw [hsq]
    _ ≤ (A.card : ℤ) * ((∑ a ∈ A, d a) + (c : ℤ) * (B.card : ℤ) * ((B.card : ℤ) - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Int.natCast_nonneg _)

/-- Real-valued monotonicity helper for Bipartite Reiman. -/
lemma br_mono_real {L E z b : ℝ} (hL : 0 < L) (hLE : L ≤ E) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (hbr : E ^ 2 ≤ z * (E + b)) : L ^ 2 ≤ z * (L + b) := by
  by_contra h
  push Not at h
  have hzL : z * L < L ^ 2 := by nlinarith
  have hz_lt_L : z < L := by nlinarith
  have hinc : 0 ≤ (E - L) * (E + L - z) := by nlinarith
  nlinarith

/-- Normalized real setup shared by both the large-`K` universal proof and the 14 small-`K`
exact rational interval covers. -/
lemma small_real_setup_k2t (c k r mN Smax : ℕ)
    (hc_odd : Odd c) (hc3 : 3 ≤ c) (hk_even : Even k) (hk2 : 2 ≤ k)
    (hrk : r ≤ k) (hm_def : mN = c * k ^ 2 + k + 1 - r)
    (G : SimpleGraph (Fin mN)) [DecidableRel G.Adj]
    (hFree : K2tFree c G)
    (hSmax : totS G (c * k) ≤ (Smax : ℤ)) :
    let K : ℝ := (c * k : ℕ)
    let R' : ℝ := (c * r : ℕ)
    let m : ℝ := (mN : ℝ)
    let s : ℝ := (Smax : ℝ) / m
    let ρ : ℝ := (K + 1 - R') / (K - 1)
    let x : ℝ := ((partN G (c * k)).card : ℝ) / m
    let z : ℝ := ((partP G (c * k)).card : ℝ) / m
    let Eterm : ℝ := ((partN G (c * k)).card : ℝ) * (((partN G (c * k)).card : ℝ) - 1) / m ^ 2
    0 < m ∧ x = ((partN G (c * k)).card : ℝ) / m ∧ 0 ≤ z ∧ x + z ≤ 1 ∧
    z ≤ s + ρ * x ∧
    (R' + 1) - K * s ≤ (R' + 1) * z + x ∧
    (∀ L : ℝ, 0 < L → L ≤ (K + 1) * x - (R' + 1) * z + ((R' + 1) - K * s) →
      L ^ 2 ≤ z * (L + (c : ℝ) * m * Eterm)) ∧
    (∀ L : ℝ, 0 < L → L ≤ (K + 3) * x - (R' + 3) * z + ((R' + 1) - (K - 2) * s) →
      L ^ 2 ≤ z * (L + (c : ℝ) * m * Eterm)) ∧
    (∀ L : ℝ, 0 < L → L ≤ K * x - R' * z + ((R' + 1) - (K + 1) * s) →
      L ^ 2 ≤ z * (L + (c : ℝ) * m * Eterm)) := by
  intro K R' m s ρ x z Eterm
  have hle_m : r ≤ c * k ^ 2 + k + 1 := by nlinarith
  have hm_int : (mN : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ) := by
    rw [hm_def, Int.ofNat_sub hle_m]; push_cast; ring
  have hm1 : 1 ≤ mN := by rw [hm_def]; nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (show 0 < mN by omega)
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hK6 : 6 ≤ c * k := by nlinarith
  have hK_sub1_pos : (0 : ℝ) < K - 1 := by
    have : (6 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hK6
    linarith
  let Kn := c * k
  have hS1 := s1_bound_S G Kn
  have hS11 := eNP_ge_s11_k2t c G hFree k r (by omega) hm_int hm1
  have hEdeg := eNP_le_deg_k2t G Kn
  have hI2 := master_I2_even_k2t c G hFree k r hc_odd hk_even hm_int hm1
  have hElo := eLo_even_k2t c G hFree k r hc_odd hk_even hm_int hm1
  have hBR := br_PN_k2t c G hFree Kn
  have hcards := card_parts_eq G Kn
  have hsp := sPlus_eq G Kn
  have hdef : defP G Kn = sPlus G Kn - ((partP G Kn).card : ℤ) := rfl
  have hp_nn := defP_nonneg G Kn
  have ht_ge_nm := nm_le_totT G Kn
  have htp_int : ((c * k : ℤ) - 1) * (totT G Kn - defP G Kn) ≤
      ((c * k : ℤ) + 1 - (c * r : ℤ)) * ((partN G Kn).card : ℤ) := by
    have hKeq : (Kn : ℤ) = (c * k : ℤ) := by simp [Kn]
    rw [hKeq] at hEdeg; linarith
  have hZ_int : ((c * k : ℤ) - 1) * ((partP G Kn).card : ℤ) ≤
      ((c * k : ℤ) - 1) * (Smax : ℤ) +
      ((c * k : ℤ) + 1 - (c * r : ℤ)) * ((partN G Kn).card : ℤ) := by
    have hnp_eq : ((partP G Kn).card : ℤ) = totS G Kn + (totT G Kn - defP G Kn) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) - 1 by nlinarith)
    rw [hnp_eq]; linarith
  have hZ_r : z ≤ s + ρ * x := by
    have hr : (K - 1) * ((partP G Kn).card : ℝ) ≤ (K - 1) * (Smax : ℝ) +
        (K + 1 - R') * ((partN G Kn).card : ℝ) := by
      have : (((c * k : ℤ) - 1 : ℤ) : ℝ) * ((partP G Kn).card : ℝ) ≤
          (((c * k : ℤ) - 1 : ℤ) : ℝ) * (Smax : ℝ) +
          (((c * k : ℤ) + 1 - (c * r : ℤ) : ℤ) : ℝ) * ((partN G Kn).card : ℝ) := by
        exact_mod_cast hZ_int
      dsimp [K, R']; push_cast at this ⊢; exact this
    dsimp [x, z, s, ρ]; field_simp [hK_sub1_pos.ne', hm_ne]; linarith only [hr]
  have hRZ_int : ((c * r : ℤ) + 1) * (mN : ℤ) - (c * k : ℤ) * (Smax : ℤ) ≤
      ((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) + ((partN G Kn).card : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) by nlinarith)
    linarith
  have hRZ_r : (R' + 1) - K * s ≤ (R' + 1) * z + x := by
    have hr : (R' + 1) * m - K * (Smax : ℝ) ≤
        (R' + 1) * ((partP G Kn).card : ℝ) + ((partN G Kn).card : ℝ) := by
      have : (((c * r : ℤ) + 1) * (mN : ℤ) - (c * k : ℤ) * (Smax : ℤ) : ℝ) ≤
          (((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) + ((partN G Kn).card : ℤ) : ℝ) := by
        exact_mod_cast hRZ_int
      dsimp [K, R', m]; push_cast at this ⊢; exact this
    dsimp [x, z, s]; field_simp [hm_ne]; linarith only [hr]
  have hxz : x + z ≤ 1 := by
    have hle : ((partP G Kn).card : ℝ) + ((partN G Kn).card : ℝ) ≤ m := by
      have : ((partP G Kn).card : ℤ) + ((partN G Kn).card : ℤ) ≤ (mN : ℤ) := by
        linarith [Int.natCast_nonneg (partZ G Kn).card]
      dsimp [m]; exact_mod_cast this
    dsimp [x, z]; rw [← add_div, div_le_one hm_pos]; linarith only [hle]
  have hBR_r : ((eNP G Kn : ℝ) / m) ^ 2 ≤ z * ((eNP G Kn : ℝ) / m + (c : ℝ) * m * Eterm) := by
    have h1 : (eNP G Kn : ℝ) ^ 2 ≤ ((partP G Kn).card : ℝ) *
        ((eNP G Kn : ℝ) + (c : ℝ) * ((partN G Kn).card : ℝ) *
          (((partN G Kn).card : ℝ) - 1)) := by exact_mod_cast hBR
    have hdiv := div_le_div_of_nonneg_right h1 (sq_nonneg m)
    have hl : ((eNP G Kn : ℝ) / m) ^ 2 = (eNP G Kn : ℝ) ^ 2 / m ^ 2 := div_pow _ _ _
    have hr : ((partP G Kn).card : ℝ) *
        ((eNP G Kn : ℝ) + (c : ℝ) * ((partN G Kn).card : ℝ) *
          (((partN G Kn).card : ℝ) - 1)) / m ^ 2 =
        z * ((eNP G Kn : ℝ) / m + (c : ℝ) * m * Eterm) := by
      dsimp [z, Eterm, Kn]; field_simp [hm_ne]
    rw [hl, ← hr]; exact hdiv
  have hEterm_nn : 0 ≤ (c : ℝ) * m * Eterm := by
    have hnat : ∀ n : ℕ, 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := fun n => by
      cases n with
      | zero => simp
      | succ d =>
          have : ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) - 1) =
              ((d + 1 : ℕ) : ℝ) * (d : ℝ) := by push_cast; ring
          rw [this]; positivity
    dsimp [Eterm]
    exact mul_nonneg (by positivity) (div_nonneg (hnat _) (sq_nonneg _))
  have hElo_base : (c * k : ℤ) * ((partN G Kn).card : ℤ) -
      ((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) +
      ((c * r : ℤ) + 1) * (mN : ℤ) - (c * k : ℤ) * totS G Kn +
      (totT G Kn + 2 * defP G Kn) ≤ eNP G Kn := by linarith
  have hE1_int : ((c * k : ℤ) + 1) * ((partN G Kn).card : ℤ) -
      ((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) +
      ((c * r : ℤ) + 1) * (mN : ℤ) - (c * k : ℤ) * (Smax : ℤ) ≤ eNP G Kn := by
    have hK6z : (6 : ℤ) ≤ (c * k : ℤ) := by exact_mod_cast hK6
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) by linarith)
    linarith [hElo_base, ht_ge_nm, hp_nn, h1]
  have hE2_int : ((c * k : ℤ) + 3) * ((partN G Kn).card : ℤ) -
      ((c * r : ℤ) + 3) * ((partP G Kn).card : ℤ) +
      ((c * r : ℤ) + 1) * (mN : ℤ) - ((c * k : ℤ) - 2) * (Smax : ℤ) ≤ eNP G Kn := by
    have hK6z : (6 : ℤ) ≤ (c * k : ℤ) := by exact_mod_cast hK6
    have htp : 3 * ((partN G Kn).card : ℤ) - 2 * ((partP G Kn).card : ℤ) + 2 * totS G Kn ≤
        totT G Kn + 2 * defP G Kn := by linarith [hsp, hdef, ht_ge_nm]
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) - 2 by linarith)
    linarith [hElo_base, htp, h1]
  have hE3_int : (c * k : ℤ) * ((partN G Kn).card : ℤ) -
      (c * r : ℤ) * ((partP G Kn).card : ℤ) +
      ((c * r : ℤ) + 1) * (mN : ℤ) - ((c * k : ℤ) + 1) * (Smax : ℤ) ≤ eNP G Kn := by
    have hK6z : (6 : ℤ) ≤ (c * k : ℤ) := by exact_mod_cast hK6
    have htp : ((partP G Kn).card : ℤ) - totS G Kn ≤ totT G Kn + 2 * defP G Kn := by
      linarith [hsp, hdef, hp_nn]
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) + 1 by linarith)
    linarith [hElo_base, htp, h1]
  have hz_nn : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hm_pos.le
  refine ⟨hm_pos, rfl, hz_nn, hxz, hZ_r, hRZ_r, ?_, ?_, ?_⟩
  · intro L hL hLE
    have hr : (K + 1) * ((partN G Kn).card : ℝ) - (R' + 1) * ((partP G Kn).card : ℝ) +
        (R' + 1) * m - K * (Smax : ℝ) ≤ (eNP G Kn : ℝ) := by
      have : ((((c * k : ℤ) + 1) * ((partN G Kn).card : ℤ) -
          ((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) +
          ((c * r : ℤ) + 1) * (mN : ℤ) - (c * k : ℤ) * (Smax : ℤ) : ℤ) : ℝ) ≤
          ((eNP G Kn : ℤ) : ℝ) := by exact_mod_cast hE1_int
      dsimp [K, R', m]; push_cast at this ⊢; exact this
    have hdiv : (K + 1) * x - (R' + 1) * z + ((R' + 1) - K * s) ≤ (eNP G Kn : ℝ) / m := by
      have := div_le_div_of_nonneg_right hr hm_pos.le
      have hl : ((K + 1) * ((partN G Kn).card : ℝ) - (R' + 1) * ((partP G Kn).card : ℝ) +
          (R' + 1) * m - K * (Smax : ℝ)) / m =
          (K + 1) * x - (R' + 1) * z + ((R' + 1) - K * s) := by
        dsimp [x, z, s, Kn]; field_simp [hm_ne]; ring
      linarith only [this, hl]
    exact br_mono_real hL (le_trans hLE hdiv) hz_nn hEterm_nn hBR_r
  · intro L hL hLE
    have hr : (K + 3) * ((partN G Kn).card : ℝ) - (R' + 3) * ((partP G Kn).card : ℝ) +
        (R' + 1) * m - (K - 2) * (Smax : ℝ) ≤ (eNP G Kn : ℝ) := by
      have : ((((c * k : ℤ) + 3) * ((partN G Kn).card : ℤ) -
          ((c * r : ℤ) + 3) * ((partP G Kn).card : ℤ) +
          ((c * r : ℤ) + 1) * (mN : ℤ) - ((c * k : ℤ) - 2) * (Smax : ℤ) : ℤ) : ℝ) ≤
          ((eNP G Kn : ℤ) : ℝ) := by exact_mod_cast hE2_int
      dsimp [K, R', m]; push_cast at this ⊢; exact this
    have hdiv : (K + 3) * x - (R' + 3) * z + ((R' + 1) - (K - 2) * s) ≤ (eNP G Kn : ℝ) / m := by
      have := div_le_div_of_nonneg_right hr hm_pos.le
      have hl : ((K + 3) * ((partN G Kn).card : ℝ) - (R' + 3) * ((partP G Kn).card : ℝ) +
          (R' + 1) * m - (K - 2) * (Smax : ℝ)) / m =
          (K + 3) * x - (R' + 3) * z + ((R' + 1) - (K - 2) * s) := by
        dsimp [x, z, s, Kn]; field_simp [hm_ne]; ring
      linarith only [this, hl]
    exact br_mono_real hL (le_trans hLE hdiv) hz_nn hEterm_nn hBR_r
  · intro L hL hLE
    have hr : K * ((partN G Kn).card : ℝ) - R' * ((partP G Kn).card : ℝ) +
        (R' + 1) * m - (K + 1) * (Smax : ℝ) ≤ (eNP G Kn : ℝ) := by
      have : (((c * k : ℤ) * ((partN G Kn).card : ℤ) -
          (c * r : ℤ) * ((partP G Kn).card : ℤ) +
          ((c * r : ℤ) + 1) * (mN : ℤ) - ((c * k : ℤ) + 1) * (Smax : ℤ) : ℤ) : ℝ) ≤
          ((eNP G Kn : ℤ) : ℝ) := by exact_mod_cast hE3_int
      dsimp [K, R', m]; push_cast at this ⊢; exact this
    have hdiv : K * x - R' * z + ((R' + 1) - (K + 1) * s) ≤ (eNP G Kn : ℝ) / m := by
      have := div_le_div_of_nonneg_right hr hm_pos.le
      have hl : (K * ((partN G Kn).card : ℝ) - R' * ((partP G Kn).card : ℝ) +
          (R' + 1) * m - (K + 1) * (Smax : ℝ)) / m =
          K * x - R' * z + ((R' + 1) - (K + 1) * s) := by
        dsimp [x, z, s, Kn]; field_simp [hm_ne]; ring
      linarith only [this, hl]
    exact br_mono_real hL (le_trans hLE hdiv) hz_nn hEterm_nn hBR_r

/-- Pure integer core of Lemma 2.1(4): `K * G0(S) >= 2 * m` in all three subcases
(a) `c*r^2+r < k`, (b1) `r = 1, k = c+1`, and (b2) `r >= 2, k = c*r^2+r`. -/
private lemma kG0_ge_two_m (c k r mN : ℕ) (S : ℤ)
    (hc_odd : Odd c) (hc3 : 3 ≤ c) (hk_even : Even k) (hk2 : 2 ≤ k)
    (hr1 : 1 ≤ r) (hkr : c * r ^ 2 + r ≤ k)
    (hm_int : (mN : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ))
    (hkS : (k : ℤ) * S ≤ (r : ℤ) * (mN : ℤ))
    (hpar : Even ((mN : ℤ) * ((c * k : ℤ) + 1) - S)) :
    2 * (mN : ℤ) ≤
      (c * k : ℤ) * (((c * r : ℤ) + 1) * (mN : ℤ) - ((c * k : ℤ) + (c * r : ℤ) + 1) * S) := by
  let G0 : ℤ := ((c * r : ℤ) + 1) * (mN : ℤ) - ((c * k : ℤ) + (c * r : ℤ) + 1) * S
  have hkG0 : (k : ℤ) * G0 =
      ((k : ℤ) - ((c : ℤ) * (r : ℤ) ^ 2 + (r : ℤ))) * (mN : ℤ) +
      ((c * k : ℤ) + (c * r : ℤ) + 1) * ((r : ℤ) * (mN : ℤ) - (k : ℤ) * S) := by
    dsimp [G0]; ring
  have hslack_nn : 0 ≤ (r : ℤ) * (mN : ℤ) - (k : ℤ) * S := by linarith only [hkS]
  by_cases hlt : c * r ^ 2 + r < k
  · have hgap2 : 2 ≤ k - (c * r ^ 2 + r) := by
      have hrr_even : Even (r * (r + 1)) := by
        rcases Nat.even_or_odd r with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact ⟨j * (r + 1), by rw [hj]; ring⟩
        · exact ⟨r * (j + 1), by rw [hj]; ring⟩
      obtain ⟨a, ha⟩ := hk_even
      obtain ⟨b, hb⟩ := hrr_even
      obtain ⟨u, hu⟩ := hc_odd
      have hcr_even : Even (c * r ^ 2 + r) := by
        have : r ^ 2 + r = r * (r + 1) := by ring
        have hmod : c * r ^ 2 + r = (2 * u) * r ^ 2 + (r ^ 2 + r) := by rw [hu]; ring
        rw [hmod, this, hb]
        exact ⟨u * r ^ 2 + b, by ring⟩
      obtain ⟨v, hv⟩ := hcr_even
      omega
    have hgap_z : (2 : ℤ) ≤ (k : ℤ) - ((c : ℤ) * (r : ℤ) ^ 2 + (r : ℤ)) := by
      have hle : c * r ^ 2 + r ≤ k := by omega
      have hz : ((2 : ℕ) : ℤ) ≤ ((k - (c * r ^ 2 + r) : ℕ) : ℤ) := by exact_mod_cast hgap2
      rw [Nat.cast_sub hle] at hz; push_cast at hz; exact hz
    have h1 : 2 * (mN : ℤ) ≤ (k : ℤ) * G0 := by
      have hposG : (0 : ℤ) ≤ (c * k : ℤ) + (c * r : ℤ) + 1 := by positivity
      have h1a := mul_le_mul_of_nonneg_right hgap_z (show (0 : ℤ) ≤ (mN : ℤ) by positivity)
      have h1b := mul_le_mul_of_nonneg_left hslack_nn hposG
      linarith only [hkG0, h1a, h1b]
    have hc1 : (1 : ℤ) ≤ (c : ℤ) := by omega
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ (c : ℤ) by omega)
    have hm_le_cm := mul_le_mul_of_nonneg_right hc1 (show (0 : ℤ) ≤ 2 * (mN : ℤ) by positivity)
    have hrw : (c : ℤ) * ((k : ℤ) * G0) = (c * k : ℤ) * G0 := by ring
    linarith only [hmul, hm_le_cm, hrw]
  · have heq_k : k = c * r ^ 2 + r := by omega
    have hk_int : (k : ℤ) = (c : ℤ) * (r : ℤ) ^ 2 + (r : ℤ) := by exact_mod_cast heq_k
    have hgap0 : (k : ℤ) - ((c : ℤ) * (r : ℤ) ^ 2 + (r : ℤ)) = 0 := by linarith only [hk_int]
    rw [hgap0, zero_mul, zero_add] at hkG0
    by_cases hr_eq1 : r = 1
    · subst hr_eq1
      have hk_c1 : k = c + 1 := by simpa using heq_k
      have hm_eq_z : (mN : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) := by simpa using hm_int
      have hS_le_ck1 : S ≤ (c * k : ℤ) + 1 := by
        have hkpos : (0 : ℤ) < (k : ℤ) := by omega
        have hle : (k : ℤ) * S ≤ (k : ℤ) * ((c * k : ℤ) + 1) := by
          have : (1 : ℤ) * (mN : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) := by linarith only [hm_eq_z]
          exact le_trans hkS this.le
        exact le_of_mul_le_mul_left hle hkpos
      have hmQ_even : Even ((mN : ℤ) * ((c * k : ℤ) + 1)) := by
        obtain ⟨j, hj⟩ := hk_even
        have hm_even : Even (mN : ℤ) := by
          rw [hm_eq_z, hj]
          exact ⟨(j : ℤ) * ((c : ℤ) * ((j : ℤ) + (j : ℤ)) + 1), by push_cast; ring⟩
        obtain ⟨w, hw⟩ := hm_even
        exact ⟨w * ((c * k : ℤ) + 1), by rw [hw]; ring⟩
      have hS_even : Even S := by
        obtain ⟨u, hu⟩ := hmQ_even
        obtain ⟨v, hv⟩ := hpar
        exact ⟨u - v, by linarith only [hu, hv]⟩
      have hS_le_ck : S ≤ (c * k : ℤ) := by
        by_contra hgt; push Not at hgt
        have heqS : S = (c * k : ℤ) + 1 := by linarith only [hS_le_ck1, hgt]
        obtain ⟨u, hu⟩ := hS_even
        obtain ⟨j, hj⟩ := hk_even
        have hjz : (k : ℤ) = (j : ℤ) + (j : ℤ) := by exact_mod_cast hj
        rw [hjz] at heqS
        have hbad : u + u = (c : ℤ) * ((j : ℤ) + (j : ℤ)) + 1 := by linarith only [hu, heqS]
        have hdvd2 : (2 : ℤ) ∣ 1 := ⟨u - (c : ℤ) * (j : ℤ), by linarith only [hbad]⟩
        omega
      have hslack : (k : ℤ) ≤ (1 : ℤ) * (mN : ℤ) - (k : ℤ) * S := by
        have hmul := mul_le_mul_of_nonneg_left hS_le_ck (show (0 : ℤ) ≤ (k : ℤ) by omega)
        linarith only [hm_eq_z, hmul]
      have hG0_ge : (c * k : ℤ) + (c : ℤ) + 1 ≤ G0 := by
        have hkpos : (0 : ℤ) < (k : ℤ) := by omega
        have h1 : (k : ℤ) * ((c * k : ℤ) + (c : ℤ) + 1) ≤ (k : ℤ) * G0 := by
          have hmul := mul_le_mul_of_nonneg_left hslack
            (show (0 : ℤ) ≤ (c * k : ℤ) + (c : ℤ) + 1 by positivity)
          have hrew : ((c * k : ℤ) + (c : ℤ) + 1) * ((1 : ℤ) * (mN : ℤ) - (k : ℤ) * S) =
              (k : ℤ) * G0 := by
            rw [hkG0]; push_cast; ring
          linarith only [hmul, hrew]
        exact le_of_mul_le_mul_left h1 hkpos
      have hG0_k2 : (k : ℤ) ^ 2 ≤ G0 := by
        have : (c * k : ℤ) + (c : ℤ) + 1 = (k : ℤ) ^ 2 := by
          rw [hk_c1]; push_cast; ring
        linarith only [hG0_ge, this]
      have hmul := mul_le_mul_of_nonneg_left hG0_k2 (show (0 : ℤ) ≤ (c * k : ℤ) by positivity)
      have hfinal : 2 * (mN : ℤ) ≤ (c * k : ℤ) * (k : ℤ) ^ 2 := by
        rw [hm_eq_z]
        have hc3z : (3 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc3
        have hk4z : (4 : ℤ) ≤ (k : ℤ) := by omega
        nlinarith [hc3z, hk4z]
      exact le_trans hfinal hmul
    · have hr2 : 2 ≤ r := by omega
      have hrm_eq : (r : ℤ) * (mN : ℤ) =
          (k : ℤ) * ((r : ℤ) * (c * k : ℤ) + (r : ℤ) - 1) +
          ((k : ℤ) - (r : ℤ) ^ 2 + (r : ℤ)) := by
        rw [hm_int]; ring
      have hrem_lt_k : (k : ℤ) - (r : ℤ) ^ 2 + (r : ℤ) < (k : ℤ) := by
        have hr2z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
        nlinarith [hr2z]
      have hS_le : S ≤ (r : ℤ) * (c * k : ℤ) + (r : ℤ) - 1 := by
        have hkpos : (0 : ℤ) < (k : ℤ) := by omega
        by_contra hgt; push Not at hgt
        have hge : (r : ℤ) * (c * k : ℤ) + (r : ℤ) ≤ S := by linarith only [hgt]
        have hmul := mul_le_mul_of_nonneg_left hge hkpos.le
        linarith only [hkS, hrm_eq, hrem_lt_k, hmul]
      have hslack : (k : ℤ) - (r : ℤ) ^ 2 + (r : ℤ) ≤ (r : ℤ) * (mN : ℤ) - (k : ℤ) * S := by
        have hmul := mul_le_mul_of_nonneg_left hS_le (show (0 : ℤ) ≤ (k : ℤ) by omega)
        linarith only [hrm_eq, hmul]
      have hfac : 2 * (k : ℤ) ≤ (c : ℤ) * ((k : ℤ) - (r : ℤ) ^ 2 + (r : ℤ)) := by
        have hc3z : (3 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc3
        have hr2z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
        nlinarith [hk_int, hc3z, hr2z]
      have hcoeff_m : (mN : ℤ) ≤ (k : ℤ) * ((c * k : ℤ) + (c * r : ℤ) + 1) := by
        have hcr_pos : (1 : ℤ) ≤ (c * r : ℤ) := by nlinarith [hc3, hr1]
        have hr_pos : (1 : ℤ) ≤ (r : ℤ) := by omega
        have h1 : (c * k : ℤ) + 1 ≤ (c * k : ℤ) + (c * r : ℤ) + 1 := by linarith only [hcr_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ (k : ℤ) by omega)
        linarith only [hm_int, h2, hr_pos]
      have hkpos : (0 : ℤ) < (k : ℤ) := by omega
      have h1 : (k : ℤ) * (2 * (mN : ℤ)) ≤ (k : ℤ) * ((c * k : ℤ) * G0) := by
        calc (k : ℤ) * (2 * (mN : ℤ))
            = (2 * (k : ℤ)) * (mN : ℤ) := by ring
          _ ≤ (2 * (k : ℤ)) * ((k : ℤ) * ((c * k : ℤ) + (c * r : ℤ) + 1)) :=
              mul_le_mul_of_nonneg_left hcoeff_m (by positivity)
          _ ≤ ((c : ℤ) * ((k : ℤ) - (r : ℤ) ^ 2 + (r : ℤ))) *
                ((k : ℤ) * ((c * k : ℤ) + (c * r : ℤ) + 1)) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ ≤ ((c : ℤ) * ((r : ℤ) * (mN : ℤ) - (k : ℤ) * S)) *
                ((k : ℤ) * ((c * k : ℤ) + (c * r : ℤ) + 1)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hslack (by omega)) (by positivity)
          _ = (k : ℤ) * ((c : ℤ) * (((c * k : ℤ) + (c * r : ℤ) + 1) *
                ((r : ℤ) * (mN : ℤ) - (k : ℤ) * S))) := by ring
          _ = (k : ℤ) * ((c : ℤ) * ((k : ℤ) * G0)) := by rw [← hkG0]
          _ = (k : ℤ) * ((c * k : ℤ) * G0) := by ring
      exact le_of_mul_le_mul_left h1 hkpos

private lemma cast_br_real {c : ℕ} {E np nm : ℤ}
    (h : E ^ 2 ≤ np * (E + (c : ℤ) * nm * (nm - 1))) :
    (E : ℝ) ^ 2 ≤ (np : ℝ) * ((E : ℝ) + (c : ℝ) * (nm : ℝ) * ((nm : ℝ) - 1)) := by
  have h0 := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h0
  exact h0

private lemma cast_br_nat_real {c np nm : ℕ} {E : ℤ}
    (h : E ^ 2 ≤ (np : ℤ) * (E + (c : ℤ) * (nm : ℤ) * ((nm : ℤ) - 1))) :
    (E : ℝ) ^ 2 ≤ (np : ℝ) * ((E : ℝ) + (c : ℝ) * (nm : ℝ) * ((nm : ℝ) - 1)) := by
  simpa using cast_br_real h

private lemma br_div_sq {c : ℕ} {m E np nm : ℝ} (hm : 0 < m) (hnp : 0 ≤ np) (hnm : 0 ≤ nm)
    (hbr : E ^ 2 ≤ np * (E + (c : ℝ) * nm * (nm - 1))) :
    (E / m) ^ 2 ≤ (np / m) * (E / m + (c : ℝ) * m * (nm / m) ^ 2) := by
  have hcn : (0 : ℝ) ≤ (c : ℝ) * nm := mul_nonneg (Nat.cast_nonneg c) hnm
  have h1 : E ^ 2 ≤ np * (E + (c : ℝ) * nm ^ 2) :=
    le_trans hbr (mul_le_mul_of_nonneg_left (by nlinarith only [hcn]) hnp)
  have hdiv := div_le_div_of_nonneg_right h1 (sq_nonneg m)
  have hm_ne : m ≠ 0 := hm.ne'
  have hl : (E / m) ^ 2 = E ^ 2 / m ^ 2 := div_pow E m 2
  have hr : np * (E + (c : ℝ) * nm ^ 2) / m ^ 2 =
      (np / m) * (E / m + (c : ℝ) * m * (nm / m) ^ 2) := by
    field_simp [hm_ne]
  rw [hl, ← hr]; exact hdiv

private lemma large_int_setup_k2t (c k r : ℕ)
    (hc_odd : Odd c) (hc3 : 3 ≤ c) (hk_even : Even k) (hk2 : 2 ≤ k)
    (hr1 : 1 ≤ r) (hkr : c * r ^ 2 + r ≤ k) (hck : 64 ≤ c * k)
    (G : SimpleGraph (Fin (c * k ^ 2 + k + 1 - r))) [DecidableRel G.Adj]
    (hFree : K2tFree c G)
    (hkS : (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * ((c * k ^ 2 + k + 1 - r : ℕ) : ℤ))
    (hpar : Even (((c * k ^ 2 + k + 1 - r : ℕ) : ℤ) * ((c * k : ℤ) + 1) - totS G (c * k))) :
    let mN : ℕ := c * k ^ 2 + k + 1 - r
    let Kn : ℕ := c * k
    ((partP G Kn).card : ℤ) + ((partN G Kn).card : ℤ) ≤ (mN : ℤ) ∧
    (c * k : ℤ) * ((c * k : ℤ) - 1) * ((partP G Kn).card : ℤ) ≤
      ((c * k : ℤ) - 1) * (c * r : ℤ) * (mN : ℤ) +
      (c * k : ℤ) * ((c * k : ℤ) + 1 - (c * r : ℤ)) * ((partN G Kn).card : ℤ) ∧
    2 * (mN : ℤ) ≤ (c * k : ℤ) * (((c * r : ℤ) + 2) * ((partN G Kn).card : ℤ)) ∧
    (c * k : ℤ) * ((partN G Kn).card : ℤ) -
      ((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) + (mN : ℤ) ≤ eNP G Kn ∧
    (eNP G Kn) ^ 2 ≤ ((partP G Kn).card : ℤ) *
      (eNP G Kn + (c : ℤ) * ((partN G Kn).card : ℤ) * (((partN G Kn).card : ℤ) - 1)) := by
  intro mN Kn
  have hle_m : r ≤ c * k ^ 2 + k + 1 := by nlinarith
  have hm_int : (mN : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ) := by
    dsimp [mN]; rw [Int.ofNat_sub hle_m]; push_cast; ring
  have hm1 : 1 ≤ mN := by
    have hrk : r ≤ k := by nlinarith [hkr]
    dsimp [mN]; omega
  have hr_lt_k : r < k := by nlinarith
  have hS1 := s1_bound_S G Kn
  have hS11 := eNP_ge_s11_k2t c G hFree k r (by omega) hm_int hm1
  have hEdeg := eNP_le_deg_k2t G Kn
  have hI2 := master_I2_even_k2t c G hFree k r hc_odd hk_even hm_int hm1
  have hElo := eLo_even_k2t c G hFree k r hc_odd hk_even hm_int hm1
  have hBR := br_PN_k2t c G hFree Kn
  have hcards := card_parts_eq G Kn
  have hsp := sPlus_eq G Kn
  have hdef : defP G Kn = sPlus G Kn - ((partP G Kn).card : ℤ) := rfl
  have hp_nn := defP_nonneg G Kn
  have ht_nn := totT_nonneg G Kn
  have hKS : (c * k : ℤ) * totS G Kn ≤ (c * r : ℤ) * (mN : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_left hkS (show (0 : ℤ) ≤ (c : ℤ) by omega)
    dsimp [mN] at hmul ⊢; linarith only [hmul]
  have htp_int : ((c * k : ℤ) - 1) * (totT G Kn - defP G Kn) ≤
      ((c * k : ℤ) + 1 - (c * r : ℤ)) * ((partN G Kn).card : ℤ) := by
    have hKeq : (Kn : ℤ) = (c * k : ℤ) := by simp [Kn]
    rw [hKeq] at hEdeg; linarith only [hS11, hEdeg]
  have hck64z : (64 : ℤ) ≤ (c * k : ℤ) := by exact_mod_cast hck
  have hZ_int : (c * k : ℤ) * ((c * k : ℤ) - 1) * ((partP G Kn).card : ℤ) ≤
      ((c * k : ℤ) - 1) * (c * r : ℤ) * (mN : ℤ) +
      (c * k : ℤ) * ((c * k : ℤ) + 1 - (c * r : ℤ)) * ((partN G Kn).card : ℤ) := by
    have hnp_eq : ((partP G Kn).card : ℤ) = totS G Kn + (totT G Kn - defP G Kn) := by
      linarith only [hsp, hdef]
    have h1 := mul_le_mul_of_nonneg_left hKS (show (0 : ℤ) ≤ (c * k : ℤ) - 1 by linarith only [hck64z])
    have h2 := mul_le_mul_of_nonneg_left htp_int (show (0 : ℤ) ≤ (c * k : ℤ) by linarith only [hck64z])
    rw [hnp_eq]; linarith only [h1, h2]
  have hG0_le : ((c * r : ℤ) + 1) * (mN : ℤ) -
      ((c * k : ℤ) + (c * r : ℤ) + 1) * totS G Kn ≤
      ((c * r : ℤ) + 2) * ((partN G Kn).card : ℤ) := by
    have hcr2 : (2 : ℤ) ≤ (c * r : ℤ) := by
      have : 2 ≤ c * r := by nlinarith
      exact_mod_cast this
    have hρ_le1 : ((c * k : ℤ) + 1 - (c * r : ℤ)) ≤ (c * k : ℤ) - 1 := by linarith only [hcr2]
    have htp_le_nm : totT G Kn - defP G Kn ≤ ((partN G Kn).card : ℤ) := by
      have h1 := le_trans htp_int (mul_le_mul_of_nonneg_right hρ_le1 (Int.natCast_nonneg _))
      exact le_of_mul_le_mul_left h1 (by linarith only [hck64z])
    have hnp_le : ((partP G Kn).card : ℤ) ≤ totS G Kn + ((partN G Kn).card : ℤ) := by
      linarith only [hsp, hdef, htp_le_nm]
    have hmul_np := mul_le_mul_of_nonneg_left hnp_le (show (0 : ℤ) ≤ (c * r : ℤ) + 1 by linarith only [hcr2])
    linarith only [hS1, hI2, hp_nn, hmul_np]
  have hKG0 := kG0_ge_two_m c k r mN (totS G Kn) hc_odd hc3 hk_even hk2 hr1 hkr hm_int hkS hpar
  have hx_lb_int : 2 * (mN : ℤ) ≤ (c * k : ℤ) * (((c * r : ℤ) + 2) * ((partN G Kn).card : ℤ)) :=
    le_trans hKG0 (mul_le_mul_of_nonneg_left hG0_le (by linarith only [hck64z]))
  have hElo_int : (c * k : ℤ) * ((partN G Kn).card : ℤ) -
      ((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) + (mN : ℤ) ≤ eNP G Kn := by
    linarith only [hElo, hS1, hKS, ht_nn, hp_nn]
  have hsum_le : ((partP G Kn).card : ℤ) + ((partN G Kn).card : ℤ) ≤ (mN : ℤ) := by
    linarith only [hcards, Int.natCast_nonneg (partZ G Kn).card]
  exact ⟨hsum_le, hZ_int, hx_lb_int, hElo_int, hBR⟩

/-- Universal normalized real setup for `c * k >= 64`, inclusive `c * r^2 + r <= k`,
odd `c >= 3`, even `k >= 2`, `r >= 1`. Establishes `(R' + 2) * K * x >= 2` in all three
subcases (a) `c*r^2+r < k`, (b1) `r = 1, k = c+1`, (b2) `r >= 2, k = c*r^2+r`. -/
lemma large_real_setup_k2t (c k r : ℕ)
    (hc_odd : Odd c) (hc3 : 3 ≤ c) (hk_even : Even k) (hk2 : 2 ≤ k)
    (hr1 : 1 ≤ r) (hkr : c * r ^ 2 + r ≤ k) (hck : 64 ≤ c * k)
    (G : SimpleGraph (Fin (c * k ^ 2 + k + 1 - r))) [DecidableRel G.Adj]
    (hFree : K2tFree c G)
    (hkS : (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * ((c * k ^ 2 + k + 1 - r : ℕ) : ℤ))
    (hpar : Even (((c * k ^ 2 + k + 1 - r : ℕ) : ℤ) * ((c * k : ℤ) + 1) - totS G (c * k))) :
    let K : ℝ := (c * k : ℕ)
    let R' : ℝ := (c * r : ℕ)
    let m : ℝ := ((c * k ^ 2 + k + 1 - r : ℕ) : ℝ)
    let x : ℝ := ((partN G (c * k)).card : ℝ) / m
    let z : ℝ := ((partP G (c * k)).card : ℝ) / m
    let ρ : ℝ := (K + 1 - R') / (K - 1)
    0 < m ∧ 0 < x ∧ 0 < z ∧ x + z ≤ 1 ∧
    z ≤ R' / K + ρ * x ∧
    2 ≤ (R' + 2) * K * x ∧
    (∀ L : ℝ, 0 < L → L ≤ K * x - (R' + 1) * z + 1 →
      L ^ 2 ≤ z * (L + (c : ℝ) * m * x ^ 2)) := by
  intro K R' m x z ρ
  obtain ⟨hsum_le, hZ_int, hx_lb_int, hElo_int, hBR⟩ :=
    large_int_setup_k2t c k r hc_odd hc3 hk_even hk2 hr1 hkr hck G hFree hkS hpar
  let mN : ℕ := c * k ^ 2 + k + 1 - r
  let Kn : ℕ := c * k
  have hm1 : 1 ≤ mN := by
    have hrk : r ≤ k := by nlinarith [hkr]
    dsimp [mN]; omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (show 0 < mN by omega)
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hK64 : (64 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hck
  have hK_pos : (0 : ℝ) < K := by linarith only [hK64]
  have hK_sub1_pos : (0 : ℝ) < K - 1 := by linarith only [hK64]
  have hZ_r : z ≤ R' / K + ρ * x := by
    have hr : K * (K - 1) * ((partP G Kn).card : ℝ) ≤
        (K - 1) * R' * m + K * (K + 1 - R') * ((partN G Kn).card : ℝ) := by
      have h0 := (Int.cast_le (R := ℝ)).mpr hZ_int
      dsimp [K, R', m]; push_cast at h0 ⊢; exact h0
    dsimp [x, z, ρ]; field_simp [hK_pos.ne', hK_sub1_pos.ne', hm_ne]; linarith only [hr]
  have hx_lb : 2 ≤ (R' + 2) * K * x := by
    have hr : 2 * m ≤ (R' + 2) * K * ((partN G Kn).card : ℝ) := by
      have h0 := (Int.cast_le (R := ℝ)).mpr hx_lb_int
      dsimp [K, R', m]; push_cast at h0 ⊢; linarith only [h0]
    have hdiv := div_le_div_of_nonneg_right hr hm_pos.le
    have hl : 2 * m / m = 2 := by field_simp [hm_ne]
    have hr' : (R' + 2) * K * ((partN G Kn).card : ℝ) / m = (R' + 2) * K * x := by
      dsimp [x, Kn]; ring
    linarith only [hdiv, hl, hr']
  have hx_pos : 0 < x := by
    have hcoeff : 0 < (R' + 2) * K := mul_pos (by linarith only [Nat.cast_nonneg (α := ℝ) (c * r)]) hK_pos
    by_contra hle; push Not at hle
    linarith only [mul_nonpos_of_nonneg_of_nonpos hcoeff.le hle, hx_lb]
  have hElo_r : K * x - (R' + 1) * z + 1 ≤ (eNP G Kn : ℝ) / m := by
    have hr : K * ((partN G Kn).card : ℝ) - (R' + 1) * ((partP G Kn).card : ℝ) + m ≤
        (eNP G Kn : ℝ) := by
      have h0 := (Int.cast_le (R := ℝ)).mpr hElo_int
      dsimp [K, R', m]; push_cast at h0 ⊢; exact h0
    have hdiv := div_le_div_of_nonneg_right hr hm_pos.le
    have hl : (K * ((partN G Kn).card : ℝ) - (R' + 1) * ((partP G Kn).card : ℝ) + m) / m =
        K * x - (R' + 1) * z + 1 := by
      dsimp [x, z, Kn]; field_simp [hm_ne]
    linarith only [hdiv, hl]
  have hz_nn : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hm_pos.le
  have hBR_r : ((eNP G Kn : ℝ) / m) ^ 2 ≤ z * ((eNP G Kn : ℝ) / m + (c : ℝ) * m * x ^ 2) :=
    br_div_sq hm_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (cast_br_nat_real hBR)
  have hz_pos : 0 < z := by
    by_contra h0
    have hz0 : z = 0 := le_antisymm (not_lt.mp h0) hz_nn
    rw [hz0, zero_mul] at hBR_r
    have hE0 : (eNP G Kn : ℝ) / m = 0 := sq_eq_zero_iff.mp (le_antisymm hBR_r (sq_nonneg _))
    rw [hz0, hE0] at hElo_r
    linarith only [mul_pos hK_pos hx_pos, hElo_r]
  have hxz : x + z ≤ 1 := by
    have hle : ((partP G Kn).card : ℝ) + ((partN G Kn).card : ℝ) ≤ m := by
      have h0 := (Int.cast_le (R := ℝ)).mpr hsum_le
      dsimp [m]; push_cast at h0 ⊢; exact h0
    have hdiv := div_le_div_of_nonneg_right hle hm_pos.le
    have hr : m / m = 1 := div_self hm_ne
    have hl : (((partP G Kn).card : ℝ) + ((partN G Kn).card : ℝ)) / m = x + z := by
      dsimp [x, z, Kn]; ring
    linarith only [hdiv, hr, hl]
  have hcm_nn : 0 ≤ (c : ℝ) * m * x ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg c) hm_pos.le) (sq_nonneg x)
  exact ⟨hm_pos, hx_pos, hz_pos, hxz, hZ_r, hx_lb,
    fun L hL hLE => br_mono_real hL (le_trans hLE hElo_r) hz_nn hcm_nn hBR_r⟩

end DeficitCore

end Erdos558Proof
