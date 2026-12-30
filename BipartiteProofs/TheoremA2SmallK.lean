module

public import BipartiteProofs.TheoremA2Core
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem A2 Small Cases (`c * k < 64`, Odd `c >= 3`, Even `k >= 2`, `c * r^2 + r <= k`)

Pure integer interval-cover certificates spanning ALL `nm in {0, 1, ..., m}` for all
14 small `(c, k, r)` pairs with `c * k < 64` and `r >= 1`, including `(c=3, k=4, r=1, m=52)`.
Every leaf is verified by the Lean kernel via `decide` on a pure `Int` soundness checker
(plain kernel decision procedure, zero floating point, zero tuple enumeration over `(S, t, p)`).
Generated deterministically by `lean/gen_small_certs.py`.
-/

namespace Erdos558Proof

private def checkLeaf (c k r m Smax lo hi : ℕ) : Bool :=
  let K : ℤ := (c * k : ℕ)
  let R : ℤ := (c * r : ℕ)
  let npA : ℕ := Smax + ((c * k + 1 - c * r) * hi) / (c * k - 1)
  let npB : ℕ := m - lo
  let np : ℤ := (min npA npB : ℕ)
  let t1 : ℤ := (R + 1) * (m : ℤ) - K * (Smax : ℤ)
  let t2 : ℤ := (R + 1) * (m : ℤ) - (K - 2) * (Smax : ℤ)
  let t3 : ℤ := (R + 1) * (m : ℤ) - (K + 1) * (Smax : ℤ)
  if (R + 1) * np + (hi : ℤ) < t1 then true
  else
    let eHi : ℤ := (c : ℤ) * (hi : ℤ) * ((hi : ℤ) - 1)
    let L1 : ℤ := (K + 1) * (lo : ℤ) - (R + 1) * np + t1
    let L2 : ℤ := (K + 3) * (lo : ℤ) - (R + 3) * np + t2
    let L3 : ℤ := K * (lo : ℤ) - R * np + t3
    (decide (0 < L1 ∧ np * (L1 + eHi) < L1 * L1)) ||
    (decide (0 < L2 ∧ np * (L2 + eHi) < L2 * L2)) ||
    (decide (0 < L3 ∧ np * (L3 + eHi) < L3 * L3))

private def checkCover (c k r m Smax : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | cur, [] => decide (cur = m + 1)
  | cur, (lo, hi) :: rest =>
      decide (lo = cur ∧ lo ≤ hi) &&
      checkLeaf c k r m Smax lo hi &&
      checkCover c k r m Smax (hi + 1) rest

private lemma leaf_sound {c k r m Smax lo hi nm np : ℕ} {E : ℤ}
    (_hK6 : 6 ≤ c * k) (_hcr_le : c * r ≤ c * k)
    (hlo : lo ≤ nm) (hhi : nm ≤ hi)
    (hsum : nm + np ≤ m)
    (hZ : (c * k - 1) * np ≤ (c * k - 1) * Smax + (c * k + 1 - c * r) * nm)
    (hRZ : ((c * r : ℤ) + 1) * (m : ℤ) - (c * k : ℤ) * (Smax : ℤ) ≤
      ((c * r : ℤ) + 1) * (np : ℤ) + (nm : ℤ))
    (hBR1 : (c * k : ℤ) * (nm : ℤ) + (nm : ℤ) - ((c * r : ℤ) + 1) * (np : ℤ) +
      (((c * r : ℤ) + 1) * (m : ℤ) - (c * k : ℤ) * (Smax : ℤ)) ≤ E)
    (hBR2 : ((c * k : ℤ) + 3) * (nm : ℤ) - ((c * r : ℤ) + 3) * (np : ℤ) +
      (((c * r : ℤ) + 1) * (m : ℤ) - ((c * k : ℤ) - 2) * (Smax : ℤ)) ≤ E)
    (hBR3 : (c * k : ℤ) * (nm : ℤ) - (c * r : ℤ) * (np : ℤ) +
      (((c * r : ℤ) + 1) * (m : ℤ) - ((c * k : ℤ) + 1) * (Smax : ℤ)) ≤ E)
    (hBR : E ^ 2 ≤ (np : ℤ) * (E + (c : ℤ) * (nm : ℤ) * ((nm : ℤ) - 1)))
    (hok : checkLeaf c k r m Smax lo hi = true) : False := by
  let K : ℤ := (c * k : ℕ)
  let R : ℤ := (c * r : ℕ)
  let npA : ℕ := Smax + ((c * k + 1 - c * r) * hi) / (c * k - 1)
  let npB : ℕ := m - lo
  let npHi : ℤ := (min npA npB : ℕ)
  have hnp_le_A : np ≤ npA := by
    have hden : 0 < c * k - 1 := by omega
    have hmul : (c * k - 1) * np ≤ (c * k - 1) * Smax + (c * k + 1 - c * r) * hi :=
      le_trans hZ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hhi) _)
    have h1 : (np - Smax) * (c * k - 1) ≤ (c * k + 1 - c * r) * hi := by
      have hd := Nat.mul_sub_left_distrib (c * k - 1) np Smax
      rw [mul_comm]; omega
    have h2 : np - Smax ≤ ((c * k + 1 - c * r) * hi) / (c * k - 1) :=
      (Nat.le_div_iff_mul_le hden).mpr h1
    dsimp [npA]; omega
  have hnp_le_B : np ≤ npB := by dsimp [npB]; omega
  have hnp_le : (np : ℤ) ≤ npHi := by
    dsimp [npHi]; exact_mod_cast (le_min hnp_le_A hnp_le_B)
  have he_le : (c : ℤ) * (nm : ℤ) * ((nm : ℤ) - 1) ≤ (c : ℤ) * (hi : ℤ) * ((hi : ℤ) - 1) := by
    have hnat : nm * (nm - 1) ≤ hi * (hi - 1) := Nat.mul_le_mul hhi (Nat.sub_le_sub_right hhi 1)
    have hcast : ∀ a : ℕ, (a : ℤ) * ((a : ℤ) - 1) = ((a * (a - 1) : ℕ) : ℤ) := fun a => by
      cases a with
      | zero => simp
      | succ d => simp [Nat.cast_mul]
    rw [mul_assoc, mul_assoc, hcast nm, hcast hi]
    have hcz : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
    have hz : ((nm * (nm - 1) : ℕ) : ℤ) ≤ ((hi * (hi - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_left hz hcz
  have he_nn : (0 : ℤ) ≤ (c : ℤ) * (nm : ℤ) * ((nm : ℤ) - 1) := by
    have hcz : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
    cases nm with
    | zero => simp
    | succ d =>
        have : ((d + 1 : ℕ) : ℤ) * (((d + 1 : ℕ) : ℤ) - 1) = ((d + 1 : ℕ) : ℤ) * (d : ℤ) := by
          push_cast; ring
        rw [mul_assoc, this]
        exact mul_nonneg hcz (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hbr_kill : ∀ L : ℤ, 0 < L → L ≤ E →
      npHi * (L + (c : ℤ) * (hi : ℤ) * ((hi : ℤ) - 1)) < L * L → False := by
    intro L hL hLE hlt
    have hnp_nn : (0 : ℤ) ≤ (np : ℤ) := Int.natCast_nonneg np
    have hnpHi_nn : (0 : ℤ) ≤ npHi := le_trans hnp_nn hnp_le
    have hsub : L * L ≤ (np : ℤ) * (L + (c : ℤ) * (nm : ℤ) * ((nm : ℤ) - 1)) := by
      by_contra hgt; push Not at hgt
      have hnpL : (np : ℤ) * L < L * L := by
        nlinarith only [hgt, hnp_nn, he_nn]
      have hnp_lt_L : (np : ℤ) < L := by nlinarith only [hnpL, hL]
      have hinc : 0 ≤ (E - L) * (E + L - (np : ℤ)) :=
        mul_nonneg (by linarith only [hLE]) (by linarith only [hLE, hnp_lt_L, hL])
      have hEsq : E ^ 2 = E * E := sq E
      nlinarith only [hBR, hgt, hinc, hEsq]
    have hstep1 : (np : ℤ) * (L + (c : ℤ) * (nm : ℤ) * ((nm : ℤ) - 1)) ≤
        npHi * (L + (c : ℤ) * (nm : ℤ) * ((nm : ℤ) - 1)) :=
      mul_le_mul_of_nonneg_right hnp_le (by linarith only [hL, he_nn])
    have hstep2 : npHi * (L + (c : ℤ) * (nm : ℤ) * ((nm : ℤ) - 1)) ≤
        npHi * (L + (c : ℤ) * (hi : ℤ) * ((hi : ℤ) - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [he_le]) hnpHi_nn
    linarith only [hsub, hstep1, hstep2, hlt]
  unfold checkLeaf at hok
  dsimp only at hok
  change (if (R + 1) * npHi + (hi : ℤ) < (R + 1) * (m : ℤ) - K * (Smax : ℤ) then true else _) = true at hok
  by_cases hrz_lt : (R + 1) * npHi + (hi : ℤ) < (R + 1) * (m : ℤ) - K * (Smax : ℤ)
  · have h1 : (R + 1) * (np : ℤ) ≤ (R + 1) * npHi :=
      mul_le_mul_of_nonneg_left hnp_le (by dsimp [R]; positivity)
    have h2 : (nm : ℤ) ≤ (hi : ℤ) := by exact_mod_cast hhi
    have hR_eq : R = (c * r : ℤ) := by simp [R]
    have hK_eq : K = (c * k : ℤ) := by simp [K]
    rw [hR_eq] at h1 hrz_lt
    rw [hK_eq] at hrz_lt
    linarith only [hRZ, h1, h2, hrz_lt]
  · simp only [hrz_lt, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hok
    have hR_eq : R = (c * r : ℤ) := by simp [R]
    have hK_eq : K = (c * k : ℤ) := by simp [K]
    have hlo_z : (lo : ℤ) ≤ (nm : ℤ) := by exact_mod_cast hlo
    have hK_nn : (0 : ℤ) ≤ (c * k : ℤ) := by positivity
    have hR_nn : (0 : ℤ) ≤ (c * r : ℤ) := by positivity
    rcases hok with (⟨hLpos, hlt⟩ | ⟨hLpos, hlt⟩) | ⟨hLpos, hlt⟩
    · have hLE : (K + 1) * (lo : ℤ) - (R + 1) * npHi +
          ((R + 1) * (m : ℤ) - K * (Smax : ℤ)) ≤ E := by
        rw [hK_eq, hR_eq]
        have ha := mul_le_mul_of_nonneg_left hlo_z (by linarith only [hK_nn] : (0 : ℤ) ≤ (c * k : ℤ) + 1)
        have hb := mul_le_mul_of_nonneg_left hnp_le (by linarith only [hR_nn] : (0 : ℤ) ≤ (c * r : ℤ) + 1)
        linarith only [hBR1, ha, hb]
      exact hbr_kill _ hLpos hLE hlt
    · have hLE : (K + 3) * (lo : ℤ) - (R + 3) * npHi +
          ((R + 1) * (m : ℤ) - (K - 2) * (Smax : ℤ)) ≤ E := by
        rw [hK_eq, hR_eq]
        have ha := mul_le_mul_of_nonneg_left hlo_z (by linarith only [hK_nn] : (0 : ℤ) ≤ (c * k : ℤ) + 3)
        have hb := mul_le_mul_of_nonneg_left hnp_le (by linarith only [hR_nn] : (0 : ℤ) ≤ (c * r : ℤ) + 3)
        linarith only [hBR2, ha, hb]
      exact hbr_kill _ hLpos hLE hlt
    · have hLE : K * (lo : ℤ) - R * npHi +
          ((R + 1) * (m : ℤ) - (K + 1) * (Smax : ℤ)) ≤ E := by
        rw [hK_eq, hR_eq]
        have ha := mul_le_mul_of_nonneg_left hlo_z hK_nn
        have hb := mul_le_mul_of_nonneg_left hnp_le hR_nn
        linarith only [hBR3, ha, hb]
      exact hbr_kill _ hLpos hLE hlt

private lemma cover_sound {c k r m Smax nm np : ℕ} {E : ℤ}
    (hK6 : 6 ≤ c * k) (hcr_le : c * r ≤ c * k)
    (hsum : nm + np ≤ m)
    (hZ : (c * k - 1) * np ≤ (c * k - 1) * Smax + (c * k + 1 - c * r) * nm)
    (hRZ : ((c * r : ℤ) + 1) * (m : ℤ) - (c * k : ℤ) * (Smax : ℤ) ≤
      ((c * r : ℤ) + 1) * (np : ℤ) + (nm : ℤ))
    (hBR1 : (c * k : ℤ) * (nm : ℤ) + (nm : ℤ) - ((c * r : ℤ) + 1) * (np : ℤ) +
      (((c * r : ℤ) + 1) * (m : ℤ) - (c * k : ℤ) * (Smax : ℤ)) ≤ E)
    (hBR2 : ((c * k : ℤ) + 3) * (nm : ℤ) - ((c * r : ℤ) + 3) * (np : ℤ) +
      (((c * r : ℤ) + 1) * (m : ℤ) - ((c * k : ℤ) - 2) * (Smax : ℤ)) ≤ E)
    (hBR3 : (c * k : ℤ) * (nm : ℤ) - (c * r : ℤ) * (np : ℤ) +
      (((c * r : ℤ) + 1) * (m : ℤ) - ((c * k : ℤ) + 1) * (Smax : ℤ)) ≤ E)
    (hBR : E ^ 2 ≤ (np : ℤ) * (E + (c : ℤ) * (nm : ℤ) * ((nm : ℤ) - 1)))
    (lst : List (ℕ × ℕ)) (cur : ℕ) (hcur : cur ≤ nm)
    (hok : checkCover c k r m Smax cur lst = true) : False := by
  induction lst generalizing cur with
  | nil =>
      simp only [checkCover, decide_eq_true_eq] at hok
      omega
  | cons p rest ih =>
      obtain ⟨lo, hi⟩ := p
      simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hlo_eq, _hle⟩, hleaf⟩, hrest⟩ := hok
      by_cases hnm : nm ≤ hi
      · exact leaf_sound hK6 hcr_le (by omega) hnm hsum hZ hRZ hBR1 hBR2 hBR3 hBR hleaf
      · exact ih (hi + 1) (by omega) hrest

private lemma small_int_kill (c k r mN Smax : ℕ)
    (hc_odd : Odd c) (hc3 : 3 ≤ c) (hk_even : Even k) (hk2 : 2 ≤ k)
    (hrk : r ≤ k) (hm_def : mN = c * k ^ 2 + k + 1 - r)
    (G : SimpleGraph (Fin mN)) [DecidableRel G.Adj]
    (hFree : K2tFree c G) (hSmax : totS G (c * k) ≤ (Smax : ℤ))
    (lst : List (ℕ × ℕ)) (hok : checkCover c k r mN Smax 0 lst = true) : False := by
  let Kn : ℕ := c * k
  have hle_m : r ≤ c * k ^ 2 + k + 1 := by nlinarith
  have hm_int : (mN : ℤ) = (k : ℤ) * ((c * k : ℤ) + 1) + 1 - (r : ℤ) := by
    rw [hm_def, Int.ofNat_sub hle_m]; push_cast; ring
  have hm1 : 1 ≤ mN := by rw [hm_def]; nlinarith
  have hK6 : 6 ≤ c * k := by nlinarith
  have hcr_le : c * r ≤ c * k := Nat.mul_le_mul_left c hrk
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
  have hKeq : (Kn : ℤ) = (c * k : ℤ) := by simp [Kn]
  have htp_int : ((c * k : ℤ) - 1) * (totT G Kn - defP G Kn) ≤
      ((c * k : ℤ) + 1 - (c * r : ℤ)) * ((partN G Kn).card : ℤ) := by
    rw [hKeq] at hEdeg; linarith only [hS11, hEdeg]
  have hZ_z : ((c * k : ℤ) - 1) * ((partP G Kn).card : ℤ) ≤
      ((c * k : ℤ) - 1) * (Smax : ℤ) +
      ((c * k : ℤ) + 1 - (c * r : ℤ)) * ((partN G Kn).card : ℤ) := by
    have hnp_eq : ((partP G Kn).card : ℤ) = totS G Kn + (totT G Kn - defP G Kn) := by
      linarith only [hsp, hdef]
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) - 1 by
      have : (6 : ℤ) ≤ (c * k : ℤ) := by exact_mod_cast hK6
      linarith only [this])
    rw [hnp_eq]; linarith only [h1, htp_int]
  have hZ_nat : (c * k - 1) * (partP G Kn).card ≤
      (c * k - 1) * Smax + (c * k + 1 - c * r) * (partN G Kn).card := by
    have hz : (((c * k - 1) * (partP G Kn).card : ℕ) : ℤ) ≤
        (((c * k - 1) * Smax + (c * k + 1 - c * r) * (partN G Kn).card : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ c * k), Nat.cast_sub (by omega : c * r ≤ c * k + 1)]
      push_cast; linarith only [hZ_z]
    exact_mod_cast hz
  have hK6z : (6 : ℤ) ≤ (c * k : ℤ) := by exact_mod_cast hK6
  have hRZ : ((c * r : ℤ) + 1) * (mN : ℤ) - (c * k : ℤ) * (Smax : ℤ) ≤
      ((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) + ((partN G Kn).card : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) by linarith only [hK6z])
    linarith only [hS1, hI2, hp_nn, h1]
  have hElo_base : (c * k : ℤ) * ((partN G Kn).card : ℤ) -
      ((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) +
      ((c * r : ℤ) + 1) * (mN : ℤ) - (c * k : ℤ) * totS G Kn +
      (totT G Kn + 2 * defP G Kn) ≤ eNP G Kn := by linarith only [hS1, hElo]
  have hBR1 : (c * k : ℤ) * ((partN G Kn).card : ℤ) + ((partN G Kn).card : ℤ) -
      ((c * r : ℤ) + 1) * ((partP G Kn).card : ℤ) +
      (((c * r : ℤ) + 1) * (mN : ℤ) - (c * k : ℤ) * (Smax : ℤ)) ≤ eNP G Kn := by
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) by linarith only [hK6z])
    linarith only [hElo_base, ht_ge_nm, hp_nn, h1]
  have hBR2 : ((c * k : ℤ) + 3) * ((partN G Kn).card : ℤ) -
      ((c * r : ℤ) + 3) * ((partP G Kn).card : ℤ) +
      (((c * r : ℤ) + 1) * (mN : ℤ) - ((c * k : ℤ) - 2) * (Smax : ℤ)) ≤ eNP G Kn := by
    have htp : 3 * ((partN G Kn).card : ℤ) - 2 * ((partP G Kn).card : ℤ) + 2 * totS G Kn ≤
        totT G Kn + 2 * defP G Kn := by linarith only [hsp, hdef, ht_ge_nm]
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) - 2 by linarith only [hK6z])
    linarith only [hElo_base, htp, h1]
  have hBR3 : (c * k : ℤ) * ((partN G Kn).card : ℤ) -
      (c * r : ℤ) * ((partP G Kn).card : ℤ) +
      (((c * r : ℤ) + 1) * (mN : ℤ) - ((c * k : ℤ) + 1) * (Smax : ℤ)) ≤ eNP G Kn := by
    have htp : ((partP G Kn).card : ℤ) - totS G Kn ≤ totT G Kn + 2 * defP G Kn := by
      linarith only [hsp, hdef, hp_nn]
    have h1 := mul_le_mul_of_nonneg_left hSmax (show (0 : ℤ) ≤ (c * k : ℤ) + 1 by linarith only [hK6z])
    linarith only [hElo_base, htp, h1]
  have hsum : (partN G Kn).card + (partP G Kn).card ≤ mN := by
    have hz : (((partN G Kn).card + (partP G Kn).card : ℕ) : ℤ) ≤ (mN : ℤ) := by
      push_cast; linarith only [hcards, Int.natCast_nonneg (partZ G Kn).card]
    exact_mod_cast hz
  exact cover_sound hK6 hcr_le hsum hZ_nat hRZ hBR1 hBR2 hBR3 hBR lst 0 (Nat.zero_le _) hok

private def cover_c3_k4_r1 : List (ℕ × ℕ) :=
  [(0, 3), (4, 6), (7, 8), (9, 10), (11, 12), (13, 13), (14, 15), (16, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 26), (27, 33), (34, 39), (40, 52)]

private lemma small_kill_c3_k4_r1
    (G : SimpleGraph (Fin (52))) [DecidableRel G.Adj]
    (hFree : K2tFree 3 G)
    (hkS : (4 : ℤ) * totS G (12) ≤ (1 : ℤ) * (52 : ℤ))
    (hpar : Even ((52 : ℤ) * (13 : ℤ) - totS G (12))) : False := by
  have hSmax : totS G (12) ≤ (12 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 3 4 1 52 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c3_k4_r1 (by decide)

private def cover_c3_k6_r1 : List (ℕ × ℕ) :=
  [(0, 7), (8, 14), (15, 21), (22, 28), (29, 36), (37, 43), (44, 47), (48, 50), (51, 57), (58, 72), (73, 86), (87, 114)]

private lemma small_kill_c3_k6_r1
    (G : SimpleGraph (Fin (114))) [DecidableRel G.Adj]
    (hFree : K2tFree 3 G)
    (hkS : (6 : ℤ) * totS G (18) ≤ (1 : ℤ) * (114 : ℤ))
    (hpar : Even ((114 : ℤ) * (19 : ℤ) - totS G (18))) : False := by
  have hSmax : totS G (18) ≤ (18 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 3 6 1 114 18
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c3_k6_r1 (by decide)

private def cover_c3_k8_r1 : List (ℕ × ℕ) :=
  [(0, 25), (26, 38), (39, 50), (51, 63), (64, 75), (76, 88), (89, 100), (101, 125), (126, 150), (151, 200)]

private lemma small_kill_c3_k8_r1
    (G : SimpleGraph (Fin (200))) [DecidableRel G.Adj]
    (hFree : K2tFree 3 G)
    (hkS : (8 : ℤ) * totS G (24) ≤ (1 : ℤ) * (200 : ℤ))
    (hpar : Even ((200 : ℤ) * (25 : ℤ) - totS G (24))) : False := by
  have hSmax : totS G (24) ≤ (24 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 3 8 1 200 24
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c3_k8_r1 (by decide)

private def cover_c3_k10_r1 : List (ℕ × ℕ) :=
  [(0, 38), (39, 58), (59, 77), (78, 97), (98, 116), (117, 136), (137, 155), (156, 194), (195, 233), (234, 310)]

private lemma small_kill_c3_k10_r1
    (G : SimpleGraph (Fin (310))) [DecidableRel G.Adj]
    (hFree : K2tFree 3 G)
    (hkS : (10 : ℤ) * totS G (30) ≤ (1 : ℤ) * (310 : ℤ))
    (hpar : Even ((310 : ℤ) * (31 : ℤ) - totS G (30))) : False := by
  have hSmax : totS G (30) ≤ (30 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 3 10 1 310 30
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c3_k10_r1 (by decide)

private def cover_c3_k12_r1 : List (ℕ × ℕ) :=
  [(0, 55), (56, 83), (84, 111), (112, 139), (140, 167), (168, 195), (196, 222), (223, 278), (279, 333), (334, 444)]

private lemma small_kill_c3_k12_r1
    (G : SimpleGraph (Fin (444))) [DecidableRel G.Adj]
    (hFree : K2tFree 3 G)
    (hkS : (12 : ℤ) * totS G (36) ≤ (1 : ℤ) * (444 : ℤ))
    (hpar : Even ((444 : ℤ) * (37 : ℤ) - totS G (36))) : False := by
  have hSmax : totS G (36) ≤ (36 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 3 12 1 444 36
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c3_k12_r1 (by decide)

private def cover_c3_k14_r2 : List (ℕ × ℕ) :=
  [(0, 4), (5, 9), (10, 18), (19, 28), (29, 37), (38, 56), (57, 75), (76, 94), (95, 113), (114, 150), (151, 188), (189, 225), (226, 244), (245, 263), (264, 282), (283, 300), (301, 376), (377, 451), (452, 601)]

private lemma small_kill_c3_k14_r2
    (G : SimpleGraph (Fin (601))) [DecidableRel G.Adj]
    (hFree : K2tFree 3 G)
    (hkS : (14 : ℤ) * totS G (42) ≤ (2 : ℤ) * (601 : ℤ))
    (hpar : Even ((601 : ℤ) * (43 : ℤ) - totS G (42))) : False := by
  have hSmax : totS G (42) ≤ (85 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 3 14 2 601 85
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c3_k14_r2 (by decide)

private def cover_c3_k16_r2 : List (ℕ × ℕ) :=
  [(0, 12), (13, 24), (25, 48), (49, 73), (74, 97), (98, 146), (147, 195), (196, 244), (245, 293), (294, 342), (343, 391), (392, 489), (490, 587), (588, 783)]

private lemma small_kill_c3_k16_r2
    (G : SimpleGraph (Fin (783))) [DecidableRel G.Adj]
    (hFree : K2tFree 3 G)
    (hkS : (16 : ℤ) * totS G (48) ≤ (2 : ℤ) * (783 : ℤ))
    (hpar : Even ((783 : ℤ) * (49 : ℤ) - totS G (48))) : False := by
  have hSmax : totS G (48) ≤ (97 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 3 16 2 783 97
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c3_k16_r2 (by decide)

private def cover_c3_k18_r2 : List (ℕ × ℕ) :=
  [(0, 30), (31, 61), (62, 92), (93, 123), (124, 185), (186, 247), (248, 309), (310, 371), (372, 433), (434, 494), (495, 618), (619, 742), (743, 989)]

private lemma small_kill_c3_k18_r2
    (G : SimpleGraph (Fin (989))) [DecidableRel G.Adj]
    (hFree : K2tFree 3 G)
    (hkS : (18 : ℤ) * totS G (54) ≤ (2 : ℤ) * (989 : ℤ))
    (hpar : Even ((989 : ℤ) * (55 : ℤ) - totS G (54))) : False := by
  have hSmax : totS G (54) ≤ (109 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 3 18 2 989 109
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c3_k18_r2 (by decide)

private def cover_c3_k20_r2 : List (ℕ × ℕ) :=
  [(0, 38), (39, 76), (77, 114), (115, 152), (153, 228), (229, 304), (305, 381), (382, 457), (458, 533), (534, 609), (610, 762), (763, 914), (915, 1219)]

private lemma small_kill_c3_k20_r2
    (G : SimpleGraph (Fin (1219))) [DecidableRel G.Adj]
    (hFree : K2tFree 3 G)
    (hkS : (20 : ℤ) * totS G (60) ≤ (2 : ℤ) * (1219 : ℤ))
    (hpar : Even ((1219 : ℤ) * (61 : ℤ) - totS G (60))) : False := by
  have hSmax : totS G (60) ≤ (121 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 3 20 2 1219 121
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c3_k20_r2 (by decide)

private def cover_c5_k6_r1 : List (ℕ × ℕ) :=
  [(0, 5), (6, 11), (12, 17), (18, 23), (24, 29), (30, 35), (36, 46), (47, 52), (53, 58), (59, 64), (65, 70), (71, 76), (77, 82), (83, 93), (94, 117), (118, 140), (141, 186)]

private lemma small_kill_c5_k6_r1
    (G : SimpleGraph (Fin (186))) [DecidableRel G.Adj]
    (hFree : K2tFree 5 G)
    (hkS : (6 : ℤ) * totS G (30) ≤ (1 : ℤ) * (186 : ℤ))
    (hpar : Even ((186 : ℤ) * (31 : ℤ) - totS G (30))) : False := by
  have hSmax : totS G (30) ≤ (30 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 5 6 1 186 30
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c5_k6_r1 (by decide)

private def cover_c5_k8_r1 : List (ℕ × ℕ) :=
  [(0, 10), (11, 20), (21, 31), (32, 41), (42, 62), (63, 82), (83, 103), (104, 123), (124, 144), (145, 164), (165, 205), (206, 246), (247, 328)]

private lemma small_kill_c5_k8_r1
    (G : SimpleGraph (Fin (328))) [DecidableRel G.Adj]
    (hFree : K2tFree 5 G)
    (hkS : (8 : ℤ) * totS G (40) ≤ (1 : ℤ) * (328 : ℤ))
    (hpar : Even ((328 : ℤ) * (41 : ℤ) - totS G (40))) : False := by
  have hSmax : totS G (40) ≤ (40 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 5 8 1 328 40
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c5_k8_r1 (by decide)

private def cover_c5_k10_r1 : List (ℕ × ℕ) :=
  [(0, 31), (32, 63), (64, 95), (96, 127), (128, 159), (160, 191), (192, 223), (224, 255), (256, 319), (320, 383), (384, 510)]

private lemma small_kill_c5_k10_r1
    (G : SimpleGraph (Fin (510))) [DecidableRel G.Adj]
    (hFree : K2tFree 5 G)
    (hkS : (10 : ℤ) * totS G (50) ≤ (1 : ℤ) * (510 : ℤ))
    (hpar : Even ((510 : ℤ) * (51 : ℤ) - totS G (50))) : False := by
  have hSmax : totS G (50) ≤ (50 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 5 10 1 510 50
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c5_k10_r1 (by decide)

private def cover_c5_k12_r1 : List (ℕ × ℕ) :=
  [(0, 45), (46, 91), (92, 137), (138, 183), (184, 229), (230, 275), (276, 321), (322, 366), (367, 458), (459, 549), (550, 732)]

private lemma small_kill_c5_k12_r1
    (G : SimpleGraph (Fin (732))) [DecidableRel G.Adj]
    (hFree : K2tFree 5 G)
    (hkS : (12 : ℤ) * totS G (60) ≤ (1 : ℤ) * (732 : ℤ))
    (hpar : Even ((732 : ℤ) * (61 : ℤ) - totS G (60))) : False := by
  have hSmax : totS G (60) ≤ (60 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 5 12 1 732 60
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c5_k12_r1 (by decide)

private def cover_c7_k8_r1 : List (ℕ × ℕ) :=
  [(0, 7), (8, 14), (15, 28), (29, 43), (44, 57), (58, 86), (87, 114), (115, 143), (144, 171), (172, 200), (201, 228), (229, 285), (286, 342), (343, 456)]

private lemma small_kill_c7_k8_r1
    (G : SimpleGraph (Fin (456))) [DecidableRel G.Adj]
    (hFree : K2tFree 7 G)
    (hkS : (8 : ℤ) * totS G (56) ≤ (1 : ℤ) * (456 : ℤ))
    (hpar : Even ((456 : ℤ) * (57 : ℤ) - totS G (56))) : False := by
  have hSmax : totS G (56) ≤ (56 : ℤ) := by
    obtain ⟨j, hj⟩ := hpar
    omega
  exact small_int_kill 7 8 1 456 56
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    G hFree hSmax cover_c7_k8_r1 (by decide)

/-- Unified dispatcher covering all 14 small `(c, k, r_max(c, k))` cases with `c * k < 64`,
odd `c >= 3`, even `k >= 2`, and `c * r^2 + r <= k`. -/
theorem theorem_a2_small_k_rmax (c k r : ℕ)
    (hc_odd : Odd c) (hc3 : 3 ≤ c) (hk_even : Even k) (hk2 : 2 ≤ k)
    (hr1 : 1 ≤ r) (hkr : c * r ^ 2 + r ≤ k) (hck : c * k < 64)
    (hrm : r = if c = 3 then (if k ≤ 12 then 1 else 2) else 1)
    (G : SimpleGraph (Fin (c * k ^ 2 + k + 1 - r))) [DecidableRel G.Adj]
    (hFree : K2tFree c G)
    (hkS : (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * ((c * k ^ 2 + k + 1 - r : ℕ) : ℤ))
    (hpar : Even (((c * k ^ 2 + k + 1 - r : ℕ) : ℤ) * ((c * k : ℤ) + 1) - totS G (c * k))) :
    False := by
  have hcases :
      (c = 3 ∧ k = 4 ∧ r = 1) ∨ (c = 3 ∧ k = 6 ∧ r = 1) ∨ (c = 3 ∧ k = 8 ∧ r = 1) ∨
      (c = 3 ∧ k = 10 ∧ r = 1) ∨ (c = 3 ∧ k = 12 ∧ r = 1) ∨ (c = 3 ∧ k = 14 ∧ r = 2) ∨
      (c = 3 ∧ k = 16 ∧ r = 2) ∨ (c = 3 ∧ k = 18 ∧ r = 2) ∨ (c = 3 ∧ k = 20 ∧ r = 2) ∨
      (c = 5 ∧ k = 6 ∧ r = 1) ∨ (c = 5 ∧ k = 8 ∧ r = 1) ∨ (c = 5 ∧ k = 10 ∧ r = 1) ∨
      (c = 5 ∧ k = 12 ∧ r = 1) ∨ (c = 7 ∧ k = 8 ∧ r = 1) := by
    obtain ⟨a, ha⟩ := hc_odd
    obtain ⟨b, hb⟩ := hk_even
    have hc_le : c ≤ 7 := by nlinarith
    have hc_cases : c = 3 ∨ c = 5 ∨ c = 7 := by omega
    rcases hc_cases with rfl | rfl | rfl
    · have hk_le : k ≤ 20 := by omega
      have hk_cases : k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 20 := by
        have hk4 : 4 ≤ k := by nlinarith
        omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (norm_num at hrm; subst hrm; simp)
    · have hk_le : k ≤ 12 := by omega
      have hk_cases : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 := by
        have hk6 : 6 ≤ k := by nlinarith
        omega
      rcases hk_cases with rfl | rfl | rfl | rfl <;>
        (norm_num at hrm; subst hrm; simp)
    · have hk_eq : k = 8 := by
        have hk8 : 8 ≤ k := by nlinarith
        omega
      subst hk_eq
      norm_num at hrm; subst hrm; simp
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact small_kill_c3_k4_r1 G hFree hkS hpar
  · exact small_kill_c3_k6_r1 G hFree hkS hpar
  · exact small_kill_c3_k8_r1 G hFree hkS hpar
  · exact small_kill_c3_k10_r1 G hFree hkS hpar
  · exact small_kill_c3_k12_r1 G hFree hkS hpar
  · exact small_kill_c3_k14_r2 G hFree hkS hpar
  · exact small_kill_c3_k16_r2 G hFree hkS hpar
  · exact small_kill_c3_k18_r2 G hFree hkS hpar
  · exact small_kill_c3_k20_r2 G hFree hkS hpar
  · exact small_kill_c5_k6_r1 G hFree hkS hpar
  · exact small_kill_c5_k8_r1 G hFree hkS hpar
  · exact small_kill_c5_k10_r1 G hFree hkS hpar
  · exact small_kill_c5_k12_r1 G hFree hkS hpar
  · exact small_kill_c7_k8_r1 G hFree hkS hpar

end Erdos558Proof
