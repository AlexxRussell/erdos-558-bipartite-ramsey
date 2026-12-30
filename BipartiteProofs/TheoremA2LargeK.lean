module

public import BipartiteProofs.TheoremA2Core
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem A2 Universal Large-`K` Proof (`K = c * k >= 64`)

Proves Theorem A2 for ALL odd `c >= 3`, ALL even `k >= 2`, ALL `r >= 1`
satisfying `c * r^2 + r <= k` and `c * k >= 64`, using the exact scale-invariant
7-step rational bootstrap (`cf = 545/512`, `c2 = 609/512`, `mu0 = 65/64`,
`c2 * sigma_7 = 183309/102400 < 2`).
-/

namespace Erdos558Proof

private lemma a2_loop_step {K x z sK : ℝ}
    (hsK_pos : 0 < sK) (hsK_ge8 : (8 : ℝ) ≤ sK) (hsK_sq : sK ^ 2 = K)
    (hK_pos : 0 < K) (hx_pos : 0 < x) (hz_pos : 0 < z)
    (hsK_z_le : sK * z ≤ 1 + sK * x)
    (hsplit : ∀ (β zhi : ℝ), 0 < β → β < 1 → 0 < β ^ 2 - (65 / 64 : ℝ) * zhi → z ≤ zhi →
      (1 - β) * K * x ≤ (545 / 512 : ℝ) * sK * x ∨
      K * x ≤ β * z / (β ^ 2 - (65 / 64 : ℝ) * zhi))
    {β Kxhi sKzhi B Kx_new sKz_new : ℝ}
    (hβp : 0 < β) (hβ1 : β < 1) (hdp : 0 < β ^ 2 - (65 / 64 : ℝ) * (sKzhi / 8))
    (hKx : K * x ≤ Kxhi) (hsKz : sK * z ≤ sKzhi)
    (hBa : (545 / 512 : ℝ) * Kxhi / (1 - β) ≤ B)
    (hBb : β * sKzhi / (β ^ 2 - (65 / 64 : ℝ) * (sKzhi / 8)) ≤ B)
    (h1 : B / 8 ≤ Kx_new) (h2 : 1 + Kx_new / 8 ≤ sKz_new) :
    sK * K * x ≤ B ∧ K * x ≤ Kx_new ∧ sK * z ≤ sKz_new := by
  have hzle : z ≤ sKzhi / 8 := by
    have h8z : 8 * z ≤ sK * z := mul_le_mul_of_nonneg_right hsK_ge8 hz_pos.le
    linarith only [h8z, hsKz]
  have hB : sK * K * x ≤ B := by
    rcases hsplit β (sKzhi / 8) hβp hβ1 hdp hzle with ha | hb
    · have hmul : (1 - β) * (sK * (K * x)) ≤ (545 / 512 : ℝ) * (K * x) := by
        have heq : (1 - β) * (sK * (K * x)) = sK * ((1 - β) * K * x) := by ring
        rw [heq]
        have ha' := mul_le_mul_of_nonneg_left ha hsK_pos.le
        have hr : sK * ((545 / 512 : ℝ) * sK * x) = (545 / 512 : ℝ) * (K * x) := by
          have : sK * sK = K := by linarith only [hsK_sq, show sK ^ 2 = sK * sK by ring]
          calc sK * ((545 / 512 : ℝ) * sK * x) = (545 / 512 : ℝ) * (sK * sK) * x := by ring
            _ = (545 / 512 : ℝ) * (K * x) := by rw [this]; ring
        linarith only [ha', hr]
      have hstep : sK * (K * x) ≤ (545 / 512 : ℝ) * Kxhi / (1 - β) := by
        rw [le_div_iff₀ (by linarith only [hβ1] : 0 < 1 - β)]
        linarith only [hmul, hKx]
      linarith only [hstep, hBa]
    · have hmul : sK * (K * x) ≤ β * (sK * z) / (β ^ 2 - (65 / 64 : ℝ) * (sKzhi / 8)) := by
        have hb' := mul_le_mul_of_nonneg_left hb hsK_pos.le
        have heq : sK * (β * z / (β ^ 2 - (65 / 64 : ℝ) * (sKzhi / 8))) =
            β * (sK * z) / (β ^ 2 - (65 / 64 : ℝ) * (sKzhi / 8)) := by ring
        linarith only [hb', heq]
      have hnum : β * (sK * z) ≤ β * sKzhi := mul_le_mul_of_nonneg_left hsKz hβp.le
      have hstep := le_trans hmul (div_le_div_of_nonneg_right hnum hdp.le)
      linarith only [hstep, hBb]
  have hKx' : K * x ≤ B / 8 := by
    rw [le_div_iff₀ (by norm_num)]
    have hge := mul_le_mul_of_nonneg_right hsK_ge8 (mul_nonneg hK_pos.le hx_pos.le)
    linarith only [hB, hge]
  have hKx'' : K * x ≤ Kx_new := le_trans hKx' h1
  have hsKx : sK * x ≤ Kx_new / 8 := by
    rw [le_div_iff₀ (by norm_num)]
    have heq : K * x = sK * (sK * x) := by
      have : sK * sK = K := by linarith only [hsK_sq, show sK ^ 2 = sK * sK by ring]
      rw [← this]; ring
    have hge := mul_le_mul_of_nonneg_right hsK_ge8 (mul_nonneg hsK_pos.le hx_pos.le)
    linarith only [heq, hge, hKx'']
  exact ⟨hB, hKx'', by linarith only [hsK_z_le, hsKx, h2]⟩

private lemma a2_check_q (β Kxhi sKzhi B Kx_new sKz_new : ℚ)
    (h1 : 0 < β) (h2 : β < 1) (h3 : 0 < β ^ 2 - (65 / 64 : ℚ) * (sKzhi / 8))
    (h4 : (545 / 512 : ℚ) * Kxhi / (1 - β) ≤ B)
    (h5 : β * sKzhi / (β ^ 2 - (65 / 64 : ℚ) * (sKzhi / 8)) ≤ B)
    (h6 : B / 8 ≤ Kx_new) (h7 : 1 + Kx_new / 8 ≤ sKz_new) :
    (0 : ℝ) < (β : ℝ) ∧ (β : ℝ) < 1 ∧
    (0 : ℝ) < (β : ℝ) ^ 2 - (65 / 64 : ℝ) * ((sKzhi : ℝ) / 8) ∧
    (545 / 512 : ℝ) * (Kxhi : ℝ) / (1 - (β : ℝ)) ≤ (B : ℝ) ∧
    (β : ℝ) * (sKzhi : ℝ) / ((β : ℝ) ^ 2 - (65 / 64 : ℝ) * ((sKzhi : ℝ) / 8)) ≤ (B : ℝ) ∧
    (B : ℝ) / 8 ≤ (Kx_new : ℝ) ∧ 1 + (Kx_new : ℝ) / 8 ≤ (sKz_new : ℝ) := by
  have c1 : (0 : ℝ) < (β : ℝ) := by exact_mod_cast h1
  have c2 : (β : ℝ) < 1 := by exact_mod_cast h2
  have c3 : (0 : ℝ) < (β : ℝ) ^ 2 - (65 / 64 : ℝ) * ((sKzhi : ℝ) / 8) := by
    have h : ((0 : ℚ) : ℝ) < ((β ^ 2 - (65 / 64 : ℚ) * (sKzhi / 8) : ℚ) : ℝ) := by
      exact_mod_cast h3
    push_cast at h; exact h
  have c4 : (545 / 512 : ℝ) * (Kxhi : ℝ) / (1 - (β : ℝ)) ≤ (B : ℝ) := by
    have h : (((545 / 512 : ℚ) * Kxhi / (1 - β) : ℚ) : ℝ) ≤ ((B : ℚ) : ℝ) := by exact_mod_cast h4
    push_cast at h; exact h
  have c5 : (β : ℝ) * (sKzhi : ℝ) / ((β : ℝ) ^ 2 - (65 / 64 : ℝ) * ((sKzhi : ℝ) / 8)) ≤ (B : ℝ) := by
    have h : ((β * sKzhi / (β ^ 2 - (65 / 64 : ℚ) * (sKzhi / 8)) : ℚ) : ℝ) ≤ ((B : ℚ) : ℝ) := by
      exact_mod_cast h5
    push_cast at h; exact h
  have c6 : (B : ℝ) / 8 ≤ (Kx_new : ℝ) := by
    have h : ((B / 8 : ℚ) : ℝ) ≤ ((Kx_new : ℚ) : ℝ) := by exact_mod_cast h6
    push_cast at h; exact h
  have c7 : 1 + (Kx_new : ℝ) / 8 ≤ (sKz_new : ℝ) := by
    have h : ((1 + Kx_new / 8 : ℚ) : ℝ) ≤ ((sKz_new : ℚ) : ℝ) := by exact_mod_cast h7
    push_cast at h; exact h
  exact ⟨c1, c2, c3, c4, c5, c6, c7⟩

private lemma a2_tail {K x z sK : ℝ}
    (hsK_pos : 0 < sK) (hsK_ge8 : (8 : ℝ) ≤ sK) (hsK_sq : sK ^ 2 = K)
    (hK_pos : 0 < K) (hx_pos : 0 < x) (hz_pos : 0 < z)
    (hsK_z_le : sK * z ≤ 1 + sK * x)
    (hsplit : ∀ (β zhi : ℝ), 0 < β → β < 1 → 0 < β ^ 2 - (65 / 64 : ℝ) * zhi → z ≤ zhi →
      (1 - β) * K * x ≤ (545 / 512 : ℝ) * sK * x ∨
      K * x ≤ β * z / (β ^ 2 - (65 / 64 : ℝ) * zhi))
    (hKx3 : K * x ≤ 2867 / 100) (hsKz3 : sK * z ≤ 45838 / 10000) :
    sK * K * x ≤ 301 / 200 := by
  have c1 := a2_check_q (4 / 5) (2867 / 100) (45838 / 10000) (15259 / 100)
    (19074 / 1000) (33843 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at c1
  have s1 := a2_loop_step hsK_pos hsK_ge8 hsK_sq hK_pos hx_pos hz_pos hsK_z_le hsplit
    c1.1 c1.2.1 c1.2.2.1 hKx3 hsKz3 c1.2.2.2.1 c1.2.2.2.2.1 c1.2.2.2.2.2.1 c1.2.2.2.2.2.2
  have c2 := a2_check_q (7 / 10) (19074 / 1000) (33843 / 10000) (33839 / 500)
    (8460 / 1000) (20575 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at c2
  have s2 := a2_loop_step hsK_pos hsK_ge8 hsK_sq hK_pos hx_pos hz_pos hsK_z_le hsplit
    c2.1 c2.2.1 c2.2.2.1 s1.2.1 s1.2.2 c2.2.2.2.1 c2.2.2.2.2.1 c2.2.2.2.2.2.1 c2.2.2.2.2.2.2
  have c3 := a2_check_q (3 / 5) (8460 / 1000) (20575 / 10000) (11257 / 500)
    (2815 / 1000) (13519 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at c3
  have s3 := a2_loop_step hsK_pos hsK_ge8 hsK_sq hK_pos hx_pos hz_pos hsK_z_le hsplit
    c3.1 c3.2.1 c3.2.2.1 s2.2.1 s2.2.2 c3.2.2.2.1 c3.2.2.2.2.1 c3.2.2.2.2.2.1 c3.2.2.2.2.2.2
  have c4 := a2_check_q (11 / 20) (2815 / 1000) (13519 / 10000) (6659 / 1000)
    (833 / 1000) (11042 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at c4
  have s4 := a2_loop_step hsK_pos hsK_ge8 hsK_sq hK_pos hx_pos hz_pos hsK_z_le hsplit
    c4.1 c4.2.1 c4.2.2.1 s3.2.1 s3.2.2 c4.2.2.2.1 c4.2.2.2.2.1 c4.2.2.2.2.2.1 c4.2.2.2.2.2.2
  have c5 := a2_check_q (13 / 20) (833 / 1000) (11042 / 10000) (2543 / 1000)
    (318 / 1000) (10398 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at c5
  have s5 := a2_loop_step hsK_pos hsK_ge8 hsK_sq hK_pos hx_pos hz_pos hsK_z_le hsplit
    c5.1 c5.2.1 c5.2.2.1 s4.2.1 s4.2.2 c5.2.2.2.1 c5.2.2.2.2.1 c5.2.2.2.2.2.1 c5.2.2.2.2.2.2
  have c6 := a2_check_q (4 / 5) (318 / 1000) (10398 / 10000) (1693 / 1000)
    (212 / 1000) (10265 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at c6
  have s6 := a2_loop_step hsK_pos hsK_ge8 hsK_sq hK_pos hx_pos hz_pos hsK_z_le hsplit
    c6.1 c6.2.1 c6.2.2.1 s5.2.1 s5.2.2 c6.2.2.2.1 c6.2.2.2.2.1 c6.2.2.2.2.2.1 c6.2.2.2.2.2.2
  have c7 := a2_check_q (17 / 20) (212 / 1000) (10265 / 10000) (301 / 200)
    (1 / 5) (11 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at c7
  exact (a2_loop_step hsK_pos hsK_ge8 hsK_sq hK_pos hx_pos hz_pos hsK_z_le hsplit
    c7.1 c7.2.1 c7.2.2.1 s6.2.1 s6.2.2 c7.2.2.2.1 c7.2.2.2.2.1 c7.2.2.2.2.2.1 c7.2.2.2.2.2.2).1

private lemma a2_step1 {K R' cm x z sK : ℝ}
    (hK64 : (64 : ℝ) ≤ K) (hR_nn : 0 ≤ R') (hR_sq : R' ^ 2 + R' ≤ K)
    (hR1_cf : R' + 1 ≤ (545 / 512 : ℝ) * sK) (hR_lt_sK : R' < sK)
    (hsK_sq : sK ^ 2 = K) (hsK_ge8 : (8 : ℝ) ≤ sK)
    (hcm_le2 : cm ≤ K ^ 2 + K)
    (hx_pos : 0 < x) (hz_pos : 0 < z) (hxz : x + z ≤ 1)
    (hz_le_R_x : z ≤ R' / K + x)
    (hBR : ∀ L : ℝ, 0 < L → L ≤ K * x - (R' + 1) * z + 1 →
      L ^ 2 ≤ z * (L + cm * x ^ 2)) :
    x ≤ 71 / 125 := by
  have hK_pos : 0 < K := by linarith only [hK64]
  by_cases hcase : K * x ≤ (R' + 1) * z
  · have h1 : K * x ≤ (R' + 1) * (R' / K + x) := by
      have := mul_le_mul_of_nonneg_left hz_le_R_x (by linarith only [hR_nn] : 0 ≤ R' + 1)
      linarith only [hcase, this]
    have h2 : (R' + 1) * (R' / K) ≤ 1 := by
      have heq : (R' + 1) * (R' / K) = (R' ^ 2 + R') / K := by ring
      rw [heq, div_le_one hK_pos]; exact hR_sq
    have h3 : (K - (R' + 1)) * x ≤ 1 := by linarith only [h1, h2]
    have hden : (55 : ℝ) ≤ K - (R' + 1) := by
      have hfac : sK * (sK - 545 / 512) ≤ K - (R' + 1) := by
        nlinarith only [hsK_sq, hR1_cf]
      have hlo : (55 : ℝ) ≤ 8 * (8 - 545 / 512) := by norm_num
      have hmono : 8 * (8 - 545 / 512) ≤ sK * (sK - 545 / 512) := by
        nlinarith only [hsK_ge8]
      linarith only [hfac, hlo, hmono]
    have hx55 : 55 * x ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hden hx_pos.le
      linarith only [h3, hm]
    linarith only [hx55]
  · push Not at hcase
    set L : ℝ := K * x - (R' + 1) * z
    have hL_pos : 0 < L := by dsimp [L]; linarith only [hcase]
    have hbr := hBR L hL_pos (by dsimp [L]; linarith)
    set u : ℝ := (R' + 1) * z / (K * x)
    have hKx_pos : 0 < K * x := mul_pos hK_pos hx_pos
    have hu_eq : L = (1 - u) * (K * x) := by dsimp [L, u]; field_simp [hKx_pos.ne']
    have h12u : (1 - 2 * u) * (K * x) ^ 2 ≤ L ^ 2 := by
      rw [hu_eq, mul_pow]; nlinarith only [sq_nonneg u, sq_nonneg (K * x)]
    have hbr2 : (1 - 2 * u) * (K * x) ^ 2 ≤ z * (K * x + (K ^ 2 + K) * x ^ 2) := by
      have hL_le : L ≤ K * x := by
        dsimp [L]; nlinarith only [hz_pos, hR_nn]
      have h1 : L + cm * x ^ 2 ≤ K * x + (K ^ 2 + K) * x ^ 2 := by
        have := mul_le_mul_of_nonneg_right hcm_le2 (sq_nonneg x)
        linarith only [hL_le, this]
      exact le_trans h12u (le_trans hbr (mul_le_mul_of_nonneg_left h1 hz_pos.le))
    have hdiv : 1 - 2 * u ≤ z / (K * x) + z * (1 + 1 / K) := by
      have h := div_le_div_of_nonneg_right hbr2 (sq_nonneg (K * x))
      have hl : (1 - 2 * u) * (K * x) ^ 2 / (K * x) ^ 2 = 1 - 2 * u := by
        field_simp [hKx_pos.ne']
      have hr : z * (K * x + (K ^ 2 + K) * x ^ 2) / (K * x) ^ 2 =
          z / (K * x) + z * (1 + 1 / K) := by
        field_simp [hKx_pos.ne', hK_pos.ne']
      rwa [hl, hr] at h
    have hz_le1 : z ≤ 1 := by linarith only [hxz, hx_pos]
    have hstep : x ≤ (2 * R' + 3) / (K * x) + 1 / K := by
      have h2u : 2 * u ≤ 2 * (R' + 1) / (K * x) := by
        dsimp [u]
        have : 2 * ((R' + 1) * z / (K * x)) = 2 * (R' + 1) * z / (K * x) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith only [hz_le1, hR_nn]) hKx_pos.le
      have hz1 : z / (K * x) ≤ 1 / (K * x) := div_le_div_of_nonneg_right hz_le1 hKx_pos.le
      have hzk : z * (1 + 1 / K) ≤ (1 - x) + 1 / K := by
        have h1K : 0 ≤ 1 / K := div_nonneg (by norm_num) hK_pos.le
        nlinarith only [hxz, hz_le1, h1K]
      have hcomb : (2 * R' + 3) / (K * x) = 2 * (R' + 1) / (K * x) + 1 / (K * x) := by ring
      linarith only [hdiv, h2u, hz1, hzk, hcomb]
    have hmul := mul_le_mul_of_nonneg_right hstep hx_pos.le
    have hsq : (x - 1 / (2 * K)) ^ 2 ≤ (2 * R' + 4) / K := by
      have hxt : ((2 * R' + 3) / (K * x) + 1 / K) * x = (2 * R' + 3) / K + x / K := by
        field_simp [hx_pos.ne', hK_pos.ne']
      rw [hxt] at hmul
      have h4K : 1 / (4 * K ^ 2) ≤ 1 / K := by
        rw [div_le_div_iff₀ (by positivity) hK_pos]; nlinarith only [hK64]
      have heq : (2 * R' + 4) / K = (2 * R' + 3) / K + 1 / K := by ring
      have hsid : (x - 1 / (2 * K)) ^ 2 = x ^ 2 - x / K + 1 / (4 * K ^ 2) := by
        field_simp [hK_pos.ne']; ring
      linarith only [hmul, h4K, heq, hsid]
    have hrad : (2 * R' + 4) / K ≤ 5 / 16 := by
      rw [div_le_iff₀ hK_pos]; nlinarith only [hsK_sq, hsK_ge8, hR_lt_sK]
    have hrt : x - 1 / (2 * K) ≤ 33 / 59 := by
      calc x - 1 / (2 * K)
          ≤ Real.sqrt ((2 * R' + 4) / K) := Real.le_sqrt_of_sq_le hsq
        _ ≤ Real.sqrt (5 / 16) := Real.sqrt_le_sqrt hrad
        _ ≤ 33 / 59 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2K : 1 / (2 * K) ≤ 1 / 128 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK64]
    linarith only [hrt, h2K]

/-- **Theorem A2 (Universal `K = c * k >= 64` Case):**
For every odd `c >= 3`, even `k >= 2`, `r >= 1` with `c * r^2 + r <= k` and `64 <= c * k`,
no `K_{2, c+1}`-free simple graph on `m = c * k^2 + k + 1 - r` vertices satisfies
`k * totS G (c * k) <= r * m` and `Even (m * (c * k + 1) - totS G (c * k))`. -/
theorem theorem_a2_large_k (c k r : ℕ)
    (hc_odd : Odd c) (hc3 : 3 ≤ c) (hk_even : Even k) (hk2 : 2 ≤ k)
    (hr1 : 1 ≤ r) (hkr : c * r ^ 2 + r ≤ k) (hck : 64 ≤ c * k)
    (G : SimpleGraph (Fin (c * k ^ 2 + k + 1 - r))) [DecidableRel G.Adj]
    (hFree : K2tFree c G)
    (hkS : (k : ℤ) * totS G (c * k) ≤ (r : ℤ) * ((c * k ^ 2 + k + 1 - r : ℕ) : ℤ))
    (hpar : Even (((c * k ^ 2 + k + 1 - r : ℕ) : ℤ) * ((c * k : ℤ) + 1) - totS G (c * k))) :
    False := by
  obtain ⟨hm_pos, hx_pos, hz_pos, hxz, hZ, hx_lb, hBR⟩ :=
    large_real_setup_k2t c k r hc_odd hc3 hk_even hk2 hr1 hkr hck G hFree hkS hpar
  set K : ℝ := ((c * k : ℕ) : ℝ)
  set R' : ℝ := ((c * r : ℕ) : ℝ)
  set m : ℝ := ((c * k ^ 2 + k + 1 - r : ℕ) : ℝ)
  set x : ℝ := ((partN G (c * k)).card : ℝ) / m
  set z : ℝ := ((partP G (c * k)).card : ℝ) / m
  set ρ : ℝ := (K + 1 - R') / (K - 1)
  set sK : ℝ := Real.sqrt K
  have hK64 : (64 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hck
  have hK_pos : 0 < K := by linarith
  have hsK_sq : sK ^ 2 = K := Real.sq_sqrt hK_pos.le
  have hsK_ge8 : (8 : ℝ) ≤ sK := by
    have : (8 : ℝ) ^ 2 ≤ K := by norm_num; linarith
    exact Real.le_sqrt_of_sq_le this
  have hsK_pos : 0 < sK := by linarith
  let μ0 : ℝ := 65 / 64
  let cf : ℝ := 545 / 512
  let c2 : ℝ := 609 / 512
  have hcm_le : (c : ℝ) * m ≤ μ0 * K ^ 2 := by
    have hle_m : r ≤ c * k ^ 2 + k + 1 := by nlinarith
    have hm_eq : m = (c : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) + 1 - (r : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub hle_m]; push_cast; ring
    have hKeq : K = (c : ℝ) * (k : ℝ) := by dsimp [K]; push_cast; rfl
    have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    rw [hm_eq, hKeq]; dsimp [μ0]
    have hcr : (c : ℝ) * (k : ℝ) + (c : ℝ) * (1 - (r : ℝ)) ≤ (c : ℝ) * (k : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
    nlinarith [hK64, hKeq, hcr]
  have hR_sq_le : R' ^ 2 + R' ≤ K := by
    have hnat : (c * r) ^ 2 + c * r ≤ c * k := by nlinarith
    have : ((c * r) ^ 2 + c * r : ℝ) ≤ ((c * k : ℕ) : ℝ) := by exact_mod_cast hnat
    dsimp [R', K]; push_cast at this ⊢; exact this
  have hR_half_le : R' + 1 / 2 ≤ sK + 1 / (8 * sK) := by
    have hsq : (R' + 1 / 2) ^ 2 ≤ (sK + 1 / (8 * sK)) ^ 2 := by
      have hl : (R' + 1 / 2) ^ 2 = R' ^ 2 + R' + 1 / 4 := by ring
      have hr : (sK + 1 / (8 * sK)) ^ 2 = K + 1 / 4 + 1 / (64 * K) := by
        calc (sK + 1 / (8 * sK)) ^ 2
            = sK ^ 2 + 1 / 4 + 1 / (64 * sK ^ 2) := by field_simp [hsK_pos.ne']; ring
          _ = K + 1 / 4 + 1 / (64 * K) := by rw [hsK_sq]
      have hpos : 0 ≤ 1 / (64 * K) := by positivity
      linarith only [hl, hr, hR_sq_le, hpos]
    have hpos_r : 0 ≤ sK + 1 / (8 * sK) := by positivity
    have hpos_l : 0 ≤ R' + 1 / 2 := by positivity
    nlinarith only [hpos_r, hpos_l, hsq]
  have hR1_le_cf : R' + 1 ≤ cf * sK := by
    have h1 : 1 / 2 ≤ 1 / 16 * sK := by linarith only [hsK_ge8]
    have h2 : 1 / (8 * sK) ≤ 1 / 512 * sK := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hsK_sq, hK64]
    dsimp [cf]; linarith only [hR_half_le, h1, h2]
  have hR2_le_c2 : R' + 2 ≤ c2 * sK := by
    have h1 : 1 ≤ 1 / 8 * sK := by linarith only [hsK_ge8]
    dsimp [cf, c2] at hR1_le_cf ⊢; linarith only [hR1_le_cf, h1]
  have hR_lt_sK : R' < sK := by
    have h1 : 0 ≤ R' := by positivity
    have h2 : R' ^ 2 < K := by
      have : 0 < R' := by
        have h3 : 3 ≤ c * r := by nlinarith
        dsimp [R']; exact_mod_cast (show 0 < c * r by omega)
      linarith only [hR_sq_le, this]
    rw [← hsK_sq] at h2; nlinarith [hsK_pos, h1, h2]
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ]
    rw [div_le_one (by linarith only [hK64])]
    have : (2 : ℝ) ≤ R' := by
      have h2 : 2 ≤ c * r := by nlinarith
      dsimp [R']; exact_mod_cast h2
    linarith only [this]
  have hz_le_R_x : z ≤ R' / K + x := by
    have : ρ * x ≤ x := mul_le_of_le_one_left hx_pos.le hρ_le1
    linarith only [hZ, this]
  -- Step 1: `x <= 71 / 125`
  let x1 : ℝ := 71 / 125
  have hcm_le2 : (c : ℝ) * m ≤ K ^ 2 + K := by
    have hle_m : r ≤ c * k ^ 2 + k + 1 := by nlinarith
    have hm_eq : m = (c : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) + 1 - (r : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub hle_m]; push_cast; ring
    have hKeq : K = (c : ℝ) * (k : ℝ) := by dsimp [K]; push_cast; rfl
    have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    rw [hm_eq, hKeq]; nlinarith [Nat.cast_nonneg (α := ℝ) c, hr1r]
  have hx_le_x1 : x ≤ x1 :=
    a2_step1 hK64 (Nat.cast_nonneg (c * r)) hR_sq_le hR1_le_cf hR_lt_sK hsK_sq hsK_ge8
      hcm_le2 hx_pos hz_pos hxz hz_le_R_x hBR
  have hRz_sub1 : (R' + 1) * z - 1 ≤ cf * sK * x := by
    have h1 : (R' + 1) * (R' / K) ≤ 1 := by
      have heq : (R' + 1) * (R' / K) = (R' ^ 2 + R') / K := by ring
      rw [heq, div_le_one hK_pos]; exact hR_sq_le
    have h2 : (R' + 1) * z - 1 ≤ (R' + 1) * x := by
      have := mul_le_mul_of_nonneg_left hz_le_R_x (show 0 ≤ R' + 1 by positivity)
      linarith only [this, h1]
    exact le_trans h2 (mul_le_mul_of_nonneg_right hR1_le_cf hx_pos.le)
  have hsK_z_le : sK * z ≤ 1 + sK * x := by
    have h1 : sK * (R' / K) ≤ 1 := by
      have : sK * (R' / K) = R' / sK := by
        field_simp [hsK_pos.ne', hK_pos.ne']; rw [hsK_sq]; ring
      rw [this, div_le_one hsK_pos]; linarith only [hR_lt_sK]
    have h2 := mul_le_mul_of_nonneg_left hz_le_R_x hsK_pos.le
    linarith only [h1, h2]
  have hsplit : ∀ (β zhi : ℝ), 0 < β → β < 1 → 0 < β ^ 2 - μ0 * zhi → z ≤ zhi →
      (1 - β) * K * x ≤ cf * sK * x ∨
      K * x ≤ β * z / (β ^ 2 - μ0 * zhi) := by
    intro β zhi hβp _hβ1 hdp hzle
    by_cases hc : (1 - β) * K * x ≤ cf * sK * x
    · exact Or.inl hc
    · right; push Not at hc
      have hL_le : β * K * x ≤ K * x - (R' + 1) * z + 1 := by linarith only [hc, hRz_sub1]
      have hbr := hBR (β * K * x) (by positivity) hL_le
      have hcm' : (c : ℝ) * m * x ^ 2 ≤ μ0 * K ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_right hcm_le (sq_nonneg x)
      have h1 : β ^ 2 * K ^ 2 * x ^ 2 ≤ z * (β * K * x + μ0 * K ^ 2 * x ^ 2) := by
        have hstep : z * (β * K * x + (c : ℝ) * m * x ^ 2) ≤
            z * (β * K * x + μ0 * K ^ 2 * x ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hcm']) hz_pos.le
        have hsq : (β * K * x) ^ 2 = β ^ 2 * K ^ 2 * x ^ 2 := by ring
        linarith only [hbr, hstep, hsq]
      have h2 : (β ^ 2 - μ0 * zhi) * K ^ 2 * x ^ 2 ≤ β * z * K * x := by
        have hμz : μ0 * z ≤ μ0 * zhi := mul_le_mul_of_nonneg_left hzle (by dsimp [μ0]; norm_num)
        have hmul := mul_le_mul_of_nonneg_right hμz (sq_nonneg (K * x))
        have hr1 : μ0 * z * (K * x) ^ 2 = z * (μ0 * K ^ 2 * x ^ 2) := by ring
        have hr2 : μ0 * zhi * (K * x) ^ 2 = μ0 * zhi * K ^ 2 * x ^ 2 := by ring
        linarith only [h1, hmul, hr1, hr2]
      have h3 : (β ^ 2 - μ0 * zhi) * (K * x) ≤ β * z := by
        have hKx_pos : 0 < K * x := mul_pos hK_pos hx_pos
        by_contra hgt; push Not at hgt
        have := mul_lt_mul_of_pos_right hgt hKx_pos
        have hr1 : (β ^ 2 - μ0 * zhi) * (K * x) * (K * x) =
            (β ^ 2 - μ0 * zhi) * K ^ 2 * x ^ 2 := by ring
        have hr2 : β * z * (K * x) = β * z * K * x := by ring
        linarith only [h2, this, hr1, hr2]
      rw [le_div_iff₀ hdp]; linarith only [h3]
  have hz1 : z ≤ 693 / 1000 := by
    have hdiv : R' / K ≤ 1 / 8 := by
      calc R' / K ≤ sK / K := div_le_div_of_nonneg_right hR_lt_sK.le hK_pos.le
        _ = 1 / sK := by field_simp [hsK_pos.ne', hK_pos.ne']; linarith only [hsK_sq]
        _ ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsK_ge8
    dsimp [x1] at hx_le_x1; linarith only [hz_le_R_x, hdiv, hx_le_x1]
  have hsKx2 : sK * x ≤ 101 / 25 := by
    rcases hsplit (17 / 20) (693 / 1000) (by norm_num) (by norm_num) (by dsimp [μ0]; norm_num) hz1
      with h1 | h2
    · have hmul : (1 - (17 / 20 : ℝ)) * sK * (sK * x) ≤ cf * sK * x1 := by
        have heq : (1 - (17 / 20 : ℝ)) * sK * (sK * x) = (1 - (17 / 20 : ℝ)) * K * x := by
          have : sK * sK = K := by linarith only [hsK_sq, show sK ^ 2 = sK * sK by ring]
          calc _ = (1 - (17 / 20 : ℝ)) * (sK * sK) * x := by ring
            _ = _ := by rw [this]
        have hcfx : cf * sK * x ≤ cf * sK * x1 :=
          mul_le_mul_of_nonneg_left hx_le_x1 (by dsimp [cf]; linarith only [hsK_pos])
        rw [heq]; exact le_trans h1 hcfx
      have hdiv : (1 - (17 / 20 : ℝ)) * (sK * x) ≤ cf * x1 := by
        by_contra hgt; push Not at hgt
        linarith only [hmul, mul_lt_mul_of_pos_right hgt hsK_pos]
      dsimp [cf, x1] at hdiv; linarith only [hdiv]
    · have hK' : K * x ≤ (17 / 20) * (693 / 1000) / ((17 / 20) ^ 2 - μ0 * (693 / 1000)) := by
        have hnum : (17 / 20 : ℝ) * z ≤ (17 / 20) * (693 / 1000) := by linarith only [hz1]
        exact le_trans h2 (div_le_div_of_nonneg_right hnum (by dsimp [μ0]; norm_num))
      have hsK' : sK * x ≤ K * x / 8 := by
        rw [le_div_iff₀ (by norm_num)]
        have heq : K * x = sK * (sK * x) := by
          have : sK * sK = K := by linarith only [hsK_sq, show sK ^ 2 = sK * sK by ring]
          rw [← this]; ring
        have hge := mul_le_mul_of_nonneg_right hsK_ge8 (mul_nonneg hsK_pos.le hx_pos.le)
        linarith only [heq, hge]
      dsimp [μ0] at hK'; norm_num at hK'; linarith only [hK', hsK']
  have hz2 : z ≤ 63 / 100 := by
    have h1 : sK * z ≤ 1 + 101 / 25 := by linarith only [hsK_z_le, hsKx2]
    have h2 : 8 * z ≤ sK * z := mul_le_mul_of_nonneg_right hsK_ge8 hz_pos.le
    linarith only [h1, h2]
  have hKx3 : K * x ≤ 2867 / 100 := by
    rcases hsplit (17 / 20) (63 / 100) (by norm_num) (by norm_num) (by dsimp [μ0]; norm_num) hz2
      with h1 | h2
    · dsimp [cf] at h1; linarith only [h1, hsKx2]
    · have hnum : (17 / 20 : ℝ) * z ≤ (17 / 20) * (63 / 100) := by linarith only [hz2]
      have hres := le_trans h2 (div_le_div_of_nonneg_right hnum (by dsimp [μ0]; norm_num))
      dsimp [μ0] at hres; norm_num at hres; linarith only [hres]
  have hsKz3 : sK * z ≤ 45838 / 10000 := by
    have hsKx : sK * x ≤ K * x / 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have heq : K * x = sK * (sK * x) := by
        have : sK * sK = K := by linarith only [hsK_sq, show sK ^ 2 = sK * sK by ring]
        rw [← this]; ring
      have hge := mul_le_mul_of_nonneg_right hsK_ge8 (mul_nonneg hsK_pos.le hx_pos.le)
      linarith only [heq, hge]
    linarith only [hsK_z_le, hsKx, hKx3]
  have hL7 : sK * K * x ≤ 301 / 200 :=
    a2_tail hsK_pos hsK_ge8 hsK_sq hK_pos hx_pos hz_pos hsK_z_le hsplit hKx3 hsKz3
  have hfinal : 2 ≤ c2 * (sK * K * x) := by
    have h2 : (R' + 2) * (K * x) ≤ c2 * sK * (K * x) :=
      mul_le_mul_of_nonneg_right hR2_le_c2 (mul_nonneg hK_pos.le hx_pos.le)
    linarith only [hx_lb, h2]
  dsimp [c2] at hfinal
  linarith only [hL7, hfinal]

end Erdos558Proof
