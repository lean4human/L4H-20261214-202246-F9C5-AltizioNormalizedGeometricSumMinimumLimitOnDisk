import Mathlib

/- Copyright 2026 The Omega Institute. Adapted under Apache-2.0 from the-omega-institute/trureturing
   f2d05b580b21c53c11774743bdecb37aaaa60d63, D5/S3/Zeros/
   AltizioGeometricSumDisk.lean and AltizioStrongDiskBound.lean.
   License text in docs/licenses/trureturing-Apache-2.0.txt.
   Only the large-degree part of the unnormalized bound is used. -/
namespace Altizio
noncomputable section
section
open Complex

def G (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range n, z ^ k

lemma boundary_coordinates (z : ℂ) (hz : ‖z - 2‖ = 1) :
    1 ≤ ‖z‖^2 ∧ z.re = (‖z‖^2 + 3) / 4 ∧ ‖z - 1‖^2 = (‖z‖^2 - 1) / 2 := by
  have h := congrArg (fun r : ℝ => r ^ 2) hz
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im] at h
  norm_num at h
  have hs : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hr : z.re = (‖z‖^2 + 3) / 4 := by nlinarith
  have hl : 1 ≤ ‖z‖^2 := by
    have ht : 2 ≤ ‖z‖ + ‖z - 2‖ := by
      calc
        (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
        _ = ‖z - (z - 2)‖ := by congr 1; ring
        _ ≤ ‖z‖ + ‖z - 2‖ := norm_sub_le _ _
    nlinarith [norm_nonneg z]
  refine ⟨hl, hr, ?_⟩
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im,
    sub_zero]
  nlinarith


private lemma unit_intersection (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (hn : ‖z‖ = 1) : z = 1 := by
  have hb : ‖(2 : ℂ) - z‖ ≤ 1 := by rwa [norm_sub_rev]
  have ha : ‖(2 : ℂ) - z‖ = 1 := by
    apply le_antisymm hb
    have h := norm_sub_norm_le (2 : ℂ) z
    norm_num [hn] at h
    exact h
  have he : z = (2 : ℂ) - z :=
    eq_of_norm_eq_of_norm_add_eq (by rw [hn, ha]) (by
      rw [show z + ((2 : ℂ) - z) = 2 by ring, hn, ha]
      norm_num)
  linear_combination (norm := ring_nf) he / 2

lemma G_ne_zero (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : ‖z - 2‖ ≤ 1) : G n z ≠ 0 := by
  intro hg
  have hp := geom_sum_mul z n
  change G n z * (z - 1) = z^n - 1 at hp
  rw [hg,zero_mul] at hp
  have hzpow : z^n = 1 := by exact sub_eq_zero.mp hp.symm
  have hzunit := Complex.norm_eq_one_of_pow_eq_one hzpow hn.ne'
  have hz1 := unit_intersection z hz hzunit
  subst z
  simp [G, hn.ne'] at hg

end

private theorem exists_boundary_sum_norm_le (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : ‖z - 2‖ ≤ 1) :
    ∃ w : ℂ, ‖w - 2‖ = 1 ∧
      ‖∑ k ∈ Finset.range n, w ^ k‖ ≤ ‖∑ k ∈ Finset.range n, z ^ k‖ := by
  have hdiff : Differentiable ℂ (G n) := by
    unfold G
    fun_prop
  have hinv : DiffContOnCl ℂ (fun w : ℂ => (G n w)⁻¹) (Metric.ball (2 : ℂ) 1) := by
    apply DiffContOnCl.mk_ball
    · intro w hw
      have hw' : ‖w - 2‖ < 1 := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hw
      exact ((hdiff w).inv (G_ne_zero n hn w hw'.le)).differentiableWithinAt
    · refine hdiff.continuous.continuousOn.inv₀ fun w hw => ?_
      exact G_ne_zero n hn w (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw)
  have hnonempty : (Metric.ball (2 : ℂ) 1).Nonempty := ⟨2, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨w, hwFrontier, hwMax⟩ :=
    Complex.exists_mem_frontier_isMaxOn_norm Metric.isBounded_ball hnonempty hinv
  have hw : ‖w - 2‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm] using
      (Metric.frontier_ball_subset_sphere hwFrontier)
  have hzClosure : z ∈ closure (Metric.ball (2 : ℂ) 1) := by
    rw [closure_ball (2 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hInvLe : ‖G n z‖⁻¹ ≤ ‖G n w‖⁻¹ := by
    simpa only [Function.comp_apply, norm_inv] using (isMaxOn_iff.mp hwMax z hzClosure)
  have hzPos := norm_pos_iff.mpr (G_ne_zero n hn z hz)
  have hwPos := norm_pos_iff.mpr (G_ne_zero n hn w hw.le)
  exact ⟨w, hw, (inv_le_inv₀ hzPos hwPos).mp hInvLe⟩


private lemma norm_sub_one_sq (z : ℂ) :
    ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero]
  ring

private lemma boundary_coordinates_sub_one (z : ℂ) (hz : ‖z - 2‖ = 1) :
    z.re = 1 + ‖z - 1‖ ^ 2 / 2 ∧
      ‖z‖ ^ 2 = 1 + 2 * ‖z - 1‖ ^ 2 ∧
      z.im ^ 2 = ‖z - 1‖ ^ 2 * (1 - ‖z - 1‖ ^ 2 / 4) := by
  obtain ⟨_, hre, hsub⟩ := boundary_coordinates z hz
  have hre' : z.re = 1 + ‖z - 1‖ ^ 2 / 2 := by linarith only [hre, hsub]
  refine ⟨hre', by linarith only [hsub], ?_⟩
  have hnorm : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, pow_two]
  rw [hre'] at hnorm
  nlinarith only [hnorm]


section

open scoped ComplexConjugate
open Real

/-- The weighted phase bound used on the small-phase interval. The two squared coordinate
identities are sufficient, including at `s = 0`. The exponent only needs to be at least four. -/
private lemma le_sqrt_pow_mul_phase {n : ℕ} {s r y θ : ℝ} (hn : 4 ≤ n)
    (hs : 0 ≤ s) (hsq : s ^ 2 ≤ 1 / 4)
    (hr : 1 ≤ r) (hy : 0 ≤ y) (hθ : 0 ≤ θ)
    (hrsq : r ^ 2 = 1 + 2 * s ^ 2)
    (hysq : y ^ 2 = s ^ 2 * (1 - s ^ 2 / 4))
    (hsin : r * Real.sin θ = y) :
    s ≤ Real.sqrt (r ^ n) * θ := by
  have hr0 : 0 ≤ r := by linarith
  have hsry : s ≤ r * y := by
    apply (sq_le_sq₀ hs (mul_nonneg hr0 hy)).mp
    rw [mul_pow, hrsq, hysq]
    have h := mul_nonneg (sq_nonneg (s ^ 2))
      (show 0 ≤ (7 : ℝ) / 4 - s ^ 2 / 2 by linarith)
    nlinarith only [h]
  have hroot : r ^ 2 ≤ Real.sqrt (r ^ n) := by
    apply (Real.le_sqrt (sq_nonneg r) (pow_nonneg hr0 n)).mpr
    rw [← pow_mul]
    exact pow_le_pow_right₀ hr hn
  calc
    s ≤ r * y := hsry
    _ = r ^ 2 * Real.sin θ := by rw [← hsin]; ring
    _ ≤ r ^ 2 * θ := mul_le_mul_of_nonneg_left (Real.sin_le hθ) (sq_nonneg r)
    _ ≤ Real.sqrt (r ^ n) * θ := mul_le_mul_of_nonneg_right hroot hθ

private lemma pi_sq_lt_ten : Real.pi ^ 2 < 10 := by
  have hpi : Real.pi < 315 / 100 := by
    convert Real.pi_lt_d2 using 1
    norm_num
  have h := (sq_lt_sq₀ Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 315 / 100)).mpr
    hpi
  linarith

private lemma radial_quadratic {r u : ℝ} (hr : 1 ≤ r) (hu : r ^ 2 = 1 + 2 * u)
    (n : ℕ) (hn : 4 ≤ n) :
    1 + (n : ℝ) * u + (n : ℝ) * ((n : ℝ) - 2) / 2 * u ^ 2 ≤ r ^ n := by
  let B (m : ℕ) : ℝ := 1 + (m : ℝ) * u + (m : ℝ) * ((m : ℝ) - 2) / 2 * u ^ 2
  change B n ≤ r ^ n
  induction n, hn using Nat.le_induction with
  | base =>
    change (1 + (4 : ℝ) * u + 4 * (4 - 2) / 2 * u ^ 2) ≤ r ^ 4
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hu]
    nlinarith
  | succ n hn ih =>
    let v := r - 1
    have hv : 0 ≤ v := sub_nonneg.mpr hr
    have hrv : r = 1 + v := by dsimp [v]; ring
    have huv : u = v + v ^ 2 / 2 := by
      rw [hrv] at hu
      nlinarith
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have ha := mul_nonneg (show (0 : ℝ) ≤ n by positivity)
      (show 0 ≤ (n : ℝ) - 3 by linarith)
    have hb := mul_nonneg (show (0 : ℝ) ≤ n by positivity)
      (show 0 ≤ 4 * (n : ℝ) - 10 by linarith)
    have h₁ : 0 ≤ ((n : ℝ) ^ 2 - 3 * n + 1) / 2 := by nlinarith only [ha]
    have h₂ : 0 ≤ (4 * (n : ℝ) ^ 2 - 10 * n + 1) / 8 := by nlinarith only [hb]
    have h₃ : 0 ≤ (n : ℝ) * ((n : ℝ) - 2) / 8 :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (by norm_num)
    have hstep : r * B n - B (n + 1) =
        ((n : ℝ) ^ 2 - 3 * n + 1) / 2 * v ^ 3 +
        (4 * (n : ℝ) ^ 2 - 10 * n + 1) / 8 * v ^ 4 +
        (n : ℝ) * ((n : ℝ) - 2) / 8 * v ^ 5 := by
      dsimp [B]
      push_cast
      rw [hrv, huv]
      ring
    have hdiff : 0 ≤ r * B n - B (n + 1) := by
      rw [hstep]
      exact add_nonneg (add_nonneg (mul_nonneg h₁ (pow_nonneg hv 3))
        (mul_nonneg h₂ (pow_nonneg hv 4))) (mul_nonneg h₃ (pow_nonneg hv 5))
    calc
      B (n + 1) ≤ r * B n := sub_nonneg.mp hdiff
      _ ≤ r * r ^ n := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = r ^ (n + 1) := by rw [pow_succ, mul_comm]

private lemma phase_bounds {s r y a θ : ℝ}
    (hs : 0 ≤ s) (hsq : s ^ 2 ≤ 1 / 4) (hr : 0 < r)
    (hy : 0 ≤ y) (hya : y ≤ s) (ha : 1 ≤ a)
    (hrsq : r ^ 2 = 1 + 2 * s ^ 2)
    (hysq : y ^ 2 = s ^ 2 * (1 - s ^ 2 / 4))
    (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2)
    (hsin : r * Real.sin θ = y) (htan : Real.tan θ = y / a) :
    3 * s / 4 ≤ θ ∧ θ ≤ s := by
  have hlow : r * (3 * s / 4) ≤ y := by
    apply (sq_le_sq₀ (by positivity) hy).mp
    rw [mul_pow, hrsq, hysq]
    have h := mul_nonneg (sq_nonneg s)
      (show 0 ≤ 7 - 22 * s ^ 2 by linarith)
    nlinarith only [h]
  have hsin' : 3 * s / 4 ≤ Real.sin θ :=
    le_of_mul_le_mul_left (hlow.trans_eq hsin.symm) hr
  refine ⟨hsin'.trans (Real.sin_le hθ), (Real.le_tan hθ hθ').trans ?_⟩
  rw [htan, div_le_iff₀ (show 0 < a by linarith)]
  calc
    y ≤ s := hya
    _ ≤ s * a := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha hs

private lemma pow_re_polar (z : ℂ) (n : ℕ) :
    (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * z.arg) := by
  have hp := congrArg (fun w : ℂ => w ^ n) (Complex.norm_mul_exp_arg_mul_I z)
  change ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) ^ n = z ^ n at hp
  rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc (n : ℂ) (z.arg : ℂ) Complex.I] at hp
  have hangle : (n : ℂ) * (z.arg : ℂ) = (((n : ℝ) * z.arg : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [hangle, ← Complex.ofReal_pow] at hp
  rw [← hp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]

/-- The geometric-sum identity in squared form, with the denominator kept on the left. -/
private lemma geom_sum_norm_sq (n : ℕ) (z : ℂ) :
    ‖z - 1‖ ^ 2 * ‖∑ k ∈ Finset.range n, z ^ k‖ ^ 2 =
      (‖z‖ ^ n - 1) ^ 2 +
        4 * ‖z‖ ^ n * Real.sin ((n : ℝ) * z.arg / 2) ^ 2 := by
  have h := congrArg (fun w : ℂ => ‖w‖ ^ 2) (geom_sum_mul z n)
  change ‖(∑ k ∈ Finset.range n, z ^ k) * (z - 1)‖ ^ 2 = ‖z ^ n - 1‖ ^ 2 at h
  rw [norm_mul, mul_pow] at h
  rw [mul_comm (‖∑ k ∈ Finset.range n, z ^ k‖ ^ 2) (‖z - 1‖ ^ 2)] at h
  have hsub : ‖z ^ n - 1‖ ^ 2 = (‖z‖ ^ n) ^ 2 + 1 - 2 * (z ^ n).re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hn : ‖z ^ n‖ ^ 2 = ((z ^ n).re) ^ 2 + ((z ^ n).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [norm_pow] at hn
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    nlinarith only [hn]
  have hangle : (n : ℝ) * z.arg = 2 * ((n : ℝ) * z.arg / 2) := by ring
  rw [h, hsub, pow_re_polar, congrArg Real.cos hangle, Real.cos_two_mul_eq_one_sub]
  ring

private lemma sin_half_small_phase {φ : ℝ} (hφ : 0 ≤ φ) (hφ' : φ ≤ 4 * Real.pi / 3) :
    3 * Real.sqrt 3 / (8 * Real.pi) * φ ≤ Real.sin (φ / 2) := by
  let t : ℝ := φ / (4 * Real.pi / 3)
  have hp : 0 < 4 * Real.pi / 3 := by positivity
  have ht : 0 ≤ t := div_nonneg hφ hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr hφ'
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  have harg : (1 - t) • (0 : ℝ) + t • (2 * Real.pi / 3) = φ / 2 := by
    change (1 - t) * 0 + t * (2 * Real.pi / 3) = φ / 2
    dsimp [t]
    field_simp [Real.pi_ne_zero]
    ring
  have hval : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [harg, Real.sin_zero, hval] at h
  change (1 - t) * 0 + t * (Real.sqrt 3 / 2) ≤ Real.sin (φ / 2) at h
  have hcoef : (1 - t) * 0 + t * (Real.sqrt 3 / 2) =
      3 * Real.sqrt 3 / (8 * Real.pi) * φ := by
    dsimp [t]
    field_simp [Real.pi_ne_zero]
    ring
  rwa [hcoef] at h

private lemma sin_half_transition {φ x : ℝ}
    (hφ : Real.pi ≤ φ) (hφx : φ ≤ x) (hx : x ≤ 2 * Real.pi) :
    (2 * Real.pi - x) / Real.pi ≤ Real.sin (φ / 2) := by
  have h := Real.mul_le_sin (x := Real.pi - φ / 2) (by linarith) (by linarith)
  rw [Real.sin_pi_sub] at h
  calc
    (2 * Real.pi - x) / Real.pi ≤ (2 * Real.pi - φ) / Real.pi :=
      div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    _ = 2 / Real.pi * (Real.pi - φ / 2) := by ring
    _ ≤ Real.sin (φ / 2) := h

private lemma small_phase_constant {N : ℝ} (hN : 16 ≤ N) :
    2 * Real.pi < 3 * Real.sqrt 3 / (4 * Real.pi) * N := by
  have hs : (17 : ℝ) / 10 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 17 / 10)).mpr
      (by norm_num)
  calc
    2 * Real.pi = (8 * Real.pi ^ 2) / (4 * Real.pi) := by
      field_simp [Real.pi_ne_zero]
      ring
    _ < (3 * Real.sqrt 3 * N) / (4 * Real.pi) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hN
        (show 0 ≤ 3 * Real.sqrt 3 by positivity)
      linarith [pi_sq_lt_ten]
    _ = 3 * Real.sqrt 3 / (4 * Real.pi) * N := by ring

/-- The transition-region certificate after replacing `x^4` by `(4π/3)^4`. -/
private lemma two_pi_sq_lt_transition {N x : ℝ}
    (hN : 16 ≤ N) (hlo : 4 * Real.pi / 3 ≤ x) :
    (2 * Real.pi) ^ 2 <
      x ^ 2 + (N - 2) / N ^ 2 * x ^ 4 + N ^ 2 / Real.pi ^ 4 * (2 * Real.pi - x) ^ 2 := by
  let d : ℝ := 2 * Real.pi - x
  change (2 * Real.pi) ^ 2 < x ^ 2 + (N - 2) / N ^ 2 * x ^ 4 + N ^ 2 / Real.pi ^ 4 * d ^ 2
  have hN0 : 0 < N := by linarith
  have hcoeff : 0 ≤ (N - 2) / N ^ 2 := div_nonneg (by linarith) (sq_nonneg N)
  have hquartic : (4 * Real.pi / 3) ^ 4 ≤ x ^ 4 :=
    pow_le_pow_left₀ (by positivity) hlo 4
  have hlinear : (2 * Real.pi) ^ 2 - 4 * Real.pi * d ≤ x ^ 2 := by
    dsimp [d]
    nlinarith only [sq_nonneg (x - 2 * Real.pi)]
  have hgap : 0 < 256 * (N - 2) / 81 - 4 * Real.pi ^ 2 := by
    linarith [pi_sq_lt_ten]
  have hpos := mul_pos (show 0 < Real.pi ^ 4 / N ^ 2 by positivity) hgap
  calc
    (2 * Real.pi) ^ 2 <
        (2 * Real.pi) ^ 2 + (N * d / Real.pi ^ 2 - 2 * Real.pi ^ 3 / N) ^ 2 +
          Real.pi ^ 4 / N ^ 2 * (256 * (N - 2) / 81 - 4 * Real.pi ^ 2) := by
      linarith only [hpos, sq_nonneg (N * d / Real.pi ^ 2 - 2 * Real.pi ^ 3 / N)]
    _ = (2 * Real.pi) ^ 2 - 4 * Real.pi * d +
          (N - 2) / N ^ 2 * (4 * Real.pi / 3) ^ 4 + N ^ 2 / Real.pi ^ 4 * d ^ 2 := by
      field_simp [hN0.ne', Real.pi_ne_zero]; ring
    _ ≤ _ := add_le_add (add_le_add hlinear
      (mul_le_mul_of_nonneg_left hquartic hcoeff)) le_rfl

/-- The analytic estimate on the upper semicircle. All three regions use the same squared
geometric-sum identity. -/
private lemma upper_semicircle (n : ℕ) (hn : 16 ≤ n) (z : ℂ)
    (hz : ‖z - 2‖ = 1) (him : 0 ≤ z.im) :
    2 * Real.pi < ‖∑ k ∈ Finset.range n, z ^ k‖ := by
  let N : ℝ := n
  have hN : 16 ≤ N := by
    change (16 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  by_cases h₁ : z = 1
  · subst z
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_one, Complex.norm_natCast]
    change 2 * Real.pi < N
    linarith [Real.pi_lt_four]
  let s := ‖z - 1‖
  let r := ‖z‖
  let θ := z.arg
  let x := N * s
  let φ := N * θ
  let b := Real.sin (φ / 2)
  let M := ‖∑ k ∈ Finset.range n, z ^ k‖
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  obtain ⟨hre, hrsq, hisq⟩ := boundary_coordinates_sub_one z hz
  change z.re = 1 + s ^ 2 / 2 at hre
  change r ^ 2 = 1 + 2 * s ^ 2 at hrsq
  change z.im ^ 2 = s ^ 2 * (1 - s ^ 2 / 4) at hisq
  have hr : 1 ≤ r := by
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg z)).mp
    linarith only [hrsq, sq_nonneg s]
  have hr0 : 0 < r := by linarith
  have hpow : 1 ≤ r ^ n := one_le_pow₀ hr
  have hident : s ^ 2 * M ^ 2 = (r ^ n - 1) ^ 2 + 4 * r ^ n * b ^ 2 :=
    geom_sum_norm_sq n z
  let A := N * s + N * (N - 2) / 2 * s ^ 3
  have hA_nonneg : 0 ≤ A := by
    have h : 0 ≤ N - 2 := by linarith
    dsimp [A]
    positivity
  have hA_strict : x < A := by
    have h : 0 < N - 2 := by linarith
    change N * s < N * s + N * (N - 2) / 2 * s ^ 3
    exact lt_add_of_pos_right _ (by positivity)
  have hradial := radial_quadratic hr hrsq n (by omega : 4 ≤ n)
  change 1 + N * s ^ 2 + N * (N - 2) / 2 * (s ^ 2) ^ 2 ≤ r ^ n at hradial
  have hradial' : s * A ≤ r ^ n - 1 := by
    dsimp [A]
    linear_combination hradial
  have hradial_sq : s ^ 2 * A ^ 2 ≤ (r ^ n - 1) ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hs.le hA_nonneg) (sub_nonneg.mpr hpow)).mpr hradial'
  apply (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.pi) (show 0 ≤ M from norm_nonneg _)).mp
  apply (lt_of_mul_lt_mul_left _ (sq_nonneg s))
  rw [hident]
  by_cases hx : 2 * Real.pi ≤ x
  · have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.pi) hA_nonneg).mpr
      (hx.trans_lt hA_strict)
    exact (mul_lt_mul_of_pos_left hsq (pow_pos hs 2)).trans_le
      (hradial_sq.trans (le_add_of_nonneg_right (by positivity)))
  have hx' : x < 2 * Real.pi := lt_of_not_ge hx
  have hx0 : 0 ≤ x := mul_nonneg hN0.le hs.le
  have hx_sq := (sq_lt_sq₀ hx0 (by positivity : 0 ≤ 2 * Real.pi)).mpr hx'
  have hs_sq : s ^ 2 ≤ 1 / 4 := by
    have hN_sq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 16) hN0.le).mpr hN
    have hmul := mul_le_mul_of_nonneg_right hN_sq (sq_nonneg s)
    change (N * s) ^ 2 < (2 * Real.pi) ^ 2 at hx_sq
    rw [mul_pow] at hx_sq
    linarith only [hmul, hx_sq, pi_sq_lt_ten]
  have hre₁ : 1 ≤ z.re := by linarith only [hre, sq_nonneg s]
  have hi_le : z.im ≤ s := by
    have h := Complex.abs_im_le_norm (z - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero, abs_of_nonneg him] at h
    exact h
  have hθ : 0 ≤ θ := Complex.arg_nonneg_iff.mpr him
  have hθ' : θ < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hsin : r * Real.sin θ = z.im := Complex.norm_mul_sin_arg z
  have htan : Real.tan θ = z.im / z.re := Complex.tan_arg z
  obtain ⟨hθ_lower, hθ_upper⟩ :=
    phase_bounds hs.le hs_sq hr0 him hi_le hre₁ hrsq hisq hθ hθ' hsin htan
  have hφ0 : 0 ≤ φ := mul_nonneg hN0.le hθ
  have hφx : φ ≤ x := mul_le_mul_of_nonneg_left hθ_upper hN0.le
  by_cases hsmall : x ≤ 4 * Real.pi / 3
  · have hweighted :=
      le_sqrt_pow_mul_phase (by omega : 4 ≤ n) hs.le hs_sq hr him hθ hrsq hisq hsin
    have hchord : 3 * Real.sqrt 3 / (8 * Real.pi) * φ ≤ b :=
      sin_half_small_phase hφ0 (hφx.trans hsmall)
    let R := Real.sqrt (r ^ n)
    have hamp : (2 * Real.pi) * s < (2 * R) * b := by
      calc
        (2 * Real.pi) * s < (3 * Real.sqrt 3 / (4 * Real.pi) * N) * s :=
          mul_lt_mul_of_pos_right (small_phase_constant hN) hs
        _ ≤ (3 * Real.sqrt 3 / (4 * Real.pi) * N) * (R * θ) :=
          mul_le_mul_of_nonneg_left hweighted (by positivity)
        _ = (2 * R) * (3 * Real.sqrt 3 / (8 * Real.pi) * φ) := by
          dsimp [φ]
          field_simp [Real.pi_ne_zero]
          ring
        _ ≤ (2 * R) * b := mul_le_mul_of_nonneg_left hchord (by positivity)
    have hleft : 0 ≤ (2 * Real.pi) * s := by positivity
    have hamp_sq := (sq_lt_sq₀ hleft (hleft.trans hamp.le)).mpr hamp
    have hR : R ^ 2 = r ^ n := Real.sq_sqrt (pow_nonneg hr0.le n)
    simp only [mul_pow, hR] at hamp_sq
    calc
      s ^ 2 * (2 * Real.pi) ^ 2 < 4 * r ^ n * b ^ 2 := by
        nlinarith only [hamp_sq]
      _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  have hx_lower : 4 * Real.pi / 3 ≤ x := (lt_of_not_ge hsmall).le
  have hφ_lower : Real.pi ≤ φ := by
    have hmul := mul_le_mul_of_nonneg_left hθ_lower hN0.le
    change N * (3 * s / 4) ≤ φ at hmul
    change 4 * Real.pi / 3 ≤ N * s at hx_lower
    linarith only [hmul, hx_lower]
  let d := 2 * Real.pi - x
  have hd : 0 ≤ d := sub_nonneg.mpr hx'.le
  have hb : d / Real.pi ≤ b := sin_half_transition hφ_lower hφx hx'.le
  have hd_div : 0 ≤ d / Real.pi := div_nonneg hd Real.pi_pos.le
  have hb_sq := (sq_le_sq₀ hd_div (hd_div.trans hb)).mpr hb
  have hangular : s ^ 2 * (N ^ 2 / Real.pi ^ 4 * d ^ 2) ≤ 4 * r ^ n * b ^ 2 := by
    calc
      s ^ 2 * (N ^ 2 / Real.pi ^ 4 * d ^ 2) = x ^ 2 * (d ^ 2 / Real.pi ^ 4) := by
        dsimp [x]
        ring
      _ ≤ (2 * Real.pi) ^ 2 * (d ^ 2 / Real.pi ^ 4) :=
        mul_le_mul_of_nonneg_right hx_sq.le (by positivity)
      _ = 4 * (d / Real.pi) ^ 2 := by
        field_simp [Real.pi_ne_zero]
        ring
      _ ≤ 4 * b ^ 2 := mul_le_mul_of_nonneg_left hb_sq (by norm_num)
      _ ≤ 4 * r ^ n * b ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hpow (sq_nonneg b)
        linarith only [h]
  have hradial_x : x ^ 2 + (N - 2) / N ^ 2 * x ^ 4 ≤ A ^ 2 := by
    have hexpand : x ^ 2 + (N - 2) / N ^ 2 * x ^ 4 =
        (N * s) ^ 2 + 2 * (N * s) * (N * (N - 2) / 2 * s ^ 3) := by
      dsimp [x]
      field_simp [hN0.ne']
    rw [hexpand]
    dsimp [A]
    nlinarith only [sq_nonneg (N * (N - 2) / 2 * s ^ 3)]
  calc
    s ^ 2 * (2 * Real.pi) ^ 2 <
        s ^ 2 * (x ^ 2 + (N - 2) / N ^ 2 * x ^ 4 + N ^ 2 / Real.pi ^ 4 * d ^ 2) :=
      mul_lt_mul_of_pos_left (two_pi_sq_lt_transition hN hx_lower) (pow_pos hs 2)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_left hradial_x (sq_nonneg s)).trans hradial_sq)
        hangular

/-- The analytic bound on the full boundary for every natural degree at least sixteen. -/
private theorem two_pi_lt_geom_sum_on_boundary (n : ℕ) (hn : 16 ≤ n) (z : ℂ)
    (hz : ‖z - 2‖ = 1) :
    2 * Real.pi < ‖∑ k ∈ Finset.range n, z ^ k‖ := by
  by_cases him : 0 ≤ z.im
  · exact upper_semicircle n hn z hz him
  · have hw : ‖conj z - 2‖ = 1 := by
      have hmap : conj (z - 2) = conj z - 2 := by rw [map_sub, map_ofNat]
      rwa [← hmap, Complex.norm_conj]
    have hwi : 0 ≤ (conj z).im := by
      simpa only [Complex.conj_im, neg_nonneg] using (le_of_not_ge him : z.im ≤ 0)
    have hb := upper_semicircle n hn (conj z) hw hwi
    have hsum : conj (∑ k ∈ Finset.range n, z ^ k) =
        ∑ k ∈ Finset.range n, (conj z) ^ k := by
      rw [map_sum]
      simp only [map_pow]
    rwa [← hsum, Complex.norm_conj] at hb

end


theorem large (n : ℕ) (hn : 16 ≤ n) (z : ℂ) (hz : ‖z - 2‖ ≤ 1) :
    2 * Real.pi ≤ ‖G n z‖ := by
  obtain ⟨w,hw,hle⟩ := exists_boundary_sum_norm_le n (by omega) z hz
  exact (two_pi_lt_geom_sum_on_boundary n hn w hw).le.trans hle
end
end Altizio
