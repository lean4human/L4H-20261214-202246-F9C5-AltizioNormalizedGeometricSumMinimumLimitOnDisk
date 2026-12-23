import Mathlib
namespace Altizio
noncomputable section
open Real Filter Topology

def angle (n : ℕ) : ℝ := 2 * π / n
def rad (t : ℝ) := 1 + t^2 * (1+2*t^2)
def witness (t : ℝ) : ℂ := (rad t : ℂ) * Complex.exp (t * Complex.I)
def obj (n : ℕ) (z : ℂ) := ‖(∑ k ∈ Finset.range n, z ^ k) / z‖
lemma rad_one (t : ℝ) : 1 ≤ rad t := by
  unfold rad
  exact le_add_of_nonneg_right (by positivity)
lemma norm_w (t : ℝ) : ‖witness t‖ = rad t := by
  simp [witness,abs_of_pos (show 0 < rad t by linarith [rad_one t])]
lemma wpow {n : ℕ} (hn : 0 < n) :
    witness (angle n) ^ n = ((rad (angle n)^n : ℝ) : ℂ) := by
  unfold witness
  rw [mul_pow,← Complex.exp_nat_mul]
  have eq : (n : ℂ) * ((angle n : ℂ) * Complex.I) = 2 * π * Complex.I := by
    unfold angle
    push_cast
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [eq,Complex.exp_two_pi_mul_I,mul_one,Complex.ofReal_pow]

lemma disk {t : ℝ} (ht : t^2 ≤ 1/10) : ‖witness t - 2‖ ≤ 1 := by
  have z : ‖witness t - 2‖^2 = (rad t)^2 + 4 - 4 * rad t * cos t := by
    rw [← norm_w t] -- use norm only for the square
    have g : (witness t).re = rad t * cos t := by simp [witness,Complex.mul_re]
    rw [show 4 * ‖witness t‖ * cos t = 4 * (witness t).re by rw [norm_w,g];ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    norm_num
    ring
  have c := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=t))
    (show 0 ≤ 4*rad t by linarith [rad_one t])
  have u : (1+2*t^2)^2 + 2*(1+2*t^2) ≤ 4 := by nlinarith [sq_nonneg t]
  have v := mul_le_mul_of_nonneg_left u (sq_nonneg (t^2))
  have h : (rad t)^2 + 4 - 4*rad t*(1-t^2/2) ≤ 1 := by
    unfold rad
    linarith only [v]
  nlinarith only [h,c,z]

lemma offset {t : ℝ} (ht : t^2 ≤ 1/10) (h : 0 < t) : t ≤ ‖witness t - 1‖ := by
  have y : (witness t - 1).im = rad t * sin t := by simp [witness,Complex.mul_im]
  have u : 1 + t^2 ≤ rad t := by unfold rad; nlinarith [sq_nonneg (t^2)]
  have v : 0 ≤ t-t^3/6 := by nlinarith [mul_le_mul_of_nonneg_right ht h.le]
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm (witness t - 1)))
  rw [y]
  calc
    _ ≤ (1+t^2)*(t-t^3/6) := by nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t^3 by positivity)]
    _ ≤ _ := mul_le_mul u (sin_ge_sub_cube h.le) v (by linarith [rad_one t])

def cap (t : ℝ) := 2*π*(1+2*t^2)*Real.exp (2*π*t*(1+2*t^2))
lemma pow_le (n : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    r^n - 1 ≤ (r-1) * (n*r^n) := by
  rw [← mul_geom_sum]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  calc
    _ ≤ ∑ _ ∈ Finset.range n, r^n := Finset.sum_le_sum fun i hi =>
      pow_le_pow_right₀ hr (Finset.mem_range.mp hi).le
    _ = _ := by simp

lemma upper {n : ℕ} (hn : 0 < n) (ht : (angle n)^2 ≤ 1/10) :
    obj n (witness (angle n)) ≤ cap (angle n) := by
  let t := angle n
  have tp : 0 < t := by unfold t angle; positivity
  have hnt : (n:ℝ) * t = 2*π := by unfold t angle; field_simp
  have hr := rad_one t
  have hE : rad t ^ n ≤ Real.exp (2*π*t*(1+2*t^2)) := by
    have u : rad t ≤ Real.exp (t^2*(1+2*t^2)) := by
      rw [rad,add_comm]; exact Real.add_one_le_exp _
    have v : (n:ℝ)*(t^2*(1+2*t^2)) = 2*π*t*(1+2*t^2) := by rw [← hnt]; ring
    rw [← v,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) u _
  have hh : 0 ≤ cap t := by unfold cap; positivity
  have p : rad t^n - 1 ≤ cap t * t := by
    apply (pow_le n _ hr).trans
    calc
      _ = 2*π*(1+2*t^2)*(rad t^n)*t := by
        rw [← hnt,show rad t-1 = t^2*(1+2*t^2) by unfold rad;ring];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) tp.le
  let z := witness t
  have hz : 1 ≤ ‖z‖ := (norm_w t).symm ▸ hr
  have h1 : t ≤ ‖z-1‖ := offset ht tp
  unfold obj
  rw [norm_div]
  apply (div_le_iff₀ (by change 0 < ‖z‖;linarith)).mpr
  apply le_trans (b:=cap t) _ (le_mul_of_one_le_right hh hz)
  apply le_of_mul_le_mul_right _ (tp.trans_le h1)
  rw [← norm_mul,geom_sum_mul,wpow hn,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hr))]
  exact p.trans (mul_le_mul_of_nonneg_left h1 hh)

lemma tends_angle : Tendsto angle atTop (𝓝 0) := by
  unfold angle
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds (x := 2*π)).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))

lemma tends_cap : Tendsto (fun n => cap (angle n)) atTop (𝓝 (2*π)) := by
  have a : Continuous cap := by unfold cap; fun_prop
  simpa [Function.comp_def,show cap 0 = 2*π by simp [cap]] using
    (a.continuousAt (x:=0)).tendsto.comp tends_angle

end
end Altizio
