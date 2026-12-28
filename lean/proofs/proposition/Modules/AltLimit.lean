import AltLower
import AltUpper
namespace Altizio
noncomputable section
open Real Filter Topology

lemma radii {z : ℂ} (hz : ‖z - 2‖ ≤ 1) :
    1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 ∧ ‖z-1‖ ≤ 2 := by
  have a := norm_sub_norm_le (2:ℂ) z
  rw [norm_sub_rev] at a
  have b := norm_sub_norm_le z (2:ℂ)
  norm_num at a b
  have c := norm_add_le (z-2) (1:ℂ)
  rw [show z-2+1 = z-1 by ring,norm_one] at c
  exact ⟨by linarith,by linarith,by linarith⟩

def floorBound (n : ℕ) := 2*π / (1 + 48/(n:ℝ))

lemma lower {n : ℕ} (hn : 16 ≤ n) {z : ℂ} (hz : ‖z - 2‖ ≤ 1) :
    floorBound n ≤ obj n z := by
  obtain ⟨h1,h2,h3⟩ := radii hz
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ho : obj n z * ‖z‖ = ‖G n z‖ := by
    unfold obj G
    rw [norm_div,div_mul_cancel₀ _ (by linarith)]
  unfold floorBound
  apply (div_le_iff₀ (by positivity)).mpr
  have hnn : 0 ≤ obj n z := norm_nonneg _
  by_cases h : obj n z ≤ 8
  · have b : ‖G n z‖ ≤ 8*3 := by
      rw [← ho]
      exact mul_le_mul h h2 (norm_nonneg _) (by norm_num)
    have c : ‖z‖^n - 1 ≤ 48 := by
      have a := norm_sub_norm_le (z^n) (1:ℂ)
      rw [norm_pow,norm_one,← geom_sum_mul z n,norm_mul] at a
      exact a.trans ((mul_le_mul b h3 (norm_nonneg _) (by norm_num)).trans (by norm_num))
    have u := one_add_mul_le_pow (show -2 ≤ ‖z‖-1 by linarith) n
    rw [show 1+(‖z‖-1) = ‖z‖ by ring] at u
    have t : ‖z‖ ≤ 1+48/(n:ℝ) := by
      have p : ‖z‖-1 ≤ 48/(n:ℝ) := (le_div_iff₀ hp).mpr (by nlinarith [u])
      linarith
    exact (large n hn z hz).trans (ho.ge.trans (mul_le_mul_of_nonneg_left t hnn))
  · exact (show 2*π ≤ obj n z by linarith [Real.pi_lt_four]).trans
      (le_mul_of_one_le_right hnn (le_add_of_nonneg_right (by positivity)))

lemma tends_floor : Tendsto floorBound atTop (𝓝 (2*π)) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ) + 48/(n:ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds (x := (1:ℝ)) |>.add
      ((tendsto_const_nhds (x := (48:ℝ))).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)))
  unfold floorBound
  simpa [Pi.div_def] using (tendsto_const_nhds (x:=2*π)).div h one_ne_zero

lemma attain (n : ℕ) : ∃ z : ℂ, ‖z-2‖ ≤ 1 ∧
    ∀ w : ℂ, ‖w-2‖ ≤ 1 → obj n z ≤ obj n w := by
  have hc : ContinuousOn (obj n) (Metric.closedBall (2:ℂ) 1) := by
    apply ContinuousOn.norm
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      have h := (radii (z:=z) (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)).1
      exact norm_pos_iff.mp (by linarith)
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (2:ℂ) 1).exists_isMinOn
    (Metric.nonempty_closedBall.mpr (by norm_num)) hc
  refine ⟨z,by simpa [Metric.mem_closedBall,dist_eq_norm] using hz,fun w hw => ?_⟩
  exact isMinOn_iff.mp hm w (by simpa [Metric.mem_closedBall,dist_eq_norm] using hw)

theorem limit :
    ∃ m : ℕ → ℝ, (∀ n : ℕ, 0 < n →
      IsLeast ((obj n) '' {z : ℂ | ‖z - 2‖ ≤ 1}) (m n)) ∧
      Tendsto m atTop (𝓝 (2 * π)) := by
  choose z hz hm using attain
  refine ⟨fun n => obj n (z n),?_,?_⟩
  · intro n _
    refine ⟨⟨z n,hz n,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hm n w hw
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tends_floor tends_cap
    · filter_upwards [eventually_ge_atTop 16] with n hn
      exact lower hn (hz n)
    · have sm := (tends_angle.pow 2).eventually (gt_mem_nhds (by norm_num : (0:ℝ)^2 < 1/10))
      filter_upwards [eventually_gt_atTop 0,sm] with n hn hs
      exact (hm n _ (disk (le_of_lt hs))).trans (upper hn (le_of_lt hs))
end
end Altizio
