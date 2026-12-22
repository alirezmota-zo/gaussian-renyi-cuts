import Concavity

/-!
# One-mode entropy at weak occupation

For 0 < α < 2 the quadratic error in log(1+n) is negligible on the
scale n^α. Factoring (1+n)^α out of the logarithm leaves a second
term whose leading coefficient follows from the derivative of log at 1.
The von Neumann value α = 1 is handled directly.
-/

open Filter Set Real Topology

noncomputable section
namespace Quantum

/-- Entropy in nats of a bosonic mode with mean occupation n. -/
def mode (α n : ℝ) : ℝ :=
  if α = 1 then (1 + n) * Real.log (1 + n) - n * Real.log n
  else Real.log ((1 + n)^α - n^α) / (α - 1)

/-- The occupation and squared symplectic eigenvalue descriptions agree. -/
theorem mode_eq_f {α n : ℝ} (ha : α ≠ 1) (hn : 0 ≤ n) :
    mode α n = f α ((1 + 2 * n)^2) := by
  unfold mode f
  rw [ite_eq_right ha, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + 2 * n)]
  rw [show (1 + 2 * n + 1) / 2 = 1 + n by ring,
      show (1 + 2 * n - 1) / 2 = n by ring]

private lemma right_zero :
    Tendsto (fun n : ℝ => n) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private lemma right_power {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℝ => n^a) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow ha.ne'] using right_zero.rpow_const (p := a) (Or.inr ha.le)

/-- Squeeze log(1+n) between n - n² and n for n > 0. -/
private lemma log_remainder {α : ℝ} (ha : α < 2) :
    Tendsto (fun n : ℝ => (Real.log (1 + n) - n) / n^α) (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto (fun n : ℝ => -(n ^ (2 - α))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (right_power (sub_pos.mpr ha)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with n hn
    change 0 < n at hn
    rw [Real.rpow_sub hn, Real.rpow_two, ← neg_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hn.le _)
    have hlower : n - n^2 ≤ 2 * n / (n + 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show 0 < n ^ 3 by positivity]
    linarith only [hlower, Real.le_log_one_add_of_nonneg hn.le]
  · filter_upwards [eventually_mem_nhdsWithin] with n hn
    change 0 < n at hn
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + n by positivity)])
      (Real.rpow_nonneg hn.le _)

private lemma log_drop :
    Tendsto (fun x : ℝ => Real.log (1 - x) / x) (𝓝[>] 0) (𝓝 (-1)) := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)
  simpa [smul_eq_mul, div_eq_inv_mul] using h.tendsto_slope_zero_right

private lemma drop_scaled {α : ℝ} (ha : 0 < α) :
    Tendsto (fun n : ℝ => Real.log (1 - n^α / (1 + n)^α) / n^α)
      (𝓝[>] 0) (𝓝 (-1)) := by
  have hbase : Tendsto (fun n : ℝ => (1 + n)^α) (𝓝[>] 0) (𝓝 1) := by
    simpa using (right_zero.const_add 1).rpow_const (p := α) (Or.inr ha.le)
  have hratio : Tendsto (fun n : ℝ => n^α / (1 + n)^α) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [Pi.div_def] using (right_power ha).div hbase one_ne_zero
    · filter_upwards [eventually_mem_nhdsWithin] with n hn
      change 0 < n at hn
      exact div_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos (by positivity) _)
  have h := (log_drop.comp hratio).div hbase one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with n hn
  change 0 < n at hn
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- The first nonintegral power of n after subtracting the linear term.
For 0 < α < 1 this power is larger than n near zero. -/
theorem mode_weak {α : ℝ} (ha : 0 < α) (hb : α < 2) (hne : α ≠ 1) :
    Tendsto (fun n : ℝ => (mode α n - α / (α - 1) * n) / n^α)
      (𝓝[>] 0) (𝓝 (-1 / (α - 1))) := by
  have h := (((log_remainder hb).const_mul α).add (drop_scaled ha)).div_const (α - 1)
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with n hn
  change 0 < n at hn
  have hp : 0 < 1 + n := by positivity
  have hpa := Real.rpow_pos_of_pos hp α
  have hlt : n^α / (1 + n)^α < 1 :=
    (div_lt_one hpa).mpr (Real.rpow_lt_rpow hn.le (by linarith) ha)
  have hfac : (1 + n)^α - n^α = (1 + n)^α * (1 - n^α / (1 + n)^α) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hpa.ne']
  unfold mode
  rw [ite_eq_right hne, hfac, Real.log_mul hpa.ne' (sub_pos.mpr hlt).ne', Real.log_rpow hp]
  ring

/-- At α = 1 the leading singular term is -n log n. -/
theorem mode_one_weak :
    Tendsto (fun n : ℝ => (mode 1 n + n * Real.log n) / n)
      (𝓝[>] 0) (𝓝 1) := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
  have hlog : Tendsto (fun n : ℝ => Real.log (1 + n) / n) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have h := (right_zero.const_add 1).mul hlog
  simpa [mode, mul_div_assoc] using h

#print axioms mode_eq_f
#print axioms mode_weak
#print axioms mode_one_weak

end Quantum
end
