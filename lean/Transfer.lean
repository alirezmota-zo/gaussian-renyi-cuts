import ResDefs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# From the squared spectrum to one-mode asymptotics

With x=t²/4 and n=(√y-1)/2, the exact identity (y-1)/4 = n+n²
allows a common linear counterterm for all the spectra. The limit of n/x
is found by rationalizing the square root. At order one we keep the
logarithmic correction explicitly.
-/

open Filter Set Topology
noncomputable section

namespace Quantum

private lemma occupation_scale {c : ℝ} {y : ℝ → ℝ} (hc : 0 < c)
    (hy : Tendsto (fun t : ℝ => (y t - 1) / t^2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => (Real.sqrt (y t) - 1) / 2) (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto (fun t => ((Real.sqrt (y t) - 1) / 2) / (t^2 / 4))
      (𝓝[>] 0) (𝓝 c) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < y t := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < y t := by
    filter_upwards [hy.eventually_const_lt hc, eventually_mem_nhdsWithin] with t hr hp
    change 0 < t at hp
    apply sub_pos.mp
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < t^2)).mp hr
  have hy1 : Tendsto y (𝓝[>] 0) (𝓝 1) := by
    have hlim := (hy.mul (ht.pow 2)).add_const 1
    simp only [pow_two, mul_zero, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t hp
    change 0 < t at hp
    rw [div_mul_cancel₀ _ (by positivity), sub_add_cancel]
  have hs : Tendsto (fun t => Real.sqrt (y t)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hy1
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩, ?_, he⟩
  · simpa using (hs.sub_const 1).div_const 2
  · filter_upwards [he] with t h
    have hgt : 1 < Real.sqrt (y t) := by simpa using Real.sqrt_lt_sqrt zero_le_one h
    exact div_pos (sub_pos.mpr hgt) (by norm_num)
  · have hlim := (hy.mul_const 2).div (hs.add_const 1) (by norm_num)
    rw [show c * 2 / (1 + 1) = c by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [he, eventually_mem_nhdsWithin] with t h hp
    change 0 < t at hp
    simp only [Pi.div_apply]
    have hnn : 0 ≤ y t := by linarith
    have hsq := Real.sq_sqrt hnn
    field_simp
    nlinarith only [hsq]

private lemma correction {y : ℝ} (hy : 1 < y) :
    (y - 1) / 4 = (Real.sqrt y - 1) / 2 + ((Real.sqrt y - 1) / 2)^2 := by
  nlinarith only [Real.sq_sqrt (show 0 ≤ y by linarith)]

private lemma transfer_nonunit {α c : ℝ} {n x : ℝ → ℝ}
    (ha : 0 < α) (hb : α < 2) (hne : α ≠ 1)
    (hn : Tendsto n (𝓝[>] 0) (𝓝[>] 0))
    (hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < x t)
    (hr : Tendsto (fun t => n t / x t) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => (mode α (n t) - α / (α - 1) * (n t + n t ^ 2)) / (x t)^α)
      (𝓝[>] 0) (𝓝 (-1 / (α - 1) * c^α)) := by
  obtain ⟨hz, hp⟩ := tendsto_nhdsWithin_iff.mp hn
  have hpow : Tendsto (fun t => (n t)^(2 - α)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := sub_pos.mpr hb
    simpa only [Real.zero_rpow h2.ne'] using hz.rpow_const (p := 2 - α) (Or.inr h2.le)
  have h := ((mode_weak ha hb hne |>.comp hn).sub
    (hpow.const_mul (α / (α - 1)))).mul (hr.rpow_const (p := α) (Or.inr ha.le))
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hp, hx] with t hnt hxt
  change 0 < n t at hnt
  simp only [Function.comp_apply]
  rw [Real.rpow_sub hnt, Real.rpow_two, Real.div_rpow hnt.le hxt.le]
  have hdn := Real.rpow_pos_of_pos hnt α
  have hdx := Real.rpow_pos_of_pos hxt α
  have hne' := sub_ne_zero.mpr hne
  field_simp
  ring

private lemma transfer_unit {c : ℝ} {n x : ℝ → ℝ} (hc : 0 < c)
    (hn : Tendsto n (𝓝[>] 0) (𝓝[>] 0))
    (hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < x t)
    (hr : Tendsto (fun t => n t / x t) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => (mode 1 (n t) - (1 - Real.log (x t)) * (n t + n t^2)) / x t)
      (𝓝[>] 0) (𝓝 (-(c * Real.log c))) := by
  obtain ⟨hz, hp⟩ := tendsto_nhdsWithin_iff.mp hn
  have hlog : Tendsto (fun t => Real.log (n t / x t)) (𝓝[>] 0) (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hr
  have hnl : Tendsto (fun t => n t * Real.log (n t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      Real.continuous_mul_log.continuousAt.tendsto.comp hz
  have h := (((((mode_one_weak.comp hn).sub_const 1).sub hlog).sub hz).add
    (hnl.sub (hz.mul hlog))).mul hr
  simp only [sub_self, zero_sub, sub_zero, zero_mul, add_zero, neg_mul,
    mul_comm (Real.log c) c] at h
  refine h.congr' ?_
  filter_upwards [hp, hx] with t hnt hxt
  change 0 < n t at hnt
  simp only [Function.comp_apply]
  rw [Real.log_div hnt.ne' hxt.ne']
  field_simp
  ring

/-- Transfer the one-mode asymptotics from occupations to squared eigenvalues. -/
theorem transfer {α c : ℝ} {y : ℝ → ℝ} (ha : 0 < α) (hb : α < 2) (hc : 0 < c)
    (hy : Tendsto (fun t : ℝ => (y t - 1) / t^2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => residual α (t^2 / 4) (y t))
      (𝓝[>] 0) (𝓝 (limitMode α c)) := by
  obtain ⟨hn, hr, he⟩ := occupation_scale hc hy
  have hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t^2 / 4 := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change 0 < t at ht
    positivity
  by_cases h : α = 1
  · subst α
    simp only [residual, limitMode, ↓reduceIte, Real.rpow_one]
    refine (transfer_unit hc hn hx hr).congr' ?_
    filter_upwards [he] with t hyt
    rw [correction hyt]
  · simp only [residual, limitMode, ite_eq_right h]
    refine (transfer_nonunit ha hb h hn hx hr).congr' ?_
    filter_upwards [he] with t hyt
    rw [correction hyt]

#print axioms transfer

end Quantum
end
