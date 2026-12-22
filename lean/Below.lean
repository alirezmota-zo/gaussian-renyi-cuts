import Scaling
import PowerSign

/-! Tripartite information on the weak path, for all real orders below two. -/
open Filter Set Topology WeakPath
namespace Quantum

theorem tripartite_limit {α : ℝ} (ha : 0 < α) (hb : α < 2) :
    Tendsto (fun t : ℝ => witness t (contribution α) / (t^2/4)^α)
      (𝓝[>] 0) (𝓝 (lead α)) := by
  have hu := (transfer ha hb (by norm_num) lim_u).const_mul 2
  have hv := (transfer ha hb (by norm_num) lim_v).const_mul 2
  have hw := transfer ha hb (by norm_num) lim_w
  have hp := transfer ha hb (by norm_num) lim_p
  have hq := transfer ha hb (by norm_num) lim_q
  have hr := transfer ha hb (by norm_num) lim_r
  have hs := transfer ha hb (by norm_num) lim_s
  have ht := (((((hu.add hv).sub hw).sub hp).sub hq).sub hr).sub hs
  rw [show 2 * limitMode α 2 + 2 * limitMode α 3 - limitMode α 1 - limitMode α 4 -
      limitMode α 1 - limitMode α 2 - limitMode α 2 = lead α by unfold lead; ring] at ht
  refine ht.congr' ?_
  filter_upwards [right_small] with t h
  rw [witness_formula h.1 h.2 _ (vacuum ha)]
  simp only [residual, contribution, div_eq_mul_inv]
  have hz := cancel_trace h
  let b := if α = 1 then 1 - Real.log (t^2 / 4) else α / (α - 1)
  have z := congrArg (fun z : ℝ => -b * z * ((t^2 / 4)^α)⁻¹) hz
  simp only [mul_zero, zero_mul, div_eq_mul_inv, b] at z
  linear_combination z

theorem eventually_below {α : ℝ} (ha : 0 < α) (hb : α < 2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, witness t (contribution α) < 0 := by
  filter_upwards [(tripartite_limit ha hb).eventually_lt_const (lead_neg ha hb)] with t h
  exact lt_of_not_ge (fun hn => h.not_ge (div_nonneg hn (by positivity)))

theorem below_two {α : ℝ} (ha : 0 < α) (hb : α < 2) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ witness t (contribution α) < 0 := by
  obtain ⟨t,ht,h⟩ := (right_small.and (eventually_below ha hb)).exists
  exact ⟨t,ht.1,ht.2,h⟩

#print axioms tripartite_limit
#print axioms below_two
end Quantum
