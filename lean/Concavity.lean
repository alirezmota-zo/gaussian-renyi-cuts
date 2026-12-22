import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Strict concavity of the logarithmic derivative of a Gaussian entropy

For real α > 2, the one-mode function f is evaluated at the squared
symplectic eigenvalue y. In the variable s = √y put β = α - 1 and
g(s) = ((s+1)^β - (s-1)^β) / ((s+1)^β + (s-1)^β).
Then z(s) = s g(s) is positive and strictly concave on the entire ray s > 1.
Consequently z is nondecreasing. The identity
y f'(y) = α / (2β) · z(√y) / (1 + z(√y))
transfers strict concavity to the function used in the secant argument.
-/

open Filter Set Real Topology

noncomputable section
namespace Quantum

def f (α y : ℝ) : ℝ :=
  Real.log (((Real.sqrt y + 1) / 2) ^ α - ((Real.sqrt y - 1) / 2) ^ α) / (α - 1)

theorem f_one {α : ℝ} (ha : 2 < α) : f α 1 = 0 := by
  have hn : α ≠ 0 := by linarith
  norm_num [f, Real.zero_rpow hn]

private lemma sqrt_gt {y : ℝ} (hy : 1 < y) : 1 < Real.sqrt y := by
  simpa using Real.sqrt_lt_sqrt zero_le_one hy

theorem f_continuousOn {α : ℝ} (ha : 2 < α) : ContinuousOn (f α) (Ici 1) := by
  intro y hy
  have hs : 1 ≤ Real.sqrt y := by
    simpa using Real.sqrt_le_sqrt (mem_Ici.mp hy)
  have hp : 0 < α := by linarith
  apply ContinuousAt.continuousWithinAt
  unfold f
  refine ContinuousAt.div_const (ContinuousAt.log (ContinuousAt.sub ?_ ?_) ?_) _
  · exact ((Real.continuous_sqrt.continuousAt.add_const 1).div_const 2).rpow_const
      (Or.inr hp.le)
  · exact ((Real.continuous_sqrt.continuousAt.sub_const 1).div_const 2).rpow_const
      (Or.inr hp.le)
  · exact (sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (by linarith) hp)).ne'

private def diffP (β s : ℝ) : ℝ := (s + 1) ^ β - (s - 1) ^ β
private def sumP (β s : ℝ) : ℝ := (s + 1) ^ β + (s - 1) ^ β
private def g (β s : ℝ) : ℝ := diffP β s / sumP β s
private def z (β s : ℝ) : ℝ := s * g β s

private lemma diff_pos {β s : ℝ} (hb : 0 < β) (hs : 1 < s) : 0 < diffP β s :=
  sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (by linarith) hb)

private lemma sum_pos {β s : ℝ} (hs : 1 < s) : 0 < sumP β s :=
  add_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)

private lemma g_bounds {β s : ℝ} (hb : 1 < β) (hs : 1 < s) :
    0 < g β s ∧ g β s < 1 ∧ 1 < z β s := by
  have hsum := sum_pos (β := β) hs
  have hm : 0 < s - 1 := by linarith
  have hp : 0 < s + 1 := by linarith
  refine ⟨div_pos (diff_pos (by linarith) hs) hsum, ?_, ?_⟩
  · unfold g
    rw [div_lt_iff₀ hsum]
    unfold diffP sumP
    linarith only [Real.rpow_pos_of_pos hm β]
  · have hpow : (s - 1) ^ β / (s - 1) < (s + 1) ^ β / (s + 1) := by
      rw [← Real.rpow_sub_one hm.ne', ← Real.rpow_sub_one hp.ne']
      exact Real.rpow_lt_rpow hm.le (by linarith) (by linarith)
    unfold z g
    rw [← mul_div_assoc, lt_div_iff₀ hsum]
    unfold diffP sumP
    linarith only [(div_lt_div_iff₀ hm hp).mp hpow]

private lemma diff_deriv {β s : ℝ} (hs : 1 < s) :
    HasDerivAt (diffP β) (β * diffP (β - 1) s) s := by
  have hp := ((hasDerivAt_id' s).add_const 1).rpow_const
    (p := β) (Or.inl (by dsimp; linarith))
  have hm := ((hasDerivAt_id' s).sub_const 1).rpow_const
    (p := β) (Or.inl (by dsimp; linarith))
  refine (hp.fun_sub hm).congr_deriv ?_
  unfold diffP
  ring

private lemma sum_deriv {β s : ℝ} (hs : 1 < s) :
    HasDerivAt (sumP β) (β * sumP (β - 1) s) s := by
  have hp := ((hasDerivAt_id' s).add_const 1).rpow_const
    (p := β) (Or.inl (by dsimp; linarith))
  have hm := ((hasDerivAt_id' s).sub_const 1).rpow_const
    (p := β) (Or.inl (by dsimp; linarith))
  refine (hp.fun_add hm).congr_deriv ?_
  unfold sumP
  ring

private def gp (β s : ℝ) : ℝ := -β * (1 - g β s ^ 2) / (s ^ 2 - 1)

private lemma g_deriv {β s : ℝ} (hs : 1 < s) : HasDerivAt (g β) (gp β s) s := by
  have hsum := sum_pos (β := β) hs
  have hd : 0 < s ^ 2 - 1 := by nlinarith
  have hp : 0 < s + 1 := by linarith
  have hm : 0 < s - 1 := by linarith
  refine ((diff_deriv hs).fun_div (sum_deriv hs) hsum.ne').congr_deriv ?_
  unfold gp g
  field_simp
  unfold diffP sumP
  rw [Real.rpow_sub_one hp.ne', Real.rpow_sub_one hm.ne']
  field_simp
  ring

private def zp (β s : ℝ) : ℝ := g β s + s * gp β s

private lemma z_deriv {β s : ℝ} (hs : 1 < s) : HasDerivAt (z β) (zp β s) s := by
  refine ((hasDerivAt_id' s).fun_mul (g_deriv hs)).congr_deriv ?_
  simp [zp]

private lemma zp_deriv {β s : ℝ} (hs : 1 < s) :
    HasDerivAt (zp β)
      (2 * β * (1 - g β s ^ 2) * (1 - β * z β s) / (s ^ 2 - 1)^2) s := by
  have hd : 0 < s ^ 2 - 1 := by nlinarith
  have hg := g_deriv (β := β) hs
  have hnum := ((hg.fun_pow 2).const_sub 1).const_mul (-β)
  have hden := ((hasDerivAt_id' s).fun_pow 2).sub_const 1
  have hgp := hnum.fun_div hden hd.ne'
  refine (hg.fun_add ((hasDerivAt_id' s).fun_mul hgp)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, gp, z]
  field_simp
  ring

private lemma z_strict {β : ℝ} (hb : 1 < β) : StrictConcaveOn ℝ (Ioi 1) (z β) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi _) ?_ ?_
  · exact fun s hs => (z_deriv (β := β) hs).continuousAt.continuousWithinAt
  intro s hs
  have heq : deriv (z β) =ᶠ[𝓝 s] zp β := by
    filter_upwards [eventually_gt_nhds (mem_Ioi.mp hs)] with x hx
    exact (z_deriv hx).deriv
  change deriv (deriv (z β)) s < 0
  rw [((zp_deriv (β := β) hs).congr_of_eventuallyEq heq).deriv]
  obtain ⟨hp, hu, hz⟩ := g_bounds hb hs
  have h1 : 0 < 1 - g β s ^ 2 := by nlinarith
  have h2 : 1 - β * z β s < 0 := by nlinarith
  have h3 : 0 < s ^ 2 - 1 := by nlinarith [mem_Ioi.mp hs]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h2) (by positivity)

/-- A positive concave function on an unbounded ray cannot decrease.
A negative secant would force its continuation below zero. -/
private lemma z_mono {β : ℝ} (hb : 1 < β) : MonotoneOn (z β) (Ioi 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with h | h
  · exact le_of_eq (congrArg _ h)
  by_contra! hdrop
  have hypos : 0 < z β y := zero_lt_one.trans (g_bounds hb hy).2.2
  have hd : 0 < z β x - z β y := sub_pos.mpr hdrop
  have hp : 0 < y - x := sub_pos.mpr h
  let r := y + (y - x) * z β y / (z β x - z β y)
  have hr : y < r := lt_add_of_pos_right _ (by positivity)
  have hr1 : r ∈ Ioi (1 : ℝ) := lt_trans (mem_Ioi.mp hy) hr
  have hz : 0 < z β r := zero_lt_one.trans (g_bounds hb hr1).2.2
  have hs := (z_strict hb).concaveOn.slope_anti_adjacent hx hr1 h hr
  have hs' := (div_le_div_iff₀ (sub_pos.mpr hr) hp).mp hs
  have hid : (r - y) * (z β x - z β y) = (y - x) * z β y := by
    dsimp [r]
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hd.ne']
  linarith only [hs', hid, mul_pos hz hp]

private lemma z_sqrt_strict {β : ℝ} (hb : 1 < β) :
    StrictConcaveOn ℝ (Ioi 1) (fun y => z β (Real.sqrt y)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy hne a b ha hb' hab
  have hx1 := mem_Ioi.mp hx
  have hy1 := mem_Ioi.mp hy
  have sx : Real.sqrt x ∈ Ioi (1 : ℝ) := sqrt_gt hx1
  have sy : Real.sqrt y ∈ Ioi (1 : ℝ) := sqrt_gt hy1
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hsne : Real.sqrt x ≠ Real.sqrt y := mt (Real.sqrt_inj hx0 hy0).mp hne
  have hmid := (convex_Ioi (𝕜 := ℝ) 1) sx sy ha.le hb'.le hab
  have hmid' := (convex_Ioi (𝕜 := ℝ) 1) hx hy ha.le hb'.le hab
  have hroot := Real.strictConcaveOn_sqrt.2 hx0 hy0 hne ha hb' hab
  exact ((z_strict hb).2 sx sy hsne ha hb' hab).trans_le
    (z_mono hb hmid (sqrt_gt (mem_Ioi.mp hmid')) hroot.le)

private def ratio (x : ℝ) : ℝ := x / (1 + x)

private lemma ratio_step {x y w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hw : a * x + b * y < w) :
    a * ratio x + b * ratio y < ratio w := by
  have hp : 0 < a * x + b * y := by positivity
  have hq := hp.trans hw
  have heq :
      ratio (a * x + b * y) - (a * ratio x + b * ratio y) =
      a * b * (x - y)^2 / ((1 + x) * (1 + y) * (1 + (a * x + b * y))) := by
    unfold ratio
    field_simp
    rw [show b = 1 - a by linarith]
    ring
  have hle : a * ratio x + b * ratio y ≤ ratio (a * x + b * y) := by
    rw [← sub_nonneg, heq]
    positivity
  apply hle.trans_lt
  unfold ratio
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hw]

private lemma scaled_strict {β c : ℝ} (hb : 1 < β) (hc : 0 < c) :
    StrictConcaveOn ℝ (Ioi 1) (fun y => c * ratio (z β (Real.sqrt y))) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy hne a b ha hb' hab
  have hw := (z_sqrt_strict hb).2 hx hy hne ha hb' hab
  have hp : 0 < z β (Real.sqrt x) := zero_lt_one.trans (g_bounds hb (sqrt_gt hx)).2.2
  have hq : 0 < z β (Real.sqrt y) := zero_lt_one.trans (g_bounds hb (sqrt_gt hy)).2.2
  have hm := mul_lt_mul_of_pos_left (ratio_step hp hq ha hb' hab hw) hc
  simp only [smul_eq_mul] at hm ⊢
  linarith only [hm]

/-- Extract the constant power of two before differentiation. -/
private lemma f_eq {α y : ℝ} (hy : 1 < y) :
    f α y = Real.log (diffP α (Real.sqrt y) / (2 : ℝ) ^ α) / (α - 1) := by
  have hs := sqrt_gt hy
  unfold f diffP
  rw [Real.div_rpow (by linarith) (by norm_num) α, Real.div_rpow (by linarith)
    (by norm_num) α, sub_div]

private lemma f_deriv {α y : ℝ} (ha : 2 < α) (hy : 1 < y) :
    HasDerivAt (f α)
      (((α * diffP (α - 1) (Real.sqrt y) / (2 : ℝ) ^ α) /
        (diffP α (Real.sqrt y) / (2 : ℝ) ^ α)) / (α - 1) *
        (1 / (2 * Real.sqrt y))) y := by
  have hs := sqrt_gt hy
  have hd := diff_pos (β := α) (by linarith) hs
  have h2 : 0 < (2 : ℝ) ^ α := by positivity
  have h := ((diff_deriv (β := α) hs).div_const ((2 : ℝ) ^ α)).log (div_pos hd h2).ne'
  have hsqrt := Real.hasDerivAt_sqrt (x := y) (by linarith)
  refine (((h.div_const (α - 1)).comp y hsqrt)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with x hx
  exact f_eq hx

theorem f_differentiableOn {α : ℝ} (ha : 2 < α) :
    DifferentiableOn ℝ (f α) (Ioi 1) :=
  fun _ hy => (f_deriv ha hy).differentiableAt.differentiableWithinAt

private lemma power_step {α s : ℝ} (hs : 1 < s) :
    diffP α s = sumP (α - 1) s + s * diffP (α - 1) s := by
  unfold diffP sumP
  rw [Real.rpow_sub_one (by linarith : s + 1 ≠ 0), Real.rpow_sub_one (by linarith : s - 1 ≠ 0)]
  have hp : 0 < s + 1 := by linarith
  have hm : 0 < s - 1 := by linarith
  field_simp
  ring

private lemma ratio_eq {α s : ℝ} (hs : 1 < s) :
    ratio (z (α - 1) s) = s * diffP (α - 1) s / diffP α s := by
  have hsum := sum_pos (β := α - 1) hs
  rw [power_step (α := α) hs]
  unfold ratio z g
  have heq (x : ℝ) : 1 + x / sumP (α - 1) s =
      (sumP (α - 1) s + x) / sumP (α - 1) s := by
    rw [add_div, div_self hsum.ne']
  rw [← mul_div_assoc, heq, div_div_div_cancel_right₀ hsum.ne']

private lemma weighted_deriv {α y : ℝ} (ha : 2 < α) (hy : 1 < y) :
    y * deriv (f α) y = (α / (2 * (α - 1))) * ratio (z (α - 1) (Real.sqrt y)) := by
  have hs := sqrt_gt hy
  have hsp : 0 < Real.sqrt y := by linarith
  have h2 : 0 < (2 : ℝ) ^ α := by positivity
  have hd := diff_pos (β := α) (by linarith) hs
  have ha' : 0 < α - 1 := by linarith
  rw [(f_deriv ha hy).deriv, ratio_eq hs]
  field_simp
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem f_strictConcaveOn {α : ℝ} (ha : 2 < α) :
    StrictConcaveOn ℝ (Ioi 1) (fun y => y * deriv (f α) y) := by
  have hb : 1 < α - 1 := by linarith
  have hc : 0 < α / (2 * (α - 1)) := by positivity
  exact (scaled_strict hb hc).congr (fun _ hy => (weighted_deriv ha hy).symm)

#print axioms f_one
#print axioms f_continuousOn
#print axioms f_differentiableOn
#print axioms f_strictConcaveOn

end Quantum
end
