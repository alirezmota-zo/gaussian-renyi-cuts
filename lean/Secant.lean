import Concavity
import Oscillators
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Compare two triples of equal sum and product by subtracting a linear
combination of the identity and the logarithm and applying the MVT. -/
open Set
namespace Quantum

theorem equal_sum_product (f : ℝ → ℝ) (hc : ContinuousOn f (Ici 1))
    (hd : DifferentiableOn ℝ f (Ioi 1))
    (hcc : StrictConcaveOn ℝ (Ioi 1) (fun x => x * deriv f x)) :
    2*f 2 + f 9 < f 1 + 2*f 6 := by
  let h : ℝ → ℝ := fun x => x * deriv f x
  let a := (h 6 - h 2) / (6-2)
  let b := h 2 - a*2
  let g : ℝ → ℝ := fun x => f x - (a*x + b*Real.log x)
  have cg : ContinuousOn g (Ici 1) := by
    have cl : ContinuousOn Real.log (Ici 1) :=
      Real.continuousOn_log.mono (by intro x hx; exact show x ≠ 0 by linarith [mem_Ici.mp hx])
    exact hc.sub ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul cl))
  have dg (x : ℝ) (hx : 1 < x) :
      HasDerivAt g (deriv f x - (a + b*x⁻¹)) x := by
    have ha : HasDerivAt (fun x : ℝ => a*x) a x := by
      simpa using (hasDerivAt_id' x).const_mul a
    exact (hd.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt.sub
      (ha.add ((Real.hasDerivAt_log (by linarith : x ≠ 0)).const_mul b))
  have mvt (u v : ℝ) (hu : 1 ≤ u) (hv : u < v) :
      ∃ x ∈ Ioo u v, (g v - g u)*x = (h x - (a*x+b))*(v-u) := by
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope g
      (fun x => deriv f x - (a+b*x⁻¹)) hv (cg.mono (fun _ hy => hu.trans hy.1))
      (fun y hy => dg y (hu.trans_lt hy.1))
    refine ⟨x,hx,?_⟩
    rw [← (eq_div_iff (by linarith : v-u ≠ 0)).mp he]
    have xpos : 0 < x := by linarith [hx.1]
    dsimp only [h]
    field_simp
  have m2 : (2:ℝ) ∈ Ioi 1 := by norm_num
  have m6 : (6:ℝ) ∈ Ioi 1 := by norm_num
  change StrictConcaveOn ℝ (Ioi 1) h at hcc
  have left : g 2 < g 1 := by
    obtain ⟨x,⟨hx,hx'⟩,h1⟩ := mvt 1 2 le_rfl (by norm_num)
    have e := hcc.secant_strict_mono m2 (show x ∈ Ioi 1 from hx) m6
      hx'.ne (by norm_num) (by linarith)
    have v := (lt_div_iff_of_neg (show x-2 < 0 by linarith)).mp e
    change a * (x-2) > h x - h 2 at v
    apply sub_neg.mp
    apply neg_of_mul_neg_left _ (by linarith : (0:ℝ) ≤ x)
    dsimp only [b] at h1
    linarith only [v,h1]
  have mid : g 2 < g 6 := by
    obtain ⟨x,⟨hx,hx'⟩,h1⟩ := mvt 2 6 (by norm_num) (by norm_num)
    have e := hcc.secant_strict_mono m2 (show x ∈ Ioi 1 from lt_trans m2 hx) m6
      hx.ne' (by norm_num) hx'
    have v := (lt_div_iff₀ (show 0 < x-2 by linarith)).mp e
    change a * (x-2) < h x - h 2 at v
    apply sub_pos.mp
    apply pos_of_mul_pos_left _ (by linarith : (0:ℝ) ≤ x)
    dsimp only [b] at h1
    linarith only [v,h1]
  have right : g 9 < g 6 := by
    obtain ⟨x,⟨hx,hx'⟩,h1⟩ := mvt 6 9 (by norm_num) (by norm_num)
    have e := hcc.secant_strict_mono m2 m6 (show x ∈ Ioi 1 from lt_trans m6 hx)
      (by norm_num) (by linarith) hx
    have v := (div_lt_iff₀ (show 0 < x-2 by linarith)).mp e
    change h x - h 2 < a * (x-2) at v
    apply sub_neg.mp
    apply neg_of_mul_neg_left _ (by linarith : (0:ℝ) ≤ x)
    dsimp only [b] at h1
    linarith only [v,h1]
  have logs : 2 * Real.log 2 + Real.log 9 = 2 * Real.log 6 := by
    have t := Real.log_mul (show (2:ℝ)^2 ≠ 0 by norm_num) (show (9:ℝ) ≠ 0 by norm_num)
    rw [show (2:ℝ)^2*9 = 6^2 by norm_num, Real.log_pow, Real.log_pow] at t
    norm_num at t
    exact t.symm
  dsimp only [g] at left mid right
  rw [Real.log_one] at left
  linarith only [left,mid,right,congrArg (fun x => b*x) logs]

theorem above_two {α : ℝ} (ha : 2 < α) : Oscillators.witness (f α) < 0 := by
  rw [Oscillators.witness_reduced (f α) (f_one ha)]
  have h := equal_sum_product (f α) (f_continuousOn ha) (f_differentiableOn ha)
    (f_strictConcaveOn ha)
  rw [f_one ha] at h
  linarith
#print axioms above_two
end Quantum
