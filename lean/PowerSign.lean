import ResDefs

/-!
# Sign of the weak-coupling coefficient

Away from α = 1 the coefficient is a positive factor times the secant
of a strictly convex function between 1 and α. The equal values at 1
and 2 determine its sign. At α = 1 it reduces to log(4⁴ / 3⁶).
-/

open Real Set

noncomputable section
namespace Quantum

def lead (α : ℝ) : ℝ :=
  2 * limitMode α 3 - 2 * limitMode α 1 - limitMode α 4

private def profile (α : ℝ) : ℝ :=
  (4 / 3 : ℝ)^α + 2 * (1 / 3 : ℝ)^α

private lemma exp_power_strict {r : ℝ} (hr : 0 < r) (hl : Real.log r ≠ 0) :
    StrictConvexOn ℝ univ (fun a : ℝ => r^a) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hne : Real.log r * x ≠ Real.log r * y :=
    fun he => hxy (mul_left_cancel₀ hl he)
  have h := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hne ha hb hab
  simp only [smul_eq_mul, Real.rpow_def_of_pos hr] at h ⊢
  rw [show Real.log r * (a * x + b * y) =
    a * (Real.log r * x) + b * (Real.log r * y) by ring]
  exact h

private lemma profile_strict : StrictConvexOn ℝ univ profile := by
  have h4 := exp_power_strict (r := 4 / 3) (by norm_num)
    (Real.log_pos (by norm_num)).ne'
  have h1 := exp_power_strict (r := 1 / 3) (by norm_num)
    (Real.log_neg (by norm_num) (by norm_num)).ne
  exact (h4.add (h1.add h1)).congr (fun _ _ => by simp only [Pi.add_apply, profile, two_mul])

private lemma profile_one : profile 1 = 2 := by
  norm_num [profile, Real.rpow_one]

private lemma profile_two : profile 2 = 2 := by
  norm_num [profile, Real.rpow_two]

private lemma lead_factor {α : ℝ} (hne : α ≠ 1) :
    lead α = (profile α - 2) * (3 : ℝ)^α / (α - 1) := by
  unfold lead limitMode profile
  simp only [ite_eq_right hne, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 3), Real.div_rpow zero_le_one
    (by norm_num : (0 : ℝ) ≤ 3), Real.one_rpow]
  have h3 : 0 < (3 : ℝ)^α := by positivity
  have hd := sub_ne_zero.mpr hne
  field_simp
  ring

/-- The von Neumann case has no singular denominator. -/
private lemma lead_one : lead 1 < 0 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 4^4)
    (by norm_num : (4 : ℝ)^4 < 3^6)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  simp only [lead, limitMode, ↓reduceIte, Real.log_one]
  linarith only [h]

/-- The weak-coupling coefficient is negative for all positive orders below two. -/
theorem lead_neg {α : ℝ} (ha : 0 < α) (hb : α < 2) : lead α < 0 := by
  have h3 : 0 < (3 : ℝ)^α := Real.rpow_pos_of_pos (by norm_num) α
  rcases lt_trichotomy α 1 with h | rfl | h
  · have hs := profile_strict.slope_strict_mono_adjacent
      (mem_univ _) (mem_univ _) h (by norm_num : (1 : ℝ) < 2)
    rw [profile_one, profile_two, sub_self, zero_div, div_lt_iff₀ (sub_pos.mpr h)] at hs
    rw [lead_factor h.ne]
    exact div_neg_of_pos_of_neg (mul_pos (by linarith only [hs]) h3) (sub_neg.mpr h)
  · exact lead_one
  · have hs := profile_strict.slope_strict_mono_adjacent
      (mem_univ _) (mem_univ _) h hb
    rw [profile_one, profile_two, div_lt_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr hb)] at hs
    rw [lead_factor h.ne']
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith only [hs]) h3) (sub_pos.mpr h)

#print axioms lead_neg

end Quantum
end
