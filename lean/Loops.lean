import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite matrices, loop intensity and the determinant ratio

The series are indexed from zero, with index n corresponding to length n+1.
The convergence statements allow signed matrix entries. Nonnegative entries
are needed when interpreting the weights as a measure on walks.
-/

noncomputable section
namespace GaussianLoops
open Matrix Unitary

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Positive definiteness of both shifts characterizes a symmetric matrix
with all eigenvalues strictly between -1 and 1. -/
def Stable (P : Matrix ι ι ℝ) : Prop := (1 - P).PosDef ∧ (1 + P).PosDef

/-- The contribution of all rooted loops of length n+1. -/
def mass (P : Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  trace (P ^ (n + 1)) / (2 * ((n : ℝ) + 1))

def intensity (P : Matrix ι ι ℝ) : ℝ := ∑' n : ℕ, mass P n

/-- When e and f enumerate complementary blocks this removes all confined loops. -/
def crossMass (P : Matrix ι ι ℝ) (e : α → ι) (f : β → ι) (n : ℕ) : ℝ :=
  mass P n - mass (P.submatrix e e) n - mass (P.submatrix f f) n

variable {P : Matrix ι ι ℝ}

omit [Fintype ι] in
lemma Stable.hermitian (h : Stable P) : P.IsHermitian := by
  simpa only [sub_sub_cancel] using isHermitian_one.sub h.1.isHermitian

omit [Fintype ι] [Fintype α] in
lemma Stable.principal (h : Stable P) {e : α → ι} (he : Function.Injective e) :
    Stable (P.submatrix e e) := by
  constructor
  · simpa only [submatrix_sub, Pi.sub_apply, submatrix_one e he] using h.1.submatrix he
  · simpa only [submatrix_add, Pi.add_apply, submatrix_one e he] using h.2.submatrix he

private lemma diagonalize (h : P.IsHermitian) :
    P = conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal h.eigenvalues) := by
  simpa using h.spectral_theorem

private lemma diagonalize_minus (h : P.IsHermitian) :
    1 - P = conjStarAlgAut ℝ _ h.eigenvectorUnitary
      (diagonal fun i => 1 - h.eigenvalues i) := by
  rw [← diagonal_sub, diagonal_one, map_sub, map_one, ← diagonalize h]

private lemma diagonalize_plus (h : P.IsHermitian) :
    1 + P = conjStarAlgAut ℝ _ h.eigenvectorUnitary
      (diagonal fun i => 1 + h.eigenvalues i) := by
  rw [← diagonal_add, diagonal_one, map_add, map_one, ← diagonalize h]

theorem stable_iff (h : P.IsHermitian) :
    Stable P ↔ ∀ i : ι, |h.eigenvalues i| < 1 := by
  unfold Stable
  rw [diagonalize_minus h, diagonalize_plus h,
    conjStarAlgAut_apply, conjStarAlgAut_apply,
    isUnit_coe.posDef_star_right_conjugate_iff,
    isUnit_coe.posDef_star_right_conjugate_iff,
    posDef_diagonal_iff, posDef_diagonal_iff]
  constructor
  · rintro ⟨hm, hp⟩ i
    exact abs_lt.mpr ⟨by linarith [hp i], by linarith [hm i]⟩
  · intro ha
    constructor <;> intro i <;> obtain ⟨hl, hu⟩ := abs_lt.mp (ha i) <;> linarith

/-- Trace of every matrix power, including power zero. -/
theorem trace_pow (h : P.IsHermitian) (k : ℕ) :
    trace (P ^ k) = ∑ i, h.eigenvalues i ^ k := by
  conv_lhs => rw [diagonalize h, ← map_pow, diagonal_pow,
    conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
  simp

theorem det_shift (h : P.IsHermitian) :
    (1 - P).det = ∏ i, (1 - h.eigenvalues i) := by
  rw [diagonalize_minus h, conjStarAlgAut_apply, det_mul_comm,
      ← Matrix.mul_assoc, coe_star_mul_self, one_mul, det_diagonal]


/-- The finite trace-log identity with convergence included. -/
theorem hasSum_trace (h : Stable P) :
    HasSum (fun n : ℕ => trace (P ^ (n + 1)) / ((n : ℝ) + 1))
      (-Real.log (1 - P).det) := by
  have hH := h.hermitian
  have ha := (stable_iff hH).mp h
  have hp (i : ι) : 0 < 1 - hH.eigenvalues i :=
    sub_pos.mpr (abs_lt.mp (ha i)).2
  have hs := hasSum_sum (s := Finset.univ)
    (f := fun i (n : ℕ) => hH.eigenvalues i ^ (n + 1) / ((n : ℝ) + 1))
    (a := fun i => -Real.log (1 - hH.eigenvalues i))
    (fun i _ => Real.hasSum_pow_div_log_of_abs_lt_one (ha i))
  rw [det_shift hH, Real.log_prod (fun i _ => (hp i).ne'), ← Finset.sum_neg_distrib]
  apply hs.congr_fun
  intro n
  rw [trace_pow hH, Finset.sum_div]

theorem hasSum_mass (h : Stable P) :
    HasSum (mass P) (-Real.log (1 - P).det / 2) := by
  apply ((hasSum_trace h).div_const 2).congr_fun
  intro n
  unfold mass
  rw [div_div, mul_comm (2 : ℝ)]

theorem intensity_eq (h : Stable P) :
    intensity P = -Real.log (1 - P).det / 2 :=
  (hasSum_mass h).tsum_eq

variable {e : α → ι} {f : β → ι}

/-- The square-root ratio in terms of principal minors of the precision. -/
def detRatio (P : Matrix ι ι ℝ) (e : α → ι) (f : β → ι) : ℝ :=
  Real.sqrt ((1 - P).det /
    (((1 - P).submatrix e e).det * ((1 - P).submatrix f f).det))

theorem detRatio_pos (h : Stable P) (he : Function.Injective e) (hf : Function.Injective f) :
    0 < detRatio P e f :=
  Real.sqrt_pos_of_pos (div_pos h.1.det_pos
    (mul_pos (h.1.submatrix he).det_pos (h.1.submatrix hf).det_pos))

/-- The logarithm of the determinant ratio is the negative of the crossing
intensity when the two injections give a partition. The series identity itself
holds without any assumption about the overlap of their images. -/
theorem hasSum_crossMass (h : Stable P) (he : Function.Injective e) (hf : Function.Injective f) :
    HasSum (crossMass P e f) (-Real.log (detRatio P e f)) := by
  have ha := (h.1.submatrix he).det_pos
  have hb := (h.1.submatrix hf).det_pos
  have hd := h.1.det_pos
  have hs := ((hasSum_mass h).sub (hasSum_mass (h.principal he))).sub
    (hasSum_mass (h.principal hf))
  have hlog : -Real.log (detRatio P e f) =
      -Real.log (1 - P).det / 2 -
      -Real.log (1 - P.submatrix e e).det / 2 -
      -Real.log (1 - P.submatrix f f).det / 2 := by
    unfold detRatio
    rw [Real.log_sqrt (div_pos hd (mul_pos ha hb)).le,
        Real.log_div hd.ne' (mul_pos ha hb).ne', Real.log_mul ha.ne' hb.ne']
    simp only [submatrix_sub, Pi.sub_apply, submatrix_one e he, submatrix_one f hf]
    ring
  rw [hlog]
  exact hs

theorem crossing_intensity (h : Stable P) (he : Function.Injective e) (hf : Function.Injective f) :
    (∑' n, crossMass P e f n) = -Real.log (detRatio P e f) :=
  (hasSum_crossMass h he hf).tsum_eq

theorem exp_neg_crossing (h : Stable P) (he : Function.Injective e) (hf : Function.Injective f) :
    Real.exp (-(∑' n, crossMass P e f n)) = detRatio P e f := by
  rw [crossing_intensity h he hf, neg_neg, Real.exp_log (detRatio_pos h he hf)]

end GaussianLoops

#print axioms GaussianLoops.hasSum_trace
#print axioms GaussianLoops.hasSum_mass
#print axioms GaussianLoops.hasSum_crossMass
#print axioms GaussianLoops.exp_neg_crossing
