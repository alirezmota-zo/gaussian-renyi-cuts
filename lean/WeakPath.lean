import WeakValues
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The weakly coupled four-oscillator path

For every 0 < t < 1/2 the precision matrix K is positive definite,
and P = I − K is nonnegative with spectral radius less than one.
The cut spectra are computed from (K⁻¹)ₐ Kₐ, using characteristic
polynomials with roots counted with multiplicity. The last theorem
applies to every single-mode entropy function that vanishes at 1.
-/

namespace WeakPath
open Matrix Polynomial
noncomputable section

abbrev Four := Matrix (Fin 4) (Fin 4) ℝ

def K (t : ℝ) : Four :=
  !![1, -Real.sqrt 2*t, 0, 0;
     -Real.sqrt 2*t, 1, -t, 0;
     0, -t, 1, -Real.sqrt 2*t;
     0, 0, -Real.sqrt 2*t, 1]

def P (t : ℝ) : Four := 1 - K t

private theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem K_hermitian (t : ℝ) : (K t).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [K]

/-- Complete the square for both choices of the overall coupling sign. -/
theorem factorization (t ε : ℝ) (hε : ε^2 = 1) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ (K (ε*t) *ᵥ x) =
    (1-2*t)*(star x ⬝ᵥ x) + t*((Real.sqrt 2*x 0 - ε*x 1)^2 +
      (x 1 - ε*x 2)^2 + (Real.sqrt 2*x 3 - ε*x 2)^2) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, K]
  linear_combination -(x 0 ^ 2 + x 3^2)*t*sqrt2_sq - (x 1^2 + 2*x 2^2)*t*hε

variable {t : ℝ}

theorem signed_posDef (ht : 0 < t) (hhalf : t < 1/2) {ε : ℝ} (hε : ε^2 = 1) :
    (K (ε*t)).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (K_hermitian _)
  intro x hx
  rw [factorization _ _ hε]
  have hn : 0 < star x ⬝ᵥ x := by
    simpa only [one_mulVec] using (PosDef.one (n := Fin 4) (R := ℝ)).dotProduct_mulVec_pos hx
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hn) (by positivity)

theorem K_posDef (ht : 0 < t) (hhalf : t < 1/2) : (K t).PosDef := by
  simpa using signed_posDef ht hhalf (ε := 1) (by norm_num)

theorem P_nonneg (ht : 0 < t) (i j : Fin 4) : 0 ≤ P t i j := by
  have hp : 0 ≤ Real.sqrt 2 * t := by positivity
  fin_cases i <;> fin_cases j <;> simp [P, K, ht.le, hp]

theorem P_hermitian (t : ℝ) : (P t).IsHermitian := isHermitian_one.sub (K_hermitian _)

/-- Positivity of both I−P and I+P bounds each eigenvalue strictly. -/
theorem P_bounds (ht : 0 < t) (hhalf : t < 1/2) {μ : ℝ} (h : μ ∈ spectrum ℝ (P t)) :
    |μ| < 1 := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have hev : P t *ᵥ x = μ • x := hx.apply_eq_smul
  have hm : (1 - P t).PosDef := by simpa [P] using K_posDef ht hhalf
  have hp : (1 + P t).PosDef := by
    have he : 1 + P t = K (-1*t) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [P, K, Matrix.one_apply]
    rw [he]
    exact signed_posDef ht hhalf (by norm_num)
  have h₁ := hm.dotProduct_mulVec_pos hx.2
  have h₂ := hp.dotProduct_mulVec_pos hx.2
  rw [sub_mulVec, one_mulVec, hev, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h₁
  rw [add_mulVec, one_mulVec, hev, dotProduct_add, dotProduct_smul, smul_eq_mul] at h₂
  have hn : 0 < star x ⬝ᵥ x := by linarith
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_right _ hn.le
    linarith
  · apply lt_of_mul_lt_mul_right _ hn.le
    linarith

open scoped Matrix.Norms.Operator NNReal in
theorem P_spectralRadius (ht : 0 < t) (hhalf : t < 1/2) : spectralRadius ℝ (P t) < 1 := by
  have h : (spectrum ℝ (P t)).Nonempty :=
    ⟨_, (P_hermitian t).eigenvalues_mem_spectrum_real 0⟩
  have hb (x : ℝ) (hx : x ∈ spectrum ℝ (P t)) : ‖x‖₊ < (1 : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
    exact P_bounds ht hhalf hx
  simpa using spectrum.spectralRadius_lt_of_forall_lt_of_nonempty h hb

private theorem den4 (ht : 0 < t) (hhalf : t < 1/2) : 0 < 1 - 4*t^2 := by
  nlinarith [mul_pos (sub_pos.mpr hhalf) (show 0 < 1/2+t by linarith)]

private theorem den1 (ht : 0 < t) (hhalf : t < 1/2) : 0 < 1 - t^2 := by
  nlinarith [den4 ht hhalf]

theorem denominator_pos (ht : 0 < t) (hhalf : t < 1/2) : 0 < D t :=
  mul_pos (den4 ht hhalf) (den1 ht hhalf)

/-- Numerator of the full inverse. -/
def numerator (t : ℝ) : Four :=
  !![1-3*t^2, Real.sqrt 2*t*(1-2*t^2), Real.sqrt 2*t^2, 2*t^3;
     Real.sqrt 2*t*(1-2*t^2), 1-2*t^2, t, Real.sqrt 2*t^2;
     Real.sqrt 2*t^2, t, 1-2*t^2, Real.sqrt 2*t*(1-2*t^2);
     2*t^3, Real.sqrt 2*t^2, Real.sqrt 2*t*(1-2*t^2), 1-3*t^2]

theorem det_K (t : ℝ) : (K t).det = D t := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [K, D, Fin.succAbove]
  ring_nf
  have hp : Real.sqrt 2 ^ 4 = 4 := by
    rw [show 4 = 2*2 by rfl, pow_mul, sqrt2_sq]
    norm_num
  simp only [sqrt2_sq, hp]
  ring

theorem numerator_identity (t : ℝ) : K t * numerator t = D t • (1 : Four) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, K, numerator, Matrix.one_apply, D] <;>
    ring_nf <;> simp only [sqrt2_sq] <;> ring

theorem K_inverse (ht : 0 < t) (hhalf : t < 1/2) : (K t)⁻¹ = (D t)⁻¹ • numerator t := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, numerator_identity, inv_smul_smul₀ (denominator_pos ht hhalf).ne']

/-- Product of the restricted covariances in vacuum units. -/
def block (t : ℝ) {n : ℕ} (A : Fin n → Fin 4) : Matrix (Fin n) (Fin n) ℝ :=
  ((K t)⁻¹).submatrix A A * (K t).submatrix A A

private theorem block_eq (ht : 0 < t) (hhalf : t < 1/2) {n : ℕ} (A : Fin n → Fin 4) :
    block t A = (D t)⁻¹ • ((numerator t).submatrix A A * (K t).submatrix A A) := by
  rw [block, K_inverse ht hhalf, Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.smul_mul]

def cut01 : Fin 2 → Fin 4 := ![0,1]
def cut02 : Fin 2 → Fin 4 := ![0,2]
def cut03 : Fin 2 → Fin 4 := ![0,3]
def cut0 : Fin 1 → Fin 4 := ![0]
def cut1 : Fin 1 → Fin 4 := ![1]
def cut2 : Fin 1 → Fin 4 := ![2]
def cut3 : Fin 1 → Fin 4 := ![3]

theorem block01 (ht : 0 < t) (hhalf : t < 1/2) :
    block t cut01 = (D t)⁻¹ • !![D t, Real.sqrt 2*t^3; 0,(1-2*t^2)^2] := by
  rw [block_eq ht hhalf]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [K, numerator, cut01, D] <;>
    ring_nf <;> simp only [sqrt2_sq] <;> ring

theorem block02 (ht : 0 < t) (hhalf : t < 1/2) :
    block t cut02 = (D t)⁻¹ • !![1-3*t^2, Real.sqrt 2*t^2; Real.sqrt 2*t^2,1-2*t^2] := by
  rw [block_eq ht hhalf]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [K, numerator, cut02]

theorem block03 (ht : 0 < t) (hhalf : t < 1/2) :
    block t cut03 = (D t)⁻¹ • !![1-3*t^2,2*t^3; 2*t^3,1-3*t^2] := by
  rw [block_eq ht hhalf]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [K, numerator, cut03]

private theorem charpoly_pair (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ)
    (htr : M.trace = x+y) (hdet : M.det = x*y) :
    M.charpoly = (X - C x) * (X - C y) := by
  rw [Matrix.charpoly_fin_two, htr, hdet, map_add, map_mul]
  ring

theorem charpoly01 (ht : 0 < t) (hhalf : t < 1/2) :
    (block t cut01).charpoly = (X - C 1) * (X - C (w t)) := by
  apply charpoly_pair
  · rw [block01 ht hhalf, Matrix.trace_fin_two]
    simp [w, (denominator_pos ht hhalf).ne', div_eq_inv_mul]
  · rw [block01 ht hhalf, Matrix.det_fin_two]
    simp [w, (denominator_pos ht hhalf).ne', div_eq_inv_mul]

theorem charpoly02 (ht : 0 < t) (hhalf : t < 1/2) :
    (block t cut02).charpoly = (X - C (p t)) * (X - C (q t)) := by
  have ha := (den4 ht hhalf).ne'
  have hb := (den1 ht hhalf).ne'
  have hp : p t = (D t)⁻¹ * (1-t^2) := by
    rw [p, D, mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one, one_div]
  have hq : q t = (D t)⁻¹ * (1-4*t^2) := by
    rw [q, D, mul_comm (1 - 4*t^2), mul_inv, mul_assoc, inv_mul_cancel₀ ha, mul_one, one_div]
  apply charpoly_pair
  · rw [block02 ht hhalf, Matrix.trace_fin_two]
    simp [hp, hq]
    ring
  · rw [block02 ht hhalf, Matrix.det_fin_two]
    simp [hp, hq]
    ring_nf
    simp only [sqrt2_sq]
    ring

theorem charpoly03 (ht : 0 < t) (hhalf : t < 1/2) :
    (block t cut03).charpoly = (X - C (r t)) * (X - C (s t)) := by
  apply charpoly_pair
  · rw [block03 ht hhalf, Matrix.trace_fin_two]
    simp [r, s, div_eq_inv_mul]
    ring
  · rw [block03 ht hhalf, Matrix.det_fin_two]
    simp [r, s, div_eq_inv_mul]
    ring

theorem charpoly0 (ht : 0 < t) (hhalf : t < 1/2) :
    (block t cut0).charpoly = X - C (u t) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, block_eq ht hhalf]
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one]
  simp [K, numerator, cut0, u, div_eq_inv_mul]

theorem charpoly1 (ht : 0 < t) (hhalf : t < 1/2) :
    (block t cut1).charpoly = X - C (v t) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, block_eq ht hhalf]
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one]
  simp [K, numerator, cut1, v, div_eq_inv_mul]

theorem charpoly2 (ht : 0 < t) (hhalf : t < 1/2) :
    (block t cut2).charpoly = X - C (v t) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, block_eq ht hhalf]
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one]
  simp [K, numerator, cut2, v, div_eq_inv_mul]

theorem charpoly3 (ht : 0 < t) (hhalf : t < 1/2) :
    (block t cut3).charpoly = X - C (u t) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, block_eq ht hhalf]
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one]
  simp [K, numerator, cut3, u, div_eq_inv_mul]

/-- Squared symplectic modes, with multiplicity, for the indicated cut. -/
def modes (t : ℝ) {n : ℕ} (A : Fin n → Fin 4) : Multiset ℝ := (block t A).charpoly.roots

theorem modes0 (ht : 0 < t) (hhalf : t < 1/2) :
    modes t cut0 = {u t} := by
  rw [modes, charpoly0 ht hhalf, roots_X_sub_C]

theorem modes1 (ht : 0 < t) (hhalf : t < 1/2) :
    modes t cut1 = {v t} := by
  rw [modes, charpoly1 ht hhalf, roots_X_sub_C]

theorem modes2 (ht : 0 < t) (hhalf : t < 1/2) :
    modes t cut2 = {v t} := by
  rw [modes, charpoly2 ht hhalf, roots_X_sub_C]

theorem modes3 (ht : 0 < t) (hhalf : t < 1/2) :
    modes t cut3 = {u t} := by
  rw [modes, charpoly3 ht hhalf, roots_X_sub_C]

theorem modes01 (ht : 0 < t) (hhalf : t < 1/2) :
    modes t cut01 = {1} + {w t} := by
  rw [modes, charpoly01 ht hhalf,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]

theorem modes02 (ht : 0 < t) (hhalf : t < 1/2) :
    modes t cut02 = {p t} + {q t} := by
  rw [modes, charpoly02 ht hhalf,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]

theorem modes03 (ht : 0 < t) (hhalf : t < 1/2) :
    modes t cut03 = {r t} + {s t} := by
  rw [modes, charpoly03 ht hhalf,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]


/-- All seven nontrivial modes lie strictly above the vacuum value. -/
theorem nontrivial_modes_gt_one (ht : 0 < t) (hhalf : t < 1/2) :
    1 < u t ∧ 1 < v t ∧ 1 < w t ∧ 1 < p t ∧ 1 < q t ∧ 1 < r t ∧ 1 < s t := by
  have hD := denominator_pos ht hhalf
  have h₄ := den4 ht hhalf
  have h₁ := den1 ht hhalf
  have h₂ : 0 < 1 - 2*t := by linarith
  have hs : D t < 1 - 3*t^2 - 2*t^3 := by
    apply sub_pos.mp
    rw [D, show 1 - 3*t^2 - 2*t^3 - (1 - 4*t^2)*(1 - t^2) =
      2*t^2*(1-2*t)*(1+t) by ring]
    positivity
  have hw : D t < (1 - 2*t^2)^2 := by
    unfold D
    nlinarith [sq_pos_of_pos ht]
  have hu : D t < 1 - 3*t^2 := by linarith only [hs, show 0 < t^3 by positivity]
  have hv : D t < 1 - 2*t^2 := by linarith only [hu, sq_nonneg t]
  have hr : D t < 1 - 3*t^2 + 2*t^3 := by linarith only [hu, show 0 < t^3 by positivity]
  simp only [u, v, w, p, q, r, s, lt_div_iff₀ hD, lt_div_iff₀ h₁, lt_div_iff₀ h₄,
    one_mul]
  exact ⟨hu, hv, hw, by linarith only [sq_pos_of_pos ht], by linarith only [sq_pos_of_pos ht],
    hr, hs⟩

def entropy (t : ℝ) (f : ℝ → ℝ) {n : ℕ} (A : Fin n → Fin 4) : ℝ :=
  ((modes t A).map f).sum

/-- Symmetric four-party form of tripartite information for a pure state. -/
def witness (t : ℝ) (f : ℝ → ℝ) :=
  entropy t f cut0 + entropy t f cut1 + entropy t f cut2 + entropy t f cut3 -
    entropy t f cut01 - entropy t f cut02 - entropy t f cut03

theorem witness_formula (ht : 0 < t) (hhalf : t < 1/2) (f : ℝ → ℝ) (h : f 1 = 0) :
    witness t f = 2 * f (u t) + 2 * f (v t) - f (w t) - f (p t) - f (q t) -
      f (r t) - f (s t) := by
  simp only [witness, entropy, modes0 ht hhalf, modes1 ht hhalf, modes2 ht hhalf,
    modes3 ht hhalf, modes01 ht hhalf, modes02 ht hhalf, modes03 ht hhalf,
    Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton, h]
  ring

#print axioms K_posDef
#print axioms P_hermitian
#print axioms P_nonneg
#print axioms P_spectralRadius
#print axioms det_K
#print axioms K_inverse
#print axioms nontrivial_modes_gt_one
#print axioms witness_formula

end
end WeakPath
