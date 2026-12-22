import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An explicit four-oscillator covariance calculation

We prove all matrix and spectral claims directly over the reals. The
quadratic form is positive by completing squares. The original couplings
and the sign-reversed ones have the same squares, which also bounds the
spectrum of P between −1 and 1.

For each cut we compute the product (K⁻¹)ₐ Kₐ and take the multiset of
roots of its characteristic polynomial. In this file the entropy means
the sum of a given function on that multiset. Identification with the
entropy of a reduced quantum state uses the Gaussian entropy formula.
-/

namespace Oscillators
open Matrix Polynomial
noncomputable section

abbrev Four := Matrix (Fin 4) (Fin 4) ℝ

def chain (s t : ℝ) : Four :=
  !![1, -s, 0, 0;
    -s,  1, -t, 0;
     0, -t, 1, -s;
     0,  0, -s, 1]

def a : ℝ := Real.sqrt (2/3)
def b : ℝ := Real.sqrt (1/18)
def K : Four := chain a b
def P : Four := 1 - K

theorem a_sq : a^2 = 2/3 := Real.sq_sqrt (by norm_num)
theorem b_sq : b^2 = 1/18 := Real.sq_sqrt (by norm_num)

/-- The same square completion works for either sign at each coupling. -/
theorem factorization {s t : ℝ} (hs : s^2 = 2/3) (ht : t^2 = 1/18) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ (chain s t *ᵥ x) =
    (x 0 - s*x 1)^2 + 1/3*(x 1-3*t*x 2)^2 + 5/6*(x 2 - 6/5*s*x 3)^2 + 1/5*(x 3)^2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, chain]
  linear_combination -(x 1 ^ 2 + 6/5*x 3^2) * hs - 3*x 2^2 * ht

theorem chain_posDef {s t : ℝ} (hs : s^2 = 2/3) (ht : t^2 = 1/18) : (chain s t).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · apply IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [chain]
  · intro x hx
    rw [factorization hs ht]
    by_contra! h
    have h₀ := sq_nonneg (x 0 - s*x 1)
    have h₁ := sq_nonneg (x 1-3*t*x 2)
    have h₂ := sq_nonneg (x 2 - 6/5*s*x 3)
    have h₃ := sq_nonneg (x 3)
    have z₀ : x 0 - s*x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have z₁ : x 1-3*t*x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have z₂ : x 2 - 6/5*s*x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    have z₃ : x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    simp [z₃] at z₂
    simp [z₂] at z₁
    simp [z₁] at z₀
    apply hx
    funext i
    fin_cases i <;> simp [z₀,z₁,z₂,z₃]

theorem K_posDef : K.PosDef := chain_posDef a_sq b_sq

theorem P_nonneg (i j : Fin 4) : 0 ≤ P i j := by
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  fin_cases i <;> fin_cases j <;> simp [P, K, chain, ha, hb]

/-- Positivity of both I−P and I+P bounds each eigenvalue strictly. -/
theorem P_bounds {r : ℝ} (h : r ∈ spectrum ℝ P) : |r| < 1 := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have hev : P *ᵥ x = r • x := hx.apply_eq_smul
  have hm : (1 - P).PosDef := by simpa [P] using K_posDef
  have hp : (1 + P).PosDef := by
    have he : 1 + P = chain (-a) (-b) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [P, K, chain, Matrix.one_apply]
    rw [he]
    exact chain_posDef (by simpa only [neg_sq] using a_sq) (by simpa only [neg_sq] using b_sq)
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

theorem P_hermitian : P.IsHermitian := isHermitian_one.sub K_posDef.isHermitian

open scoped Matrix.Norms.Operator NNReal in
theorem P_spectralRadius : spectralRadius ℝ P < 1 := by
  have h : (spectrum ℝ P).Nonempty := ⟨_, P_hermitian.eigenvalues_mem_spectrum_real 0⟩
  have hb (r : ℝ) (hr : r ∈ spectrum ℝ P) : ‖r‖₊ < (1 : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
    exact P_bounds hr
  simpa using spectrum.spectralRadius_lt_of_forall_lt_of_nonempty h hb

/-- A candidate inverse, verified on the full matrix before restricting to any cut. -/
def covariance : Four :=
  !![5, 6*a, 18*a*b, 12*b;
     6*a, 6, 18*b, 18*a*b;
     18*a*b, 18*b, 6, 6*a;
     12*b, 18*a*b, 6*a, 5]

theorem K_inverse : K⁻¹ = covariance := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, K, chain, covariance, Matrix.one_apply] <;>
    ring_nf <;> simp only [a_sq, b_sq] <;> ring

/-- Matrix product of the two restricted covariance blocks in vacuum units. -/
def block {n : ℕ} (A : Fin n → Fin 4) : Matrix (Fin n) (Fin n) ℝ :=
  (K⁻¹).submatrix A A * K.submatrix A A

def cut01 : Fin 2 → Fin 4 := ![0,1]
def cut02 : Fin 2 → Fin 4 := ![0,2]
def cut1 : Fin 1 → Fin 4 := ![1]
def cut2 : Fin 1 → Fin 4 := ![2]

theorem block01 : block cut01 = !![1,a;0,2] := by
  rw [block, K_inverse]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [K, chain, covariance, cut01] <;>
    ring_nf <;> simp only [a_sq] <;> ring

theorem block02 : block cut02 = !![5,18*a*b;18*a*b,6] := by
  rw [block, K_inverse]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [K, chain, covariance, cut02]

theorem charpoly01 : (block cut01).charpoly = (X - C 1) * (X - C 2) := by
  rw [block01, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num
  simp only [map_ofNat]
  ring

theorem charpoly02 : (block cut02).charpoly = (X - C 2) * (X - C 9) := by
  have hd : (block cut02).det = 18 := by
    rw [block02, Matrix.det_fin_two]
    norm_num
    ring_nf
    rw [a_sq, b_sq]
    norm_num
  have ht : (block cut02).trace = 11 := by
    rw [block02, Matrix.trace_fin_two]
    norm_num
  rw [Matrix.charpoly_fin_two, hd, ht]
  simp only [map_ofNat]
  ring

theorem charpoly1 : (block cut1).charpoly = X - C 6 := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, block, K_inverse]
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  norm_num [K, chain, covariance, cut1]

theorem charpoly2 : (block cut2).charpoly = X - C 6 := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, block, K_inverse]
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  norm_num [K, chain, covariance, cut2]

def modes {n : ℕ} (A : Fin n → Fin 4) : Multiset ℝ := (block A).charpoly.roots

theorem modes01 : modes cut01 = {1} + {2} := by
  rw [modes, charpoly01, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]

theorem modes02 : modes cut02 = {2} + {9} := by
  rw [modes, charpoly02, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]

theorem modes1 : modes cut1 = {6} := by rw [modes, charpoly1, roots_X_sub_C]
theorem modes2 : modes cut2 = {6} := by rw [modes, charpoly2, roots_X_sub_C]

/-- The entropy supplied by an arbitrary single-mode functional f. -/
def entropy (f : ℝ → ℝ) {n : ℕ} (A : Fin n → Fin 4) : ℝ :=
  ((modes A).map f).sum

def witness (f : ℝ → ℝ) :=
  entropy f cut01 + entropy f cut02 - entropy f cut1 - entropy f cut2

theorem witness_formula (f : ℝ → ℝ) :
    witness f = f 1 + 2 * f 2 + f 9 - 2 * f 6 := by
  simp only [witness, entropy, modes01, modes02, modes1, modes2, Multiset.map_add,
    Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
  ring

theorem witness_reduced (f : ℝ → ℝ) (h : f 1 = 0) :
    witness f = 2 * f 2 + f 9 - 2 * f 6 := by rw [witness_formula, h, zero_add]

/-- The logarithmic mode function, corresponding to Rényi order two,
saturates the four-cut inequality. -/
theorem log_witness_zero : witness (fun y => Real.log y / 2) = 0 := by
  rw [witness_reduced _ (by simp)]
  have h₉ : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  have h₆ : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h₆,h₉]
  ring

#print axioms K_posDef
#print axioms P_nonneg
#print axioms P_bounds
#print axioms P_spectralRadius
#print axioms K_inverse
#print axioms witness_formula
#print axioms witness_reduced
#print axioms log_witness_zero

end
end Oscillators
