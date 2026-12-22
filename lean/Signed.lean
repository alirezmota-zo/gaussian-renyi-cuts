import Entropy
import Facets

/-!
# A signed four-cycle outside the nonnegative cut cone

With one negative edge the symmetric coupling still satisfies the strict
spectral bound. Its order-two tripartite information is log(8/9). For a
nonnegative cut representation this number would have to be the weight
shared by all four sites.
-/

noncomputable section
namespace SignedCycle
open Matrix Finset GaussianLoops Quantum

/-- The two off-diagonal blocks are a two-by-two Hadamard matrix divided by two. -/
def P : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1/2, 1/2;
     0, 0, 1/2, -1/2;
     1/2, 1/2, 0, 0;
     1/2, -1/2, 0, 0]

theorem zero_diag (i : Fin 4) : P i i = 0 := by
  fin_cases i <;> rfl

theorem hermitian : P.IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [P]

theorem square : P * P = (1/2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem stable : Stable P := by
  apply (stable_iff hermitian).mpr
  intro i
  let μ := hermitian.eigenvalues i
  have h : μ ∈ spectrum ℝ P := hermitian.eigenvalues_mem_spectrum_real i
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have he : P *ᵥ x = μ • x := hx.apply_eq_smul
  have hm : μ * μ = 1/2 := by
    apply smul_left_injective ℝ hx.2
    change (μ * μ) • x = (1/2 : ℝ) • x
    rw [← smul_smul, ← he, ← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec, square,
      Matrix.smul_mulVec, one_mulVec]
  change |μ| < 1
  rw [abs_lt]
  constructor <;> nlinarith

theorem inverse : (1 - P)⁻¹ = (2 : ℝ) • (1 + P) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, sub_mul, one_mul, mul_add, mul_one, square, add_comm 1 P,
    add_sub_add_left_eq_sub, smul_sub, smul_smul]
  norm_num [two_smul]

/-- Evaluate the spectral definition by multiplying the two principal
determinants. This step uses positive definiteness alone. -/
private theorem entropy_det {n : ℕ} {e : Fin n → Fin 4} (he : Function.Injective e) :
    spectralEntropy 2 P e = Real.log
      ((((2 : ℝ) • (1 + P)).submatrix e e).det * ((1 - P).submatrix e e).det) / 2 := by
  have hs := spectral_product (stable.1.inv.submatrix he) (stable.1.submatrix he)
  unfold spectralEntropy
  dsimp only
  rw [two_log hs.2, hs.1, Matrix.det_mul, inverse]

theorem single (i : Fin 4) : spectralEntropy 2 P ![i] = Real.log 2 / 2 := by
  rw [entropy_det (fun _ _ _ => Subsingleton.elim _ _), det_fin_one, det_fin_one]
  simp [zero_diag]

private theorem pair_injective {i j : Fin 4} (hij : i ≠ j) :
    Function.Injective (![i,j] : Fin 2 → Fin 4) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [hij, Ne.symm hij]

theorem pair {i j : Fin 4} (hij : i ≠ j) :
    spectralEntropy 2 P ![i,j] = Real.log (2 * (1 - (P i j)^2)) := by
  have hji : P j i = P i j := by simpa using hermitian.apply i j
  rw [entropy_det (pair_injective hij), det_fin_two, det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), zero_diag, hji, smul_eq_mul]
  calc
    _ = Real.log ((2 * (1 - (P i j)^2))^2) / 2 := by
      congr 2
      ring
    _ = _ := by
      rw [Real.log_pow]
      push_cast
      ring

/-- Tripartite information in its complement-symmetric form for a pure state. -/
def tripartite : ℝ :=
  spectralEntropy 2 P ![0] + spectralEntropy 2 P ![1] +
  spectralEntropy 2 P ![2] + spectralEntropy 2 P ![3] -
  spectralEntropy 2 P ![0,1] - spectralEntropy 2 P ![0,2] - spectralEntropy 2 P ![0,3]

theorem tripartite_eq_log : tripartite = Real.log (8/9) := by
  unfold tripartite
  rw [single, single, single, single, pair (by decide : (0 : Fin 4) ≠ 1),
    pair (by decide : (0 : Fin 4) ≠ 2), pair (by decide : (0 : Fin 4) ≠ 3)]
  have he : Real.log (8/9) = Real.log 2 - 2 * Real.log (3/2) := by
    rw [show (8/9 : ℝ) = 2 / (3/2)^2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [he]
  norm_num [P]
  ring

theorem tripartite_neg : tripartite < 0 := by
  rw [tripartite_eq_log]
  exact Real.log_neg (by norm_num) (by norm_num)

/-- Stability alone does not suffice for an order-two representation. -/
theorem not_representable : ¬ Quantum.Representable 2 P := by
  rintro ⟨w, hw, h⟩
  have g := tripartite_neg
  have h1 (i : Fin 4) : spectralEntropy 2 P ![i] = profile w {i} := by
    simpa only [profile, show (@univ (Fin 1) _) = {0} by decide, image_singleton,
      Matrix.cons_val_zero] using h ![i] (fun _ _ _ => Subsingleton.elim _ _)
  have h2 (i j : Fin 4) (hij : i ≠ j) : spectralEntropy 2 P ![i,j] = profile w {i,j} := by
    simpa only [profile, univ_fin2, image_insert, image_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h ![i,j] (pair_injective hij)
  rw [tripartite, h1, h1, h1, h1, h2 0 1 (by decide), h2 0 2 (by decide),
    h2 0 3 (by decide)] at g
  exact (tripartite_nonneg hw).not_gt g

end SignedCycle
end

#print axioms SignedCycle.stable
#print axioms SignedCycle.tripartite_eq_log
#print axioms SignedCycle.not_representable
