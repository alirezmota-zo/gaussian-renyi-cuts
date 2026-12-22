import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order

/-!
# The real spectrum of a product of two positive definite matrices

The product need not be symmetric. Factoring M as BᵀB with B invertible
and cycling the characteristic polynomial gives the positive definite
matrix BNBᵀ. In particular every root is real and positive, and the product
over real roots counts all eigenvalues with their multiplicities.
-/

namespace GaussianLoops

open Matrix MatrixOrder

theorem spectral_product {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hm : M.PosDef) (hn : N.PosDef) :
    (M * N).charpoly.roots.prod = (M * N).det ∧
    ∀ x ∈ (M * N).charpoly.roots, 0 < x := by
  obtain ⟨B, hB, hM⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hm.isStrictlyPositive
  have hpos : (B * N * star B).PosDef := hB.posDef_star_right_conjugate_iff.mpr hn
  have heq : (M * N).charpoly = (B * N * star B).charpoly := by
    rw [hM, Matrix.mul_assoc, charpoly_mul_comm]
  constructor
  · apply Eq.symm
    apply det_eq_prod_roots_charpoly_of_splits
    rw [heq]
    exact hpos.isHermitian.splits_charpoly
  · rw [heq, hpos.isHermitian.roots_charpoly_eq_eigenvalues]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    simpa using hpos.eigenvalues_pos i

end GaussianLoops

#print axioms GaussianLoops.spectral_product
