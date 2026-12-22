import Walks

/-!
# Complementary principal minors and squared modes

The determinant of the product defining the squared modes of a cut equals
the determinant ratio used in its loop expansion. The argument includes
both the empty and the full cut.
-/

namespace GaussianLoops
open Matrix Finset

/-- Jacobi's complementary minor identity in block form. Keeping only the
first block row of the inverse and filling the second row from the identity
gives an upper triangular block matrix. Multiplication by the original matrix
makes it lower triangular, so both determinants factor. -/
private theorem block_minor {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M K : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (h : M * K = 1) : M.toBlocks₁₁.det * K.det = K.toBlocks₂₂.det := by
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks K, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at h
  have hb : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 (1 : Matrix β β ℝ) * K =
      fromBlocks (1 : Matrix α α ℝ) 0 K.toBlocks₂₁ K.toBlocks₂₂ := by
    conv_lhs =>
      rhs
      rw [← fromBlocks_toBlocks K]
    rw [fromBlocks_multiply, h.1, h.2.1]
    simp
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one,
    mul_one, one_mul] using congrArg Matrix.det hb

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

/-- An inverse principal minor times the full determinant gives the
complementary principal minor. Only nonsingularity is needed. -/
theorem principal_inv_det (hk : K.det ≠ 0) (A : Finset ι) :
    ((K⁻¹).submatrix (incl A) (incl A)).det * K.det =
      (K.submatrix (incl Aᶜ) (incl Aᶜ)).det := by
  let E : ↥A ⊕ ↥(Aᶜ) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl ↥A)
      (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ A))
  have h : (K⁻¹).submatrix E E * K.submatrix E E = 1 := by
    rw [submatrix_mul_equiv, nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hk),
      submatrix_one_equiv]
  have hd := block_minor h
  rw [det_submatrix_equiv_self] at hd
  exact hd

/-- An arbitrary enumeration of the chosen sites produces exactly the ratio
of the two principal determinants to the full determinant. -/
theorem minor_det (hk : K.PosDef) {n : ℕ} {e : Fin n → ι} (he : Function.Injective e) :
    let A := Finset.univ.image e
    ((K⁻¹).submatrix e e * K.submatrix e e).det =
      ((K.submatrix (incl A) (incl A)).det * (K.submatrix (incl Aᶜ) (incl Aᶜ)).det) / K.det := by
  intro A
  let f : Fin n → ↥A := fun i => ⟨e i, mem_image_of_mem e (mem_univ i)⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => he (congrArg Subtype.val h)
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩
  have reindex (M : Matrix ι ι ℝ) :
      (M.submatrix e e).det = (M.submatrix (incl A) (incl A)).det :=
    det_submatrix_equiv_self (Equiv.ofBijective f hf) (M.submatrix (incl A) (incl A))
  rw [det_mul, reindex, reindex, eq_div_iff hk.det_pos.ne', mul_comm _ (K.submatrix _ _).det,
    mul_assoc, principal_inv_det hk.det_pos.ne']

end GaussianLoops

#print axioms GaussianLoops.principal_inv_det
#print axioms GaussianLoops.minor_det
