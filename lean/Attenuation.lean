import Minor
import Mathlib.Tactic.Abel

/-!
# Attenuating a cut

The determinant ratio after multiplying the entries crossing a cut by c
is a characteristic determinant of its squared mode matrix. The proof
uses block multiplication and holds for every real c, including zero.
-/

namespace GaussianLoops
open Matrix Finset

/-- Scale precisely the entries joining opposite sides of the cut. -/
def attenuate {ι : Type*} [DecidableEq ι] (A : Finset ι) (c : ℝ) (K : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  fun i j => if (i ∈ A ↔ j ∈ A) then K i j else c * K i j

/-- Keep the first block row of the inverse, scaling its off-diagonal
block by c, and use the second block row of the identity. Multiplying
the attenuated matrix by this triangular matrix cancels the upper right
block without dividing by c. -/
private theorem attenuate_blocks {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M K : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (h : M * K = 1) (c : ℝ) :
    M.toBlocks₁₁.det *
      (fromBlocks K.toBlocks₁₁ (c • K.toBlocks₁₂) (c • K.toBlocks₂₁) K.toBlocks₂₂).det =
      (c^2 • (1 : Matrix α α ℝ) + (1-c^2) • (M.toBlocks₁₁ * K.toBlocks₁₁)).det *
        K.toBlocks₂₂.det := by
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks K, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at h
  have hb : fromBlocks M.toBlocks₁₁ (c • M.toBlocks₁₂) 0 (1 : Matrix β β ℝ) *
      fromBlocks K.toBlocks₁₁ (c • K.toBlocks₁₂) (c • K.toBlocks₂₁) K.toBlocks₂₂ =
      fromBlocks (c^2 • (1 : Matrix α α ℝ) + (1-c^2) • (M.toBlocks₁₁ * K.toBlocks₁₁))
        0 (c • K.toBlocks₂₁) K.toBlocks₂₂ := by
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, ?_, by simp, by simp⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two,
        ← h.1, smul_add, sub_smul, one_smul]
      abel
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h.2.1, smul_zero]
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one,
    mul_one] using congrArg Matrix.det hb

/-- Determinant ratio for a cut in a positive definite matrix. -/
theorem attenuate_det {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hk : K.PosDef) (A : Finset ι) (c : ℝ) :
    (attenuate A c K).det / K.det =
      (c^2 • (1 : Matrix ↥A ↥A ℝ) +
        (1-c^2) • ((K⁻¹).submatrix (incl A) (incl A) * K.submatrix (incl A) (incl A))).det := by
  let E : ↥A ⊕ ↥(Aᶜ) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl ↥A)
      (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ A))
  have h : (K⁻¹).submatrix E E * K.submatrix E E = 1 := by
    rw [submatrix_mul_equiv, nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hk.det_pos.ne'),
      submatrix_one_equiv]
  let B := K.submatrix E E
  have he : (attenuate A c K).submatrix E E =
      fromBlocks B.toBlocks₁₁ (c • B.toBlocks₁₂) (c • B.toBlocks₂₁) B.toBlocks₂₂ := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j)
    · change attenuate A c K i.val j.val = K i.val j.val
      simp [attenuate, i.property, j.property]
    · change attenuate A c K i.val j.val = c * K i.val j.val
      simp [attenuate, i.property, Finset.mem_compl.mp j.property]
    · change attenuate A c K i.val j.val = c * K i.val j.val
      simp [attenuate, Finset.mem_compl.mp i.property, j.property]
    · change attenuate A c K i.val j.val = K i.val j.val
      simp [attenuate, Finset.mem_compl.mp i.property, Finset.mem_compl.mp j.property]
  rw [div_eq_iff hk.det_pos.ne']
  apply mul_left_cancel₀ (hk.inv.submatrix (incl_injective A)).det_pos.ne'
  rw [mul_left_comm _ _ K.det, principal_inv_det hk.det_pos.ne',
    ← det_submatrix_equiv_self E (attenuate A c K), he]
  exact attenuate_blocks h c

end GaussianLoops

#print axioms GaussianLoops.attenuate_det
