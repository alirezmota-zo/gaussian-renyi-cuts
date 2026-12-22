import Attenuation
import Entropy

/-!
# Third Rényi entropy from half-strength couplings

Evaluating a split characteristic polynomial gives the product over the
squared modes of a cut, counted with multiplicity. Halving the couplings
across the cut selects the factor appearing in the third moment.
-/

open Matrix Finset

namespace GaussianLoops
open MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Affine changes of a matrix with split characteristic polynomial
act on every root, retaining multiplicities. -/
theorem det_affine_of_splits {M : Matrix ι ι ℝ} (hs : M.charpoly.Splits) (a b : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • M).det =
      (M.charpoly.roots.map (fun y => a + b * y)).prod := by
  have hc : M.charpoly.roots.card = Fintype.card ι :=
    hs.natDegree_eq_card_roots.symm.trans (charpoly_natDegree_eq_dim M)
  by_cases hb : b = 0
  · simp [hb, hc, Multiset.prod_replicate]
  let t := a / (-b)
  have ht : -b * t = a := mul_div_cancel₀ a (neg_ne_zero.mpr hb)
  have hmat : a • (1 : Matrix ι ι ℝ) + b • M = (-b) • (Matrix.scalar ι t - M) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_sub, smul_smul, ht,
      neg_smul, sub_neg_eq_add]
  have hf : (fun y : ℝ => a + b * y) = fun y => -b * (t - y) := by
    funext y
    rw [mul_sub, ht, neg_mul, sub_neg_eq_add]
  rw [hmat, det_smul, ← eval_charpoly, hs.eval_eq_prod_roots_of_monic M.charpoly_monic,
    hf, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc]

/-- A product of two positive definite real matrices has a split
characteristic polynomial, even when the product is asymmetric. -/
private theorem product_splits {M N : Matrix ι ι ℝ} (hm : M.PosDef) (hn : N.PosDef) :
    (M * N).charpoly.Splits := by
  obtain ⟨B, hB, hM⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hm.isStrictlyPositive
  have hpos : (B * N * star B).PosDef := hB.posDef_star_right_conjugate_iff.mpr hn
  rw [hM, Matrix.mul_assoc, charpoly_mul_comm]
  exact hpos.isHermitian.splits_charpoly

variable {K : Matrix ι ι ℝ}

/-- Full product formula for any real attenuation factor. -/
theorem attenuate_product (hk : K.PosDef) (A : Finset ι) (c : ℝ) :
    (attenuate A c K).det / K.det =
      (((K⁻¹).submatrix (incl A) (incl A) * K.submatrix (incl A) (incl A)).charpoly.roots.map
        (fun y => c^2 + (1-c^2) * y)).prod := by
  rw [attenuate_det hk]
  exact det_affine_of_splits
    (product_splits (hk.inv.submatrix (incl_injective A)) (hk.submatrix (incl_injective A))) _ _

/-- At half strength, the determinant ratio is the product of the
reciprocal third moments of the individual modes. -/
theorem third_product (hk : K.PosDef) (A : Finset ι) :
    (attenuate A (1/2) K).det / K.det =
      (((K⁻¹).submatrix (incl A) (incl A) * K.submatrix (incl A) (incl A)).charpoly.roots.map
        (fun y => (1 + 3*y) / 4)).prod := by
  rw [attenuate_product hk]
  congr 2
  funext y
  ring

/-- Scalar third-moment identity in the squared-mode convention. -/
theorem third_scalar {y : ℝ} (hy : 0 < y) :
    let n := (Real.sqrt y - 1) / 2
    (1 + n)^3 - n^3 = (1 + 3*y) / 4 := by
  dsimp only
  calc
    _ = (1 + 3 * (Real.sqrt y)^2) / 4 := by ring
    _ = _ := by rw [Real.sq_sqrt hy.le]

/-- Replacing a cut by an injective enumeration preserves its whole
characteristic polynomial. -/
theorem cut_charpoly (K : Matrix ι ι ℝ) {n : ℕ} {e : Fin n → ι} (he : Function.Injective e) :
    let A := Finset.univ.image e
    ((K⁻¹).submatrix e e * K.submatrix e e).charpoly =
      ((K⁻¹).submatrix (incl A) (incl A) * K.submatrix (incl A) (incl A)).charpoly := by
  intro A
  let f : Fin n → ↥A := fun i => ⟨e i, mem_image_of_mem e (mem_univ i)⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => he (congrArg Subtype.val h)
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩
  let E := Equiv.ofBijective f hf
  have reindex (M : Matrix ι ι ℝ) :
      M.submatrix e e = (M.submatrix (incl A) (incl A)).submatrix E E := rfl
  rw [reindex K⁻¹, reindex K, submatrix_mul_equiv]
  simpa only [Matrix.reindex_apply, Equiv.symm_symm] using
    (charpoly_reindex E.symm
      ((K⁻¹).submatrix (incl A) (incl A) * K.submatrix (incl A) (incl A)))

end GaussianLoops

namespace Quantum
open GaussianLoops

theorem three_log {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) :
    (s.map (contribution 3)).sum = Real.log (s.map (fun y => (1 + 3*y) / 4)).prod / 2 := by
  rw [Real.log_multiset_prod (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    have := hs x hx
    positivity)]
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    have h : contribution 3 x = Real.log ((1 + 3*x) / 4) / 2 := by
      have hpow (a : ℝ) : a ^ (3 : ℝ) = a ^ (3 : ℕ) := by simp
      unfold contribution mode
      rw [ite_eq_right (by norm_num : (3 : ℝ) ≠ 1), hpow, hpow,
        third_scalar (hs x (Multiset.mem_cons_self x s))]
      norm_num
    specialize ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, h]
    ring

/-- Order-three entropy is half the logarithm of the determinant ratio
obtained by halving the precision entries across the cut. -/
theorem three_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hp : Stable P) {n : ℕ} {e : Fin n → ι} (he : Function.Injective e) :
    spectralEntropy 3 P e =
      Real.log ((attenuate (univ.image e) (1/2) (1 - P)).det / (1 - P).det) / 2 := by
  have hs := (spectral_product (hp.1.inv.submatrix he) (hp.1.submatrix he)).2
  unfold spectralEntropy
  dsimp only
  rw [three_log hs, cut_charpoly (1 - P) he, third_product hp.1]

end Quantum

#print axioms GaussianLoops.attenuate_product
#print axioms GaussianLoops.third_product
#print axioms GaussianLoops.third_scalar
#print axioms Quantum.three_eq_det
