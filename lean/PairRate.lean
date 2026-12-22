import Walks
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Two-site loop intensities recover the normalized interactions. -/
noncomputable section
namespace GaussianLoops
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

private theorem confined {α : Type*} [Fintype α] [DecidableEq α] {e : α → ι}
    (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (he : Function.Injective e)
    (S : Finset ι) (hS : ∀ x, x ∈ S ↔ ∃ a, e a = x) :
    (∑ R : Finset ι, if R ⊆ S then edgeWeight P R else 0) =
      -Real.log (1 - P.submatrix e e).det / 2 := by
  have h := hasSum_observable P hs hp (fun R => if R ⊆ S then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  refine h.unique ((hasSum_mass (hs.principal he)).congr_fun ?_)
  exact fun n => (mass_in_block P he hS n).symm

theorem no_small (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (hd : ∀ i, P i i = 0)
    {R : Finset ι} (h : R.card < 2) : edgeWeight P R = 0 := by
  by_cases hz : R = ∅
  · subst R
    simp [edgeWeight, layer, visited]
  have h1 : R.card = 1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hz); omega
  obtain ⟨i,hi⟩ := card_eq_one.mp h1
  subst R
  have h := confined (e := fun _ : Fin 1 => i) hs hp
    (by intro a b _; exact Subsingleton.elim _ _) {i} (by simp [eq_comm])
  rw [Matrix.det_fin_one] at h
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, submatrix_apply, hd, sub_zero, Real.log_one,
    neg_zero, zero_div] at h
  have hr : edgeWeight P {i} ≤ 0 := by
    rw [← h]
    exact le_trans (by simp : edgeWeight P {i} ≤ if ({i} : Finset ι) ⊆ {i} then
      edgeWeight P {i} else 0) (single_le_sum (f := fun R : Finset ι => if R ⊆ {i} then edgeWeight P R else 0)
      (fun R _ => by split; exact edgeWeight_nonneg P hp R; exact le_rfl) (mem_univ {i}))
  exact le_antisymm hr (edgeWeight_nonneg P hp _)

theorem pair_det (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (hd : ∀ i, P i i = 0)
    {i j : ι} (hij : i ≠ j) :
    edgeWeight P {i,j} = -Real.log (1 - (P i j)^2) / 2 ∧ 0 < 1 - (P i j)^2 := by
  let e : Fin 2 → ι := ![i,j]
  have he : Function.Injective e := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [e, hij, hij.symm]
  have him : ∀ x, x ∈ ({i,j} : Finset ι) ↔ ∃ a, e a = x := by
    intro x
    simp [Fin.exists_fin_two, e, eq_comm]
  have h := confined hs hp he {i,j} him
  have sym : P j i = P i j := by simpa using hs.hermitian.apply i j
  have det : (1 - P.submatrix e e).det = 1 - (P i j)^2 := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, submatrix_apply]
    simp [e, hd, sym, sq]
  rw [det, sum_eq_single ({i,j} : Finset ι)] at h
  · rw [ite_eq_left (Subset.refl _)] at h
    exact ⟨h, det ▸ (hs.principal he).1.det_pos⟩
  · intro R _ hne
    split
    · rename_i hr
      have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hr,hne⟩)
      rw [show ({i,j} : Finset ι).card = 2 by simp [hij]] at hl
      exact no_small hs hp hd hl
    · rfl
  · simp

theorem pair_recovery (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (hd : ∀ i, P i i = 0)
    {i j : ι} (hij : i ≠ j) :
    Real.sqrt (1 - Real.exp (-2 * edgeWeight P {i,j})) = P i j := by
  obtain ⟨h,hpos⟩ := pair_det hs hp hd hij
  rw [h, show -2 * (-Real.log (1 - (P i j)^2)/2) = Real.log (1 - (P i j)^2) by ring,
    Real.exp_log hpos, sub_sub_cancel, Real.sqrt_sq (hp i j)]

#print axioms pair_recovery
end GaussianLoops
end
