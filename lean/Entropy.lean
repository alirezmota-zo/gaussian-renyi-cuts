import Below
import Minor
import SpectrumProduct

/-! A single spectral definition works at every Rényi order. -/
noncomputable section
open GaussianLoops Matrix Finset
namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralEntropy (α : ℝ) (P : Matrix ι ι ℝ) {n : ℕ} (e : Fin n → ι) : ℝ :=
  let K := 1 - P
  let M := (K⁻¹).submatrix e e * K.submatrix e e
  (M.charpoly.roots.map (contribution α)).sum

/-- One family of weights works for every injective enumeration of every cut. -/
def Representable (α : ℝ) (P : Matrix ι ι ℝ) : Prop :=
  ∃ w : Finset ι → ℝ, (∀ R, 0 ≤ w R) ∧ ∀ {n : ℕ} (e : Fin n → ι), Function.Injective e →
    spectralEntropy α P e = ∑ R, w R * splitIndicator R (univ.image e)

theorem contribution_eq {α : ℝ} (hne : α ≠ 1) : contribution α = f α := by
  funext y
  simp only [contribution, mode, ite_eq_right hne, f]
  rw [show 1 + (Real.sqrt y - 1) / 2 = (Real.sqrt y + 1) / 2 by ring]

theorem two_log {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) :
    (s.map (contribution 2)).sum = Real.log s.prod / 2 := by
  rw [Real.log_multiset_prod (fun x hx => (hs x hx).ne')]
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    have h : contribution 2 x = Real.log x / 2 := by
      rw [contribution_eq (by norm_num : (2:ℝ) ≠ 1), f, Real.rpow_two, Real.rpow_two,
        show ((Real.sqrt x + 1) / 2)^2 - ((Real.sqrt x - 1) / 2)^2 = Real.sqrt x by ring]
      rw [Real.log_sqrt (hs x (Multiset.mem_cons_self x s)).le]
      ring
    specialize ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, h]
    ring

theorem two_eq_det {P : Matrix ι ι ℝ} (hp : Stable P) {n : ℕ} {e : Fin n → ι}
    (he : Function.Injective e) : spectralEntropy 2 P e = entropy₂ P (univ.image e) := by
  have hd := spectral_product (hp.1.inv.submatrix he) (hp.1.submatrix he)
  have hm := minor_det hp.1 he
  dsimp only at hm
  unfold spectralEntropy entropy₂ detRatio
  dsimp only
  rw [two_log hd.2, hd.1, hm, Real.log_sqrt (div_pos hp.1.det_pos (mul_pos
    (hp.1.submatrix (incl_injective _)).det_pos (hp.1.submatrix (incl_injective _)).det_pos)).le,
    ← inv_div (1 - P).det, Real.log_inv]
  ring

theorem at_two {P : Matrix ι ι ℝ} (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) :
    Representable 2 P := by
  refine ⟨edgeWeight P, edgeWeight_nonneg P hp, ?_⟩
  intro n e he
  rw [two_eq_det hs he, entropy_eq_splits P hs hp]

#print axioms two_eq_det
#print axioms at_two
end Quantum
end
