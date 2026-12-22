import QuantumLoops
import ThirdMoment
import Cost

/-! Summary of the verified statements. All entropies use natural logarithms.
The only input needed to interpret the spectral formula physically is the
Gaussian normal-mode description. For the cost theorem, Layout records the
boundary and distance hypotheses. The operational wire-cost equality is external. -/
open GaussianLoops Finset
namespace Quantum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectral_void {P : Matrix ι ι ℝ} (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j)
    {n : ℕ} {e : Fin n → ι} (he : Function.Injective e) :
    HasSum (fun c : {v : Counts ι // noCrossing v (univ.image e)} => sampleMass P c.val)
      (Real.exp (-spectralEntropy 2 P e)) := by
  rw [two_eq_det hs he, entropy₂, neg_neg, Real.exp_log
    (detRatio_pos hs (incl_injective _) (incl_injective _))]
  exact void_probability P hs hp _

theorem recover_entropies (L : Layout ι) {P Q : Matrix ι ι ℝ}
    (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (hd : ∀ i, P i i = 0)
    (ht : Stable Q) (hq : ∀ i j, 0 ≤ Q i j) (he : ∀ i, Q i i = 0)
    (h0 : atom P L.cost 0 = atom Q L.cost 0)
    (hpair : ∀ i j, i ≠ j → atom P L.cost (L.d {i,j}) = atom Q L.cost (L.d {i,j}))
    (α : ℝ) {n : ℕ} (e : Fin n → ι) :
    spectralEntropy α P e = spectralEntropy α Q e := by
  rw [L.injective hs hp hd ht hq he h0 hpair]

#print axioms sharp_four
#print axioms unique_order
#print axioms spectral_void
#print axioms Layout.recover
#print axioms recover_entropies
#print axioms three_eq_det
end Quantum
