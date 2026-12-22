import QuantumLoops
import ThirdMoment
import Sampling
import Signed

/-! Rényi cut classification and simultaneous spectral void probabilities. -/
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

/-- Without the sign constraint there is no universal order, even on four sites. -/
theorem unrestricted {α : ℝ} (ha : 0 < α) :
    ¬ (∀ P : Matrix (Fin 4) (Fin 4) ℝ, Stable P → Representable α P) := by
  intro h
  have he : α = 2 := (sharp_four ha).mp (fun P hs _ => h P hs)
  subst α
  exact SignedCycle.not_representable (h _ SignedCycle.stable)

#print axioms unrestricted
#print axioms sharp_four
#print axioms unique_order
#print axioms spectral_void
#print axioms three_eq_det
end Quantum
