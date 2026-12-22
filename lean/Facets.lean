import Walks

/-!
# Four-site cut identities

Both linear combinations can be evaluated exactly for arbitrary real
weights. Only the final inequalities require nonnegativity. The two finite
tables are checked by kernel reduction on the sixteen possible supports.
-/

namespace GaussianLoops

noncomputable section
open Finset

/-- The cut profile of one weighted hypergraph on four labeled sites. -/
def profile (w : Finset (Fin 4) → ℝ) (A : Finset (Fin 4)) : ℝ :=
  ∑ R, w R * splitIndicator R A

private def bit (R A : Finset (Fin 4)) : ℕ :=
  if ¬ R ⊆ A ∧ ¬ R ⊆ Aᶜ then 1 else 0

private theorem bit_cast (R A : Finset (Fin 4)) :
    (bit R A : ℝ) = splitIndicator R A := by
  simp [bit, splitIndicator, apply_ite]

private theorem ssa_table : ∀ R : Finset (Fin 4),
    bit R {0,1} + bit R {0,2} = bit R {1} + bit R {2} +
      (if R = {0,3} then 2 else 0) + (if R = {0,1,3} then 1 else 0) +
      (if R = {0,2,3} then 1 else 0) := by decide

private theorem tripartite_table : ∀ R : Finset (Fin 4),
    bit R {0} + bit R {1} + bit R {2} + bit R {3} =
      bit R {0,1} + bit R {0,2} + bit R {0,3} + (if R = univ then 1 else 0) := by decide

/-- Only three supports can contribute to this strong subadditivity gap. -/
theorem ssa_eq (w : Finset (Fin 4) → ℝ) :
    profile w {0,1} + profile w {0,2} - profile w {1} - profile w {2} =
      2 * w {0,3} + w {0,1,3} + w {0,2,3} := by
  have h := congrArg (fun f : Finset (Fin 4) → ℕ => ∑ R, w R * (f R : ℝ))
    (funext ssa_table)
  simp [bit_cast, mul_ite, mul_add, sum_add_distrib] at h
  unfold profile
  linarith only [h]

theorem ssa_nonneg {w : Finset (Fin 4) → ℝ} (hw : ∀ R, 0 ≤ w R) :
    0 ≤ profile w {0,1} + profile w {0,2} - profile w {1} - profile w {2} := by
  rw [ssa_eq]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hw _)) (hw _)) (hw _)

/-- The tripartite combination isolates exactly the weight shared by all four sites. -/
theorem tripartite_eq (w : Finset (Fin 4) → ℝ) :
    profile w {0} + profile w {1} + profile w {2} + profile w {3} -
      profile w {0,1} - profile w {0,2} - profile w {0,3} = w Finset.univ := by
  have h := congrArg (fun f : Finset (Fin 4) → ℕ => ∑ R, w R * (f R : ℝ))
    (funext tripartite_table)
  simp [bit_cast, mul_ite, mul_add, sum_add_distrib] at h
  unfold profile
  linarith only [h]

theorem tripartite_nonneg {w : Finset (Fin 4) → ℝ} (hw : ∀ R, 0 ≤ w R) :
    0 ≤ profile w {0} + profile w {1} + profile w {2} + profile w {3} -
      profile w {0,1} - profile w {0,2} - profile w {0,3} := by
  rw [tripartite_eq]
  exact hw _

/-- The two inequalities for the determinant entropies follow from one common
expansion, with no additional assumptions on the matrix. -/
theorem entropy₂_inequalities {P : Matrix (Fin 4) (Fin 4) ℝ} (hs : Stable P)
    (hp : ∀ i j, 0 ≤ P i j) :
    (0 ≤ entropy₂ P {0,1} + entropy₂ P {0,2} - entropy₂ P {1} - entropy₂ P {2}) ∧
    (0 ≤ entropy₂ P {0} + entropy₂ P {1} + entropy₂ P {2} + entropy₂ P {3} -
      entropy₂ P {0,1} - entropy₂ P {0,2} - entropy₂ P {0,3}) := by
  have h : entropy₂ P = profile (edgeWeight P) := funext (entropy_eq_splits P hs hp)
  rw [h]
  exact ⟨ssa_nonneg (edgeWeight_nonneg P hp), tripartite_nonneg (edgeWeight_nonneg P hp)⟩

end
end GaussianLoops

#print axioms GaussianLoops.ssa_eq
#print axioms GaussianLoops.ssa_nonneg
#print axioms GaussianLoops.tripartite_eq
#print axioms GaussianLoops.tripartite_nonneg
#print axioms GaussianLoops.entropy₂_inequalities
