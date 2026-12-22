import Walks
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# A countable probability space for all the cuts at once

A configuration specifies one natural count for each set of visited vertices.
The probability of a configuration is the finite product of its Poisson masses.
We prove normalization, the joint generating function, the crossing generating
function, and the probability of seeing no occupied hyperedge across a cut.
-/

noncomputable section
namespace GaussianLoops

open Finset

set_option maxHeartbeats 800000 in
/-- A finite product of convergent real series, indexed by the count vector.
The sums here are unconditional, including when the index type is empty. -/
private theorem product_series {δ : Type*} [Fintype δ] :
    ∀ (f : δ → ℕ → ℝ) (a : δ → ℝ), (∀ i, HasSum (f i) (a i)) →
      HasSum (fun c : δ → ℕ => ∏ i, f i (c i)) (∏ i, a i) := by
  refine Fintype.induction_empty_option (P := fun δ =>
    ∀ (f : δ → ℕ → ℝ) (a : δ → ℝ), (∀ i, HasSum (f i) (a i)) →
      HasSum (fun c : δ → ℕ => ∏ i, f i (c i)) (∏ i, a i)) ?_ ?_ ?_ δ
  · intro α β _ e ih f a h
    let _ := Fintype.ofEquiv β e.symm
    have h' := ih (f ∘ e) (a ∘ e) (fun i => h (e i))
    rw [← e.prod_comp a]
    apply (e.arrowCongr (Equiv.refl ℕ)).hasSum_iff.mp
    apply h'.congr_fun
    intro c
    symm
    apply Fintype.prod_equiv e
    intro i
    simp [Equiv.arrowCongr_apply]
  · intro f a _
    simp only [Fintype.prod_empty]
    exact hasSum_unique (fun _ => (1 : ℝ))
  · intro α _ ih f a h
    have h' := ih (fun i => f (some i)) (fun i => a (some i)) (fun i => h (some i))
    have hm := (h none).mul h'
      (summable_mul_of_summable_norm (h none).summable.norm h'.summable.norm)
    let E : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd
    rw [Fintype.prod_option]
    apply (E.hasSum_iff.mpr hm).congr_fun
    intro c
    rw [Fintype.prod_option]
    rfl

/-- One coordinate, with the convention 0^0 = 1 for a zero rate and zero count. -/
def poissonMass (r : ℝ) (n : ℕ) : ℝ := Real.exp (-r) * r ^ n / n.factorial

lemma poisson_pgf (r z : ℝ) :
    HasSum (fun n => poissonMass r n * z ^ n) (Real.exp ((z - 1) * r)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (r * z)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -r + r * z = (z - 1) * r by ring] at h
  apply h.congr_fun
  intro n
  unfold poissonMass
  rw [mul_pow]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)

/-- Counts of independent binary labels on each hyperedge. -/
abbrev Counts (ι : Type*) := Finset ι → ℕ

def sampleMass (c : Counts ι) : ℝ := ∏ R, poissonMass (edgeWeight P R) (c R)

theorem sampleMass_nonneg (hp : ∀ i j, 0 ≤ P i j) (c : Counts ι) : 0 ≤ sampleMass P c := by
  apply prod_nonneg
  intro R _
  have := edgeWeight_nonneg P hp R
  unfold poissonMass
  positivity

/-- Multivariate probability generating function of the entire vector.
The series converges for all real arguments. -/
theorem joint_pgf (z : Finset ι → ℝ) :
    HasSum (fun c => sampleMass P c * ∏ R, z R ^ c R)
      (Real.exp (∑ R, (z R - 1) * edgeWeight P R)) := by
  rw [Real.exp_sum]
  simp only [sampleMass, ← prod_mul_distrib]
  exact product_series (fun R n => poissonMass (edgeWeight P R) n * z R ^ n)
    (fun R => Real.exp ((z R - 1) * edgeWeight P R))
    (fun R => poisson_pgf (edgeWeight P R) (z R))

theorem sampleMass_normalized : HasSum (sampleMass P) 1 := by
  simpa using joint_pgf P (fun _ => 1)


/-- Number of labels whose support meets both sides of the cut. -/
def crossingCount (c : Counts ι) (A : Finset ι) : ℕ :=
  ∑ R, if ¬ R ⊆ A ∧ ¬ R ⊆ Aᶜ then c R else 0

/-- The void event stated directly in terms of the occupied supports. -/
def noCrossing (c : Counts ι) (A : Finset ι) : Prop :=
  ∀ R, splitIndicator R A = 1 → c R = 0

theorem crossingCount_zero (c : Counts ι) (A : Finset ι) :
    crossingCount c A = 0 ↔ noCrossing c A := by
  unfold crossingCount noCrossing
  rw [Finset.sum_eq_zero_iff]
  simp only [mem_univ, forall_const]
  apply forall_congr'
  intro R
  unfold splitIndicator
  split <;> simp

/-- The number of labels crossing a fixed bipartition has Poisson generating
function with parameter equal to its determinant entropy. -/
theorem crossing_pgf (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (A : Finset ι) (z : ℝ) :
    HasSum (fun c => sampleMass P c * z ^ crossingCount c A)
      (Real.exp ((z - 1) * entropy₂ P A)) := by
  let y (R : Finset ι) : ℝ := if ¬ R ⊆ A ∧ ¬ R ⊆ Aᶜ then z else 1
  have he : (z - 1) * entropy₂ P A = ∑ R, (y R - 1) * edgeWeight P R := by
    rw [entropy_eq_splits P hs hp, Finset.mul_sum]
    apply sum_congr rfl
    intro R _
    unfold y splitIndicator
    split <;> ring
  rw [he]
  apply (joint_pgf P y).congr_fun
  intro c
  unfold crossingCount
  rw [← prod_pow_eq_pow_sum]
  congr 1
  apply prod_congr rfl
  intro R _
  unfold y
  split <;> simp

/-- Sum only over vectors having no occupied support separated by A. -/
theorem void_probability (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (A : Finset ι) :
    HasSum (fun c : {v : Counts ι // noCrossing v A} => sampleMass P c.val)
      (detRatio P (incl A) (incl Aᶜ)) := by
  have h := crossing_pgf P hs hp A 0
  rw [zero_sub, neg_one_mul, entropy₂, neg_neg, Real.exp_log
    (detRatio_pos hs (incl_injective A) (incl_injective Aᶜ))] at h
  apply (hasSum_subtype_iff_indicator
    (s := {v : Counts ι | noCrossing v A}) (f := sampleMass P)).mpr
  apply h.congr_fun
  intro c
  by_cases h0 : crossingCount c A = 0
  · rw [Set.indicator_of_mem ((crossingCount_zero c A).mp h0), h0, pow_zero, mul_one]
  · rw [Set.indicator_of_notMem (mt (crossingCount_zero c A).mpr h0), zero_pow h0, mul_zero]

end GaussianLoops

#print axioms GaussianLoops.sampleMass_normalized
#print axioms GaussianLoops.sampleMass_nonneg
#print axioms GaussianLoops.joint_pgf
#print axioms GaussianLoops.crossing_pgf
#print axioms GaussianLoops.void_probability
