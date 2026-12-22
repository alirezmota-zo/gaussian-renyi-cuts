import Sampling

/-! A cost value that singles out one occupied hyperedge determines its Poisson rate
by comparison with the probability of the empty sample. -/

noncomputable section
namespace GaussianLoops

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single occurrence of the hyperedge `R`. -/
def single (R : Finset ι) : Counts ι := fun S => if S = R then 1 else 0

/-- The mass at one value of a real-valued observable of the counts. -/
def atom (P : Matrix ι ι ℝ) (C : Counts ι → ℝ) (x : ℝ) : ℝ :=
  ∑' c, if C c = x then sampleMass P c else 0

theorem sample_possible {P : Matrix ι ι ℝ} {c : Counts ι}
    (hc : sampleMass P c ≠ 0) {R : Finset ι} (hz : edgeWeight P R = 0) :
    c R = 0 := by
  by_contra hn
  apply hc
  exact prod_eq_zero (mem_univ R) (by simp [poissonMass, hz, zero_pow hn])

private theorem isolated_atom {P : Matrix ι ι ℝ} {C : Counts ι → ℝ} {x : ℝ}
    {d : Counts ι} (h : ∀ c, sampleMass P c ≠ 0 → (C c = x ↔ c = d)) :
    atom P C x = sampleMass P d := by
  unfold atom
  rw [tsum_eq_single d]
  · by_cases hd : sampleMass P d = 0
    · simp [hd]
    · simp [(h d hd).mpr rfl]
  · intro c hn
    by_cases hc : sampleMass P c = 0
    · simp [hc]
    · simp [h c hc, hn]

theorem atom_zero {P : Matrix ι ι ℝ} {C : Counts ι → ℝ}
    (h0 : ∀ c, sampleMass P c ≠ 0 → (C c = 0 ↔ c = 0)) :
    atom P C 0 = Real.exp (-(∑ R, edgeWeight P R)) := by
  rw [isolated_atom h0, ← sum_neg_distrib, Real.exp_sum]
  simp [sampleMass, poissonMass]

private theorem single_mass (P : Matrix ι ι ℝ) (R : Finset ι) :
    sampleMass P (single R) = sampleMass P 0 * edgeWeight P R := by
  calc
    _ = ∏ S, poissonMass (edgeWeight P S) 0 *
        (if S = R then edgeWeight P S else 1) := by
          apply prod_congr rfl
          intro S _
          by_cases hs : S = R <;> simp [single, poissonMass, hs]
    _ = _ := by rw [prod_mul_distrib]; simp [sampleMass]

theorem atom_ratio {P : Matrix ι ι ℝ} {C : Counts ι → ℝ} {x : ℝ} {R : Finset ι}
    (h0 : ∀ c, sampleMass P c ≠ 0 → (C c = 0 ↔ c = 0))
    (hx : ∀ c, sampleMass P c ≠ 0 → (C c = x ↔ c = single R)) :
    atom P C x / atom P C 0 = edgeWeight P R := by
  have hne : atom P C 0 ≠ 0 := by
    rw [atom_zero h0]
    exact (Real.exp_pos _).ne'
  rw [div_eq_iff hne, isolated_atom hx, single_mass, isolated_atom h0, mul_comm]

end GaussianLoops
