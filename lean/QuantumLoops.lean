import Entropy
import Facets
import Secant
import StableExamples

/-! Four modes suffice to single out order two. -/
open GaussianLoops Finset
namespace Quantum

theorem obstruction_high {α : ℝ} (ha : 2 < α) : ¬ Representable α Oscillators.P := by
  rintro ⟨w,hw,he⟩
  have H {n : ℕ} (e : Fin n → Fin 4) (hi : Function.Injective e) :
      Oscillators.entropy (f α) e = profile w (univ.image e) := by
    have t := he e hi
    unfold spectralEntropy at t
    simp only [Oscillators.P, sub_sub_cancel, contribution_eq (show α ≠ 1 by linarith)] at t
    exact t
  have g := above_two ha
  unfold Oscillators.witness at g
  rw [H Oscillators.cut01 (by intro i j; fin_cases i <;> fin_cases j <;> decide),
      H Oscillators.cut02 (by intro i j; fin_cases i <;> fin_cases j <;> decide),
      H Oscillators.cut1 (by intro i j _; exact Subsingleton.elim _ _),
      H Oscillators.cut2 (by intro i j _; exact Subsingleton.elim _ _)] at g
  simp only [univ_fin2, show (@univ (Fin 1) _) = {0} by decide, image_insert,
    image_singleton, Oscillators.cut01, Oscillators.cut02, Oscillators.cut1, Oscillators.cut2,
    Matrix.cons_val_zero, Matrix.cons_val_one] at g
  exact (ssa_nonneg hw).not_gt g

theorem obstruction_low {α : ℝ} (ha : 0 < α) (hb : α < 2) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ ¬ Representable α (WeakPath.P t) := by
  obtain ⟨t,ht,hh,g⟩ := below_two ha hb
  refine ⟨t,ht,hh,?_⟩
  rintro ⟨w,hw,he⟩
  have H {n : ℕ} (e : Fin n → Fin 4) (hi : Function.Injective e) :
      WeakPath.entropy t (contribution α) e = profile w (univ.image e) := by
    have h := he e hi
    unfold spectralEntropy at h
    simp only [WeakPath.P, sub_sub_cancel] at h
    exact h
  unfold WeakPath.witness at g
  rw [H WeakPath.cut0 (by intro i j _; exact Subsingleton.elim _ _),
      H WeakPath.cut1 (by intro i j _; exact Subsingleton.elim _ _),
      H WeakPath.cut2 (by intro i j _; exact Subsingleton.elim _ _),
      H WeakPath.cut3 (by intro i j _; exact Subsingleton.elim _ _),
      H WeakPath.cut01 (by intro i j; fin_cases i <;> fin_cases j <;> decide),
      H WeakPath.cut02 (by intro i j; fin_cases i <;> fin_cases j <;> decide),
      H WeakPath.cut03 (by intro i j; fin_cases i <;> fin_cases j <;> decide)] at g
  simp only [univ_fin2, show (@univ (Fin 1) _) = {0} by decide, image_insert,
    image_singleton, WeakPath.cut0, WeakPath.cut1, WeakPath.cut2, WeakPath.cut3, WeakPath.cut01, WeakPath.cut02, WeakPath.cut03,
    Matrix.cons_val_zero, Matrix.cons_val_one] at g
  exact (tripartite_nonneg hw).not_gt g

/-- On four sites the universal orders form the singleton {2}. -/
theorem sharp_four {α : ℝ} (ha : 0 < α) :
    (∀ P : Matrix (Fin 4) (Fin 4) ℝ, Stable P → (∀ i j, 0 ≤ P i j) →
      Representable α P) ↔ α = 2 := by
  constructor
  · intro h
    rcases lt_trichotomy α 2 with hl | he | hh
    · obtain ⟨t,ht,hu,hn⟩ := obstruction_low ha hl
      exact (hn (h _ (WeakPath.stable ht hu) (WeakPath.P_nonneg ht))).elim
    · exact he
    · exact (obstruction_high hh (h _ Oscillators.stable Oscillators.P_nonneg)).elim
  · rintro rfl P hs hp
    exact at_two hs hp

/-- The same equivalence over all finite dimensions, with no size bound. -/
theorem unique_order {α : ℝ} (ha : 0 < α) :
    (∀ d : ℕ, ∀ P : Matrix (Fin d) (Fin d) ℝ, Stable P → (∀ i j, 0 ≤ P i j) →
      Representable α P) ↔ α = 2 := by
  constructor
  · intro h
    exact (sharp_four ha).mp (h 4)
  · rintro rfl d P hs hp
    exact at_two hs hp

#print axioms obstruction_low
#print axioms obstruction_high
#print axioms sharp_four
#print axioms unique_order
end Quantum
