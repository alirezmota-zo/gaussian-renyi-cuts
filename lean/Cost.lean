import PairRate
import Atoms

/-! Reconstruction from a single scalar cost law. Boundary multiplicities
are doubled for segments. Independence is required only of pair distances.
The identification of this weighted sum with optimal arithmetic wire cost
uses the external arithmetic tensor geometry and cycle conversion theorems. -/
noncomputable section
namespace GaussianLoops
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- b R E counts copies of the pair E in the boundary of R. -/
structure Layout (ι : Type*) [Fintype ι] [DecidableEq ι] where
  d : Finset ι → ℝ
  b : Finset ι → Finset ι → ℕ
  independent : ∀ u v : Counts ι, (∑ E, (u E : ℝ) * d E) = (∑ E, (v E : ℝ) * d E) →
    ∀ E : Finset ι, E.card = 2 → u E = v E
  segment : ∀ R : Finset ι, R.card = 2 → ∀ E, b R E = if E = R then 2 else 0
  covers : ∀ R : Finset ι, 2 ≤ R.card → ∀ i ∈ R, ∃ E : Finset ι, E.card = 2 ∧ i ∈ E ∧ 0 < b R E

namespace Layout
variable (L : Layout ι)

def tally (c : Counts ι) (E : Finset ι) : ℕ := ∑ R, c R * L.b R E

def cost (c : Counts ι) : ℝ := (∑ E, (L.tally c E : ℝ) * L.d E) / 2

theorem segment_cost {R : Finset ι} (hr : R.card = 2) : L.cost (single R) = L.d R := by
  simp [cost, tally, single, ite_mul, L.segment R hr]

theorem tally_eq {c c' : Counts ι} (h : L.cost c = L.cost c') :
    ∀ E : Finset ι, E.card = 2 → L.tally c E = L.tally c' E :=
  L.independent _ _ (by unfold cost at h; linarith)

private theorem hit {c : Counts ι} (hc : ∀ S : Finset ι, S.card < 2 → c S = 0)
    {S : Finset ι} (hp : c S ≠ 0) {i : ι} (hi : i ∈ S) :
    ∃ E : Finset ι, E.card = 2 ∧ i ∈ E ∧ 0 < L.tally c E := by
  obtain ⟨E,he,hie,hb⟩ := L.covers S (le_of_not_gt (fun h => hp (hc S h))) i hi
  exact ⟨E,he,hie, lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hp) hb)
    (single_le_sum (f := fun R => c R * L.b R E) (fun _ _ => Nat.zero_le _) (mem_univ S))⟩

theorem cost_zero {c : Counts ι} (hc : ∀ S : Finset ι, S.card < 2 → c S = 0) :
    L.cost c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have he := L.tally_eq (c' := 0) (h.trans (by simp [cost, tally]))
    funext S
    by_contra hn
    change c S ≠ 0 at hn
    have hl : 2 ≤ S.card := le_of_not_gt (fun hh => hn (hc S hh))
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨E,hE,_,hp⟩ := L.hit hc hn hi
    rw [he E hE] at hp
    simp [tally] at hp
  · rintro rfl
    simp [cost, tally]

theorem cost_pair {c : Counts ι} (hc : ∀ S : Finset ι, S.card < 2 → c S = 0)
    {R : Finset ι} (hr : R.card = 2) : L.cost c = L.d R ↔ c = single R := by
  constructor
  · intro h
    have he := L.tally_eq (h.trans (L.segment_cost hr).symm)
    have only (S : Finset ι) (hs : S ≠ R) : c S = 0 := by
      by_contra hn
      have hl : 2 ≤ S.card := le_of_not_gt (fun hh => hn (hc S hh))
      apply hs
      apply eq_of_subset_of_card_le _ (hr.symm ▸ hl)
      intro i hi
      obtain ⟨E,hE,hie,hp⟩ := L.hit hc hn hi
      rw [he E hE] at hp
      by_cases her : E = R
      · exact her ▸ hie
      · simp [tally, single, ite_mul, L.segment R hr, her] at hp
    have ht := he R hr
    unfold tally at ht
    rw [sum_eq_single R] at ht
    · simp [single, ite_mul, L.segment R hr] at ht
      funext S
      by_cases hs : S = R
      · subst S
        simp [single]
        omega
      · simp [single, hs, only S hs]
    · intro S _ hs
      simp [only S hs]
    · simp
  · rintro rfl
    exact L.segment_cost hr

theorem empty_cost {P : Matrix ι ι ℝ} (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j)
    (hd : ∀ i, P i i = 0) :
    atom P L.cost 0 = Real.sqrt (1 - P).det := by
  have h0 (c : Counts ι) (hn : sampleMass P c ≠ 0) : L.cost c = 0 ↔ c = 0 :=
    L.cost_zero (fun _ h => sample_possible hn (no_small hs hp hd h))
  rw [atom_zero h0, total_edgeWeight P hs hp, neg_div, neg_neg,
    ← Real.log_sqrt hs.1.det_pos.le, Real.exp_log (Real.sqrt_pos_of_pos hs.1.det_pos)]

/-- The square root of a transform of two probabilities is an interaction. -/
theorem recover {P : Matrix ι ι ℝ} (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j)
    (hd : ∀ i, P i i = 0) {i j : ι} (hij : i ≠ j) :
    Real.sqrt (1 - Real.exp (-2 * (atom P L.cost (L.d {i,j}) / atom P L.cost 0))) = P i j := by
  have hc (c : Counts ι) (hn : sampleMass P c ≠ 0) (S : Finset ι) (h : S.card < 2) :
      c S = 0 := sample_possible hn (no_small hs hp hd h)
  rw [atom_ratio (fun c hn => L.cost_zero (hc c hn))
    (fun c hn => L.cost_pair (hc c hn) (show ({i,j} : Finset ι).card = 2 by simp [hij]))]
  exact pair_recovery hs hp hd hij

/-- If the indicated atom probabilities agree, the whole matrix agrees. -/
theorem injective {P Q : Matrix ι ι ℝ} (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j)
    (hd : ∀ i, P i i = 0) (ht : Stable Q) (hq : ∀ i j, 0 ≤ Q i j) (he : ∀ i, Q i i = 0)
    (h0 : atom P L.cost 0 = atom Q L.cost 0)
    (hpair : ∀ i j, i ≠ j → atom P L.cost (L.d {i,j}) = atom Q L.cost (L.d {i,j})) :
    P = Q := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [hd, he]
  · rw [← L.recover hs hp hd hij, h0, hpair i j hij]
    exact L.recover ht hq he hij

end Layout
end GaussianLoops
end

#print axioms GaussianLoops.Layout.empty_cost
#print axioms GaussianLoops.Layout.recover
#print axioms GaussianLoops.Layout.injective
