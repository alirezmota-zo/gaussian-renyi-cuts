import Loops

/-!
# A common nonnegative cut expansion for all determinant entropies

A rooted closed walk of length n+1 is a starting vertex and n intermediate
vertices. Its final step returns to the start. The same walk and coefficient
are used for every bipartition. We collect equal visited sets to obtain a
finite sum over hyperedges, even though the walks have unbounded length.
-/

noncomputable section
namespace GaussianLoops

open Matrix Finset

variable {ι α : Type*}

/-- Product along the path from i through the tuple of intermediate vertices to j. -/
def pathProduct (P : Matrix ι ι ℝ) : (n : ℕ) → ι → ι → (Fin n → ι) → ℝ
  | 0, i, j, _ => P i j
  | n + 1, i, j, v => P i (v 0) * pathProduct P n (v 0) j (Fin.tail v)

/-- The starting point is distinguished, so cyclic shifts are not identified. -/
abbrev Rooted (ι : Type*) (n : ℕ) := ι × (Fin n → ι)

/-- The intensity assigned to one ordered tuple of length n+1. -/
def weight (P : Matrix ι ι ℝ) {n : ℕ} (w : Rooted ι n) : ℝ :=
  pathProduct P n w.1 w.1 w.2 / (2 * ((n : ℝ) + 1))

theorem weight_nonneg {P : Matrix ι ι ℝ} (h : ∀ i j, 0 ≤ P i j) {n : ℕ}
    (w : Rooted ι n) : 0 ≤ weight P w := by
  have aux (k : ℕ) (i j : ι) (v : Fin k → ι) : 0 ≤ pathProduct P k i j v := by
    induction k generalizing i with
    | zero => exact h i j
    | succ k ih => exact mul_nonneg (h i (v 0)) (ih (v 0) (Fin.tail v))
  exact div_nonneg (aux _ _ _ _) (by positivity)

variable [DecidableEq ι]

def visited {n : ℕ} (w : Rooted ι n) : Finset ι := insert w.1 (univ.image w.2)

lemma visited_subset {n : ℕ} (w : Rooted ι n) (S : Finset ι) :
    visited w ⊆ S ↔ w.1 ∈ S ∧ ∀ k, w.2 k ∈ S := by
  simp [visited, insert_subset_iff, image_subset_iff]

variable [Fintype ι]

omit [DecidableEq ι] in
private lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) :
    ∑ v, f v = ∑ x : ι, ∑ v : Fin n → ι, f (Fin.cons (α := fun _ => ι) x v) := by
  let E : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) := Fin.consEquiv (fun _ => ι)
  exact (Fintype.sum_equiv E (f ∘ E) f (fun _ => rfl)).symm.trans (Fintype.sum_prod_type _)

variable [Fintype α] {e : α → ι} {S : Finset ι}

private lemma sum_embed (he : Function.Injective e) (hS : ∀ x, x ∈ S ↔ ∃ a, e a = x)
    (g : ι → ℝ) : ∑ a, g (e a) = ∑ x, if x ∈ S then g x else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => e a) ?_ ?_ ?_ ?_
  · exact fun a _ => mem_filter.mpr ⟨mem_univ _, (hS _).mpr ⟨a, rfl⟩⟩
  · exact fun _ _ _ _ h => he h
  · intro x hx
    obtain ⟨a, rfl⟩ := (hS x).mp (mem_filter.mp hx).2
    exact ⟨a, mem_univ _, rfl⟩
  · exact fun _ _ => rfl

variable [DecidableEq α] (P : Matrix ι ι ℝ)

/-- A principal matrix power sums paths whose intermediate vertices lie in the block. -/
theorem paths_in_block (he : Function.Injective e) (hS : ∀ x, x ∈ S ↔ ∃ a, e a = x)
    (n : ℕ) (i j : α) :
    ((P.submatrix e e) ^ (n + 1)) i j =
      ∑ v : Fin n → ι, if ∀ k, v k ∈ S then pathProduct P n (e i) (e j) v else 0 := by
  induction n generalizing i with
  | zero => simp [pathProduct]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, sum_cons]
    simp only [Matrix.submatrix_apply, ih, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
      pathProduct, Fin.tail_cons]
    rw [sum_embed he hS (fun x => P (e i) x *
      ∑ v : Fin n → ι, if ∀ k, v k ∈ S then pathProduct P n x (e j) v else 0)]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ S <;> simp [hx, Finset.mul_sum, mul_ite]

/-- Entrywise block restriction corresponds to keeping precisely the confined walks. -/
theorem mass_in_block (he : Function.Injective e) (hS : ∀ x, x ∈ S ↔ ∃ a, e a = x)
    (n : ℕ) :
    mass (P.submatrix e e) n =
      ∑ w : Rooted ι n, if visited w ⊆ S then weight P w else 0 := by
  unfold mass
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, paths_in_block P he hS]
  rw [sum_embed he hS (fun x =>
    ∑ v : Fin n → ι, if ∀ k, v k ∈ S then pathProduct P n x x v else 0), sum_div]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [weight, visited_subset, hx, sum_div, ite_div]

/-- With no restriction, the entire mass is a sum of rooted walk weights. -/
theorem mass_eq_walks (n : ℕ) :
    mass P n = ∑ w : Rooted ι n, weight P w := by
  simpa using mass_in_block P (S := univ) (e := id) Function.injective_id (by simp) n

/-- Canonical inclusion of a block in the common vertex set. -/
def incl (A : Finset ι) : ↥A → ι := Subtype.val

omit [Fintype ι] [DecidableEq ι] in
lemma incl_injective (A : Finset ι) : Function.Injective (incl A) :=
  Subtype.val_injective

omit [Fintype ι] [DecidableEq ι] in
lemma incl_image (A : Finset ι) (x : ι) : x ∈ A ↔ ∃ a, incl A a = x := by
  constructor
  · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact a.property

/-- Indicator that the cut separates at least two vertices of the hyperedge. -/
def splitIndicator (R A : Finset ι) : ℝ :=
  if ¬ R ⊆ A ∧ ¬ R ⊆ Aᶜ then 1 else 0

lemma splitIndicator_eq_one (R A : Finset ι) :
    splitIndicator R A = 1 ↔
      (∃ x ∈ R, x ∈ A) ∧ (∃ y ∈ R, y ∉ A) := by
  unfold splitIndicator
  simp only [Finset.not_subset, Finset.mem_compl, not_not]
  split
  · rename_i h
    exact iff_of_true rfl h.symm
  · rename_i h
    exact iff_of_false zero_ne_one (fun hh => h hh.symm)

private lemma split_weight (A : Finset ι) {n : ℕ} (w : Rooted ι n) (c : ℝ) :
    c - (if visited w ⊆ A then c else 0) - (if visited w ⊆ Aᶜ then c else 0) =
      c * splitIndicator (visited w) A := by
  have hroot : w.1 ∈ visited w := mem_insert_self _ _
  by_cases h : visited w ⊆ A
  · have h' : ¬ visited w ⊆ Aᶜ := fun hc => (mem_compl.mp (hc hroot)) (h hroot)
    simp [splitIndicator, h, h']
  · by_cases h' : visited w ⊆ Aᶜ <;> simp [splitIndicator, h, h']

/-- Subtracting the two confined sums leaves the weight of every crossing
walk exactly once. No cut-dependent choice of walks is made. -/
theorem crossMass_eq_walks (A : Finset ι) (n : ℕ) :
    crossMass P (incl A) (incl Aᶜ) n =
      ∑ w : Rooted ι n, weight P w * splitIndicator (visited w) A := by
  unfold crossMass
  rw [mass_eq_walks, mass_in_block P (incl_injective A) (incl_image A),
    mass_in_block P (incl_injective Aᶜ) (incl_image Aᶜ),
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun w _ => split_weight A w (weight P w)

/-- The Rényi-2 determinant expression, with natural logarithms. -/
def entropy₂ (A : Finset ι) : ℝ := -Real.log (detRatio P (incl A) (incl Aᶜ))

/-- Absolute convergence of the series over lengths for every cut. -/
theorem hasSum_crossing_walks (hs : Stable P) (A : Finset ι) :
    HasSum (fun n => ∑ w : Rooted ι n, weight P w * splitIndicator (visited w) A)
      (entropy₂ P A) :=
  (hasSum_crossMass hs (incl_injective A) (incl_injective Aᶜ)).congr_fun
    (fun n => (crossMass_eq_walks P A n).symm)

/-- Contribution at one length, grouped by its exact set of visited vertices. -/
def layer (R : Finset ι) (n : ℕ) : ℝ :=
  ∑ w : Rooted ι n, if visited w = R then weight P w else 0

/-- Total weight on one hyperedge. It is independent of the cut. -/
def edgeWeight (R : Finset ι) : ℝ := ∑' n : ℕ, layer P R n

lemma layer_nonneg (hp : ∀ i j, 0 ≤ P i j) (R : Finset ι) (n : ℕ) :
    0 ≤ layer P R n := by
  apply sum_nonneg
  intro w _
  split
  · exact weight_nonneg hp w
  · exact le_rfl

lemma layer_le (hp : ∀ i j, 0 ≤ P i j) (R : Finset ι) (n : ℕ) :
    layer P R n ≤ mass P n := by
  rw [mass_eq_walks]
  apply sum_le_sum
  intro w _
  split
  · exact le_rfl
  · exact weight_nonneg hp w

theorem hasSum_layer (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (R : Finset ι) :
    HasSum (layer P R) (edgeWeight P R) :=
  (Summable.of_nonneg_of_le (layer_nonneg P hp R) (layer_le P hp R)
    (hasSum_mass hs).summable).hasSum

theorem edgeWeight_nonneg (hp : ∀ i j, 0 ≤ P i j) (R : Finset ι) :
    0 ≤ edgeWeight P R := tsum_nonneg (layer_nonneg P hp R)

/-- Finite grouping formula, valid for any observable of the visited set. -/
lemma group_layer (n : ℕ) (g : Finset ι → ℝ) :
    (∑ R, layer P R n * g R) = ∑ w : Rooted ι n, weight P w * g (visited w) := by
  unfold layer
  simp only [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp [ite_mul]

theorem hasSum_observable (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (g : Finset ι → ℝ) :
    HasSum (fun n => ∑ w : Rooted ι n, weight P w * g (visited w))
      (∑ R, edgeWeight P R * g R) := by
  have h := hasSum_sum (s := univ)
    (f := fun R n => layer P R n * g R) (a := fun R => edgeWeight P R * g R)
    (fun R _ => (hasSum_layer P hs hp R).mul_right (g R))
  exact h.congr_fun (fun n => (group_layer P n g).symm)

/-- The total intensity is finite and counts all visited sets, including singletons. -/
theorem total_edgeWeight (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) :
    ∑ R, edgeWeight P R = -Real.log (1 - P).det / 2 := by
  have h := hasSum_observable P hs hp (fun _ => 1)
  simp only [mul_one, ← mass_eq_walks] at h
  exact h.unique (hasSum_mass hs)

/-- A single finite family of nonnegative coefficients works for every cut. -/
theorem entropy_eq_splits (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (A : Finset ι) :
    entropy₂ P A = ∑ R, edgeWeight P R * splitIndicator R A :=
  (hasSum_crossing_walks P hs A).unique (hasSum_observable P hs hp (fun R => splitIndicator R A))

theorem simultaneous_cut_expansion (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) :
    ∃ c : Finset ι → ℝ, (∀ R, 0 ≤ c R) ∧
      ∀ A : Finset ι, -Real.log (detRatio P (incl A) (incl Aᶜ)) =
        ∑ R, c R * splitIndicator R A :=
  ⟨edgeWeight P, edgeWeight_nonneg P hp, entropy_eq_splits P hs hp⟩

/-- Restricting to genuine hyperedges leaves the entropy unchanged. -/
theorem entropy_eq_nontrivial (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (A : Finset ι) :
    entropy₂ P A =
      ∑ R : Finset ι with 2 ≤ R.card, edgeWeight P R * splitIndicator R A := by
  rw [entropy_eq_splits P hs hp, sum_filter]
  apply sum_congr rfl
  intro R _
  by_cases h : 2 ≤ R.card
  · rw [ite_eq_left h]
  rw [ite_eq_right h]
  have hz : splitIndicator R A = 0 := by
    by_contra hn
    have ho : splitIndicator R A = 1 := by
      unfold splitIndicator at *
      split <;> simp_all
    obtain ⟨⟨x, hx, hxa⟩, y, hy, hya⟩ := (splitIndicator_eq_one R A).mp ho
    have hxy : x ≠ y := fun he => hya (he ▸ hxa)
    exact h (one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩)
  rw [hz, mul_zero]

/-- The determinant ratio is the exponential of minus the finite split sum. -/
theorem ratio_eq_exp_splits (hs : Stable P) (hp : ∀ i j, 0 ≤ P i j) (A : Finset ι) :
    detRatio P (incl A) (incl Aᶜ) =
      Real.exp (-(∑ R : Finset ι with 2 ≤ R.card, edgeWeight P R * splitIndicator R A)) := by
  rw [← entropy_eq_nontrivial P hs hp]
  unfold entropy₂
  rw [neg_neg, Real.exp_log (detRatio_pos hs (incl_injective A) (incl_injective Aᶜ))]

end GaussianLoops

#print axioms GaussianLoops.crossMass_eq_walks
#print axioms GaussianLoops.total_edgeWeight
#print axioms GaussianLoops.simultaneous_cut_expansion
#print axioms GaussianLoops.ratio_eq_exp_splits
