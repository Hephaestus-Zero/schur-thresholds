import WeakSchur.Sun

/-!
# Exact two-colour Schur numbers with prescribed support

All colours have type Bool. All finite intervals start at 1. A set of
summands is a Finset, so it has no repetitions. Since the summands are
positive and k ≥ 2, their sum is strictly greater than every summand.

For repetitions see `Repeat.Solution`, `Repeat.exact_off_diagonal` and
`Repeat.gaiser_6_4`. The parameter m counts distinct summands and
k counts all summands. The right-hand side is always strictly larger.

For the diagonal check `exact_formula` first. The lower half of the proof gives an explicit
colouring. The upper half allows all colourings, with no symmetry restriction.
-/
open Finset
namespace WeakSchur

/-- A forbidden configuration stated without helper predicates. -/
def Hit (k N : ℤ) (c : ℤ → Bool) : Prop :=
  ∃ s : Finset ℤ, (s.card : ℤ) = k ∧ s ⊆ Icc (1:ℤ) N ∧
    (∑ x ∈ s, x) ≤ N ∧ ∀ x ∈ s, x < (∑ y ∈ s, y) ∧ c x = c (∑ y ∈ s, y)

/-- N is the first forced length. The very same colouring witnesses
every strictly smaller interval. -/
def IsThreshold (k N : ℤ) : Prop :=
  (∀ c : ℤ → Bool, Hit k N c) ∧
  (∃ c : ℤ → Bool, ∀ n : ℤ, n < N → ¬Hit k n c)

theorem exact {k : ℤ} (hk : 5 ≤ k) : IsThreshold k (answer k) := by
  constructor
  · intro c
    have contra := upper hk c
    unfold Avoid at contra
    push Not at contra
    obtain ⟨d,s,cs,col,h,e⟩ := contra
    have strict : ∀ x ∈ s, x < wt s := by
      intro x hx
      have f := (col.sub (erase_subset x s)).pos
      rw [cnt_erase hx, wt_erase hx,cs] at f
      omega
    refine ⟨s,cs,?_,h,?_⟩
    · intro x hx
      have := strict _ hx
      exact mem_Icc.mpr ⟨(col _ hx).1,by omega⟩
    · intro x hx
      exact ⟨strict _ hx,(col _ hx).2.trans e.symm⟩
  · obtain ⟨c,av⟩ := lower hk
    refine ⟨c,?_⟩
    intro n hn hit
    obtain ⟨s,cs,sub,h,g⟩ := hit
    exact av (c (wt s)) s cs (fun x hx => ⟨(mem_Icc.mp (sub hx)).1,(g _ hx).2⟩)
      (le_trans h (by omega)) rfl

/-- Closed form. All divisions are integer floor divisions. -/
theorem exact_formula (k : ℤ) (hk : 5 ≤ k) :
    IsThreshold k (max ((k^3+4*k^2-5*k+2)/2)
      (k*(2*k-1)+(k-1-(k-1)/4)*(k*(k-1)/2+(k-1)*((k-1)/4)))) :=
  exact hk

/-- The same result as an explicit correction to the old lower bound.
For k ≥ 5 the correction is positive exactly when k ≥ 20. -/
theorem compact_formula (k : ℤ) (hk : 5 ≤ k) :
    IsThreshold k (1 + (k-1)*(k*(k+5)+max 0 ((k-10)^2/8-10))/2) := by
  rw [← neat_formula hk]
  exact exact hk

theorem five : IsThreshold 5 101 := exact (k := 5) (by decide)
theorem six : IsThreshold 6 166 := exact (k := 6) (by decide)
theorem seven : IsThreshold 7 253 := exact (k := 7) (by decide)
theorem eight : IsThreshold 8 365 := exact (k := 8) (by decide)
theorem nine : IsThreshold 9 505 := exact (k := 9) (by decide)
theorem ten : IsThreshold 10 676 := exact (k := 10) (by decide)
theorem nineteen : IsThreshold 19 4105 := exact (k := 19) (by decide)
theorem twenty : IsThreshold 20 4770 := exact (k := 20) (by decide)

#print axioms WeakSchur.exact_formula
#print axioms WeakSchur.compact_formula
#print axioms WeakSchur.extremal_iff
#print axioms WeakSchur.rigid_eight
#print axioms WeakSchur.rigid_twenty
#print axioms WeakSchur.five
#print axioms WeakSchur.six
#print axioms WeakSchur.seven
#print axioms WeakSchur.eight
#print axioms WeakSchur.nine
#print axioms WeakSchur.ten
#print axioms WeakSchur.nineteen
#print axioms WeakSchur.twenty
#print axioms WeakSchur.Repeat.exact_off_diagonal
#print axioms WeakSchur.Repeat.large_diagonal
#print axioms WeakSchur.Repeat.small_diagonal
#print axioms WeakSchur.Repeat.gaiser_6_4
#print axioms WeakSchur.Repeat.polynomial_iff
#print axioms WeakSchur.Repeat.onset_19
#print axioms WeakSchur.Repeat.twenty_nineteen
#print axioms WeakSchur.Repeat.twentyone_nineteen

#print axioms WeakSchur.Repeat.extremal_iff
#print axioms WeakSchur.Repeat.rigid_nineteen
#print axioms WeakSchur.Tiny.rigid_three
#print axioms WeakSchur.Tiny.rigid_four

#print axioms WeakSchur.Repeat.fast_onset
#print axioms WeakSchur.Repeat.onset_million

#print axioms WeakSchur.Repeat.unique_contact
#print axioms WeakSchur.Repeat.joint_optimum
#print axioms WeakSchur.Repeat.radical_onset
#print axioms WeakSchur.Repeat.simple_onset
#print axioms WeakSchur.Repeat.sharp_390

end WeakSchur

#print axioms WeakSchur.Repeat.onset_79
#print axioms WeakSchur.Repeat.sun_counterexample
#print axioms WeakSchur.Repeat.sun_extremal_iff
#print axioms WeakSchur.Repeat.sun_unique_iff
#print axioms WeakSchur.Repeat.sun_conjecture_12_false
