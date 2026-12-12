import WeakSchur.Diagonal

/-! Gaiser, Restricted generalized Schur numbers (arXiv:2608.08789v1),
Open Question 6.4. Distinct inputs count the left-hand side only. -/
namespace WeakSchur.Repeat
open Finset
variable {m k r s : ℤ}

def failures (m : ℤ) := (Icc (1:ℤ) (m-1)).filter (fun r => base m r < value m r)
def onset (m : ℤ) := if m ≤ 4 then m else m+1+cnt (failures m)

theorem upwards (hm : 3 ≤ m) (hr : 1 ≤ r) (le : r ≤ s)
    (good : value m r ≤ base m r) : value m s ≤ base m s := by
  rcases le_or_gt s r with e|e
  · rwa [le_antisymm e le]
  have g := delta_drop hm (by omega : 0 ≤ r) e (vertex m s)
  have f := (arc_le hm hr (vertex m s)).trans good
  unfold delta at g
  unfold value
  exact max_le le_rfl (by omega)

theorem eventual (hm : 3 ≤ m) (big : m ≤ r) : value m r ≤ base m r := by
  have hp : 1 ≤ r := by omega
  obtain ⟨pos,lo,_⟩ := vertex_spec hm hp
  unfold value
  apply max_le le_rfl
  by_contra! bad
  have cp : 0 ≤ cap m r (vertex m r) := by
    unfold cap
    nlinarith [twoK m]
  have ex : 0 < excess m r (vertex m r) := by unfold excess; omega
  have := (over_params hm hp pos ex.le).2.2.1
  omega

theorem first_good (hm : 3 ≤ m) (hr : 1 ≤ r) :
    value m r ≤ base m r ↔ cnt (failures m) < r := by
  constructor
  · intro g
    have sub : failures m ⊆ Icc 1 (r-1) := by
      intro s hs
      obtain ⟨h,bad⟩ := mem_filter.mp hs
      have ls := (mem_Icc.mp h).1
      by_contra n
      simp only [mem_Icc] at n
      exact (not_le.mpr bad) (upwards hm hr (by omega) g)
    have h := cnt_mono sub
    rw [cnt_Icc (by omega)] at h
    omega
  · intro g
    by_contra! bad
    have lt : r < m := lt_of_not_ge (fun h => (not_le.mpr bad) (eventual hm h))
    have sub : Icc 1 r ⊆ failures m := by
      intro s hs
      obtain ⟨l,u⟩ := mem_Icc.mp hs
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨l,by omega⟩,?_⟩
      by_contra! h
      exact (not_le.mpr bad) (upwards hm l u h)
    have h := cnt_mono sub
    rw [cnt_Icc (by omega)] at h
    omega

theorem onset_le_iff (hm : 3 ≤ m) (hr : 1 ≤ r) :
    onset m ≤ m+r ↔ value m r ≤ base m r := by
  unfold onset
  split
  · have h : value m 1 ≤ base m 1 := by interval_cases m <;> decide
    exact ⟨fun _ => upwards hm le_rfl hr h,fun _ => by omega⟩
  · rw [first_good hm hr]
    omega

theorem at_or_above (_hm : 3 ≤ m) : m ≤ onset m := by
  have := cnt_nonneg (failures m)
  unfold onset; split <;> omega

/-- Exactly when Gaiser's polynomial is the first forced length. -/
theorem polynomial_iff (m k : ℤ) (hm : 3 ≤ m) (hk : m ≤ k) (strict : Bool) :
    Threshold m k (k^2+(K m+1)*k+m*(m-2)) strict ↔ onset m ≤ k := by
  rw [show k^2+(K m+1)*k+m*(m-2) = base m (k-m) by unfold base; ring]
  rcases lt_or_eq_of_le hk with h|h
  · have ex := exact_off_diagonal m k hm h strict
    have good := onset_le_iff (r := k-m) hm (by omega)
    rw [show m+(k-m)=k by omega] at good
    rw [good]
    constructor
    · exact fun g => (unique ex g).le
    · intro g
      rwa [← le_antisymm g (base_le _ _)]
  subst k
  rw [sub_self]
  by_cases sm : m ≤ 4
  · have e : onset m = m := by simp [onset, sm]
    exact ⟨fun _ => e.le,fun _ => small_diagonal hm sm strict⟩
  have bg : 5 ≤ m := by omega
  have gt := strictly_above bg
  have g : m < onset m := by
    have := cnt_nonneg (failures m)
    simp only [onset,ite_eq_right sm]
    omega
  exact ⟨fun h => (gt.ne (unique h (large_diagonal bg strict))).elim,
    fun h => ((not_le.mpr g) h).elim⟩

/-- The least admissible threshold solves both versions of Open Question 6.4. -/
theorem gaiser_6_4 (m : ℤ) (hm : 3 ≤ m) (strict : Bool) :
    m ≤ onset m ∧
    (∀ k : ℤ, onset m ≤ k → Threshold m k (k^2+(K m+1)*k+m*(m-2)) strict) ∧
    ∀ L : ℤ, m ≤ L →
      (∀ k : ℤ, L ≤ k → Threshold m k (k^2+(K m+1)*k+m*(m-2)) strict) → onset m ≤ L := by
  have g := at_or_above hm
  exact ⟨g, fun k hk => (polynomial_iff m k hm (g.trans hk) strict).mpr hk,
    fun L hL hyp => (polynomial_iff m L hm hL strict).mp (hyp L le_rfl)⟩

theorem onset_19 : onset 19 = 21 := by
  have l := (onset_le_iff (m := 19) (r := 1) (by decide) (by decide)).not.mpr (by decide)
  have u := (onset_le_iff (m := 19) (r := 2) (by decide) (by decide)).mpr (by decide)
  omega

end WeakSchur.Repeat
