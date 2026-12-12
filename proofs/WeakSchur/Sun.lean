import WeakSchur.Complete
import WeakSchur.Radical

/-!
# The exception to Conjecture 12 of Puyi Sun (v1.3)

Sun's ℓ, K(ℓ) and F(k,ℓ) are respectively m, onset m and base m (k-m)
in this file.  The conjecture concerns k ≥ max (m+1) (onset m).
We use both conventions for the support size, exactly m and at least m.
-/
namespace WeakSchur.Repeat

theorem onset_79 : onset 79 = 92 := by
  rw [radical_onset 79 107 (by decide) (by decide) (by decide) (by decide)]
  decide

/-- The shifted colouring separates 1 and 23. The standard colouring gives
them the same colour, even after a global exchange of the two colours. -/
theorem sun_counterexample (strict : Bool) :
    onset 79 = 92 ∧ base 79 13 = 298091 ∧ Threshold 79 92 298091 strict ∧
    ¬Solution 79 92 298090 strict (standard 79 13) ∧
    ¬Solution 79 92 298090 strict (shifted 79 13 22) ∧
    ∀ d, ¬Matches 298090 (shifted 79 13 22) (standard 79 13) d := by
  refine ⟨onset_79, by decide, exact_off_diagonal 79 92 (by decide) (by decide) strict,
    base_lower (m := 79) (r := 13) (by decide) (by decide) (by decide) strict,
    shifted_lower (m := 79) (r := 13) (t := 22) (by decide) (by decide)
      (by decide) (by decide) (by decide) strict, ?_⟩
  intro d h
  cases d
  · exact (by decide : shifted 79 13 22 1 ≠
      (if standard 79 13 1 then !false else false)) (h 1 (by decide) (by decide))
  · exact (by decide : shifted 79 13 22 23 ≠
      (if standard 79 13 23 then !true else true)) (h 23 (by decide) (by decide))

/-- The complete list of avoiding colourings throughout Sun's range. -/
theorem sun_extremal_iff (m k : ℤ) (hm : 3 ≤ m) (hk : max (m+1) (onset m) ≤ k)
    (strict : Bool) (c : Colouring) :
    let r := k-m
    let n := base m r - 1
    ¬Solution m k n strict c ↔
      ∃ d, Matches n c (standard m r) d ∨
        (m = 79 ∧ k = 92 ∧ Matches n c (shifted m r 22) d) := by
  dsimp only
  obtain ⟨h1,h2⟩ := max_le_iff.mp hk
  have lt : m < k := by omega
  have eq : base m (k-m) = value m (k-m) :=
    le_antisymm (base_le _ _) ((onset_le_iff hm (show 1 ≤ k-m by omega)).mp (by omega))
  have aux := extremal_iff m k hm lt strict c
  dsimp only at aux
  rw [← eq] at aux
  rw [aux]
  constructor
  · rintro ⟨d,⟨_,h⟩ | ⟨t,_,_,e,h⟩⟩
    · exact ⟨d,Or.inl h⟩
    · obtain ⟨a,b,rfl⟩ := (joint_optimum m k t hm lt).mp ⟨eq,e.trans eq⟩
      exact ⟨d,Or.inr ⟨a,b,h⟩⟩
  · rintro ⟨d,h | ⟨rfl,rfl,h⟩⟩
    · exact ⟨d,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨d,Or.inr ⟨22,by decide,by decide,by decide,h⟩⟩

/-- Sun's uniqueness conclusion holds exactly away from (k,m) = (92,79). -/
theorem sun_unique_iff (m k : ℤ) (hm : 3 ≤ m) (hk : max (m+1) (onset m) ≤ k)
    (strict : Bool) :
    let r := k-m
    let n := base m r - 1
    (∀ c, ¬Solution m k n strict c → ∃ d, Matches n c (standard m r) d) ↔
      ¬(m = 79 ∧ k = 92) := by
  dsimp only
  constructor
  · rintro unique ⟨rfl,rfl⟩
    obtain ⟨_,_,_,_,av,ne⟩ := sun_counterexample strict
    obtain ⟨d,h⟩ := unique (shifted 79 13 22) av
    exact ne d h
  · intro ne c av
    obtain ⟨d,h | ⟨a,b,_⟩⟩ := (sun_extremal_iff m k hm hk strict c).mp av
    · exact ⟨d,h⟩
    · exact (ne ⟨a,b⟩).elim

/-- The universal assertion in Conjecture 12 fails for each support convention. -/
theorem sun_conjecture_12_false (strict : Bool) :
    ¬∀ m k : ℤ, 3 ≤ m → max (m+1) (onset m) ≤ k →
      ∀ c, ¬Solution m k (base m (k-m) - 1) strict c →
        ∃ d, Matches (base m (k-m) - 1) c (standard m (k-m)) d := by
  intro h
  have hk : max (79+1) (onset 79) ≤ 92 := by rw [onset_79]; decide
  exact (sun_unique_iff 79 92 (by decide) hk strict).mp (h 79 92 (by decide) hk) ⟨rfl,rfl⟩

end WeakSchur.Repeat
