import WeakSchur.Standard
import WeakSchur.Extremal

/-! All longest avoiding colourings, for exactly m and for at least m
distinct inputs, whenever there is at least one repetition. -/
namespace WeakSchur.Repeat
open Finset
variable {m r n : ℤ} {c f : Colouring} {d strict : Bool}

theorem relabel {k : ℤ} (h : Matches n c f d) (av : ¬Solution m k n strict f) :
    ¬Solution m k n strict c := by
  rintro ⟨s,a,cs,ex,ca,top,co⟩
  apply av
  refine ⟨s,a,cs,ex,ca,top,?_⟩
  intro i hi
  obtain ⟨pi,pa,lt,eq⟩ := co i hi
  have e : (if f i then !d else d) = (if f (total s a) then !d else d) :=
    (h i pi (by omega)).symm.trans (eq.trans (h _ (by omega) top))
  refine ⟨pi,pa,lt,?_⟩
  cases d <;> cases fx : f i <;> cases fy : f (total s a) <;> simp_all

/-- No regularity or symmetry assumption is made about c. -/
theorem extremal_iff (m k : ℤ) (hm : 3 ≤ m) (hk : m < k)
    (strict : Bool) (c : Colouring) :
    let r := k-m
    let N := value m r
    ¬Solution m k (N-1) strict c ↔
      ∃ d : Bool, (base m r = N ∧ Matches (N-1) c (standard m r) d) ∨
      ∃ t : ℤ, 1 ≤ t ∧ t < m ∧ arc m r t = N ∧ Matches (N-1) c (shifted m r t) d := by
  dsimp only
  generalize hr : k-m = r
  have rp : 1 ≤ r := by omega
  rw [show k = m+r by omega]
  constructor
  · intro h
    have av := avoiding_of_no_solution hm rp strict h
    obtain ⟨_,d,alt⟩ := boundary hm rp le_rfl av
    refine ⟨d,?_⟩
    rcases alt with ⟨eq,lo⟩|⟨t,tl,rt,tt,eq,first,mid⟩
    · left
      refine ⟨eq,?_⟩
      rw [← eq] at av ⊢
      exact standard_forced hm rp av lo
    · exact Or.inr ⟨t,by omega,by omega,eq,shifted_forced hm rp tl rt tt eq av first mid⟩
  · rintro ⟨d,⟨eq,h⟩ | ⟨t,tl,tm,eq,h⟩⟩
    · exact relabel h (base_lower hm (by omega) (by omega) strict)
    · exact relabel h (shifted_lower hm (by omega) tl tm (by omega) strict)

/-- Even with one extra copy, there are exactly two normalized words. -/
theorem rigid_nineteen (strict : Bool) (c : Colouring) :
    ¬Solution 19 20 4180 strict c ↔ ∃ d, Matches 4180 c (shifted 19 1 4) d ∨ Matches 4180 c (shifted 19 1 5) d := by
  change ¬Solution 19 20 (value 19 (20-19)-1) strict c ↔ _
  have aux := extremal_iff 19 20 (by decide) (by decide) strict c
  dsimp only at aux
  rw [aux]
  constructor
  · rintro ⟨d,⟨eq,_⟩|⟨t,lo,hi,eq,h⟩⟩
    · exact (by decide : base 19 (20-19) ≠ value 19 (20-19)) eq |>.elim
    · have et : t = 4 ∨ t = 5 := by interval_cases t <;> revert eq <;> decide
      rcases et with rfl|rfl
      · exact ⟨d,Or.inl h⟩
      · exact ⟨d,Or.inr h⟩
  · rintro ⟨d,h|h⟩
    · exact ⟨d,Or.inr ⟨4,by decide,by decide,by decide,h⟩⟩
    · exact ⟨d,Or.inr ⟨5,by decide,by decide,by decide,h⟩⟩

end WeakSchur.Repeat
