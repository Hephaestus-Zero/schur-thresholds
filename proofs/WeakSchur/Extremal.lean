import WeakSchur.Rigidity
import WeakSchur.Formula

/-! A necessary and sufficient description. Matches uses either choice
of colour names, and compares the functions only on the finite interval. -/
open Finset
namespace WeakSchur
variable {k n : ℤ} {c f : Colouring} {d : Bool}

theorem Matches.avoid (h : Matches n c f d) (av : Avoid f k n) (hk : 1 ≤ k) :
    Avoid c k n := by
  intro a s cs col top bad
  have lo := col.pos
  have he := h (wt s) (by omega) top
  have all : Solid f (f (wt s)) s := by
    intro x hx
    obtain ⟨p,q⟩ := col x hx
    have g := (col.sub (erase_subset x s)).pos
    rw [wt_erase hx,cnt_erase hx,cs] at g
    have e := h x p (by omega)
    have r : (if f x then !d else d) = (if f (wt s) then !d else d) :=
      e.symm.trans (q.trans (bad.symm.trans he))
    refine ⟨p,?_⟩
    cases d <;> cases fx : f x <;> cases fy : f (wt s) <;> simp_all
  exact av (f (wt s)) s cs all top rfl

/-- Exact classification on the last avoidable interval. -/
theorem extremal_iff (k : ℤ) (hk : 5 ≤ k) (c : Colouring) :
    Avoid c k (answer k-1) ↔
      ∃ d : Bool, (k ≤ 19 ∧ Matches (answer k-1) c (extended k) d) ∨
        ∃ t : ℤ, 19 ≤ k ∧ k-4 ≤ 4*t ∧ 4*t ≤ k ∧ Matches (answer k-1) c (blocks k t) d := by
  constructor
  · intro av
    obtain ⟨d,alt⟩ := classify hk av
    refine ⟨d,?_⟩
    rcases alt with ⟨e,m⟩|⟨t,_,_,eq,m⟩
    · exact Or.inl ⟨(crossover hk).1.mp e,m⟩
    · obtain ⟨a,b,g⟩ := (maximizers hk).mp eq
      exact Or.inr ⟨t,a,b,g,m⟩
  · rintro ⟨d,⟨small,m⟩|⟨t,big,g,l,m⟩⟩
    · apply m.avoid _ (by omega)
      rw [← (crossover hk).1.mpr small]
      exact extended_avoid hk
    · apply m.avoid _ (by omega)
      rw [← (maximizers hk).mpr ⟨big,g,l⟩]
      exact blocks_avoid hk (by omega) (by omega)

/-- Up to exchange of colours the only 364-point pattern is B R^42 B^286 R^35. -/
theorem rigid_eight (c : Colouring) :
    Avoid c 8 364 ↔ ∃ d : Bool, Matches 364 c (extended 8) d := by
  change Avoid c 8 (answer 8-1) ↔ ∃ d : Bool, Matches (answer 8-1) c (extended 8) d
  rw [extremal_iff _ (by decide)]
  norm_num

/-- Up to exchange of colours the two 4769-point patterns have 4 or 5 initial blues. -/
theorem rigid_twenty (c : Colouring) :
    Avoid c 20 4769 ↔ ∃ d : Bool,
      Matches 4769 c (blocks 20 4) d ∨ Matches 4769 c (blocks 20 5) d := by
  change Avoid c 20 (answer 20-1) ↔ _
  rw [extremal_iff _ (by decide)]
  constructor
  · rintro ⟨d,⟨bad,_⟩|⟨t,_,lo,hi,g⟩⟩
    · omega
    · have e : t = 4 ∨ t = 5 := by omega
      rcases e with rfl|rfl
      · exact ⟨d,Or.inl g⟩
      · exact ⟨d,Or.inr g⟩
  · rintro ⟨d,m|m⟩
    · exact ⟨d,Or.inr ⟨4,by decide,by decide,by decide,m⟩⟩
    · exact ⟨d,Or.inr ⟨5,by decide,by decide,by decide,m⟩⟩

end WeakSchur
