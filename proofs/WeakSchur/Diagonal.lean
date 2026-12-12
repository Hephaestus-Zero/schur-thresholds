import WeakSchur.Extremal
import WeakSchur.Small
import WeakSchur.Restricted

/-! Convert a support-size formulation into arbitrary positive multiplicities.
Handle k=m using the weak Schur formula and the two finite certificates. -/
namespace WeakSchur.Repeat
open Finset

variable {m n : ℤ} {c : Colouring} {strict : Bool}

/-- A positive multiplicity vector of total m on at least m points is all ones. -/
theorem no_extra {s : Bag} {f : ℤ → ℤ} (cs : m ≤ cnt s)
    (cf : ∑ i ∈ s, f i = m) (pos : ∀ i ∈ s, 1 ≤ f i) :
    cnt s = m ∧ total s f = wt s := by
  have lo : cnt s ≤ ∑ i ∈ s, f i := by
    simpa [cnt] using card_nsmul_le_sum s f (1:ℤ) pos
  have eq : cnt s = m := by omega
  refine ⟨eq,?_⟩
  apply sum_congr rfl
  intro i hi
  have g := card_nsmul_le_sum (s.erase i) f (1:ℤ)
    (fun a ha => pos a (mem_erase.mp ha).2)
  have h : cnt (s.erase i) ≤ (∑ a ∈ s.erase i, f a) := by simpa [cnt] using g
  rw [cnt_erase hi,sum_erase_eq_sub hi,cf] at h
  have e : f i = 1 := by have := pos i hi; omega
  rw [e,one_mul]

theorem diagonal_iff (hm : 3 ≤ m) : Solution m m n strict c ↔ ¬Avoid c m n := by
  constructor
  · rintro ⟨s,f,cs,_,cf,top,g⟩ av
    obtain ⟨cnt,eq⟩ := no_extra cs cf (fun _ hi => (g _ hi).2.1)
    rw [eq] at top g
    exact av (c (wt s)) s cnt (fun i hi => ⟨(g i hi).1,(g i hi).2.2.2⟩) top rfl
  · intro h
    unfold Avoid at h
    push Not at h
    obtain ⟨d,s,cs,co,fit,e⟩ := h
    refine ⟨s,fun _ => 1,cs.ge,fun _ => cs,by simpa [cnt] using cs,?_,?_⟩
    · simpa [total,wt] using fit
    intro i hi
    have g := (co.sub (erase_subset i s)).pos
    rw [cnt_erase hi,wt_erase hi] at g
    have t : total s (fun _ => 1) = wt s := by simp [total,wt]
    rw [t,e]
    exact ⟨(co i hi).1,le_rfl,by omega,(co i hi).2⟩

theorem large_diagonal (hm : 5 ≤ m) (strict : Bool) : Threshold m m (answer m) strict := by
  refine ⟨fun c => (diagonal_iff (by omega)).mpr (WeakSchur.upper hm c),?_⟩
  obtain ⟨c,h⟩ := WeakSchur.lower hm
  refine ⟨c,?_⟩
  intro n hn sol
  apply (diagonal_iff (by omega)).mp sol
  intro d s cs co top
  exact h d s cs co (by omega)

theorem small_diagonal (hm : 3 ≤ m) (sm : m ≤ 4) (strict : Bool) :
    Threshold m m (base m 0) strict := by
  refine ⟨?_,⟨standard m 0,?_⟩⟩
  · intro c
    apply (diagonal_iff hm).mpr
    interval_cases m
    · exact Tiny.no3 c
    · exact Tiny.no4 c
  · intro n h
    simpa using (base_lower hm (show (0:ℤ) ≤ 0 by decide) h strict)

theorem strictly_above (hm : 5 ≤ m) : base m 0 < answer m := by
  have g : 0 < (m-1)*(m-2) := mul_pos (by omega) (by omega)
  linarith only [base_expand m 0,twoE m,E_le m,g]

theorem unique {m k a b : ℤ} {strict : Bool}
    (ha : Threshold m k a strict) (hb : Threshold m k b strict) : a = b := by
  obtain ⟨f,u⟩ := ha.2
  obtain ⟨g,v⟩ := hb.2
  rcases lt_trichotomy a b with h|h|h
  · exact (v a h (ha.1 g)).elim
  · exact h
  · exact (u b h (hb.1 f)).elim

end WeakSchur.Repeat
