import WeakSchur.Extremal

/-! Small diagonal bases, 24 and 52. Each step of the generated certificate
uses just one legal sum, or splits on the colour of a point. -/
namespace WeakSchur.Tiny
open Finset
variable {c : Colouring} {d : Bool}

theorem splitAt {P : Prop} (a d : Bool) (h : a = d → P) (g : a = !d → P) : P := by
  by_cases e : a = d
  · exact h e
  · exact g (other_colour e)
theorem push0 {a d : Bool} (h : a = d → False) : a = !d := other_colour h
theorem push1 {a d : Bool} (h : a = !d → False) : a = d := by
  simpa using other_colour h

theorem bad3 {n : ℤ} (av : Avoid c 3 n) (a b g x : ℤ)
    (test : 1 ≤ a ∧ a < b ∧ b < g ∧ a+b+g=x ∧ x ≤ n)
    (h : c a = d) (i : c b = d) (j : c g = d) (z : c x = d) : False := by
  have f : Solid c d ({g} : Bag) := by
    intro y hy
    rw [mem_singleton] at hy
    subst y
    exact ⟨by omega,j⟩
  have n1 : b ∉ ({g} : Bag) := by simp; omega
  have n2 : a ∉ ({b,g} : Bag) := by simp; omega
  have eq : wt ({a,b,g} : Bag) = x := by
    rw [wt_insert n2,wt_insert n1]
    simp [wt]
    omega
  apply av d _ _ ((f.insert (by omega) i).insert (by omega) h)
  · omega
  · rwa [eq]
  · rw [cnt_insert n2,cnt_insert n1]; simp [cnt]

theorem bad4 {n : ℤ} (av : Avoid c 4 n) (a b g u x : ℤ)
    (test : 1 ≤ a ∧ a < b ∧ b < g ∧ g < u ∧ a+b+g+u=x ∧ x ≤ n)
    (h : c a = d) (i : c b = d) (j : c g = d) (l : c u = d) (z : c x = d) :
    False := by
  have f : Solid c d ({u} : Bag) := by
    intro y hy
    rw [mem_singleton] at hy
    subst y
    exact ⟨by omega,l⟩
  have n1 : g ∉ ({u} : Bag) := by simp; omega
  have n2 : b ∉ ({g,u} : Bag) := by simp; omega
  have n3 : a ∉ ({b,g,u} : Bag) := by simp; omega
  have eq : wt ({a,b,g,u} : Bag) = x := by
    rw [wt_insert n3,wt_insert n2,wt_insert n1]
    simp [wt]
    omega
  apply av d _ _ (((f.insert (by omega) j).insert (by omega) i).insert (by omega) h)
  · omega
  · rwa [eq]
  · rw [cnt_insert n3,cnt_insert n2,cnt_insert n1]; simp [cnt]

def word3 : Colouring := fun i => decide (6 ≤ i ∧ i ≤ 20)
def word4A : Colouring := fun i => decide (10 ≤ i ∧ i ≤ 45)
def word4B : Colouring := fun i => decide (i = 2 ∨ (13 ≤ i ∧ i ≤ 43))
def word4C : Colouring := fun i => decide ((2 ≤ i ∧ i ≤ 12) ∨ 43 ≤ i)

theorem take_first {S : Bag} (pos : 0 < cnt S) (r : Solid c d S) :
    ∃ x : ℤ, ∃ T : Bag, cnt T = cnt S - 1 ∧ wt S = x + wt T ∧
      1 ≤ x ∧ c x = d ∧ Solid c d T ∧ (∀ i ∈ T, x < i) ∧ x ∈ S ∧ T ⊆ S := by
  let x := S.min' (cnt_pos pos)
  have h : x ∈ S := min'_mem _ _
  refine ⟨x,S.erase x,cnt_erase h,by rw [wt_erase h]; omega,
    (r _ h).1,(r _ h).2,r.sub (erase_subset _ _),?_,h,erase_subset _ _⟩
  intro i hi
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  exact lt_of_le_of_ne (min'_le _ _ mem) (Ne.symm ne)

theorem empty_sum {s : Bag} (h : cnt s = 0) : wt s = 0 := by
  have e : s = ∅ := card_eq_zero.mp (by unfold cnt at h; omega)
  simp [e,wt]

theorem check3 (w : Colouring) (ok : ∀ i j k : ℤ, 1 ≤ i → i < j → j < k →
    i+j+k ≤ 23 → ∀ d : Bool, w i = d → w j = d → w k = d → w (i+j+k) ≠ d) :
    Avoid w 3 23 := by
  intro a s cs r h e
  obtain ⟨i,t,ct,wt1,hi,ci,rt,lit,_,_⟩ := take_first (by omega) r
  obtain ⟨j,u,cu,wt2,_,cj,ru,lju,jt,_⟩ := take_first (by omega) rt
  obtain ⟨k,v,cv,wt3,_,ck,_,_,ku,_⟩ := take_first (by omega) ru
  have := empty_sum (show cnt v = 0 by omega)
  apply ok i j k hi (lit _ jt) (lju _ ku) (by omega) a ci cj ck
  rwa [show i+j+k = wt s by omega]

theorem check4 (w : Colouring) (ok : ∀ i j k l : ℤ, 1 ≤ i → i < j → j < k → k < l →
    i+j+k+l ≤ 51 → ∀ d : Bool, w i = d → w j = d → w k = d → w l = d →
    w (i+j+k+l) ≠ d) : Avoid w 4 51 := by
  intro a s cs r h e
  obtain ⟨i,t,ct,wt1,hi,ci,rt,lit,_,_⟩ := take_first (by omega) r
  obtain ⟨j,u,cu,wt2,_,cj,ru,lju,jt,_⟩ := take_first (by omega) rt
  obtain ⟨k,v,cv,wt3,_,ck,rv,lkv,ku,_⟩ := take_first (by omega) ru
  obtain ⟨l,z,cz,wt4,_,cl,_,_,lv,_⟩ := take_first (by omega) rv
  have := empty_sum (show cnt z = 0 by omega)
  apply ok i j k l hi (lit _ jt) (lju _ ku) (lkv _ lv) (by omega) a ci cj ck cl
  rwa [show i+j+k+l = wt s by omega]

theorem valid3 : Avoid word3 3 23 := by
  apply check3
  intro i j k hi hj hk h d
  cases d <;> simp [word3] <;> omega

theorem valid4A : Avoid word4A 4 51 := by
  apply check4
  intro i j k l hi hj hk hl h d
  cases d <;> simp [word4A] <;> omega

theorem valid4B : Avoid word4B 4 51 := by
  apply check4
  intro i j k l hi hj hk hl h d
  cases d <;> simp [word4B] <;> omega

theorem valid4C : Avoid word4C 4 51 := by
  apply check4
  intro i j k l hi hj hk hl h d
  cases d <;> simp [word4C] <;> omega

end WeakSchur.Tiny
