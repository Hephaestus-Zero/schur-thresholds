import WeakSchur.Colour
import WeakSchur.Numbers

/-! The two interval colourings which meet the upper bound. -/
open Finset
namespace WeakSchur

variable {k t : ℤ} {s : Bag}

def blocks (k t : ℤ) : Colouring := fun x => decide (x ≤ t ∨ U k t ≤ x)
def extended (k : ℤ) : Colouring := fun x => decide (x ≤ 1 ∨ (U k 1 ≤ x ∧ x < F k 1))

/-- A blue sum is bounded below by the first t positions plus k-t
positions beginning at U. -/
theorem blue_min (hk : 5 ≤ k) (ht : 0 ≤ t) (htk : t ≤ k-1) (cs : cnt s = k)
    (g : ∀ x ∈ s, 1 ≤ x ∧ (x ≤ t ∨ U k t ≤ x)) : F k t ≤ wt s := by
  have cut : t < U k t := by
    unfold U
    have := K_big hk
    have := mul_nonneg (show 0 ≤ k by omega) ht
    omega
  let a := Icc 1 t
  let b := Icc (U k t) (U k t+k-t-1)
  have d : Disjoint a b := by
    apply disjoint_left.mpr
    intro x ha hb
    have := (mem_Icc.mp ha).2
    have := (mem_Icc.mp hb).1
    omega
  have ca : cnt a = t := by rw [show a = _ from rfl, cnt_Icc (by omega)]; omega
  have cb : cnt b = k-t := by unfold b; rw [cnt_Icc (by omega)]; omega
  have eq : cnt (a ∪ b) = cnt s := by rw [cnt_union d]; omega
  have sum : wt (a ∪ b) = F k t := by
    rw [wt_union d]
    unfold a b
    have pa := wt_Icc (L := 1) (R := t) (by omega)
    have pb := wt_Icc (L := U k t) (R := U k t+k-t-1) (by omega)
    linarith only [pa,pb,F_sum k t]
  rw [← sum]
  apply compare_wt eq (U k t+k-t-1)
  · intro x hx _
    rcases mem_union.mp hx with h|h
    · have := (mem_Icc.mp h).2; omega
    · exact (mem_Icc.mp h).2
  · intro x hx n
    obtain ⟨pos,h⟩ := g _ hx
    by_contra! lt
    apply n
    rcases h with h|h
    · exact mem_union_left _ (mem_Icc.mpr ⟨pos,h⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨h,by omega⟩)

theorem red_min (cs : cnt s = k) (g : ∀ x ∈ s, t < x) : U k t ≤ wt s := by
  have p := min_sum cs (L := t+1) (fun x hx => by have := g x hx; omega)
  unfold U
  linarith only [p,twoK k]

theorem blocks_avoid (hk : 5 ≤ k) (ht : 0 ≤ t) (htk : t ≤ k-1) :
    Avoid (blocks k t) k (F k t - 1) := by
  intro d s cs col h
  cases d with
  | true =>
    have lo := blue_min hk ht htk cs (by simpa [Solid, blocks] using col)
    omega
  | false =>
    have lo : U k t ≤ wt s := red_min cs (by
      intro x hx
      have := (col x hx).2
      simp [blocks] at this
      omega)
    simp [blocks,lo]

theorem far_red_min (cs : cnt s = k) (g : ∀ x ∈ s, 2 ≤ x)
    {x : ℤ} (hx : x ∈ s) (fx : F k 1 ≤ x) : E k ≤ wt s := by
  have ce : cnt (s.erase x) = k-1 := by rw [cnt_erase hx,cs]
  have e := min_sum ce (L := 2) (fun _ hy => g _ (mem_erase.mp hy).2)
  rw [wt_erase hx] at e
  linarith only [e,E_eq k,twoK k,fx]

/-- The four-block construction of Ahmed, Boza, Revuelta and Sanz. -/
theorem extended_avoid (hk : 5 ≤ k) : Avoid (extended k) k (E k - 1) := by
  intro d s cs col h
  cases d with
  | true =>
    have lo : F k 1 ≤ wt s := by
      apply blue_min hk (by omega) (by omega) cs
      intro x hx
      obtain ⟨g,p⟩ := col x hx
      simp [extended] at p
      exact ⟨g,p.imp_right And.left⟩
    have le := col.pos
    simp [extended, show ¬ wt s ≤ 1 by omega, not_lt.mpr lo]
  | false =>
    have bottom : ∀ x ∈ s, 2 ≤ x := by
      intro x hx
      have := (col x hx).2
      simp [extended] at this
      omega
    have top : ∀ x ∈ s, x ≤ U k 1 - 1 := by
      intro x hx
      have := (col x hx).2
      simp [extended] at this
      by_contra! g
      have := far_red_min cs bottom hx (by omega)
      omega
    have lo : U k 1 ≤ wt s := red_min cs (fun _ hx => by have := bottom _ hx; omega)
    have hi : wt s < F k 1 := by
      have up := max_sum cs top
      have e := E_eq k
      unfold U at up
      linarith only [up,e,twoE k,twoK k,congrArg (k * ·) (twoK k),
        mul_pos (show 0 < k-1 by omega) (show 0 < k-4 by omega)]
    simp [extended,lo,hi]

theorem lower (hk : 5 ≤ k) : ∃ c, Avoid c k (answer k - 1) := by
  unfold answer
  rcases le_total (F k (peak k)) (E k) with h|h
  · rw [max_eq_left h]
    exact ⟨_,extended_avoid hk⟩
  · rw [max_eq_right h]
    exact ⟨_,blocks_avoid hk (by unfold peak; omega) (by unfold peak; omega)⟩

end WeakSchur
