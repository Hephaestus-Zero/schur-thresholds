import WeakSchur.Colour
import WeakSchur.Numbers

/-! A small pair of opposite-coloured anchor sets forces a short period. -/
open Finset
namespace WeakSchur

variable {c : Colouring} {d : Bool} {s t : Bag} {k b x N P δ : ℤ}

theorem period (av : Avoid c k N) (cs : cnt s = k-1) (ct : cnt t = k-1)
    (rs : Solid c d s) (bt : Solid c (!d) t)
    (sr : Within s 1 b) (tr : Within t 1 b)
    (pos : 0 ≤ b) (low : b < x) (top : x+(wt s+wt t) ≤ N) :
    c (x+(wt s+wt t)) = c x := by
  have sp := le_trans (cnt_nonneg s) rs.pos
  have tp := le_trans (cnt_nonneg t) bt.pos
  have ns : ∀ y : ℤ, b < y → y ∉ s := fun _ hy h => (not_le.mpr hy) (sr _ h).2
  have nt : ∀ y : ℤ, b < y → y ∉ t := fun _ hy h => (not_le.mpr hy) (tr _ h).2
  by_cases e : c x = d
  · have e1 := av.shift cs rs (by omega) (ns x low) e (by omega)
    have e2 := av.shift ct bt (by omega) (nt (x+wt s) (by omega)) e1 (by omega)
    rw [← add_assoc,e2,e,Bool.not_not]
  · have g := other_colour e
    have e1 := av.shift ct bt (by omega) (nt x low) g (by omega)
    rw [Bool.not_not] at e1
    have e2 := av.shift cs rs (by omega) (ns (x+wt t) (by omega)) e1 (by omega)
    rw [add_comm (wt s),← add_assoc,e2,g]

theorem even_tail {x : ℤ} (step : ∀ y, b < y → y ≤ N → c (y+δ) = c y)
    (gap : δ = 1 ∨ δ = 2) (e : ℤ) (be : b < e) (eb : e ≤ b+2)
    (ev : e % 2 = 0) (a : b < x) (f : x ≤ N) (even : x % 2 = 0) :
    c x = c e := by
  by_cases h : x = e
  · rw [h]
  have lo : b < x-2 := by omega
  have h2 : c x = c (x-2) := by
    rcases gap with h1|h1
    · have g := step (x-1) (by omega) (by omega)
      have j := step (x-2) lo (by omega)
      rw [show x-1+δ = x by omega] at g
      rw [show x-2+δ = x-1 by omega] at j
      exact g.trans j
    · have j := step (x-2) lo (by omega)
      rw [show x-2+δ = x by omega] at j
      exact j
  exact h2.trans (even_tail (x := x-2) step gap e be eb ev lo (by omega) (by omega))
termination_by (x-b).toNat
decreasing_by omega

theorem odd_mem (h : wt s % 2 ≠ 0) : ∃ u ∈ s, u % 2 ≠ 0 := by
  by_contra! bad
  have eq : wt s = 2 * ∑ u ∈ s, u/2 := by
    unfold wt
    rw [two_mul, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := bad i hi
    omega
  omega


/-- Both shifts can be applied around an alternating prefix. -/
theorem end_alternate {n : ℤ} (av : Avoid c k n) (hk : 5 ≤ k) (en : answer k-1 ≤ n)
    (odd : ∀ i, 1 ≤ i → i ≤ 2*k-1 → i%2=1 → c i = d)
    (even : ∀ i, 1 ≤ i → i ≤ 2*k → i%2=0 → c i = !d) : False := by
  let I := Icc (1:ℤ) (k-1)
  let S := I.image (fun i => 2*i-1)
  let B := I.image (fun i => 2*i)
  have si : Set.InjOn (fun i : ℤ => 2*i-1) ↑I := by
    intro i _ j _ h; dsimp at h; omega
  have bi : Set.InjOn (fun i : ℤ => 2*i) ↑I := by
    intro i _ j _ h; dsimp at h; omega
  have ci : cnt I = k-1 := by unfold I; rw [cnt_Icc (by omega)]; omega
  have cs : cnt S = k-1 := by unfold cnt S; rw [card_image_of_injOn si]; exact ci
  have ct : cnt B = k-1 := by unfold cnt B; rw [card_image_of_injOn bi]; exact ci
  have sr : Within S 1 (2*k-1) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp hu
    omega
  have br : Within B 1 (2*k-1) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp hu
    omega
  have rs : Solid c d S := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp hu
    exact ⟨by omega,odd _ (by omega) (by omega) (by omega)⟩
  have bt : Solid c (!d) B := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp hu
    exact ⟨by omega,even _ (by omega) (by omega) (by omega)⟩
  have v : 2*k-3 ∈ S := mem_image.mpr ⟨k-1,mem_Icc.mpr ⟨by omega,le_rfl⟩,by omega⟩
  have w : 2*k-1 ∉ S := by
    intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    have := mem_Icc.mp hu
    omega
  let A := insert (2*k-1) (S.erase (2*k-3))
  have no : 2*k-1 ∉ S.erase (2*k-3) := fun h => w (mem_erase.mp h).2
  have ac : cnt A = k-1 := by unfold A; rw [cnt_insert no,cnt_erase v]; omega
  have aw : wt A = wt S+2 := by unfold A; rw [wt_insert no,wt_erase v]; omega
  have ar : Within A 1 (2*k-1) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|g
    · omega
    · exact sr _ (mem_erase.mp g).2
  have ak : Solid c d A := (rs.sub (erase_subset _ _)).insert (by omega)
    (odd _ (by omega) (by omega) (by omega))
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro i h g
    exact colour_ne _ ((bt i g).2.symm.trans (ak i h).2)
  have up := max_sum (s := A ∪ B) (m := 2*k-2) (R := 2*k-1) (by rw [cnt_union dis,ac,ct]; omega)
    (fun i hi => by
      rcases mem_union.mp hi with h|h
      · exact (ar _ h).2
      · exact (br _ h).2)
  rw [wt_union dis] at up
  have u := upper_const (s := B) (R := 2*k-1) (fun _ h => (br _ h).2)
  rw [ct] at u
  have fit : 2*k + wt B ≤ n-(wt A+wt B) := by
    linarith only [up,u,room hk,en,hk]
  have step : ∀ y, 2*k-1 < y → y ≤ n-(wt A+wt B) → c (y+2) = c y := by
    intro y lo hi
    have g := period av ac ct ak bt ar br (by omega) lo (by omega)
    have h := period av cs ct rs bt sr br (by omega) (show 2*k-1 < y+2 by omega) (by omega)
    rw [show y+2+(wt S+wt B) = y+(wt A+wt B) by omega] at h
    exact h.symm.trans g
  have ev : wt B % 2 = 0 := by
    by_contra bad
    obtain ⟨x,hx,f⟩ := odd_mem bad
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    omega
  have z := ak.pos
  have g := bt.pos
  have tail := even_tail (x := 2*k+wt B) step (Or.inr rfl) (2*k) (by omega) (by omega)
    (by omega) (by omega) fit (by omega)
  have ee := even (2*k) (by omega) le_rfl (by omega)
  have nm : 2*k ∉ B := fun h => by have := (br _ h).2; omega
  have sol := av.shift ct bt (by omega) nm ee (by omega)
  rw [tail,ee] at sol
  exact colour_ne _ sol.symm

end WeakSchur
