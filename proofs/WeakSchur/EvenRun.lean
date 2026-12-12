import WeakSchur.Alternation
import WeakSchur.Weights

/-! The odd and even shifts commute. Moving one duplicate from 1 to 3
propagates the parity pattern all the way to the first even total. -/
namespace WeakSchur.Repeat
open Finset
variable {m r b n x y z : ℤ} {c : Colouring} {d : Bool} {S B : Bag}

theorem commute (hm : 3 ≤ m) (hr : 1 ≤ r) (av : Avoiding c m r n)
    (cs : cnt S = m-1) (ct : cnt B = m-1) (rs : Solid c d S) (bt : Solid c (!d) B)
    (sr : Within S 1 (2*m-1)) (br : Within B 1 (2*m-1))
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ B)
    {i : ℤ} (hi : 2*m ≤ i)
    (fit : i+(wt S+x+(r-1)*y)+(wt B+r*z) ≤ n) :
    c (i+(wt S+x+(r-1)*y)+(wt B+r*z)) = c i := by
  let A := wt S+x+(r-1)*y
  let Q := wt B+r*z
  have ap : 0 ≤ A := by
    unfold A
    have := (rs _ hx).1
    have := rs.pos
    have := mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ y by have := (rs _ hy).1; omega)
    omega
  have qp : 0 ≤ Q := by
    unfold Q
    have := bt.pos
    have := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ z by have := (bt _ hz).1; omega)
    omega
  have noS : ∀ u, 2*m ≤ u → u ∉ S :=
    fun _ h g => by have := (sr _ g).2; omega
  have noB : ∀ u, 2*m ≤ u → u ∉ B :=
    fun _ h g => by have := (br _ g).2; omega
  change i+A+Q ≤ n at fit
  change c (i+A+Q) = c i
  by_cases e : c i = d
  · have h : c (i+A) = !d :=
      av.shiftTwo cs rs hx hy (by omega) (noS _ hi) e (by change i+A ≤ n; omega)
    have g := av.shift ct bt hz (by omega) (noB (i+A) (by omega)) h fit
    rw [Bool.not_not] at g
    exact g.trans e.symm
  · have h : c (i+Q) = !(!d) :=
      av.shift ct bt hz (by omega) (noB _ hi) (other_colour e) (by change i+Q ≤ n; omega)
    rw [Bool.not_not] at h
    have g := av.shiftTwo cs rs hx hy (by omega) (noS (i+Q) (by omega)) h
      (by change i+Q+A ≤ n; omega)
    rw [show i+A+Q=i+Q+A by omega]
    exact g.trans (other_colour e).symm

theorem parity_room (hm : 3 ≤ m) (hr : 1 ≤ r) :
    3*m^2-2*m+1+5*r ≤ base m r - 1 := by
  have g := mul_nonneg (show 0 ≤ m-3 by omega) (sq_nonneg m)
  have h := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ m^2+3*m-8 by nlinarith)
  linarith only [base_expand m r,hm,g,h,sq_nonneg r]

theorem finish (hm : 3 ≤ m) (hr : 1 ≤ r) (en : base m r - 1 ≤ n)
    (av : Avoiding c m r n) (hb : 2*m ≤ b) (short : b ≤ 3*m-2)
    (many : ∀ d, m ≤ cnt (row c d b)) : False := by
  obtain ⟨even,odd⟩ := alternating hm hr en av short many
  let I := Icc (1:ℤ) (m-1)
  let S := I.image (fun i => 2*i-1)
  let B := I.image (fun i => 2*i)
  have si : Set.InjOn (fun i : ℤ => 2*i-1) ↑I := by
    intro i _ j _ h; dsimp at h; omega
  have bi : Set.InjOn (fun i : ℤ => 2*i) ↑I := by
    intro i _ j _ h; dsimp at h; omega
  have ci : cnt I = m-1 := by unfold I; rw [cnt_Icc (by omega)]; omega
  have cs : cnt S = m-1 := by unfold cnt S; rw [card_image_of_injOn si]; exact ci
  have ct : cnt B = m-1 := by unfold cnt B; rw [card_image_of_injOn bi]; exact ci
  have iw : 2*wt I = (m-1)*m := by
    unfold I
    linarith only [wt_Icc (L := 1) (R := m-1) (by omega)]
  have sw : wt S = (m-1)^2 := by
    unfold S wt
    rw [sum_image si]
    change ∑ i ∈ I, (2*i-1) = _
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    unfold cnt at ci
    unfold wt at iw
    linarith only [iw,ci]
  have bw : wt B = (m-1)*m := by
    unfold B wt
    rw [sum_image bi]
    change ∑ i ∈ I, 2*i = _
    rw [← mul_sum]
    exact iw
  have sr : Within S 1 (2*m-1) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp hu
    omega
  have br : Within B 1 (2*m-1) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp hu
    omega
  have rs : Solid c (!(c 2)) S := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp hu
    exact ⟨by omega,odd _ (by omega) (by omega) (by omega)⟩
  have bt : Solid c (c 2) B := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp hu
    exact ⟨by omega,even _ (by omega) (by omega) (by omega)⟩
  have bt' : Solid c (!(!(c 2))) B := by rwa [Bool.not_not]
  have one : (1:ℤ) ∈ S := mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,by decide⟩
  have three : (3:ℤ) ∈ S := mem_image.mpr ⟨2,mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have two : (2:ℤ) ∈ B := mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,by decide⟩
  let Z := 2*m+(wt B+r*2)
  have room := (parity_room hm hr).trans en
  have fit : Z+(wt S+1+(r-1)*1)+(wt B+r*2) ≤ n := by
    unfold Z
    linarith only [room,sw,bw]
  have step : ∀ i : ℤ, 2*m ≤ i → i+2 ≤ Z → c (i+2) = c i := by
    intro i h l
    have g := commute hm hr av cs ct rs bt' sr br three one two h (by omega)
    have f := commute hm hr av cs ct rs bt' sr br one one two (show 2*m ≤ i+2 by omega)
      (by omega)
    rw [show i+2+(wt S+1+(r-1)*1)+(wt B+r*2) =
          i+(wt S+3+(r-1)*1)+(wt B+r*2) by omega] at f
    exact f.symm.trans g
  have ee : c (2*m) = c 2 := even (2*m) (by omega) hb (by omega)
  have zp : 2*m ≤ Z := by unfold Z; have := bt.pos; omega
  have ev : Z%2 = (2*m)%2 := by unfold Z; have := twoK m; rw [bw,mul_comm (m-1)]; omega
  have g := (chain step zp le_rfl ev).trans ee
  have no : 2*m ∉ B := fun e => by have := (br _ e).2; omega
  have top : Z ≤ n := by have := rs.pos; have := bt.pos; omega
  have f := av.shift ct bt two (by omega) no ee top
  exact colour_ne _ (f.symm.trans g)

end WeakSchur.Repeat
