import WeakSchur.Mirror

/-! If two consecutive positions agree, their colour propagates in both
directions. The arithmetic identity is y = 2x - q. -/
namespace WeakSchur.Repeat
open Finset
variable {m r b n x y q : ℤ} {c : Colouring} {d : Bool} {S B : Bag}

theorem choose_support {U : Bag} (h : S ⊆ U)
    (cs : cnt S ≤ m) (cu : m ≤ cnt U) :
    ∃ R : Bag, S ⊆ R ∧ R ⊆ U ∧ cnt R = m := by
  obtain ⟨T,hT,cT,_⟩ := bottom (U \ S) (show 0 ≤ m-cnt S by omega) (by rw [cnt_sub h]; omega)
  have dis : Disjoint S T :=
    disjoint_left.mpr (fun _ hs ht => (mem_sdiff.mp (hT ht)).2 hs)
  refine ⟨S ∪ T,subset_union_left,union_subset h ?_,?_⟩
  · exact fun _ ht => (mem_sdiff.mp (hT ht)).1
  · rw [cnt_union dis]; omega

theorem small_anchor (hm : 3 ≤ m) (hb : b ≤ 3*m-2)
    (cs : cnt S = m) (range : Within S 1 b) (hx : x ∈ S) :
    ∃ p ∈ S.erase x, p ≤ 2*m := by
  have h := cnt_erase hx
  by_contra! g
  have le := card_bound (s := S.erase x) (L := 2*m+1) (R := 3*m-2) (by omega)
    (fun i hi => by
      have := g i hi
      have := (range i (mem_erase.mp hi).2).2
      omega)
  omega

theorem safe_anchor (hm : 3 ≤ m) (hb : b ≤ 3*m-2)
    (cs : cnt S = m) (range : Within S 1 b) (hx : x ∈ S) :
    ∃ p ∈ S.erase x, 2 ≤ p ∧ p ≤ 2*m+1 := by
  let A := S.erase x
  have h : cnt A = m-1 := by rw [show A = _ from rfl,cnt_erase hx,cs]
  have le : m-2 ≤ cnt (A.erase 1) := by
    by_cases hi : 1 ∈ A
    · rw [cnt_erase hi]; omega
    · rw [erase_eq_of_notMem hi]; omega
  by_contra! g
  have low : ∀ i ∈ A.erase 1, 2*m+2 ≤ i := by
    intro i hi
    obtain ⟨ne,ii⟩ := mem_erase.mp hi
    have := (range i (mem_erase.mp ii).2).1
    have := g i ii (by omega)
    omega
  have size := card_bound (s := A.erase 1) (L := 2*m+2) (R := 3*m-2) (by omega)
    (fun i hi => ⟨low i hi,le_trans (range i (mem_erase.mp (mem_erase.mp hi).2).2).2 hb⟩)
  omega

theorem bridge_room (hm : 3 ≤ m) (hr : 1 ≤ r) :
    4*m^2-3*m+1+(r-1)*(2*m)+r*(2*m+1) ≤ base m r := by
  let u := m-3
  have u0 : 0 ≤ u := by unfold u; omega
  have v : 0 ≤ (r-1)*(r-2) := by
    rcases (show r = 1 ∨ 2 ≤ r by omega) with h|h
    · rw [h]; norm_num
    · exact mul_nonneg (by omega) (by omega)
  have g : 0 ≤ u*(u^2+u*(r-1)+5*u+(r-1)+6) := by
    apply mul_nonneg u0
    nlinarith [mul_nonneg u0 (show 0 ≤ r-1 by omega)]
  unfold u at g
  linarith only [base_expand m r,g,v]

theorem bridge (hm : 3 ≤ m) (hr : 1 ≤ r) (en : base m r - 1 ≤ n)
    (av : Avoiding c m r n) (hb : b ≤ 3*m-2)
    (cs : cnt S = m) (ct : cnt B = m) (rs : Solid c d S) (bt : Solid c (!d) B)
    (sr : Within S 1 b) (br : Within B 1 b)
    (hx : x ∈ S) (hq : q ∈ S) (hy : y ∈ B) (nq : q ≠ x)
    (eq : y = 2*x-q) (ne : x ≤ y+1) : False := by
  obtain ⟨u,hu,su⟩ := small_anchor hm hb cs sr hx
  have safe : ∃ v ∈ B.erase y, 2 ≤ v ∧ v ≤ 2*m+1 ∧ (v ≤ 2*m ∨ 1 ∈ B) := by
    by_cases hi : 1 ∈ B
    · obtain ⟨v,hv,pv,sv⟩ := safe_anchor hm hb ct br hy
      exact ⟨v,hv,pv,sv,Or.inr hi⟩
    obtain ⟨v,hv,sv⟩ := small_anchor hm hb ct br hy
    have g := (br v (mem_erase.mp hv).2).1
    have ne : v ≠ 1 := fun h => hi (h ▸ (mem_erase.mp hv).2)
    exact ⟨v,hv,by omega,by omega,Or.inl sv⟩
  obtain ⟨v,hv,pv,sv,imp⟩ := safe
  let Z := wt S+x+(r-1)*u
  let Y := wt B+r*v
  let C := Z+(wt (B.erase y)+r*v)
  have g : C = Y+(wt (S.erase x)+q+(r-1)*u) := by
    unfold C Z Y
    rw [wt_erase hy,wt_erase hx]
    omega
  have dis : Disjoint S B := by
    apply disjoint_left.mpr
    intro i s t
    exact colour_ne _ ((bt i t).2.symm.trans (rs i s).2)
  have upper := max_sum (s := S ∪ B) (m := 2*m) (R := 3*m-2)
    (by rw [cnt_union dis,cs,ct]; omega)
    (fun i hi => by
      rcases mem_union.mp hi with h|h
      · exact le_trans (sr i h).2 hb
      · exact le_trans (br i h).2 hb)
  rw [wt_union dis] at upper
  have cap : C ≤ n := by
    unfold C Z
    rw [wt_erase hy]
    rcases imp with h|h
    · linarith only [en,bridge_room hm hr,ne,upper,hr,
        mul_le_mul_of_nonneg_left su (show 0 ≤ r-1 by omega),
        mul_le_mul_of_nonneg_left h (show 0 ≤ r by omega)]
    have one : 1 ∈ S ∪ B := mem_union_right _ h
    have c1 : cnt ((S ∪ B).erase 1) = 2*m-1 := by
      rw [cnt_erase one,cnt_union dis,cs,ct]; omega
    have hi := max_sum c1 (R := 3*m-2) (fun i hi => by
      rcases mem_union.mp (mem_erase.mp hi).2 with a|a
      · exact le_trans (sr i a).2 hb
      · exact le_trans (br i a).2 hb)
    rw [wt_erase one,wt_union dis] at hi
    linarith only [en,bridge_room hm hr,ne,hi,hm,
      mul_le_mul_of_nonneg_left su (show 0 ≤ r-1 by omega),
      mul_le_mul_of_nonneg_left sv (show 0 ≤ r by omega)]
  have v0 := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ v by omega)
  have u0 := mul_nonneg (show 0 ≤ r-1 by omega)
    (show 0 ≤ u by have := (rs _ (mem_erase.mp hu).2).1; omega)
  have zbig : b < Z := by
    have := (bt _ hy).1
    have := (rs _ hq).1
    have f : 2 ≤ x := by omega
    have gs := min_sum cs (L := 1) (fun _ hi => (rs _ hi).1)
    unfold Z
    nlinarith only [hm,hb,gs,f,u0,sq_nonneg (m-3)]
  have ybig : b < Y := by
    have gt := min_sum ct (L := 1) (fun _ hi => (bt _ hi).1)
    unfold Y
    nlinarith only [hm,hb,gt,hr,pv,sq_nonneg (m-3),mul_le_mul_of_nonneg_left pv (by omega : 0 ≤ r)]
  have hc := (bt.sub (erase_subset y B)).pos
  have hd := (rs.sub (erase_subset x S)).pos
  rw [cnt_erase hy,ct] at hc
  rw [cnt_erase hx,cs] at hd
  have nz : Z ∉ B.erase y := fun h => (not_le.mpr zbig) (br _ (mem_erase.mp h).2).2
  have ny : Y ∉ S.erase x := fun h => (not_le.mpr ybig) (sr _ (mem_erase.mp h).2).2
  have zc : c Z = !d :=
    av.force cs rs hx (mem_erase.mp hu).2 (show Z ≤ n by unfold C at cap; omega)
  have yc : c Y = !(!d) :=
    av.one ct bt (mem_erase.mp hv).2 (show Y ≤ n by have := (rs _ hq).1; omega)
  rw [Bool.not_not] at yc
  have cp := av.shift (by rw [cnt_erase hy,ct]) (bt.sub (erase_subset y B)) hv
    (by have := (bt _ hy).1; have := (br _ hy).2; omega) nz zc cap
  have cq := av.shiftTwo (by rw [cnt_erase hx,cs]) (rs.sub (erase_subset x S))
    (mem_erase.mpr ⟨nq,hq⟩) hu (by have := (br _ hy).2; have := (bt _ hy).1; omega)
    ny yc (by rw [← g]; exact cap)
  rw [← g] at cq
  exact colour_ne _ (cp.symm.trans cq)

end WeakSchur.Repeat
