import WeakSchur.Far

/-! Red anchors forbid a whole family of reflections. The endpoint case
can also be excluded since one duplicate can be moved. -/
namespace WeakSchur.Repeat
open Finset
variable {m r b j p q n : ℤ} {c : Colouring} {d : Bool} {S : Bag}

theorem two_out {x y : ℤ} (cs : cnt S = m-1) (col : Solid c d S)
    (hj : j ∈ S) (l : ∀ z ∈ S, z ≤ j)
    (hx : j < x) (hy : x < y) (ex : c x = d) (ey : c y = d) :
    let Z := insert y (insert x (S.erase j))
    cnt Z = m ∧ Solid c d Z ∧ wt Z = y+x+wt S-j := by
  have a := (col _ hj).1
  have nx : x ∉ S.erase j := fun h => (not_le.mpr hx) (l _ (mem_erase.mp h).2)
  have ny : y ∉ insert x (S.erase j) := by
    intro h
    rcases mem_insert.mp h with e|e
    · omega
    · have := l _ (mem_erase.mp e).2; omega
  refine ⟨?_,((col.sub (erase_subset j S)).insert (by omega) ex).insert (by omega) ey,?_⟩
  · rw [cnt_insert ny,cnt_insert nx,cnt_erase hj]; omega
  · rw [wt_insert ny,wt_insert nx,wt_erase hj]; omega

theorem mirror (hm : 3 ≤ m) (hr : 1 ≤ r)
    (av : Avoiding c m r n) (hj : j ∈ row c d (2*m-1))
    (cj : cnt (row c d j) = m-1)
    (hp : p ∈ row c d j) (pl : ∀ x ∈ row c d j, p ≤ x)
    (hb : 2*m ≤ b) (eb : b ∈ row c (!d) b) (cb : cnt (row c (!d) b) = m)
    (hq : q ∈ row c (!d) b) (ql : ∀ x ∈ row c (!d) b, q ≤ x)
    (fit : (wt (row c (!d) b)+r*q)+(wt (row c d j)+r*p) ≤ n) :
    b ≤ 3*m-2 := by
  let S := row c d j
  let B := row c (!d) b
  let a := wt S+r*p
  let T := wt B+r*q
  change T+a ≤ n at fit
  have cs : cnt S = m-1 := cj
  have ct : cnt B = m := cb
  have hc := mem_row.mp hj
  have bs : b ∈ B := eb
  have js : j ∈ S := mem_row.mpr ⟨hc.1,le_rfl,hc.2.2⟩
  have rs : Solid c d S := row_solid _ _ _
  have bt : Solid c (!d) B := row_solid _ _ _
  have sl : ∀ z ∈ S, z ≤ j := fun _ h => (mem_row.mp h).2.1
  have pj : p < j := by
    have := card_bound (s := S) (L := p) (R := j)
      (by have := pl j js; omega) (fun i hi => ⟨pl _ hi,sl _ hi⟩)
    omega
  have qb : q < b := by
    have := card_bound (s := B) (L := q) (R := b)
      (by have := ql b eb; omega) (fun i hi => ⟨ql _ hi,(mem_row.mp hi).2.1⟩)
    omega
  have pn := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ p by have := (rs p hp).1; omega)
  have qn := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ q by have := (bt q hq).1; omega)
  have ap : 0 < a := by have := rs.pos; unfold a; omega
  have top : b < T := by
    have g := (bt.sub (erase_subset b B)).pos
    rw [cnt_erase bs,wt_erase bs] at g
    unfold T; omega
  have blue : c (T+a) = !d := by
    have red : c T = !(!d) := av.one ct bt hq (by omega)
    rw [Bool.not_not] at red
    exact av.shift cs rs hp (by omega) (fun h => by have := sl _ h; omega) red fit
  have red : c (b+a) = d := by
    by_contra ne
    have ng : b+a ∉ B.erase b := by
      intro h
      have := (mem_row.mp (mem_erase.mp h).2).2.1
      omega
    have cd := cnt_erase bs
    rw [ct] at cd
    have eq : b+a+(wt (B.erase b)+r*q) = T+a := by rw [wt_erase bs]; unfold T; omega
    have g := av.shift cd (bt.sub (erase_subset b B))
      (mem_erase.mpr ⟨by omega,hq⟩ : q ∈ B.erase b) (by omega) ng
      (other_colour ne) (by rw [eq]; exact fit)
    rw [eq,blue,Bool.not_not] at g
    exact colour_ne _ g
  let D := stock c d (j+1) (b-1)
  have avoid : ∀ x ∈ D, ∀ y ∈ D, x < y → x+y = j+b → False := by
    intro x hx y hy lt eq
    obtain ⟨⟨x1,_⟩,cx⟩ := mem_stock.mp hx
    obtain ⟨_,cy⟩ := mem_stock.mp hy
    obtain ⟨cz,col,wz⟩ := two_out cs rs js sl (by omega : j < x) lt cx cy
    have px : p ∈ insert y (insert x (S.erase j)) :=
      mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨by omega,hp⟩))
    have sum : wt (insert y (insert x (S.erase j)))+r*p = b+a := by unfold a; omega
    have g := av.one cz col px (by rw [sum]; omega)
    rw [sum,red] at g
    exact colour_ne _ g.symm
  have rv := cnt_rows c d (show 0 ≤ j by omega)
  obtain ⟨hole,non⟩ := holeCount cb eb (show 0 ≤ j by omega) (by omega)
  have bd : b ≤ 3*m-1-cnt (row c (!d) j) := by
    by_contra! big
    obtain ⟨x,hx,y,hy,lt,eq⟩ := pair_in (z := j+b) (stock_range _ _ _ _) hole non
      (by omega) (by omega)
    exact avoid x hx y hy lt eq
  by_contra! big
  have := cnt_nonneg (row c (!d) j)
  have be : b = 3*m-1 := by omega
  have je : j = m-1 := by omega
  have full : ∀ i, 1 ≤ i → i ≤ j → i ∈ S := by
    intro i lo hi
    by_contra h
    have le := card_bound (s := insert i S) (L := 1) (R := j) (by omega)
      (fun z hz => by
        rcases mem_insert.mp hz with rfl|g
        · exact ⟨lo,hi⟩
        · exact ⟨(mem_row.mp g).1,sl _ g⟩)
    rw [cnt_insert h] at le
    omega
  have pe : p = 1 := by
    have := pl 1 (full 1 le_rfl (by omega))
    have := (rs p hp).1
    omega
  have last : b-1 ∉ D := by
    intro h
    have nx : b-1 ∉ S := fun hx => by have := sl _ hx; omega
    have eq : b-1+(wt S+2+(r-1)*p) = b+a := by unfold a; rw [pe]; ring
    have g := av.shiftTwo cs rs (full 2 (by omega) (by omega)) hp (by omega) nx
      (mem_stock.mp h).2 (by rw [eq]; omega)
    rw [eq,red] at g
    exact colour_ne _ g.symm
  have locked : ∀ u, j+1 ≤ u → u ≤ b-1 → (2*u = j+b ∨ j+b-u ∉ D) → u ∈ D := by
    intro u lo hi e
    by_contra no
    have ran : Within (insert u D) (j+1) (b-1) := by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact ⟨lo,hi⟩
      · exact (mem_stock.mp h).1
    change cnt D + _ = _ at hole
    obtain ⟨x,hx,y,hy,lt,eq⟩ := pair_in (z := j+b) (h := m-2) ran
      (by rw [cnt_insert no]; omega) (by omega) (by omega) (by omega)
    rcases mem_insert.mp hx with h|h <;> rcases mem_insert.mp hy with g|g
    · omega
    · rcases e with v|v
      · omega
      · apply v; rwa [show j+b-u = y by omega]
    · rcases e with v|v
      · omega
      · apply v; rwa [show j+b-u = x by omega]
    · exact avoid x h y g lt eq
  have left := locked m (by omega) (by omega) (Or.inr (by rwa [show j+b-m = b-1 by omega]))
  have mid := locked (2*m-1) (by omega) (by omega) (Or.inl (by omega))
  obtain ⟨cz,col,wz⟩ := two_out cs rs js sl (by omega : j < m) (by omega : m < 2*m-1)
    (mem_stock.mp left).2 (mem_stock.mp mid).2
  let Z := insert (2*m-1) (insert m (S.erase j))
  have px : p ∈ Z := mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨by omega,hp⟩))
  have mx : m ∈ Z := mem_insert_of_mem (mem_insert_self _ _)
  have eq : wt Z+m+(r-1)*p = b+a := by
    unfold a Z
    rw [wz,pe]
    linarith only [je,be]
  have g := av.force cz col mx px (by rw [eq]; omega)
  rw [eq,red] at g
  exact colour_ne _ g.symm

end WeakSchur.Repeat
