import WeakSchur.Period

/-! A majority in a short prefix is closed under x + y - z for distinct
members. Otherwise the same endpoint is reached in opposite colours. -/
namespace WeakSchur
open Finset
variable {c : Colouring} {d : Bool} {k b n x y z : ℤ}

def Closed (R : Bag) (b : ℤ) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ≠ y → z ≠ x → z ≠ y →
    1 ≤ x+y-z → x+y-z ≤ b → x+y-z ∈ R

theorem exchange (hk : 5 ≤ k) (av : Avoid c k n) (en : answer k-1 ≤ n)
    (short : b ≤ 3*k-1) (maj : k+1 ≤ cnt (row c d b))
    (minor : cnt (row c (!d) b) = k) : Closed (row c d b) b := by
  let R := row c d b
  let B := row c (!d) b
  intro x hx y hy z hz xy zx zy lo hi
  let u := x+y-z
  by_contra bad
  have hu : u ∈ B := mem_row.mpr ⟨lo,hi,other_colour (fun e => bad (mem_row.mpr ⟨lo,hi,e⟩))⟩
  have hx' : x ∈ R.erase z := mem_erase.mpr ⟨Ne.symm zx,hx⟩
  have hy' : y ∈ (R.erase z).erase x := mem_erase.mpr ⟨Ne.symm xy,mem_erase.mpr ⟨Ne.symm zy,hy⟩⟩
  obtain ⟨T,sub,ct,_⟩ := bottom (((R.erase z).erase x).erase y)
    (show 0 ≤ k-2 by omega)
    (by rw [cnt_erase hy',cnt_erase hx',cnt_erase hz]; omega)
  have g : ∀ i ∈ T, i ≠ y ∧ i ≠ x ∧ i ≠ z ∧ i ∈ R := by
    intro i h
    simpa only [mem_erase] using sub h
  have sr := (row_solid c d b).sub (s := R) (show T ⊆ R from fun _ h => (g _ h).2.2.2)
  have ny : y ∉ T := fun h => (g _ h).1 rfl
  have nx : x ∉ insert y T := fun h => (mem_insert.mp h).elim xy (fun f => (g _ f).2.1 rfl)
  have nz : z ∉ T := fun h => (g _ h).2.2.1 rfl
  let S := insert x (insert y T)
  let A := insert z T
  have cs : cnt S = k := by unfold S; rw [cnt_insert nx,cnt_insert ny]; omega
  have ca : cnt A = k-1 := by unfold A; rw [cnt_insert nz]; omega
  have cr : Solid c d S :=
    (sr.insert (mem_row.mp hy).1 (mem_row.mp hy).2.2).insert (mem_row.mp hx).1 (mem_row.mp hx).2.2
  have ar : Solid c d A := sr.insert (mem_row.mp hz).1 (mem_row.mp hz).2.2
  have cb : cnt B = k := minor
  have bt : Solid c (!d) B := row_solid _ _ _
  have within : ∀ i ∈ S, i ≤ b := by
    intro i h
    rcases mem_insert.mp h with rfl|h
    · exact (mem_row.mp hx).2.1
    rcases mem_insert.mp h with rfl|h
    · exact (mem_row.mp hy).2.1
    · exact (mem_row.mp (g _ h).2.2.2).2.1
  have dis : Disjoint S B := by
    apply disjoint_left.mpr
    intro i h f
    exact colour_ne _ ((bt i f).2.symm.trans (cr i h).2)
  have up := max_sum (s := S ∪ B) (m := 2*k) (R := 3*k-1) (by rw [cnt_union dis,cs,cb]; omega)
    (fun i h => by
      rcases mem_union.mp h with h|h
      · exact le_trans (within i h) short
      · exact le_trans (mem_row.mp h).2.1 short)
  rw [wt_union dis] at up
  have both : wt S + wt B ≤ n := by linarith only [up,room hk,en]
  have rs : b < wt S := by
    nlinarith only [min_sum cs (L := 1) (fun _ h => (cr _ h).1),short,hk,sq_nonneg (k-5)]
  have bs : b < wt B := by
    nlinarith only [min_sum cb (L := 1) (fun _ h => (bt _ h).1),short,hk,sq_nonneg (k-5)]
  have pos := (mem_row.mp hx).1
  have a := (mem_row.mp hx).2.1
  have eq : wt S + wt (B.erase u) = wt B + wt A := by
    unfold A S
    rw [wt_insert nx,wt_insert ny,wt_erase hu,wt_insert nz]
    unfold u
    omega
  have wn : wt B ∉ A := by
    intro h
    rcases mem_insert.mp h with e|h
    · have := (mem_row.mp hz).2.1; omega
    · have := (mem_row.mp (g _ h).2.2.2).2.1; omega
  have zn : wt S ∉ B.erase u :=
    fun h => (not_le.mpr rs) (mem_row.mp (mem_erase.mp h).2).2.1
  have f := av.forced cs cr (by omega)
  have j := av.forced cb bt (by omega)
  rw [Bool.not_not] at j
  have fit : wt S + wt (B.erase u) ≤ n := by rw [wt_erase hu]; unfold u; omega
  have r1 := av.shift (by rw [cnt_erase hu,cb]) (bt.sub (erase_subset u B)) (by omega) zn f fit
  have r2 := av.shift ca ar (by omega) wn j (by rw [← eq]; exact fit)
  rw [eq,r2] at r1
  exact colour_ne _ r1.symm

end WeakSchur
