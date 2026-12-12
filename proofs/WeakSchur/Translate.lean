import WeakSchur.Colour
import WeakSchur.Numbers

/-! Remove k-1 red anchors in [1,2k-1]. Keep the blues and
translate the remaining reds by the sum of the anchors. -/
open Finset
namespace WeakSchur
variable {k r b : ℤ} {c : Colouring} {d : Bool}

theorem row_upper (c : Colouring) (d : Bool) (rp : 1 ≤ r)
    (cr : cnt (row c d r) = k-1) :
    wt (row c d r) ≤ K k+(k-1)*cnt (row c (!d) r) := by
  have p := cnt_rows c d (show 0 ≤ r by omega)
  rw [cr] at p
  have q := max_sum cr (R := r) (fun _ hx => (mem_row.mp hx).2.1)
  have m := congrArg ((k-1)* ·) p
  linarith only [twoK k,q,m]

theorem majority (c : Colouring) (hk : 5 ≤ k) :
    ∃ d : Bool, k ≤ cnt (row c d (2*k-1)) := by
  have p := cnt_rows c true (show 0 ≤ 2*k-1 by omega)
  by_cases e : k ≤ cnt (row c true (2*k-1))
  · exact ⟨true,e⟩
  · exact ⟨!true,by omega⟩

theorem row_split (c : Colouring) (d : Bool) (n : ℤ) :
    wt (row c d n) + wt (row c (!d) n) = wt (Icc 1 n) := by
  have sub : row c d n ⊆ Icc 1 n := fun _ hx => mem_Icc.mpr (mem_stock.mp hx).1
  have sub' : Icc 1 n \ row c d n = row c (!d) n := by
    ext x
    simp only [mem_sdiff,mem_stock,mem_Icc]
    cases c x <;> cases d <;> simp
  have g := wt_sub sub
  rw [sub'] at g
  omega

/-- Equality for the first k positions leaves no room for a replacement. -/
theorem unique_lightest {Z : Bag} (sz : Solid c d Z)
    (hz : cnt (row c d b) = cnt Z) (e : wt (row c d b) = wt Z) :
    row c d b = Z := by
  let B := row c d b
  let H := B ∩ Z
  have h1 : H ⊆ B := inter_subset_left
  have h2 : H ⊆ Z := inter_subset_right
  have a := upper_const (s := B \ H) (R := b)
    (fun _ hx => (mem_row.mp (mem_sdiff.mp hx).1).2.1)
  have g : cnt (Z \ H)*(b+1) ≤ wt (Z \ H) := by
    apply lower_const
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨xp,xe⟩ := sz x hx
    by_contra! f
    exact hn (mem_inter.mpr ⟨mem_row.mpr ⟨xp,by omega,xe⟩,hx⟩)
  rw [cnt_sub h1,wt_sub h1] at a
  rw [cnt_sub h2,wt_sub h2] at g
  change cnt B = cnt Z at hz
  change wt B = wt Z at e
  rw [hz,e] at a
  have he : cnt Z ≤ cnt H := by linarith only [a,g]
  have hsub : Z ⊆ B := by
    have heq : H = Z := eq_of_subset_of_card_le h2 (by unfold cnt at he; omega)
    rw [← heq]; exact h1
  exact (eq_of_subset_of_card_le hsub (by unfold cnt at hz; omega)).symm

theorem first_translation {n : ℤ} (av : Avoid c k n) (en : answer k-1 ≤ n) (hk : 5 ≤ k)
    (maj : k ≤ cnt (row c d (2*k-1)))
    (hr : r ∈ row c d (2*k-1)) (cr : cnt (row c d r) = k-1) :
    ∃ b : ℤ, b ∈ row c (!d) n ∧ cnt (row c (!d) b) = k ∧
      wt (row c (!d) b) ≤ k*(2*k-1)+(k-1-cnt (row c (!d) (2*k-1)))*wt (row c d r) ∧
      (wt (row c (!d) b) = k*(2*k-1)+(k-1-cnt (row c (!d) (2*k-1)))*wt (row c d r) →
        ∀ x ∈ row c (!d) b, x ≤ 2*k-1 ∨ r+1+wt (row c d r) ≤ x) := by
  let S := row c d r
  let R := row c d (2*k-1)
  let B := row c (!d) (2*k-1)
  let X := R \ S
  let f := fun x : ℤ => x + wt S
  have hr' := mem_row.mp hr
  have sub : S ⊆ R := row_mono _ _ hr'.2.1
  have eq : cnt R + cnt B = 2*k-1 := cnt_rows _ _ (by omega)
  have cb : cnt B ≤ k-1 := by change k ≤ cnt R at maj; omega
  have cs : cnt S = k-1 := cr
  have cx : cnt X = k-cnt B := by unfold X; rw [cnt_sub sub]; omega
  have wx : wt X = wt R - wt S := wt_sub sub
  have wr : wt R + wt B = k*(2*k-1) := by
    unfold R B
    rw [row_split]
    linarith only [wt_Icc (L := 1) (R := 2*k-1) (by omega)]
  have a : K k ≤ wt S := by
    have h := min_sum cs (L := 1) (fun _ hx => (mem_row.mp hx).1)
    linarith only [h,twoK k]
  have u : cnt (row c (!d) r) ≤ k-1 := le_trans
    (cnt_mono (row_mono c (!d) hr'.2.1)) cb
  have cap : wt S + 2*k-1 ≤ answer k-1 :=
    translate_room hk u (row_upper c d hr'.1 cr)
  have inj : Set.InjOn f ↑X := by
    intro i _ j _ h; exact add_right_cancel h
  have ci : cnt (X.image f) = cnt X := by unfold cnt; rw [card_image_of_injOn inj]
  have wi : wt (X.image f) = wt X + cnt X * wt S := by
    unfold wt
    rw [sum_image inj]
    simp [f,wt,sum_add_distrib,cnt]
  have rd : ∀ x ∈ X, 1 ≤ x ∧ x ≤ 2*k-1 ∧ c x = d :=
    fun _ hx => mem_row.mp (mem_sdiff.mp hx).1
  have dis : Disjoint (X.image f) B := by
    apply disjoint_left.mpr
    intro i hi hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have q := (mem_row.mp hb).2.1
    dsimp [f] at q
    have := (rd x hx).1
    have := K_big hk
    omega
  let Z := X.image f ∪ B
  have cz : cnt Z = k := by unfold Z; rw [cnt_union dis]; omega
  have allB : Z ⊆ row c (!d) n := by
    intro i hi
    apply mem_row.mpr
    rcases mem_union.mp hi with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨p,l,e⟩ := rd _ hx
      unfold f
      have top : x+wt S ≤ n := by omega
      exact ⟨by have := K_big hk; omega,top,
        av.shift cs (row_solid _ _ _) p (mem_sdiff.mp hx).2 e top⟩
    · obtain ⟨p,l,e⟩ := mem_row.mp h
      exact ⟨p,by have := K_big hk; omega,e⟩
  obtain ⟨b,hb,ct⟩ := first_row c (!d) (m := k) (by omega)
    (by rw [← cz]; exact cnt_mono allB)
  refine ⟨b,hb,ct,?_,?_⟩
  all_goals
    have wz : wt Z = k*(2*k-1)+(k-1-cnt B)*wt S := by
      unfold Z
      rw [wt_union dis,wi,wx,cx]
      linarith only [wr]
  · exact le_trans (first_lightest (ct.trans cz.symm) ((row_solid _ _ _).sub allB)) wz.le
  · intro eqT x hx
    have rigid := unique_lightest ((row_solid _ _ _).sub allB)
      (ct.trans cz.symm) (eqT.trans wz.symm)
    rw [rigid] at hx
    rcases mem_union.mp hx with hi|hi
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      obtain ⟨py,_,cy⟩ := rd y hy
      have low : r < y := by
        by_contra! g
        exact (mem_sdiff.mp hy).2 (mem_row.mpr ⟨py,g,cy⟩)
      right
      change r+1+wt S ≤ y+wt S
      omega
    · exact Or.inl (mem_row.mp hi).2.1

end WeakSchur
