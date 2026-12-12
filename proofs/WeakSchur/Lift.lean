import WeakSchur.Translate
import WeakSchur.Overflow

/-! Form m opposite-colour values by translating the unused majority. -/
namespace WeakSchur.Repeat
open Finset
variable {m r b j p q n t : ℤ} {c : Colouring} {d : Bool}

theorem ready (hm : 3 ≤ m) (hr : 1 ≤ r) (en : base m r - 1 ≤ n)
    (ht : t ≤ m-1) {a : ℤ} (ha : a ≤ cap m r t) : a+2*m-1 ≤ n := by
  have f := mul_le_mul_of_nonneg_left ht (show 0 ≤ m+r-1 by omega)
  have g := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ m^2+m+2 by nlinarith)
  have h := mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m^2-1 by nlinarith)
  unfold cap at ha
  linarith only [f,g,h,en,base_expand m r,ha,twoK m,sq_nonneg (r-1),hr]

theorem lift (hm : 3 ≤ m) (hr : 1 ≤ r) (en : base m r - 1 ≤ n) (av : Avoiding c m r n)
    (maj : m ≤ cnt (row c d (2*m-1))) (hj : j ∈ row c d (2*m-1))
    (cj : cnt (row c d j) = m-1)
    (hp : p ∈ row c d j) (pl : ∀ x ∈ row c d j, p ≤ x) :
    let S := row c d j
    let t := cnt (row c (!d) (2*m-1))
    let a := wt S+r*p
    a ≤ cap m r t ∧
    ∃ b : ℤ, b ∈ row c (!d) n ∧ cnt (row c (!d) b) = m ∧
      wt (row c (!d) b) ≤ m*(2*m-1)+(m-1-t)*a+r*p ∧
      (wt (row c (!d) b) = m*(2*m-1)+(m-1-t)*a+r*p →
        ∀ x ∈ row c (!d) b, x ≤ 2*m-1 ∨ j+1+a ≤ x) := by
  let S := row c d j
  let R := row c d (2*m-1)
  let B := row c (!d) (2*m-1)
  let X := R \ S
  let a := wt S+r*p
  let f := fun x : ℤ => x + a
  have hj' := mem_row.mp hj
  have sub : S ⊆ R := row_mono _ _ hj'.2.1
  have eq : cnt R + cnt B = 2*m-1 := cnt_rows _ _ (by omega)
  have cb : cnt B ≤ m-1 := by change m ≤ cnt R at maj; omega
  have cs : cnt S = m-1 := cj
  have cx : cnt X = m-cnt B := by unfold X; rw [cnt_sub sub]; omega
  have wx : wt X = wt R - wt S := wt_sub sub
  have wr : wt R + wt B = m*(2*m-1) := by
    unfold R B
    rw [row_split]
    linarith only [wt_Icc (L := 1) (R := 2*m-1) (by omega)]
  have lo : m ≤ a := by
    have h := min_sum cs (L := 1) (fun _ hx => (mem_row.mp hx).1)
    have g := (mem_row.mp hp).1
    unfold a
    nlinarith
  have u : cnt (row c (!d) j) ≤ cnt B := cnt_mono (row_mono c (!d) hj'.2.1)
  have lj := cnt_rows c d (show 0 ≤ j by omega)
  have pp : p ≤ cnt B+1 := by
    have g := card_bound (L := p) (R := j) (s := S)
      (by have := (mem_row.mp hp).2.1; omega) (fun x hx => ⟨pl x hx,(mem_row.mp hx).2.1⟩)
    omega
  have bound : a ≤ cap m r (cnt B) := by
    unfold a S cap
    linarith only [row_upper c d hj'.1 cj,mul_le_mul_of_nonneg_left u (by omega : 0 ≤ m-1),
      mul_le_mul_of_nonneg_left pp (by omega : 0 ≤ r)]
  have room := ready hm hr en cb bound
  have inj : Set.InjOn f ↑X := by
    intro i _ l _ h
    exact add_right_cancel h
  have ci : cnt (X.image f) = cnt X := by unfold cnt; rw [card_image_of_injOn inj]
  have wi : wt (X.image f) = wt X + cnt X * a := by
    unfold wt
    rw [sum_image inj]
    simp [f,sum_add_distrib,cnt]
  have rd : ∀ x ∈ X, 1 ≤ x ∧ x ≤ 2*m-1 ∧ c x = d :=
    fun _ hx => mem_row.mp (mem_sdiff.mp hx).1
  have dis : Disjoint (X.image f) B := by
    apply disjoint_left.mpr
    intro i hi hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have hq := (mem_row.mp hb).2.1
    change x+a ≤ 2*m-1 at hq
    have h : j < x := by
      by_contra! g
      obtain ⟨p1,_,e⟩ := rd x hx
      exact (mem_sdiff.mp hx).2 (mem_row.mpr ⟨p1,g,e⟩)
    have := cnt_nonneg (row c (!d) j)
    omega
  let Z := X.image f ∪ B
  have cz : cnt Z = m := by unfold Z; rw [cnt_union dis]; omega
  have allB : Z ⊆ row c (!d) n := by
    intro i hi
    apply mem_row.mpr
    rcases mem_union.mp hi with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨px,l,e⟩ := rd _ hx
      change 1 ≤ x+a ∧ x+a ≤ n ∧ c (x+a) = !d
      have top : x+a ≤ n := by omega
      exact ⟨by omega,top,av.shift cs (row_solid _ _ _) hp px (mem_sdiff.mp hx).2 e top⟩
    · obtain ⟨px,l,e⟩ := mem_row.mp h
      exact ⟨px,by omega,e⟩
  obtain ⟨b,hb,ct⟩ := first_row c (!d) (m := m) (by omega)
    (by rw [← cz]; exact cnt_mono allB)
  refine ⟨bound,b,hb,ct,?_⟩
  have wz : wt Z = m*(2*m-1)+(m-1-cnt B)*a+r*p := by
    unfold Z
    rw [wt_union dis,wi,wx,cx]
    unfold a
    linarith only [wr]
  refine ⟨le_trans (first_lightest (ct.trans cz.symm) ((row_solid _ _ _).sub allB)) wz.le,?_⟩
  intro eqT i hi
  have rigid := unique_lightest ((row_solid _ _ _).sub allB)
    (ct.trans cz.symm) (eqT.trans wz.symm)
  rw [rigid] at hi
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨py,_,cy⟩ := rd y hy
    have low : j < y := by
      by_contra! g
      exact (mem_sdiff.mp hy).2 (mem_row.mpr ⟨py,g,cy⟩)
    right
    change j+1+a ≤ y+a
    omega
  · exact Or.inl (mem_row.mp hi).2.1

end WeakSchur.Repeat
