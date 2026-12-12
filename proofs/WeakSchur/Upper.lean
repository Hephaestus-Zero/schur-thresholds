import WeakSchur.Interval
import WeakSchur.Translate
import WeakSchur.Consecutive

/-! The two alternatives for the second translation. -/
open Finset
namespace WeakSchur
variable {c : Colouring} {d : Bool} {k b r : ℤ}

theorem holeCount (cb : cnt (row c (!d) b) = k)
    (hb : b ∈ row c (!d) b) (rp : 0 ≤ r) (rb : r < b) :
    cnt (stock c d (r+1) (b-1)) + (k-1-cnt (row c (!d) r)) = (b-1)-(r+1)+1 ∧
    0 ≤ k-1-cnt (row c (!d) r) := by
  have n := cnt_erase hb
  rw [row_shorter,cb] at n
  have sub := row_mono c (!d) (show r ≤ b-1 by omega)
  have h := cnt_sub sub
  rw [cut_row c (!d) rp,n] at h
  have eq := cnt_colours c d (L := r+1) (R := b-1) (by omega)
  have := cnt_mono sub
  omega

/-- If the translation fits, a single reflected pair would be impossible. -/
theorem short_case {n : ℤ} (av : Avoid c k n) (hk : 5 ≤ k)
    (hr : r ∈ row c d (2*k-1)) (cr : cnt (row c d r) = k-1)
    (hb : b ∈ row c (!d) b) (cb : cnt (row c (!d) b) = k)
    (lb : 2*k ≤ b) (fit : wt (row c (!d) b) + wt (row c d r) ≤ n) :
    b ≤ 3*k-1-cnt (row c (!d) r) := by
  let S := row c d r
  let B := row c (!d) b
  have cs : cnt S = k-1 := cr
  have ct : cnt B = k := cb
  have hc := mem_row.mp hr
  have bs : b ∈ B := hb
  have sr : r ∈ S := mem_row.mpr ⟨hc.1, le_rfl, hc.2.2⟩
  have rs : Solid c d S := row_solid _ _ _
  have bt : Solid c (!d) B := row_solid _ _ _
  have sp := rs.pos
  have bp := bt.pos
  change wt B + wt S ≤ n at fit
  have top : b ≤ wt B := by
    have g := (bt.sub (erase_subset b B)).pos
    rw [cnt_erase bs,wt_erase bs] at g
    omega
  have blue : c (wt B + wt S) = !d := by
    have red := av.forced ct bt (by omega)
    rw [Bool.not_not] at red
    have n : wt B ∉ S := by
      intro h
      have := (mem_row.mp h).2.1
      omega
    exact av.shift cs rs (by omega) n red fit
  have red : c (b+wt S) = d := by
    by_contra ne
    have ng : b+wt S ∉ B.erase b := by
      intro h
      have := (mem_row.mp (mem_erase.mp h).2).2.1
      omega
    have cd := cnt_erase bs
    rw [ct] at cd
    have eq : (b+wt S)+wt (B.erase b) = wt B+wt S := by rw [wt_erase bs]; omega
    have g := av.shift cd (bt.sub (erase_subset b B)) (by omega) ng
      (other_colour ne) (by rw [eq]; exact fit)
    rw [eq,blue,Bool.not_not] at g
    exact colour_ne _ g
  by_contra! big
  have rv := cnt_rows c d (show 0 ≤ r by omega)
  rw [cr] at rv
  obtain ⟨hole,non⟩ := holeCount cb hb (show 0 ≤ r by omega) (by omega)
  obtain ⟨x,hx,y,hy,lt,eq⟩ := pair_in (z := r+b) (stock_range _ _ _ _) hole non
    (by omega) (by omega)
  obtain ⟨⟨x1,_⟩,cx⟩ := mem_stock.mp hx
  obtain ⟨⟨y1,_⟩,cy⟩ := mem_stock.mp hy
  have out : ∀ i : ℤ, r < i → i ∉ S.erase r := by
    intro i hi g
    have := (mem_row.mp (mem_erase.mp g).2).2.1
    omega
  have nx := out x (by omega)
  have ny : y ∉ insert x (S.erase r) := by
    simp only [mem_insert]
    exact not_or.mpr ⟨by omega,out y (by omega)⟩
  have w : wt (insert y (insert x (S.erase r))) = b+wt S := by
    rw [wt_insert ny,wt_insert nx,wt_erase sr]
    omega
  have sc := ((rs.sub (erase_subset r S)).insert (by omega) cx).insert (by omega) cy
  have g := av d _ (by rw [cnt_insert ny,cnt_insert nx,cnt_erase sr]; omega)
    sc (by rw [w]; omega)
  rw [w] at g
  exact g red

/-- If the translation overflows, the first k blues have a sum in the
central interval of the restricted red sumset. -/
theorem long_case {n : ℤ} (av : Avoid c k n) (hk : 5 ≤ k)
    (hb : b ∈ row c (!d) b) (cb : cnt (row c (!d) b) = k)
    (lb : 2*k ≤ b)
    (ht : 2 ≤ cnt (row c (!d) (2*k-1)))
    (cap : wt (row c (!d) b) ≤ n)
    (ha : wt (row c d r) ≤ K k+(k-1)*cnt (row c (!d) (2*k-1)))
    (over : answer k ≤ wt (row c (!d) b)+wt (row c d r)) : False := by
  let l := 2*k-1
  let D := row c (!d) l
  let B := row c (!d) b
  let t := cnt D
  have sub : D ⊆ B := row_mono _ _ (by unfold l; omega)
  have cd : cnt (B \ D) = k-t := by rw [cnt_sub sub]; exact congrArg (· - t) cb
  have box : 2*wt B ≤ 2*t*(2*k-1)-t*(t-1)+2*(k-t)*b-(k-t)*(k-t-1) := by
    have m1 := max_sum (show cnt D = t from rfl) (R := 2*k-1)
      (fun _ hx => (mem_row.mp hx).2.1)
    have m2 := max_sum cd (R := b) (fun _ hx => (mem_row.mp (mem_sdiff.mp hx).1).2.1)
    rw [wt_sub sub] at m2
    linarith only [m1,m2]
  obtain ⟨holes,non⟩ := holeCount cb hb (show 0 ≤ l by unfold l; omega) (by unfold l; omega)
  have tk : t ≤ k-1 := sub_nonneg.mp non
  obtain ⟨len,lo,hi⟩ := large_endpoints hk ht tk ha over box
  have ll : l+1 = 2*k := by unfold l; omega
  rw [ll] at holes
  obtain ⟨Z,hz,cz,wz⟩ := dense_sum (j := k) (by omega) _ _ _ _
    (wt B) (stock_range c d (2*k) (b-1)) holes non len lo hi
  have col : Solid c d Z := by
    intro x hx
    obtain ⟨⟨g,_⟩,e⟩ := mem_stock.mp (hz hx)
    exact ⟨by omega,e⟩
  have blu := av.forced cz col (by rw [wz]; exact cap)
  rw [wz] at blu
  exact av (!d) B cb (row_solid _ _ _) cap blu

theorem eq_anchors (hk : 5 ≤ k) {t a T : ℤ} (tk : t ≤ k-1)
    (ha : a ≤ K k+(k-1)*t) (small : T ≤ k*(2*k-1)+(k-1-t)*a)
    (top : T = F k t)
    (alt : (t=1 ∧ E k = answer k) ∨ (2 ≤ t ∧ F k t = answer k)) :
    t ≤ k-2 ∧ a = K k+(k-1)*t := by
  have lt : t ≤ k-2 := by
    by_contra! g
    have e : t = k-1 := by omega
    rcases alt with h|⟨_,h⟩
    · omega
    rw [e] at h
    unfold F at h
    linarith only [h,room hk,hk,sq_nonneg k]
  refine ⟨lt,le_antisymm ha ?_⟩
  by_contra! g
  unfold F at top
  linarith only [top,small,mul_lt_mul_of_pos_left g (show 0 < k-1-t by omega)]

/-- The entire initial interval up to U is forced at equality. -/
theorem locked {t : ℤ} (hk : 5 ≤ k) (tp : 1 ≤ t) (tk : t ≤ k-2)
    (hr : r ∈ row c d (2*k-1)) (cr : cnt (row c d r) = k-1)
    (tdef : t = cnt (row c (!d) (2*k-1))) (eq : wt (row c d r) = K k+(k-1)*t)
    (lb : 2*k ≤ b) (hb : b ∈ row c (!d) b)
    (split : ∀ x ∈ row c (!d) b, x ≤ 2*k-1 ∨ r+1+wt (row c d r) ≤ x) :
    (∀ x, 1 ≤ x → x ≤ t → c x = !d) ∧
    (∀ x, t < x → x < U k t → c x = d) := by
  have hp := mem_row.mp hr
  have v := cnt_rows c d (show 0 ≤ r by omega)
  rw [cr] at v
  have g := cnt_mono (row_mono c (!d) hp.2.1)
  have q := row_upper c d hp.1 cr
  have er : r = k-1+t := by
    by_contra n
    have l : cnt (row c (!d) r) < t := by omega
    linarith only [q,eq,mul_lt_mul_of_pos_left l (show 0 < k-1 by omega)]
  have small : ∀ x, 1 ≤ x → x ≤ t → c x = !d := by
    intro x xp xt
    apply other_colour
    intro col
    have hx : x ∈ row c d r := mem_row.mpr ⟨xp,by omega,col⟩
    have sz := cnt_erase hx
    rw [cr] at sz
    have m := max_sum sz (R := k-1+t)
      (fun _ hy => by rw [← er]; exact (mem_row.mp (mem_erase.mp hy).2).2.1)
    rw [wt_erase hx] at m
    linarith only [m,eq,xt,twoK k]
  have sub : Icc 1 t ⊆ row c (!d) (2*k-1) := by
    intro x hx
    obtain ⟨a,b'⟩ := mem_Icc.mp hx
    exact mem_row.mpr ⟨a,by omega,small x a b'⟩
  have all : Icc 1 t = row c (!d) (2*k-1) := by
    apply eq_of_subset_of_card_le sub
    have f := cnt_Icc (L := 1) (R := t) (by omega)
    unfold cnt at f tdef
    omega
  have u : U k t = r+1+wt (row c d r) := by unfold U; linarith only [er,eq]
  have ub := split b hb
  refine ⟨small,?_⟩
  intro x xt xu
  by_contra n
  have hx : x ∈ row c (!d) b := mem_row.mpr ⟨by omega,by omega,other_colour n⟩
  have p := split x hx
  have mem : x ∈ row c (!d) (2*k-1) := mem_row.mpr ⟨by omega,by omega,other_colour n⟩
  rw [← all] at mem
  exact (not_le.mpr xt) (mem_Icc.mp mem).2

/-- Any avoiding colouring within one of the threshold is exactly one short.
Record the equality cases to recover every extremal colouring. -/
theorem boundary {n : ℤ} (hk : 5 ≤ k) (av : Avoid c k n) (en : answer k-1 ≤ n) :
    n < answer k ∧ ∃ (d : Bool) (t : ℤ), 1 ≤ t ∧ t ≤ k-2 ∧
    ((t=1 ∧ E k = answer k) ∨ (2 ≤ t ∧ F k t = answer k)) ∧
    (∀ x, 1 ≤ x → x ≤ t → c x = !d) ∧
    (∀ x, t < x → x < U k t → c x = d) := by
  obtain ⟨d,maj⟩ := majority c hk
  obtain ⟨r,hr,cr⟩ := first_row c d (m := k-1) (N := 2*k-1) (by omega) (by omega)
  obtain ⟨b,hb,cb,small,split⟩ := first_translation av en hk maj hr cr
  have hp := mem_row.mp hr
  have hb' : b ∈ row c (!d) b := by
    obtain ⟨p,_,e⟩ := mem_row.mp hb
    exact mem_row.mpr ⟨p, le_rfl,e⟩
  have eq := cnt_rows c d (show 0 ≤ 2*k-1 by omega)
  let t := cnt (row c (!d) (2*k-1))
  let T := wt (row c (!d) b)
  let a := wt (row c d r)
  have tk : t ≤ k-1 := by unfold t; omega
  have tn : 0 ≤ t := cnt_nonneg _
  have lb : 2*k ≤ b := by
    by_contra! g
    have := cnt_mono (row_mono c (!d) (show b ≤ 2*k-1 by omega))
    unfold t at tk
    omega
  have rowB := row_upper c d hp.1 cr
  have ha : a ≤ K k+(k-1)*t := le_trans rowB (add_le_add_right
      (mul_le_mul_of_nonneg_left (cnt_mono (row_mono c (!d) hp.2.1)) (by omega)) _)
  change T ≤ k*(2*k-1)+(k-1-t)*a at small
  have cap : T ≤ F k t :=
    le_trans small (add_le_add_right (mul_le_mul_of_nonneg_left ha (by omega)) _)
  have key : n < answer k ∧ T = F k t ∧
      ((t=1 ∧ E k = answer k) ∨ (2 ≤ t ∧ F k t = answer k)) := by
    by_cases reached : T ≤ n
    · by_cases fit : T+a ≤ n
      · have short := short_case av hk hr cr hb' cb lb fit
        exact (no_short hk av en lb (by have := cnt_nonneg (row c (!d) r); omega) cb).elim
      have over : answer k ≤ T+a := by omega
      by_cases one : t=1
      · rw [one] at ha cap ⊢
        have := E_eq k
        have := E_le k
        omega
      exact (long_case av hk hb' cb lb (two_early hk tn ha small over one) reached ha over).elim
    · have := F_le hk t
      have fe : F k t = answer k := by omega
      have tp : 2 ≤ t := by
        by_contra! g
        interval_cases t
        · unfold F at fe
          linarith only [fe,twoE k,E_le k,twoK k,congrArg (k * ·) (twoK k),
            mul_pos (show 0 < k-1 by omega) (show 0 < k-1 by omega)]
        · have := E_eq k
          have := E_le k
          have := K_big hk
          omega
      exact ⟨by omega,by omega,Or.inr ⟨tp,fe⟩⟩
  obtain ⟨nlt,top,alt⟩ := key
  have tp : 1 ≤ t := by omega
  obtain ⟨tl,ea⟩ := eq_anchors hk tk ha small top alt
  have tight : T = k*(2*k-1)+(k-1-t)*a := by rw [ea,top]; rfl
  exact ⟨nlt,d,t,tp,tl,alt,locked hk tp tl hr cr rfl ea lb hb' (split tight)⟩

theorem upper (hk : 5 ≤ k) (c : Colouring) : ¬Avoid c k (answer k) := by
  intro av
  exact (lt_irrefl _) (boundary hk av (by omega)).1

end WeakSchur
