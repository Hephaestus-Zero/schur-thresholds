import WeakSchur.Lift
import WeakSchur.Upper
import WeakSchur.Padded

/-! The first blue can be late only when the classic bound already suffices.
Otherwise the competing parabola controls the total. -/
namespace WeakSchur.Repeat
open Finset
variable {m r b j p q n t : ℤ} {c : Colouring} {d : Bool}

theorem early (hm : 3 ≤ m) (hr : 1 ≤ r) (en : value m r - 1 ≤ n)
    (av : Avoiding c m r n)
    (hj : j ∈ row c d (2*m-1)) (cj : cnt (row c d j) = m-1)
    (hp : p ∈ row c d j) (pl : ∀ x ∈ row c d j, p ≤ x)
    (hb : 2*m ≤ b) (hq : q ∈ row c (!d) b) (ql : ∀ x ∈ row c (!d) b, q ≤ x)
    (ht : t = cnt (row c (!d) (2*m-1))) (tm : t ≤ m-1)
    (bound : wt (row c (!d) b) ≤ m*(2*m-1)+(m-1-t)*(wt (row c d j)+r*p)+r*p) :
    let a := wt (row c d j)+r*p
    let T := wt (row c (!d) b)+r*q
    (T+a ≤ base m r ∧ (T+a = base m r → q = start m r 0)) ∨
    (1 ≤ t ∧ q ≤ m ∧ T ≤ arc m r t ∧
      (T = arc m r t → t ≤ m-2 → p = t+1 ∧
        wt (row c d j) = K m + (m-1)*t ∧
        wt (row c (!d) b) = m*(2*m-1)+(m-1-t)*a+r*p)) := by
  have hj' := mem_row.mp hj
  have hj0 : 0 ≤ j := by omega
  have u := cnt_mono (row_mono c (!d) hj'.2.1)
  have lc := cnt_rows c d hj0
  have pp : p ≤ t+1 := by
    have g := card_bound (L := p) (R := j) (s := row c d j)
      (by have := (mem_row.mp hp).2.1; omega) (fun x hx => ⟨pl x hx,(mem_row.mp hx).2.1⟩)
    omega
  have first : p=1 ∨ q=1 := by
    by_cases e : c 1 = d
    · have := pl 1 (mem_row.mpr ⟨le_rfl,by omega,e⟩)
      have := (mem_row.mp hp).1
      omega
    · have := ql 1 (mem_row.mpr ⟨le_rfl,by omega,other_colour e⟩)
      have := (mem_row.mp hq).1
      omega
  have wtcap : wt (row c d j) ≤ K m+(m-1)*t := by
    linarith only [row_upper c d hj'.1 cj,
      mul_le_mul_of_nonneg_left (show cnt (row c (!d) j) ≤ t by omega) (by omega : 0 ≤ m-1)]
  have tk : 0 ≤ t := ht.symm ▸ cnt_nonneg _
  by_cases late : m < q
  · left
    have e : p = 1 := by omega
    have allR : ∀ i : ℤ, 1 ≤ i → i ≤ m → c i = d := by
      intro i l h
      by_contra ne
      have := ql i (mem_row.mpr ⟨l,by omega,other_colour ne⟩)
      omega
    have js : j < m := by
      by_contra! g
      have sub : Icc (1:ℤ) m ⊆ row c d j := by
        intro i hi
        obtain ⟨l,h⟩ := mem_Icc.mp hi
        exact mem_row.mpr ⟨l,by omega,allR i l h⟩
      have f := cnt_mono sub
      rw [cnt_Icc (by omega)] at f
      omega
    have h : cnt (row c (!d) j) = 0 := by
      have empty : row c (!d) j = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨l,k,g⟩ := mem_row.mp hx
        exact colour_ne _ (g.symm.trans (allR x l (by omega)))
      simp [empty,cnt]
    have w : wt (row c d j) = K m := by
      have f := min_sum cj (L := 1) (fun _ hx => (mem_row.mp hx).1)
      have g := row_upper c d hj'.1 cj
      rw [h] at g
      linarith only [twoK m,g,f]
    have kp : 0 ≤ K m := by nlinarith [twoK m]
    have bn : base m r-1 ≤ n := by have := base_le m r; omega
    have fit : m+(K m+r) ≤ n := by
      have h0 : K m+r ≤ cap m r 0 := by simp [cap]
      have := ready hm hr bn (by omega : 0 ≤ m-1) h0
      omega
    have blue : c (m+(K m+r)) = !d := by
      have k : m ∉ row c d j := fun h => by have := (mem_row.mp h).2.1; omega
      have g := av.shift cj (row_solid _ _ _) hp (z := m) (by omega) k
        (allR m (by omega) le_rfl) (by rw [e,w,mul_one]; exact fit)
      rwa [e,w,mul_one] at g
    have small : q ≤ m+(K m+r) := by
      by_contra! g
      have := (mem_row.mp hq).2.1
      have := ql _ (mem_row.mpr ⟨by omega,by omega,blue⟩)
      omega
    rw [w,e,mul_one] at bound ⊢
    have clean := mul_nonneg tk (by omega : 0 ≤ K m+r)
    constructor
    · linarith only [bound,base_shift m r,clean,
        mul_le_mul_of_nonneg_left small (by omega : 0 ≤ r)]
    · intro eq
      have same : q = m+(K m+r) := by
        by_contra dif
        linarith only [bound,base_shift m r,clean,eq,
          mul_lt_mul_of_pos_left (show q < m+(K m+r) by omega) (by omega : 0 < r)]
      unfold start
      omega
  right
  have tp : 1 ≤ t := by
    have f := cnt_mono (show ({q} : Bag) ⊆ row c (!d) (2*m-1) from
      singleton_subset_iff.mpr (mem_row.mpr ⟨(mem_row.mp hq).1,by omega,(mem_row.mp hq).2.2⟩))
    simp only [cnt,card_singleton,Nat.cast_one] at f
    unfold cnt at ht
    omega
  refine ⟨tp,by omega,?_⟩
  unfold arc cap
  have g := mul_le_mul_of_nonneg_left wtcap (by omega : 0 ≤ m-1-t)
  rcases first with x|x
  · rw [x,mul_one] at bound
    have z : q-t-1 ≤ (m-1-t)*t := by nlinarith
    have lost := mul_le_mul_of_nonneg_left z (by omega : 0 ≤ r)
    refine ⟨by linarith only [g,bound,lost],?_⟩
    intro eq lim
    have ce := cnt_erase hp
    rw [cj] at ce
    have h1 := max_sum ce (R := m-1+t)
      (fun _ hy => by have := (mem_row.mp (mem_erase.mp hy).2).2.1; omega)
    rw [wt_erase hp,x] at h1
    have strict : wt (row c d j) < K m+(m-1)*t := by
      linarith only [h1,twoK m,tp]
    exfalso
    linarith only [bound,lost,eq,mul_lt_mul_of_pos_left strict (by omega : 0 < m-1-t)]
  · rw [x,mul_one]
    have v := mul_le_mul_of_nonneg_left pp
      (mul_nonneg (by omega : 0 ≤ m-t) (by omega : 0 ≤ r))
    refine ⟨by linarith only [g,bound,v],?_⟩
    intro eq lim
    have ep : p = t+1 := by
      by_contra dif
      have f := mul_lt_mul_of_pos_left (by omega : p < t+1)
        (mul_pos (by omega : 0 < m-t) (by omega : 0 < r))
      linarith only [g,bound,f,eq]
    have ew : wt (row c d j) = K m + (m-1)*t := by
      by_contra dif
      have f := mul_lt_mul_of_pos_left (by omega : wt (row c d j) < K m+(m-1)*t)
        (by omega : 0 < m-1-t)
      linarith only [f,bound,v,eq]
    refine ⟨ep,ew,?_⟩
    linarith only [g,bound,v,eq]

end WeakSchur.Repeat
