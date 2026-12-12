import WeakSchur.EvenRun

/-! Resolution off the diagonal. Both variants have the same number. -/
namespace WeakSchur.Repeat
open Finset
variable {m r n : ℤ} {c : Colouring}

theorem boundary (hm : 3 ≤ m) (hr : 1 ≤ r) (en : value m r-1 ≤ n)
    (av : Avoiding c m r n) :
    n = value m r-1 ∧ ∃ d : Bool,
    (base m r = value m r ∧ (∀ i : ℤ, 1 ≤ i → i < start m r 0 → c i = d)) ∨
    ∃ t : ℤ, 2 ≤ t ∧ r < t ∧ 2*t < m ∧ arc m r t = value m r ∧
      (∀ i : ℤ, 1 ≤ i → i ≤ t → c i = !d) ∧
      (∀ i : ℤ, t < i → i < start m r t → c i = d) := by
  have maj : ∃ d : Bool, m ≤ cnt (row c d (2*m-1)) := by
    have p := cnt_rows c true (show 0 ≤ 2*m-1 by omega)
    by_cases e : m ≤ cnt (row c true (2*m-1))
    · exact ⟨true,e⟩
    · exact ⟨!true,by omega⟩
  obtain ⟨d,h⟩ := maj
  obtain ⟨j,hj,cj⟩ := first_row c d (m := m-1) (by omega)
    (show m-1 ≤ cnt (row c d (2*m-1)) by omega)
  obtain ⟨p,hp,pl⟩ : ∃ p ∈ row c d j, ∀ x ∈ row c d j, p ≤ x :=
    let ne := cnt_pos (show 0 < cnt (row c d j) by omega)
    ⟨_,min'_mem _ ne,fun _ h => min'_le _ _ h⟩
  have gv := base_le m r
  have bn : base m r-1 ≤ n := by omega
  obtain ⟨ha,b,eb,cb,bound,split⟩ := lift hm hr bn av h hj cj hp pl
  have bs : b ∈ row c (!d) b := by
    obtain ⟨lo,_,e⟩ := mem_row.mp eb
    exact mem_row.mpr ⟨lo,le_rfl,e⟩
  obtain ⟨q,hq,ql⟩ : ∃ q ∈ row c (!d) b, ∀ x ∈ row c (!d) b, q ≤ x :=
    let ne := cnt_pos (show 0 < cnt (row c (!d) b) by omega)
    ⟨_,min'_mem _ ne,fun _ h => min'_le _ _ h⟩
  let t := cnt (row c (!d) (2*m-1))
  have tm : t ≤ m-1 := by
    have := cnt_rows c d (show 0 ≤ 2*m-1 by omega)
    unfold t; omega
  have hb : 2*m ≤ b := by
    by_contra! g
    have := cnt_mono (row_mono c (!d) (show b ≤ 2*m-1 by omega))
    unfold t at tm
    omega
  by_cases fits : wt (row c (!d) b)+r*q+(wt (row c d j)+r*p) ≤ n
  · have short := mirror hm hr av hj cj hp pl hb bs cb hq ql fits
    have both : ∀ e, m ≤ cnt (row c e b) := by
      intro e
      by_cases he : e = d
      · rw [he]; exact h.trans (cnt_mono (row_mono c d (by omega)))
      · rw [other_colour he,cb]
    exact (finish hm hr bn av hb short both).elim
  rcases early hm hr en av hj cj hp pl hb hq ql (t := t) rfl tm bound with
    ⟨le,eql⟩|⟨te,qm,le,eql⟩
  · have eq := eql (by omega)
    refine ⟨by omega,d,Or.inl ⟨by omega,?_⟩⟩
    intro i pos top
    by_contra notR
    have := (mem_row.mp hq).2.1
    have := ql i (mem_row.mpr ⟨pos,by omega,other_colour notR⟩)
    omega
  have top := arc_le hm hr t
  by_cases fit : wt (row c (!d) b)+r*q ≤ n
  · exact (far hm hr en av hb bs cb hq qm rfl te ha le fit (lt_of_not_ge fits)).elim
  have high : 0 ≤ excess m r t := by
    have aux : 0 ≤ cap m r t := by unfold cap; nlinarith [twoK m]
    unfold excess; omega
  obtain ⟨ml,tl,rt,tt⟩ := over_params hm hr te high
  obtain ⟨ep,ew,ef⟩ := eql (by omega) (by omega)
  have separated := split ef
  refine ⟨by omega,d,Or.inr ⟨t,tl,rt,tt,by omega,?_⟩⟩
  have oj := (mem_row.mp hj).2.1
  have jp := (mem_row.mp hp).2.1
  have first : ∀ i : ℤ, 1 ≤ i → i ≤ t → c i = !d := by
    intro i lo hi
    apply other_colour
    intro h
    have := pl i (mem_row.mpr ⟨lo,by omega,h⟩)
    omega
  have sub : Icc 1 t ⊆ row c (!d) (2*m-1) := by
    intro x hx
    obtain ⟨a,b'⟩ := mem_Icc.mp hx
    exact mem_row.mpr ⟨a,by omega,first x a b'⟩
  have all : Icc 1 t = row c (!d) (2*m-1) := by
    apply eq_of_subset_of_card_le sub
    have f := cnt_Icc (L := 1) (R := t) (by omega)
    have hcnt : t = cnt (row c (!d) (2*m-1)) := rfl
    unfold cnt at hcnt f; omega
  have len := card_bound (L := p) (R := j) (s := row c d j)
    (by omega) (fun x hx => ⟨pl x hx,(mem_row.mp hx).2.1⟩)
  have lower : start m r t ≤ j+1+(wt (row c d j)+r*p) := by
    unfold start
    rw [ep]; linarith only [ew,ep,cj,len]
  have last := separated b bs
  refine ⟨first,?_⟩
  intro i lo hi
  by_contra ne
  have ix : i ∈ row c (!d) b := mem_row.mpr ⟨by omega,by omega,other_colour ne⟩
  have := separated i ix
  have mem : i ∈ row c (!d) (2*m-1) := mem_row.mpr ⟨by omega,by omega,other_colour ne⟩
  rw [← all] at mem
  exact (not_le.mpr lo) (mem_Icc.mp mem).2

theorem upper (hm : 3 ≤ m) (hr : 1 ≤ r) (en : value m r ≤ n) :
    ¬ Avoiding c m r n := by
  intro av
  have := (boundary hm hr (by omega) av).1
  omega

/-- The first forcing length for all k > m ≥ 3, with exactly or at least
m distinct left-hand-side inputs, for arbitrary positive multiplicities. -/
theorem exact_off_diagonal (m k : ℤ) (hm : 3 ≤ m) (hk : m < k) (strict : Bool) :
    Threshold m k (value m (k-m)) strict := by
  generalize hr : k-m = r
  have r1 : 1 ≤ r := by omega
  rw [show k = m+r by omega]
  refine ⟨?_, lower hm r1 strict⟩
  intro c
  by_contra h
  exact upper hm r1 le_rfl (avoiding_of_no_solution hm r1 strict h)

theorem twenty_nineteen (strict : Bool) : Threshold 19 20 4181 strict :=
  exact_off_diagonal 19 20 (by decide) (by decide) strict

theorem twentyone_nineteen (strict : Bool) : Threshold 19 21 4376 strict :=
  exact_off_diagonal 19 21 (by decide) (by decide) strict

end WeakSchur.Repeat
