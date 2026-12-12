import WeakSchur.Basic

/-! A central interval in the restricted sumset of an interval with holes. -/
open Finset
namespace WeakSchur

/-- A reflection gives h+1 disjoint pairs. Only h positions are missing. -/
theorem pair_in {s : Bag} {L R z h : ℤ} (hs : Within s L R)
    (holes : cnt s + h = R - L + 1) (hh : 0 ≤ h)
    (hl : 2*L + 1 + 2*h ≤ z) (hr : z ≤ 2*R - 1 - 2*h) :
    ∃ x ∈ s, ∃ y ∈ s, x < y ∧ x+y = z := by
  let l := max L (z-R)
  let left := Icc l (l+h)
  let miss := Icc L R \ s
  have cm : cnt miss = h := by
    have sub : s ⊆ Icc L R := fun _ ha => mem_Icc.mpr (hs _ ha)
    unfold miss
    rw [cnt_sub sub, cnt_Icc (by omega)]
    omega
  have cl : cnt left = h+1 := by
    unfold left
    rw [cnt_Icc (by omega)]
    omega
  have side : ∀ x ∈ left, L ≤ x ∧ x < z-x ∧ z-x ≤ R ∧ l+h < z-x := by
    intro x hx
    obtain ⟨a,b⟩ := mem_Icc.mp hx
    unfold l at *
    omega
  by_contra! bad
  let f := fun x : ℤ => if x ∈ s then z-x else x
  have into : left.image f ⊆ miss := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨a,b,c,_⟩ := side x hx
    by_cases g : x ∈ s
    · have n : z-x ∉ s := fun j => bad x g (z-x) j b (by omega)
      simp only [f, g]
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,c⟩,n⟩
    · simp only [f, g]
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨a,by omega⟩,g⟩
  have inj : Set.InjOn f ↑left := by
    intro x hx y hy he
    have sx := side x hx
    have sy := side y hy
    have ux := (mem_Icc.mp (show x ∈ left from hx)).2
    have uy := (mem_Icc.mp (show y ∈ left from hy)).2
    dsimp [f] at he
    split at he <;> split at he <;> omega
  have ci : cnt (left.image f) = cnt left := by
    unfold cnt
    rw [card_image_of_injOn inj]
  have := cnt_mono into
  omega

/-- All targets between the two displayed endpoints are sums of j
distinct members of s. Both endpoint inequalities are doubled. -/
theorem dense_sum {j : ℤ} (hj : 2 ≤ j) (s : Bag) (L R h z : ℤ)
    (hs : Within s L R) (holes : cnt s + h = R - L + 1)
    (hh : 0 ≤ h) (len : j + 4*h ≤ R - L + 1)
    (lo : 2*j*L+j*(j-1)+2*j*h ≤ 2*z)
    (hi : 2*z ≤ 2*j*R-j*(j-1)-2*j*h) :
    ∃ t : Bag, t ⊆ s ∧ cnt t = j ∧ wt t = z := by
  by_cases eq : j = 2
  · subst j
    obtain ⟨x,hx,y,hy,hxy,hz⟩ := pair_in (z := z) hs holes hh (by linarith) (by linarith)
    have n : x ∉ ({y} : Bag) := by simp [ne_of_lt hxy]
    refine ⟨insert x {y}, insert_subset hx (singleton_subset_iff.mpr hy), ?_, ?_⟩
    · rw [cnt_insert n]; norm_num [cnt]
    · rw [wt_insert n]; simpa [wt] using hz
  have j3 : 3 ≤ j := by omega
  have pos := cnt_pos (s := s) (by omega)
  have overlap :
      2*R + 2*(j-1)*L + (j-1)*(j-2) + 2*(j-1)*h ≤
      2*L + 2*(j-1)*R - (j-1)*(j-2) - 2*(j-1)*h := by
    linarith only [mul_le_mul_of_nonneg_left len (show 0 ≤ j-2 by omega),
      mul_nonneg (show 0 ≤ j-3 by omega) hh]
  by_cases left : 2*z ≤ 2*L + 2*(j-1)*R - (j-1)*(j-2) - 2*(j-1)*h
  · let x := s.min' pos
    have hx : x ∈ s := min'_mem _ _
    have a := (hs x hx).1
    have rest : Within (s.erase x) (x+1) R := by
      intro y hy
      obtain ⟨n,p⟩ := mem_erase.mp hy
      have f : x ≤ y := min'_le s _ p
      exact ⟨by omega,(hs y p).2⟩
    have bd := card_bound (by have := (hs x hx).2; omega) rest
    rw [cnt_erase hx] at bd
    have h' : 0 ≤ h-(x-L) := by omega
    obtain ⟨t,sub,ct,st⟩ := dense_sum (j := j-1) (by omega)
      (s.erase x) (x+1) R (h-(x-L)) (z-x) rest (by rw [cnt_erase hx]; omega)
      h' (by omega) (by linarith only [lo,h'])
      (by linarith only [left, a, mul_nonneg (show 0 ≤ j-1 by omega) (sub_nonneg.mpr a)])
    have nt : x ∉ t := fun g => (mem_erase.mp (sub g)).1 rfl
    refine ⟨insert x t, insert_subset hx (Subset.trans sub (erase_subset _ _)), ?_, ?_⟩
    · rw [cnt_insert nt]; omega
    · rw [wt_insert nt]; omega
  · let x := s.max' pos
    have hx : x ∈ s := max'_mem _ _
    have a := (hs x hx).2
    have rest : Within (s.erase x) L (x-1) := by
      intro y hy
      obtain ⟨n,p⟩ := mem_erase.mp hy
      have f : y ≤ x := le_max' s _ p
      exact ⟨(hs y p).1,by omega⟩
    have bd := card_bound (by have := (hs x hx).1; omega) rest
    rw [cnt_erase hx] at bd
    have h' : 0 ≤ h-(R-x) := by omega
    obtain ⟨t,sub,ct,st⟩ := dense_sum (j := j-1) (by omega)
      (s.erase x) L (x-1) (h-(R-x)) (z-x) rest (by rw [cnt_erase hx]; omega)
      h' (by omega)
      (by linarith only [left, overlap, a, mul_nonneg (show 0 ≤ j-1 by omega) (sub_nonneg.mpr a)])
      (by linarith only [hi,h'])
    have nt : x ∉ t := fun g => (mem_erase.mp (sub g)).1 rfl
    refine ⟨insert x t, insert_subset hx (Subset.trans sub (erase_subset _ _)), ?_, ?_⟩
    · rw [cnt_insert nt]; omega
    · rw [wt_insert nt]; omega
termination_by j.toNat
decreasing_by all_goals omega

end WeakSchur
