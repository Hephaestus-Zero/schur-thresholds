import WeakSchur.Interval

/-! Use the smallest or the largest survivor for the repeated terms.
All other terms are distinct, so the unweighted lemma applies. -/
namespace WeakSchur.Repeat
open Finset

theorem padded {j r : ℤ} (hj : 3 ≤ j) (hr : 0 ≤ r) (s : Bag) (L R h z : ℤ)
    (hs : Within s L R) (holes : cnt s + h = R - L + 1)
    (hh : 0 ≤ h) (len : j + 4*h ≤ R - L + 1)
    (span : (j-2-r)*(R-L) ≥ (j-1)*(j-2+2*h))
    (lo : 2*(j+r)*(L+h)+j*(j-1) ≤ 2*z)
    (hi : 2*z ≤ 2*(j+r)*(R-h)-j*(j-1)) :
    ∃ t : Bag, t ⊆ s ∧ cnt t = j ∧ ∃ x ∈ t, wt t+r*x = z := by
  have pos := cnt_pos (s := s) (by omega)
  have overlap :
      2*(r+1)*R + 2*(j-1)*L + (j-1)*(j-2) + 2*(j-1)*h ≤
      2*(r+1)*L + 2*(j-1)*R - (j-1)*(j-2) - 2*(j-1)*h := by
    linarith only [span]
  by_cases left : 2*z ≤ 2*(r+1)*L + 2*(j-1)*R - (j-1)*(j-2) - 2*(j-1)*h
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
      (s.erase x) (x+1) R (h-(x-L)) (z-(r+1)*x) rest (by rw [cnt_erase hx]; omega)
      h' (by omega) (by linarith only [lo,mul_nonneg (show 0 ≤ r+1 by omega) h'])
      (by linarith only [left, mul_nonneg (show 0 ≤ r+1 by omega) (sub_nonneg.mpr a), mul_nonneg (show 0 ≤ j-1 by omega) (sub_nonneg.mpr a)])
    have nt : x ∉ t := fun g => (mem_erase.mp (sub g)).1 rfl
    refine ⟨insert x t, insert_subset hx (Subset.trans sub (erase_subset _ _)), ?_, x, mem_insert_self _ _, ?_⟩
    · rw [cnt_insert nt]; omega
    · rw [wt_insert nt]; linarith only [st]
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
      (s.erase x) L (x-1) (h-(R-x)) (z-(r+1)*x) rest (by rw [cnt_erase hx]; omega)
      h' (by omega)
      (by linarith only [left, overlap, mul_nonneg (show 0 ≤ r+1 by omega) (sub_nonneg.mpr a), mul_nonneg (show 0 ≤ j-1 by omega) (sub_nonneg.mpr a)])
      (by linarith only [hi,mul_nonneg (show 0 ≤ r+1 by omega) h'])
    have nt : x ∉ t := fun g => (mem_erase.mp (sub g)).1 rfl
    refine ⟨insert x t, insert_subset hx (Subset.trans sub (erase_subset _ _)), ?_, x, mem_insert_self _ _, ?_⟩
    · rw [cnt_insert nt]; omega
    · rw [wt_insert nt]; linarith only [st]

end WeakSchur.Repeat
