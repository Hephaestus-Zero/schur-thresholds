import WeakSchur.Contact

/-! The onset without evaluating either competing construction.
An integer square root is specified by its two bounding inequalities. -/
namespace WeakSchur.Repeat

theorem root_boundary {m c z : ℤ} (hm : 5 ≤ m)
    (sign : ∀ r, 1 ≤ r → (0 < margin m r ↔ normGap m r ≤ c))
    (hz : 0 ≤ z) (lo : z^2 ≤ 2*(m-3)^2+c) (hi : 2*(m-3)^2+c < (z+1)^2) :
    onset m = max (m+1) (1+(m-3+z)/2) := by
  let k := max (m+1) (1+(m-3+z)/2)
  have bot : m+1 ≤ k := le_max_left ..
  have above : z+1 ≤ 2*k-m+3 := by unfold k; omega
  have h3 : 3 ≤ m := by omega
  have use : ∀ r : ℤ, 1 ≤ r → (m+r < onset m ↔ normGap m r ≤ c) := by
    intro r hr
    have e := onset_le_iff h3 hr
    unfold value at e
    have f := sign r hr
    unfold margin delta at f
    omega
  have upper : onset m ≤ k := by
    have bad : c < normGap m (k-m) := by
      unfold normGap
      nlinarith [mul_self_le_mul_self (show 0 ≤ z+1 by omega) above]
    have := use (k-m) (by omega)
    omega
  change onset m = k
  by_cases sm : k = m+1
  · have := cnt_nonneg (failures m)
    unfold onset at *
    split at * <;> omega
  have under : 2*k-m+1 ≤ z := by unfold k at *; omega
  have good : normGap m (k-1-m) ≤ c := by
    unfold normGap
    nlinarith [mul_self_le_mul_self (show 0 ≤ 2*k-m+1 by omega) under]
  have := use (k-1-m) (by omega)
  omega

/-- One radical for all supports. No vertex or comparison of constructions. -/
theorem radical_onset (m z : ℤ) (hm : 5 ≤ m) (hz : 0 ≤ z)
    (lo : z^2 ≤ 2*(m-3)^2 + 126*(m+2)/(m+17))
    (hi : 2*(m-3)^2 + 126*(m+2)/(m+17) < (z+1)^2) :
    onset m = max (m+1) (1+(m-3+z)/2) :=
  root_boundary hm (c := cutoff m) (fun _ hr => (crossing (by omega) hr).1) hz lo hi

/-- The simplified radical is exact starting at 390. -/
theorem simple_onset (m z : ℤ) (hm : 390 ≤ m) (hz : 0 ≤ z)
    (lo : z^2 ≤ 2*(m-3)^2 + 124) (hi : 2*(m-3)^2 + 124 < (z+1)^2) :
    onset m = 1+(m-3+z)/2 := by
  have f := root_boundary (by omega : 5 ≤ m) (c := 124)
    (fun _ hr => (crossing (by omega) hr).2.1 hm) hz lo hi
  have a : m+4 ≤ z := by by_contra! h; nlinarith
  omega

theorem sharp_390 : onset 389 = 466 ∧
    (546:ℤ)^2 ≤ 2*(389-3)^2+124 ∧ 2*(389-3)^2+124 < (547:ℤ)^2 ∧
    1+((389:ℤ)-3+546)/2 ≠ 466 := by
  rw [radical_onset 389 545 (by decide) (by decide) (by decide) (by decide)]
  decide

end WeakSchur.Repeat
