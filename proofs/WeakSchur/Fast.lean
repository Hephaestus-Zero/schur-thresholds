import WeakSchur.Gaiser

/-! One square root and one comparison suffice at every support size.
The square root is supplied by its integer certificate, so the theorem
is independent of any particular implementation of square root. -/
namespace WeakSchur.Repeat
variable {m r z : ℤ}

def discriminant (m r : ℤ) : ℤ :=
  slope m r ^ 2 - 8*(m+r-1)*(m*(m-1)+r*m*(m+1)+2*r^2)

theorem square (m r t : ℤ) :
    16*(m+r-1)*delta m r t =
    discriminant m r - (slope m r - 4*(m+r-1)*t)^2 := by
  unfold discriminant
  linarith only [congrArg (8*(m+r-1)* ·) (delta_eq m r t)]

theorem below_line (hm : 5 ≤ m) (hr : 1 ≤ r)
    (low : (m+2*r+3)^2 ≤ 2*(m-3)^2) : base m r < value m r := by
  have h : 4*(m+r-1)^2 < discriminant m r := by
    have u := mul_nonneg (show 0 ≤ m^2+4*m+4*r-16 by nlinarith)
      (sub_nonneg.mpr low)
    have v := mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 104*m-336 by omega)
    have w := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ 84*m-228 by omega)
    unfold discriminant slope
    linarith only [u,v,w]
  obtain ⟨_,_,lo,hi⟩ := vertex_spec (show 3 ≤ m by omega) hr
  have close :
      (slope m r - 4*(m+r-1)*vertex m r)^2 ≤ 4*(m+r-1)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have pos := square m r (vertex m r)
  have x : 0 < delta m r (vertex m r) := by
    by_contra! n
    linarith only [h,close,pos,mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ 16*(m+r-1)) n]
  unfold delta at x
  have g := arc_le (by omega : 3 ≤ m) hr (vertex m r)
  omega

theorem above_line (hm : 5 ≤ m) (hr : 1 ≤ r)
    (high : 2*(m-3)^2 ≤ (m+2*r+1)^2) : value m r ≤ base m r := by
  have h3 : 3 ≤ m := by omega
  unfold value
  apply max_le le_rfl
  by_contra! bad
  let t := vertex m r
  have ht : 1 ≤ t := (vertex_spec h3 hr).1
  have cp : 0 ≤ cap m r t := by unfold cap; nlinarith [twoK m]
  have ex : 0 ≤ excess m r t := by unfold excess; change base m r < arc m r t at bad; omega
  obtain ⟨_,_,rt,tm⟩ := over_params h3 hr ht ex
  have h : discriminant m r < 0 := by
    have u := mul_nonneg (show 0 ≤ m^2-20*r+12 by nlinarith [sq_nonneg (m-5)])
      (sub_nonneg.mpr high)
    have v := mul_nonneg (show 0 ≤ m-3 by omega)
      (show 0 ≤ 112*r^2+196*r-148 by nlinarith)
    have w := mul_nonneg (show 0 ≤ r by omega) (sq_nonneg r)
    unfold discriminant slope
    linarith only [u,v,w,hr,sq_nonneg (r-1)]
  have pos : 0 < delta m r t := sub_pos.mpr bad
  linarith only [h,square m r t,sq_nonneg (slope m r-4*(m+r-1)*t),
    mul_pos (by omega : 0 < 16*(m+r-1)) pos]

def candidate (m z : ℤ) := max (m+1) ((z+m-3)/2+1)

def quick (m z : ℤ) :=
  let k := candidate m z
  if base m (k-m) < arc m (k-m) (vertex m (k-m)) then k+1 else k

/-- z is the floor of the square root of 2(m-3)^2. -/
theorem fast_onset (m z : ℤ) (hm : 5 ≤ m) (hz : 0 ≤ z)
    (lo : z^2 ≤ 2*(m-3)^2) (hi : 2*(m-3)^2 < (z+1)^2) :
    onset m = quick m z := by
  let k := candidate m z
  have lower : m+1 ≤ k := le_max_left ..
  have above : z+1 ≤ 2*k-m+3 := by unfold k candidate; omega
  have before : k = m+1 ∨ (m+1 < k ∧ 2*k-m+1 ≤ z) := by unfold k candidate; omega
  have h3 : 3 ≤ m := by omega
  have min_k : k ≤ onset m := by
    rcases before with h|h
    · have := cnt_nonneg (failures m)
      unfold onset; split <;> omega
    have a : 1 ≤ k-m-1 := by omega
    have g := below_line hm a (by nlinarith [h.2])
    have := (onset_le_iff h3 a).not.mpr (not_le.mpr g)
    omega
  have max_k : onset m ≤ k+1 := by
    have a : 1 ≤ k+1-m := by omega
    have g := above_line hm a (by nlinarith)
    have := (onset_le_iff h3 a).mpr g
    omega
  have g := onset_le_iff h3 (show 1 ≤ k-m by omega)
  unfold value at g
  change onset m =
    if base m (k-m) < arc m (k-m) (vertex m (k-m)) then k+1 else k
  split <;> omega

theorem onset_million : onset 1000000 = 1207104 := by
  rw [fast_onset 1000000 1414209 (by decide) (by decide) (by decide) (by decide)]
  decide

end WeakSchur.Repeat
