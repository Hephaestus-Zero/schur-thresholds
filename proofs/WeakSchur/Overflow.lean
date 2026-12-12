import WeakSchur.Parabola

/-! Endpoint inequalities for a translation that does not fit. -/
namespace WeakSchur.Repeat
variable {m r t b T a : ℤ}

def excess (m r t : ℤ) := arc m r t + cap m r t - base m r

theorem excess_eq (m r t : ℤ) :
    2*excess m r t = (m-1)*t*(m-2*t) -
      r*((m-t)^2+t^2+m-2) - 2*r^2 := by
  have h := delta_eq m r t
  unfold delta slope at h
  unfold excess cap
  linarith only [h,twoK m]

theorem falls (hm : 3 ≤ m) {p : ℤ} (hp : 0 ≤ p) (le : p ≤ r) (t : ℤ) :
    excess m r t ≤ excess m p t := by
  have g := mul_nonneg (sub_nonneg.mpr le)
    (show 0 ≤ (m-t)^2+t^2+m-2+2*(r+p) by nlinarith [sq_nonneg (m-t),sq_nonneg t])
  linarith only [excess_eq m r t,excess_eq m p t,g]

theorem over_params (hm : 3 ≤ m) (hr : 1 ≤ r) (ht : 1 ≤ t) (over : 0 ≤ excess m r t) :
    7 ≤ m ∧ 2 ≤ t ∧ r < t ∧ 2*t < m := by
  have rt : r < t := by
    by_contra! n
    have g := falls hm (by omega : 0 ≤ t) n t
    have f := mul_pos (by omega : 0 < t) (by nlinarith : 0 < m+t^2-1)
    linarith only [over,g,f,excess_eq m t t]
  have tm : 2*t < m := by
    by_contra! n
    have f := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by omega : 0 ≤ m-1) (by omega : 0 ≤ t)) (by omega : m-2*t ≤ 0)
    have u := mul_pos (show 0 < r by omega)
      (show 0 < (m-t)^2+t^2+m-2 by nlinarith [sq_nonneg (m-t),sq_nonneg t])
    linarith only [over,f,u,excess_eq m r t,sq_nonneg r]
  refine ⟨?_,by omega,rt,tm⟩
  by_contra! small
  have f : 0 ≤ excess m 1 t := le_trans over (falls hm (by decide) hr t)
  have tl : 2 ≤ t := by omega
  have tu : t ≤ 3 := by omega
  interval_cases t <;> interval_cases m <;> revert f <;> decide

theorem over_endpoints (hm : 7 ≤ m) (hr : 1 ≤ r) (ht : 2 ≤ t)
    (rt : r < t) (tm : 2*t < m)
    (ha : a ≤ cap m r t) (over : base m r ≤ T+a)
    (bound : 2*T ≤ 2*t*(2*m-1)-t*(t-1)+2*(m-t)*b-(m-t)*(m-t-1)+2*r*m) :
    let h := m-1-t
    m + 4*h ≤ b-2*m ∧
    (m-1)*(m-2+2*h) ≤ (m-2-r)*((b-1)-2*m) ∧
    2*(m+r)*(2*m+h)+m*(m-1) ≤ 2*T ∧
    2*T ≤ 2*(m+r)*((b-1)-h)-m*(m-1) := by
  unfold cap at ha
  have high : m^2+4*m < 2*b := by
    by_contra! low
    have b1 := mul_le_mul_of_nonneg_left low (show 0 ≤ m-t by omega)
    have b2 := mul_nonneg (show 0 ≤ t-2 by omega)
      (show 0 ≤ m^2-4*m+2*t+8 by nlinarith)
    have b3 := mul_le_mul_of_nonneg_right (show 1 ≤ r by omega)
      (show 0 ≤ m^2+m-2*t by nlinarith)
    linarith only [bound,b1,b2,b3,ha,over,twoK m,base_expand m r,
      sq_nonneg (m-5),sq_nonneg r,hm,tm]
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [sq_nonneg (m-7)]
  · have g : 4*(m-1) ≤ b-1-2*m := by nlinarith [sq_nonneg (m-4)]
    have h1 := mul_le_mul_of_nonneg_right g (by omega : 0 ≤ m-2-r)
    have h2 := mul_le_mul_of_nonneg_left (by omega : m-2+2*(m-1-t) ≤ 4*(m-2-r))
      (by omega : 0 ≤ m-1)
    linarith only [h1,h2]
  · have f := mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m^2-5*m by nlinarith)
    have g := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ m^2-3*m+2 by nlinarith)
    linarith only [f,g,ha,over,twoK m,base_expand m r,sq_nonneg r,hm,ht]
  · have f := mul_nonneg (show 0 ≤ t-2 by omega) (show 0 ≤ 2*b-4*m+2 by nlinarith)
    have g := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ b-2*m+t by nlinarith)
    linarith only [f,g,bound,high,sq_nonneg t]

end WeakSchur.Repeat
