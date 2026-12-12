import WeakSchur.Mass

/-! The two competing lower bounds. r = number of repetitions, m = support size. -/
namespace WeakSchur.Repeat

def base (m r : ℤ) := (m+r)^2 + (K m+1)*(m+r) + m*(m-2)
def start (m r t : ℤ) := K m + (m+r)*(t+1)
def cap (m r t : ℤ) := K m + (m-1)*t + r*(t+1)
def arc (m r t : ℤ) := m*(2*m-1)+(m-1-t)*cap m r t + r*(t+2)
def slope (m r : ℤ) := (m-1)*(m+2*r-2)
def vertex (m r : ℤ) := (slope m r + 2*(m+r-1)) / (4*(m+r-1))
def value (m r : ℤ) := max (base m r) (arc m r (vertex m r))
def delta (m r t : ℤ) := arc m r t - base m r

variable {m r t : ℤ}

theorem base_expand (m r : ℤ) :
    2*base m r = m^3+3*m^2-2*m+r*(m^2+3*m+2)+2*r^2 := by
  unfold base
  linarith only [congrArg ((m+r)* ·) (twoK m)]

theorem base_eq (m r : ℤ) :
    base m r = (m+r)*start m r 0 + K m + (K m+r) := by
  unfold base start
  linarith only [twoK m]

theorem base_shift (m r : ℤ) : base m r =
    m*(2*m-1) + m*(K m+r) + r*(1+K m+r+m) := by
  rw [base_eq]
  unfold start
  linarith only [twoK m]

theorem arc_eq (m r t : ℤ) : 2*arc m r t =
    t*(t+1)+2*(m-t)*start m r t+(m-t)*(m-t-1)+2*r := by
  unfold arc start cap
  linarith only [twoK m]

theorem delta_eq (m r t : ℤ) :
    2*delta m r t = -2*(m+r-1)*t^2+slope m r*t-m*(m-1)-r*m*(m+1)-2*r^2 := by
  unfold delta
  have := arc_eq m r t
  unfold start at this
  unfold slope
  linarith only [this,base_expand m r,congrArg ((m-t)* ·) (twoK m)]

theorem vertex_spec (hm : 3 ≤ m) (hr : 1 ≤ r) :
    1 ≤ vertex m r ∧ vertex m r < m ∧
    4*(m+r-1)*vertex m r ≤ slope m r + 2*(m+r-1) ∧
    slope m r - 2*(m+r-1) ≤ 4*(m+r-1)*vertex m r := by
  let d := 4*(m+r-1)
  let a := slope m r + 2*(m+r-1)
  have dp : 0 < d := by unfold d; omega
  have s : d ≤ a := by
    unfold d a slope
    nlinarith [mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ m+2*r-2 by omega)]
  have f : a < m*d := by
    unfold d a slope
    nlinarith [mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ m+r by omega)]
  have lo : d*(a/d) ≤ a := Int.mul_ediv_self_le dp.ne'
  have hi := Int.emod_lt_of_pos a dp
  have eq := Int.emod_add_mul_ediv a d
  have large : 1 ≤ a/d := (Int.le_ediv_iff_mul_le dp).mpr (by simpa using s)
  have small : a/d < m := (Int.ediv_lt_iff_lt_mul dp).mpr f
  change 1 ≤ a/d ∧ a/d < m ∧ d*(a/d) ≤ a ∧ slope m r - 2*(m+r-1) ≤ d*(a/d)
  refine ⟨large,small,lo,?_⟩
  have : slope m r - 2*(m+r-1) = a-d := by unfold a d; omega
  omega

theorem best (hm : 3 ≤ m) (hr : 1 ≤ r) (t : ℤ) :
    arc m r t ≤ arc m r (vertex m r) := by
  let p := vertex m r
  obtain ⟨_,_,left,right⟩ := vertex_spec hm hr
  change 4*(m+r-1)*p ≤ _ at left
  change _ ≤ 4*(m+r-1)*p at right
  have g : 0 ≤ (p-t)*(slope m r - 2*(m+r-1)*(p+t)) := by
    rcases lt_trichotomy t p with h|h|h
    · apply mul_nonneg (by omega)
      linarith only [left,mul_nonneg (show 0 ≤ m+r-1 by omega) (show 0 ≤ p-t-1 by omega)]
    · simp [h]
    · apply mul_nonneg_of_nonpos_of_nonpos (by omega)
      linarith only [right,mul_nonneg (show 0 ≤ m+r-1 by omega) (show 0 ≤ t-p-1 by omega)]
  have a := delta_eq m r p
  have b := delta_eq m r t
  unfold delta at a b
  change arc m r t ≤ arc m r p
  linarith only [a,b,g]

theorem arc_le (hm : 3 ≤ m) (hr : 1 ≤ r) (t : ℤ) : arc m r t ≤ value m r :=
  le_trans (best hm hr t) (le_max_right ..)

theorem base_le (m r : ℤ) : base m r ≤ value m r := le_max_left ..

theorem delta_drop (hm : 3 ≤ m) {p : ℤ} (hr : 0 ≤ r) (less : r < p) (t : ℤ) :
    delta m p t < delta m r t := by
  have h : 0 < (p-r)*((m-t)^2+t^2+m+2*t+2*(p+r)) := by
    apply mul_pos (by omega)
    nlinarith [sq_nonneg (m-t),sq_nonneg (t+1)]
  have f := delta_eq m p t
  have g := delta_eq m r t
  unfold slope at f g
  linarith only [f,g,h]

end WeakSchur.Repeat
