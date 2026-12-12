import WeakSchur.Fast

/-! A quadratic norm decides whether the two constructions cross.
Off the diagonal there is exactly one joint maximum, at k=92, m=79.
For m≥390 a constant 124 suffices, and for all m a rational cutoff
gives a single radical. -/
namespace WeakSchur.Repeat

def normGap (m r : ℤ) : ℤ := (m+2*r+3)^2 - 2*(m-3)^2
def margin (m r : ℤ) : ℤ := delta m r (vertex m r)
def cutoff (m : ℤ) : ℤ := 126*(m+2)/(m+17)

variable {m r : ℤ}

theorem margin_dec (hm : 3 ≤ m) {a b : ℤ} (ha : 1 ≤ a) (h : a < b) :
    margin m b < margin m a := by
  have g := delta_drop hm (by omega : 0 ≤ a) h (vertex m b)
  have f := best hm ha (vertex m b)
  unfold margin delta
  unfold delta at g
  omega

theorem gap_inc (hm : 3 ≤ m) {a b : ℤ} (ha : 1 ≤ a) (h : a < b) :
    normGap m a < normGap m b := by
  unfold normGap
  nlinarith

theorem odd_square {z : ℤ} (odd : z % 2 = 1) : ∃ w : ℤ, z^2 = 8*w+1 := by
  have alt : z = 4*(z/4)+1 ∨ z = 4*(z/4)+3 := by omega
  generalize z/4 = a at alt
  rcases alt with h|h <;> subst z
  · exact ⟨2*a^2+a, by ring⟩
  · exact ⟨2*a^2+3*a+1, by ring⟩

theorem gap_residues (m r : ℤ) :
    (∃ w : ℤ, m = 2*w+1 ∧ normGap m r % 4 = 0) ∨
    (∃ w : ℤ, m = 2*w ∧ normGap m r % 8 = 7) := by
  by_cases oe : m % 2 = 1
  · left
    refine ⟨m/2, by omega, ?_⟩
    have h : normGap m r = 4*((m/2+r+2)^2-2*(m/2-1)^2) := by
      have g : m = 2*(m/2)+1 := by omega
      generalize m/2 = w at *
      subst m
      unfold normGap
      ring
    omega
  · right
    refine ⟨m/2,by omega,?_⟩
    obtain ⟨v,hv⟩ := odd_square (z := m+2*r+3) (by omega)
    obtain ⟨w,hw⟩ := odd_square (z := m-3) (by omega)
    unfold normGap
    omega

theorem gap_positive (hm : 928 ≤ m) (hr : 1 ≤ r) (low : normGap m r ≤ 126) :
    0 < margin m r := by
  have h3 : 3 ≤ m := by omega
  -- Write x=m-3, y=m+2r+3. The bound 200y ≤ 283x is deliberately coarse.
  have approx : 200*(m+2*r+3) ≤ 283*(m-3) := by
    by_contra! bad
    unfold normGap at low
    nlinarith [mul_self_le_mul_self (show 0 ≤ 283*(m-3) by omega) bad.le]
  have suff : ∀ t, 0 < delta m r t → 0 < margin m r := by
    intro t dt
    have := best h3 hr t
    unfold margin delta
    unfold delta at dt
    omega
  rcases gap_residues m r with ⟨w,e,p⟩ | ⟨w,e,p⟩
  · have small : normGap m r ≤ 124 := by omega
    have id : 8*delta m r (w-r-4) =
        24*(m-3) + 20*(m+2*r+3) + 48 - (2*r+10)*normGap m r := by
      subst m
      have h := delta_eq (2*w+1) r (w-r-4)
      unfold slope at h
      unfold normGap
      linarith only [h]
    apply suff (w-r-4)
    linarith only [id,hm,approx,mul_le_mul_of_nonneg_left small (show 0 ≤ 2*r+10 by omega)]
  · have small : normGap m r ≤ 119 := by omega
    have id : 8*delta m r (w-r-5) =
        25*(m-3) + 19*(m+2*r+3) + 70 - (2*r+12)*normGap m r := by
      subst m
      have h := delta_eq (2*w) r (w-r-5)
      unfold slope at h
      unfold normGap
      linarith only [h]
    apply suff (w-r-5)
    linarith only [id,hm,approx,mul_le_mul_of_nonneg_left small (show 0 ≤ 2*r+12 by omega)]

theorem gap_negative (hm : 928 ≤ m) (hr : 1 ≤ r) (high : 127 ≤ normGap m r) :
    margin m r < 0 := by
  rcases high.eq_or_lt with edge | wide
  · -- The last odd residue 127 needs a rounding argument.
    rcases gap_residues m r with ⟨w,_,p⟩ | ⟨w,e,_⟩
    · omega
    have id : 8*delta m r (w-r-5) =
        25*(m-3) + 19*(m+2*r+3) + 70 - (2*r+12)*normGap m r := by
      subst m
      have h := delta_eq (2*w) r (w-r-5)
      unfold slope at h
      unfold normGap
      linarith only [h]
    have res : slope m r - 4*(m+r-1)*(w-r-5) = (m+2*r+3)+115 := by
      subst m
      unfold slope
      unfold normGap at edge
      linarith only [edge]
    obtain ⟨_,_,l,u⟩ := vertex_spec (by omega : 3 ≤ m) hr
    have close : vertex m r = w-r-5 := by
      by_contra! ne
      rcases lt_or_gt_of_ne ne with h|h
      · have := mul_le_mul_of_nonneg_left (show vertex m r+1 ≤ w-r-5 by omega)
          (show 0 ≤ 4*(m+r-1) by omega)
        linarith only [this,res,u,hm,hr]
      · have := mul_le_mul_of_nonneg_left (show w-r-5+1 ≤ vertex m r by omega)
          (show 0 ≤ 4*(m+r-1) by omega)
        linarith only [this,res,l,hm]
    have appr : 152*(m-3) < 108*(m+2*r+3) := by
      by_contra! n
      unfold normGap at edge
      nlinarith [mul_self_le_mul_self (show 0 ≤ 108*(m+2*r+3) by omega) n]
    unfold margin
    rw [close]
    rw [← edge] at id
    linarith only [id,appr]
  · -- Outside that strip even the maximum over real t is negative.
    let x := m-3
    let y := m+2*r+3
    have xp : 925 ≤ x := by unfold x; omega
    have yp : x+8 ≤ y := by unfold y x; omega
    have d : discriminant m r =
        65*x^2 + 44*x*y + 20*x + 8*y + 4 -
          (x^2 + 8*x + 2*y - 8)*normGap m r := by
      unfold x y normGap discriminant slope
      ring
    have g : y^2 = 2*x^2 + normGap m r := by unfold x y normGap; ring
    have quad : 44*x*y ≤ 31*x^2 + 16*y^2 := by
      linarith only [sq_nonneg (8*y-11*x),sq_nonneg x]
    have ds : discriminant m r < 0 := by
      have hd : 128 ≤ normGap m r := by omega
      have f := mul_le_mul_of_nonneg_left hd (show 0 ≤ x^2+8*x+2*y-24 by nlinarith)
      linarith only [xp,yp,d,g,quad,f]
    by_contra! e
    unfold margin at e
    linarith only [square m r (vertex m r),ds,
      sq_nonneg (slope m r - 4*(m+r-1)*vertex m r),
      mul_nonneg (show 0 ≤ 16*(m+r-1) by omega) e]

end WeakSchur.Repeat
