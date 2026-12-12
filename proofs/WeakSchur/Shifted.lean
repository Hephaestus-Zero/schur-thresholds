import WeakSchur.Restricted
import WeakSchur.Rigidity

/-! With a nonempty short blue run, sums over the following red interval
force the entire final run. Only a single repeated point is needed. -/
namespace WeakSchur.Repeat
open Finset
variable {m r t n : ℤ} {c : Colouring} {d : Bool}

theorem full_cover (hm : 5 ≤ m) (hr : 1 ≤ r) (ht : 2 ≤ t) :
    arc m r t ≤ (m+r)*(start m r t-1)-K m := by
  have diag := covers_F hm ht
  have g := mul_nonneg (show 0 ≤ r by omega)
    (show 0 ≤ (m+r+t)*(t+1)+K m-2 by
      nlinarith [twoK m,mul_nonneg (show 0 ≤ m+r+t by omega) (show 0 ≤ t by omega)])
  unfold M F U at diag
  unfold arc cap start
  linarith only [diag,g]

theorem shifted_forced (hm : 3 ≤ m) (hr : 1 ≤ r)
    (ht : 2 ≤ t) (rt : r < t) (tm : 2*t < m) (eq : arc m r t = value m r)
    (av : Avoiding c m r (value m r-1))
    (first : ∀ x, 1 ≤ x → x ≤ t → c x = !d)
    (mid : ∀ x, t < x → x < start m r t → c x = d) :
    Matches (value m r-1) c (shifted m r t) d := by
  have bound : 3*(m-1) ≤ start m r t-t-2 := by
    unfold start
    nlinarith [twoK m,mul_nonneg (by omega : 0 ≤ m+r-1) (by omega : 0 ≤ t-2)]
  have span : (m-1)*(m-2+2*0) ≤ (m-2-r)*((start m r t-1)-(t+1)) := by
    linarith only [mul_le_mul_of_nonneg_left bound (by omega : 0 ≤ m-2-r),
      mul_le_mul_of_nonneg_left (by omega : m-2 ≤ 3*(m-2-r)) (by omega : 0 ≤ m-1)]
  have tail : ∀ x, start m r t ≤ x → x < value m r → c x = !d := by
    intro x lo hi
    have l : 2*(m+r)*(t+1+0)+m*(m-1) ≤ 2*x := by
      unfold start at lo
      linarith only [lo,twoK m]
    have h : 2*x ≤ 2*(m+r)*(start m r t-1-0)-m*(m-1) := by
      linarith only [full_cover (show 5 ≤ m by omega) hr ht,eq,hi,twoK m]
    obtain ⟨s,sub,cs,y,hy,w⟩ := padded hm (show 0 ≤ r by omega)
      _ _ _ 0 x (within_Icc (t+1) (start m r t-1))
      (by rw [cnt_Icc (by omega)]; omega) (by omega) (by omega) span l h
    have solid : Solid c d s := by
      intro i hx
      obtain ⟨a,b⟩ := mem_Icc.mp (sub hx)
      exact ⟨by omega,mid _ (by omega) (by omega)⟩
    rw [← w]
    exact av.one cs solid hy (by omega)
  intro x lo hi
  simp only [shifted,decide_eq_true_eq]
  split
  · rename_i h
    rcases h with a|a
    · exact first x lo a
    · exact tail x a (by omega)
  · rename_i h
    exact mid _ (by omega) (by omega)

end WeakSchur.Repeat
