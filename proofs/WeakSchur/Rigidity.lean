import WeakSchur.Upper
import WeakSchur.Lower

/-! Every extremal colouring is a block colouring, up to interchanging colours. -/
open Finset
namespace WeakSchur
variable {c : Colouring} {d : Bool} {k t x n : ℤ}

/-- The maximum k-sum of the first full red interval. -/
def M (k t : ℤ) := k*(U k t - 1) - K k

theorem U_gap (hk : 5 ≤ k) (ht : 1 ≤ t) : 3*k ≤ U k t := by
  have h := K_big hk
  unfold U
  linarith only [hk,h,mul_le_mul_of_nonneg_left ht (show 0 ≤ k by omega)]

theorem middle_sums (hk : 5 ≤ k) (ht : 1 ≤ t) (tk : t ≤ k-2)
    (av : Avoid c k n) (red : ∀ i, t < i → i < U k t → c i = d)
    (ux : U k t ≤ x) (xm : x ≤ M k t) (xn : x ≤ n) : c x = !d := by
  have h := U_gap hk ht
  have l : 2*k*(t+1)+k*(k-1)+2*k*0 ≤ 2*x := by
    unfold U at ux
    linarith only [ux,twoK k]
  have r : 2*x ≤ 2*k*(U k t-1)-k*(k-1)-2*k*0 := by
    unfold M at xm
    linarith only [xm,twoK k]
  obtain ⟨s,sub,cs,w⟩ := dense_sum (j := k) (by omega) _ _ _ 0 x
    (within_Icc (t+1) (U k t - 1)) (by rw [cnt_Icc (by omega)]; omega)
    (by omega) (by omega) l r
  have col : Solid c d s := by
    intro y hy
    obtain ⟨p,q⟩ := mem_Icc.mp (sub hy)
    exact ⟨by omega, red y (by omega) (by omega)⟩
  rw [← w]
  exact av.forced cs col (by omega)

theorem covers_F (hk : 5 ≤ k) (ht : 2 ≤ t) : F k t ≤ M k t := by
  unfold M F U
  have p := mul_nonneg (sq_nonneg k) (sub_nonneg.mpr ht)
  have q := mul_nonneg (show 0 ≤ k-1 by omega) (sq_nonneg t)
  have r := mul_nonneg (show 0 ≤ 3*k-2 by omega) (show 0 ≤ t by omega)
  linarith only [p,q,r,twoK k,congrArg (t * ·) (twoK k)]

theorem M_gap (k : ℤ) : 2*(F k 1-M k 1) = (k-1)*(k-4) := by
  unfold M F U
  linarith only [twoK k]

theorem M_span (hk : 5 ≤ k) : U k 1 + 2*k-1 ≤ M k 1 := by
  have g := U_gap (t := 1) hk (by omega)
  unfold M
  linarith only [twoK k,hk,
    mul_le_mul_of_nonneg_left g (show 0 ≤ k-1 by omega),
    mul_nonneg (show 0 ≤ k-5 by omega) (show 0 ≤ k by omega)]

theorem final_red (av : Avoid c k (E k-1)) (hk : 5 ≤ k) (one : c 1 = !d)
    (red : ∀ i, 1 < i → i < U k 1 → c i = d)
    (xf : F k 1 ≤ x) (xe : x < E k) : c x = d := by
  have gap : M k 1 < F k 1 := by
    linarith only [M_gap k, mul_pos (show 0 < k-1 by omega) (show 0 < k-4 by omega)]
  have sp := M_span hk
  have h := U_gap (t := 1) hk (by omega)
  have lo : 2*(k-1)*U k 1+(k-1)*(k-1-1)+2*(k-1)*0 ≤ 2*(x-1) := by
    linarith only [xf,F_sum k 1]
  have hi : 2*(x-1) ≤ 2*(k-1)*(U k 1+2*k-1)-(k-1)*(k-1-1)-2*(k-1)*0 := by
    linarith only [xe,F_sum k 1,E_eq k,twoK k,
      mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ k by omega)]
  obtain ⟨s,sub,cs,w⟩ := dense_sum (j := k-1) (by omega) _ _ _ 0 (x-1)
    (within_Icc (U k 1) (U k 1+2*k-1)) (by rw [cnt_Icc (by omega)]; omega)
    (by omega) (by omega) lo hi
  have col : Solid c (!d) s := by
    intro y hy
    obtain ⟨p,q⟩ := mem_Icc.mp (sub hy)
    exact ⟨by omega,middle_sums hk (by omega) (by omega) av red p (by omega) (by omega)⟩
  have n : 1 ∉ s := fun hy => by have := (mem_Icc.mp (sub hy)).1; omega
  have e := av.shift cs col (x := 1) (by omega) n one (by omega)
  rw [show 1+wt s = x by omega,Bool.not_not] at e
  exact e

theorem bridge_blue (av : Avoid c k (E k-1)) (hk : 5 ≤ k) (one : c 1 = !d)
    (red : ∀ i, 1 < i → i < U k 1 → c i = d)
    (xm : M k 1 < x) (xf : x < F k 1) : c x = !d := by
  have h := U_gap (t := 1) hk (by omega)
  have sp := M_span hk
  let s := Icc (2:ℤ) k
  have cs : cnt s = k-1 := by unfold s; rw [cnt_Icc (by omega)]; omega
  have ws : wt s = K k+k-1 := by
    unfold s
    linarith only [wt_Icc (L := 2) (R := k) (by omega),twoK k]
  have col : Solid c d s := by
    intro i hi
    obtain ⟨p,q⟩ := mem_Icc.mp hi
    exact ⟨by omega,red _ (by omega) (by omega)⟩
  have n : x ∉ s := fun hx => by have := (mem_Icc.mp hx).2; omega
  have g1 : F k 1 ≤ x+wt s := by linarith only [M_gap k,xm,ws,twoK k,hk]
  have g2 : x + wt s < E k := by linarith only [xf,ws,E_eq k]
  apply other_colour
  intro r
  have e := av.shift cs col (by omega) n r (by omega)
  have a := final_red av hk one red g1 g2
  exact colour_ne d (e.symm.trans a)

def Matches (n : ℤ) (c f : Colouring) (d : Bool) : Prop :=
  ∀ x, 1 ≤ x → x ≤ n → c x = if f x then !d else d

theorem classify (hk : 5 ≤ k) (av : Avoid c k (answer k-1)) :
    ∃ d : Bool, (E k = answer k ∧ Matches (answer k-1) c (extended k) d) ∨
      ∃ t : ℤ, 2 ≤ t ∧ t ≤ k-2 ∧ F k t = answer k ∧
        Matches (answer k-1) c (blocks k t) d := by
  obtain ⟨_,d,t,tp,tk,alt,first,red⟩ := boundary hk av (by omega)
  refine ⟨d,?_⟩
  rcases alt with ⟨eq,old⟩ | ⟨ge,peakEq⟩
  · subst t
    refine Or.inl ⟨old,?_⟩
    rw [← old] at av ⊢
    intro x pos top
    have one := first 1 (by omega) (by omega)
    simp only [extended,decide_eq_true_eq]
    split
    · rename_i hx
      rcases hx with h|⟨lo,hi⟩
      · exact first x pos h
      by_cases m : x ≤ M k 1
      · exact middle_sums hk tp tk av red lo m top
      · exact bridge_blue av hk one red (by omega) hi
    · rename_i hx
      by_cases h : x < U k 1
      · exact red x (by omega) h
      · exact final_red av hk one red (by omega) (by omega)
  · refine Or.inr ⟨t,ge,tk,peakEq,?_⟩
    intro x pos top
    simp only [blocks,decide_eq_true_eq]
    split
    · rename_i hx
      rcases hx with h|h
      · exact first x pos h
      · exact middle_sums hk tp tk av red h (by have := covers_F hk ge; omega) top
    · rename_i hx
      exact red x (by omega) (by omega)

end WeakSchur
