import WeakSchur.Early

/-! If the translation does not fit, realize the same sum in the other colour. -/
namespace WeakSchur.Repeat
open Finset
variable {m r b j p q n t a : ℤ} {c : Colouring} {d : Bool}

theorem far (hm : 3 ≤ m) (hr : 1 ≤ r) (en : value m r-1 ≤ n)
    (av : Avoiding c m r n) (hb : 2*m ≤ b)
    (eb : b ∈ row c (!d) b) (cb : cnt (row c (!d) b) = m)
    (hq : q ∈ row c (!d) b) (qm : q ≤ m)
    (ht : t = cnt (row c (!d) (2*m-1))) (te : 1 ≤ t)
    (ha : a ≤ cap m r t)
    (le : wt (row c (!d) b)+r*q ≤ arc m r t)
    (fit : wt (row c (!d) b)+r*q ≤ n)
    (over : n < wt (row c (!d) b)+r*q+a) : False := by
  let D := row c (!d) (2*m-1)
  let B := row c (!d) b
  let T := wt B + r*q
  have g := base_le m r
  have ex : 0 ≤ excess m r t := by unfold excess; omega
  obtain ⟨ml,tl,rt,tm⟩ := over_params hm hr te ex
  have sub : D ⊆ B := row_mono _ _ (by omega)
  have cd : cnt (B \ D) = m-t := by rw [cnt_sub sub,ht,cb]
  have box : 2*T ≤ 2*t*(2*m-1)-t*(t-1)+2*(m-t)*b-(m-t)*(m-t-1)+2*r*m := by
    have m1 := max_sum (show cnt D = t from ht.symm) (R := 2*m-1)
      (fun _ hx => (mem_row.mp hx).2.1)
    have m2 := max_sum cd (R := b) (fun _ hx => (mem_row.mp (mem_sdiff.mp hx).1).2.1)
    rw [wt_sub sub] at m2
    unfold T
    linarith only [m1,m2,mul_le_mul_of_nonneg_left qm (show 0 ≤ r by omega)]
  obtain ⟨holes,non⟩ := holeCount cb eb (by omega : 0 ≤ 2*m-1) (by omega)
  rw [← ht,show 2*m-1+1 = 2*m by omega] at holes
  rw [← ht] at non
  obtain ⟨len,span,lo,hi⟩ := over_endpoints ml hr tl rt tm ha (by unfold T B; omega) box
  obtain ⟨Z,hz,cz,x,hx,wz⟩ := padded (j := m) (r := r) hm (by omega)
    _ _ _ _ T (stock_range c d (2*m) (b-1)) holes non (by omega) span lo hi
  have col : Solid c d Z := by
    intro i hi
    obtain ⟨⟨l,_⟩,e⟩ := mem_stock.mp (hz hi)
    exact ⟨by omega,e⟩
  change T ≤ n at fit
  have blue := av.one cz col hx (by rw [wz]; exact fit)
  rw [wz] at blue
  have red : c T = !(!d) := av.one cb (row_solid _ _ _) hq fit
  exact colour_ne _ (red.symm.trans blue)

end WeakSchur.Repeat
