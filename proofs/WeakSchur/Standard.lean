import WeakSchur.Shifted

/-! Rigidity of the standard construction. The first two forced intervals
almost suffice. Sliding a row of red anchors fills the remaining gap. -/
namespace WeakSchur.Repeat
open Finset
variable {m r n x L R : ℤ} {c : Colouring} {d : Bool}

def reach (m r L R : ℤ) : ℤ := (m+r)*L + K m + (m-1)*(R-L-m+1)

theorem fill (hm : 3 ≤ m) (av : Avoiding c m r n)
    (lp : 1 ≤ L) (len : L+m-1 ≤ R)
    (col : ∀ i : ℤ, L ≤ i → i ≤ R → c i = d)
    (lo : (m+r)*L + K m ≤ x) (hi : x ≤ reach m r L R) (fit : x ≤ n) :
    c x = !d := by
  have low : 2*(m-1)*(L+1)+(m-1)*(m-1-1)+2*(m-1)*0 ≤ 2*(x-(r+1)*L) := by
    linarith only [lo,twoK m]
  have top : 2*(x-(r+1)*L) ≤ 2*(m-1)*R-(m-1)*(m-1-1)-2*(m-1)*0 := by
    unfold reach at hi
    linarith only [hi,twoK m]
  obtain ⟨s,sub,cs,ws⟩ := dense_sum (j := m-1) (by omega)
    _ _ _ 0 _ (within_Icc (L+1) R) (by rw [cnt_Icc (by omega)]; omega)
    (by omega) (by omega) low top
  have out : L ∉ s := fun h => by have := (mem_Icc.mp (sub h)).1; omega
  have solid : Solid c d s := by
    intro i hx
    obtain ⟨a,b⟩ := mem_Icc.mp (sub hx)
    exact ⟨by omega,col _ (by omega) b⟩
  have eq : wt (insert L s)+r*L = x := by rw [wt_insert out]; linarith only [ws]
  have h := av.one (show cnt (insert L s) = m by rw [cnt_insert out,cs]; omega)
    (solid.insert lp (col _ le_rfl (by omega))) (mem_insert_self _ _) (by rw [eq]; exact fit)
  rwa [eq] at h

/-- If a progression cannot meet a half-open interval of width at least
its step size, it cannot jump over it. -/
theorem no_jump {x y z a b : ℤ} (lo : x < z+a) (endpt : 0 ≤ y) (step : b ≤ a)
    (miss : ∀ i : ℤ, 0 ≤ i → i ≤ y → x+i*b < z+a → x+i*b < z) :
    x+y*b < z := by
  by_cases hy : y = 0
  · simpa [hy] using miss 0 le_rfl endpt (by simpa using lo)
  have prev := no_jump (y := y-1) lo (by omega) step
    (fun i il iu => miss i il (by omega))
  exact miss y endpt le_rfl (by linarith only [step,prev])
termination_by y.toNat
decreasing_by omega

def blueEnd (m r : ℤ) := (m+r)*start m r 0 + K m
def nearEnd (m r : ℤ) := reach m r 1 (start m r 0 - 1)

theorem measurements (hm : 3 ≤ m) (hr : 1 ≤ r) :
    let U := start m r 0
    let D := nearEnd m r
    let Z := blueEnd m r
    let a := K m+r
    m ≤ a ∧ m ≤ U-1 ∧ U+m-1 ≤ D ∧ D < Z ∧
    Z+a ≤ reach m r U D ∧ Z ≤ D+1+K m+(m-1)*(U-m)+r*(U-1) := by
  let a := K m+r
  let U := start m r 0
  let D := nearEnd m r
  let Z := blueEnd m r
  have pk : m ≤ K m := by nlinarith [twoK m]
  have ma : m+1 ≤ a := by unfold a; omega
  have eu : U = m+a := by unfold U start a; ring
  have ed : D = U+(m-1)*(a-1) := by unfold D nearEnd reach U start a; ring
  have ez : Z = (m+r)*U+K m := rfl
  have span : U+m-1+a ≤ D := by
    linarith only [ed,mul_nonneg (by omega : 0 ≤ m-3) (by omega : 0 ≤ a-m-1),
      sq_nonneg (m-3),ma,hm]
  have dz : D < Z := by
    rw [ed,ez,eu]
    linarith only [mul_nonneg (by omega : 0 ≤ r) (by omega : 0 ≤ m+a),hm,sq_nonneg m,pk]
  have last : Z+a ≤ reach m r U D := by
    unfold reach
    linarith only [ez,span,ma,hm,mul_nonneg (by omega : 0 ≤ m-2)
      (by omega : 0 ≤ D-U-m+1)]
  have cap : Z ≤ D+1+K m+(m-1)*(U-m)+r*(U-1) := by
    rw [ed,ez,eu]
    unfold a
    have f := mul_nonneg (by omega : 0 ≤ m-3) (by nlinarith : 0 ≤ m^2-m-2)
    have g := mul_nonneg (by omega : 0 ≤ m-2) (by omega : 0 ≤ r-1)
    linarith only [f,g,twoK m,congrArg (m * ·) (twoK m),hm]
  exact ⟨by omega,by omega,by omega,dz,last,cap⟩


theorem standard_forced (hm : 3 ≤ m) (hr : 1 ≤ r)
    (av : Avoiding c m r (base m r-1))
    (low : ∀ i : ℤ, 1 ≤ i → i < start m r 0 → c i = d) :
    Matches (base m r-1) c (standard m r) d := by
  let U := start m r 0
  let D := nearEnd m r
  let Z := blueEnd m r
  let a := K m + r
  have e : base m r = Z+a := base_eq m r
  have ms : m ≤ a ∧ m ≤ U-1 ∧ U+m-1 ≤ D ∧ D < Z ∧
      Z+a ≤ reach m r U D ∧ Z ≤ D+1+K m+(m-1)*(U-m)+r*(U-1) := measurements hm hr
  obtain ⟨ma,mu,ud,dz,full,cap⟩ := ms
  have eu : U = m+a := by unfold U start a; ring
  have left : ∀ i : ℤ, U ≤ i → i ≤ D → c i = !d := by
    intro i l h
    exact fill hm av (L := 1) (R := U-1) le_rfl (by omega)
      (fun _ lo hi => low _ lo (by change _ < U; omega)) (by unfold a at eu; omega)
      h (by omega)
  have right : ∀ i : ℤ, Z ≤ i → i < Z+a → c i = d := by
    intro i l h
    have res := fill hm av (by omega : 1 ≤ U) ud left (x := i) l (by omega) (by omega)
    rwa [Bool.not_not] at res
  have gap : ∀ i : ℤ, D < i → i < Z → c i = !d := by
    intro i di iz
    apply other_colour
    intro red
    have slide : ∀ j y : ℤ, 0 ≤ j → j ≤ U-m → j+1 ≤ y → y ≤ j+m-1 →
        i+K m+(m-1)*j+r*y < Z+a → i+K m+(m-1)*j+r*y < Z := by
      intro j y lj hj ly hy fit
      let A := Icc (j+1) (j+m-1)
      have len : cnt A = m-1 := by unfold A; rw [cnt_Icc (by omega)]; omega
      have wtA : wt A = K m+(m-1)*j := by
        unfold A
        linarith only [wt_Icc (L := j+1) (R := j+m-1) (by omega),twoK m]
      have solid : Solid c d A := by
        intro z hz
        obtain ⟨l,u⟩ := mem_Icc.mp hz
        exact ⟨by omega,low _ (by omega) (by change _ < U; omega)⟩
      have ni : i ∉ A := fun h => by have := (mem_Icc.mp h).2; omega
      have blue := av.shift len solid (mem_Icc.mpr ⟨ly,hy⟩ : y ∈ A)
        (by omega) ni red (by omega)
      by_contra! ge
      exact colour_ne d (blue.symm.trans (right _ (by omega) (by omega)))
    have first : i+a+(m-2)*r < Z := by
      apply no_jump (a := a) (by omega) (by omega) (by unfold a; nlinarith [twoK m])
      intro j l h fit
      have ee : i+a+j*r = i+K m+(m-1)*0+r*(1+j) := by unfold a; ring
      rw [ee] at fit ⊢
      exact slide 0 (1+j) (by omega) (by omega) (by omega) (by omega) fit
    have last : i+a+(m-2)*r+(U-m)*(m+r-1) < Z := by
      apply no_jump (a := a) (by omega) (by omega) (by unfold a; nlinarith [twoK m])
      intro j l h fit
      have ee : i+a+(m-2)*r+j*(m+r-1) = i+K m+(m-1)*j+r*(j+m-1) := by unfold a; ring
      rw [ee] at fit ⊢
      exact slide j (j+m-1) l h (by omega) le_rfl fit
    unfold a at last
    linarith only [cap,last,di]
  intro x pos top
  change c x = if decide (U ≤ x ∧ x < Z) then !d else d
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    rcases le_or_gt x D with g|g
    · exact left x h.1 g
    · exact gap x g h.2
  · rename_i h
    rcases lt_or_ge x U with g|g
    · exact low x pos g
    · exact right x (by omega) (by omega)

end WeakSchur.Repeat
