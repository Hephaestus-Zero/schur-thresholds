import Mathlib.Algebra.BigOperators.Ring.Finset
import WeakSchur.Parabola

/-! Lower bound constructions for any number of distinct inputs ≥ m. -/
open Finset
namespace WeakSchur.Repeat
variable {m r t L n : ℤ} {s a : Bag} {f : ℤ → ℤ}

theorem mass_min (sub : a ⊆ s) (ca : cnt a = m)
    (pos : ∀ i ∈ s, 1 ≤ f i) (cf : ∑ i ∈ s, f i = m+r)
    (low : ∀ i ∈ s, L ≤ i) : wt a + r*L ≤ total s f := by
  have h1 : ∑ i ∈ a, (i-L) ≤ ∑ i ∈ s, (i-L) :=
    sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => sub_nonneg.mpr (low i hi))
  have h2 : ∑ i ∈ s, (i-L) ≤ ∑ i ∈ s, (f i*i - f i*L) := by
    apply sum_le_sum
    intro i hi
    linarith only [mul_nonneg (sub_nonneg.mpr (pos i hi)) (sub_nonneg.mpr (low i hi))]
  have h := h1.trans h2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, ← sum_mul, cf] at h
  unfold cnt at ca
  unfold wt total
  linarith only [h, congrArg (· * L) ca]

theorem mass_max (sub : a ⊆ s) (ca : cnt a = m)
    (pos : ∀ i ∈ s, 1 ≤ f i) (cf : ∑ i ∈ s, f i = m+r)
    (low : ∀ i ∈ s, i ≤ L) : total s f ≤ wt a + r*L := by
  have h1 : ∑ i ∈ a, (L-i) ≤ ∑ i ∈ s, (L-i) :=
    sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => sub_nonneg.mpr (low i hi))
  have h2 : ∑ i ∈ s, (L-i) ≤ ∑ i ∈ s, (f i*L - f i*i) := by
    apply sum_le_sum
    intro i hi
    linarith only [mul_nonneg (sub_nonneg.mpr (pos i hi)) (sub_nonneg.mpr (low i hi))]
  have h := h1.trans h2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, ← sum_mul, cf] at h
  unfold cnt at ca
  unfold wt total
  linarith only [h, congrArg (· * L) ca]

def standard (m r : ℤ) : Colouring := fun x =>
  decide (start m r 0 ≤ x ∧ x < (m+r)*start m r 0 + K m)
def shifted (m r t : ℤ) : Colouring := fun x => decide (x ≤ t ∨ start m r t ≤ x)

theorem base_lower (hm : 3 ≤ m) (hr : 0 ≤ r) (hn : n < base m r) (strict : Bool) :
    ¬ Solution m (m+r) n strict (standard m r) := by
  rintro ⟨s,f,cs,_,cf,top,col⟩
  obtain ⟨a,sub,ca,_⟩ := bottom s (show 0 ≤ m by omega) cs
  have p : ∀ i ∈ s, 1 ≤ f i := fun i hi => (col i hi).2.1
  have lo : ∀ i ∈ s, 1 ≤ i := fun i hi => (col i hi).1
  let U := start m r 0
  let Z := (m+r)*U + K m
  have first : U ≤ total s f := by
    have h := mass_min sub ca p cf lo
    have q := min_sum ca (L := 1) (fun i hi => lo i (sub hi))
    unfold U start
    linarith only [h,q,twoK m]
  have red : total s f < Z → False := by
    intro small
    have b : standard m r (total s f) = true := decide_eq_true ⟨first,small⟩
    have g : ∀ i ∈ s, U ≤ i := by
      intro i hi
      exact (of_decide_eq_true ((col i hi).2.2.2.trans b)).1
    have h := mass_min sub ca p cf g
    have q := min_sum ca (L := U) (fun i hi => g i (sub hi))
    unfold Z at small
    linarith only [h,q,twoK m,small]
  have big : Z ≤ total s f := le_of_not_gt red
  have high : ∀ i ∈ s, i < U ∨ Z ≤ i := by
    intro i hi
    have g := (col i hi).2.2.2
    change decide (U ≤ i ∧ i < Z) = decide (U ≤ total s f ∧ total s f < Z) at g
    simp only [decide_eq_decide] at g
    omega
  by_cases far : ∃ x ∈ s, Z ≤ x
  · obtain ⟨x,hx,le⟩ := far
    obtain ⟨b,hb,cb,_⟩ := bottom (s.erase x) (show 0 ≤ m-1 by omega) (by rw [cnt_erase hx]; omega)
    have nx : x ∉ b := fun g => (mem_erase.mp (hb g)).1 rfl
    have bs := Subset.trans hb (erase_subset x s)
    have h := mass_min (insert_subset hx bs) (show cnt (insert x b) = m by
      rw [cnt_insert nx]; omega) p cf lo
    rw [wt_insert nx] at h
    have g := min_sum cb (L := 1) (fun i hi => lo i (bs hi))
    have eq : base m r = Z + (K m+r) := base_eq m r
    linarith only [eq,hn,h,top,g,le,twoK m]
  · push Not at far
    have lt : ∀ i ∈ s, i ≤ U-1 := by
      intro i hi
      have := high i hi
      have := far i hi
      omega
    have h := mass_max sub ca p cf lt
    have g := max_sum ca (R := U-1) (fun i hi => lt i (sub hi))
    unfold Z at big
    nlinarith only [h,g,big,twoK m,hm,hr,sq_nonneg m]

theorem shifted_blue (hm : 3 ≤ m) (hr : 0 ≤ r) (ht : 1 ≤ t) (tm : t < m)
    (ca : cnt a = m) (col : ∀ i ∈ a, 1 ≤ i ∧ (i ≤ t ∨ start m r t ≤ i)) :
    arc m r t ≤ wt a + r := by
  let U := start m r t
  have startBig : t < U := by
    unfold U start
    nlinarith [twoK m]
  let b := Icc (1:ℤ) t
  let d := Icc U (U+m-t-1)
  have dis : Disjoint b d := by
    apply disjoint_left.mpr
    intro x hx dx
    have := (mem_Icc.mp hx).2
    have := (mem_Icc.mp dx).1
    omega
  have size : cnt (b ∪ d) = cnt a := by
    rw [cnt_union dis,ca]
    unfold b d
    rw [cnt_Icc (by omega),cnt_Icc (by omega)]
    omega
  have eq : wt (b ∪ d) + r = arc m r t := by
    rw [wt_union dis]
    unfold b d U
    linarith only [arc_eq m r t,wt_Icc (L := 1) (R := t) (by omega),
      wt_Icc (L := start m r t) (R := start m r t +m-t-1) (by omega)]
  rw [← eq]
  apply add_le_add_left
  apply compare_wt size (U+m-t-1)
  · intro i hi _
    rcases mem_union.mp hi with g|g
    · have := (mem_Icc.mp g).2; omega
    · exact (mem_Icc.mp g).2
  · intro i hi hn
    obtain ⟨p,q⟩ := col i hi
    by_contra! h
    apply hn
    rcases q with l|l
    · exact mem_union_left _ (mem_Icc.mpr ⟨p,l⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨l,by omega⟩)

theorem shifted_lower (hm : 3 ≤ m) (hr : 0 ≤ r) (ht : 1 ≤ t) (tm : t < m)
    (hn : n < arc m r t) (strict : Bool) :
    ¬ Solution m (m+r) n strict (shifted m r t) := by
  rintro ⟨s,f,cs,_,cf,top,col⟩
  obtain ⟨a,sub,ca,_⟩ := bottom s (show 0 ≤ m by omega) cs
  have p : ∀ i ∈ s, 1 ≤ f i := fun i hi => (col i hi).2.1
  have lo : ∀ i ∈ s, 1 ≤ i := fun i hi => (col i hi).1
  by_cases b : shifted m r t (total s f) = true
  · have q := shifted_blue hm hr ht tm ca (fun i hi =>
      ⟨lo _ (sub hi), of_decide_eq_true ((col i (sub hi)).2.2.2.trans b)⟩)
    linarith only [q,top,hn,mass_min sub ca p cf lo]
  · have g : ∀ i ∈ s, t+1 ≤ i := by
      intro i hi
      have h : shifted m r t i ≠ true := fun h => b ((col i hi).2.2.2.symm.trans h)
      simp [shifted] at h
      omega
    have h := mass_min sub ca p cf g
    have q := min_sum ca (L := t+1) (fun i hi => g i (sub hi))
    apply b
    apply decide_eq_true
    right
    unfold start
    linarith only [h,q,twoK m]

theorem lower (hm : 3 ≤ m) (hr : 1 ≤ r) (strict : Bool) :
    ∃ c, ∀ n : ℤ, n < value m r → ¬Solution m (m+r) n strict c := by
  unfold value
  rcases le_total (arc m r (vertex m r)) (base m r) with h|h
  · rw [max_eq_left h]
    exact ⟨_,fun _ hn => base_lower hm (by omega) hn strict⟩
  · rw [max_eq_right h]
    obtain ⟨p,q,_⟩ := vertex_spec hm hr
    exact ⟨_,fun _ hn => shifted_lower hm (by omega) p q hn strict⟩

end WeakSchur.Repeat
