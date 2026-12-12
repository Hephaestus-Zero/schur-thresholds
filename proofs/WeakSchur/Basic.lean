import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Finite sets of integers. Integer cardinalities keep all endpoint algebra in ℤ. -/
open Finset
namespace WeakSchur

abbrev Bag := Finset ℤ
def cnt (s : Bag) : ℤ := s.card
def wt (s : Bag) : ℤ := ∑ x ∈ s, x
def Within (s : Bag) (L R : ℤ) : Prop := ∀ x ∈ s, L ≤ x ∧ x ≤ R

variable {s t : Bag} {x L R m : ℤ}

theorem cnt_nonneg (s : Bag) : 0 ≤ cnt s := by unfold cnt; omega
theorem cnt_pos (h : 0 < cnt s) : s.Nonempty := by
  apply Finset.card_pos.mp
  unfold cnt at h
  omega
theorem cnt_mono (h : s ⊆ t) : cnt s ≤ cnt t := by
  unfold cnt
  exact_mod_cast Finset.card_le_card h
theorem within_of_subset (h : s ⊆ t) (g : Within t L R) : Within s L R :=
  fun a ha => g a (h ha)
theorem within_Icc (L R : ℤ) : Within (Icc L R) L R :=
  fun _ ha => mem_Icc.mp ha
theorem cnt_Icc (h : L ≤ R + 1) : cnt (Icc L R) = R + 1 - L :=
  Int.card_Icc_of_le _ _ h
theorem card_bound (h : L ≤ R + 1) (g : Within s L R) : cnt s ≤ R + 1 - L := by
  rw [← cnt_Icc h]
  exact cnt_mono fun _ ha => mem_Icc.mpr (g _ ha)

theorem cnt_insert (h : x ∉ s) : cnt (insert x s) = cnt s + 1 := by
  simp [cnt, card_insert_of_notMem h]
theorem wt_insert (h : x ∉ s) : wt (insert x s) = x + wt s := sum_insert h
theorem cnt_erase (h : x ∈ s) : cnt (s.erase x) = cnt s - 1 := by
  have h1 : x ∉ s.erase x := notMem_erase _ _
  simpa [insert_erase h] using (show cnt (s.erase x) = cnt (insert x (s.erase x)) - 1 by
    rw [cnt_insert h1]; omega)
theorem wt_erase (h : x ∈ s) : wt (s.erase x) = wt s - x :=
  sum_erase_eq_sub h
theorem cnt_sub (h : s ⊆ t) : cnt (t \ s) = cnt t - cnt s := by
  unfold cnt
  rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
theorem wt_sub (h : s ⊆ t) : wt (t \ s) = wt t - wt s :=
  eq_sub_of_add_eq (sum_sdiff h)
theorem cnt_union (h : Disjoint s t) : cnt (s ∪ t) = cnt s + cnt t := by
  simp [cnt, card_union_of_disjoint h]
theorem wt_union (h : Disjoint s t) : wt (s ∪ t) = wt s + wt t := sum_union h
theorem lower_const (h : ∀ x ∈ s, L ≤ x) : cnt s * L ≤ wt s := by
  simpa [wt, cnt] using (card_nsmul_le_sum s (fun i => i) L h)
theorem upper_const (h : ∀ x ∈ s, x ≤ R) : wt s ≤ cnt s * R := by
  simpa [wt, cnt] using (sum_le_card_nsmul s (fun i => i) R h)
theorem wt_Icc (h : L ≤ R + 1) : 2 * wt (Icc L R) = (R + 1 - L) * (L + R) := by
  have eq : (Icc L R).image (fun i => L+R-i) = Icc L R := by
    ext i
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; omega
    · intro hi
      exact ⟨L+R-i, by omega, by omega⟩
  have inj : Set.InjOn (fun i : ℤ => L+R-i) ↑(Icc L R) := by
    intro x _ y _ e
    dsimp at e
    omega
  have g := sum_image (f := fun x => x) inj
  rw [eq, sum_sub_distrib, sum_const, nsmul_eq_mul, Int.card_Icc_of_le _ _ h] at g
  unfold wt
  linarith

/-- For equally large sets, compare only the elements outside their intersection. -/
theorem compare_wt (hc : cnt s = cnt t) (d : ℤ)
    (hs : ∀ x ∈ s, x ∉ t → x ≤ d) (ht : ∀ x ∈ t, x ∉ s → d ≤ x) :
    wt s ≤ wt t := by
  have h1 : s ∩ t ⊆ s := inter_subset_left
  have h2 : s ∩ t ⊆ t := inter_subset_right
  have a : wt (s \ (s ∩ t)) ≤ cnt (s \ (s ∩ t)) * d := by
    apply upper_const
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact hs _ hx fun g => hn (mem_inter.mpr ⟨hx,g⟩)
  have b : cnt (t \ (s ∩ t)) * d ≤ wt (t \ (s ∩ t)) := by
    apply lower_const
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact ht _ hx fun g => hn (mem_inter.mpr ⟨g,hx⟩)
  rw [cnt_sub h1, wt_sub h1, hc] at a
  rw [cnt_sub h2, wt_sub h2] at b
  omega

theorem min_sum (hc : cnt s = m) (g : ∀ x ∈ s, L ≤ x) :
    2 * m * L + m * (m-1) ≤ 2 * wt s := by
  have hm := cnt_nonneg s
  have h : L ≤ L+m-1+1 := by omega
  have eq : cnt (Icc L (L+m-1)) = cnt s := by rw [cnt_Icc h]; omega
  have p := compare_wt eq (L+m-1) (fun _ hx _ => (mem_Icc.mp hx).2)
    (fun x hx hn => by
      have := g x hx
      simp only [mem_Icc] at hn
      omega)
  linarith [wt_Icc h]

theorem max_sum (hc : cnt s = m) (g : ∀ x ∈ s, x ≤ R) :
    2 * wt s ≤ 2 * m * R - m * (m-1) := by
  have hm := cnt_nonneg s
  have h : R-m+1 ≤ R+1 := by omega
  have eq : cnt s = cnt (Icc (R-m+1) R) := by rw [cnt_Icc h]; omega
  have p := compare_wt eq (R-m+1) (fun x hx hn => by
      have := g x hx
      simp only [mem_Icc] at hn
      omega) (fun _ hx _ => (mem_Icc.mp hx).1)
  linarith [wt_Icc h]

/-- Take the m least elements. -/
theorem bottom (s : Bag) (hm : 0 ≤ m) (hs : m ≤ cnt s) :
    ∃ t : Bag, t ⊆ s ∧ cnt t = m ∧ ∀ x ∈ t, ∀ y ∈ s, y ∉ t → x < y := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : m = cnt s
    · exact ⟨s, Subset.rfl, h.symm, fun _ _ _ hy hn => (hn hy).elim⟩
    have hp : 0 < cnt s := by omega
    let z := s.max' (cnt_pos hp)
    have hz : z ∈ s := max'_mem _ _
    obtain ⟨t,ht,he,hl⟩ := ih (s.erase z) (erase_ssubset hz) (by rw [cnt_erase hz]; omega)
    refine ⟨t, fun _ hx => (mem_erase.mp (ht hx)).2, he, ?_⟩
    intro x hx y hy hn
    by_cases ey : y = z
    · subst y
      obtain ⟨hne,g⟩ := mem_erase.mp (ht hx)
      exact lt_of_le_of_ne (le_max' s x g) hne
    · exact hl x hx y (mem_erase.mpr ⟨ey,hy⟩) hn

end WeakSchur
