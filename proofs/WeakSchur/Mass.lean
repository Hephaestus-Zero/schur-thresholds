import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import WeakSchur.Colour
import WeakSchur.Numbers

/-! Repetitions are positive integer multiplicities on a finite support.
The forcing argument will need just two distinguished positions. -/
namespace WeakSchur.Repeat
open Finset

def total (s : Bag) (f : ℤ → ℤ) := ∑ x ∈ s, f x * x

/-- At least m distinct inputs. When strict = true there are exactly m. -/
def Solution (m k n : ℤ) (strict : Bool) (c : Colouring) : Prop :=
  ∃ (s : Finset ℤ) (f : ℤ → ℤ), m ≤ cnt s ∧ (strict = true → cnt s = m) ∧
    (∑ i ∈ s, f i) = k ∧ total s f ≤ n ∧
    ∀ i ∈ s, 1 ≤ i ∧ 1 ≤ f i ∧ i < total s f ∧ c i = c (total s f)

def Threshold (m k n : ℤ) (strict : Bool) : Prop :=
  (∀ c, Solution m k n strict c) ∧
  ∃ c, ∀ n' : ℤ, n' < n → ¬Solution m k n' strict c

def Avoiding (c : Colouring) (m r n : ℤ) :=
  ∀ (d : Bool) (s : Bag), cnt s = m → Solid c d s →
    ∀ x ∈ s, ∀ y ∈ s, wt s + x + (r-1)*y ≤ n → c (wt s + x + (r-1)*y) ≠ d

variable {m r n x y z : ℤ} {s : Bag} {c : Colouring} {d : Bool}

theorem avoiding_of_no_solution (hm : 3 ≤ m) (hr : 1 ≤ r) (strict : Bool)
    (h : ¬Solution m (m+r) n strict c) : Avoiding c m r n := by
  intro d s cs col x hx y hy le eq
  let f (a : ℤ) := 1 + (if x = a then 1 else 0) + (if y = a then r-1 else 0)
  have sf : ∑ a ∈ s, f a = m+r := by
    unfold cnt at cs
    simp [f,sum_add_distrib,sum_ite_eq,hx,hy,cs]
  have tf : total s f = wt s + x + (r-1)*y := by
    simp [total,f,add_mul,sum_add_distrib,ite_mul,sum_ite_eq,hx,hy,wt]
  apply h
  refine ⟨s,f,cs.ge,fun _ => cs,sf,tf.le.trans le,?_⟩
  intro i hi
  have p := (col _ hx).1
  have g := mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ y by have := (col _ hy).1; omega)
  have sm := (col.sub (erase_subset i s)).pos
  rw [cnt_erase hi,wt_erase hi] at sm
  rw [tf,eq]
  refine ⟨(col i hi).1,?_,by omega,(col i hi).2⟩
  unfold f
  split_ifs <;> omega

theorem Avoiding.force (av : Avoiding c m r n) (cs : cnt s = m) (col : Solid c d s)
    (hx : x ∈ s) (hy : y ∈ s) (fit : wt s+x+(r-1)*y ≤ n) :
    c (wt s+x+(r-1)*y) = !d :=
  other_colour (av d s cs col x hx y hy fit)

theorem Avoiding.one (av : Avoiding c m r n) (cs : cnt s = m) (col : Solid c d s)
    (hx : x ∈ s) (fit : wt s+r*x ≤ n) : c (wt s+r*x) = !d := by
  rw [show wt s+r*x = wt s+x+(r-1)*x by ring] at fit ⊢
  exact av.force cs col hx hx fit

theorem Avoiding.shiftTwo (av : Avoiding c m r n) (cs : cnt s = m-1)
    (col : Solid c d s) (hx : x ∈ s) (hy : y ∈ s)
    (pz : 1 ≤ z) (nz : z ∉ s) (ez : c z = d)
    (fit : z+(wt s+x+(r-1)*y) ≤ n) :
    c (z+(wt s+x+(r-1)*y)) = !d := by
  rw [show z+(wt s+x+(r-1)*y) = wt (insert z s)+x+(r-1)*y by rw [wt_insert nz]; ring] at fit ⊢
  exact av.force (by rw [cnt_insert nz]; omega) (col.insert pz ez)
    (mem_insert_of_mem hx) (mem_insert_of_mem hy) fit

theorem Avoiding.shift (av : Avoiding c m r n) (cs : cnt s = m-1)
    (col : Solid c d s) (hx : x ∈ s)
    (pz : 1 ≤ z) (nz : z ∉ s) (ez : c z = d)
    (fit : z+(wt s+r*x) ≤ n) : c (z+(wt s+r*x)) = !d := by
  rw [show wt s+r*x = wt s+x+(r-1)*x by ring] at fit ⊢
  exact av.shiftTwo cs col hx hx pz nz ez fit

end WeakSchur.Repeat
