import WeakSchur.Bridge

/-! Local rigidity on the first short interval. -/
namespace WeakSchur.Repeat
open Finset
variable {m r b n x y q : ℤ} {c : Colouring}

theorem extend_pair (hm : 3 ≤ m) (hr : 1 ≤ r) (en : base m r - 1 ≤ n)
    (av : Avoiding c m r n) (hb : b ≤ 3*m-2)
    (many : ∀ d, m ≤ cnt (row c d b))
    (hx : 1 ≤ x ∧ x ≤ b) (hq : 1 ≤ q ∧ q ≤ b) (hy : 1 ≤ y ∧ y ≤ b)
    (hxq : c x = c q) (nq : q ≠ x) (eq : y = 2*x-q) (ne : x ≤ y+1) :
    c y = c x := by
  by_contra h
  have ix : x ∈ row c (c x) b := mem_row.mpr ⟨hx.1,hx.2,rfl⟩
  have iq : q ∈ row c (c x) b := mem_row.mpr ⟨hq.1,hq.2,hxq.symm⟩
  have iy : y ∈ row c (!(c x)) b := mem_row.mpr ⟨hy.1,hy.2,other_colour h⟩
  obtain ⟨S,hS,sr,cs⟩ := choose_support
    (insert_subset iq (singleton_subset_iff.mpr ix))
    (by rw [cnt_insert (by simpa using nq : q ∉ ({x} : Bag))]; simp [cnt]; omega)
    (many _)
  obtain ⟨B,hB,br,ct⟩ := choose_support (singleton_subset_iff.mpr iy)
    (by simp [cnt]; omega) (many _)
  exact bridge hm hr en av hb cs ct ((row_solid _ _ _).sub sr) ((row_solid _ _ _).sub br)
    (within_of_subset sr (stock_range _ _ _ _)) (within_of_subset br (stock_range _ _ _ _))
    (hS (by simp)) (hS (by simp)) (hB (by simp)) nq eq ne

theorem chain {z v : ℤ} (step : ∀ i : ℤ, z ≤ i → i+2 ≤ b → c (i+2) = c i)
    (low : z ≤ v) (top : v ≤ b) (ev : v % 2 = z % 2) : c v = c z := by
  by_cases e : v = z
  · rw [e]
  have s := step (v-2) (by omega) (by omega)
  rw [show v-2+2=v by omega] at s
  exact s.trans (chain (v := v-2) step (by omega) (by omega) (by omega))
termination_by (v-z).toNat
decreasing_by omega

theorem alternating (hm : 3 ≤ m) (hr : 1 ≤ r) (en : base m r - 1 ≤ n)
    (av : Avoiding c m r n) (hb : b ≤ 3*m-2)
    (many : ∀ d, m ≤ cnt (row c d b)) :
    (∀ i : ℤ, 1 ≤ i → i ≤ b → i%2=0 → c i = c 2) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ b → i%2=1 → c i = !(c 2)) := by
  have step : ∀ i : ℤ, 1 ≤ i → i+2 ≤ b → c (i+2) = c i := by
    intro i lo hi
    by_cases h : c (i+1) = c i
    · exact (extend_pair hm hr en av hb many (by omega) (by omega) (by omega)
        h (by omega) (by omega) (by omega)).trans h
    by_cases g : c (i+1) = c (i+2)
    · have e : c i = c (i+1) := extend_pair hm hr en av hb many
        (by omega) (by omega) (by omega) g (by omega) (by omega) (by omega)
      exact (h e.symm).elim
    have e := (other_colour h).symm.trans (other_colour g)
    cases a : c i <;> cases f : c (i+2) <;> simp_all
  have even : ∀ i : ℤ, 1 ≤ i → i ≤ b → i%2=0 → c i = c 2 := by
    intro i hi le ev
    exact chain (z := 2) (fun v hv => step v (by omega)) (by omega) le (by omega)
  have odd : ∀ i : ℤ, 1 ≤ i → i ≤ b → i%2=1 → c i = c 1 :=
    fun _ hi le ev => chain step hi le ev
  have op : c 1 = !(c 2) := by
    obtain ⟨x,hx⟩ := cnt_pos (lt_of_lt_of_le (by omega : 0 < m) (many (!(c 2))))
    obtain ⟨lo,hi,e⟩ := mem_row.mp hx
    have f : x%2 ≠ 0 := fun a => colour_ne _ (e.symm.trans (even x lo hi a))
    exact (odd x lo hi (by omega)).symm.trans e
  exact ⟨even,fun i p l e => (odd i p l e).trans op⟩

end WeakSchur.Repeat
