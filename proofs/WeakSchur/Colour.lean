import WeakSchur.Basic

/-! The colour classes, the first m positions of a colour, and the shift rule. -/
open Finset
namespace WeakSchur

abbrev Colouring := ℤ → Bool
def Solid (c : Colouring) (d : Bool) (s : Bag) : Prop := ∀ x ∈ s, 1 ≤ x ∧ c x = d

/-- All summands are positive and distinct. When their sum is at most N,
every summand is automatically at most N too. -/
def Avoid (c : Colouring) (k N : ℤ) : Prop :=
  ∀ (d : Bool) (s : Bag), cnt s = k → Solid c d s → wt s ≤ N → c (wt s) ≠ d

def stock (c : Colouring) (d : Bool) (L R : ℤ) : Bag :=
  (Icc L R).filter (fun x => c x = d)
abbrev row (c : Colouring) (d : Bool) (R : ℤ) := stock c d 1 R

variable {c : Colouring} {d : Bool} {s t : Bag} {x k N L R m : ℤ}

theorem mem_stock : x ∈ stock c d L R ↔ (L ≤ x ∧ x ≤ R) ∧ c x = d := by
  simp [stock]

theorem stock_range (c : Colouring) (d : Bool) (L R : ℤ) :
    Within (stock c d L R) L R := fun _ hx => (mem_stock.mp hx).1

theorem mem_row : x ∈ row c d R ↔ 1 ≤ x ∧ x ≤ R ∧ c x = d := by
  simp [row, mem_stock,and_assoc]

theorem row_solid (c : Colouring) (d : Bool) (R : ℤ) : Solid c d (row c d R) :=
  fun _ hx => ⟨(mem_row.mp hx).1,(mem_row.mp hx).2.2⟩

theorem row_mono (c : Colouring) (d : Bool) {R S : ℤ} (h : R ≤ S) :
    row c d R ⊆ row c d S := by
  intro x hx
  obtain ⟨a,b,e⟩ := mem_row.mp hx
  exact mem_row.mpr ⟨a, le_trans b h,e⟩

theorem other_colour {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem colour_ne (a : Bool) : (!a) ≠ a := by cases a <;> decide

theorem cnt_colours (c : Colouring) (d : Bool) (h : L ≤ R+1) :
    cnt (stock c d L R) + cnt (stock c (!d) L R) = R-L+1 := by
  have both : stock c d L R ∪ stock c (!d) L R = Icc L R := by
    ext x
    simp only [mem_union,mem_stock,mem_Icc]
    cases c x <;> cases d <;> simp
  have dis : Disjoint (stock c d L R) (stock c (!d) L R) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact colour_ne d ((mem_stock.mp hy).2.symm.trans (mem_stock.mp hx).2)
  rw [← cnt_union dis,both,cnt_Icc h]; omega

theorem cnt_rows (c : Colouring) (d : Bool) (h : 0 ≤ R) :
    cnt (row c d R) + cnt (row c (!d) R) = R := by
  simpa [row] using cnt_colours c d (L := 1) (R := R) (by omega)

theorem cut_row (c : Colouring) (d : Bool) (h : 0 ≤ L) (R : ℤ) :
    row c d R \ row c d L = stock c d (L+1) R := by
  ext x
  simp only [mem_sdiff,mem_stock]
  by_cases hx : c x = d <;> simp [hx]; omega

theorem first_row (c : Colouring) (d : Bool) {N : ℤ} (hm : 0 < m)
    (hn : m ≤ cnt (row c d N)) :
    ∃ b : ℤ, b ∈ row c d N ∧ cnt (row c d b) = m := by
  obtain ⟨t,ht,ct,ord⟩ := bottom _ (le_of_lt hm) hn
  let b := t.max' (cnt_pos (show 0 < cnt t by omega))
  have hb : b ∈ t := max'_mem _ _
  refine ⟨b, ht hb, ?_⟩
  have eq : row c d b = t := by
    ext x
    constructor
    · intro hx
      have hb' := (mem_row.mp (ht hb)).2.1
      by_contra n
      have := ord b hb x (row_mono _ _ hb' hx) n
      have := (mem_row.mp hx).2.1
      omega
    · intro hx
      obtain ⟨f,_,e⟩ := mem_row.mp (ht hx)
      exact mem_row.mpr ⟨f, le_max' t _ hx,e⟩
  rw [eq,ct]

theorem row_shorter (c : Colouring) (d : Bool) (x : ℤ) :
    (row c d x).erase x = row c d (x-1) := by
  ext i
  simp only [mem_erase,mem_row]
  by_cases e : c i = d <;> simp [e]; omega

theorem first_lightest (ct : cnt (row c d R) = cnt t) (g : Solid c d t) :
    wt (row c d R) ≤ wt t := by
  apply compare_wt ct R (fun _ hx _ => (mem_row.mp hx).2.1)
  intro x hx hn
  obtain ⟨a,e⟩ := g x hx
  by_contra! h
  exact hn (mem_row.mpr ⟨a,by omega,e⟩)

theorem Solid.sub (h : Solid c d s) (g : t ⊆ s) : Solid c d t :=
  fun _ hx => h _ (g hx)

theorem Solid.insert (h : Solid c d s) (a : 1 ≤ x) (e : c x = d) :
    Solid c d (insert x s) := by
  intro y hy
  rcases mem_insert.mp hy with rfl | g
  · exact ⟨a,e⟩
  · exact h _ g

theorem Solid.pos (h : Solid c d s) : cnt s ≤ wt s := by
  simpa using lower_const (s := s) (L := 1) (fun _ hx => (h _ hx).1)

theorem Avoid.shift (avoid : Avoid c k N) (cs : cnt s = k-1)
    (col : Solid c d s) (hx : 1 ≤ x) (nx : x ∉ s) (ex : c x = d)
    (h : x + wt s ≤ N) : c (x+wt s) = !d := by
  have hh := avoid d (insert x s) (by rw [cnt_insert nx]; omega)
    (col.insert hx ex) (by rw [wt_insert nx]; exact h)
  rw [wt_insert nx] at hh
  exact other_colour hh

theorem Avoid.forced (avoid : Avoid c k N) (cs : cnt s = k) (col : Solid c d s)
    (h : wt s ≤ N) : c (wt s) = !d := other_colour (avoid d s cs col h)

end WeakSchur
