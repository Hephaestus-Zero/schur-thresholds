import WeakSchur.Exchange

/-! A large closed colour class without a full interval must alternate. -/
namespace WeakSchur
open Finset
variable {c : Colouring} {d : Bool} {k b n x y z : ℤ} {R : Bag}

theorem Closed.run {x : ℤ} (cl : Closed R b) (lo : 1 < x) (hi : x < b)
    (p : x-1 ∈ R) (q : x ∈ R) (r : x+1 ∈ R)
    (yl : 1 ≤ y) (yh : y ≤ b) : y ∈ R := by
  by_cases left : y < x-1
  · have g := cl _ p _ q _ r (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show x-1+x-(x+1) = x-1-1 by omega] at g
    exact cl.run (x := x-1) (by omega) (by omega) g p (by rwa [show x-1+1=x by omega]) yl yh
  by_cases right : x+1 < y
  · have g := cl _ r _ q _ p (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show x+1+x-(x-1) = x+1+1 by omega] at g
    exact cl.run (x := x+1) (by omega) (by omega) (by rwa [show x+1-1=x by omega]) r g yl yh
  rcases (show y = x-1 ∨ y=x ∨ y=x+1 by omega) with e|e|e <;> rwa [e]
termination_by (x-y).natAbs
decreasing_by all_goals omega

theorem Closed.separated (cl : Closed R b) (range : Within R 1 b)
    (big : 5 ≤ cnt R) (missing : ∃ y, 1 ≤ y ∧ y ≤ b ∧ y ∉ R) (hx : x ∈ R) :
    x+1 ∉ R := by
  intro e
  have small : cnt ({(1:ℤ),b,x,x+1} : Bag) ≤ 4 := by
    unfold cnt
    have t := card_insert_le (1:ℤ) ({b,x,x+1} : Bag)
    have u := card_insert_le b ({x,x+1} : Bag)
    have v := card_insert_le x ({x+1} : Bag)
    rw [card_singleton] at v
    omega
  obtain ⟨i,hi,ne⟩ : ∃ i ∈ R, i ∉ ({(1:ℤ),b,x,x+1} : Bag) := by
    by_contra! h
    have := cnt_mono (show R ⊆ ({(1:ℤ),b,x,x+1} : Bag) from h)
    omega
  simp only [mem_insert,mem_singleton] at ne
  obtain ⟨l,u⟩ := range _ hi
  have m := cl _ hi _ hx _ e (by omega) (by omega) (by omega) (by omega) (by omega)
  have p := cl _ hi _ e _ hx (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show i+x-(x+1) = i-1 by omega] at m
  rw [show i+(x+1)-x = i+1 by omega] at p
  obtain ⟨y,lo,hi',no⟩ := missing
  exact no (cl.run (by omega) (by omega) m hi p lo hi')

theorem no_short_majority (hk : 5 ≤ k) (av : Avoid c k n) (en : answer k-1 ≤ n)
    (short : b ≤ 3*k-1) (maj : k+1 ≤ cnt (row c d b))
    (minor : cnt (row c (!d) b) = k) : False := by
  let R := row c d b
  let B := row c (!d) b
  have cl := exchange hk av en short maj minor
  have missing : ∃ y, 1 ≤ y ∧ y ≤ b ∧ y ∉ R := by
    obtain ⟨y,hy⟩ := cnt_pos (show 0 < cnt B by change cnt B = k at minor; omega)
    obtain ⟨f,g,h⟩ := mem_row.mp hy
    exact ⟨y,f,g,fun he => colour_ne _ (h.symm.trans (mem_row.mp he).2.2)⟩
  have sep : ∀ x ∈ R, x+1 ∉ R := fun _ hi =>
    cl.separated (stock_range _ _ _ _) (by omega) missing hi
  let P := R.erase 1
  let Q := P.image (fun i => i-1)
  have inj : Set.InjOn (fun i : ℤ => i-1) ↑P := by
    intro i _ j _ h; dsimp at h; omega
  have pq : cnt Q = cnt P := by unfold cnt Q; rw [card_image_of_injOn inj]
  have bb : cnt B = k := minor
  have rb : k+1 ≤ cnt R := maj
  have sub : Q ⊆ B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,hr⟩ := mem_erase.mp hy
    obtain ⟨l,h,_⟩ := mem_row.mp hr
    apply mem_row.mpr
    refine ⟨by omega,by omega,other_colour ?_⟩
    intro e
    have g := sep (y-1) (mem_row.mpr ⟨by omega,by omega,e⟩)
    exact g (by rwa [show y-1+1=y by omega])
  have le := cnt_mono sub
  have one : (1:ℤ) ∈ R := by
    by_contra h
    unfold P at pq
    rw [erase_eq_of_notMem h] at pq
    omega
  have cp : cnt P = cnt R - 1 := cnt_erase one
  have equal : Q = B := eq_of_subset_of_card_le sub (by unfold cnt at *; omega)
  have both : cnt R + cnt B = b := cnt_rows c d (by have := (mem_row.mp one).2.1; omega)
  have large : 2*k+1 = b := by omega
  have step : ∀ i : ℤ, 1 ≤ i → i < b → c (i+1) = !(c i) := by
    intro i lo hi
    by_cases e : c i = d
    · rw [e]
      exact other_colour (fun g => sep i (mem_row.mpr ⟨lo,by omega,e⟩)
        (mem_row.mpr ⟨by omega,by omega,g⟩))
    have f := other_colour e
    have h : i ∈ B := mem_row.mpr ⟨lo,by omega,f⟩
    rw [← equal] at h
    obtain ⟨u,hu,eq⟩ := mem_image.mp h
    rw [f,Bool.not_not,show i+1=u by omega]
    exact (mem_row.mp (mem_erase.mp hu).2).2.2
  have step2 : ∀ i : ℤ, 0 < i → i ≤ b-2 → c (i+2) = c i := by
    intro i lo hi
    rw [show i+2=i+1+1 by omega,step (i+1) (by omega) (by omega),step i lo (by omega),Bool.not_not]
  apply end_alternate (d := d) av hk en
  · intro i l h e
    have g := even_tail (c := fun x => c (x-1)) (b := 1) (N := b-1) (δ := 2)
      (fun y lo hi => by
        rw [show y+2-1=y-1+2 by omega]
        exact step2 _ (by omega) (by omega)) (Or.inr rfl) 2
        (by omega) (by omega) (by omega) (x := i+1) (by omega) (by omega) (by omega)
    change c (i+1-1) = c 1 at g
    rw [show i+1-1=i by omega] at g
    exact g.trans (mem_row.mp one).2.2
  · intro i l h e
    have first : c 2 = !d := (step 1 le_rfl (by omega)).trans (by rw [(mem_row.mp one).2.2])
    by_cases eq : i = 2
    · rwa [eq]
    have g := even_tail (x := i-2) step2 (Or.inr rfl) 2 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have j := step2 (i-2) (by omega) (by omega)
    rw [show i-2+2=i by omega] at j
    exact j.trans (g.trans first)

theorem no_short (hk : 5 ≤ k) (av : Avoid c k n) (en : answer k-1 ≤ n)
    (hb : 2*k ≤ b) (short : b ≤ 3*k-1) (blue : cnt (row c (!d) b) = k) : False := by
  have eq := cnt_rows c d (by omega : 0 ≤ b)
  by_cases more : 2*k < b
  · exact no_short_majority hk av en short (by omega) blue
  have e : ∃ a : Bool, cnt (row c a b) = k ∧ c (b+1) = !a := by
    by_cases f : c (b+1) = d
    · exact ⟨!d,blue,by rw [f,Bool.not_not]⟩
    · exact ⟨d,by omega,other_colour f⟩
  obtain ⟨a,size,ha⟩ := e
  have stay : row c a (b+1) = row c a b := by
    ext i
    simp only [mem_row]
    constructor
    · rintro ⟨l,h,g⟩
      refine ⟨l,?_,g⟩
      by_contra! big
      exact colour_ne a (ha.symm.trans (by rwa [show b+1=i by omega]))
    · rintro ⟨l,h,g⟩; exact ⟨l,by omega,g⟩
  have num := cnt_rows c a (show 0 ≤ b+1 by omega)
  apply no_short_majority (b := b+1) (d := !a) hk av en (by omega)
  · rw [stay] at num; omega
  · rw [Bool.not_not,stay,size]

end WeakSchur
