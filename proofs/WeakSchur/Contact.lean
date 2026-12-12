import WeakSchur.Lattice

/-! Checking the finite range by two adjacent evaluations per row.
The trial index is only a hint and is checked on both sides. -/
namespace WeakSchur.Repeat

def hint (m : ℤ) : ℤ :=
  let r := max 1 ((207*m-3600)/1000+1)
  if normGap m r ≤ cutoff m then r+1 else r

def rowCheck (m : ℤ) : Bool :=
  let r := hint m
  decide (1 ≤ r ∧
    (r = 1 ∨ (0 < margin m (r-1) ∧ normGap m (r-1) ≤ cutoff m ∧
      (m < 390 ∨ normGap m (r-1) ≤ 124))) ∧
    (margin m r < 0 ∨ (m = 79 ∧ r = 13 ∧ margin m r = 0)) ∧
    cutoff m < normGap m r ∧ (m < 390 ∨ 124 < normGap m r))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem audit_rows : (List.range 925).all (fun n => rowCheck (n+3)) = true := by
  decide +kernel

theorem audited {m : ℤ} (hm : 3 ≤ m) (ml : m < 928) : rowCheck m := by
  have h := List.all_eq_true.mp audit_rows (m-3).toNat (List.mem_range.mpr (by omega))
  rwa [show ((m-3).toNat : ℤ)+3 = m by omega] at h

variable {m r : ℤ}

theorem crossing (hm : 3 ≤ m) (hr : 1 ≤ r) :
    (0 < margin m r ↔ normGap m r ≤ cutoff m) ∧
    (390 ≤ m → (0 < margin m r ↔ normGap m r ≤ 124)) ∧
    (margin m r = 0 → m = 79 ∧ r = 13) := by
  by_cases ml : m < 928
  · have h := audited hm ml
    unfold rowCheck at h
    simp only [decide_eq_true_eq] at h
    rcases lt_trichotomy r (hint m) with l | e | g
    · rcases (show r < hint m-1 ∨ r = hint m-1 by omega) with u|u
      · have := gap_inc hm hr u
        have := margin_dec hm hr u
        omega
      · subst r; omega
    · subst r; omega
    · have := gap_inc hm h.1 g
      have := margin_dec hm h.1 g
      omega
  have mlarge : 928 ≤ m := by omega
  have p : 0 < m+17 := by omega
  have c : 124 ≤ cutoff m := (Int.le_ediv_iff_mul_le p).mpr (by omega)
  have d : cutoff m < 126 := (Int.ediv_lt_iff_lt_mul p).mpr (by omega)
  by_cases low : normGap m r ≤ 126
  · have := gap_positive mlarge hr low
    rcases gap_residues m r with ⟨_,_,e⟩ | ⟨_,_,e⟩ <;> omega
  · have := gap_negative mlarge hr (by omega)
    omega

/-- For k>m the two construction families have a common maximum at one
parameter pair only. There the maximizing initial length is 22. -/
theorem unique_contact (m k : ℤ) (hm : 3 ≤ m) (hk : m < k) :
    arc m (k-m) (vertex m (k-m)) = base m (k-m) ↔ m = 79 ∧ k = 92 := by
  constructor
  · intro g
    have eq : margin m (k-m) = 0 := sub_eq_zero.mpr g
    have := (crossing hm (show 1 ≤ k-m by omega)).2.2 eq
    omega
  · rintro ⟨rfl,rfl⟩
    decide

/-- Exact location of the intersection of the two extremal families. -/
theorem joint_optimum (m k t : ℤ) (hm : 3 ≤ m) (hk : m < k) :
    (base m (k-m) = value m (k-m) ∧ arc m (k-m) t = value m (k-m)) ↔
    m = 79 ∧ k = 92 ∧ t = 22 := by
  constructor
  · rintro ⟨a,b⟩
    have best' := best hm (show 1 ≤ k-m by omega) t
    have e : arc m (k-m) (vertex m (k-m)) = base m (k-m) := by
      unfold value at a b
      omega
    obtain ⟨rfl,rfl⟩ := (unique_contact m k hm hk).mp e
    have f : delta 79 (92-79) t = 0 := sub_eq_zero.mpr (b.trans a.symm)
    have d := delta_eq 79 (92-79) t
    unfold slope at d
    refine ⟨rfl,rfl,?_⟩
    by_contra! ne
    rcases (show t ≤ 21 ∨ 23 ≤ t by omega) with l|l
    · nlinarith only [f,d,l,sq_nonneg (t-21)]
    · nlinarith only [f,d,l,sq_nonneg (t-23)]
  · rintro ⟨rfl,rfl,rfl⟩
    decide

end WeakSchur.Repeat
