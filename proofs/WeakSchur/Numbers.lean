import WeakSchur.Basic

/-! The two candidate thresholds and the endpoint arithmetic. -/
namespace WeakSchur

def K (k : ℤ) := k*(k-1)/2
def U (k t : ℤ) := K k + k + k*t
def F (k t : ℤ) := k*(2*k-1) + (k-1-t)*(K k+(k-1)*t)
def E (k : ℤ) := (k^3 + 4*k^2 - 5*k + 2) / 2
def peak (k : ℤ) := (k-1)/4
def answer (k : ℤ) := max (E k) (F k (peak k))

variable {k t : ℤ}

theorem twoK (k : ℤ) : 2*K k = k*(k-1) := by
  have : ∃ b : ℤ, k*(k-1) = 2*b := by
    rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with h|h
    · exact ⟨(k/2)*(k-1), by linarith only [congrArg (· * (k-1)) h]⟩
    · exact ⟨k*(k/2), by linarith only [congrArg (k * ·) h]⟩
  unfold K
  omega

theorem twoE (k : ℤ) : 2*E k = k^3+4*k^2-5*k+2 := by
  have : k^3+4*k^2-5*k+2 = 2*(k*K k + 5*K k + 1) := by
    linarith only [twoK k, congrArg (k * ·) (twoK k)]
  unfold E
  omega

theorem F_sum (k t : ℤ) : 2*F k t =
    t*(t+1) + 2*(k-t)*U k t + (k-t)*(k-t-1) := by
  unfold F U
  linarith only [twoK k]

theorem E_eq (k : ℤ) : E k = F k 1 + K k + k - 1 := by
  unfold F
  linarith only [twoE k, twoK k, congrArg (k * ·) (twoK k)]

theorem F_max (hk : 5 ≤ k) (t : ℤ) : F k t ≤ F k (peak k) := by
  let m := peak k
  have h0 : k-4 ≤ 4*m ∧ 4*m ≤ k-1 := by unfold m peak; omega
  have e : 2*(F k m - F k t) =
      (k-1)*((m-t)*(k-2-2*(m+t))) := by
    unfold F
    linarith only [congrArg (m * ·) (twoK k), congrArg (t * ·) (twoK k)]
  have h : 0 ≤ (m-t)*(k-2-2*(m+t)) := by
    rcases lt_trichotomy t m with g|g|g
    · exact mul_nonneg (by omega) (by omega)
    · simp [g]
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have := mul_nonneg (show 0 ≤ k-1 by omega) h
  change F k t ≤ F k m
  omega

theorem F_le (hk : 5 ≤ k) (t : ℤ) : F k t ≤ answer k :=
  le_trans (F_max hk t) (le_max_right _ _)
theorem E_le (k : ℤ) : E k ≤ answer k := le_max_left _ _

theorem K_big (hk : 5 ≤ k) : 2*k-1 < K k := by
  linarith only [twoK k, hk, mul_nonneg (show 0 ≤ k-5 by omega) (show 0 ≤ k by omega)]

theorem room (hk : 5 ≤ k) : 4*k^2-k ≤ answer k-1 := by
  have a : 0 ≤ (k-5)*k^2 := mul_nonneg (by omega) (sq_nonneg _)
  linarith only [a, twoE k, E_le k, hk,sq_nonneg (k-2)]

theorem translate_room (hk : 5 ≤ k) {a : ℤ} (hu : t ≤ k-1)
    (ha : a ≤ K k+(k-1)*t) : a+2*k-1 ≤ answer k - 1 := by
  linarith only [twoK k, ha, room hk, hk, sq_nonneg (k-1),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ k-1 by omega)]

theorem translated_bound (hk : 5 ≤ k) {T a : ℤ} (ht : t ≤ k-1)
    (ha : a ≤ K k+(k-1)*t) (h : T ≤ k*(2*k-1)+(k-1-t)*a) : T ≤ answer k := by
  apply le_trans _ (F_le hk t)
  unfold F
  exact le_trans h (add_le_add_right (mul_le_mul_of_nonneg_left ha (by omega)) _)

/-- When a second translation overflows, there are at least two early blues. -/
theorem two_early (hk : 5 ≤ k) {T a : ℤ} (ht : 0 ≤ t)
    (ha : a ≤ K k+(k-1)*t) (h : T ≤ k*(2*k-1)+(k-1-t)*a)
    (over : answer k ≤ T+a) (ne : t ≠ 1) : 2 ≤ t := by
  by_contra! g
  interval_cases t
  · have hh : a ≤ K k := by linarith only [ha]
    linarith only [over, h, E_le k, twoE k, twoK k, K_big hk, hk, sq_nonneg (k-2),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ k by omega),
      congrArg (k * ·) (twoK k)]
  · exact (ne rfl).elim

/-- Arithmetic in the second case of the proof, in units of twice a target. -/
theorem large_endpoints (hk : 5 ≤ k) {T a b : ℤ} (ht : 2 ≤ t) (ht' : t ≤ k-1)
    (ha : a ≤ K k+(k-1)*t) (over : answer k ≤ T+a)
    (bound : 2*T ≤ 2*t*(2*k-1)-t*(t-1)+2*(k-t)*b-(k-t)*(k-t-1)) :
    k + 4*(k-1-t) ≤ (b-1)-2*k+1 ∧
    2*k*(2*k) + k*(k-1) + 2*k*(k-1-t) ≤ 2*T ∧
    2*T ≤ 2*k*(b-1) - k*(k-1) - 2*k*(k-1-t) := by
  have H : k^2+4*k < 2*b := by
    by_contra! small
    have h1 := mul_le_mul_of_nonneg_left small (show 0 ≤ k-t by omega)
    have h2 := mul_nonneg (show 0 ≤ t-2 by omega)
      (show 0 ≤ k^2-4*k+2*t+8 by nlinarith)
    have h3 := mul_pos (show 0 < k-2 by omega) (show 0 < 2*k-9 by omega)
    linarith only [bound, ha, twoK k, over, E_le k, twoE k, h1,h2,h3]
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg (k-5)]
  · have h1 := mul_nonneg (show 0 ≤ k-4 by omega) (show 0 ≤ k^2-1 by nlinarith)
    linarith only [h1,hk,ht,over,ha,twoK k,E_le k,twoE k]
  · have h1 := mul_nonneg (show 0 ≤ t-2 by omega) (show 0 ≤ 2*b-4*k+2 by nlinarith)
    linarith only [bound,H,h1,sq_nonneg t]

end WeakSchur
