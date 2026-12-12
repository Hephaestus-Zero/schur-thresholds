import WeakSchur.Numbers

/-! The bonus beyond the earlier lower bound, and all maximizing indices. -/
namespace WeakSchur

def bonus (k : ℤ) := (k-10)^2/8 - 10
def gain (k t : ℤ) := t*(k-2-2*t)-2*(k-1)

variable {k t : ℤ}

theorem diff (k t : ℤ) : 2*(F k t - E k) = (k-1)*gain k t := by
  unfold F gain
  linarith only [twoE k,twoK k,congrArg (k * ·) (twoK k),congrArg (t * ·) (twoK k)]

theorem square (k t : ℤ) :
    (k-10)^2 = 8*(gain k t+10) + (k-2-4*t)^2 := by
  unfold gain
  ring

theorem max_gain (k t : ℤ) :
    gain k t = bonus k ↔ k-4 ≤ 4*t ∧ 4*t ≤ k := by
  have p := square k t
  have g := sq_nonneg (k-2-4*t)
  unfold bonus
  constructor
  · intro h
    have l : (k-2-4*t)^2 ≤ 7 := by omega
    by_contra! f
    rcases le_total (k-2-4*t) 0 with a|a
    · have b : k-2-4*t ≤ -3 := by omega
      nlinarith
    · have b : 3 ≤ k-2-4*t := by omega
      nlinarith
  · intro h
    have q : (k-2-4*t)^2 ≤ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ k-4*t by omega) (show 0 ≤ 4*t-k+4 by omega)]
    omega

theorem highest (k : ℤ) : 2*(F k (peak k)-E k) = (k-1)*bonus k := by
  rw [diff,(max_gain k (peak k)).mpr (by unfold peak; omega)]

theorem crossover (hk : 5 ≤ k) :
    (E k = answer k ↔ k ≤ 19) ∧ (F k (peak k) = answer k ↔ 19 ≤ k) := by
  have e := highest k
  have pos : 0 < k-1 := by omega
  unfold answer
  rcases lt_trichotomy k 19 with a|a|a
  · have small : bonus k < 0 := by
      have h : (k-10)^2 ≤ 64 := by
        nlinarith [mul_nonneg (show 0 ≤ 18-k by omega) (show 0 ≤ k-2 by omega)]
      unfold bonus; omega
    have := mul_neg_of_pos_of_neg pos small
    omega
  · subst k; decide
  · have big : 0 < bonus k := by
      have h : 100 ≤ (k-10)^2 := by nlinarith [show 20 ≤ k by omega]
      unfold bonus; omega
    have := mul_pos pos big
    omega

theorem maximizers (hk : 5 ≤ k) :
    F k t = answer k ↔ 19 ≤ k ∧ k-4 ≤ 4*t ∧ 4*t ≤ k := by
  have h : F k t = F k (peak k) ↔ gain k t = bonus k := by
    have e := highest k
    have f := diff k t
    constructor
    · intro eq
      apply mul_left_cancel₀ (show k-1 ≠ 0 by omega)
      omega
    · intro eq
      rw [eq] at f
      omega
  rw [← (crossover hk).2,← max_gain,← h]
  have := F_max hk t
  have := F_le hk (peak k)
  omega

theorem neat_formula (hk : 5 ≤ k) : answer k =
    1 + (k-1)*(k*(k+5)+max 0 ((k-10)^2/8-10))/2 := by
  have h : 2*(answer k-1) = (k-1)*(k*(k+5)+max 0 (bonus k)) := by
    have e := highest k
    by_cases p : 0 ≤ bonus k
    · rw [max_eq_right p]
      have := mul_nonneg (show 0 ≤ k-1 by omega) p
      have ae : answer k = F k (peak k) := by unfold answer; omega
      rw [ae]
      linarith only [e,twoE k]
    · rw [max_eq_left (le_of_not_ge p)]
      have := mul_neg_of_pos_of_neg (show 0 < k-1 by omega) (lt_of_not_ge p)
      have ae : answer k = E k := by unfold answer; omega
      rw [ae]
      linarith only [twoE k]
  unfold bonus at h
  omega

end WeakSchur
