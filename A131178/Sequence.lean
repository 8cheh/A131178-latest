import A131178.FPS

/-!
The sequence A131178, defined by the coefficient recurrence coming from the
exponential generating function `A` with `A(0) = 0` and
`A' = 1 + 2 A + A² / 2`.
-/

namespace A131178

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fact_succ]
    exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_ne_zero (n : Nat) : (fact n : Rat) ≠ 0 := by
  have h := fact_pos n
  exact_mod_cast (Nat.ne_of_gt h)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ n k, n < k → binom n k = 0
  | 0, 0, h => (Nat.lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => (Nat.not_lt_zero _ h).elim
  | n + 1, k + 1, h => by
    have hnk : n < k := Nat.lt_of_succ_lt_succ h
    rw [binom_succ_succ, binom_eq_zero_of_lt n k hnk,
      binom_eq_zero_of_lt n (k + 1) (Nat.lt_succ_of_lt hnk)]

/-- `binom n k * k! * (n-k)! = n!` for `k ≤ n`. -/
theorem binom_fact (n k : Nat) (hk : k ≤ n) :
    binom n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst this
    rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [binom_zero, fact, Nat.sub_zero]
    | succ k =>
      have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
      have hk1 : k + 1 ≤ n ∨ k = n := by omega
      rw [binom_succ_succ, Nat.succ_sub_succ]
      -- (C(n,k)+C(n,k+1)) * (k+1)! * (n-k)! = (n+1)!
      -- Use the two Pascal terms separately when k < n, and the boundary k = n.
      cases Nat.lt_or_eq_of_le hk' with
      | inl hlt =>
        have hk1' : k + 1 ≤ n := hlt
        have ih1 := ih k hk'
        have ih2 := ih (k + 1) hk1'
        -- fact (succ n - succ k) = fact (n - k)
        -- We expand factorials.
        have e1 : fact (k + 1) = (k + 1) * fact k := fact_succ k
        have e2 : fact (n - k) = (n - k) * fact (n - k - 1) := by
          have : n - k = (n - k - 1) + 1 := by omega
          rw [this, fact_succ]
          congr 1
        -- Direct verification from Pascal and the inductive values is shorter
        -- after rewriting the target factorial.
        have target : fact (n + 1) = (n + 1) * fact n := fact_succ n
        rw [target]
        -- Use ih1 and ih2 after aligning factorials.
        have hA : binom n k * fact (k + 1) * fact (n - k) =
            (k + 1) * fact n := by
          rw [e1]
          -- binom n k * ((k+1)*fact k) * fact (n-k)
          -- = (k+1) * (binom n k * fact k * fact (n-k))
          calc
            binom n k * ((k + 1) * fact k) * fact (n - k)
                = (k + 1) * (binom n k * fact k * fact (n - k)) := by
                  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = (k + 1) * fact n := by rw [ih1]
        have hB : binom n (k + 1) * fact (k + 1) * fact (n - k) =
            (n - k) * fact n := by
          -- fact (n - k) = (n-k) * fact (n - (k+1))
          have hsub : n - k = n - (k + 1) + 1 := by omega
          have ef : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            rw [hsub, fact_succ]
          rw [ef]
          calc
            binom n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1)))
                = (n - k) * (binom n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
                  simp [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (n - k) * fact n := by rw [ih2]
        -- sum the two contributions
        have hsum :
            (binom n k + binom n (k + 1)) * fact (k + 1) * fact (n - k) =
              (k + 1) * fact n + (n - k) * fact n := by
          rw [Nat.add_mul, Nat.add_mul, hA, hB]
        rw [hsum, ← Nat.add_mul]
        congr 1
        omega
      | inr heq =>
        subst heq
        have hz : binom k (k + 1) = 0 :=
          binom_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k)
        have hkk : binom (k + 1) (k + 1) = binom k k := by
          rw [binom_succ_succ, hz, Nat.add_zero]
        rw [hz, Nat.add_zero, Nat.sub_self]
        -- binom k k * (k+1)! * 0! = (k+1)!
        have ihk := ih k (Nat.le_refl k)
        rw [Nat.sub_self] at ihk
        -- ihk : binom k k * fact k * fact 0 = fact k
        have hf0 : fact 0 = 1 := rfl
        rw [hf0, Nat.mul_one] at ihk
        -- ihk : binom k k * fact k = fact k
        rw [fact_succ, hf0, Nat.mul_one]
        -- binom k k * fact k = fact k, from ihk
        calc
          binom k k * ((k + 1) * fact k)
              = (k + 1) * (binom k k * fact k) := by
                simp [Nat.mul_assoc, Nat.mul_comm]
          _ = (k + 1) * fact k := by rw [ihk]

/-- Sum `f 0 + ⋯ + f n`, calling `f` only on indices `≤ n`. -/
def sumToBound (n : Nat) (f : (k : Nat) → k ≤ n → Rat) : Rat :=
  match n with
  | 0 => f 0 (Nat.le_refl 0)
  | n + 1 =>
      sumToBound n (fun k hk => f k (Nat.le_trans hk (Nat.le_succ n))) +
        f (n + 1) (Nat.le_refl (n + 1))

theorem sumToBound_eq_sumTo (n : Nat) (f : Nat → Rat)
    (g : (k : Nat) → k ≤ n → Rat)
    (h : ∀ k (hk : k ≤ n), g k hk = f k) :
    sumToBound n g = sumTo f n := by
  induction n generalizing f with
  | zero =>
    simpa [sumToBound, sumTo] using h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp [sumToBound, sumTo]
    rw [ih (f := f) (g := fun k hk => g k (Nat.le_trans hk (Nat.le_succ n)))
      (fun k hk => h k (Nat.le_trans hk (Nat.le_succ n)))]
    rw [h (n + 1) (Nat.le_refl _)]

/-- The sequence, with `a 0 = 0`. For `n ≥ 1`, `a n` is A131178(n). -/
def a (n : Nat) : Rat :=
  match n with
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      2 * a (m + 1) +
        (1 / 2) * sumToBound (m + 1) (fun k _hk =>
          (binom (m + 1) k : Rat) * a k * a (m + 1 - k))
termination_by n
decreasing_by
  all_goals omega

theorem a_zero : a 0 = 0 := by simp [a]
theorem a_one : a 1 = 1 := by simp [a]

theorem a_succ (n : Nat) (hn : 1 ≤ n) :
    a (n + 1) =
      2 * a n + (1 / 2) * sumTo (fun k => (binom n k : Rat) * a k * a (n - k)) n := by
  cases n with
  | zero => cases hn
  | succ m =>
    simp [a]
    rw [sumToBound_eq_sumTo (m + 1)
      (fun k => (binom (m + 1) k : Rat) * a k * a (m + 1 - k))
      (fun k _ => (binom (m + 1) k : Rat) * a k * a (m + 1 - k))
      (fun _ _ => rfl)]

end A131178
