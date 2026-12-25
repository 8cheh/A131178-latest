import A131178.FPS

/-!
Further formal-power-series lemmas used by the continued-fraction proof:
scalar multiplication, the indeterminate `X`, and cancellation of `X ^ k`.
-/

namespace A131178

theorem sumTo_eq_zero {f : Nat → Rat} {n : Nat}
    (h : ∀ k, k ≤ n → f k = 0) : sumTo f n = 0 := by
  rw [sumTo_congr h, sumTo_zero_fun]

theorem smul_smul (c d : Rat) (f : FPS) : smul c (smul d f) = smul (c * d) f :=
  fps_ext fun n => (Rat.mul_assoc c d (f n)).symm

theorem smul_one (f : FPS) : smul 1 f = f :=
  fps_ext fun n => Rat.one_mul (f n)

theorem smul_zero (f : FPS) : smul 0 f = zero :=
  fps_ext fun n => Rat.zero_mul (f n)

theorem smul_mul_right (c : Rat) (f g : FPS) :
    smul c (mul f g) = mul f (smul c g) := by
  rw [mul_comm, smul_mul, mul_comm]

theorem mul_smul (c : Rat) (f g : FPS) : mul (smul c f) g = smul c (mul f g) :=
  (smul_mul c f g).symm

theorem mul_smul_right (c : Rat) (f g : FPS) :
    mul f (smul c g) = smul c (mul f g) :=
  (smul_mul_right c f g).symm

theorem smul_add_left (c d : Rat) (f : FPS) :
    smul (c + d) f = add (smul c f) (smul d f) :=
  fps_ext fun n => Rat.add_mul c d (f n)

theorem const_eq_smul_one (c : Rat) : const c = smul c one := by
  apply fps_ext; intro n
  by_cases h : n = 0
  · simp [const, smul, one, h]
  · simp [const, smul, one, h]

theorem mul_const (f : FPS) (c : Rat) : mul f (const c) = smul c f := by
  rw [const_eq_smul_one, mul_smul_right, mul_one]

theorem const_mul (c : Rat) (f : FPS) : mul (const c) f = smul c f := by
  rw [mul_comm, mul_const]

theorem add_smul_self (f : FPS) : add f f = smul 2 f := by
  apply fps_ext; intro n
  change f n + f n = 2 * f n
  have h : f n + f n = (1 + 1) * f n := by
    rw [Rat.add_mul, Rat.one_mul]
  rw [h, rat_one_add_one]

theorem deriv_sq (f : FPS) : deriv (mul f f) = smul 2 (mul f (deriv f)) := by
  rw [deriv_mul, mul_comm (deriv f) f, add_smul_self]

/-- The indeterminate, with coefficient `1` in degree `1`. -/
def X : FPS := fun n => if n = 1 then 1 else 0

theorem mul_X_zero (f : FPS) : mul f X 0 = 0 := by
  change sumTo (fun k => f k * X (0 - k)) 0 = 0
  simp [sumTo, X]

theorem mul_X_succ (f : FPS) (n : Nat) : mul f X (n + 1) = f n := by
  change sumTo (fun k => f k * X (n + 1 - k)) (n + 1) = f n
  cases n with
  | zero =>
    simp [sumTo, X]
    exact Rat.add_zero _
  | succ m =>
    rw [sumTo_succ]
    have hlast : f (m + 2) * X (m + 2 - (m + 2)) = 0 := by
      simp [X]
    rw [hlast, Rat.add_zero]
    rw [sumTo_succ]
    have hprev : sumTo (fun k => f k * X (m + 2 - k)) m = 0 := by
      apply sumTo_eq_zero
      intro k hk
      have hne : m + 2 - k ≠ 1 := by omega
      simp [X, hne]
    rw [hprev, Rat.zero_add]
    have hidx : m + 2 - (m + 1) = 1 := by omega
    simp [X, hidx]

theorem X_mul_zero (f : FPS) : mul X f 0 = 0 := by
  rw [mul_comm, mul_X_zero]

theorem X_mul_succ (f : FPS) (n : Nat) : mul X f (n + 1) = f n := by
  rw [mul_comm, mul_X_succ]

theorem mul_X_coeff (f : FPS) (n : Nat) :
    mul f X n = if n = 0 then 0 else f (n - 1) := by
  cases n with
  | zero => simp [mul_X_zero]
  | succ n => simp [mul_X_succ]

theorem pow_X_zero : pow X 0 = one := rfl

theorem pow_X_succ (k : Nat) : pow X (k + 1) = mul (pow X k) X := rfl

/-- `X ^ k` is the series with a single `1` in degree `k`. -/
theorem pow_X_coeff (k n : Nat) : pow X k n = if n = k then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [pow, one]
    | succ n => simp [pow, one]
  | succ k ih =>
    rw [pow_X_succ]
    cases n with
    | zero =>
      rw [mul_X_zero]
      simp
    | succ n =>
      rw [mul_X_succ, ih]
      by_cases h : n = k
      · simp [h]
      · have : n + 1 ≠ k + 1 := by omega
        simp [h]

theorem mul_pow_X_coeff (f : FPS) (k n : Nat) :
    mul (pow X k) f n = if n < k then 0 else f (n - k) := by
  induction k generalizing n f with
  | zero =>
    simp [pow, one_mul]
  | succ k ih =>
    rw [pow_X_succ, mul_assoc, mul_comm X f]
    -- mul (pow X k) (mul f X)
    cases n with
    | zero =>
      have : 0 < k + 1 := Nat.succ_pos k
      simp [this]
      -- coefficient 0 of anything times X is 0, and the product with pow X k ...
      -- mul (pow X k) (mul f X) 0
      change sumTo (fun i => pow X k i * mul f X (0 - i)) 0 = 0
      simp [sumTo, mul_X_zero, Rat.mul_zero]
    | succ n =>
      -- mul (pow X k) (mul X f) (n+1) 
      -- Use coefficient formula via ih after shifting.
      have hshift : mul f X = fun m => if m = 0 then 0 else f (m - 1) := by
        apply fps_ext; intro m; exact mul_X_coeff f m
      -- coefficient n+1 of pow X k * (f shifted)
      change sumTo (fun i => pow X k i * mul f X (n + 1 - i)) (n + 1) =
        if n + 1 < k + 1 then 0 else f (n + 1 - (k + 1))
      have hcongr :
          sumTo (fun i => pow X k i * mul f X (n + 1 - i)) (n + 1) =
            mul (pow X k) (fun m => if m = 0 then 0 else f (m - 1)) (n + 1) := by
        apply sumTo_congr
        intro i _
        rw [mul_X_coeff]
      rw [hcongr]
      -- Now use ih at degree n+1? ih gives coefficient of pow X k * g.
      -- Let g m = if m = 0 then 0 else f (m-1)
      rw [ih (f := fun m => if m = 0 then 0 else f (m - 1)) (n := n + 1)]
      by_cases hk : n + 1 < k
      · have : n + 1 < k + 1 := Nat.lt_succ_of_lt hk
        simp [hk, this]
      · by_cases heq : n + 1 = k
        · have hlt : n + 1 < k + 1 := by omega
          have hsub : n + 1 - k = 0 := by omega
          simp [heq]
        · have hge : k < n + 1 := by omega
          have hnk : ¬ n + 1 < k := hk
          have hlt : ¬ n + 1 < k + 1 := by omega
          have hsub0 : n + 1 - k ≠ 0 := by omega
          simp [hnk, hlt, hsub0]
          congr 1
          omega

theorem mul_pow_X_cancel {f g : FPS} {k : Nat}
    (h : mul (pow X k) f = mul (pow X k) g) : f = g := by
  apply fps_ext; intro n
  have hn := congrArg (fun s : FPS => s (n + k)) h
  have hf := mul_pow_X_coeff f k (n + k)
  have hg := mul_pow_X_coeff g k (n + k)
  have hnk : ¬ n + k < k := by omega
  have hsub : n + k - k = n := by omega
  simp [hf, hg, hnk, hsub] at hn
  exact hn

end A131178
