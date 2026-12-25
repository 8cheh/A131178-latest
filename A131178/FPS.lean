import A131178.Rat

/-
  Formal power series over `Rat`, without Mathlib.
  A series is its coefficient function `Nat → Rat`.
-/

namespace A131178

abbrev FPS := Nat → Rat

/-- `sumTo f n = f 0 + ⋯ + f n`. -/
def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => f 0
  | n + 1 => sumTo f n + f (n + 1)

theorem sumTo_succ (f : Nat → Rat) (n : Nat) :
    sumTo f (n + 1) = sumTo f n + f (n + 1) := rfl

theorem sumTo_congr {f g : Nat → Rat} {n : Nat}
    (h : ∀ k, k ≤ n → f k = g k) : sumTo f n = sumTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun k hk => h k (Nat.le_trans hk (Nat.le_succ n))),
      h (n + 1) (Nat.le_refl _)]

theorem sumTo_add (f g : Nat → Rat) (n : Nat) :
    sumTo (fun k => f k + g k) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]
    simp [Rat.add_assoc, Rat.add_left_comm]

theorem sumTo_mul_left (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumTo (fun k => c * f k) n = c * sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih, Rat.mul_add]

theorem sumTo_mul_right (f : Nat → Rat) (c : Rat) (n : Nat) :
    sumTo (fun k => f k * c) n = sumTo f n * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih, Rat.add_mul]

theorem sumTo_neg (f : Nat → Rat) (n : Nat) :
    sumTo (fun k => -f k) n = -sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih, Rat.neg_add]

theorem sumTo_zero_fun (n : Nat) : sumTo (fun _ => (0 : Rat)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, ih, Rat.zero_add]

theorem sumTo_shift (f : Nat → Rat) (n : Nat) :
    sumTo f (n + 1) = f 0 + sumTo (fun k => f (k + 1)) n := by
  induction n with
  | zero =>
    change sumTo f 0 + f 1 = f 0 + sumTo (fun k => f (k + 1)) 0
    change f 0 + f 1 = f 0 + f 1
    rfl
  | succ n ih =>
    change sumTo f (n + 1) + f (n + 2) =
      f 0 + (sumTo (fun k => f (k + 1)) n + f (n + 1 + 1))
    rw [ih]
    simp [Rat.add_assoc]

theorem sumTo_reverse (f : Nat → Rat) (n : Nat) :
    sumTo (fun k => f (n - k)) n = sumTo f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ]
    have hlast : n + 1 - (n + 1) = 0 := Nat.sub_self _
    rw [hlast]
    have hmid : sumTo (fun k => f (n + 1 - k)) n = sumTo (fun k => f (k + 1)) n := by
      have hpt : ∀ k, k ≤ n → f (n + 1 - k) = (fun j => f (j + 1)) (n - k) := by
        intro k hk
        have : n + 1 - k = (n - k) + 1 := by omega
        simp [this]
      rw [sumTo_congr hpt]
      exact ih (fun j => f (j + 1))
    rw [hmid, Rat.add_comm, ← sumTo_shift]

/-- Swap a triangular double sum. -/
theorem sumTo_sumTo_swap (F : Nat → Nat → Rat) (n : Nat) :
    sumTo (fun i => sumTo (fun j => F i j) i) n =
      sumTo (fun j => sumTo (fun i => F (j + i) j) (n - j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ]
    rw [ih]
    -- right-hand side at n+1
    rw [sumTo_succ (f := fun j => sumTo (fun i => F (j + i) j) (n + 1 - j))]
    -- last term j = n+1: the inner sum runs only to i = 0
    have hlast :
        sumTo (fun i => F (n + 1 + i) (n + 1)) (n + 1 - (n + 1)) = F (n + 1) (n + 1) := by
      simp [Nat.sub_self, sumTo]
    rw [hlast]
    -- remaining sum for j ≤ n: the inner range grows by 1
    have hinner : ∀ j, j ≤ n →
        sumTo (fun i => F (j + i) j) (n + 1 - j) =
          sumTo (fun i => F (j + i) j) (n - j) + F (n + 1) j := by
      intro j hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, sumTo_succ]
      have hj : j + ((n - j) + 1) = n + 1 := by omega
      rw [hj]
    rw [sumTo_congr (n := n) (fun j hj => hinner j hj)]
    rw [sumTo_add]
    -- the new column is sum_{j=0}^n F (n+1) j, plus the corner F (n+1) (n+1)
    have hcol :
        sumTo (fun j => F (n + 1) j) n + F (n + 1) (n + 1) =
          sumTo (fun j => F (n + 1) j) (n + 1) := by
      rw [sumTo_succ]
    rw [← hcol]
    exact (Rat.add_assoc _ _ _).symm

def zero : FPS := fun _ => 0
def one : FPS := fun n => if n = 0 then 1 else 0
def const (c : Rat) : FPS := fun n => if n = 0 then c else 0

def add (f g : FPS) : FPS := fun n => f n + g n
def neg (f : FPS) : FPS := fun n => -f n
def sub (f g : FPS) : FPS := add f (neg g)
def smul (c : Rat) (f : FPS) : FPS := fun n => c * f n
def mul (f g : FPS) : FPS := fun n => sumTo (fun k => f k * g (n - k)) n

theorem fps_ext {f g : FPS} (h : ∀ n, f n = g n) : f = g := funext h

theorem add_comm (f g : FPS) : add f g = add g f :=
  fps_ext fun n => Rat.add_comm (f n) (g n)

theorem add_assoc (f g h : FPS) : add (add f g) h = add f (add g h) :=
  fps_ext fun n => Rat.add_assoc (f n) (g n) (h n)

theorem add_zero (f : FPS) : add f zero = f :=
  fps_ext fun n => Rat.add_zero (f n)

theorem zero_add (f : FPS) : add zero f = f :=
  fps_ext fun n => Rat.zero_add (f n)

theorem add_left_comm (f g h : FPS) : add f (add g h) = add g (add f h) := by
  rw [← add_assoc, add_comm f g, add_assoc]

theorem neg_add_cancel (f : FPS) : add (neg f) f = zero :=
  fps_ext fun n => Rat.neg_add_cancel (f n)

theorem add_neg_cancel (f : FPS) : add f (neg f) = zero :=
  fps_ext fun n => Rat.add_neg_cancel (f n)

theorem smul_add (c : Rat) (f g : FPS) : smul c (add f g) = add (smul c f) (smul c g) :=
  fps_ext fun n => Rat.mul_add c (f n) (g n)

theorem smul_mul (c : Rat) (f g : FPS) : smul c (mul f g) = mul (smul c f) g := by
  apply fps_ext; intro n
  change c * sumTo (fun k => f k * g (n - k)) n =
    sumTo (fun k => (c * f k) * g (n - k)) n
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro k _
  exact (Rat.mul_assoc c (f k) (g (n - k))).symm

theorem mul_comm (f g : FPS) : mul f g = mul g f := by
  apply fps_ext; intro n
  change sumTo (fun k => f k * g (n - k)) n = sumTo (fun k => g k * f (n - k)) n
  rw [← sumTo_reverse (fun k => f k * g (n - k)) n]
  apply sumTo_congr
  intro k hk
  have hnk : n - (n - k) = k := Nat.sub_sub_self hk
  simp [hnk, Rat.mul_comm]

theorem mul_add (f g h : FPS) : mul f (add g h) = add (mul f g) (mul f h) := by
  apply fps_ext; intro n
  change sumTo (fun k => f k * (g (n - k) + h (n - k))) n =
    sumTo (fun k => f k * g (n - k)) n + sumTo (fun k => f k * h (n - k)) n
  rw [← sumTo_add]
  apply sumTo_congr
  intro k _
  exact Rat.mul_add (f k) (g (n - k)) (h (n - k))

theorem add_mul (f g h : FPS) : mul (add f g) h = add (mul f h) (mul g h) := by
  rw [mul_comm, mul_add, mul_comm h f, mul_comm h g]

theorem mul_zero (f : FPS) : mul f zero = zero := by
  apply fps_ext; intro n
  change sumTo (fun k => f k * (0 : Rat)) n = 0
  have : (fun k => f k * (0 : Rat)) = fun _ => (0 : Rat) := by
    funext k; exact Rat.mul_zero (f k)
  rw [this, sumTo_zero_fun]

theorem zero_mul (f : FPS) : mul zero f = zero := by
  rw [mul_comm, mul_zero]

theorem mul_one (f : FPS) : mul f one = f := by
  apply fps_ext; intro n
  change sumTo (fun k => f k * one (n - k)) n = f n
  -- only the term k = n survives
  induction n with
  | zero =>
    simp [sumTo, one]
  | succ n ih =>
    rw [sumTo_succ]
    have hprev : sumTo (fun k => f k * one (n + 1 - k)) n = 0 := by
      have : ∀ k, k ≤ n → f k * one (n + 1 - k) = 0 := by
        intro k hk
        have : n + 1 - k ≠ 0 := by omega
        simp [one, this]
      rw [sumTo_congr this, sumTo_zero_fun]
    rw [hprev, Rat.zero_add]
    have : n + 1 - (n + 1) = 0 := Nat.sub_self _
    simp [one, this]

theorem one_mul (f : FPS) : mul one f = f := by
  rw [mul_comm, mul_one]

theorem mul_assoc (f g h : FPS) : mul (mul f g) h = mul f (mul g h) := by
  apply fps_ext; intro n
  -- left: sum_i (sum_{j≤i} f j * g (i-j)) * h (n-i)
  change sumTo (fun i => (sumTo (fun j => f j * g (i - j)) i) * h (n - i)) n =
    sumTo (fun j => f j * sumTo (fun k => g k * h (n - j - k)) (n - j)) n
  -- pull h inside
  have hL :
      sumTo (fun i => (sumTo (fun j => f j * g (i - j)) i) * h (n - i)) n =
        sumTo (fun i => sumTo (fun j => f j * g (i - j) * h (n - i)) i) n := by
    apply sumTo_congr; intro i _
    rw [← sumTo_mul_right]
  rw [hL]
  -- swap
  rw [sumTo_sumTo_swap (fun i j => f j * g (i - j) * h (n - i)) n]
  -- now sum_j sum_i f j * g (j+i-j) * h (n - (j+i))
  apply sumTo_congr; intro j hj
  -- inner sum
  have hinner :
      sumTo (fun i => f j * g (j + i - j) * h (n - (j + i))) (n - j) =
        f j * sumTo (fun i => g i * h (n - j - i)) (n - j) := by
    rw [← sumTo_mul_left]
    apply sumTo_congr; intro i hi
    have h1 : j + i - j = i := by omega
    have h2 : n - (j + i) = n - j - i := by omega
    simp [h1, h2, Rat.mul_assoc]
  exact hinner

theorem mul_neg (f g : FPS) : mul f (neg g) = neg (mul f g) := by
  apply fps_ext; intro n
  change sumTo (fun k => f k * (-g (n - k))) n = -sumTo (fun k => f k * g (n - k)) n
  have : (fun k => f k * (-g (n - k))) = fun k => -(f k * g (n - k)) := by
    funext k; exact Rat.mul_neg (f k) (g (n - k))
  rw [this, sumTo_neg]

theorem neg_mul (f g : FPS) : mul (neg f) g = neg (mul f g) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (f g h : FPS) : mul f (sub g h) = sub (mul f g) (mul f h) := by
  simp [sub, mul_add, mul_neg]

theorem sub_mul (f g h : FPS) : mul (sub f g) h = sub (mul f h) (mul g h) := by
  simp [sub, add_mul, neg_mul]

/-! ### Powers, derivative, inverse -/

def pow (f : FPS) : Nat → FPS
  | 0 => one
  | n + 1 => mul (pow f n) f

theorem pow_zero (f : FPS) : pow f 0 = one := rfl
theorem pow_succ (f : FPS) (n : Nat) : pow f (n + 1) = mul (pow f n) f := rfl

theorem pow_one (f : FPS) : pow f 1 = f := by
  rw [pow_succ, pow_zero, one_mul]

def deriv (f : FPS) : FPS := fun n => ((n + 1 : Nat) : Rat) * f (n + 1)

theorem deriv_add (f g : FPS) : deriv (add f g) = add (deriv f) (deriv g) := by
  apply fps_ext; intro n
  simp [deriv, add, Rat.mul_add]

theorem deriv_smul (c : Rat) (f : FPS) : deriv (smul c f) = smul c (deriv f) := by
  apply fps_ext; intro n
  simp [deriv, smul, Rat.mul_assoc, Rat.mul_comm]

theorem deriv_neg (f : FPS) : deriv (neg f) = neg (deriv f) := by
  apply fps_ext; intro n
  simp [deriv, neg, Rat.mul_neg]

theorem deriv_sub (f g : FPS) : deriv (sub f g) = sub (deriv f) (deriv g) := by
  simp [sub, deriv_add, deriv_neg]

theorem deriv_const (c : Rat) : deriv (const c) = zero := by
  apply fps_ext; intro n
  simp [deriv, const, zero]

theorem deriv_one : deriv one = zero := deriv_const 1

/-- Product rule. -/
theorem deriv_mul (f g : FPS) : deriv (mul f g) = add (mul (deriv f) g) (mul f (deriv g)) := by
  apply fps_ext; intro n
  -- coefficient n of (fg)' is (n+1) * sum_{k=0}^{n+1} f k * g (n+1-k)
  change ((n + 1 : Nat) : Rat) * sumTo (fun k => f k * g (n + 1 - k)) (n + 1) =
    sumTo (fun k => deriv f k * g (n - k)) n +
      sumTo (fun k => f k * deriv g (n - k)) n
  -- Expand the left sum into k=0, the middle, and k=n+1.
  -- Use the identity (n+1) f_k g_{n+1-k} = k f_k g_{n+1-k} + (n+1-k) f_k g_{n+1-k}
  -- and reindex.
  have hsplit :
      ((n + 1 : Nat) : Rat) * sumTo (fun k => f k * g (n + 1 - k)) (n + 1) =
        sumTo (fun k => ((n + 1 : Nat) : Rat) * (f k * g (n + 1 - k))) (n + 1) := by
    rw [sumTo_mul_left]
  rw [hsplit]
  have hterm : ∀ k, k ≤ n + 1 →
      ((n + 1 : Nat) : Rat) * (f k * g (n + 1 - k)) =
        ((k : Nat) : Rat) * f k * g (n + 1 - k) +
          f k * (((n + 1 - k : Nat) : Rat) * g (n + 1 - k)) := by
    intro k hk
    have hk' : (k : Nat) + (n + 1 - k) = n + 1 := Nat.add_sub_of_le hk
    have hcast : ((n + 1 : Nat) : Rat) = ((k : Nat) : Rat) + ((n + 1 - k : Nat) : Rat) := by
      have := congrArg (fun m : Nat => (m : Rat)) hk'
      -- `exact_mod_cast` turns the Nat equality into the Rat equality
      exact_mod_cast hk'.symm
    rw [hcast, Rat.add_mul]
    have hL : ((k : Nat) : Rat) * (f k * g (n + 1 - k)) =
        ((k : Nat) : Rat) * f k * g (n + 1 - k) :=
      (Rat.mul_assoc _ _ _).symm
    have hR : ((n + 1 - k : Nat) : Rat) * (f k * g (n + 1 - k)) =
        f k * (((n + 1 - k : Nat) : Rat) * g (n + 1 - k)) := by
      calc
        ((n + 1 - k : Nat) : Rat) * (f k * g (n + 1 - k))
            = (((n + 1 - k : Nat) : Rat) * f k) * g (n + 1 - k) :=
              (Rat.mul_assoc _ _ _).symm
        _ = (f k * ((n + 1 - k : Nat) : Rat)) * g (n + 1 - k) := by
              rw [Rat.mul_comm (((n + 1 - k : Nat) : Rat)) (f k)]
        _ = f k * (((n + 1 - k : Nat) : Rat) * g (n + 1 - k)) :=
              Rat.mul_assoc _ _ _
    rw [hL, hR]
  rw [sumTo_congr hterm, sumTo_add]
  -- first sum: sum_{k=0}^{n+1} k f_k g_{n+1-k}
  -- k=0 term vanishes, and for k=j+1 this is deriv f j * g (n-j)
  have hfirst :
      sumTo (fun k => ((k : Nat) : Rat) * f k * g (n + 1 - k)) (n + 1) =
        sumTo (fun j => deriv f j * g (n - j)) n := by
    rw [sumTo_shift]
    have hz : ((0 : Nat) : Rat) * f 0 * g (n + 1 - 0) = 0 := by simp
    rw [hz, Rat.zero_add]
    apply sumTo_congr
    intro j hj
    have hsub : n + 1 - (j + 1) = n - j := by omega
    simp [deriv, hsub, Rat.mul_assoc]
  -- second sum: sum_{k=0}^{n+1} f_k * (n+1-k) g_{n+1-k}
  -- k=n+1 term vanishes, and the rest is f j * deriv g (n-j)
  have hsecond :
      sumTo (fun k => f k * (((n + 1 - k : Nat) : Rat) * g (n + 1 - k))) (n + 1) =
        sumTo (fun j => f j * deriv g (n - j)) n := by
    rw [sumTo_succ]
    have hz : f (n + 1) * (((n + 1 - (n + 1) : Nat) : Rat) * g (n + 1 - (n + 1))) = 0 := by
      simp
    rw [hz, Rat.add_zero]
    apply sumTo_congr
    intro j hj
    have hsub : n + 1 - j = (n - j) + 1 := by omega
    simp [deriv, hsub]
  rw [hfirst, hsecond]

theorem deriv_pow_succ (f : FPS) (n : Nat) :
    deriv (pow f (n + 1)) = smul ((n + 1 : Nat) : Rat) (mul (pow f n) (deriv f)) := by
  induction n with
  | zero =>
    rw [pow_succ, pow_zero, one_mul, one_mul]
    apply fps_ext; intro m
    change deriv f m = ((1 : Nat) : Rat) * deriv f m
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, Rat.one_mul]
  | succ n ih =>
    rw [pow_succ, deriv_mul, ih]
    -- deriv (pow f (n+1)) * f + pow f (n+1) * deriv f
    -- = (n+1) pow f n * deriv f * f + pow f (n+1) * deriv f
    -- = (n+1) pow f (n+1) * deriv f + pow f (n+1) * deriv f
    -- = (n+2) ...
    have h1 : mul (smul ((n + 1 : Nat) : Rat) (mul (pow f n) (deriv f))) f =
        smul ((n + 1 : Nat) : Rat) (mul (pow f (n + 1)) (deriv f)) := by
      rw [← smul_mul, mul_assoc, mul_comm (deriv f) f, ← mul_assoc, ← pow_succ]
    rw [h1]
    have h2 : mul (pow f (n + 1)) (deriv f) =
        smul (1 : Rat) (mul (pow f (n + 1)) (deriv f)) := by
      apply fps_ext; intro m; simp [smul]
    -- add the two scalar multiples
    apply fps_ext; intro m
    simp [add, smul]
    -- ((n+1):Rat) * x + 1 * x = ((n+2):Rat) * x
    have hx :
        ((n + 1 : Nat) : Rat) * (mul (pow f (n + 1)) (deriv f) m) +
          mul (pow f (n + 1)) (deriv f) m =
        ((n + 2 : Nat) : Rat) * (mul (pow f (n + 1)) (deriv f) m) := by
      have hcast : ((n + 2 : Nat) : Rat) = ((n + 1 : Nat) : Rat) + 1 := by
        exact_mod_cast (rfl : n + 2 = n + 1 + 1)
      rw [hcast, Rat.add_mul, Rat.one_mul]
    have h1 : (n : Rat) + 1 = ((n + 1 : Nat) : Rat) := by
      exact_mod_cast (rfl : n + 1 = n + 1)
    have h2 : (n : Rat) + 1 + 1 = ((n + 2 : Nat) : Rat) := by
      exact_mod_cast (rfl : n + 1 + 1 = n + 2)
    rw [h1]
    have h3 : ((n + 1 : Nat) : Rat) + 1 = ((n + 2 : Nat) : Rat) := by
      rw [← h1, h2]
    rw [h3]
    exact hx

/-! ### Multiplicative inverse when the constant term is nonzero -/

def invCoeff (f : FPS) : Nat → Rat
  | 0 => (f 0)⁻¹
  | n + 1 =>
      - (f 0)⁻¹ * sumTo (fun k => f (k + 1) * invCoeff f (n - k)) n

theorem invCoeff_zero (f : FPS) : invCoeff f 0 = (f 0)⁻¹ := by
  simp [invCoeff]

theorem invCoeff_succ (f : FPS) (n : Nat) :
    invCoeff f (n + 1) =
      - (f 0)⁻¹ * sumTo (fun k => f (k + 1) * invCoeff f (n - k)) n := by
  simp [invCoeff]

theorem mul_invCoeff (f : FPS) (hf : f 0 ≠ 0) : mul f (invCoeff f) = one := by
  apply fps_ext; intro n
  cases n with
  | zero =>
    change sumTo (fun k => f k * invCoeff f (0 - k)) 0 = 1
    simp [sumTo, invCoeff_zero]
    exact Rat.mul_inv_cancel (f 0) hf
  | succ n =>
    change sumTo (fun k => f k * invCoeff f (n + 1 - k)) (n + 1) = 0
    rw [sumTo_shift]
    have h0 : n + 1 - 0 = n + 1 := by omega
    rw [h0, invCoeff_succ]
    -- f 0 * (-(f 0)⁻¹ * S) + sum_{k} f(k+1) inv(n-k) = 0
    have hS :
        sumTo (fun k => f (k + 1) * invCoeff f (n + 1 - (k + 1))) n =
          sumTo (fun k => f (k + 1) * invCoeff f (n - k)) n := by
      apply sumTo_congr; intro k hk
      have : n + 1 - (k + 1) = n - k := by omega
      simp [this]
    rw [hS]
    let S := sumTo (fun k => f (k + 1) * invCoeff f (n - k)) n
    change f 0 * (-(f 0)⁻¹ * S) + S = 0
    rw [← Rat.mul_assoc, Rat.mul_neg, Rat.mul_inv_cancel (f 0) hf, Rat.neg_mul, Rat.one_mul,
      Rat.neg_add_cancel]

theorem invCoeff_mul (f : FPS) (hf : f 0 ≠ 0) : mul (invCoeff f) f = one := by
  rw [mul_comm, mul_invCoeff f hf]

/-- The inverse is unique. -/
theorem inv_unique (f g : FPS) (hf : f 0 ≠ 0) (h : mul f g = one) : g = invCoeff f := by
  have := congrArg (mul (invCoeff f)) h
  -- inv * (f * g) = inv * 1
  rw [← mul_assoc, invCoeff_mul f hf, one_mul, mul_one] at this
  exact this

end A131178
