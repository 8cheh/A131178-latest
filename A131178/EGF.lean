import A131178.Sequence
import A131178.Series

/-!
Exponential generating function of A131178 and the differential equation
`A' = 1 + 2 A + A² / 2`.
-/

namespace A131178

/-- Ordinary coefficients of the exponential generating function: `A n = a n / n!`. -/
def egf : FPS := fun n => a n * (fact n : Rat)⁻¹

theorem egf_zero : egf 0 = 0 := by
  simp [egf, a_zero]

theorem fact_cast_succ (n : Nat) :
    ((fact (n + 1) : Nat) : Rat) = ((n + 1 : Nat) : Rat) * ((fact n : Nat) : Rat) := by
  rw [fact_succ]
  exact_mod_cast (rfl : (n + 1) * fact n = (n + 1) * fact n)

theorem nat_succ_cast (n : Nat) : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
  exact_mod_cast (rfl : n + 1 = n + 1)

theorem fact_cast_ne_zero (n : Nat) : ((fact n : Nat) : Rat) ≠ 0 :=
  fact_ne_zero n

theorem succ_cast_ne_zero (n : Nat) : ((n + 1 : Nat) : Rat) ≠ 0 := by
  have : (0 : Nat) < n + 1 := Nat.succ_pos n
  exact_mod_cast (Nat.ne_of_gt this)

/-- `(n+1) / (n+1)! = 1 / n!`. -/
theorem succ_mul_inv_fact_succ (n : Nat) :
    ((n + 1 : Nat) : Rat) * ((fact (n + 1) : Nat) : Rat)⁻¹ =
      ((fact n : Nat) : Rat)⁻¹ := by
  rw [fact_cast_succ, Rat.inv_mul_rev]
  have h := Rat.mul_inv_cancel ((n + 1 : Nat) : Rat) (succ_cast_ne_zero n)
  grind

theorem deriv_egf (n : Nat) :
    deriv egf n = a (n + 1) * ((fact n : Nat) : Rat)⁻¹ := by
  simp [deriv, egf]
  have h := succ_mul_inv_fact_succ n
  have hc := nat_succ_cast n
  grind

theorem binom_fact_rat (n k : Nat) (hk : k ≤ n) :
    ((binom n k : Nat) : Rat) * ((fact k : Nat) : Rat) * ((fact (n - k) : Nat) : Rat) =
      ((fact n : Nat) : Rat) := by
  have h := binom_fact n k hk
  exact_mod_cast h

/-- The product of two EGF coefficients recovers the binomial convolution. -/
theorem egf_mul_term (n k : Nat) (hk : k ≤ n) :
    egf k * egf (n - k) =
      ((binom n k : Nat) : Rat) * a k * a (n - k) * ((fact n : Nat) : Rat)⁻¹ := by
  simp [egf]
  have hfact := binom_fact_rat n k hk
  have hn0 := fact_cast_ne_zero n
  have hprod_eq :
      ((binom n k : Nat) : Rat) *
          (((fact k : Nat) : Rat) * ((fact (n - k) : Nat) : Rat)) =
        ((fact n : Nat) : Rat) := by
    grind
  have hinv :
      ((fact k : Nat) : Rat)⁻¹ * ((fact (n - k) : Nat) : Rat)⁻¹ =
        ((binom n k : Nat) : Rat) * ((fact n : Nat) : Rat)⁻¹ := by
    have hright :
        (((fact k : Nat) : Rat) * ((fact (n - k) : Nat) : Rat))⁻¹ =
          ((binom n k : Nat) : Rat) * ((fact n : Nat) : Rat)⁻¹ := by
      apply Rat.inv_eq_of_mul_eq_one
      have hcancel := Rat.mul_inv_cancel ((fact n : Nat) : Rat) hn0
      grind
    rw [← hright, Rat.inv_mul_rev, Rat.mul_comm]
  grind

theorem mul_egf_egf (n : Nat) :
    mul egf egf n =
      ((fact n : Nat) : Rat)⁻¹ *
        sumTo (fun k => ((binom n k : Nat) : Rat) * a k * a (n - k)) n := by
  change sumTo (fun k => egf k * egf (n - k)) n =
    ((fact n : Nat) : Rat)⁻¹ *
      sumTo (fun k => ((binom n k : Nat) : Rat) * a k * a (n - k)) n
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro k hk
  rw [egf_mul_term n k hk]
  grind

/-- The exponential generating function satisfies `A' = 1 + 2A + A²/2`. -/
theorem egf_deriv_coeff (n : Nat) :
    deriv egf n =
      (if n = 0 then (1 : Rat) else 0) + 2 * egf n + (1 / 2) * mul egf egf n := by
  cases n with
  | zero =>
    rw [deriv_egf, a_one]
    simp [egf, a_zero, mul, sumTo, fact, rat_inv_one]
    grind
  | succ n =>
    have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [deriv_egf, a_succ (n + 1) hn, mul_egf_egf]
    simp [egf]
    have hn0 := fact_cast_ne_zero (n + 1)
    have hhalf : (1 / 2 : Rat) = (2 : Rat)⁻¹ := rat_half_eq_inv_two
    grind

theorem egf_deriv :
    deriv egf = add (add one (smul 2 egf)) (smul (1 / 2) (mul egf egf)) := by
  apply fps_ext; intro n
  have h := egf_deriv_coeff n
  simp [add, one, smul, h]

/-- `ψ = A'`. -/
def psi : FPS := deriv egf

theorem psi_zero : psi 0 = 1 := by
  simp [psi, deriv_egf, a_one, fact, rat_inv_one]

theorem psi_eq :
    psi = add (add one (smul 2 egf)) (smul (1 / 2) (mul egf egf)) :=
  egf_deriv

/-- Differentiating the Riccati equation gives `ψ' = ψ (2 + A)`. -/
theorem deriv_psi : deriv psi = mul psi (add (const 2) egf) := by
  have hd : deriv psi =
      add (add zero (smul 2 psi)) (smul (1 / 2) (smul 2 (mul egf psi))) := by
    conv => lhs; rw [psi_eq]
    rw [deriv_add, deriv_add, deriv_one, deriv_smul, deriv_smul, deriv_sq]
    rfl
  apply fps_ext; intro n
  have hhalf : (1 / 2 : Rat) * 2 = 1 := rat_half_mul_two
  have hr :
      mul psi (add (const 2) egf) n = 2 * psi n + mul psi egf n := by
    rw [mul_add, mul_const]
    simp [add, smul]
  rw [hd, hr]
  simp [add, zero, smul]
  rw [mul_comm psi egf]
  grind

/-- `ψ² = ψ + 2 A ψ + (1/2) A² ψ`, from the Riccati equation. -/
theorem psi_sq :
    mul psi psi =
      add psi (add (smul 2 (mul egf psi)) (smul (1 / 2) (mul (mul egf egf) psi))) := by
  conv => lhs; arg 1; rw [psi_eq]
  rw [add_mul, add_mul, one_mul, mul_smul, mul_smul, add_assoc]

end A131178
