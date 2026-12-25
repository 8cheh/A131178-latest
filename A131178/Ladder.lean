import A131178.EGF

/-!
The differential ladder for `φ_k = ψ A^k / k!` and the Stieltjes tableau
`H_{k,n} = n! [z^n] φ_k`.
-/

namespace A131178

def factInv (n : Nat) : Rat := ((fact n : Nat) : Rat)⁻¹

theorem factInv_mul (n : Nat) : factInv n * ((fact n : Nat) : Rat) = 1 :=
  Rat.inv_mul_cancel _ (fact_cast_ne_zero n)

theorem fact_mul_inv (n : Nat) : ((fact n : Nat) : Rat) * factInv n = 1 :=
  Rat.mul_inv_cancel _ (fact_cast_ne_zero n)

theorem factInv_succ (n : Nat) :
    ((n + 1 : Nat) : Rat) * factInv (n + 1) = factInv n := by
  simpa [factInv, Rat.mul_comm] using succ_mul_inv_fact_succ n

/-- `λ_m = m (m+1) / 2`. -/
def lam (m : Nat) : Rat := ((m * (m + 1) : Nat) : Rat) * (2 : Rat)⁻¹

/-- `φ_k = ψ A^k / k!`. -/
def phi (k : Nat) : FPS := smul (factInv k) (mul psi (pow egf k))

/-- Stieltjes tableau: `H_{k,n} = n! [z^n] φ_k`. -/
def H (k n : Nat) : Rat := ((fact n : Nat) : Rat) * phi k n

theorem egf_one : egf 1 = 1 := by
  simp [egf, a_one, fact, rat_inv_one]

theorem phi_zero : phi 0 = psi := by
  simp [phi, factInv, fact, pow, mul_one]
  rw [rat_inv_one, smul_one]

theorem pow_egf_vanish : ∀ k n, n < k → pow egf k n = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, n, h => by
    change sumTo (fun i => pow egf k i * egf (n - i)) n = 0
    apply sumTo_eq_zero
    intro i hi
    by_cases hik : i < k
    · rw [pow_egf_vanish k i hik, Rat.zero_mul]
    · have hni : n - i = 0 := by omega
      rw [hni, egf_zero, Rat.mul_zero]

theorem pow_egf_diag : ∀ k, pow egf k k = 1
  | 0 => by simp [pow, one]
  | k + 1 => by
    change sumTo (fun i => pow egf k i * egf (k + 1 - i)) (k + 1) = 1
    rw [sumTo_succ]
    have hlast : pow egf k (k + 1) * egf (k + 1 - (k + 1)) = 0 := by
      rw [Nat.sub_self, egf_zero, Rat.mul_zero]
    rw [hlast, Rat.add_zero]
    cases k with
    | zero =>
      simp [sumTo, pow, one, egf_one]
    | succ m =>
      rw [sumTo_succ]
      have hprev :
          sumTo (fun i => pow egf (m + 1) i * egf (m + 1 + 1 - i)) m = 0 := by
        apply sumTo_eq_zero
        intro i hi
        have : i < m + 1 := Nat.lt_succ_of_le hi
        rw [pow_egf_vanish (m + 1) i this, Rat.zero_mul]
      rw [hprev, Rat.zero_add]
      have hidx : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [hidx, pow_egf_diag (m + 1), egf_one, Rat.one_mul]

theorem mul_psi_pow_vanish (k n : Nat) (hn : n < k) :
    mul psi (pow egf k) n = 0 := by
  change sumTo (fun i => psi i * pow egf k (n - i)) n = 0
  apply sumTo_eq_zero
  intro i hi
  have : n - i < k := by omega
  rw [pow_egf_vanish k (n - i) this, Rat.mul_zero]

theorem mul_psi_pow_diag (k : Nat) : mul psi (pow egf k) k = 1 := by
  change sumTo (fun i => psi i * pow egf k (k - i)) k = 1
  cases k with
  | zero =>
    simp [sumTo, pow, one, psi_zero]
  | succ k =>
    rw [sumTo_succ]
    have hlast : psi (k + 1) * pow egf (k + 1) (k + 1 - (k + 1)) = 0 := by
      rw [Nat.sub_self, pow_egf_vanish (k + 1) 0 (Nat.succ_pos k), Rat.mul_zero]
    rw [hlast, Rat.add_zero]
    cases k with
    | zero =>
      simp [sumTo, psi_zero, pow_egf_diag]
    | succ k =>
      rw [sumTo_shift]
      have h0 : psi 0 * pow egf (k + 2) (k + 2 - 0) = 1 := by
        simp [psi_zero, pow_egf_diag]
      rw [h0]
      have hrest :
          sumTo (fun i => psi (i + 1) * pow egf (k + 2) (k + 2 - (i + 1))) k = 0 := by
        apply sumTo_eq_zero
        intro i hi
        have hlt : k + 2 - (i + 1) < k + 2 := by omega
        rw [pow_egf_vanish (k + 2) (k + 2 - (i + 1)) hlt, Rat.mul_zero]
      rw [hrest, Rat.add_zero]

theorem phi_vanish (k n : Nat) (hn : n < k) : phi k n = 0 := by
  simp [phi, smul, mul_psi_pow_vanish k n hn]

theorem phi_diag (k : Nat) : phi k k = factInv k := by
  simp [phi, smul, mul_psi_pow_diag, Rat.mul_one]

theorem H_vanish (k n : Nat) (hn : n < k) : H k n = 0 := by
  simp [H, phi_vanish k n hn]

theorem H_diag (k : Nat) : H k k = 1 := by
  simp [H, phi_diag, fact_mul_inv]

theorem H_zero_row (n : Nat) : H 0 n = a (n + 1) := by
  simp [H, phi_zero, psi, deriv_egf]
  have h := fact_mul_inv n
  grind

theorem mul_egf_pow (k : Nat) : mul egf (pow egf k) = pow egf (k + 1) := by
  rw [mul_comm, ← pow_succ]

theorem factInv_one : factInv 1 = 1 := by
  simp [factInv, fact, rat_inv_one]

theorem phi_one : phi 1 = mul psi egf := by
  simp [phi, factInv_one, pow_one, smul_one]

/-- Derivative of `ψ A^{m+1}` before substituting the Riccati equation into `ψ²`. -/
theorem deriv_psi_pow_succ (m : Nat) :
    deriv (mul psi (pow egf (m + 1))) =
      add (smul 2 (mul psi (pow egf (m + 1))))
        (add (mul psi (pow egf (m + 2)))
          (smul ((m + 1 : Nat) : Rat)
            (mul (mul psi psi) (pow egf m)))) := by
  rw [deriv_mul, deriv_psi, deriv_pow_succ]
  -- first summand: (ψ (2+A)) A^{m+1}
  have h1 :
      mul (mul psi (add (const 2) egf)) (pow egf (m + 1)) =
        add (smul 2 (mul psi (pow egf (m + 1))))
          (mul psi (pow egf (m + 2))) := by
    rw [mul_assoc, add_mul, const_mul, mul_egf_pow, mul_add, mul_smul_right]
  -- second summand: ψ * (m+1) A^m ψ
  have h2 :
      mul psi (smul ((m + 1 : Nat) : Rat) (mul (pow egf m) psi)) =
        smul ((m + 1 : Nat) : Rat) (mul (mul psi psi) (pow egf m)) := by
    rw [mul_smul_right]
    congr 1
    rw [← mul_assoc, mul_comm (mul psi (pow egf m)) psi, mul_assoc]
  have hψ : deriv egf = psi := rfl
  rw [h1, hψ, h2, add_assoc]

/-- Substitute `ψ² = ψ + 2 A ψ + (1/2) A² ψ`. -/
theorem psi_sq_mul_pow (m : Nat) :
    mul (mul psi psi) (pow egf m) =
      add (mul psi (pow egf m))
        (add (smul 2 (mul psi (pow egf (m + 1))))
          (smul (1 / 2) (mul psi (pow egf (m + 2))))) := by
  rw [psi_sq, add_mul, add_mul, mul_smul, mul_smul]
  have hA : mul (mul egf psi) (pow egf m) = mul psi (pow egf (m + 1)) := by
    rw [mul_comm egf psi, mul_assoc, mul_egf_pow, mul_comm]
  have hA2 : mul (mul (mul egf egf) psi) (pow egf m) =
      mul psi (pow egf (m + 2)) := by
    rw [mul_comm (mul egf egf) psi, mul_assoc, mul_assoc, mul_egf_pow, mul_egf_pow,
      mul_comm]
  rw [hA, hA2]

theorem deriv_psi_pow_succ_reduced (m : Nat) :
    deriv (mul psi (pow egf (m + 1))) =
      add (smul ((m + 1 : Nat) : Rat) (mul psi (pow egf m)))
        (add (smul (2 * ((m + 2 : Nat) : Rat)) (mul psi (pow egf (m + 1))))
          (smul ((((m + 3 : Nat) : Rat) * (2 : Rat)⁻¹))
            (mul psi (pow egf (m + 2))))) := by
  rw [deriv_psi_pow_succ, psi_sq_mul_pow]
  apply fps_ext; intro n
  simp [add, smul]
  have h2 : (2 : Rat)⁻¹ * 2 = 1 := rat_inv_two_mul
  have hm1 := nat_succ_cast m
  have hm2 := nat_succ_cast (m + 1)
  have hm3 := nat_succ_cast (m + 2)
  grind

theorem factInv_scale_succ (m : Nat) :
    factInv (m + 1) * ((m + 1 : Nat) : Rat) = factInv m := by
  rw [Rat.mul_comm, factInv_succ]

theorem factInv_scale_two (m : Nat) :
    factInv (m + 1) * (2 * ((m + 2 : Nat) : Rat)) =
      2 * ((m + 2 : Nat) : Rat) * factInv (m + 1) := by
  grind

theorem lam_factInv (m : Nat) :
    factInv (m + 1) * (((m + 3 : Nat) : Rat) * (2 : Rat)⁻¹) =
      lam (m + 2) * factInv (m + 2) := by
  -- (m+3)/(2 (m+1)!) = (m+2)(m+3)/(2 (m+2)!)
  have hf : ((fact (m + 2) : Nat) : Rat) =
      ((m + 2 : Nat) : Rat) * ((fact (m + 1) : Nat) : Rat) := fact_cast_succ (m + 1)
  have hne1 := fact_cast_ne_zero (m + 1)
  have hne2 := fact_cast_ne_zero (m + 2)
  have hs : ((m + 2 : Nat) : Rat) ≠ 0 := succ_cast_ne_zero (m + 1)
  simp [factInv, lam]
  -- both sides are rationals built from factorials
  have hcancel := Rat.mul_inv_cancel ((fact (m + 1) : Nat) : Rat) hne1
  have hcancel2 := Rat.mul_inv_cancel ((fact (m + 2) : Nat) : Rat) hne2
  have hsc := Rat.mul_inv_cancel ((m + 2 : Nat) : Rat) hs
  grind

/-- Differential ladder for `k = m+1`. -/
theorem ladder_succ (m : Nat) :
    deriv (phi (m + 1)) =
      add (phi m)
        (add (smul (2 * ((m + 2 : Nat) : Rat)) (phi (m + 1)))
          (smul (lam (m + 2)) (phi (m + 2)))) := by
  -- phi (m+1) = factInv (m+1) * (ψ A^{m+1})
  have hφ : phi (m + 1) =
      smul (factInv (m + 1)) (mul psi (pow egf (m + 1))) := rfl
  rw [hφ, deriv_smul, deriv_psi_pow_succ_reduced]
  apply fps_ext; intro n
  simp [phi, add, smul]
  have h1 := factInv_scale_succ m
  have h3 := lam_factInv m
  grind

/-- Differential ladder for `k = 0`: `ψ' = 2 ψ + ψ A`. -/
theorem ladder_zero :
    deriv (phi 0) = add (smul 2 (phi 0)) (phi 1) := by
  rw [phi_zero, phi_one, deriv_psi, mul_add, mul_const]

/-- Coefficient form of the ladder: the Stieltjes recurrence. -/
theorem H_recurrence (k n : Nat) :
    H k (n + 1) =
      (if k = 0 then 0 else H (k - 1) n) +
        2 * ((k + 1 : Nat) : Rat) * H k n +
        lam (k + 1) * H (k + 1) n := by
  have hfact : ((fact (n + 1) : Nat) : Rat) =
      ((n + 1 : Nat) : Rat) * ((fact n : Nat) : Rat) := fact_cast_succ n
  have hH : H k (n + 1) = ((fact n : Nat) : Rat) * deriv (phi k) n := by
    simp [H, deriv]
    grind
  rw [hH]
  cases k with
  | zero =>
    rw [ladder_zero]
    simp [add, smul, H, phi_zero]
    have hlam : lam 1 = 1 := by
      simp [lam, rat_two_mul_inv]
    rw [hlam]
    grind
  | succ m =>
    rw [ladder_succ]
    simp [add, smul, H]
    grind

end A131178

