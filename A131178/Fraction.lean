import A131178.Ladder

/-!
The Jacobi continued fraction attached to the Stieltjes tableau, and the
equivalent `T`-fraction in the corrected form of Gladkovskii's conjecture.
-/

namespace A131178

def cJ (k : Nat) : Rat := 2 * ((k + 1 : Nat) : Rat)

/-- `1 - c_k X - λ_{k+1} X² Jnext`. -/
def jDenom (k : Nat) (Jnext : FPS) : FPS := fun d =>
  match d with
  | 0 => 1
  | 1 => -cJ k
  | d + 2 => -lam (k + 1) * Jnext d

/-- Coefficient of the J-fraction tail. Degree `n` depends only on lower degrees. -/
def jCoeff (n k : Nat) : Rat :=
  match n with
  | 0 => 1
  | n + 1 =>
      invCoeff
        (jDenom k (fun d => if d ≤ n then jCoeff d (k + 1) else 0))
        (n + 1)
termination_by n
decreasing_by
  all_goals omega

def jFun (k : Nat) : FPS := fun n => jCoeff n k

theorem jCoeff_zero (k : Nat) : jCoeff 0 k = 1 := by
  simp [jCoeff]

theorem jFun_zero (k : Nat) : jFun k 0 = 1 := jCoeff_zero k

theorem jDenom_zero (k : Nat) (Jnext : FPS) : jDenom k Jnext 0 = 1 := rfl

theorem jDenom_ne (k : Nat) (Jnext : FPS) : jDenom k Jnext 0 ≠ 0 := by
  simp [jDenom_zero]

/-- `invCoeff` through degree `n` depends only on coefficients through degree `n`. -/
theorem invCoeff_congr (f g : FPS) (n : Nat) (h : ∀ m, m ≤ n → f m = g m) :
    invCoeff f n = invCoeff g n := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    cases n with
    | zero =>
      simp [invCoeff_zero, h 0 (Nat.le_refl 0)]
    | succ n =>
      rw [invCoeff_succ, invCoeff_succ, h 0 (Nat.zero_le _)]
      congr 1
      apply sumTo_congr
      intro i hi
      rw [h (i + 1) (by omega)]
      have : n - i < n + 1 := by omega
      rw [ih (n - i) this f g (fun m hm => h m (Nat.le_trans hm (by omega)))]

theorem jDenom_congr (k : Nat) {f g : FPS} {d : Nat}
    (h : ∀ m, m + 2 ≤ d → f m = g m) :
    jDenom k f d = jDenom k g d := by
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rfl
    | succ d =>
      simp [jDenom]
      rw [h d (by omega)]

theorem jFun_eq_inv (k : Nat) :
    jFun k = invCoeff (jDenom k (jFun (k + 1))) := by
  apply fps_ext; intro n
  cases n with
  | zero =>
    simp [jFun, jCoeff, invCoeff_zero, jDenom_zero, rat_inv_one]
  | succ n =>
    simp [jFun, jCoeff]
    apply invCoeff_congr
    intro m hm
    apply jDenom_congr
    intro d hd
    have : d ≤ n := by omega
    simp [jFun, this]

theorem jFun_equation (k : Nat) :
    mul (jDenom k (jFun (k + 1))) (jFun k) = one := by
  have h := jFun_eq_inv k
  rw [h]
  exact mul_invCoeff _ (jDenom_ne k _)

/-! ### Row generating functions of the tableau -/

def S (k : Nat) : FPS := fun n => H k n

theorem H_zero_zero : H 0 0 = 1 := by
  rw [H_zero_row, a_one]

theorem S_zero_eq :
    S 0 =
      add one
        (add (smul (cJ 0) (mul (S 0) X)) (smul (lam 1) (mul (S 1) X))) := by
  apply fps_ext; intro n
  cases n with
  | zero =>
    simp [S, add, one, smul, mul_X_zero, H_zero_zero]
    grind
  | succ n =>
    simp [S, add, one, smul, mul_X_succ]
    have h := H_recurrence 0 n
    simp [H, cJ] at h ⊢
    grind

theorem S_succ_eq (k : Nat) :
    S (k + 1) =
      add (mul (S k) X)
        (add (smul (cJ (k + 1)) (mul (S (k + 1)) X))
          (smul (lam (k + 2)) (mul (S (k + 2)) X))) := by
  apply fps_ext; intro n
  cases n with
  | zero =>
    simp [S, add, smul, mul_X_zero]
    have hv := H_vanish (k + 1) 0 (Nat.succ_pos k)
    grind
  | succ n =>
    simp [S, add, smul, mul_X_succ]
    have h := H_recurrence (k + 1) n
    simp [H, cJ] at h ⊢
    grind

/-- Shifted row: `U_k` has constant term `1` and `S_k = X^k U_k`. -/
def U (k : Nat) : FPS := fun n => H k (n + k)

theorem U_zero (k : Nat) : U k 0 = 1 := by
  simp [U, H_diag]

theorem U_ne (k : Nat) : U k 0 ≠ 0 := by
  simp [U_zero]

theorem S_eq_XU (k : Nat) : S k = mul (pow X k) (U k) := by
  apply fps_ext; intro n
  rw [mul_pow_X_coeff]
  by_cases h : n < k
  · simp [h, S, H_vanish k n h]
  · have hle : k ≤ n := Nat.le_of_not_gt h
    simp [h, S, U]
    congr 1
    omega

theorem pow_X_succ_left (k : Nat) : mul X (pow X k) = pow X (k + 1) := by
  rw [mul_comm, ← pow_succ]

theorem mul_X_pow (k : Nat) (f : FPS) :
    mul (pow X k) (mul X f) = mul (pow X (k + 1)) f := by
  rw [← mul_assoc, mul_comm (pow X k) X, pow_X_succ_left]

/-- Normalized tail equation for row `0`. -/
theorem U_zero_eq :
    U 0 =
      add one
        (add (smul (cJ 0) (mul (U 0) X))
          (smul (lam 1) (mul (mul (U 1) X) X))) := by
  have hS := S_zero_eq
  have hU0 : U 0 = S 0 := by
    apply fps_ext; intro n; simp [U, S]
  have hS1 : S 1 = mul X (U 1) := by
    rw [S_eq_XU, pow_one]
  rw [hU0]
  refine hS.trans ?_
  rw [hS1, mul_comm X (U 1), ← hU0]

/-- Normalized tail equation for a positive row. -/
theorem U_succ_eq (k : Nat) :
    U (k + 1) =
      add (U k)
        (add (smul (cJ (k + 1)) (mul (U (k + 1)) X))
          (smul (lam (k + 2)) (mul (mul (U (k + 2)) X) X))) := by
  apply mul_pow_X_cancel (k := k + 1)
  have hS := S_succ_eq k
  rw [S_eq_XU (k + 1)] at hS
  -- rewrite the right-hand side as X^{k+1} times the claimed combination
  have hk : S k = mul (pow X k) (U k) := S_eq_XU k
  have hk1 : S (k + 1) = mul (pow X (k + 1)) (U (k + 1)) := S_eq_XU (k + 1)
  have hk2 : S (k + 2) = mul (pow X (k + 2)) (U (k + 2)) := S_eq_XU (k + 2)
  rw [hS, hk, hk2]
  -- X^k U_k * X = X^{k+1} U_k
  have e0 : mul (mul (pow X k) (U k)) X = mul (pow X (k + 1)) (U k) := by
    rw [mul_assoc, mul_comm (U k) X, ← mul_assoc, ← pow_succ]
  have e1 :
      mul (mul (pow X (k + 1)) (U (k + 1))) X =
        mul (pow X (k + 1)) (mul (U (k + 1)) X) := by
    rw [mul_assoc]
  have e2 :
      mul (mul (pow X (k + 2)) (U (k + 2))) X =
        mul (pow X (k + 1)) (mul (mul (U (k + 2)) X) X) := by
    have hx : pow X (k + 2) = mul (pow X (k + 1)) X := pow_succ _ _
    rw [hx]
    calc
      mul (mul (mul (pow X (k + 1)) X) (U (k + 2))) X
          = mul (pow X (k + 1)) (mul X (mul (U (k + 2)) X)) := by
            rw [mul_assoc, mul_assoc]
      _ = mul (pow X (k + 1)) (mul (mul (U (k + 2)) X) X) := by
            have hinner :
                mul X (mul (U (k + 2)) X) = mul (mul (U (k + 2)) X) X := by
              rw [← mul_assoc, mul_comm X (U (k + 2))]
            rw [hinner]
  rw [e0, e1, e2, smul_mul, smul_mul]
  have hs1 :
      mul (smul (cJ (k + 1)) (pow X (k + 1))) (mul (U (k + 1)) X) =
        mul (pow X (k + 1)) (smul (cJ (k + 1)) (mul (U (k + 1)) X)) := by
    rw [mul_smul, mul_smul_right]
  have hs2 :
      mul (smul (lam (k + 2)) (pow X (k + 1))) (mul (mul (U (k + 2)) X) X) =
        mul (pow X (k + 1)) (smul (lam (k + 2)) (mul (mul (U (k + 2)) X) X)) := by
    rw [mul_smul, mul_smul_right]
  rw [hs1, hs2, ← mul_add, ← mul_add]

/-! ### Ratios of consecutive normalized rows -/

def V : Nat → FPS
  | 0 => U 0
  | k + 1 => mul (U (k + 1)) (invCoeff (U k))

theorem V_zero : V 0 = U 0 := rfl

theorem V_succ (k : Nat) : V (k + 1) = mul (U (k + 1)) (invCoeff (U k)) := rfl

theorem U_mul_V_succ (k : Nat) : mul (U k) (V (k + 1)) = U (k + 1) := by
  rw [V_succ, ← mul_assoc, mul_comm (U k) (U (k + 1)), mul_assoc,
    mul_invCoeff _ (U_ne k), mul_one]

theorem V_const (k : Nat) : V k 0 = 1 := by
  cases k with
  | zero => exact U_zero 0
  | succ k =>
    -- constant term of U_{k+1} * inv U_k is 1 * 1
    change mul (U (k + 1)) (invCoeff (U k)) 0 = 1
    simp [mul, sumTo, U_zero, invCoeff_zero, rat_inv_one]

theorem pow_X_two : pow X 2 = mul X X := by
  rw [show (2 : Nat) = 1 + 1 from rfl, pow_succ, pow_one]

theorem mul_X_X (f : FPS) : mul (mul f X) X = mul f (mul X X) := by
  rw [mul_assoc]

theorem jDenom_eq (k : Nat) (J : FPS) :
    jDenom k J =
      sub (sub one (smul (cJ k) X))
        (smul (lam (k + 1)) (mul (mul X X) J)) := by
  apply fps_ext; intro n
  cases n with
  | zero =>
    simp [jDenom, sub, add, neg, one, smul, mul, sumTo, X]
    grind
  | succ n =>
    cases n with
    | zero =>
      simp [jDenom, sub, add, neg, one, smul, X]
      have hx : mul (mul X X) J 1 = 0 := by
        rw [mul_comm (mul X X) J, ← mul_assoc, mul_X_succ, mul_X_zero]
      rw [hx]
      grind
    | succ n =>
      simp [jDenom, sub, add, neg, one, smul, X]
      have hx : mul (mul X X) J (n + 2) = J n := by
        rw [mul_comm (mul X X) J, ← mul_assoc, mul_X_succ, mul_X_succ]
      rw [hx]
      grind

theorem smul_mul_X (c : Rat) (f : FPS) :
    smul c (mul f X) = mul f (smul c X) := by
  rw [mul_smul_right]

theorem mul_inv_left (f g : FPS) (hf : f 0 ≠ 0) :
    mul (invCoeff f) (mul f g) = g := by
  rw [← mul_assoc, invCoeff_mul f hf, one_mul]

/-- The ratios `V_k` satisfy the same tail equation as the J-fraction. -/
theorem V_equation (k : Nat) :
    mul (jDenom k (V (k + 1))) (V k) = one := by
  cases k with
  | zero =>
    have hU1 : U 1 = mul (U 0) (V 1) := (U_mul_V_succ 0).symm
    have hsq :
        mul (mul (U 1) X) X = mul (U 0) (mul (V 1) (mul X X)) := by
      rw [hU1, mul_assoc, mul_assoc, ← mul_assoc (V 1) X X]
    let W : FPS :=
      add (smul (cJ 0) X) (smul (lam 1) (mul (V 1) (mul X X)))
    have hexp : U 0 = add one (mul (U 0) W) := by
      have h := U_zero_eq
      rw [hsq] at h
      refine h.trans ?_
      congr 1
      change add (smul (cJ 0) (mul (U 0) X))
          (smul (lam 1) (mul (U 0) (mul (V 1) (mul X X)))) =
        mul (U 0) W
      rw [smul_mul_X, ← mul_smul_right, ← mul_add]
    have hsub : sub (U 0) (mul (U 0) W) = one := by
      apply fps_ext; intro n
      have hu := congrArg (fun s : FPS => s n) hexp
      simp [sub, add, neg] at hu ⊢
      rw [hu, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    have hden : jDenom 0 (V 1) = sub one W := by
      rw [jDenom_eq]
      apply fps_ext; intro n
      simp [W, sub, add, neg]
      rw [mul_comm (mul X X) (V 1)]
      grind
    rw [hden, V_zero, mul_comm, mul_sub, mul_one, hsub]
  | succ k =>
    have hUk : U (k + 1) = mul (U k) (V (k + 1)) := (U_mul_V_succ k).symm
    have hUk2 : U (k + 2) = mul (U k) (mul (V (k + 1)) (V (k + 2))) := by
      rw [← U_mul_V_succ (k + 1), hUk, mul_assoc]
    have hsq :
        mul (mul (U (k + 2)) X) X =
          mul (U k) (mul (mul (V (k + 1)) (V (k + 2))) (mul X X)) := by
      rw [hUk2, mul_assoc, mul_assoc, ← mul_assoc (mul (V (k + 1)) (V (k + 2))) X X]
    let W : FPS :=
      add (smul (cJ (k + 1)) (mul (V (k + 1)) X))
        (smul (lam (k + 2)) (mul (V (k + 1)) (mul (V (k + 2)) (mul X X))))
    have hexp : mul (U k) (V (k + 1)) = add (U k) (mul (U k) W) := by
      have h := U_succ_eq k
      rw [hsq] at h
      rw [hUk] at h
      refine h.trans ?_
      congr 1
      change
        add (smul (cJ (k + 1)) (mul (mul (U k) (V (k + 1))) X))
          (smul (lam (k + 2))
            (mul (U k) (mul (mul (V (k + 1)) (V (k + 2))) (mul X X)))) =
          mul (U k) W
      have hA :
          smul (cJ (k + 1)) (mul (mul (U k) (V (k + 1))) X) =
            mul (U k) (smul (cJ (k + 1)) (mul (V (k + 1)) X)) := by
        rw [mul_assoc, ← mul_smul_right]
      have hB :
          smul (lam (k + 2))
              (mul (U k) (mul (mul (V (k + 1)) (V (k + 2))) (mul X X))) =
            mul (U k)
              (smul (lam (k + 2))
                (mul (V (k + 1)) (mul (V (k + 2)) (mul X X)))) := by
        rw [← mul_smul_right, mul_assoc]
      rw [hA, hB, ← mul_add]
    have hcancel : V (k + 1) = add one W := by
      have h := congrArg (mul (invCoeff (U k))) hexp
      rw [mul_inv_left _ _ (U_ne k)] at h
      rw [h, mul_add, invCoeff_mul _ (U_ne k), mul_inv_left _ _ (U_ne k)]
    let Wlin : FPS :=
      add (smul (cJ (k + 1)) X)
        (smul (lam (k + 2)) (mul (V (k + 2)) (mul X X)))
    have hW : W = mul Wlin (V (k + 1)) := by
      apply fps_ext; intro n
      change
        add (smul (cJ (k + 1)) (mul (V (k + 1)) X))
            (smul (lam (k + 2))
              (mul (V (k + 1)) (mul (V (k + 2)) (mul X X)))) n =
          mul (add (smul (cJ (k + 1)) X)
            (smul (lam (k + 2)) (mul (V (k + 2)) (mul X X)))) (V (k + 1)) n
      rw [add_mul]
      simp [add, smul]
      have h1 :
          mul (smul (cJ (k + 1)) X) (V (k + 1)) n =
            cJ (k + 1) * mul (V (k + 1)) X n := by
        rw [mul_smul, mul_comm X (V (k + 1))]
        simp [smul]
      have h2 :
          mul (smul (lam (k + 2)) (mul (V (k + 2)) (mul X X))) (V (k + 1)) n =
            lam (k + 2) *
              mul (V (k + 1)) (mul (V (k + 2)) (mul X X)) n := by
        rw [mul_smul, mul_comm]
        simp [smul]
      rw [h1, h2]
      try rw [mul_assoc]
    have hden : jDenom (k + 1) (V (k + 2)) = sub one Wlin := by
      rw [jDenom_eq]
      apply fps_ext; intro n
      simp [Wlin, sub, add, neg]
      rw [mul_comm (mul X X) (V (k + 2))]
      grind
    rw [hden, mul_comm, mul_sub, mul_one, mul_comm (V (k + 1)) Wlin, hW.symm]
    -- V - W = 1
    rw [hcancel]
    apply fps_ext; intro n
    simp [sub, add, neg]
    grind

/-- A family of series satisfying the J-tail equation is uniquely determined. -/
theorem jFun_unique (W : Nat → FPS)
    (hconst : ∀ k, W k 0 = 1)
    (heq : ∀ k, mul (jDenom k (W (k + 1))) (W k) = one) :
    ∀ n k, W k n = jFun k n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k
    cases n with
    | zero =>
      rw [hconst, jFun_zero]
    | succ n =>
      have hW : W k = invCoeff (jDenom k (W (k + 1))) :=
        inv_unique _ _ (jDenom_ne k _) (heq k)
      rw [hW, jFun_eq_inv]
      apply invCoeff_congr
      intro m hm
      apply jDenom_congr
      intro d hd
      exact ih d (by omega) (k + 1)

theorem V_eq_jFun (k n : Nat) : V k n = jFun k n :=
  jFun_unique V V_const V_equation n k

/-- The J-fraction `J_0` is the ordinary generating function `∑ a(n+1) x^n`. -/
theorem jFun_eq_sequence (n : Nat) : jFun 0 n = a (n + 1) := by
  rw [← V_eq_jFun, V_zero]
  simp [U, H_zero_row]

end A131178






