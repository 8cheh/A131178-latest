import A131178.Fraction

/-!
The corrected form of Gladkovskii's continued-fraction conjecture for A131178.

The OEIS entry writes
`T(0)/(1-2x) - 1`, with `Q(k+1)` in the denominator of `T`.
The identity proved here is the statement that matches the sequence:
with `T(k+1)` in place of `Q(k+1)`,
`∑_{n≥0} a(n+1) x^n = T(0)/(1-2x)`.
-/

namespace A131178

/-- `d_j = 1 - 2 j x`. -/
def dLin (j : Nat) : FPS := fun n =>
  match n with
  | 0 => 1
  | 1 => -(2 * (j : Rat))
  | _ + 2 => 0

theorem dLin_zero (j : Nat) : dLin j 0 = 1 := rfl

theorem dLin_ne (j : Nat) : dLin j 0 ≠ 0 := by
  simp [dLin_zero]

theorem cJ_eq (k : Nat) : cJ k = 2 * ((k + 1 : Nat) : Rat) := rfl

theorem dLin_succ_one (k : Nat) : dLin (k + 1) 1 = -cJ k := by
  simp [dLin, cJ]

/-- The linear factor of the J-denominator is `d_{k+1}`. -/
theorem jDenom_eq_dLin (k : Nat) (J : FPS) :
    jDenom k J =
      sub (dLin (k + 1)) (smul (lam (k + 1)) (mul (mul X X) J)) := by
  apply fps_ext; intro n
  cases n with
  | zero =>
    simp [jDenom, dLin, sub, add, neg, smul, mul, sumTo, X]
    exact (Rat.add_zero _).symm
  | succ n =>
    cases n with
    | zero =>
      have hx : mul (mul X X) J 1 = 0 := by
        rw [mul_comm (mul X X) J, ← mul_assoc, mul_X_succ, mul_X_zero]
      simp [jDenom, dLin, sub, add, neg, smul, hx]
      rw [Rat.add_zero, cJ, nat_succ_cast]
    | succ n =>
      have hx : mul (mul X X) J (n + 2) = J n := by
        rw [mul_comm (mul X X) J, ← mul_assoc, mul_X_succ, mul_X_succ]
      simp [jDenom, dLin, sub, add, neg, smul, hx]
      grind

/-- `T(k) = d_{k+1} J_k`. -/
def tFun (k : Nat) : FPS := mul (dLin (k + 1)) (jFun k)

theorem tFun_zero (k : Nat) : tFun k 0 = 1 := by
  change mul (dLin (k + 1)) (jFun k) 0 = 1
  simp [mul, sumTo, dLin_zero, jFun_zero]

theorem tFun_div (k : Nat) :
    mul (tFun k) (invCoeff (dLin (k + 1))) = jFun k := by
  rw [tFun, mul_assoc, mul_comm (jFun k), ← mul_assoc, mul_invCoeff _ (dLin_ne _),
    one_mul]

/-- `λ_{k+1} x^2 / (d_{k+1} d_{k+2})`. -/
def rho (k : Nat) : FPS :=
  smul (lam (k + 1))
    (mul (mul X X) (mul (invCoeff (dLin (k + 1))) (invCoeff (dLin (k + 2)))))

theorem jFun_eq_t (k : Nat) :
    jFun k = mul (tFun k) (invCoeff (dLin (k + 1))) :=
  (tFun_div k).symm

theorem rho_mul_tFun (k : Nat) :
    mul (rho k) (tFun (k + 1)) =
      smul (lam (k + 1))
        (mul (mul X X)
          (mul (invCoeff (dLin (k + 1))) (jFun (k + 1)))) := by
  -- ρ T = λ X^2 inv(d) inv(d2) * (d2 J) = λ X^2 inv(d) J
  simp [rho, tFun]
  rw [mul_smul, mul_assoc]
  have hinner :
      mul (mul (invCoeff (dLin (k + 1))) (invCoeff (dLin (k + 2))))
          (mul (dLin (k + 2)) (jFun (k + 1))) =
        mul (invCoeff (dLin (k + 1))) (jFun (k + 1)) := by
    rw [mul_assoc, ← mul_assoc (invCoeff (dLin (k + 2))),
      invCoeff_mul _ (dLin_ne _), one_mul]
  rw [mul_assoc, hinner, ← mul_assoc]

theorem dLin_mul_rho (k : Nat) :
    mul (dLin (k + 1)) (mul (rho k) (tFun (k + 1))) =
      smul (lam (k + 1)) (mul (mul X X) (jFun (k + 1))) := by
  rw [rho_mul_tFun, mul_smul_right]
  have hinner :
      mul (dLin (k + 1))
          (mul (mul X X) (mul (invCoeff (dLin (k + 1))) (jFun (k + 1)))) =
        mul (mul X X) (jFun (k + 1)) := by
    rw [mul_comm (dLin (k + 1)), mul_assoc]
    have hcancel :
        mul (mul (invCoeff (dLin (k + 1))) (jFun (k + 1))) (dLin (k + 1)) =
          jFun (k + 1) := by
      rw [mul_comm, ← mul_assoc, mul_invCoeff _ (dLin_ne _), one_mul]
    rw [hcancel]
  rw [hinner]

/-- Factor `d_{k+1}` out of the J-denominator. -/
theorem jDenom_factor (k : Nat) :
    sub (dLin (k + 1)) (smul (lam (k + 1)) (mul (mul X X) (jFun (k + 1)))) =
      mul (dLin (k + 1)) (sub one (mul (rho k) (tFun (k + 1)))) := by
  rw [mul_sub, mul_one, dLin_mul_rho]

/-- The equivalent tail equation `T(k) (1 - ρ_k T(k+1)) = 1`. -/
theorem tFun_equation (k : Nat) :
    mul (tFun k) (sub one (mul (rho k) (tFun (k + 1)))) = one := by
  have hJ := jFun_equation k
  rw [jDenom_eq_dLin, jDenom_factor] at hJ
  -- mul (d * (1-ρ Tnext)) J = 1, and J = inv(d) * T
  have hJd : jFun k = mul (invCoeff (dLin (k + 1))) (tFun k) := by
    rw [jFun_eq_t, mul_comm]
  rw [hJd] at hJ
  -- mul (d * δ) (inv d * T) = mul (d * inv d) (δ * T) = δ * T
  have hre :
      mul (mul (dLin (k + 1)) (sub one (mul (rho k) (tFun (k + 1)))))
          (mul (invCoeff (dLin (k + 1))) (tFun k)) =
        mul (sub one (mul (rho k) (tFun (k + 1)))) (tFun k) := by
    rw [mul_assoc, ← mul_assoc (sub one (mul (rho k) (tFun (k + 1)))),
      mul_comm (sub one (mul (rho k) (tFun (k + 1))))
        (invCoeff (dLin (k + 1))),
      mul_assoc, ← mul_assoc (dLin (k + 1)),
      mul_invCoeff _ (dLin_ne _), one_mul]
  rw [hre, mul_comm] at hJ
  exact hJ

/-- Corrected continued-fraction identity, old offset:
`∑ a(n+1) x^n = T(0) / (1 - 2x)`. -/
theorem gladkovskii_old_offset (n : Nat) :
    mul (tFun 0) (invCoeff (dLin 1)) n = a (n + 1) := by
  rw [tFun_div, jFun_eq_sequence]

/-- Current OEIS offset: the ordinary generating function is `x T(0)/(1-2x)`. -/
theorem gladkovskii (n : Nat) :
    (if n = 0 then (0 : Rat) else mul (tFun 0) (invCoeff (dLin 1)) (n - 1)) = a n := by
  cases n with
  | zero => simp [a_zero]
  | succ n =>
    simp [gladkovskii_old_offset]

/-! ### The continued fraction defined by its tail equation -/

theorem X_sq_vanish_zero : mul X X 0 = 0 := by
  rw [mul_comm, mul_X_zero]

theorem X_sq_vanish_one : mul X X 1 = 0 := by
  have hX0 : X 0 = 0 := rfl
  rw [mul_comm, mul_X_succ, hX0]

theorem rho_vanish_zero (k : Nat) : rho k 0 = 0 := by
  change lam (k + 1) *
      mul (mul X X) (mul (invCoeff (dLin (k + 1))) (invCoeff (dLin (k + 2)))) 0 = 0
  have hz :
      mul (mul X X) (mul (invCoeff (dLin (k + 1))) (invCoeff (dLin (k + 2)))) 0 = 0 := by
    simp [mul, sumTo]
    have hX0 : X 0 = 0 := rfl
    rw [hX0, Rat.zero_mul, Rat.zero_mul]
  rw [hz, Rat.mul_zero]

theorem rho_vanish_one (k : Nat) : rho k 1 = 0 := by
  change lam (k + 1) *
      mul (mul X X) (mul (invCoeff (dLin (k + 1))) (invCoeff (dLin (k + 2)))) 1 = 0
  have h : mul (mul X X) (mul (invCoeff (dLin (k + 1))) (invCoeff (dLin (k + 2)))) 1 = 0 := by
    rw [mul_comm (mul X X), ← mul_assoc, mul_X_succ, mul_X_zero]
  rw [h, Rat.mul_zero]

/-- Denominator `1 - ρ_k Tnext`. -/
def tDenom (k : Nat) (Tnext : FPS) : FPS :=
  sub one (mul (rho k) Tnext)

theorem tDenom_zero (k : Nat) (Tnext : FPS) : tDenom k Tnext 0 = 1 := by
  simp [tDenom, sub, add, neg, one, mul, sumTo, rho_vanish_zero]
  exact Rat.add_zero _

theorem tDenom_ne (k : Nat) (Tnext : FPS) : tDenom k Tnext 0 ≠ 0 := by
  simp [tDenom_zero]

theorem tDenom_congr (k : Nat) {f g : FPS} {d : Nat}
    (h : ∀ m, m + 2 ≤ d → f m = g m) :
    tDenom k f d = tDenom k g d := by
  cases d with
  | zero =>
    rw [tDenom_zero, tDenom_zero]
  | succ d =>
    cases d with
    | zero =>
      have hf : mul (rho k) f 1 = 0 := by
        change sumTo (fun i => rho k i * f (1 - i)) 1 = 0
        apply sumTo_eq_zero
        intro i hi
        have : i = 0 ∨ i = 1 := by omega
        cases this with
        | inl h0 => simp [h0, rho_vanish_zero]
        | inr h1 => simp [h1, rho_vanish_one]
      have hg : mul (rho k) g 1 = 0 := by
        change sumTo (fun i => rho k i * g (1 - i)) 1 = 0
        apply sumTo_eq_zero
        intro i hi
        have : i = 0 ∨ i = 1 := by omega
        cases this with
        | inl h0 => simp [h0, rho_vanish_zero]
        | inr h1 => simp [h1, rho_vanish_one]
      simp [tDenom, sub, add, neg, one, hf, hg]
    | succ d =>
      simp [tDenom, sub, add, neg, one]
      rw [Rat.zero_add, Rat.zero_add]
      apply congrArg Neg.neg
      change sumTo (fun i => rho k i * f (d + 2 - i)) (d + 2) =
        sumTo (fun i => rho k i * g (d + 2 - i)) (d + 2)
      apply sumTo_congr
      intro i hi
      by_cases hρ : i < 2
      · have : i = 0 ∨ i = 1 := by omega
        cases this with
        | inl h0 => simp [h0, rho_vanish_zero]
        | inr h1 => simp [h1, rho_vanish_one]
      · have hle : (d + 2 - i) + 2 ≤ d + 2 := by omega
        rw [h (d + 2 - i) hle]

/-- Coefficients of the T-fraction, by recursion on degree. -/
def tCoeff (n k : Nat) : Rat :=
  match n with
  | 0 => 1
  | n + 1 =>
      invCoeff
        (tDenom k (fun d => if d ≤ n then tCoeff d (k + 1) else 0))
        (n + 1)
termination_by n
decreasing_by
  all_goals omega

def tSeries (k : Nat) : FPS := fun n => tCoeff n k

theorem tCoeff_zero (k : Nat) : tCoeff 0 k = 1 := by
  simp [tCoeff]

theorem tSeries_zero (k : Nat) : tSeries k 0 = 1 := tCoeff_zero k

theorem tSeries_eq_inv (k : Nat) :
    tSeries k = invCoeff (tDenom k (tSeries (k + 1))) := by
  apply fps_ext; intro n
  cases n with
  | zero =>
    simp [tSeries, tCoeff, invCoeff_zero, tDenom_zero, rat_inv_one]
  | succ n =>
    simp [tSeries, tCoeff]
    apply invCoeff_congr
    intro m hm
    apply tDenom_congr
    intro d hd
    have : d ≤ n := by omega
    simp [tSeries, this]

theorem tSeries_equation (k : Nat) :
    mul (tSeries k) (tDenom k (tSeries (k + 1))) = one := by
  rw [tSeries_eq_inv, mul_comm]
  exact mul_invCoeff _ (tDenom_ne k _)

theorem tSeries_unique (W : Nat → FPS)
    (hconst : ∀ k, W k 0 = 1)
    (heq : ∀ k, mul (W k) (tDenom k (W (k + 1))) = one) :
    ∀ n k, W k n = tSeries k n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k
    cases n with
    | zero =>
      rw [hconst, tSeries_zero]
    | succ n =>
      have hW : W k = invCoeff (tDenom k (W (k + 1))) := by
        have := inv_unique (tDenom k (W (k + 1))) (W k) (tDenom_ne k _) (by
          rw [mul_comm]; exact heq k)
        exact this
      rw [hW, tSeries_eq_inv]
      apply invCoeff_congr
      intro m hm
      apply tDenom_congr
      intro d hd
      exact ih d (by omega) (k + 1)

theorem tFun_eq_tSeries (k n : Nat) : tFun k n = tSeries k n := by
  refine tSeries_unique tFun tFun_zero ?_ n k
  intro j
  simpa [tDenom] using tFun_equation j

/-- The continued fraction defined by `T(k) = 1 / (1 - ρ_k T(k+1))`
satisfies the corrected generating-function identity. -/
theorem gladkovskii_continued_fraction (n : Nat) :
    mul (tSeries 0) (invCoeff (dLin 1)) n = a (n + 1) := by
  have ht : tSeries 0 = tFun 0 :=
    fps_ext fun m => (tFun_eq_tSeries 0 m).symm
  rw [ht, gladkovskii_old_offset]

/-! ### Equivalence with the OEIS formula for `T` -/

/-- `α_k = (k+1)(k+2) x^2`. -/
def alpha (k : Nat) : FPS :=
  smul ((((k + 1) * (k + 2) : Nat) : Rat)) (mul X X)

theorem two_lam (k : Nat) :
    (2 : Rat) * lam (k + 1) = ((((k + 1) * (k + 2) : Nat) : Rat)) := by
  simp [lam]
  have h : (2 : Rat) * (2 : Rat)⁻¹ = 1 := rat_two_mul_inv
  grind

theorem alpha_eq (k : Nat) :
    alpha k = smul 2 (smul (lam (k + 1)) (mul X X)) := by
  apply fps_ext; intro n
  simp [alpha, smul]
  have h := two_lam k
  grind

theorem alpha_zero (k : Nat) : alpha k 0 = 0 := by
  simp [alpha, smul, mul, sumTo, X]

/-- `2 d_{k+1} d_{k+2}`. -/
def twoD (k : Nat) : FPS :=
  smul 2 (mul (dLin (k + 1)) (dLin (k + 2)))

theorem dLin_prod_zero (k : Nat) :
    mul (dLin (k + 1)) (dLin (k + 2)) 0 = 1 := by
  simp [mul, sumTo, dLin_zero]

theorem twoD_zero (k : Nat) : twoD k 0 = 2 := by
  simp [twoD, smul, dLin_prod_zero]

theorem twoD_ne (k : Nat) : twoD k 0 ≠ 0 := by
  rw [twoD_zero]
  exact rat_two_ne_zero

/-- The denominator appearing in the OEIS formula, `α - 2 d1 d2 / Tnext`. -/
def oeisDen (k : Nat) (Tnext : FPS) : FPS :=
  sub (alpha k) (mul (twoD k) (invCoeff Tnext))

theorem oeisDen_zero (k : Nat) (Tnext : FPS) (hT : Tnext 0 = 1) :
    oeisDen k Tnext 0 = -2 := by
  have hinv : invCoeff Tnext 0 = 1 := by
    simp [invCoeff_zero, hT, rat_inv_one]
  simp [oeisDen, sub, add, neg, alpha_zero, mul, sumTo, twoD_zero, hinv]
  grind

theorem oeisDen_ne (k : Nat) (Tnext : FPS) (hT : Tnext 0 = 1) :
    oeisDen k Tnext 0 ≠ 0 := by
  rw [oeisDen_zero k Tnext hT]
  exact rat_neg_two_ne_zero

/-- The OEIS expression for one step of the continued fraction. -/
def oeisExpr (k : Nat) (Tnext : FPS) : FPS :=
  sub one (mul (alpha k) (invCoeff (oeisDen k Tnext)))

theorem tSeries_ne (k : Nat) : tSeries k 0 ≠ 0 := by
  simp [tSeries_zero]

theorem rat_inv_ne_zero {a : Rat} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have hc := Rat.mul_inv_cancel a ha
  rw [h, Rat.mul_zero] at hc
  exact rat_zero_ne_one hc

theorem invCoeff_ne (f : FPS) (hf : f 0 ≠ 0) : invCoeff f 0 ≠ 0 := by
  rw [invCoeff_zero]
  exact rat_inv_ne_zero hf

theorem invCoeff_invCoeff (f : FPS) (hf : f 0 ≠ 0) :
    invCoeff (invCoeff f) = f := by
  have h := invCoeff_mul f hf
  exact (inv_unique (invCoeff f) f (invCoeff_ne f hf) h).symm

theorem mul_const_ne (f g : FPS) (hf : f 0 ≠ 0) (hg : g 0 ≠ 0) :
    mul f g 0 ≠ 0 := by
  change sumTo (fun i => f i * g (0 - i)) 0 ≠ 0
  simp [sumTo]
  intro h
  cases Rat.mul_eq_zero.mp h with
  | inl h0 => exact hf h0
  | inr h0 => exact hg h0

theorem invCoeff_mul_series (f g : FPS) (hf : f 0 ≠ 0) (hg : g 0 ≠ 0) :
    invCoeff (mul f g) = mul (invCoeff f) (invCoeff g) := by
  symm
  apply inv_unique
  · exact mul_const_ne f g hf hg
  · calc
      mul (mul f g) (mul (invCoeff f) (invCoeff g))
          = mul f (mul g (mul (invCoeff f) (invCoeff g))) := by
            rw [mul_assoc]
      _ = mul f (mul (invCoeff f) (mul g (invCoeff g))) := by
            rw [← mul_assoc g, mul_comm g (invCoeff f), mul_assoc]
      _ = mul f (mul (invCoeff f) one) := by
            rw [mul_invCoeff g hg]
      _ = mul f (invCoeff f) := by rw [mul_one]
      _ = one := mul_invCoeff f hf

theorem two_ne : (2 : Rat) ≠ 0 := rat_two_ne_zero

theorem const_two_ne : (const 2) 0 ≠ 0 := by
  simp [const]

theorem mul_const_const (a b : Rat) : mul (const a) (const b) = const (a * b) := by
  apply fps_ext; intro n
  cases n with
  | zero =>
    simp [mul, sumTo, const]
  | succ n =>
    change sumTo (fun i => const a i * const b (n + 1 - i)) (n + 1) = 0
    apply sumTo_eq_zero
    intro i hi
    by_cases h0 : i = 0
    · have : n + 1 - i ≠ 0 := by omega
      simp [const, h0]
    · simp [const, h0]

theorem inv_const_two : invCoeff (const 2) = const ((2 : Rat)⁻¹) := by
  symm
  apply inv_unique _ _ const_two_ne
  rw [mul_const_const]
  have h : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ two_ne
  rw [h]
  rfl

/-- The OEIS step agrees with `1 / (1 - ρ_k Tnext)` whenever `Tnext(0) = 1`. -/
theorem twoD_eq_const_mul (k : Nat) :
    twoD k = mul (const 2) (mul (dLin (k + 1)) (dLin (k + 2))) := by
  rw [twoD, const_mul]

theorem inv_twoD (k : Nat) :
    invCoeff (twoD k) =
      mul (const ((2 : Rat)⁻¹))
        (mul (invCoeff (dLin (k + 1))) (invCoeff (dLin (k + 2)))) := by
  rw [twoD_eq_const_mul, invCoeff_mul_series _ _ const_two_ne
      (mul_const_ne _ _ (dLin_ne _) (dLin_ne _)),
    inv_const_two, invCoeff_mul_series _ _ (dLin_ne _) (dLin_ne _)]

theorem alpha_mul_inv_twoD (k : Nat) :
    mul (alpha k) (invCoeff (twoD k)) = rho k := by
  rw [alpha_eq, inv_twoD, rho]
  -- (2 * (λ X²)) * (const 2⁻¹ * invs)
  rw [mul_smul]
  have hconst :
      mul (const ((2 : Rat)⁻¹))
          (mul (invCoeff (dLin (k + 1))) (invCoeff (dLin (k + 2)))) =
        smul ((2 : Rat)⁻¹)
          (mul (invCoeff (dLin (k + 1))) (invCoeff (dLin (k + 2)))) :=
    const_mul _ _
  rw [hconst, mul_smul_right, smul_smul]
  have h2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ two_ne
  rw [h2, smul_one, smul_mul, mul_assoc, mul_assoc, ← smul_mul]

theorem rho_mul_eq (k : Nat) (Tnext : FPS) (hT : Tnext 0 ≠ 0) :
    mul (rho k) Tnext =
      mul (alpha k) (invCoeff (mul (twoD k) (invCoeff Tnext))) := by
  have hI : invCoeff Tnext 0 ≠ 0 := invCoeff_ne Tnext hT
  rw [invCoeff_mul_series _ _ (twoD_ne k) hI, invCoeff_invCoeff Tnext hT]
  rw [← mul_assoc, alpha_mul_inv_twoD]

/-- The OEIS step agrees with `1 / (1 - ρ_k Tnext)` whenever `Tnext(0) = 1`. -/
theorem oeisExpr_eq_inv (k : Nat) (Tnext : FPS) (hT : Tnext 0 = 1) :
    oeisExpr k Tnext = invCoeff (tDenom k Tnext) := by
  let A := alpha k
  let N := mul (twoD k) (invCoeff Tnext)
  let Den := oeisDen k Tnext
  have hTne : Tnext 0 ≠ 0 := by rw [hT]; exact rat_one_ne_zero
  have hN0 : N 0 ≠ 0 :=
    mul_const_ne _ _ (twoD_ne k) (invCoeff_ne Tnext hTne)
  have hDen : Den = sub A N := rfl
  -- N - A has constant term 2
  have hNA0 : sub N A 0 ≠ 0 := by
    simp [sub, add, neg, N, A, alpha_zero]
    -- N 0 = 2
    have hN : N 0 = 2 := by
      change mul (twoD k) (invCoeff Tnext) 0 = 2
      simp [mul, sumTo, twoD_zero, invCoeff_zero, hT, rat_inv_one]
    have hN' : mul (twoD k) (invCoeff Tnext) 0 = 2 := hN
    rw [hN']
    grind
  have hDenNeg : oeisDen k Tnext = neg (sub N A) := by
    apply fps_ext; intro n
    simp [oeisDen, sub, add, neg, A, N]
    grind
  have hInvNeg : invCoeff (oeisDen k Tnext) = neg (invCoeff (sub N A)) := by
    rw [hDenNeg]
    symm
    apply inv_unique
    · simp [neg]
      intro hz
      exact hNA0 (by
        have h := congrArg Neg.neg hz
        rw [Rat.neg_neg] at h
        -- h : sub N A 0 = -0
        grind)
    · rw [mul_neg, neg_mul]
      have hnn : neg (neg (mul (sub N A) (invCoeff (sub N A)))) =
          mul (sub N A) (invCoeff (sub N A)) :=
        fps_ext fun n => Rat.neg_neg _
      rw [hnn, mul_invCoeff _ hNA0]
  -- oeisExpr = 1 + A / (N - A) = N / (N - A)
  have hExpr :
      oeisExpr k Tnext = mul N (invCoeff (sub N A)) := by
    have hleft :
        oeisExpr k Tnext = add one (mul A (invCoeff (sub N A))) := by
      simp [oeisExpr, hInvNeg, A]
      apply fps_ext; intro n
      simp [sub, add, neg, mul_neg]
    rw [hleft]
    -- multiply both sides by (N - A) and cancel
    have hL : mul (add one (mul A (invCoeff (sub N A)))) (sub N A) = N := by
      rw [add_mul, one_mul, mul_assoc, invCoeff_mul _ hNA0, mul_one]
      apply fps_ext; intro n
      simp [sub, add, neg]
      grind
    have hR : mul (mul N (invCoeff (sub N A))) (sub N A) = N := by
      rw [mul_assoc, invCoeff_mul _ hNA0, mul_one]
    have hcancel :=
      congrArg (fun s => mul s (invCoeff (sub N A))) (hL.trans hR.symm)
    rw [mul_assoc, mul_assoc, mul_invCoeff _ hNA0, mul_one, mul_one] at hcancel
    exact hcancel
  have hρ : mul (rho k) Tnext = mul A (invCoeff N) :=
    rho_mul_eq k Tnext hTne
  have hNt : mul N (tDenom k Tnext) = sub N A := by
    rw [tDenom, hρ, mul_sub, mul_one]
    have hcancel : mul N (mul A (invCoeff N)) = A := by
      rw [← mul_assoc, mul_comm N A, mul_assoc, mul_invCoeff _ hN0, mul_one]
    rw [hcancel]
  have hmul : mul (oeisExpr k Tnext) (tDenom k Tnext) = one := by
    rw [hExpr, mul_assoc, mul_comm (invCoeff (sub N A)), ← mul_assoc, hNt,
      mul_comm, invCoeff_mul _ hNA0]
  rw [mul_comm] at hmul
  exact inv_unique _ _ (tDenom_ne k Tnext) hmul

theorem tSeries_oeis (k : Nat) :
    tSeries k = oeisExpr k (tSeries (k + 1)) := by
  rw [oeisExpr_eq_inv k (tSeries (k + 1)) (tSeries_zero (k + 1)), ← tSeries_eq_inv]

/-! ### The continued fraction defined by the OEIS recurrence -/

/-- Coefficients of the OEIS continued fraction. The value in degree `n + 1`
is unchanged if the next tail is replaced by its truncation through degree `n`. -/
def oeisCoeff (n k : Nat) : Rat :=
  match n with
  | 0 => 1
  | n + 1 =>
      oeisExpr k (fun d => if d ≤ n then oeisCoeff d (k + 1) else 0) (n + 1)
termination_by n
decreasing_by
  all_goals omega

/-- The continued fraction defined by the corrected OEIS formula for `T`. -/
def oeisT (k : Nat) : FPS := fun n => oeisCoeff n k

theorem oeisCoeff_zero (k : Nat) : oeisCoeff 0 k = 1 := by
  simp [oeisCoeff]

theorem oeisT_zero (k : Nat) : oeisT k 0 = 1 := oeisCoeff_zero k

theorem oeisTrunc_zero (n k : Nat) :
    (fun d => if d ≤ n then oeisCoeff d k else 0) 0 = 1 := by
  simp [oeisCoeff_zero]

/-- The OEIS recurrence produces the same series as `T(k) = 1 / (1 - ρ_k T(k+1))`. -/
theorem oeisT_eq_expr (k n : Nat) :
    oeisT k n = oeisExpr k (oeisT (k + 1)) n := by
  cases n with
  | zero =>
    rw [oeisT_zero, oeisExpr_eq_inv k (oeisT (k + 1)) (oeisT_zero (k + 1)),
      invCoeff_zero, tDenom_zero, rat_inv_one]
  | succ n =>
    simp [oeisT, oeisCoeff]
    have ht := oeisTrunc_zero n (k + 1)
    rw [oeisExpr_eq_inv k _ ht,
      oeisExpr_eq_inv k (oeisT (k + 1)) (oeisT_zero (k + 1))]
    apply invCoeff_congr
    intro m hm
    apply tDenom_congr
    intro d hd
    have hdle : d ≤ n := by omega
    simp [hdle, oeisT]

theorem oeisT_equation (k : Nat) :
    mul (oeisT k) (tDenom k (oeisT (k + 1))) = one := by
  have heq : oeisT k = oeisExpr k (oeisT (k + 1)) :=
    fps_ext (oeisT_eq_expr k)
  rw [heq, oeisExpr_eq_inv k (oeisT (k + 1)) (oeisT_zero (k + 1)), mul_comm]
  exact mul_invCoeff _ (tDenom_ne k _)

theorem oeisT_eq_tSeries (k n : Nat) : oeisT k n = tSeries k n :=
  tSeries_unique oeisT oeisT_zero oeisT_equation n k

/-- Corrected form of Gladkovskii's conjecture, old offset:
the OEIS continued fraction satisfies `∑ a(n+1) x^n = T(0) / (1 - 2x)`. -/
theorem gladkovskii_oeis (n : Nat) :
    mul (oeisT 0) (invCoeff (dLin 1)) n = a (n + 1) := by
  have ht : oeisT 0 = tSeries 0 :=
    fps_ext fun m => oeisT_eq_tSeries 0 m
  rw [ht, gladkovskii_continued_fraction]

/-- Corrected form of Gladkovskii's conjecture, current OEIS offset:
the ordinary generating function is `x T(0) / (1 - 2x)`. -/
theorem gladkovskii_conjecture (n : Nat) :
    (if n = 0 then (0 : Rat) else mul (oeisT 0) (invCoeff (dLin 1)) (n - 1)) =
      a n := by
  cases n with
  | zero => simp [a_zero]
  | succ n =>
    simp [gladkovskii_oeis]

end A131178


