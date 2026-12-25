/-!
Kernel proofs of the rational constants used in the formalization.
These replace compiler evaluation, so the main theorems depend only on
the standard Lean axioms.
-/

namespace A131178

theorem rat_one_ne_zero : (1 : Rat) ≠ 0 := by decide
theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := by decide
theorem rat_zero_ne_one : (0 : Rat) ≠ 1 := by decide
theorem rat_neg_two_ne_zero : (-2 : Rat) ≠ 0 := by decide

theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) rat_one_ne_zero
  rwa [Rat.one_mul] at h

theorem rat_two_mul_inv : (2 : Rat) * (2 : Rat)⁻¹ = 1 :=
  Rat.mul_inv_cancel _ rat_two_ne_zero

theorem rat_inv_two_mul : (2 : Rat)⁻¹ * 2 = 1 :=
  Rat.inv_mul_cancel _ rat_two_ne_zero

theorem rat_half_eq_inv_two : (1 / 2 : Rat) = (2 : Rat)⁻¹ := by
  change (1 : Rat) * (2 : Rat)⁻¹ = (2 : Rat)⁻¹
  exact Rat.one_mul _

theorem rat_half_mul_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [rat_half_eq_inv_two, rat_inv_two_mul]

theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by
  grind

theorem rat_one_mul_inv_one : (1 : Rat) * (1 : Rat)⁻¹ = 1 :=
  Rat.mul_inv_cancel _ rat_one_ne_zero

end A131178
