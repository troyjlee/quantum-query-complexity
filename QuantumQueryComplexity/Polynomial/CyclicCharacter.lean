import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

set_option linter.style.header false
set_option autoImplicit false

/-!
# The standard character of `ℤ/q` and the cyclic absolute value

`zcyc u = min(u, q - u)` is the cyclic absolute value on `ℤ/q`. The chord of the standard character
`χ(u) = e^{2πi u / q}` is comparable to it (`norm_one_sub_stdAddChar_le`,
`le_norm_one_sub_stdAddChar`):

  `4 |u|_q / q ≤ |1 - χ(u)| ≤ 2π |u|_q / q`.

The elementary facts `norm_stdAddChar`, `star_stdAddChar` and `stdAddChar_sum` are in the namespace
`CyclicCharacter`, because downstream libraries have lemmas of the same short names.
-/

namespace QuantumQueryComplexity

noncomputable section

variable {q : ℕ} [NeZero q]

/-! ## The cyclic absolute value and the characters -/

/-- The cyclic absolute value `|u|_q = min(u, q - u)` on `ℤ/q`. -/
def zcyc (u : ZMod q) : ℕ := min u.val (q - u.val)

theorem zcyc_eq_natAbs (u : ZMod q) : zcyc u = u.valMinAbs.natAbs :=
  (ZMod.valMinAbs_natAbs_eq_min u).symm

theorem zcyc_neg (u : ZMod q) : zcyc (-u) = zcyc u := by
  rw [zcyc_eq_natAbs, zcyc_eq_natAbs, ZMod.natAbs_valMinAbs_neg]

theorem zcyc_add_le (u v : ZMod q) : zcyc (u + v) ≤ zcyc u + zcyc v := by
  rw [zcyc_eq_natAbs, zcyc_eq_natAbs, zcyc_eq_natAbs]
  exact (ZMod.natAbs_valMinAbs_add_le u v).trans (Int.natAbs_add_le _ _)

theorem zcyc_sub_le (u v : ZMod q) : zcyc (u - v) ≤ zcyc u + zcyc v := by
  rw [sub_eq_add_neg, ← zcyc_neg v]
  exact zcyc_add_le u (-v)

omit [NeZero q] in
theorem zcyc_natCast_le (n : ℕ) : zcyc ((n : ℕ) : ZMod q) ≤ n :=
  (min_le_left _ _).trans ((ZMod.val_natCast q n).le.trans (Nat.mod_le n q))

/-- The character of the minimal representative. -/
theorem stdAddChar_eq_exp (u : ZMod q) :
    (ZMod.stdAddChar u : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * (u.valMinAbs : ℝ) / q : ℝ) : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := q) u.valMinAbs
  rw [ZMod.coe_valMinAbs] at h
  rw [h]
  congr 1
  push_cast
  ring

namespace CyclicCharacter

/-- Characters have modulus one. -/
theorem norm_stdAddChar (u : ZMod q) : ‖(ZMod.stdAddChar u : ℂ)‖ = 1 := by
  rw [stdAddChar_eq_exp, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Conjugating a character negates its argument. -/
theorem star_stdAddChar (u : ZMod q) :
    star (ZMod.stdAddChar u : ℂ) = ZMod.stdAddChar (-u) := by
  rw [AddChar.map_neg_eq_inv, Complex.star_def, Complex.inv_def]
  have h := norm_stdAddChar u
  simp [Complex.normSq_eq_norm_sq, h]

end CyclicCharacter

theorem abs_valMinAbs (u : ZMod q) : |((u.valMinAbs : ℤ) : ℝ)| = (zcyc u : ℝ) := by
  rw [zcyc_eq_natAbs, Nat.cast_natAbs, Int.cast_abs]

/-- `|1 - χ(u)| ≤ 2π |u|_q / q`. -/
theorem norm_one_sub_stdAddChar_le (u : ZMod q) :
    ‖1 - (ZMod.stdAddChar u : ℂ)‖ ≤ 2 * Real.pi * (zcyc u : ℝ) / q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [norm_sub_rev, stdAddChar_eq_exp]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hq, abs_valMinAbs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- `|1 - χ(u)| ≥ 4 |u|_q / q`. -/
theorem le_norm_one_sub_stdAddChar (u : ZMod q) :
    4 * (zcyc u : ℝ) / q ≤ ‖1 - (ZMod.stdAddChar u : ℂ)‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hpi := Real.pi_pos
  rw [norm_sub_rev, stdAddChar_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_two]
  set z : ℝ := ((u.valMinAbs : ℤ) : ℝ) with hz
  have habs : |2 * Real.pi * z / q / 2| = Real.pi * (zcyc u : ℝ) / q := by
    rw [show 2 * Real.pi * z / q / 2 = Real.pi * z / q by ring, abs_div, abs_mul, abs_of_pos hq,
      abs_of_pos hpi, abs_valMinAbs]
  have hle : 2 * (zcyc u : ℝ) ≤ q := by
    have hv : u.val < q := ZMod.val_lt u
    have : 2 * zcyc u ≤ q := by
      unfold zcyc
      omega
    exact_mod_cast this
  have hhalf : |2 * Real.pi * z / q / 2| ≤ Real.pi / 2 := by
    rw [habs, div_le_div_iff₀ hq (by norm_num)]
    nlinarith
  have hsin := Real.mul_abs_le_abs_sin hhalf
  rw [habs] at hsin
  have heq : 2 / Real.pi * (Real.pi * (zcyc u : ℝ) / q) = 2 * (zcyc u : ℝ) / q := by
    field_simp
  rw [heq] at hsin
  calc 4 * (zcyc u : ℝ) / q = 2 * (2 * (zcyc u : ℝ) / q) := by ring
    _ ≤ _ := by linarith

namespace CyclicCharacter

/-- The character of a sum. -/
theorem stdAddChar_sum {α : Type*} (s : Finset α) (f : α → ZMod q) :
    (ZMod.stdAddChar (∑ j ∈ s, f j) : ℂ) = ∏ j ∈ s, (ZMod.stdAddChar (f j) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

end CyclicCharacter

/-- Orthogonality on `ℤ/q`. -/
theorem sum_stdAddChar_mul (b : ZMod q) :
    ∑ x : ZMod q, (ZMod.stdAddChar (b * x) : ℂ) = if b = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod q) (ψ := (ZMod.stdAddChar : AddChar (ZMod q) ℂ)) b
    (ZMod.isPrimitive_stdAddChar q)
  rw [ZMod.card] at h
  simp only [mul_comm b]
  rw [h]
  split_ifs <;> simp

end

end QuantumQueryComplexity
