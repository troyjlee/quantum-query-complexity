import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

set_option linter.style.header false
set_option autoImplicit false

/-!
# The overlap of a product distribution with its translates

Let `f, g ≥ 0` be the square roots of two laws on a finite type. If two unit-modulus observations
`z false, z true` have means `μ_b` under `f²` and `μ'_b` under `g²`, with
`μ_b - μ'_b = (1 - u_b) / B` for both `b`, then the affinity `∑ f g` is at most
`exp(-(|1 - u_false|² + |1 - u_true|²) / (16 B²))` (`affinity_le_of_moments`): a difference of
means is at most the `ℓ¹` distance of the laws (`moment_le`), whose square is at most
`8 (1 - ∑ f g)` (`tv_sq_le`).

For a product of laws the affinities multiply. On the event that the square root of the product
density at `ξ` is at most its value at `ξ - u`, the mass is at most the affinity
(`ambiguous_mass_le`), which gives the **overlap test** (`product_overlap_test`): if every factor
has the two character means `1 / B`, then

  `mass {ξ | F(ξ) ≤ F(ξ - u)} ≤ exp(-(∑_e |1 - χ_false(u_e)|² + |1 - χ_true(u_e)|²) / (16 B²))`.

`affinity_le_of_moments`, `tv_sq_le`, `moment_le` and `ambiguous_mass_le` generalize the lemmas of
the simple global minimum cut lower bound of `cut-query-complexity` (`Lower/PairLaw.lean`), where
`B = 3`.
-/

namespace QuantumQueryComplexity.ProductOverlap

noncomputable section

section Finite

variable {α : Type} [Fintype α]

/-- A difference of the means of a unit-modulus observation is at most the `ℓ¹` distance. -/
theorem moment_le (p r : α → ℝ) (z : α → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖(∑ i, (p i : ℂ) * z i) - ∑ i, (r i : ℂ) * z i‖ ≤ ∑ i, |p i - r i| := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, hz, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The squared `ℓ¹` distance of two laws is at most `8 (1 - affinity)`. -/
theorem tv_sq_le (f g : α → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : ∑ i, (f i) ^ 2 = 1) (hg : ∑ i, (g i) ^ 2 = 1) :
    (∑ i, |(f i) ^ 2 - (g i) ^ 2|) ^ 2 ≤ 8 * (1 - ∑ i, f i * g i) := by
  have hv (i : α) : |(f i) ^ 2 - (g i) ^ 2| = |f i - g i| * (f i + g i) := by
    rw [show (f i) ^ 2 - (g i) ^ 2 = (f i - g i) * (f i + g i) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (hf0 i) (hg0 i))]
  simp_rw [hv]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |f i - g i|)
    (fun i => f i + g i)
  have hm : (∑ i, |f i - g i| ^ 2) = 2 * (1 - ∑ i, f i * g i) := by
    simp_rw [sq_abs, show ∀ i, (f i - g i) ^ 2 = (f i) ^ 2 + (g i) ^ 2 - 2 * (f i * g i) by
      intro i; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hf, hg]
    ring
  have hp : (∑ i, (f i + g i) ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * (f i) ^ 2 + 2 * (g i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (f i - g i)]
      _ = 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf, hg]
        norm_num
  calc
    _ ≤ _ := hCS
    _ ≤ (∑ i, |f i - g i| ^ 2) * 4 :=
      mul_le_mul_of_nonneg_left hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [hm]; ring

/-- **The affinity from the means of two observations.** -/
theorem affinity_le_of_moments {B : ℝ} (hB : 0 < B) (f g : α → ℝ) (z : Bool → α → ℂ)
    (u : Bool → ℂ) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : ∑ i, (f i) ^ 2 = 1) (hg : ∑ i, (g i) ^ 2 = 1) (hz : ∀ b i, ‖z b i‖ = 1)
    (hm : ∀ b, (∑ i, (((f i) ^ 2 : ℝ) : ℂ) * z b i) -
      (∑ i, (((g i) ^ 2 : ℝ) : ℂ) * z b i) = (1 - u b) / (B : ℂ)) :
    (∑ i, f i * g i) ≤
      Real.exp (-(‖1 - u false‖ ^ 2 + ‖1 - u true‖ ^ 2) / (16 * B ^ 2)) := by
  set d := ∑ i, |(f i) ^ 2 - (g i) ^ 2| with hd
  have h (b : Bool) : ‖1 - u b‖ ≤ B * d := by
    have h' := moment_le (fun i => (f i) ^ 2) (fun i => (g i) ^ 2) (z b) (hz b)
    rw [hm b, norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le, div_le_iff₀ hB] at h'
    rw [mul_comm]
    exact h'
  have htv := tv_sq_le f g hf0 hg0 hf hg
  rw [← hd] at htv
  have hs (b : Bool) : ‖1 - u b‖ ^ 2 ≤ B ^ 2 * d ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h b) 2
  have hB2 : 0 < 16 * B ^ 2 := by positivity
  have hlin : ∑ i, f i * g i ≤ 1 + -(‖1 - u false‖ ^ 2 + ‖1 - u true‖ ^ 2) / (16 * B ^ 2) := by
    have h₁ : (‖1 - u false‖ ^ 2 + ‖1 - u true‖ ^ 2) / (16 * B ^ 2) ≤
        1 - ∑ i, f i * g i := by
      rw [div_le_iff₀ hB2]
      have h₂ : B ^ 2 * d ^ 2 ≤ B ^ 2 * (8 * (1 - ∑ i, f i * g i)) :=
        mul_le_mul_of_nonneg_left htv (by positivity)
      have := hs false
      have := hs true
      nlinarith
    rw [neg_div]
    linarith
  have hexp := Real.add_one_le_exp (-(‖1 - u false‖ ^ 2 + ‖1 - u true‖ ^ 2) / (16 * B ^ 2))
  linarith

/-- On the event `f ≤ g`, the mass `f²` is at most the affinity. -/
theorem ambiguous_mass_le (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, if f i ≤ g i then (f i) ^ 2 else 0) ≤ ∑ i, f i * g i := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · simpa [pow_two] using mul_le_mul_of_nonneg_left h (hf i)
  · exact mul_nonneg (hf i) (hg i)

end Finite

section Product

variable {P Y : Type} [Fintype P] [DecidableEq P] [Fintype Y] [AddCommGroup Y]

/-- **The overlap test for a product distribution.** Let `f ≥ 0` be the square root of a law on a
finite abelian group `Y` under which the characters `χ false`, `χ true` both have mean `1 / B`.
Under the product law on `P → Y` with square-root density `F(ξ) = ∏_e f(ξ_e)`, the event
`F(ξ) ≤ F(ξ - u)` has mass at most
`exp(-(∑_e |1 - χ_false(u_e)|² + |1 - χ_true(u_e)|²) / (16 B²))`. -/
theorem product_overlap_test {B : ℝ} (hB : 0 < B) (f : Y → ℝ) (χ : Bool → AddChar Y ℂ)
    (hf0 : ∀ y, 0 ≤ f y) (hf : ∑ y, f y ^ 2 = 1) (hχ : ∀ b y, ‖χ b y‖ = 1)
    (hm : ∀ b, ∑ y, ((f y ^ 2 : ℝ) : ℂ) * χ b y = 1 / (B : ℂ)) (u : P → Y) :
    ∑ ξ : P → Y, (if ∏ e, f (ξ e) ≤ ∏ e, f (ξ e - u e) then (∏ e, f (ξ e)) ^ 2 else 0) ≤
      Real.exp (-(∑ e, (‖1 - χ false (u e)‖ ^ 2 + ‖1 - χ true (u e)‖ ^ 2)) / (16 * B ^ 2)) := by
  have hone : ∀ e, ∑ y, f y * f (y - u e) ≤
      Real.exp (-(‖1 - χ false (u e)‖ ^ 2 + ‖1 - χ true (u e)‖ ^ 2) / (16 * B ^ 2)) := by
    intro e
    refine affinity_le_of_moments hB f (fun y => f (y - u e)) (fun b y => χ b y)
      (fun b => χ b (u e)) hf0 (fun y => hf0 _) hf ?_ hχ fun b => ?_
    · rw [← hf]
      exact Equiv.sum_comp (Equiv.subRight (u e)) (fun y => f y ^ 2)
    · have htr : ∑ y, ((f (y - u e) ^ 2 : ℝ) : ℂ) * χ b y = χ b (u e) * (1 / (B : ℂ)) := by
        rw [← hm b, Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight (u e)) _ _ fun y => ?_
        have e' : χ b y = χ b (u e) * χ b (y - u e) := by
          rw [← AddChar.map_add_eq_mul, add_sub_cancel]
        rw [Equiv.subRight_apply, e']
        ring
      rw [hm b, htr]
      ring
  calc ∑ ξ : P → Y, (if ∏ e, f (ξ e) ≤ ∏ e, f (ξ e - u e) then (∏ e, f (ξ e)) ^ 2 else 0)
      ≤ ∑ ξ : P → Y, (∏ e, f (ξ e)) * ∏ e, f (ξ e - u e) :=
        ambiguous_mass_le _ _ (fun ξ => Finset.prod_nonneg fun e _ => hf0 _)
          fun ξ => Finset.prod_nonneg fun e _ => hf0 _
    _ = ∑ ξ : P → Y, ∏ e, f (ξ e) * f (ξ e - u e) := by
        simp only [Finset.prod_mul_distrib]
    _ = ∏ e, ∑ y, f y * f (y - u e) :=
        (Fintype.prod_sum (fun e y => f y * f (y - u e))).symm
    _ ≤ ∏ e, Real.exp
          (-(‖1 - χ false (u e)‖ ^ 2 + ‖1 - χ true (u e)‖ ^ 2) / (16 * B ^ 2)) :=
        Finset.prod_le_prod₀
          (fun e _ => Finset.sum_nonneg fun y _ => mul_nonneg (hf0 _) (hf0 _))
          fun e _ => hone e
    _ = _ := by
        rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

end Product

end

end QuantumQueryComplexity.ProductOverlap
