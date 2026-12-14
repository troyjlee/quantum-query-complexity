import QuantumQueryComplexity.Polynomial.CyclicCharacter
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

set_option linter.style.header false
set_option autoImplicit false

/-!
# Mixed differences of functions with few large frequencies on a finite torus

Let `p : (ℤ/q)^κ → ℂ` be bounded by one and let `m = |κ|`. Write `|u|_q = min(u, q - u)` (`zcyc`).
If every frequency of `p` with a nonzero Fourier coefficient has at most `m / 2` coordinates with
`|u_i|_q > ⌊q / 2¹⁶⌋`, then the normalized alternating sum over the Boolean cube is at most `4⁻ᵐ`
(`norm_altSum_le`):

  `|2⁻ᵐ ∑_{S ⊆ κ} (-1)^{|S|} p(1_S)| ≤ 4⁻ᵐ`.

Equivalently (`exists_large_frequency`), a larger alternating sum forces a frequency with more
than `m / 2` large coordinates. The modulus `q ≥ 2` is arbitrary.

**Proof.** The alternating sum is the pairing of `p` with the product of the signed measure
`ν = (δ₀ - δ₁) / 2`. On one coordinate split `ν = ν_lo + ν_hi`, where `ν_lo` is the difference
quotient of the kernel `P = D_{2b} D_b / (q |I_b|)`, `D_r(x) = ∑_{|a|_q ≤ r} χ(a x)`,
`b = ⌊q / 2¹⁶⌋`. The Fourier transform of `P` is one on `|u|_q ≤ b`, so that of `ν_hi` vanishes
there; and Cauchy–Schwarz and Parseval give `‖ν_lo‖₁ ≤ 1/128`, `‖ν_hi‖₁ ≤ 2`. In the expansion of
`(ν_lo + ν_hi)^{⊗κ}` a term with more than `m / 2` factors `ν_hi` annihilates every frequency of
`p`; the other at most `2ᵐ` terms have total variation at most `(2/128)^{m/2} = 8⁻ᵐ`.
-/

namespace QuantumQueryComplexity

noncomputable section

open Finset CyclicCharacter

variable {q : ℕ} [NeZero q]

/-! ## Character sums over sets of frequencies -/

/-- **Parseval** for a character sum over a set of frequencies. -/
theorem sum_normSq_charSum (A : Finset (ZMod q)) (c : ZMod q → ℂ) :
    ∑ x : ZMod q, ‖∑ a ∈ A, c a * (ZMod.stdAddChar (a * x) : ℂ)‖ ^ 2 =
      q * ∑ a ∈ A, ‖c a‖ ^ 2 := by
  have key : ∀ x : ZMod q, ((‖∑ a ∈ A, c a * (ZMod.stdAddChar (a * x) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ a' ∈ A, (c a * star (c a')) * (ZMod.stdAddChar ((a - a') * x) : ℂ) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    have h : (ZMod.stdAddChar ((a - a') * x) : ℂ) =
        ZMod.stdAddChar (a * x) * star (ZMod.stdAddChar (a' * x) : ℂ) := by
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [h, map_mul (starRingEnd ℂ)]
    simp only [Complex.star_def]
    ring
  apply Complex.ofReal_injective
  push_cast
  have key' := key
  push_cast at key'
  simp only [key']
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_stdAddChar_mul, sub_eq_zero]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
    have : c a * star (c a) = ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this]
    push_cast
    ring
  · intro a' _ ha'
    rw [ite_eq_right (Ne.symm ha'), mul_zero]
  · intro h
    exact absurd ha h

/-- The frequencies with cyclic absolute value at most `r`. -/
def cycBall (r : ℕ) : Finset (ZMod q) := Finset.univ.filter fun a => zcyc a ≤ r

@[simp] theorem mem_cycBall {r : ℕ} {a : ZMod q} : a ∈ cycBall r ↔ zcyc a ≤ r := by
  simp [cycBall]

theorem card_cycBall_le (r : ℕ) : (cycBall (q := q) r).card ≤ 2 * r + 1 := by
  have hsub : cycBall (q := q) r ⊆
      (Finset.Icc (-(r : ℤ)) r).image (fun z : ℤ => ((z : ℤ) : ZMod q)) := by
    intro a ha
    rw [mem_cycBall, zcyc_eq_natAbs] at ha
    refine Finset.mem_image.mpr ⟨a.valMinAbs, ?_, ZMod.coe_valMinAbs a⟩
    rw [Finset.mem_Icc]
    omega
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

theorem le_card_cycBall {r : ℕ} (hr : r < q) : r + 1 ≤ (cycBall (q := q) r).card := by
  have hinj : Set.InjOn (fun n : ℕ => ((n : ℕ) : ZMod q)) (Finset.range (r + 1)) := by
    intro n hn n' hn' h
    rw [Finset.coe_range, Set.mem_Iio] at hn hn'
    have h' := congrArg ZMod.val h
    simp only at h'
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h'
  have hcard := Finset.card_image_of_injOn hinj
  rw [Finset.card_range] at hcard
  rw [← hcard]
  refine Finset.card_le_card fun a ha => ?_
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
  rw [mem_cycBall]
  exact (zcyc_natCast_le n).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

/-- The Dirichlet sum of a ball of frequencies. -/
def dirSum (r : ℕ) (x : ZMod q) : ℂ := ∑ a ∈ cycBall r, (ZMod.stdAddChar (a * x) : ℂ)

theorem sum_normSq_dirSum (r : ℕ) :
    ∑ x : ZMod q, ‖dirSum r x‖ ^ 2 = q * (cycBall (q := q) r).card := by
  have h := sum_normSq_charSum (cycBall (q := q) r) (fun _ => 1)
  simpa [dirSum] using h

theorem sum_normSq_dirSum_diff (r : ℕ) :
    ∑ x : ZMod q, ‖dirSum r x - dirSum r (x - 1)‖ ^ 2 ≤
      q * ((cycBall (q := q) r).card * (2 * Real.pi * r / q) ^ 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hpt : ∀ x : ZMod q, dirSum r x - dirSum r (x - 1) =
      ∑ a ∈ cycBall r, (1 - (ZMod.stdAddChar (-a) : ℂ)) * (ZMod.stdAddChar (a * x) : ℂ) := by
    intro x
    rw [dirSum, dirSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : (ZMod.stdAddChar (a * (x - 1)) : ℂ) =
        ZMod.stdAddChar (-a) * ZMod.stdAddChar (a * x) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [h]
    ring
  simp only [hpt]
  rw [sum_normSq_charSum]
  refine mul_le_mul_of_nonneg_left ?_ hq.le
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_one_sub_stdAddChar_le (-a)).trans ?_) 2
  rw [zcyc_neg]
  have : (zcyc a : ℝ) ≤ r := by exact_mod_cast mem_cycBall.mp ha
  gcongr

/-! ## The one-coordinate kernel -/

/-- The kernel `P = D_{2b} D_b / (q |I_b|)`. -/
def torusKernel (b : ℕ) (x : ZMod q) : ℂ :=
  ((q : ℂ) * (cycBall (q := q) b).card)⁻¹ * (dirSum (2 * b) x * dirSum b x)

/-- **The multiplier of the kernel is one on `|u|_q ≤ b`.** -/
theorem sum_torusKernel_mul {b : ℕ} (hb : b < q) {u : ZMod q} (hu : zcyc u ≤ b) :
    ∑ x, torusKernel b x * (ZMod.stdAddChar (u * x) : ℂ) = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hcard : ((cycBall (q := q) b).card : ℂ) ≠ 0 := by
    have := le_card_cycBall hb
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ x : ZMod q, torusKernel b x * (ZMod.stdAddChar (u * x) : ℂ) =
      ((q : ℂ) * (cycBall (q := q) b).card)⁻¹ * ∑ c ∈ cycBall b, ∑ a ∈ cycBall (2 * b),
        (ZMod.stdAddChar ((a + c + u) * x) : ℂ) := by
    intro x
    rw [torusKernel, dirSum, dirSum, mul_assoc, Finset.sum_mul_sum, Finset.sum_comm,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [hpt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hin : ∀ c ∈ cycBall (q := q) b, ∑ x : ZMod q, ∑ a ∈ cycBall (2 * b),
      (ZMod.stdAddChar ((a + c + u) * x) : ℂ) = q := by
    intro c hc
    rw [Finset.sum_comm]
    simp only [sum_stdAddChar_mul]
    rw [Finset.sum_eq_single (-(c + u))]
    · rw [ite_eq_left (by ring)]
    · intro a _ ha
      refine ite_eq_right fun h => ha ?_
      rw [add_assoc] at h
      exact eq_neg_of_add_eq_zero_left h
    · intro h
      refine absurd ?_ h
      rw [mem_cycBall, zcyc_neg]
      have := zcyc_add_le c u
      have := mem_cycBall.mp hc
      omega
  rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul, mul_comm (q : ℂ)]
  exact inv_mul_cancel₀ (mul_ne_zero hcard hq)

/-- **The kernel moves little under a unit shift**: `∑ |P(x) - P(x - 1)| ≤ 12 π b / q`. -/
theorem sum_norm_torusKernel_diff {b : ℕ} (hb : b < q) :
    ∑ x : ZMod q, ‖torusKernel b x - torusKernel b (x - 1)‖ ≤ 12 * Real.pi * b / q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hpi := Real.pi_pos
  set B : ℝ := ((cycBall (q := q) b).card : ℝ) with hB
  have hBpos : 0 < B := by
    have := le_card_cycBall hb
    have : 0 < (cycBall (q := q) b).card := by omega
    rw [hB]
    exact_mod_cast this
  have hA : ((cycBall (q := q) (2 * b)).card : ℝ) ≤ 4 * B := by
    have h₁ := card_cycBall_le (q := q) (2 * b)
    have h₂ := le_card_cycBall hb
    have h₃ : (cycBall (q := q) (2 * b)).card ≤ 4 * (cycBall (q := q) b).card := by omega
    rw [hB]
    exact_mod_cast h₃
  set r : ℝ := Real.sqrt (q * B) with hr
  have hr2 : r ^ 2 = q * B := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hpt : ∀ x : ZMod q, ‖torusKernel b x - torusKernel b (x - 1)‖ ≤
      (q * B)⁻¹ * (‖dirSum (2 * b) x - dirSum (2 * b) (x - 1)‖ * ‖dirSum b x‖ +
        ‖dirSum (2 * b) (x - 1)‖ * ‖dirSum b x - dirSum b (x - 1)‖) := by
    intro x
    have e : torusKernel b x - torusKernel b (x - 1) =
        ((q : ℂ) * (cycBall (q := q) b).card)⁻¹ *
          ((dirSum (2 * b) x - dirSum (2 * b) (x - 1)) * dirSum b x +
            dirSum (2 * b) (x - 1) * (dirSum b x - dirSum b (x - 1))) := by
      rw [torusKernel, torusKernel]
      ring
    have hn : ‖((q : ℂ) * (cycBall (q := q) b).card)⁻¹‖ = (q * B)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [e, norm_mul, hn]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul, norm_mul]
  have hshift : ∑ x : ZMod q, ‖dirSum (2 * b) (x - 1)‖ ^ 2 =
      ∑ x : ZMod q, ‖dirSum (2 * b) x‖ ^ 2 :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod q)) (fun x => ‖dirSum (2 * b) x‖ ^ 2)
  have h₁ : Real.sqrt (∑ x : ZMod q, ‖dirSum (2 * b) x - dirSum (2 * b) (x - 1)‖ ^ 2) ≤
      2 * r * (4 * Real.pi * b / q) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (sum_normSq_dirSum_diff (2 * b)).trans ?_⟩
    have e : (2 * r * (4 * Real.pi * b / q)) ^ 2 =
        q * ((4 * B) * (2 * Real.pi * ((2 * b : ℕ) : ℝ) / q) ^ 2) := by
      rw [mul_pow, mul_pow, hr2]
      push_cast
      ring
    rw [e]
    gcongr
  have h₂ : Real.sqrt (∑ x : ZMod q, ‖dirSum b x‖ ^ 2) ≤ r := by
    rw [sum_normSq_dirSum]
  have h₃ : Real.sqrt (∑ x : ZMod q, ‖dirSum (2 * b) (x - 1)‖ ^ 2) ≤ 2 * r := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hshift, sum_normSq_dirSum, mul_pow, hr2]
    nlinarith
  have h₄ : Real.sqrt (∑ x : ZMod q, ‖dirSum b x - dirSum b (x - 1)‖ ^ 2) ≤
      r * (2 * Real.pi * b / q) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (sum_normSq_dirSum_diff b).trans (le_of_eq ?_)⟩
    rw [mul_pow, hr2, ← hB]
    ring
  have c₁ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun x : ZMod q => ‖dirSum (2 * b) x - dirSum (2 * b) (x - 1)‖) (fun x => ‖dirSum b x‖)
  have c₂ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun x : ZMod q => ‖dirSum (2 * b) (x - 1)‖) (fun x => ‖dirSum b x - dirSum b (x - 1)‖)
  have m₁ := mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)
  have m₂ := mul_le_mul h₃ h₄ (Real.sqrt_nonneg _) (by positivity)
  calc ∑ x : ZMod q, ‖torusKernel b x - torusKernel b (x - 1)‖
      ≤ ∑ x : ZMod q, (q * B)⁻¹ *
          (‖dirSum (2 * b) x - dirSum (2 * b) (x - 1)‖ * ‖dirSum b x‖ +
            ‖dirSum (2 * b) (x - 1)‖ * ‖dirSum b x - dirSum b (x - 1)‖) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = (q * B)⁻¹ *
          (∑ x : ZMod q, ‖dirSum (2 * b) x - dirSum (2 * b) (x - 1)‖ * ‖dirSum b x‖ +
            ∑ x : ZMod q, ‖dirSum (2 * b) (x - 1)‖ * ‖dirSum b x - dirSum b (x - 1)‖) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (q * B)⁻¹ * (2 * r * (4 * Real.pi * b / q) * r + 2 * r * (r * (2 * Real.pi * b / q))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = 12 * Real.pi * b / q := by
        rw [← hr2]
        field_simp
        ring

/-! ## The split of `(δ₀ - δ₁) / 2` -/

/-- The signed measure `(δ₀ - δ₁) / 2`. -/
def diffMeas (x : ZMod q) : ℂ := ((if x = 0 then 1 else 0) - (if x = 1 then 1 else 0)) / 2

/-- Its low part: the difference quotient of the kernel. -/
def diffLo (b : ℕ) (x : ZMod q) : ℂ := (torusKernel b x - torusKernel b (x - 1)) / 2

/-- Its high part. -/
def diffHi (b : ℕ) (x : ZMod q) : ℂ := diffMeas x - diffLo b x

theorem diffHi_add_diffLo (b : ℕ) (x : ZMod q) : diffHi b x + diffLo b x = diffMeas x := by
  rw [diffHi, sub_add_cancel]

theorem sum_diffMeas_mul (u : ZMod q) :
    ∑ x, diffMeas x * (ZMod.stdAddChar (u * x) : ℂ) = (1 - ZMod.stdAddChar u) / 2 := by
  have h : ∀ x : ZMod q, diffMeas x * (ZMod.stdAddChar (u * x) : ℂ) =
      ((if x = 0 then (ZMod.stdAddChar (u * x) : ℂ) else 0) -
        (if x = 1 then (ZMod.stdAddChar (u * x) : ℂ) else 0)) / 2 := by
    intro x
    rw [diffMeas, div_mul_eq_mul_div, sub_mul]
    simp only [ite_mul, one_mul, zero_mul]
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp

/-- **The high part kills the small frequencies.** -/
theorem sum_diffHi_mul {b : ℕ} (hb : b < q) {u : ZMod q} (hu : zcyc u ≤ b) :
    ∑ x, diffHi b x * (ZMod.stdAddChar (u * x) : ℂ) = 0 := by
  have hP := sum_torusKernel_mul hb hu
  have hshift : ∑ x, torusKernel b (x - 1) * (ZMod.stdAddChar (u * x) : ℂ) =
      ZMod.stdAddChar u := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod q))]
    have h : ∀ x : ZMod q, torusKernel b (Equiv.addRight (1 : ZMod q) x - 1) *
        (ZMod.stdAddChar (u * Equiv.addRight (1 : ZMod q) x) : ℂ) =
        ZMod.stdAddChar u * (torusKernel b x * (ZMod.stdAddChar (u * x) : ℂ)) := by
      intro x
      rw [Equiv.coe_addRight, add_sub_cancel_right, mul_add, mul_one, AddChar.map_add_eq_mul]
      ring
    simp only [h]
    rw [← Finset.mul_sum, hP, mul_one]
  have h : ∀ x : ZMod q, diffHi b x * (ZMod.stdAddChar (u * x) : ℂ) =
      diffMeas x * (ZMod.stdAddChar (u * x) : ℂ) -
        (torusKernel b x * (ZMod.stdAddChar (u * x) : ℂ) -
          torusKernel b (x - 1) * (ZMod.stdAddChar (u * x) : ℂ)) / 2 := by
    intro x
    rw [diffHi, diffLo]
    ring
  simp only [h]
  rw [Finset.sum_sub_distrib, sum_diffMeas_mul, ← Finset.sum_div, Finset.sum_sub_distrib, hP,
    hshift, sub_self]

theorem sum_norm_diffMeas_le : ∑ x : ZMod q, ‖diffMeas x‖ ≤ 1 := by
  have h : ∀ x : ZMod q, ‖diffMeas x‖ ≤
      (if x = 0 then (1 / 2 : ℝ) else 0) + (if x = 1 then (1 / 2 : ℝ) else 0) := by
    intro x
    rw [diffMeas, norm_div, Complex.norm_ofNat]
    have h' : ‖(if x = 0 then (1 : ℂ) else 0) - (if x = 1 then 1 else 0)‖ ≤
        (if x = 0 then (1 : ℝ) else 0) + (if x = 1 then 1 else 0) := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      split_ifs <;> simp
    calc ‖(if x = 0 then (1 : ℂ) else 0) - (if x = 1 then 1 else 0)‖ / 2
        ≤ ((if x = 0 then (1 : ℝ) else 0) + (if x = 1 then 1 else 0)) / 2 := by gcongr
      _ = _ := by split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [Finset.sum_add_distrib]
  simp
  norm_num

/-- The cutoff frequency `⌊q / 2¹⁶⌋`. -/
def freqCut (q : ℕ) : ℕ := q / 2 ^ 16

theorem freqCut_lt : freqCut q < q :=
  Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne q)) (by norm_num)

theorem sum_norm_diffLo_le : ∑ x : ZMod q, ‖diffLo (freqCut q) x‖ ≤ 1 / 128 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h := sum_norm_torusKernel_diff (q := q) freqCut_lt
  have hb : (freqCut q : ℝ) / q ≤ 1 / 2 ^ 16 := by
    rw [div_le_div_iff₀ hq (by positivity)]
    have : freqCut q * 2 ^ 16 ≤ q := Nat.div_mul_le_self q (2 ^ 16)
    have h' : (freqCut q : ℝ) * 2 ^ 16 ≤ q := by exact_mod_cast this
    linarith
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have e : ∀ x : ZMod q, ‖diffLo (freqCut q) x‖ =
      ‖torusKernel (freqCut q) x - torusKernel (freqCut q) (x - 1)‖ / 2 := by
    intro x
    rw [diffLo, norm_div, Complex.norm_ofNat]
  simp only [e]
  rw [← Finset.sum_div]
  have h0 : (0 : ℝ) ≤ (freqCut q : ℝ) / q := by positivity
  have hle : 12 * Real.pi * (freqCut q : ℝ) / q ≤ 48 * (1 / 2 ^ 16) := by
    calc 12 * Real.pi * (freqCut q : ℝ) / q = 12 * Real.pi * ((freqCut q : ℝ) / q) := by ring
      _ ≤ 12 * 4 * (1 / 2 ^ 16) := by gcongr
      _ = _ := by norm_num
  calc (∑ x : ZMod q, ‖torusKernel (freqCut q) x - torusKernel (freqCut q) (x - 1)‖) / 2
      ≤ (48 * (1 / 2 ^ 16)) / 2 := by linarith
    _ ≤ 1 / 128 := by norm_num

theorem sum_norm_diffHi_le : ∑ x : ZMod q, ‖diffHi (freqCut q) x‖ ≤ 2 := by
  calc ∑ x : ZMod q, ‖diffHi (freqCut q) x‖
      ≤ ∑ x : ZMod q, (‖diffMeas x‖ + ‖diffLo (freqCut q) x‖) :=
        Finset.sum_le_sum fun x _ => norm_sub_le _ _
    _ ≤ 1 + 1 / 128 := by
        rw [Finset.sum_add_distrib]
        exact add_le_add sum_norm_diffMeas_le sum_norm_diffLo_le
    _ ≤ 2 := by norm_num

/-! ## The torus -/

section Torus

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The character of `(ℤ/q)^κ` with frequency `u`. -/
def torusChar (u x : κ → ZMod q) : ℂ := ZMod.stdAddChar (∑ i, u i * x i)

/-- The (unnormalized) Fourier coefficient of `p` at the frequency `u`. -/
def torusCoeff (p : (κ → ZMod q) → ℂ) (u : κ → ZMod q) : ℂ := ∑ x, p x * torusChar (-u) x

/-- The point of the Boolean cube with support `S`. -/
def boolPt (S : Finset κ) : κ → ZMod q := fun i => if i ∈ S then 1 else 0

/-- The normalized alternating sum of `p` over the Boolean cube. -/
def altSum (p : (κ → ZMod q) → ℂ) : ℂ :=
  ((2 : ℂ) ^ Fintype.card κ)⁻¹ * ∑ S : Finset κ, (-1) ^ S.card * p (boolPt S)

/-- The coordinates of `u` with cyclic absolute value above the cutoff `⌊q / 2¹⁶⌋`. -/
def largeFreq (u : κ → ZMod q) : Finset κ :=
  Finset.univ.filter fun i => freqCut q < zcyc (u i)

omit [DecidableEq κ] in
theorem torusChar_eq_prod (u x : κ → ZMod q) :
    torusChar u x = ∏ i, (ZMod.stdAddChar (u i * x i) : ℂ) := stdAddChar_sum _ _

omit [DecidableEq κ] in
theorem torusChar_add_left (u v x : κ → ZMod q) :
    torusChar (u + v) x = torusChar u x * torusChar v x := by
  simp only [torusChar, ← AddChar.map_add_eq_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq κ] in
theorem torusChar_comm (u x : κ → ZMod q) : torusChar u x = torusChar x u := by
  simp only [torusChar, mul_comm]

omit [DecidableEq κ] in
theorem torusChar_add_right (u x y : κ → ZMod q) :
    torusChar u (x + y) = torusChar u x * torusChar u y := by
  rw [torusChar_comm, torusChar_add_left, torusChar_comm x, torusChar_comm y]

omit [DecidableEq κ] in
@[simp] theorem torusChar_zero_left (x : κ → ZMod q) : torusChar 0 x = 1 := by
  simp [torusChar]

omit [DecidableEq κ] in
theorem norm_torusChar (u x : κ → ZMod q) : ‖torusChar u x‖ = 1 := norm_stdAddChar _

omit [DecidableEq κ] in
theorem star_torusChar (u x : κ → ZMod q) : star (torusChar u x) = torusChar (-u) x := by
  rw [torusChar, star_stdAddChar, torusChar]
  congr 1
  simp

/-- Orthogonality on the torus. -/
theorem sum_torusChar (u : κ → ZMod q) :
    ∑ x, torusChar u x = if u = 0 then (q : ℂ) ^ Fintype.card κ else 0 := by
  simp only [torusChar_eq_prod]
  rw [← Fintype.prod_sum (fun i (a : ZMod q) => (ZMod.stdAddChar (u i * a) : ℂ))]
  simp only [sum_stdAddChar_mul]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]
  simp [funext_iff]

/-- **Fourier inversion** on the torus. -/
theorem torusCoeff_inversion (p : (κ → ZMod q) → ℂ) (x : κ → ZMod q) :
    p x = ((q : ℂ) ^ Fintype.card κ)⁻¹ * ∑ u, torusCoeff p u * torusChar u x := by
  have hq : (q : ℂ) ^ Fintype.card κ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h : ∑ u, torusCoeff p u * torusChar u x = (q : ℂ) ^ Fintype.card κ * p x := by
    have hpt : ∀ u : κ → ZMod q, torusCoeff p u * torusChar u x =
        ∑ y, p y * torusChar (x - y) u := by
      intro u
      rw [torusCoeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc]
      congr 1
      rw [torusChar, torusChar, torusChar, ← AddChar.map_add_eq_mul]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.neg_apply, Pi.sub_apply]
      ring
    simp only [hpt]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_torusChar, sub_eq_zero]
    rw [Finset.sum_eq_single x]
    · rw [ite_eq_left rfl, mul_comm]
    · intro y _ hy
      rw [ite_eq_right (Ne.symm hy), mul_zero]
    · simp
  rw [h, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- A sum over the torus of a product of functions of the coordinates, against a character. -/
theorem sum_prod_mul_torusChar (f : κ → ZMod q → ℂ) (u : κ → ZMod q) :
    ∑ x : κ → ZMod q, (∏ i, f i (x i)) * torusChar u x =
      ∏ i, ∑ a, f i a * (ZMod.stdAddChar (u i * a) : ℂ) := by
  rw [Fintype.prod_sum (fun i (a : ZMod q) => f i a * (ZMod.stdAddChar (u i * a) : ℂ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [torusChar_eq_prod, Finset.prod_mul_distrib]

/-- The product of the difference measures is the alternating sum over the cube. -/
theorem altSum_eq (hq : 2 ≤ q) (p : (κ → ZMod q) → ℂ) :
    altSum p = ∑ x : κ → ZMod q, (∏ i, diffMeas (x i)) * p x := by
  have h10 : (1 : ZMod q) ≠ 0 := by
    intro h
    have h' := congrArg ZMod.val h
    rw [ZMod.val_zero, ← Nat.cast_one (R := ZMod q), ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hprod : ∀ x : κ → ZMod q, ∏ i, diffMeas (x i) =
      ((2 : ℂ) ^ Fintype.card κ)⁻¹ * ∑ S : Finset κ, (-1) ^ S.card *
        (if x = boolPt S then 1 else 0) := by
    intro x
    simp only [diffMeas]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_eq_inv_mul,
      Finset.prod_sub, Finset.powerset_univ]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_assoc]
    congr 1
    by_cases hx : x = boolPt S
    · rw [ite_eq_left hx, hx]
      have h₁ : ∏ i ∈ Finset.univ \ S, (if boolPt (q := q) S i = 0 then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have : i ∉ S := (Finset.mem_sdiff.mp hi).2
          simp [boolPt, this]
      have h₂ : ∏ i ∈ S, (if boolPt (q := q) S i = 1 then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [boolPt, hi]
      rw [h₁, h₂, one_mul]
    · rw [ite_eq_right hx]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      by_cases hS : i ∈ S
      · have : ∏ i ∈ S, (if x i = 1 then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero hS (ite_eq_right fun h => hi (by simp [boolPt, hS, h]))
        rw [this, mul_zero]
      · have : ∏ i ∈ Finset.univ \ S, (if x i = 0 then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hS⟩)
            (ite_eq_right fun h => hi (by simp [boolPt, hS, h]))
        rw [this, zero_mul]
  simp only [hprod, mul_assoc, ← Finset.mul_sum, altSum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum]
  simp

/-- **Mixed differences of functions with few large frequencies.** Let `q ≥ 2`, `m = |κ|`, and let
`p : (ℤ/q)^κ → ℂ` be bounded by one. If every frequency `u` with a nonzero Fourier coefficient has
at most `m / 2` coordinates with `|u_i|_q > ⌊q / 2¹⁶⌋`, then the normalized alternating sum of `p`
over the Boolean cube is at most `4⁻ᵐ` in modulus. -/
theorem norm_altSum_le (hq : 2 ≤ q) {p : (κ → ZMod q) → ℂ} (hp : ∀ x, ‖p x‖ ≤ 1)
    (hsupp : ∀ u, torusCoeff p u ≠ 0 → 2 * (largeFreq u).card ≤ Fintype.card κ) :
    ‖altSum p‖ ≤ (1 / 4 : ℝ) ^ Fintype.card κ := by
  set b := freqCut q with hb
  set m := Fintype.card κ with hm
  set T : Finset κ → ℂ := fun A => ∑ x : κ → ZMod q,
    ((∏ i ∈ A, diffHi b (x i)) * ∏ i ∈ Finset.univ \ A, diffLo b (x i)) * p x with hT
  have hsum : altSum p = ∑ A : Finset κ, T A := by
    rw [altSum_eq hq, hT]
    simp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [← Finset.powerset_univ, ← Finset.prod_add]
    exact Finset.prod_congr rfl fun i _ => (diffHi_add_diffLo b (x i)).symm
  have hsplit : ∀ (A : Finset κ) (F G : κ → ℂ),
      (∏ i ∈ A, F i) * ∏ i ∈ Finset.univ \ A, G i = ∏ i, if i ∈ A then F i else G i := by
    intro A F G
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    simp
  have hterm : ∀ A : Finset κ, ‖T A‖ ≤ (1 / 8 : ℝ) ^ m := by
    intro A
    by_cases hA : 2 * A.card ≤ m
    · -- few high factors: total variation
      have hAm : A.card ≤ m := by omega
      have h₁ : ‖T A‖ ≤ ∑ x : κ → ZMod q,
          ∏ i, (if i ∈ A then ‖diffHi b (x i)‖ else ‖diffLo b (x i)‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [hsplit A (fun i => diffHi b (x i)) (fun i => diffLo b (x i)), norm_mul, norm_prod]
        have hprod0 : 0 ≤ ∏ i, ‖if i ∈ A then diffHi b (x i) else diffLo b (x i)‖ :=
          Finset.prod_nonneg fun _ _ => norm_nonneg _
        refine (mul_le_of_le_one_right hprod0 (hp x)).trans (le_of_eq ?_)
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs <;> rfl
      have h₂ : ∑ x : κ → ZMod q,
          ∏ i, (if i ∈ A then ‖diffHi b (x i)‖ else ‖diffLo b (x i)‖) =
          ∏ i, ∑ a : ZMod q, (if i ∈ A then ‖diffHi b a‖ else ‖diffLo b a‖) :=
        (Fintype.prod_sum (fun i (a : ZMod q) =>
          if i ∈ A then ‖diffHi b a‖ else ‖diffLo b a‖)).symm
      have h₃ : ∏ i, ∑ a : ZMod q, (if i ∈ A then ‖diffHi b a‖ else ‖diffLo b a‖) ≤
          ∏ i, (if i ∈ A then (2 : ℝ) else 1 / 128) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun a _ => ?_) fun i _ => ?_
        · split_ifs <;> exact norm_nonneg _
        · split_ifs
          · exact sum_norm_diffHi_le
          · exact sum_norm_diffLo_le
      have h₄ : ∏ i, (if i ∈ A then (2 : ℝ) else 1 / 128) =
          2 ^ A.card * (1 / 128) ^ (m - A.card) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        congr 2
        rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have h₅ : (2 : ℝ) ^ A.card * (1 / 128) ^ (m - A.card) ≤ (1 / 8) ^ m := by
        have e₁ : ((1 : ℝ) / 128) ^ (m - A.card) = ((1 / 2) ^ 7) ^ (m - A.card) := by norm_num
        have e₂ : ((1 : ℝ) / 8) ^ m = ((1 / 2) ^ 3) ^ m := by norm_num
        rw [e₁, e₂, ← pow_mul, ← pow_mul]
        have hexp : A.card + 3 * m ≤ 7 * (m - A.card) := by omega
        calc (2 : ℝ) ^ A.card * (1 / 2) ^ (7 * (m - A.card))
            ≤ 2 ^ A.card * (1 / 2) ^ (A.card + 3 * m) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
          _ = (2 * (1 / 2)) ^ A.card * (1 / 2) ^ (3 * m) := by rw [pow_add, mul_pow]; ring
          _ = (1 / 2) ^ (3 * m) := by norm_num
      exact (h₁.trans (h₂.le.trans h₃)).trans (h₄.le.trans h₅)
    · -- many high factors: every frequency of `p` is annihilated
      have hzero : T A = 0 := by
        rw [hT]
        simp only
        have hpt : ∀ x : κ → ZMod q,
            ((∏ i ∈ A, diffHi b (x i)) * ∏ i ∈ Finset.univ \ A, diffLo b (x i)) * p x =
            ((q : ℂ) ^ Fintype.card κ)⁻¹ * ∑ u, torusCoeff p u *
              ((∏ i, (if i ∈ A then diffHi b else diffLo b) (x i)) * torusChar u x) := by
          intro x
          rw [hsplit A (fun i => diffHi b (x i)) (fun i => diffLo b (x i)),
            torusCoeff_inversion p x, mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          have e : (∏ i, if i ∈ A then diffHi b (x i) else diffLo b (x i)) =
              ∏ i, (if i ∈ A then diffHi b else diffLo b) (x i) :=
            Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
          rw [e]
          ring
        simp only [hpt]
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
        rw [← Finset.mul_sum]
        by_cases hu : torusCoeff p u = 0
        · rw [hu, zero_mul]
        · have hcard := hsupp u hu
          have hex : ∃ i ∈ A, i ∉ largeFreq u := by
            by_contra hno
            push Not at hno
            have := Finset.card_le_card (fun i hi => hno i hi : A ⊆ largeFreq u)
            omega
          obtain ⟨i, hiA, hi⟩ := hex
          have hsmall : zcyc (u i) ≤ b := by
            simpa [largeFreq, hb] using hi
          rw [sum_prod_mul_torusChar (fun i => if i ∈ A then diffHi b else diffLo b) u]
          refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
          rw [ite_eq_left hiA]
          exact sum_diffHi_mul freqCut_lt hsmall
      rw [hzero, norm_zero]
      positivity
  calc ‖altSum p‖ = ‖∑ A : Finset κ, T A‖ := by rw [hsum]
    _ ≤ ∑ A : Finset κ, ‖T A‖ := norm_sum_le _ _
    _ ≤ ∑ _A : Finset κ, (1 / 8 : ℝ) ^ m := Finset.sum_le_sum fun A _ => hterm A
    _ = (2 : ℝ) ^ m * (1 / 8) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast
        rfl
    _ = (1 / 4 : ℝ) ^ m := by rw [← mul_pow]; norm_num

/-- **A large mixed difference forces an expensive frequency.** If `p` is bounded by one and its
normalized alternating sum over the Boolean cube exceeds `4⁻ᵐ`, some frequency with a nonzero
coefficient has more than `m / 2` coordinates above the cutoff `⌊q / 2¹⁶⌋`. -/
theorem exists_large_frequency (hq : 2 ≤ q) {p : (κ → ZMod q) → ℂ} (hp : ∀ x, ‖p x‖ ≤ 1)
    (halt : (1 / 4 : ℝ) ^ Fintype.card κ < ‖altSum p‖) :
    ∃ u, torusCoeff p u ≠ 0 ∧ Fintype.card κ < 2 * (largeFreq u).card := by
  by_contra hno
  push Not at hno
  exact absurd (norm_altSum_le hq hp hno) (not_le.mpr halt)

omit [DecidableEq κ] in
/-- At a large coordinate the character is at distance at least `4 / 2¹⁶` from one. -/
theorem le_norm_of_mem_largeFreq {u : κ → ZMod q} {i : κ} (hi : i ∈ largeFreq u) :
    (4 / 2 ^ 16 : ℝ) ≤ ‖1 - (ZMod.stdAddChar (u i) : ℂ)‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlt : freqCut q < zcyc (u i) := by simpa [largeFreq] using hi
  refine le_trans ?_ (le_norm_one_sub_stdAddChar (u i))
  rw [div_le_div_iff₀ (by positivity) hq]
  have h : q < (freqCut q + 1) * 2 ^ 16 := by
    have := Nat.lt_div_mul_add (a := q) (b := 2 ^ 16) (by norm_num)
    rw [add_mul, one_mul]
    exact this
  have h' : q ≤ zcyc (u i) * 2 ^ 16 := h.le.trans (Nat.mul_le_mul_right _ hlt)
  have h'' : (q : ℝ) ≤ (zcyc (u i) : ℝ) * 2 ^ 16 := by exact_mod_cast h'
  linarith

end Torus

end

end QuantumQueryComplexity
