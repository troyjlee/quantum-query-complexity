import QuantumQueryComplexity.Polynomial.CyclicCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Matrix.Mul

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option autoImplicit false

/-!
# Factorized phase matrices with many large diagonal entries

Let `P_ij = χ(a_i · b_j)` with `a_i, b_j ∈ (ℤ/q)^r`, for any modulus `q ≥ 2`, prime or composite.
If the total off-diagonal energy `∑_{i≠j} |1 - P_ij|²` is at most `J m`, `m` the number of indices,
`J ≥ 1`, and at least `m / 2` diagonal entries are at distance at least `δ > 0` from `1`, then
`m ≤ (117760 / δ²) J (r log q + 1)` (`card_le_of_large_diagonals`). Only the **global** energy is
used, and nothing about the origin of the matrix.

The ingredients, stated for general use:

1. `exists_pow_far`: each nontrivial diagonal phase has a power `s ≤ C / |1 - P_ii|` that is at
   distance at least `√2` from `1`;
2. `decode_card_le`: if the amplified diagonal is far from `1` and the amplified upper triangle has
   small energy, then independent bits `b` can be recovered from `z = ∑ b_j s_j b_j ∈ (ℤ/q)^r` and
   a short error mask, read in order. The later bits act as a noise whose mean is removed by a unit
   constant (`noise_bound`). Counting messages gives at most `10 (r log q + 1)` indices;
3. `sum_min_mul_le`: from a bound on the energy of every subset to a weighted energy;
4. `exists_thinned`: some subset does at least as well as the mean of a product distribution.

These proofs come from the weighted global minimum cut lower bound of `cut-query-complexity`
(`Lower/PhaseDiameter.lean`), which can replace its copies by aliases when it updates its dependency
on this library.
-/

open scoped Matrix

namespace QuantumQueryComplexity.PhaseMatrix

open CyclicCharacter

noncomputable section

/-! ### Unit complex numbers -/

theorem sq_norm_one_sub {w : ℂ} (hw : ‖w‖ = 1) : ‖1 - w‖ ^ 2 = 2 - 2 * w.re := by
  have h : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this
    linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

theorem norm_one_sub_pow_le {z : ℂ} (hz : ‖z‖ = 1) (r : ℕ) :
    ‖1 - z ^ r‖ ≤ r * ‖1 - z‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
      have e : 1 - z ^ (r + 1) = (1 - z ^ r) + z ^ r * (1 - z) := by ring
      rw [e]
      calc ‖(1 - z ^ r) + z ^ r * (1 - z)‖
          ≤ ‖1 - z ^ r‖ + ‖z ^ r * (1 - z)‖ := norm_add_le _ _
        _ = ‖1 - z ^ r‖ + ‖1 - z‖ := by rw [norm_mul, norm_pow, hz, one_pow, one_mul]
        _ ≤ ((r + 1 : ℕ) : ℝ) * ‖1 - z‖ := by push_cast; linarith

/-- **Amplification.** A unit `z ≠ 1` has a power at distance at least `√2` from `1`, with exponent
at most `(3π/2) / |1 - z|`. -/
theorem exists_pow_far {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 ≤ ‖1 - z ^ r‖ ^ 2 ∧ (r : ℝ) ^ 2 * ‖1 - z‖ ^ 2 ≤ 23 := by
  set θ : ℝ := Complex.arg z with hθdef
  have hzexp : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at h
    simpa using h.symm
  have hθ0 : θ ≠ 0 := by
    intro h
    apply hz1
    rw [hzexp, h]
    simp
  have habs : 0 < |θ| := abs_pos.mpr hθ0
  have hπ : |θ| ≤ Real.pi := Complex.abs_arg_le_pi z
  set r : ℕ := ⌈Real.pi / (2 * |θ|)⌉₊ with hr
  have hr₁ : Real.pi / (2 * |θ|) ≤ r := Nat.le_ceil _
  have hr₂ : (r : ℝ) < Real.pi / (2 * |θ|) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hrθ₁ : Real.pi / 2 ≤ r * |θ| := by
    have h := mul_le_mul_of_nonneg_right hr₁ habs.le
    have e : Real.pi / (2 * |θ|) * |θ| = Real.pi / 2 := by field_simp
    linarith
  have hrθ₂ : r * |θ| ≤ Real.pi + Real.pi / 2 := by
    have h := mul_le_mul_of_nonneg_right hr₂.le habs.le
    have e : (Real.pi / (2 * |θ|) + 1) * |θ| = Real.pi / 2 + |θ| := by field_simp
    linarith
  have hr1 : 1 ≤ r := by
    have : 0 < Real.pi / (2 * |θ|) := by positivity
    exact Nat.ceil_pos.mpr this
  have hzr : z ^ r = Complex.exp (((r * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hzexp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnr : ‖z ^ r‖ = 1 := by rw [norm_pow, hz, one_pow]
  refine ⟨r, hr1, ?_, ?_⟩
  · rw [sq_norm_one_sub hnr, hzr, Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos (r * θ) = Real.cos (r * |θ|) := by
      rcases abs_cases θ with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h, mul_neg, Real.cos_neg]
    rw [hcos]
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hrθ₁ (by linarith)
    linarith
  · have hle : ‖1 - z‖ ≤ |θ| := by
      have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      have e : Complex.exp (Complex.I * (θ : ℂ)) = z := by rw [hzexp, mul_comm]
      rw [e, Real.norm_eq_abs, norm_sub_rev] at h
      exact h
    have hbound : (r : ℝ) * ‖1 - z‖ ≤ Real.pi + Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg r)).trans hrθ₂
    have hnn : 0 ≤ (r : ℝ) * ‖1 - z‖ := by positivity
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have : ((r : ℝ) * ‖1 - z‖) ^ 2 ≤ (Real.pi + Real.pi / 2) ^ 2 :=
      pow_le_pow_left₀ hnn hbound 2
    have hpi0 := Real.pi_pos
    nlinarith

/-- `1 - ∏ m_j ≤ Σ (1 - m_j)` for `m_j ∈ [0, 1]`. -/
theorem one_sub_prod_le {κ : Type} (s : Finset κ) (m : κ → ℝ)
    (h0 : ∀ j ∈ s, 0 ≤ m j) (h1 : ∀ j ∈ s, m j ≤ 1) :
    1 - ∏ j ∈ s, m j ≤ ∑ j ∈ s, (1 - m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ih' := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      have ha0 := h0 a (Finset.mem_insert_self _ _)
      have ha1 := h1 a (Finset.mem_insert_self _ _)
      have hP0 : 0 ≤ ∏ j ∈ s, m j :=
        Finset.prod_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj)
      have hP1 : ∏ j ∈ s, m j ≤ 1 :=
        Finset.prod_le_one₀ (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
          (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      nlinarith

/-- **The noise of the later bits.** For independent fair bits, the product of the unit factors
`a_j^{b_j}` (`j ∈ A`) is close in mean square to a unit constant `c`. -/
theorem noise_bound {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ → ℂ) (ha : ∀ j, ‖a j‖ = 1)
    (A : κ → Prop) [DecidablePred A] :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∑ b : κ → Bool, ‖(∏ j, if A j ∧ b j = true then a j else 1) - c‖ ^ 2 ≤
        2 ^ Fintype.card κ * ((1 / 2) * ∑ j, if A j then ‖1 - a j‖ ^ 2 else 0) := by
  set m : κ → ℂ := fun j => if A j then (1 + a j) / 2 else 1 with hm
  set μ : ℂ := ∏ j, m j with hμ
  have hsum : ∑ b : κ → Bool, (∏ j, if A j ∧ b j = true then a j else 1) =
      (2 : ℂ) ^ Fintype.card κ * μ := by
    have h := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset Bool))
      (fun j (β : Bool) => if A j ∧ β = true then a j else (1 : ℂ))
    rw [Fintype.piFinset_univ] at h
    rw [← h, hμ]
    have hc : (2 : ℂ) ^ Fintype.card κ = ∏ _j : κ, (2 : ℂ) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fintype.sum_bool, hm]
    by_cases hA : A j
    · simp [hA]
      ring
    · simp [hA]
      norm_num
  obtain ⟨c, hc1, hcμ⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ star c * μ = (‖μ‖ : ℂ) := by
    by_cases h0 : μ = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have hn : (‖μ‖ : ℂ) ≠ 0 := by simpa using h0
      refine ⟨μ / ‖μ‖, by simp [h0], ?_⟩
      have hstar : star μ * μ = (‖μ‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul']
      simp only [star_div₀, Complex.star_def, Complex.conj_ofReal] at hstar ⊢
      field_simp
      rw [hstar]
  refine ⟨c, hc1, ?_⟩
  have hunit : ∀ b : κ → Bool, ‖∏ j, if A j ∧ b j = true then a j else (1 : ℂ)‖ = 1 := by
    intro b
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs
    · exact ha j
    · simp
  have hpoint : ∀ x : ℂ, ‖x‖ = 1 → ‖x - c‖ ^ 2 = 2 - 2 * (star c * x).re := by
    intro x hx
    have hu : ‖star c * x‖ = 1 := by rw [norm_mul, norm_star, hc1, hx, one_mul]
    rw [← sq_norm_one_sub hu]
    have e : 1 - star c * x = star c * (c - x) := by
      rw [mul_sub]
      have : star c * c = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hc1]
        simp
      rw [this]
    rw [e, norm_mul, norm_star, hc1, one_mul, norm_sub_rev]
  have hre : ∑ b : κ → Bool, (star c * ∏ j, if A j ∧ b j = true then a j else 1).re =
      (2 : ℝ) ^ Fintype.card κ * ‖μ‖ := by
    rw [← Complex.re_sum, ← Finset.mul_sum, hsum]
    have e : star c * ((2 : ℂ) ^ Fintype.card κ * μ) =
        (((2 : ℝ) ^ Fintype.card κ * ‖μ‖ : ℝ) : ℂ) := by
      calc star c * ((2 : ℂ) ^ Fintype.card κ * μ)
          = (2 : ℂ) ^ Fintype.card κ * (star c * μ) := by ring
        _ = _ := by rw [hcμ]; push_cast; ring
    rw [e, Complex.ofReal_re]
  have hcount : (∑ _b : κ → Bool, (2 : ℝ)) = 2 * 2 ^ Fintype.card κ := by
    simp [Finset.card_univ, mul_comm]
  have hμle : 1 - ‖μ‖ ≤ ∑ j, (if A j then ‖1 - a j‖ ^ 2 else 0) / 4 := by
    have hnorm : ‖μ‖ = ∏ j, ‖m j‖ := by rw [hμ, norm_prod]
    have hm1 : ∀ j, ‖m j‖ ≤ 1 := by
      intro j
      simp only [hm]
      split_ifs
      · rw [norm_div]
        have : ‖1 + a j‖ ≤ 2 := by
          calc ‖1 + a j‖ ≤ ‖(1 : ℂ)‖ + ‖a j‖ := norm_add_le _ _
            _ = 2 := by rw [ha j]; norm_num
        simpa using (div_le_one (by norm_num : (0 : ℝ) < 2)).mpr this
      · simp
    rw [hnorm]
    refine (one_sub_prod_le _ _ (fun j _ => norm_nonneg _) (fun j _ => hm1 j)).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hA : A j
    · simp only [hm, hA, ite_true]
      set t : ℝ := ‖(1 + a j) / 2‖ with ht
      have ht0 : 0 ≤ t := norm_nonneg _
      have ht1 : t ≤ 1 := by simpa only [hm, hA, ite_true] using hm1 j
      have hsq : t ^ 2 = (1 + (a j).re) / 2 := by
        have h₁ : ‖1 - (-a j)‖ ^ 2 = 2 - 2 * (-a j).re := sq_norm_one_sub (by rw [norm_neg, ha j])
        rw [sub_neg_eq_add, Complex.neg_re] at h₁
        rw [ht, norm_div, div_pow, h₁]
        norm_num
        ring
      rw [sq_norm_one_sub (ha j)]
      nlinarith
    · simp [hm, hA]
  calc ∑ b : κ → Bool, ‖(∏ j, if A j ∧ b j = true then a j else 1) - c‖ ^ 2
      = ∑ b : κ → Bool, (2 - 2 * (star c * ∏ j, if A j ∧ b j = true then a j else 1).re) :=
        Finset.sum_congr rfl fun b _ => hpoint _ (hunit b)
    _ = 2 * 2 ^ Fintype.card κ - 2 * ((2 : ℝ) ^ Fintype.card κ * ‖μ‖) := by
        rw [Finset.sum_sub_distrib, hcount, ← Finset.mul_sum, hre]
    _ = 2 ^ Fintype.card κ * (2 * (1 - ‖μ‖)) := by ring
    _ ≤ 2 ^ Fintype.card κ * (2 * ∑ j, (if A j then ‖1 - a j‖ ^ 2 else 0) / 4) := by
        gcongr
    _ = 2 ^ Fintype.card κ * ((1 / 2) * ∑ j, if A j then ‖1 - a j‖ ^ 2 else 0) := by
        rw [← Finset.sum_div]
        ring

/-! ### Decoding -/

section Decode

variable {κ : Type} [Fintype κ] [LinearOrder κ] {p q : ℕ} [NeZero q]

variable (u w : κ → Fin p → ZMod q)

/-- The amplified phase matrix. -/
def phaseQ (i j : κ) : ℂ := ZMod.stdAddChar (u i ⬝ᵥ w j)

omit [Fintype κ] [LinearOrder κ] in
theorem norm_phaseQ (i j : κ) : ‖phaseQ u w i j‖ = 1 := norm_stdAddChar _

/-- The encoding of a message: the sum of the columns selected by the bits. -/
def encode (b : κ → Bool) : Fin p → ZMod q := ∑ j, if b j = true then w j else 0

omit [LinearOrder κ] in
theorem chi_encode (i : κ) (b : κ → Bool) (x : Fin p → ZMod q) (hx : x = encode w b) :
    (ZMod.stdAddChar (u i ⬝ᵥ x) : ℂ) = ∏ j, if b j = true then phaseQ u w i j else 1 := by
  subst hx
  unfold encode
  rw [dotProduct_sum, stdAddChar_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : b j = true
  · simp [h, phaseQ]
  · simp [h]

/-- The inverse phases of the bits before `i`, which the decoder already knows. -/
def earlier (i : κ) (b : κ → Bool) : ℂ :=
  ∏ j, if j < i ∧ b j = true then star (phaseQ u w i j) else 1

/-- The phases of the bits after `i`: the noise. -/
def later (i : κ) (b : κ → Bool) : ℂ :=
  ∏ j, if i < j ∧ b j = true then phaseQ u w i j else 1

omit [Fintype κ] [LinearOrder κ] in
theorem star_mul_phaseQ (i j : κ) : phaseQ u w i j * star (phaseQ u w i j) = 1 := by
  rw [Complex.star_def, Complex.mul_conj']
  simp [norm_phaseQ]

theorem prod_mul_earlier (i : κ) (b : κ → Bool) :
    (∏ j, if b j = true then phaseQ u w i j else 1) * earlier u w i b =
      (if b i = true then phaseQ u w i i else 1) * later u w i b := by
  have hmid : (if b i = true then phaseQ u w i i else 1) =
      ∏ j, if j = i then (if b j = true then phaseQ u w i j else 1) else 1 := by
    rw [Finset.prod_ite_eq' Finset.univ i]
    simp
  rw [hmid]
  unfold earlier later
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h | h | h
  · have h₁ : j ≠ i := ne_of_lt h
    have h₂ : ¬ i < j := not_lt_of_gt h
    by_cases hb : b j = true
    · simpa [h, h₁, h₂, hb] using star_mul_phaseQ u w i j
    · simp [h₁, h₂, hb]
  · subst h
    simp
  · have h₁ : j ≠ i := ne_of_gt h
    have h₂ : ¬ j < i := not_lt_of_gt h
    by_cases hb : b j = true
    · simp [h, h₁, h₂, hb]
    · simp [h₁, h₂, hb]

/-- The decoder's prediction of bit `i`, from `z` and the earlier bits. -/
def predict (c : κ → ℂ) (z : Fin p → ZMod q) (b : κ → Bool) (i : κ) : Bool :=
  decide (‖star (c i) * ((ZMod.stdAddChar (u i ⬝ᵥ z) : ℂ) * earlier u w i b) - phaseQ u w i i‖ <
    ‖star (c i) * ((ZMod.stdAddChar (u i ⬝ᵥ z) : ℂ) * earlier u w i b) - 1‖)

/-- The set of bits the decoder gets wrong. -/
def errSet (c : κ → ℂ) (b : κ → Bool) : Finset κ :=
  Finset.univ.filter fun i => predict u w c (encode w b) b i ≠ b i

/-- The prediction only uses `z` and the bits before `i`. -/
theorem predict_congr (c : κ → ℂ) (z : Fin p → ZMod q) {b b' : κ → Bool} {i : κ}
    (h : ∀ j, j < i → b j = b' j) : predict u w c z b i = predict u w c z b' i := by
  have : earlier u w i b = earlier u w i b' := by
    unfold earlier
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j < i
    · rw [h j hj]
    · simp [hj]
  simp only [predict, this]

/-- **The code is uniquely decodable**: the encoding and the error mask determine the message. -/
theorem encode_errSet_injective (c : κ → ℂ) {b b' : κ → Bool}
    (hz : encode w b = encode w b') (he : errSet u w c b = errSet u w c b') : b = b' := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
      have hp : predict u w c (encode w b) b i = predict u w c (encode w b') b' i := by
        rw [hz]
        exact predict_congr u w c _ ih
      have hmem : i ∈ errSet u w c b ↔ i ∈ errSet u w c b' := by rw [he]
      simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and, hp] at hmem
      cases h₁ : b i <;> cases h₂ : b' i <;> simp_all

/-- If the noise is close to `c i`, the prediction is correct. -/
theorem predict_eq (c : κ → ℂ) (hc : ∀ i, ‖c i‖ = 1) (b : κ → Bool) (i : κ)
    (hdiag : 2 ≤ ‖1 - phaseQ u w i i‖ ^ 2) (hclose : ‖later u w i b - c i‖ ^ 2 < 1 / 2) :
    predict u w c (encode w b) b i = b i := by
  set Q := phaseQ u w i i with hQ
  have hQ1 : ‖Q‖ = 1 := norm_phaseQ u w i i
  set e : ℂ := star (c i) * later u w i b with he
  have hcc : star (c i) * c i = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc i]
    simp
  have hed : ‖e - 1‖ = ‖later u w i b - c i‖ := by
    have : e - 1 = star (c i) * (later u w i b - c i) := by
      rw [mul_sub, hcc]
    rw [this, norm_mul, norm_star, hc i, one_mul]
  have hY : star (c i) * ((ZMod.stdAddChar (u i ⬝ᵥ encode w b) : ℂ) * earlier u w i b) =
      (if b i = true then Q else 1) * e := by
    rw [chi_encode u w i b _ rfl, prod_mul_earlier, he, hQ]
    ring
  set d := ‖e - 1‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd2 : d ^ 2 < 1 / 2 := by rw [hed]; exact hclose
  have hD0 : 0 ≤ ‖1 - Q‖ := norm_nonneg _
  have hfar : 2 * d < ‖1 - Q‖ := by
    by_contra h
    push Not at h
    nlinarith
  unfold predict
  rw [hY]
  cases hb : b i with
  | true =>
      have h₁ : ‖Q * e - Q‖ = d := by
        have : Q * e - Q = Q * (e - 1) := by ring
        rw [this, norm_mul, hQ1, one_mul]
      have h₂ : ‖1 - Q‖ ≤ ‖Q * e - 1‖ + ‖Q * e - Q‖ := by
        have : 1 - Q = -(Q * e - 1) + (Q * e - Q) := by ring
        rw [this]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      simp only [↓reduceIte]
      rw [decide_eq_true_eq, h₁]
      linarith
  | false =>
      have h₁ : ‖1 * e - 1‖ = d := by rw [one_mul]
      have h₂ : ‖1 - Q‖ ≤ ‖1 * e - 1‖ + ‖1 * e - Q‖ := by
        have : 1 - Q = -(1 * e - 1) + (1 * e - Q) := by ring
        rw [this]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      simp only [Bool.false_eq_true, ite_false]
      rw [decide_eq_false_iff_not, h₁]
      push Not
      linarith

end Decode

/-- **Counting.** If the diagonal is far from `1` and the upper triangle has energy at most `s/32`,
then the number `s` of indices is at most `10 (p log q + 1)`. -/
theorem decode_card_le {κ : Type} [Fintype κ] [LinearOrder κ] {p q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (u w : κ → Fin p → ZMod q)
    (hdiag : ∀ i, 2 ≤ ‖1 - phaseQ u w i i‖ ^ 2)
    (hoff : ∑ i, ∑ j, (if i < j then ‖1 - phaseQ u w i j‖ ^ 2 else 0) ≤
      (Fintype.card κ : ℝ) / 32) :
    (Fintype.card κ : ℝ) ≤ 10 * (p * Real.log q + 1) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  set s := Fintype.card κ with hs
  by_cases hs0 : s = 0
  · rw [hs0]
    have : 0 ≤ (p : ℝ) * Real.log q := by positivity
    push_cast
    linarith
  have hspos : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs0
  choose c hc1 hcb using fun i =>
    noise_bound (phaseQ u w i) (norm_phaseQ u w i) (fun j => i < j)
  -- one index: the number of messages on which bit `i` is wrong
  have hcount : ∀ i, ((Finset.univ.filter fun b => i ∈ errSet u w c b).card : ℝ) ≤
      2 ^ s * ∑ j, (if i < j then ‖1 - phaseQ u w i j‖ ^ 2 else 0) := by
    intro i
    have hlow : ∀ b ∈ Finset.univ.filter (fun b => i ∈ errSet u w c b),
        (1 / 2 : ℝ) ≤ ‖later u w i b - c i‖ ^ 2 := by
      intro b hb
      by_contra hlt
      push Not at hlt
      have hp := predict_eq u w c hc1 b i (hdiag i) hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, errSet] at hb
      exact hb hp
    have h₁ : (1 / 2 : ℝ) * (Finset.univ.filter fun b => i ∈ errSet u w c b).card ≤
        ∑ b ∈ Finset.univ.filter (fun b => i ∈ errSet u w c b), ‖later u w i b - c i‖ ^ 2 := by
      rw [mul_comm, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hlow
    have h₂ : ∑ b ∈ Finset.univ.filter (fun b => i ∈ errSet u w c b),
        ‖later u w i b - c i‖ ^ 2 ≤ ∑ b : κ → Bool, ‖later u w i b - c i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    have h₃ := hcb i
    change ∑ b : κ → Bool, ‖later u w i b - c i‖ ^ 2 ≤ _ at h₃
    have h₄ : (0 : ℝ) < 2 ^ s := by positivity
    nlinarith
  -- all indices
  have hsumErr : ∑ b : κ → Bool, ((errSet u w c b).card : ℝ) ≤ 2 ^ s * ((s : ℝ) / 32) := by
    have hswap : ∑ b : κ → Bool, ((errSet u w c b).card : ℝ) =
        ∑ i, ((Finset.univ.filter fun b => i ∈ errSet u w c b).card : ℝ) := by
      have hcard : ∀ b : κ → Bool, ((errSet u w c b).card : ℝ) =
          ∑ i, if i ∈ errSet u w c b then (1 : ℝ) else 0 := by
        intro b
        simp
      simp only [hcard]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hswap]
    calc ∑ i, ((Finset.univ.filter fun b => i ∈ errSet u w c b).card : ℝ)
        ≤ ∑ i, 2 ^ s * ∑ j, (if i < j then ‖1 - phaseQ u w i j‖ ^ 2 else 0) :=
          Finset.sum_le_sum fun i _ => hcount i
      _ = 2 ^ s * ∑ i, ∑ j, (if i < j then ‖1 - phaseQ u w i j‖ ^ 2 else 0) := by
          rw [Finset.mul_sum]
      _ ≤ 2 ^ s * ((s : ℝ) / 32) := by gcongr
  -- most messages have few errors
  set Bad := Finset.univ.filter fun b : κ → Bool => s < 8 * (errSet u w c b).card with hBad
  set Good := Finset.univ.filter fun b : κ → Bool => ¬ s < 8 * (errSet u w c b).card with hGood
  have hBadle : (Bad.card : ℝ) ≤ 2 ^ s / 4 := by
    have h₁ : (Bad.card : ℝ) * ((s : ℝ) / 8) ≤ ∑ b ∈ Bad, ((errSet u w c b).card : ℝ) := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun b hb => ?_
      have : s < 8 * (errSet u w c b).card := (Finset.mem_filter.mp hb).2
      have h' : (s : ℝ) < 8 * (errSet u w c b).card := by exact_mod_cast this
      linarith
    have h₂ : ∑ b ∈ Bad, ((errSet u w c b).card : ℝ) ≤
        ∑ b : κ → Bool, ((errSet u w c b).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    have h₃ : (Bad.card : ℝ) * ((s : ℝ) / 8) ≤ (2 ^ s / 4) * ((s : ℝ) / 8) := by
      calc (Bad.card : ℝ) * ((s : ℝ) / 8) ≤ 2 ^ s * ((s : ℝ) / 32) := h₁.trans (h₂.trans hsumErr)
        _ = (2 ^ s / 4) * ((s : ℝ) / 8) := by ring
    exact le_of_mul_le_mul_right h₃ (by positivity)
  have hcardAll : (Good.card : ℝ) + Bad.card = 2 ^ s := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (κ → Bool)))
      (fun b : κ → Bool => ¬ s < 8 * (errSet u w c b).card)
    simp only [not_not] at h
    have hu : (Finset.univ : Finset (κ → Bool)).card = 2 ^ s := by
      simp [Finset.card_univ, hs]
    rw [hu] at h
    exact_mod_cast h
  have hGoodlow : (3 / 4 : ℝ) * 2 ^ s ≤ Good.card := by linarith
  -- the injection into codewords and masks
  set masks := (Finset.univ : Finset (Finset κ)).filter fun m => ¬ s < 8 * m.card with hmasks
  have hinj : Good.card ≤ (Finset.univ ×ˢ masks : Finset ((Fin p → ZMod q) × Finset κ)).card := by
    refine Finset.card_le_card_of_injOn (fun b => (encode w b, errSet u w c b)) ?_ ?_
    · intro b hb
      have hb' : ¬ s < 8 * (errSet u w c b).card := by
        simpa [hGood] using hb
      simpa [hmasks] using not_lt.mp hb'
    · intro b _ b' _ h
      have h' := Prod.ext_iff.mp h
      exact encode_errSet_injective u w c h'.1 h'.2
  have hcardProd : ((Finset.univ ×ˢ masks : Finset ((Fin p → ZMod q) × Finset κ)).card : ℝ) =
      (q : ℝ) ^ p * masks.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  set r₀ : ℝ := (2 : ℝ) ^ ((s : ℝ) / 8) with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hmaskle : (masks.card : ℝ) ≤ r₀ * (3 / 2) ^ s := by
    have hone : ∀ m ∈ masks, (1 : ℝ) ≤ r₀ * (1 / 2) ^ m.card := by
      intro m hm
      have hm' : ¬ s < 8 * m.card := (Finset.mem_filter.mp hm).2
      have hle : (m.card : ℝ) ≤ (s : ℝ) / 8 := by
        have : 8 * m.card ≤ s := not_lt.mp hm'
        have h' : 8 * (m.card : ℝ) ≤ s := by exact_mod_cast this
        linarith
      have hpow : (2 : ℝ) ^ m.card ≤ r₀ := by
        rw [hr₀, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      have hpos : (0 : ℝ) < 2 ^ m.card := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div hpos]
      exact hpow
    calc (masks.card : ℝ) = ∑ _m ∈ masks, (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ masks, r₀ * (1 / 2) ^ m.card := Finset.sum_le_sum hone
      _ ≤ ∑ m : Finset κ, r₀ * (1 / 2) ^ m.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = r₀ * (3 / 2) ^ s := by
          rw [← Finset.mul_sum]
          congr 1
          have h := Finset.prod_one_add (f := fun _ : κ => (1 / 2 : ℝ)) Finset.univ
          simp only [Finset.prod_const, Finset.card_univ, Finset.powerset_univ] at h
          rw [← h, hs]
          norm_num
  have hmain : (3 / 4 : ℝ) * 2 ^ s ≤ (q : ℝ) ^ p * (r₀ * (3 / 2) ^ s) := by
    calc (3 / 4 : ℝ) * 2 ^ s ≤ Good.card := hGoodlow
      _ ≤ ((Finset.univ ×ˢ masks : Finset ((Fin p → ZMod q) × Finset κ)).card : ℝ) := by
          exact_mod_cast hinj
      _ = (q : ℝ) ^ p * masks.card := hcardProd
      _ ≤ (q : ℝ) ^ p * (r₀ * (3 / 2) ^ s) := by gcongr
  have hqpos : (0 : ℝ) < q := by linarith
  have hlog := Real.log_le_log (by positivity) hmain
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, hr₀,
    Real.log_rpow (by norm_num)] at hlog
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl32 : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have hl34 : -(1 / 3 : ℝ) ≤ Real.log (3 / 4) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    have e : Real.log (3 / 4) = -Real.log (4 / 3) := by
      rw [← Real.log_inv]
      norm_num
    rw [e]
    linarith
  have hs32 : (s : ℝ) * Real.log (3 / 2) ≤ (s : ℝ) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hl32 hspos.le
  have hs2 : (s : ℝ) * 0.6931471803 ≤ (s : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le hspos.le
  nlinarith

/-- **The weighted energy.** If every subset has energy at most `J` per index, then the energy
weighted by `min(w_i, w_j)` is at most `J Σ w_i`. -/
theorem sum_min_mul_le {ι : Type} [DecidableEq ι] (e : ι → ι → ℝ) (J : ℝ)
    (hJ : ∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then e i j else 0) ≤ J * S.card)
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then min (w i) (w j) * e i j else 0) ≤ J * ∑ i ∈ S, w i := by
  induction S using Finset.strongInduction generalizing w with
  | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S w hne
      set a := w i₀ with ha
      have ha0 : 0 ≤ a := hw i₀ hi₀
      set S' := S.filter fun i => a < w i with hS'
      have hS'sub : S' ⊂ S := by
        refine Finset.filter_ssubset.mpr ⟨i₀, hi₀, ?_⟩
        simp [ha]
      set w' : ι → ℝ := fun i => w i - a with hw'
      have hw'0 : ∀ i ∈ S, 0 ≤ w' i := fun i hi => by
        simp only [hw']
        linarith [hmin i hi]
      have hzero : ∀ i ∈ S, i ∉ S' → w' i = 0 := by
        intro i hi hni
        have : ¬ a < w i := fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩)
        simp only [hw']
        linarith [hmin i hi]
      have hIH := ih S' hS'sub w' (fun i hi => hw'0 i (hS'sub.subset hi))
      have hsplit : ∀ i ∈ S, ∀ j ∈ S, (if i ≠ j then min (w i) (w j) * e i j else 0) =
          a * (if i ≠ j then e i j else 0) +
            (if i ≠ j then min (w' i) (w' j) * e i j else 0) := by
        intro i _ j _
        by_cases hij : i ≠ j
        · simp only [hij, ne_eq, not_false_eq_true, ite_true, hw']
          have : min (w i) (w j) = a + min (w i - a) (w j - a) := by
            rw [min_sub_sub_right]
            ring
          rw [this]
          ring
        · simp [hij]
      have hsub : S' ⊆ S := hS'sub.subset
      have hrestrict : ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then min (w' i) (w' j) * e i j else 0) =
          ∑ i ∈ S', ∑ j ∈ S', (if i ≠ j then min (w' i) (w' j) * e i j else 0) := by
        symm
        calc ∑ i ∈ S', ∑ j ∈ S', (if i ≠ j then min (w' i) (w' j) * e i j else 0)
            = ∑ i ∈ S', ∑ j ∈ S, (if i ≠ j then min (w' i) (w' j) * e i j else 0) := by
              refine Finset.sum_congr rfl fun i hi => Finset.sum_subset hsub fun j hj hnj => ?_
              have h0 := hzero j hj hnj
              have hi0 := hw'0 i (hsub hi)
              rw [h0, min_eq_right hi0]
              simp
          _ = ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then min (w' i) (w' j) * e i j else 0) := by
              refine Finset.sum_subset hsub fun i hi hni => Finset.sum_eq_zero fun j hj => ?_
              have h0 := hzero i hi hni
              have hj0 := hw'0 j hj
              rw [h0, min_eq_left hj0]
              simp
      have hsumw' : ∑ i ∈ S', w' i = ∑ i ∈ S, w i - a * S.card := by
        have h₁ : ∑ i ∈ S', w' i = ∑ i ∈ S, w' i :=
          Finset.sum_subset hsub fun i hi hni => hzero i hi hni
        rw [h₁]
        simp only [hw', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      calc ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then min (w i) (w j) * e i j else 0)
          = ∑ i ∈ S, ∑ j ∈ S, (a * (if i ≠ j then e i j else 0) +
              (if i ≠ j then min (w' i) (w' j) * e i j else 0)) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsplit i hi j hj
        _ = a * (∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then e i j else 0)) +
              ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then min (w' i) (w' j) * e i j else 0) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ a * (J * S.card) + J * ∑ i ∈ S', w' i := by
            rw [hrestrict]
            exact add_le_add (mul_le_mul_of_nonneg_left (hJ S) ha0) hIH
        _ = J * ∑ i ∈ S, w i := by rw [hsumw']; ring

/-- **Rounding a product distribution.** For retention probabilities `π`, some subset does at least
as well as the mean for the objective `|S| - 32 Σ_{i,j ∈ S} d_ij`, when `d` vanishes on the
diagonal. -/
theorem exists_thinned {κ : Type} [Fintype κ] [DecidableEq κ] (π : κ → ℝ) (h0 : ∀ i, 0 ≤ π i)
    (h1 : ∀ i, π i ≤ 1) (d : κ → κ → ℝ) (hd : ∀ i, d i i = 0) :
    ∃ x : κ → Bool,
      ∑ i, π i - 32 * ∑ i, ∑ j, π i * π j * d i j ≤
        ∑ i, (if x i = true then (1 : ℝ) else 0) -
          32 * ∑ i, ∑ j, (if x i = true ∧ x j = true then d i j else 0) := by
  set μ : (κ → Bool) → ℝ := fun x => ∏ j, if x j = true then π j else 1 - π j with hμ
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => Finset.prod_nonneg fun j _ => by
    split_ifs
    · exact h0 j
    · linarith [h1 j]
  -- the moments of the product law
  have hmoment : ∀ A : Finset κ,
      ∑ x : κ → Bool, μ x * ∏ i ∈ A, (if x i = true then (1 : ℝ) else 0) = ∏ i ∈ A, π i := by
    intro A
    have h := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset Bool))
      (fun j (β : Bool) => (if β = true then π j else 1 - π j) *
        (if j ∈ A then (if β = true then (1 : ℝ) else 0) else 1))
    rw [Fintype.piFinset_univ] at h
    have hleft : ∀ x : κ → Bool, μ x * ∏ i ∈ A, (if x i = true then (1 : ℝ) else 0) =
        ∏ j, (if x j = true then π j else 1 - π j) *
          (if j ∈ A then (if x j = true then (1 : ℝ) else 0) else 1) := by
      intro x
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem]
      simp [hμ]
    simp only [hleft]
    rw [← h]
    have hright : ∏ i ∈ A, π i = ∏ j, if j ∈ A then π j else 1 := by
      rw [Finset.prod_ite_mem]
      simp
    rw [hright]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A <;> simp [hj]
  have hone : ∑ x, μ x = 1 := by simpa using hmoment ∅
  have hfirst : ∀ i, ∑ x : κ → Bool, μ x * (if x i = true then (1 : ℝ) else 0) = π i := by
    intro i
    simpa using hmoment {i}
  have hsecond : ∀ i j, i ≠ j → ∑ x : κ → Bool, μ x *
      ((if x i = true then (1 : ℝ) else 0) * (if x j = true then (1 : ℝ) else 0)) = π i * π j := by
    intro i j hij
    have := hmoment {i, j}
    simpa only [Finset.prod_pair hij] using this
  set F : (κ → Bool) → ℝ := fun x => ∑ i, (if x i = true then (1 : ℝ) else 0) -
    32 * ∑ i, ∑ j, (if x i = true ∧ x j = true then d i j else 0) with hF
  obtain ⟨x, hx⟩ := Finite.exists_max F
  refine ⟨x, ?_⟩
  have hmean : ∑ y, μ y * F y = ∑ i, π i - 32 * ∑ i, ∑ j, π i * π j * d i j := by
    have hpair : ∀ i j, ∑ y : κ → Bool, μ y * (if y i = true ∧ y j = true then d i j else 0) =
        π i * π j * d i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [hd]
      · rw [← hsecond i j hij, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h₁ : y i = true <;> by_cases h₂ : y j = true <;> simp [h₁, h₂]
    simp only [hF, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => hfirst i
    · have : ∀ y, μ y * (32 * ∑ i, ∑ j, (if y i = true ∧ y j = true then d i j else 0)) =
          32 * ∑ i, ∑ j, μ y * (if y i = true ∧ y j = true then d i j else 0) := by
        intro y
        rw [mul_left_comm]
        simp only [Finset.mul_sum]
      simp only [this]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => hpair i j
  rw [← hmean]
  calc ∑ y, μ y * F y ≤ ∑ y, μ y * F x :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hx y) (hμ0 y)
    _ = F x := by rw [← Finset.sum_mul, hone, one_mul]

/-- **A factorized phase matrix with many large diagonal entries.** Let `P_ij = χ(a_i · b_j)` with
`a_i, b_j ∈ (ℤ/q)^r`, `q ≥ 2`, and `m` indices. If the total off-diagonal energy is at most `J m`
with `J ≥ 1`, and at least `m / 2` diagonal entries have `|1 - P_ii| ≥ δ > 0`, then
`m ≤ (117760 / δ²) J (r log q + 1)`. -/
theorem card_le_of_large_diagonals {ι : Type} [Fintype ι] [DecidableEq ι] {r q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (a b : ι → Fin r → ZMod q) {J δ : ℝ} (hJ : 1 ≤ J) (hδ : 0 < δ)
    (hoff : ∑ i, ∑ j, (if i ≠ j then ‖1 - (ZMod.stdAddChar (a i ⬝ᵥ b j) : ℂ)‖ ^ 2 else 0) ≤
      J * Fintype.card ι)
    (I : Finset ι) (hI : Fintype.card ι ≤ 2 * I.card)
    (hdiag : ∀ i ∈ I, δ ≤ ‖1 - (ZMod.stdAddChar (a i ⬝ᵥ b i) : ℂ)‖) :
    (Fintype.card ι : ℝ) ≤ 117760 / δ ^ 2 * J * (r * Real.log q + 1) := by
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hA : 0 ≤ (r : ℝ) * Real.log q + 1 := by positivity
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  have hIm : m ≤ 2 * (I.card : ℝ) := by
    rw [hm]
    exact_mod_cast hI
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  by_cases hmpos : m = 0
  · rw [hmpos]
    positivity
  have hmpos' : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hmpos)
  have hIpos : 0 < (I.card : ℝ) := by linarith
  -- `δ ≤ 2`, because some diagonal entry is that far from one
  have hδ2 : δ ≤ 2 := by
    have hne : I.Nonempty := Finset.card_pos.mp (by exact_mod_cast hIpos)
    obtain ⟨i, hi⟩ := hne
    refine (hdiag i hi).trans ((norm_sub_le _ _).trans (le_of_eq ?_))
    rw [norm_stdAddChar, norm_one]
    norm_num
  -- work on the index set `I`, in any order
  let κ := ↥I
  let _ : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  set u : κ → Fin r → ZMod q := fun i => a i.1 with hu
  set w : κ → Fin r → ZMod q := fun j => b j.1 with hw
  have hmem : ∀ i : κ, δ ≤ ‖1 - phaseQ u w i i‖ := fun i => hdiag i.1 i.2
  -- the powers of the columns
  have hpow : ∀ i : κ, ∃ s : ℕ,
      2 ≤ ‖1 - phaseQ u w i i ^ s‖ ^ 2 ∧ (s : ℝ) ^ 2 ≤ 23 / δ ^ 2 := by
    intro i
    have hne : phaseQ u w i i ≠ 1 := by
      intro h
      have := hmem i
      rw [h, sub_self, norm_zero] at this
      linarith
    obtain ⟨s, -, hfar, hsize⟩ := exists_pow_far (norm_phaseQ u w i i) hne
    refine ⟨s, hfar, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    have h₁ : δ ^ 2 ≤ ‖1 - phaseQ u w i i‖ ^ 2 := pow_le_pow_left₀ hδ.le (hmem i) 2
    calc (s : ℝ) ^ 2 * δ ^ 2 ≤ (s : ℝ) ^ 2 * ‖1 - phaseQ u w i i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ 23 := hsize
  choose s hfar hsize using hpow
  set w' : κ → Fin r → ZMod q := fun j => s j • w j with hw'
  have hQ' : ∀ i j, phaseQ u w' i j = phaseQ u w i j ^ s j := by
    intro i j
    simp only [phaseQ, hw', dotProduct_smul]
    exact AddChar.map_nsmul_eq_pow _ _ _
  set e : ι → ι → ℝ := fun i j =>
    if i ≠ j then ‖1 - (ZMod.stdAddChar (a i ⬝ᵥ b j) : ℂ)‖ ^ 2 else 0 with he
  have he0 : ∀ i j, 0 ≤ e i j := fun i j => by
    simp only [he]
    split_ifs <;> positivity
  set d : κ → κ → ℝ := fun i j => if i < j then ‖1 - phaseQ u w' i j‖ ^ 2 else 0 with hd
  have hdd : ∀ i, d i i = 0 := fun i => by simp [hd]
  have hd0 : ∀ i j, 0 ≤ d i j := fun i j => by
    simp only [hd]
    split_ifs <;> positivity
  have hde : ∀ i j : κ, d i j ≤ 23 / δ ^ 2 * e i.1 j.1 := by
    intro i j
    by_cases hij : i < j
    · have hne : i.1 ≠ j.1 := fun h => (ne_of_lt hij) (Subtype.ext h)
      simp only [hd, hij, ite_true, he, hne, ne_eq, not_false_eq_true]
      rw [hQ']
      have h := norm_one_sub_pow_le (norm_phaseQ u w i j) (s j)
      calc ‖1 - phaseQ u w i j ^ s j‖ ^ 2 ≤ ((s j : ℝ) * ‖1 - phaseQ u w i j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = (s j : ℝ) ^ 2 * ‖1 - phaseQ u w i j‖ ^ 2 := by ring
        _ ≤ 23 / δ ^ 2 * ‖1 - phaseQ u w i j‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hsize j) (by positivity)
    · have h0 : d i j = 0 := by simp [hd, hij]
      rw [h0]
      exact mul_nonneg (by positivity) (he0 _ _)
  have hsumd : ∑ i, ∑ j, d i j ≤ 23 / δ ^ 2 * (J * m) := by
    calc ∑ i, ∑ j, d i j ≤ ∑ i : κ, ∑ j : κ, 23 / δ ^ 2 * e i.1 j.1 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hde i j
      _ = 23 / δ ^ 2 * ∑ i ∈ I, ∑ j ∈ I, e i j := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort I]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_coe_sort I]
      _ ≤ 23 / δ ^ 2 * ∑ i, ∑ j, e i j := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ I) fun j _ _ => he0 i j).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
            fun i _ _ => Finset.sum_nonneg fun j _ => he0 i j
      _ ≤ 23 / δ ^ 2 * (J * m) := mul_le_mul_of_nonneg_left hoff (by positivity)
  -- thinning
  have hJpos : 0 < J := by linarith
  set π₀ : ℝ := δ ^ 2 / (2944 * J) with hπ₀
  have hπpos : 0 < π₀ := by positivity
  have hπ1 : π₀ ≤ 1 := by
    rw [hπ₀, div_le_one (by positivity)]
    nlinarith
  obtain ⟨x, hx⟩ := exists_thinned (fun _ : κ => π₀) (fun _ => hπpos.le) (fun _ => hπ1) d hdd
  have hsumπ : ∑ _i : κ, π₀ = I.card * π₀ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hquad : ∑ i, ∑ j, π₀ * π₀ * d i j ≤ π₀ * m / 128 := by
    have e₁ : ∑ i, ∑ j, π₀ * π₀ * d i j = π₀ * π₀ * ∑ i, ∑ j, d i j := by
      simp only [Finset.mul_sum]
    have e₂ : π₀ * π₀ * (23 / δ ^ 2 * (J * m)) = π₀ * m / 128 := by
      rw [hπ₀]
      field_simp
      norm_num
    rw [e₁, ← e₂]
    exact mul_le_mul_of_nonneg_left hsumd (by positivity)
  have hmean : (I.card : ℝ) * π₀ / 2 ≤
      ∑ _i : κ, π₀ - 32 * ∑ i, ∑ j, π₀ * π₀ * d i j := by
    rw [hsumπ]
    have h₂ : π₀ * m ≤ π₀ * (2 * (I.card : ℝ)) := mul_le_mul_of_nonneg_left hIm hπpos.le
    linarith
  -- the retained subset
  set S : Finset κ := Finset.univ.filter fun i => x i = true with hS
  have hcard : ∑ i, (if x i = true then (1 : ℝ) else 0) = S.card := by
    simp [hS]
  have hpairs : ∑ i, ∑ j, (if x i = true ∧ x j = true then d i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, d i j := by
    simp only [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i = true
    · simp [hi]
    · simp [hi]
  rw [hcard, hpairs] at hx
  have hobj := hmean.trans hx
  have hE0 : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, d i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hd0 i j
  have hmean0 : 0 ≤ (I.card : ℝ) * π₀ / 2 := by positivity
  have hS1 : (I.card : ℝ) * π₀ / 2 ≤ S.card := by linarith
  have hS2 : ∑ i ∈ S, ∑ j ∈ S, d i j ≤ (S.card : ℝ) / 32 := by linarith
  have hdecode := decode_card_le (κ := ↥S) hq (fun i => u i.1) (fun j => w' j.1)
    (fun i => by
      change 2 ≤ ‖1 - phaseQ u w' i.1 i.1‖ ^ 2
      rw [hQ']
      exact hfar i.1)
    (by
      rw [Fintype.card_coe]
      refine le_trans (le_of_eq ?_) hS2
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hd, Subtype.coe_lt_coe]
      rfl)
  rw [Fintype.card_coe] at hdecode
  have hfinal : m * π₀ ≤ 40 * (r * Real.log q + 1) := by nlinarith
  calc m = 2944 * J / δ ^ 2 * (m * π₀) := by
        rw [hπ₀]
        field_simp
    _ ≤ 2944 * J / δ ^ 2 * (40 * (r * Real.log q + 1)) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 117760 / δ ^ 2 * J * (r * Real.log q + 1) := by ring

end

end QuantumQueryComplexity.PhaseMatrix
