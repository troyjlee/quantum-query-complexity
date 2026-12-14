import QuantumQueryComplexity.Quantum.ZqSimulation
import QuantumQueryComplexity.Quantum.Relabel
import QuantumQueryComplexity.Polynomial.FiniteTorusDifference
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option autoImplicit false

/-!
# Fourier support of the acceptance probability on an affine family of inputs

An **affine family** (`AffineFamily I κ ι q`) is a family of oracle inputs `a(U, t) : I → ℤ/q`,

  `a(U, t)_i = b_i + ∑_k C_ik U_k + ∑_j E_ij t_j`,

with a nuisance point `U ∈ (ℤ/q)^κ` and a parameter `t ∈ (ℤ/q)^ι`. Draw `U` with the squared
amplitude of `g : (ℤ/q)^κ → ℂ` and run a phase-oracle algorithm `A` for `T` queries on `a(U, t)`.
The probability `D.accept A T o g t` of the outcome `o` is an average of probabilities of genuine
runs for **every** `t` of the torus, so it lies in `[0, ∑ |g|²]` on the whole grid.

A phase query to `i` with answer frequency `c` multiplies by `χ(c b_i)`, translates the Fourier
variable `η` of `U` by `c C_i` (`D.shift`) and multiplies by the character of `t` with frequency
`c E_i` (`D.freq`); idle and blank queries do nothing. The register of `η` is inaccessible to the
algorithm. Hence (`AffineFamily.mem_of_torusCoeff_accept_ne_zero`): if the transform of `g`
vanishes outside `G`, every frequency of `t ↦ D.accept A T o g t` is the difference of the
frequencies of two length-`T` histories that end **at the same `η`** and both start in `G`. The
gates of `A` are arbitrary and may interfere histories freely.

`AffineFamily.exists_truncated_accept` discards the part of `g` outside `G`: if its squared mass is
at most `ε`, there is `p : (ℤ/q)^ι → [0, 1]` with the frequencies just described and
`|p(t) - D.accept A T o g t| ≤ 2 √ε` for every `t`. With the finite-torus estimate this gives
`AffineFamily.exists_large_history_pair`: acceptance at the empty parameter set and none at the odd
sets forces two histories whose frequencies differ by more than `|ι| / 2` large coordinates.

Two adapters bring other oracle conventions to the phase model with the same output law: the value
oracle at two phase queries per query (`zqState_simStdToZq`, from `ZqSimulation.lean`, and the
relabeled form `qProb_simValueToZq`), and the additive oracle at one (`QAlg.addToZq`).
-/

namespace QuantumQueryComplexity

open scoped Matrix
open Matrix Finset

noncomputable section

/-! ## The normalized Fourier transform on the torus -/

section Torus

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q]

/-- The normalized (unitary) Fourier transform on `(ℤ/q)^κ`. -/
def torusFourier (f : (κ → ZMod q) → ℂ) (η : κ → ZMod q) : ℂ :=
  (((Real.sqrt ((q : ℝ) ^ Fintype.card κ))⁻¹ : ℝ) : ℂ) * torusCoeff f η

theorem torusScale_mul_self :
    (((Real.sqrt ((q : ℝ) ^ Fintype.card κ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((q : ℝ) ^ Fintype.card κ))⁻¹ : ℝ) : ℂ) = ((q : ℂ) ^ Fintype.card κ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

theorem torusCard_ne_zero : (q : ℂ) ^ Fintype.card κ ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))

theorem torusCoeff_add (f h : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusCoeff (f + h) η = torusCoeff f η + torusCoeff h η := by
  simp only [torusCoeff, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem torusCoeff_smul (c : ℂ) (f : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusCoeff (c • f) η = c * torusCoeff f η := by
  simp only [torusCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem torusFourier_sub (f h : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusFourier (f - h) η = torusFourier f η - torusFourier h η := by
  simp only [torusFourier, torusCoeff, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem torusFourier_const_mul (c : ℂ) (f : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusFourier (fun U => c * f U) η = c * torusFourier f η := by
  simp only [torusFourier, torusCoeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => by ring

theorem torusFourier_mul_const (c : ℂ) (f : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusFourier (fun U => f U * c) η = torusFourier f η * c := by
  simp only [mul_comm _ c]
  exact torusFourier_const_mul c f η

theorem torusFourier_sum {α : Type*} (s : Finset α) (f : α → (κ → ZMod q) → ℂ)
    (η : κ → ZMod q) :
    torusFourier (fun U => ∑ a ∈ s, f a U) η = ∑ a ∈ s, torusFourier (f a) η := by
  simp only [torusFourier, torusCoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **A character translates the transform.** -/
theorem torusFourier_char_mul (v : κ → ZMod q) (f : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusFourier (fun U => torusChar v U * f U) η = torusFourier f (η - v) := by
  simp only [torusFourier, torusCoeff]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [show -(η - v) = v + -η by abel, torusChar_add_left]
  ring

/-- **Parseval** on the torus. -/
theorem torusFourier_parseval (f : (κ → ZMod q) → ℂ) :
    ∑ η, Complex.normSq (torusFourier f η) = ∑ U, Complex.normSq (f U) := by
  have hpt : ∀ η : κ → ZMod q, ((Complex.normSq (torusFourier f η) : ℝ) : ℂ) =
      ((q : ℂ) ^ Fintype.card κ)⁻¹ *
        ∑ U, ∑ V, (f U * star (f V)) * torusChar (V - U) η := by
    intro η
    rw [← Complex.mul_conj, torusFourier, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
      torusScale_mul_self, torusCoeff, map_sum, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
    have hs : (starRingEnd ℂ) (torusChar (-η) V) = torusChar η V := by
      have := star_torusChar (-η) V
      rwa [neg_neg] at this
    have hU : torusChar (-η) U = torusChar (-U) η := by
      rw [torusChar, torusChar]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
    rw [map_mul, hs, hU, torusChar_comm η V, sub_eq_add_neg, torusChar_add_left]
    simp only [Complex.star_def]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp only [hpt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hin : ∀ U : κ → ZMod q, ∑ η, ∑ V, (f U * star (f V)) * torusChar (V - U) η =
      (q : ℂ) ^ Fintype.card κ * ((Complex.normSq (f U) : ℝ) : ℂ) := by
    intro U
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_torusChar, sub_eq_zero]
    rw [Finset.sum_eq_single U]
    · rw [ite_eq_left rfl, ← Complex.mul_conj]
      simp only [Complex.star_def]
      ring
    · intro V _ hV
      rw [ite_eq_right hV, mul_zero]
    · simp
  simp only [hin, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ torusCard_ne_zero, one_mul]

/-- The transform of `U ↦ ĥ(-U)` is `h`: the inverse transform. -/
theorem torusFourier_inverse (h : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusFourier (fun U => torusFourier h (-U)) η = h η := by
  have hpt : ∀ U : κ → ZMod q, torusFourier h (-U) =
      (((Real.sqrt ((q : ℝ) ^ Fintype.card κ))⁻¹ : ℝ) : ℂ) * ∑ ξ, h ξ * torusChar ξ U := by
    intro U
    simp only [torusFourier, torusCoeff, neg_neg, torusChar_comm U]
  simp only [hpt]
  rw [torusFourier_const_mul, torusFourier, ← mul_assoc, torusScale_mul_self, torusCoeff]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hin : ∀ ξ : κ → ZMod q, ∑ U, h ξ * torusChar ξ U * torusChar (-η) U =
      if ξ = η then (q : ℂ) ^ Fintype.card κ * h η else 0 := by
    intro ξ
    have : ∀ U, h ξ * torusChar ξ U * torusChar (-η) U = h ξ * torusChar (ξ - η) U := by
      intro U
      rw [sub_eq_add_neg, torusChar_add_left, mul_assoc]
    simp only [this, ← Finset.mul_sum, sum_torusChar, sub_eq_zero]
    split_ifs with hξ
    · rw [hξ, mul_comm]
    · rw [mul_zero]
  simp only [hin]
  rw [Finset.sum_ite_eq' Finset.univ η, ite_eq_left (Finset.mem_univ η), ← mul_assoc,
    inv_mul_cancel₀ torusCard_ne_zero, one_mul]

/-- **Discarding a part of the transform.** If the transform of `g` has squared mass at most `ε`
outside `G`, some `g'` with transform supported on `G` has norm at most that of `g` and squared
distance at most `ε` from it. -/
theorem exists_truncated_amplitude (g : (κ → ZMod q) → ℂ) (G : Set (κ → ZMod q))
    [DecidablePred (· ∈ G)] {ε : ℝ}
    (hG : ∑ η ∈ Finset.univ.filter (fun η => η ∉ G), Complex.normSq (torusFourier g η) ≤ ε) :
    ∃ g' : (κ → ZMod q) → ℂ, (∀ η, η ∉ G → torusFourier g' η = 0) ∧
      ∑ U, Complex.normSq (g' U) ≤ ∑ U, Complex.normSq (g U) ∧
      ∑ U, Complex.normSq (g' U - g U) ≤ ε := by
  set mask : (κ → ZMod q) → ℂ := fun η => if η ∈ G then torusFourier g η else 0 with hmask
  set g' : (κ → ZMod q) → ℂ := fun U => torusFourier mask (-U) with hg'
  have hF : ∀ η, torusFourier g' η = mask η := fun η => torusFourier_inverse mask η
  refine ⟨g', fun η hη => ?_, ?_, ?_⟩
  · rw [hF, hmask]
    exact ite_eq_right hη
  · rw [← torusFourier_parseval g', ← torusFourier_parseval g]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [hF, hmask]
    simp only
    split_ifs
    · exact le_rfl
    · rw [Complex.normSq_zero]
      exact Complex.normSq_nonneg _
  · have h := torusFourier_parseval (g' - g)
    simp only [Pi.sub_apply] at h
    rw [← h]
    refine le_trans (le_of_eq ?_) hG
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [torusFourier_sub, hF, hmask]
    simp only
    by_cases hη : η ∈ G
    · simp [hη]
    · simp [hη]

/-! ### Functions spanned by a set of characters -/

/-- The functions on the torus spanned by the characters with frequency in `V`. -/
def charSpan (V : Set (κ → ZMod q)) : Submodule ℂ ((κ → ZMod q) → ℂ) :=
  Submodule.span ℂ (torusChar '' V)

theorem torusChar_mem_charSpan {V : Set (κ → ZMod q)} {v : κ → ZMod q} (hv : v ∈ V) :
    torusChar v ∈ charSpan V := Submodule.subset_span ⟨v, hv, rfl⟩

theorem charSpan_mono {V V' : Set (κ → ZMod q)} (h : V ⊆ V') : charSpan V ≤ charSpan V' :=
  Submodule.span_mono (Set.image_mono h)

/-- Multiplying by a character translates the frequencies. -/
theorem torusChar_mul_mem_charSpan {V V' : Set (κ → ZMod q)} {v : κ → ZMod q}
    (h : ∀ w ∈ V, v + w ∈ V') {f : (κ → ZMod q) → ℂ} (hf : f ∈ charSpan V) :
    (fun t => torusChar v t * f t) ∈ charSpan V' := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨w, hw, rfl⟩ := hf
      have e : (fun t => torusChar v t * torusChar w t) = torusChar (v + w) :=
        funext fun t => (torusChar_add_left v w t).symm
      rw [e]
      exact torusChar_mem_charSpan (h w hw)
  | zero =>
      have e : (fun t => torusChar v t * (0 : (κ → ZMod q) → ℂ) t) = 0 := by
        funext t
        simp
      rw [e]
      exact zero_mem _
  | add f g _ _ hf hg =>
      have e : (fun t => torusChar v t * (f + g) t) =
          (fun t => torusChar v t * f t) + fun t => torusChar v t * g t := by
        funext t
        simp [mul_add]
      rw [e]
      exact add_mem hf hg
  | smul c f _ hf =>
      have e : (fun t => torusChar v t * (c • f) t) = c • fun t => torusChar v t * f t := by
        funext t
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact Submodule.smul_mem _ _ hf

/-- The squared modulus has the differences of the frequencies. -/
theorem mul_star_mem_charSpan {V : Set (κ → ZMod q)} {f g : (κ → ZMod q) → ℂ}
    (hf : f ∈ charSpan V) (hg : g ∈ charSpan V) :
    (fun t => f t * star (g t)) ∈ charSpan {v | ∃ w ∈ V, ∃ w' ∈ V, v = w - w'} := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨w', hw', rfl⟩ := hg
      have e : (fun t => f t * star (torusChar w' t)) = fun t => torusChar (-w') t * f t := by
        funext t
        rw [star_torusChar, mul_comm]
      rw [e]
      exact torusChar_mul_mem_charSpan (V' := {v | ∃ w ∈ V, ∃ w' ∈ V, v = w - w'})
        (fun w hw => ⟨w, hw, w', hw', by abel⟩) hf
  | zero =>
      have e : (fun t => f t * star ((0 : (κ → ZMod q) → ℂ) t)) = 0 := by
        funext t
        simp
      rw [e]
      exact zero_mem _
  | add g g' _ _ h h' =>
      have e : (fun t => f t * star ((g + g') t)) =
          (fun t => f t * star (g t)) + fun t => f t * star (g' t) := by
        funext t
        simp [mul_add]
      rw [e]
      exact add_mem h h'
  | smul c g _ h =>
      have e : (fun t => f t * star ((c • g) t)) = star c • fun t => f t * star (g t) := by
        funext t
        simp only [Pi.smul_apply, smul_eq_mul, star_mul']
        ring
      rw [e]
      exact Submodule.smul_mem _ _ h

/-- A function spanned by the characters of `V` has no other Fourier coefficients. -/
theorem mem_of_torusCoeff_ne_zero {V : Set (κ → ZMod q)} {f : (κ → ZMod q) → ℂ}
    (hf : f ∈ charSpan V) {w : κ → ZMod q} (hw : torusCoeff f w ≠ 0) : w ∈ V := by
  by_contra hV
  refine hw ?_
  clear hw
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨v, hv, rfl⟩ := hf
      have hvw : v - w ≠ 0 := fun h => hV (by rwa [sub_eq_zero.mp h] at hv)
      have e : torusCoeff (torusChar v) w = ∑ x, torusChar (v - w) x := by
        rw [torusCoeff]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sub_eq_add_neg, torusChar_add_left]
      rw [e, sum_torusChar, ite_eq_right hvw]
  | zero => simp [torusCoeff]
  | add f g _ _ hf hg => rw [torusCoeff_add, hf, hg, add_zero]
  | smul c f _ hf => rw [torusCoeff_smul, hf, mul_zero]

end Torus

/-! ## Affine families of inputs -/

/-- **An affine family of oracle inputs** over `ℤ/q`, with nuisance coordinates `κ` and
parameters `ι`. -/
structure AffineFamily (I κ ι : Type) (q : ℕ) where
  /-- The constant term. -/
  base : I → ZMod q
  /-- The coefficients of the nuisance coordinates. -/
  nuis : I → κ → ZMod q
  /-- The coefficients of the parameters. -/
  param : I → ι → ZMod q

/-- The label of a basis state: the address and the answer frequency of an active, nonblank query;
`none` for an idle address or a blank answer. -/
def zqLabel {I W : Type} {q : ℕ} : QBasis I (ZMod q) W → Option (I × ZMod q)
  | (some i, some c, _) => some (i, c)
  | _ => none

namespace AffineFamily

variable {I κ ι O W : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ] [Fintype ι]
  [DecidableEq ι] [Fintype W] [DecidableEq W] [DecidableEq O] {q : ℕ} [NeZero q]
  (D : AffineFamily I κ ι q)

/-- The input with nuisance point `U` and parameter `t`. -/
def input (U : κ → ZMod q) (t : ι → ZMod q) : I → ZMod q :=
  fun i => D.base i + ∑ k, D.nuis i k * U k + ∑ j, D.param i j * t j

/-- The translation of a label in the Fourier variable of the nuisance point. -/
def shift : Option (I × ZMod q) → κ → ZMod q
  | none => 0
  | some (i, c) => fun k => c * D.nuis i k

/-- The frequency of a label in the parameter. -/
def freq : Option (I × ZMod q) → ι → ZMod q
  | none => 0
  | some (i, c) => fun j => c * D.param i j

/-- The constant phase of a label. -/
def basePhase : Option (I × ZMod q) → ℂ
  | none => 1
  | some (i, c) => ZMod.stdAddChar (c * D.base i)

/-- The probability that `A` announces `o` after `T` phase queries on `a(U, t)`, averaged over `U`
with the weights `|g(U)|²`. -/
def accept (A : QAlg I (ZMod q) O W) (T : ℕ) (o : O) (g : (κ → ZMod q) → ℂ)
    (t : ι → ZMod q) : ℝ :=
  ∑ U, Complex.normSq (g U) * qProb A.readout (zqState A (D.input U t) T) o

/-- The frequencies of the length-`T` histories that end at `η` and start in `G`. -/
def freqAt (G : Set (κ → ZMod q)) (T : ℕ) (η : κ → ZMod q) : Set (ι → ZMod q) :=
  {w | ∃ h : Fin T → Option (I × ZMod q), η - ∑ r, D.shift (h r) ∈ G ∧ w = ∑ r, D.freq (h r)}

/-- The character of `zqChar` is the standard one. -/
theorem zqChar_eq_stdAddChar (c x : ZMod q) : zqChar c x = ZMod.stdAddChar (c * x) := by
  have h := ZMod.stdAddChar_coe (N := q) (((c * x).val : ℕ) : ℤ)
  have hv : ((((c * x).val : ℕ) : ℤ) : ZMod q) = c * x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hv] at h
  rw [h, zqChar, zqRoot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The phase of a query on `a(U, t)`. -/
theorem phaseZqSign_input (U : κ → ZMod q) (t : ι → ZMod q) (p : QBasis I (ZMod q) W) :
    phaseZqSign (D.input U t) p =
      D.basePhase (zqLabel p) * torusChar (D.shift (zqLabel p)) U *
        torusChar (D.freq (zqLabel p)) t := by
  rcases p with ⟨_ | i, _ | c, w⟩
  · simp [phaseZqSign, zqLabel, basePhase, shift, freq]
  · simp [phaseZqSign, zqLabel, basePhase, shift, freq]
  · simp [phaseZqSign, zqLabel, basePhase, shift, freq]
  · simp only [phaseZqSign, zqLabel, basePhase, shift, freq, zqChar_eq_stdAddChar, torusChar,
      ← AddChar.map_add_eq_mul, input]
    congr 1
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc]

theorem shift_succ_mem {G : Set (κ → ZMod q)} {T : ℕ} {η : κ → ZMod q}
    (l : Option (I × ZMod q)) {w : ι → ZMod q} (hw : w ∈ D.freqAt G T (η - D.shift l)) :
    D.freq l + w ∈ D.freqAt G (T + 1) η := by
  obtain ⟨h, hG, rfl⟩ := hw
  refine ⟨Fin.cons l h, ?_, ?_⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rwa [← sub_sub]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- **The amplitudes are spanned by the frequencies of compatible histories.** -/
theorem amplitude_mem (A : QAlg I (ZMod q) O W) {g : (κ → ZMod q) → ℂ} {G : Set (κ → ZMod q)}
    (hg : ∀ η, η ∉ G → torusFourier g η = 0) (T : ℕ) (η : κ → ZMod q)
    (p : QBasis I (ZMod q) W) :
    (fun t => torusFourier (fun U => g U * zqState A (D.input U t) T p) η) ∈
      charSpan (D.freqAt G T η) := by
  induction T generalizing η p with
  | zero =>
      have e : (fun t : ι → ZMod q =>
          torusFourier (fun U => g U * zqState A (D.input U t) 0 p) η) =
          (torusFourier g η * (A.step 0 *ᵥ A.init) p) • torusChar (0 : ι → ZMod q) := by
        funext t
        simp only [zqState_zero, Pi.smul_apply, smul_eq_mul, torusChar_zero_left, mul_one]
        exact torusFourier_mul_const _ _ _
      rw [e]
      by_cases hη : η ∈ G
      · refine Submodule.smul_mem _ _ (torusChar_mem_charSpan ⟨Fin.elim0, ?_, ?_⟩)
        · simpa using hη
        · simp
      · rw [hg η hη, zero_mul, zero_smul]
        exact zero_mem _
  | succ T ih =>
      have e : (fun t : ι → ZMod q =>
          torusFourier (fun U => g U * zqState A (D.input U t) (T + 1) p) η) =
          ∑ r, (A.step (T + 1) p r * D.basePhase (zqLabel r)) •
            fun t => torusChar (D.freq (zqLabel r)) t *
              torusFourier (fun U => g U * zqState A (D.input U t) T r)
                (η - D.shift (zqLabel r)) := by
        funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hin : (fun U => g U * zqState A (D.input U t) (T + 1) p) =
            fun U => ∑ r, (A.step (T + 1) p r * D.basePhase (zqLabel r) *
              torusChar (D.freq (zqLabel r)) t) *
              (torusChar (D.shift (zqLabel r)) U * (g U * zqState A (D.input U t) T r)) := by
          funext U
          rw [zqState_succ, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [phaseZqOracleMat, Matrix.mulVec_diagonal, phaseZqSign_input]
          ring
        rw [hin, torusFourier_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [torusFourier_const_mul, torusFourier_char_mul]
        ring
      rw [e]
      refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
      exact torusChar_mul_mem_charSpan (fun w hw => D.shift_succ_mem (zqLabel r) hw)
        (ih (η - D.shift (zqLabel r)) r)

/-- The acceptance probability as a sum of squared amplitudes over the Fourier variable. -/
theorem accept_eq_sum (A : QAlg I (ZMod q) O W) (T : ℕ) (o : O) (g : (κ → ZMod q) → ℂ)
    (t : ι → ZMod q) :
    ((D.accept A T o g t : ℝ) : ℂ) = ∑ p ∈ Finset.univ.filter (fun p => A.readout p = o), ∑ η,
      torusFourier (fun U => g U * zqState A (D.input U t) T p) η *
        star (torusFourier (fun U => g U * zqState A (D.input U t) T p) η) := by
  have h : D.accept A T o g t =
      ∑ p ∈ Finset.univ.filter (fun p => A.readout p = o), ∑ η,
        Complex.normSq (torusFourier (fun U => g U * zqState A (D.input U t) T p) η) := by
    simp only [torusFourier_parseval, accept, qProb, Finset.mul_sum, Complex.normSq_mul,
      Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rfl
    · simp
  rw [h]
  push_cast
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun η _ => ?_
  rw [← Complex.mul_conj]
  rfl

/-- **Fourier support of the acceptance probability.** If the transform of `g` vanishes outside
`G`, every frequency of `t ↦ D.accept A T o g t` with a nonzero coefficient is the difference of
the frequencies of two length-`T` histories that start in `G` and end at the same point `η`. -/
theorem mem_of_torusCoeff_accept_ne_zero (A : QAlg I (ZMod q) O W) {T : ℕ} {o : O}
    {g : (κ → ZMod q) → ℂ} {G : Set (κ → ZMod q)} (hg : ∀ η, η ∉ G → torusFourier g η = 0)
    {w : ι → ZMod q} (hw : torusCoeff (fun t => ((D.accept A T o g t : ℝ) : ℂ)) w ≠ 0) :
    ∃ (η : κ → ZMod q) (h h' : Fin T → Option (I × ZMod q)),
      η - ∑ r, D.shift (h r) ∈ G ∧ η - ∑ r, D.shift (h' r) ∈ G ∧
        w = ∑ r, D.freq (h r) - ∑ r, D.freq (h' r) := by
  have hmem : (fun t => ((D.accept A T o g t : ℝ) : ℂ)) ∈
      charSpan {v : ι → ZMod q | ∃ η, ∃ u ∈ D.freqAt G T η, ∃ u' ∈ D.freqAt G T η,
        v = u - u'} := by
    have e : (fun t => ((D.accept A T o g t : ℝ) : ℂ)) =
        ∑ p ∈ Finset.univ.filter (fun p => A.readout p = o), ∑ η, fun t =>
          torusFourier (fun U => g U * zqState A (D.input U t) T p) η *
            star (torusFourier (fun U => g U * zqState A (D.input U t) T p) η) := by
      funext t
      rw [accept_eq_sum]
      simp only [Finset.sum_apply]
    rw [e]
    refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun η _ => ?_
    have ha := D.amplitude_mem A hg T η p
    have hsub : {v : ι → ZMod q | ∃ u ∈ D.freqAt G T η, ∃ u' ∈ D.freqAt G T η, v = u - u'} ⊆
        {v : ι → ZMod q | ∃ η, ∃ u ∈ D.freqAt G T η, ∃ u' ∈ D.freqAt G T η, v = u - u'} :=
      fun v hv => ⟨η, hv⟩
    exact charSpan_mono hsub (mul_star_mem_charSpan ha ha)
  obtain ⟨η, u, ⟨h, hG, rfl⟩, u', ⟨h', hG', rfl⟩, rfl⟩ := mem_of_torusCoeff_ne_zero hmem hw
  exact ⟨η, h, h', hG, hG', rfl⟩

theorem accept_nonneg (A : QAlg I (ZMod q) O W) (T : ℕ) (o : O) (g : (κ → ZMod q) → ℂ)
    (t : ι → ZMod q) : 0 ≤ D.accept A T o g t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Complex.normSq_nonneg _) (qProb_nonneg _ _ _)

/-- The outcome probability of one run. -/
theorem qProb_zqState_le_one (A : QAlg I (ZMod q) O W) (T : ℕ) (o : O) (a : I → ZMod q) :
    qProb A.readout (zqState A a T) o ≤ 1 := by
  have h : qProb A.readout (zqState A a T) o ≤ qNormSq (zqState A a T) := by
    rw [qProb, qNormSq_def]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · exact le_rfl
    · exact Complex.normSq_nonneg _
  exact h.trans (zqState_isQState A a T).le

/-- The acceptance probability is at most the mass of `g`, at every point of the torus. -/
theorem accept_le (A : QAlg I (ZMod q) O W) (T : ℕ) (o : O) (g : (κ → ZMod q) → ℂ)
    (t : ι → ZMod q) : D.accept A T o g t ≤ ∑ U, Complex.normSq (g U) :=
  Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (Complex.normSq_nonneg _)
    (qProb_zqState_le_one A T o _)

/-- The acceptance probability moves by at most `2 √ε` when the amplitude moves by squared distance
`ε`, uniformly in the parameter. -/
theorem abs_accept_sub_le (A : QAlg I (ZMod q) O W) (T : ℕ) (o : O) {g g' : (κ → ZMod q) → ℂ}
    (hg : ∑ U, Complex.normSq (g U) ≤ 1) (hg' : ∑ U, Complex.normSq (g' U) ≤ 1) {ε : ℝ}
    (hε : ∑ U, Complex.normSq (g' U - g U) ≤ ε) (t : ι → ZMod q) :
    |D.accept A T o g' t - D.accept A T o g t| ≤ 2 * Real.sqrt ε := by
  have hterm : ∀ U, |Complex.normSq (g' U) * qProb A.readout (zqState A (D.input U t) T) o -
      Complex.normSq (g U) * qProb A.readout (zqState A (D.input U t) T) o| ≤
      ‖g' U - g U‖ * (‖g' U‖ + ‖g U‖) := by
    intro U
    have h0 : 0 ≤ qProb A.readout (zqState A (D.input U t) T) o := qProb_nonneg _ _ _
    have h1 := qProb_zqState_le_one A T o (D.input U t)
    rw [← sub_mul, abs_mul, abs_of_nonneg h0]
    refine (mul_le_of_le_one_right (abs_nonneg _) h1).trans ?_
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sq_sub_sq, abs_mul, mul_comm,
      abs_of_nonneg (by positivity : 0 ≤ ‖g' U‖ + ‖g U‖)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun U => ‖g' U - g U‖)
    (fun U => ‖g' U‖ + ‖g U‖)
  have h₁ : Real.sqrt (∑ U, ‖g' U - g U‖ ^ 2) ≤ Real.sqrt ε := by
    refine Real.sqrt_le_sqrt ?_
    simpa only [Complex.normSq_eq_norm_sq] using hε
  have h₂ : Real.sqrt (∑ U, (‖g' U‖ + ‖g U‖) ^ 2) ≤ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp only [Complex.normSq_eq_norm_sq] at hg hg'
    calc ∑ U, (‖g' U‖ + ‖g U‖) ^ 2 ≤ ∑ U, (2 * ‖g' U‖ ^ 2 + 2 * ‖g U‖ ^ 2) :=
          Finset.sum_le_sum fun U _ => by nlinarith [sq_nonneg (‖g' U‖ - ‖g U‖)]
      _ = 2 * ∑ U, ‖g' U‖ ^ 2 + 2 * ∑ U, ‖g U‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 ^ 2 := by linarith
  rw [accept, accept, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ U, |Complex.normSq (g' U) * qProb A.readout (zqState A (D.input U t) T) o -
        Complex.normSq (g U) * qProb A.readout (zqState A (D.input U t) T) o| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ U, ‖g' U - g U‖ * (‖g' U‖ + ‖g U‖) := Finset.sum_le_sum fun U _ => hterm U
    _ ≤ Real.sqrt (∑ U, ‖g' U - g U‖ ^ 2) * Real.sqrt (∑ U, (‖g' U‖ + ‖g U‖) ^ 2) := hcs
    _ ≤ Real.sqrt ε * 2 := mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt ε := mul_comm _ _

/-- **The truncated acceptance function.** Let `g` be a unit amplitude whose transform has squared
mass at most `ε` outside `G`. Some `p : (ℤ/q)^ι → [0, 1]` is within `2 √ε` of `D.accept A T o g` at
every parameter, and each of its frequencies is the difference of the frequencies of two
length-`T` histories that start in `G` and end at the same point `η`. -/
theorem exists_truncated_accept (A : QAlg I (ZMod q) O W) (T : ℕ) (o : O)
    {g : (κ → ZMod q) → ℂ} (hg : ∑ U, Complex.normSq (g U) = 1) (G : Set (κ → ZMod q))
    [DecidablePred (· ∈ G)] {ε : ℝ}
    (hG : ∑ η ∈ Finset.univ.filter (fun η => η ∉ G), Complex.normSq (torusFourier g η) ≤ ε) :
    ∃ p : (ι → ZMod q) → ℝ, (∀ t, 0 ≤ p t ∧ p t ≤ 1) ∧
      (∀ t, |p t - D.accept A T o g t| ≤ 2 * Real.sqrt ε) ∧
      ∀ w, torusCoeff (fun t => ((p t : ℝ) : ℂ)) w ≠ 0 →
        ∃ (η : κ → ZMod q) (h h' : Fin T → Option (I × ZMod q)),
          η - ∑ r, D.shift (h r) ∈ G ∧ η - ∑ r, D.shift (h' r) ∈ G ∧
            w = ∑ r, D.freq (h r) - ∑ r, D.freq (h' r) := by
  obtain ⟨g', hsupp, hnorm, hdist⟩ := exists_truncated_amplitude g G hG
  rw [hg] at hnorm
  refine ⟨D.accept A T o g', fun t => ⟨D.accept_nonneg A T o g' t,
    (D.accept_le A T o g' t).trans hnorm⟩, fun t => ?_, fun w hw => ?_⟩
  · exact D.abs_accept_sub_le A T o hg.le hnorm hdist t
  · exact D.mem_of_torusCoeff_accept_ne_zero A hsupp hw

/-- The alternating sum of an acceptance function that is at least `a` at the empty set and
vanishes on the odd sets is at least `a / 2ᵐ`: the even terms are nonnegative. -/
theorem le_altSum_accept (A : QAlg I (ZMod q) O W) (T : ℕ) (o : O) (g : (κ → ZMod q) → ℂ) {a : ℝ}
    (hnull : a ≤ D.accept A T o g (boolPt ∅))
    (hodd : ∀ S : Finset ι, Odd S.card → D.accept A T o g (boolPt S) = 0) :
    a / 2 ^ Fintype.card ι ≤
      ‖altSum fun t => ((D.accept A T o g t : ℝ) : ℂ)‖ := by
  set s : ℝ := ∑ S : Finset ι, (-1) ^ S.card * D.accept A T o g (boolPt S) with hs
  have hreal : altSum (fun t => ((D.accept A T o g t : ℝ) : ℂ)) =
      (((2 ^ Fintype.card ι)⁻¹ * s : ℝ) : ℂ) := by
    rw [altSum, hs]
    push_cast
    rfl
  have hle : a ≤ s := by
    rw [hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
    simp only [Finset.card_empty, pow_zero, one_mul]
    refine le_add_of_le_of_nonneg hnull (Finset.sum_nonneg fun S _ => ?_)
    rcases Nat.even_or_odd S.card with h | h
    · rw [h.neg_one_pow, one_mul]
      exact D.accept_nonneg A T o g _
    · rw [hodd S h, mul_zero]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_abs_self _)

/-- **One-sided acceptance forces an expensive pair of histories.** Let `m = |ι|`. Suppose that on
the Boolean cube of parameters the acceptance probability is at least `a` at the empty set and zero
on every odd set, that `g` is a unit amplitude whose transform has squared mass at most `ε` outside
`G`, and that `4⁻ᵐ < a / 2ᵐ - 2 √ε`. Then two length-`T` histories that start in `G` and end at the
same point have frequencies whose difference has more than `m / 2` coordinates above the cutoff
`⌊q / 2¹⁶⌋`. -/
theorem exists_large_history_pair (hq : 2 ≤ q) (A : QAlg I (ZMod q) O W) (T : ℕ) (o : O)
    {g : (κ → ZMod q) → ℂ} (hg : ∑ U, Complex.normSq (g U) = 1) (G : Set (κ → ZMod q))
    [DecidablePred (· ∈ G)] {ε a : ℝ}
    (hG : ∑ η ∈ Finset.univ.filter (fun η => η ∉ G), Complex.normSq (torusFourier g η) ≤ ε)
    (hnull : a ≤ D.accept A T o g (boolPt ∅))
    (hodd : ∀ S : Finset ι, Odd S.card → D.accept A T o g (boolPt S) = 0)
    (hgap : (1 / 4 : ℝ) ^ Fintype.card ι < a / 2 ^ Fintype.card ι - 2 * Real.sqrt ε) :
    ∃ (η : κ → ZMod q) (h h' : Fin T → Option (I × ZMod q)),
      η - ∑ r, D.shift (h r) ∈ G ∧ η - ∑ r, D.shift (h' r) ∈ G ∧
        Fintype.card ι <
          2 * (largeFreq (∑ r, D.freq (h r) - ∑ r, D.freq (h' r))).card := by
  obtain ⟨p, hp, hclose, hsupp⟩ := D.exists_truncated_accept A T o hg G hG
  have halt := D.le_altSum_accept A T o g hnull hodd
  have hdiff : ‖altSum (fun t => ((p t : ℝ) : ℂ)) -
      altSum (fun t => ((D.accept A T o g t : ℝ) : ℂ))‖ ≤ 2 * Real.sqrt ε := by
    have e : altSum (fun t => ((p t : ℝ) : ℂ)) -
        altSum (fun t => ((D.accept A T o g t : ℝ) : ℂ)) =
        ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ S : Finset ι, (-1) ^ S.card *
          ((p (boolPt S) - D.accept A T o g (boolPt S) : ℝ) : ℂ) := by
      rw [altSum, altSum, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      push_cast
      ring
    have hsum : ‖∑ S : Finset ι, (-1 : ℂ) ^ S.card *
        ((p (boolPt S) - D.accept A T o g (boolPt S) : ℝ) : ℂ)‖ ≤
        2 ^ Fintype.card ι * (2 * Real.sqrt ε) := by
      calc _ ≤ ∑ _S : Finset ι, 2 * Real.sqrt ε := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real]
            exact hclose _
        _ = 2 ^ Fintype.card ι * (2 * Real.sqrt ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
            push_cast
            rfl
    rw [e, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    calc ((2 : ℝ) ^ Fintype.card ι)⁻¹ * _
        ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (2 ^ Fintype.card ι * (2 * Real.sqrt ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * Real.sqrt ε := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hbig : (1 / 4 : ℝ) ^ Fintype.card ι < ‖altSum fun t => ((p t : ℝ) : ℂ)‖ := by
    have h := norm_sub_norm_le (altSum fun t => ((D.accept A T o g t : ℝ) : ℂ))
      (altSum fun t => ((p t : ℝ) : ℂ))
    rw [norm_sub_rev] at h
    linarith
  have hbound : ∀ t, ‖((p t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp t).1]
    exact (hp t).2
  obtain ⟨w, hw, hcard⟩ := exists_large_frequency hq hbound hbig
  obtain ⟨η, h, h', h₁, h₂, rfl⟩ := hsupp w hw
  exact ⟨η, h, h', h₁, h₂, hcard⟩

end AffineFamily

/-! ## Adapters: the value oracle and the additive oracle -/

section Adapters

variable {I O W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [DecidableEq O]
  {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The phase-model simulation of a value-oracle algorithm over an alphabet identified with
`ℤ/q`. -/
def QAlg.simValueToZq (e : σ ≃ ZMod q) (A : QAlg I σ O W) (T : ℕ) :
    QAlg I (ZMod q) O (Option (ZMod q) × W) := (A.relabel e).simStdToZq T

/-- **The value oracle in the phase model**: `2T` phase queries on the relabeled input have exactly
the output law of `T` value queries. -/
theorem qProb_simValueToZq (e : σ ≃ ZMod q) (A : QAlg I σ O W) (T : ℕ) (a : I → σ) (o : O) :
    qProb (A.simValueToZq e T).readout
      (zqState (A.simValueToZq e T) (fun i => e (a i)) (2 * T)) o = A.prob a T o := by
  have h := zqSuccessProbOn_simStdToZq (X := Unit) (A.relabel e) T (fun _ i => e (a i))
    (fun _ y => y = o) ()
  rw [zqSuccessProbOn, successProbOn, goodProb_eq, goodProb_eq] at h
  rw [QAlg.simValueToZq, h, relabel_state, QAlg.prob]
  change qProb (fun p => A.readout ((basisRelabel e).symm p))
    (fun p => A.state a T ((basisRelabel e).symm p)) o = _
  rw [qProb_comp_equiv]

/-- The phase-model algorithm of a `T`-query additive-oracle algorithm: every additive query is one
phase query in the Fourier basis of the answer register. The last gate returns to the original
basis. -/
def QAlg.addToZq (A : QAlg I (ZMod q) O W) (T : ℕ) : QAlg I (ZMod q) O W where
  init := A.init
  init_isQState := A.init_isQState
  step k := (if k < T then ansFourierZqᴴ else 1) * A.step k * (if k = 0 then 1 else ansFourierZq)
  step_unitary k := by
    have hF := ansFourierZq_mem_unitaryGroup (ι := I) (q := q) (W := W)
    refine mul_mem (mul_mem ?_ (A.step_unitary k)) ?_
    · split_ifs
      · exact conjTranspose_mem_qUnitary hF
      · exact one_mem_qUnitary
    · split_ifs
      · exact one_mem_qUnitary
      · exact hF
  readout := A.readout

theorem zqState_addToZq (A : QAlg I (ZMod q) O W) (T : ℕ) (a : I → ZMod q) {t : ℕ}
    (ht : t ≤ T) :
    zqState (A.addToZq T) a t =
      (if t < T then ansFourierZqᴴ else 1) *ᵥ addState A a t := by
  induction t with
  | zero =>
      rw [zqState_zero, addState_zero]
      simp only [QAlg.addToZq, ite_true, Matrix.mul_one]
      rw [← Matrix.mulVec_mulVec]
  | succ t ih =>
      rw [zqState_succ, ih (by omega), addState_succ, ite_eq_left (by omega : t < T),
        addOracleMat_eq_fourier_phase]
      simp only [QAlg.addToZq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **The additive oracle in the phase model**: `T` phase queries have exactly the output law of
`T` additive queries. -/
theorem qProb_addToZq (A : QAlg I (ZMod q) O W) (T : ℕ) (a : I → ZMod q) (o : O) :
    qProb (A.addToZq T).readout (zqState (A.addToZq T) a T) o =
      qProb A.readout (addState A a T) o := by
  rw [zqState_addToZq A T a le_rfl, ite_eq_right (lt_irrefl T), Matrix.one_mulVec]
  rfl

end Adapters

end

end QuantumQueryComplexity
