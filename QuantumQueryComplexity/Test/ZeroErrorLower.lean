import QuantumQueryComplexity.Quantum.LowerBound.PhaseMatrix
import QuantumQueryComplexity.Quantum.LowerBound.PhaseSupport
import QuantumQueryComplexity.Quantum.LowerBound.ProductOverlap
import QuantumQueryComplexity.Quantum.Stopping.Measured
import QuantumQueryComplexity.Quantum.Stopping.Program

set_option linter.style.header false
set_option autoImplicit false

/-!
# Acceptance checks for the zero-error lower-bound tools

* A terminal amplitude with **interfering histories**: one phase query at a single address on the
  uniform superposition of all `q` answer frequencies, followed by the Fourier transform of the
  answer register, which mixes them. The acceptance probability is the indicator of `t = 0`; the
  support theorem produces two different histories with one endpoint. When the answer also reads a
  nuisance coordinate whose amplitude has its Fourier transform supported at `0`, the histories end
  at different points and do not interfere.
* A **phase query with nonblank answer contents**, and the native swap oracle on a nonblank answer
  through its phase simulation.
* An unbounded measured computation whose every cutoff has **positive timeout probability**: fair
  coins from one persistent qubit until the first `true`. The law is geometric and the expected
  number of queries is `1`.
* A run that never halts has infinite expected cost.
-/

namespace QuantumQueryComplexity.ZeroErrorAcceptance

open scoped ENNReal Matrix
open Matrix Finset

noncomputable section

/-! ## Phase queries with nonblank answers -/

/-- A phase query at a nonblank answer `c` multiplies by the character of `c · a_i`. -/
theorem phase_nonblank {I W : Type} {q : ℕ} [NeZero q] (a : I → ZMod q) (i : I) (c : ZMod q)
    (w : W) : phaseZqSign a ((some i, some c, w) : QBasis I (ZMod q) W) =
      ZMod.stdAddChar (c * a i) :=
  AffineFamily.zqChar_eq_stdAddChar c (a i)

/-- Idle addresses and blank answers have no phase and no label. -/
theorem phase_blank {I W : Type} {q : ℕ} [NeZero q] (a : I → ZMod q) (i : I) (w : W) :
    phaseZqSign a ((some i, none, w) : QBasis I (ZMod q) W) = 1 ∧
      zqLabel ((some i, none, w) : QBasis I (ZMod q) W) = none :=
  ⟨rfl, rfl⟩

/-- The one-query algorithm that starts at address `i` with the **nonblank** answer `c` and reports
the answer register. -/
def nonblankAlg (q : ℕ) [NeZero q] (c : ZMod q) : QAlg Unit (ZMod q) (Option (ZMod q)) Unit where
  init := qBasis (some (), some c, ())
  init_isQState := isQState_qBasis _
  step := fun _ => 1
  step_unitary := fun _ => one_mem_qUnitary
  readout := fun p => p.2.1

/-- The phase simulation reproduces the native swap on a nonblank answer: the register comes back
blank exactly when it held the value of the input. -/
theorem simulation_nonblank (q : ℕ) [NeZero q] (c x : ZMod q) :
    qProb ((nonblankAlg q c).simValueToZq (Equiv.refl _) 1).readout
      (zqState ((nonblankAlg q c).simValueToZq (Equiv.refl _) 1) (fun _ => x) (2 * 1)) none =
      if c = x then 1 else 0 := by
  have h := qProb_simValueToZq (Equiv.refl (ZMod q)) (nonblankAlg q c) 1 (fun _ => x) none
  simp only [Equiv.refl_apply] at h
  rw [h]
  by_cases hc : c = x
  · subst hc
    simp [QAlg.prob, nonblankAlg, oracleMat_mulVec_qBasis]
  · simp [QAlg.prob, nonblankAlg, oracleMat_mulVec_qBasis, hc, Equiv.swap_apply_of_ne_of_ne]

/-! ## Interfering histories -/

/-- One address; the answer reads the parameter, and the nuisance coordinate with coefficient
`c`. -/
def oneAddr (q : ℕ) (c : ZMod q) : AffineFamily Unit Unit Unit q where
  base _ := 0
  nuis _ _ := c
  param _ _ := 1

/-- The additive-oracle algorithm that adds the value to a register holding `0`. -/
def addOnce (q : ℕ) [NeZero q] : QAlg Unit (ZMod q) (Option (ZMod q)) Unit where
  init := qBasis (some (), some 0, ())
  init_isQState := isQState_qBasis _
  step := fun _ => 1
  step_unitary := fun _ => one_mem_qUnitary
  readout := fun p => p.2.1

/-- In the phase model all `q` answer frequencies are in superposition and interfere at the end:
the amplitude at the answer `0` is `(1/q) ∑_c χ(c x)`, which is `1` at `x = 0` and `0` elsewhere. -/
theorem addOnce_prob (q : ℕ) [NeZero q] (x : ZMod q) :
    qProb ((addOnce q).addToZq 1).readout (zqState ((addOnce q).addToZq 1) (fun _ => x) 1)
      (some 0) = if x = 0 then 1 else 0 := by
  rw [qProb_addToZq]
  have h : addState (addOnce q) (fun _ : Unit => x) 1 = qBasis (some (), some x, ()) := by
    rw [addState_succ, addState_zero]
    simp only [addOnce, Matrix.one_mulVec]
    rw [addOracleMat, qPerm_mulVec_qBasis]
    simp [addOraclePerm, addOracleMap]
  rw [h]
  simp [addOnce]

/-- **Interfering histories.** With no nuisance dependence the acceptance probability is the
indicator of `t = 0`: every frequency has coefficient one, so the histories with different answer
frequencies interfere. The support theorem finds two different histories with one endpoint. -/
theorem interfering_histories (q : ℕ) [NeZero q] (hq : 2 ≤ q) (g : (Unit → ZMod q) → ℂ)
    (hg : ∑ U, Complex.normSq (g U) = 1) :
    (∀ t, (oneAddr q 0).accept ((addOnce q).addToZq 1) 1 (some 0) g t =
      if t () = 0 then 1 else 0) ∧
    ∃ (η : Unit → ZMod q) (h h' : Fin 1 → Option (Unit × ZMod q)), h ≠ h' ∧
      η - ∑ r, (oneAddr q 0).shift (h r) ∈ (Set.univ : Set (Unit → ZMod q)) ∧
      η - ∑ r, (oneAddr q 0).shift (h' r) ∈ (Set.univ : Set (Unit → ZMod q)) ∧
      (fun _ => 1) = ∑ r, (oneAddr q 0).freq (h r) - ∑ r, (oneAddr q 0).freq (h' r) := by
  have hacc : ∀ t, (oneAddr q 0).accept ((addOnce q).addToZq 1) 1 (some 0) g t =
      if t () = 0 then 1 else 0 := by
    intro t
    have hin : ∀ U, (oneAddr q 0).input U t = fun _ => t () := by
      intro U
      funext i
      simp [AffineFamily.input, oneAddr]
    simp only [AffineFamily.accept, hin, addOnce_prob, ← Finset.sum_mul, hg, one_mul]
  refine ⟨hacc, ?_⟩
  have h10 : (1 : ZMod q) ≠ 0 := by
    intro h
    have h' := congrArg ZMod.val h
    rw [ZMod.val_zero, ← Nat.cast_one (R := ZMod q), ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hcoeff : torusCoeff (fun t => (((oneAddr q 0).accept ((addOnce q).addToZq 1) 1 (some 0) g t
      : ℝ) : ℂ)) (fun _ => 1) ≠ 0 := by
    have e : ∀ t : Unit → ZMod q, (((oneAddr q 0).accept ((addOnce q).addToZq 1) 1 (some 0) g t
        : ℝ) : ℂ) * torusChar (-(fun _ => 1)) t = if t = 0 then 1 else 0 := by
      intro t
      rw [hacc]
      by_cases ht : t = 0
      · subst ht
        simp [torusChar]
      · have ht' : t () ≠ 0 := fun h => ht (funext fun _ => h)
        simp [ht, ht']
    rw [torusCoeff, Finset.sum_congr rfl fun t _ => e t]
    simp
  obtain ⟨η, h, h', h₁, h₂, h₃⟩ := (oneAddr q 0).mem_of_torusCoeff_accept_ne_zero _
    (G := Set.univ) (fun η hη => absurd (Set.mem_univ η) hη) hcoeff
  refine ⟨η, h, h', ?_, h₁, h₂, h₃⟩
  rintro rfl
  rw [sub_self] at h₃
  exact h10 (congrFun h₃ ())

/-- **The inaccessible register separates the histories.** When the answer also reads a nuisance
coordinate whose transform is supported at one point, different answer frequencies end at different
points and do not interfere: the acceptance probability has no nonzero frequency. -/
theorem separated_histories (q : ℕ) [NeZero q] (g : (Unit → ZMod q) → ℂ)
    (hg : ∀ η, η ∉ ({0} : Set (Unit → ZMod q)) → torusFourier g η = 0) {w : Unit → ZMod q}
    (hw : w ≠ 0) :
    torusCoeff (fun t => (((oneAddr q 1).accept ((addOnce q).addToZq 1) 1 (some 0) g t
      : ℝ) : ℂ)) w = 0 := by
  by_contra hne
  obtain ⟨η, h, h', h₁, h₂, h₃⟩ := (oneAddr q 1).mem_of_torusCoeff_accept_ne_zero _ hg hne
  have key : ∀ l : Option (Unit × ZMod q), (oneAddr q 1).shift l = (oneAddr q 1).freq l := by
    rintro (_ | ⟨i, c⟩) <;> rfl
  rw [Set.mem_singleton_iff, sub_eq_zero] at h₁ h₂
  refine hw ?_
  rw [h₃]
  simp only [← key]
  rw [← h₁, ← h₂, sub_self]

/-! ## A cutoff with positive timeout probability -/

/-- Fair coins from one persistent register until the first `true`: the Fourier transform of the
answer register over `ℤ/2`, measured, at an idle address. -/
def coins : MeasuredAlg Unit (ZMod 2) Bool Unit Unit where
  init := qBasis (none, some 0, ())
  init_isQState := isQState_qBasis _
  gate _ := ansFourierZq
  gate_unitary _ := ansFourierZq_mem_unitaryGroup
  outcome _ p := decide (p.2.1 = some 1)
  halt h := match h with
    | true :: _ => some ()
    | _ => none

/-- The state after `n` outcomes `false`. -/
theorem coins_gate (z : ℂ) (p : QBasis Unit (ZMod 2) Unit) :
    (ansFourierZq *ᵥ (z • (qBasis (none, some 0, ()) : QBasis Unit (ZMod 2) Unit → ℂ))) p =
      if p.1 = none ∧ p.2.1 ≠ none then z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [Matrix.mulVec_smul]
  have h : (ansFourierZq *ᵥ (qBasis (none, some 0, ()) : QBasis Unit (ZMod 2) Unit → ℂ)) p =
      ansFourierZq p (none, some 0, ()) := by
    simp [Matrix.mulVec, dotProduct, qBasis_apply]
  rw [Pi.smul_apply, h, smul_eq_mul]
  obtain ⟨i, s, w⟩ := p
  rcases i with _ | i <;> rcases s with _ | s
  · simp [ansFourierZq]
  · simp [ansFourierZq, zqChar, one_div]
  · simp [ansFourierZq]
  · simp [ansFourierZq]

theorem coins_branch_false (a : Unit → ZMod 2) (n : ℕ) :
    coins.branch a (List.replicate n false) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) •
        (qBasis (none, some 0, ()) : QBasis Unit (ZMod 2) Unit → ℂ) := by
  have hstep : ∀ z : ℂ, qRestrict (fun p : QBasis Unit (ZMod 2) Unit => decide (p.2.1 = some 1))
      false (ansFourierZq *ᵥ (z • (qBasis (none, some 0, ()) : QBasis Unit (ZMod 2) Unit → ℂ))) =
      (z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • qBasis (none, some 0, ()) := by
    intro z
    funext p
    rw [qRestrict, coins_gate, Pi.smul_apply, qBasis_apply, smul_eq_mul]
    obtain ⟨i, s, w⟩ := p
    rcases i with _ | i
    · rcases s with _ | s
      · simp
      · have hs : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        rcases hs s with rfl | rfl
        · simp [h01]
        · simp [h01.symm]
    · rcases s with _ | s <;> simp
  induction n with
  | zero => simp [MeasuredAlg.branch, coins]
  | succ n ih =>
      cases n with
      | zero =>
          have h := hstep 1
          simp only [one_smul, one_mul] at h
          simpa [MeasuredAlg.branch, coins] using h
      | succ n =>
          have horacle : oracleMat a *ᵥ coins.branch a (List.replicate (n + 1) false) =
              coins.branch a (List.replicate (n + 1) false) := by
            rw [ih, Matrix.mulVec_smul, oracleMat_mulVec_qBasis]
            rfl
          rw [List.replicate_succ, coins.branch_cons_cons a false (by simp), horacle, ih, pow_succ]
          exact hstep _

theorem coins_branch_true (a : Unit → ZMod 2) (n : ℕ) :
    qNormSq (coins.branch a (true :: List.replicate n false)) = (1 / 2 : ℝ) ^ (n + 1) := by
  have hstep : ∀ z : ℂ, qNormSq (qRestrict
      (fun p : QBasis Unit (ZMod 2) Unit => decide (p.2.1 = some 1)) true
      (ansFourierZq *ᵥ (z • (qBasis (none, some 0, ()) : QBasis Unit (ZMod 2) Unit → ℂ)))) =
      Complex.normSq z * (1 / 2) := by
    intro z
    rw [qNormSq_def, Finset.sum_eq_single (none, some 1, ())]
    · rw [qRestrict, coins_gate]
      simp only [decide_true, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, and_self,
        Complex.normSq_mul, Complex.normSq_ofReal]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    · rintro ⟨i, s, w⟩ - hne
      rw [qRestrict, coins_gate]
      by_cases hs : s = some 1
      · subst hs
        rcases i with _ | i
        · exact absurd rfl hne
        · simp
      · simp [hs]
    · simp
  have hnorm : ∀ n : ℕ, Complex.normSq ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) = (1 / 2 : ℝ) ^ n := by
    intro n
    rw [map_pow, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hpre : coins.branch a (true :: List.replicate n false) = qRestrict
      (fun p : QBasis Unit (ZMod 2) Unit => decide (p.2.1 = some 1)) true
      (ansFourierZq *ᵥ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
        (qBasis (none, some 0, ()) : QBasis Unit (ZMod 2) Unit → ℂ))) := by
    cases n with
    | zero => simp [MeasuredAlg.branch, coins]
    | succ n =>
        have horacle : oracleMat a *ᵥ coins.branch a (List.replicate (n + 1) false) =
            coins.branch a (List.replicate (n + 1) false) := by
          rw [coins_branch_false, Matrix.mulVec_smul, oracleMat_mulVec_qBasis]
          rfl
        rw [coins.branch_cons_cons a true (by simp), horacle, coins_branch_false]
        rfl
  rw [hpre, hstep, hnorm, pow_succ]

theorem coins_alive (h : List Bool) :
    coins.alive h = true ↔ h = List.replicate h.length false := by
  induction h with
  | nil => simp [MeasuredAlg.alive]
  | cons m h ih =>
      rw [coins.alive_cons, ih, List.length_cons, List.replicate_succ]
      cases m
      · simp [coins]
      · simp [coins]

theorem coins_result (h : List Bool) :
    coins.result h = some () ↔ ∃ n, h = true :: List.replicate n false := by
  cases h with
  | nil => simp [MeasuredAlg.result]
  | cons m h =>
      rw [MeasuredAlg.result]
      by_cases ha : coins.alive h = true
      · rw [ite_eq_left ha]
        have hh := (coins_alive h).mp ha
        cases m
        · simp [coins]
        · simp only [coins, List.cons.injEq, true_and]
          exact ⟨fun _ => ⟨h.length, hh⟩, fun _ => trivial⟩
      · rw [ite_eq_right ha]
        refine ⟨fun h' => absurd h' (by simp), ?_⟩
        rintro ⟨n, hn⟩
        refine absurd ((coins_alive h).mpr ?_) ha
        simp only [List.cons.injEq] at hn
        rw [hn.2, List.length_replicate]

/-- The law of the number of coins is geometric. -/
theorem coins_halted (a : Unit → ZMod 2) (B : ℕ) :
    coins.halted a B () = ∑ n ∈ Finset.range (B + 1), ENNReal.ofReal ((1 / 2) ^ (n + 1)) := by
  have hset : (MeasuredAlg.transcripts Bool (B + 1)).filter (fun h => coins.result h = some ()) =
      (Finset.range (B + 1)).image fun n => true :: List.replicate n false := by
    ext h
    rw [Finset.mem_filter, MeasuredAlg.mem_transcripts, Finset.mem_image, coins_result]
    constructor
    · rintro ⟨hl, n, rfl⟩
      refine ⟨n, ?_, rfl⟩
      simp only [List.length_cons, List.length_replicate] at hl
      exact Finset.mem_range.mpr (by omega)
    · rintro ⟨n, hn, rfl⟩
      refine ⟨?_, n, rfl⟩
      simp only [List.length_cons, List.length_replicate]
      have := Finset.mem_range.mp hn
      omega
  rw [MeasuredAlg.halted, hset, Finset.sum_image]
  · exact Finset.sum_congr rfl fun n _ => by rw [coins_branch_true]
  · intro n _ n' _ h
    have := congrArg List.length h
    simpa using this

/-- **Positive timeout probability at every cutoff**: after `B` queries the run is still going with
probability `2^{-(B+1)}`. -/
theorem coins_tail (a : Unit → ZMod 2) (B : ℕ) :
    (coins.toPrefixLaw (fun _ : Unit => a)).tail () B = ENNReal.ofReal ((1 / 2) ^ (B + 1)) := by
  have hdone : (coins.toPrefixLaw (fun _ : Unit => a)).done () B +
      ENNReal.ofReal ((1 / 2) ^ (B + 1)) = 1 := by
    have e : (coins.toPrefixLaw (fun _ : Unit => a)).done () B = coins.halted a B () := by
      simp [PrefixLaw.done, MeasuredAlg.toPrefixLaw]
    rw [e, coins_halted]
    induction B with
    | zero =>
        rw [Finset.sum_range_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
    | succ B ih =>
        rw [Finset.sum_range_succ, add_assoc,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have : ((1 : ℝ) / 2) ^ (B + 1 + 1) + (1 / 2) ^ (B + 1 + 1) = (1 / 2) ^ (B + 1) := by
          rw [pow_succ _ (B + 1)]
          ring
        rw [this]
        exact ih (by simp [PrefixLaw.done, MeasuredAlg.toPrefixLaw])
  rw [PrefixLaw.tail]
  have hne : (coins.toPrefixLaw (fun _ : Unit => a)).done () B ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PrefixLaw.done_le_one _ _ _)
  exact ENNReal.sub_eq_of_eq_add hne (by rw [add_comm]; exact hdone.symm)

/-- The timeout outcome of the realized cutoff has that probability. -/
theorem coins_timeout (a : Unit → ZMod 2) (B : ℕ) :
    0 < cutoffLaw (coins.toPrefixLaw (fun _ : Unit => a)).halted B () none := by
  have h := coins_tail a B
  rw [PrefixLaw.tail, PrefixLaw.done] at h
  rw [cutoffLaw, h, ENNReal.toReal_ofReal (by positivity)]
  positivity

/-- **The expected number of queries is one.** -/
theorem coins_expected (a : Unit → ZMod 2) :
    (coins.toPrefixLaw (fun _ : Unit => a)).expected () = 1 := by
  rw [PrefixLaw.expected]
  simp only [coins_tail]
  rw [← ENNReal.ofReal_tsum_of_nonneg fun B => by positivity]
  · have h : ∑' B : ℕ, ((1 : ℝ) / 2) ^ (B + 1) = 1 := by
      simp only [pow_succ]
      rw [tsum_mul_right, tsum_geometric_two]
      norm_num
    rw [h, ENNReal.ofReal_one]
  · simp only [pow_succ]
    exact summable_geometric_two.mul_right _

/-- The same measured computation without a halting rule. -/
def forever : MeasuredAlg Unit (ZMod 2) Bool Unit Unit := { coins with halt := fun _ => none }

/-- A run that never halts has infinite expected cost. -/
theorem forever_expected (a : Unit → ZMod 2) :
    (forever.toPrefixLaw (fun _ : Unit => a)).expected () = ⊤ := by
  refine PrefixLaw.expected_eq_top _ ?_
  have h : ∀ B, (forever.toPrefixLaw (fun _ : Unit => a)).done () B = 0 := by
    intro B
    rw [PrefixLaw.done]
    refine Finset.sum_eq_zero fun o _ => ?_
    refine Finset.sum_eq_zero fun h hh => ?_
    have hr := (Finset.mem_filter.mp hh).2
    cases h with
    | nil => simp [MeasuredAlg.result] at hr
    | cons m h =>
        have hn : forever.result (m :: h) = none := by
          rw [MeasuredAlg.result]
          split_ifs <;> rfl
        rw [hn] at hr
        exact absurd hr (by simp)
  rw [PrefixLaw.Terminates]
  simp [h]

end

end QuantumQueryComplexity.ZeroErrorAcceptance
