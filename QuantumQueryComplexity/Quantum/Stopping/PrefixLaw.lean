import QuantumQueryComplexity.Quantum.ProductRun
import QuantumQueryComplexity.Quantum.Postcomp
import QuantumQueryComplexity.Quantum.PostQuery
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option autoImplicit false

/-!
# Query algorithms with a random number of queries

An algorithm that stops at a random time is described by its cumulative law `halted x B o : ℝ≥0∞`,
the probability that on the input `x` it has returned `o` after at most `B` queries. A
**`PrefixLaw`** is such a law, monotone in `B` and of total mass at most one, together with the one
fact about the model that lower bounds need: for each `B`, **one** `B`-query algorithm of the
library, common to all inputs, returns each `o` with exactly this probability and reports `none`
otherwise (`realize`). Any operational model supplies its own proof of `realize`:
`Stopping/Measured.lean` does so for measured computations with persistent quantum memory,
`Stopping/Program.lean` for finite adaptive trees of fresh subroutine calls.

* `PrefixLaw.expected`: the expected number of queries `∑_B Pr[τ > B]`, in `ℝ≥0∞`. It counts the
  queries along the run (`expected_eq_tsum_haltAt`) and is infinite if the run goes on forever with
  positive probability (`expected_eq_top`).
* `PrefixLaw.ZeroError`: no incorrect output is ever returned, and the run terminates almost surely.
* **`PrefixLaw.le_avg_expected`**: from a lower bound on one-sided decisions to a lower bound on
  expected cost. Suppose every `T`-query Boolean algorithm that accepts a distribution of null
  inputs with probability at least `1/2` and never accepts an input of the class `Bad` has
  `T ≥ ℓ`. If a prefix law returns only accepted outputs on the null inputs and only rejected ones
  on `Bad`, its expected cost **on the null distribution alone** is at least `ℓ / 4`.
* `PrefixLaw.postQuery`: one more query after halting; the expected cost grows by one.
* `StepLaw`: the same with a second cutoff, for models that permit unbounded computation between
  queries. Its values are lower approximations, monotone in each cutoff separately, whose limit in
  the second cutoff is the cumulative law; only the finite `(B, s)` prefixes must be realizable.
  That they come from one joint law of the numbers of queries and steps is the separate property
  `StepLaw.IsJoint`, which the conversion does not use.
-/

namespace QuantumQueryComplexity

open scoped ENNReal
open Finset

noncomputable section

variable {I σ X O : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
  [Fintype O] [DecidableEq O]

/-- The law of the `B`-query cutoff: the completed outputs, and the rest of the mass on `none`. -/
def cutoffLaw (h : X → ℕ → O → ℝ≥0∞) (B : ℕ) (x : X) : Option O → ℝ
  | some o => (h x B o).toReal
  | none => (1 - ∑ o, h x B o).toReal

/-- **A stopping algorithm**, given by its cumulative law and the realizability of each cutoff. -/
structure PrefixLaw (read : X → I → σ) (O : Type) [Fintype O] [DecidableEq O] where
  /-- The probability of having returned `o` after at most `B` queries. -/
  halted : X → ℕ → O → ℝ≥0∞
  mono_halted : ∀ x o, Monotone fun B => halted x B o
  subprob : ∀ x B, (∑ o, halted x B o) ≤ 1
  realize : ∀ B, Realizes read B (cutoffLaw halted B)

/-- **A stopping algorithm with two cutoffs**, `B` on queries and `s` on a second resource such as
computation steps. The values `halted x B s o` are **lower approximations** to the probability of
returning `o` after at most `B` queries, monotone in each cutoff separately; that probability is
their limit in `s` (`StepLaw.limit`), and each of them must be realized by one `B`-query algorithm.

The fields do not say that `halted x B s o` is the joint probability of "at most `B` queries and at
most `s` steps" for a single run. That is the additional property `StepLaw.IsJoint`. The conversion
`StepLaw.le_avg_expected` does not need it, and it also covers second cutoffs that are not a total
count along the run, such as a bound on the steps between two queries. -/
structure StepLaw (read : X → I → σ) (O : Type) [Fintype O] [DecidableEq O] where
  /-- The lower approximation, at the cutoffs `B` and `s`, to the probability of returning `o` after
  at most `B` queries. -/
  halted : X → ℕ → ℕ → O → ℝ≥0∞
  mono_query : ∀ x s o, Monotone fun B => halted x B s o
  mono_step : ∀ x B o, Monotone fun s => halted x B s o
  subprob : ∀ x B s, (∑ o, halted x B s o) ≤ 1
  realize : ∀ B s, Realizes read B (cutoffLaw (fun x B o => halted x B s o) B)

/-- The tail bound of a nonincreasing sequence. -/
theorem cutoff_tail (u : ℕ → ℝ≥0∞) (hu : Antitone u) (B : ℕ) :
    ((B + 1 : ℕ) : ℝ≥0∞) * u B ≤ ∑' t, u t := by
  calc
    _ = ∑ _t ∈ Finset.range (B + 1), u B := by simp
    _ ≤ ∑ t ∈ Finset.range (B + 1), u t :=
        Finset.sum_le_sum fun t ht => hu (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
    _ ≤ _ := ENNReal.sum_le_tsum _

namespace PrefixLaw

variable {read : X → I → σ} (L : PrefixLaw read O)

/-- The probability of having returned some output after at most `B` queries. -/
def done (x : X) (B : ℕ) : ℝ≥0∞ := ∑ o, L.halted x B o

/-- The probability that the run makes more than `B` queries. -/
def tail (x : X) (B : ℕ) : ℝ≥0∞ := 1 - L.done x B

/-- **The expected number of queries** on the input `x`. -/
def expected (x : X) : ℝ≥0∞ := ∑' B, L.tail x B

/-- Almost-sure termination on `x`. -/
def Terminates (x : X) : Prop := ⨆ B, L.done x B = 1

/-- **Zero error** for the relation `Good`: on every input the run terminates almost surely and
never returns an incorrect output. -/
def ZeroError (Good : X → O → Prop) : Prop :=
  ∀ x, L.Terminates x ∧ ∀ B o, ¬ Good x o → L.halted x B o = 0

theorem done_mono (x : X) : Monotone (L.done x) := fun _ _ h =>
  Finset.sum_le_sum fun o _ => L.mono_halted x o h

theorem done_le_one (x : X) (B : ℕ) : L.done x B ≤ 1 := L.subprob x B

theorem halted_le_one (x : X) (B : ℕ) (o : O) : L.halted x B o ≤ 1 :=
  (Finset.single_le_sum (f := fun o => L.halted x B o) (fun _ _ => zero_le)
    (Finset.mem_univ o)).trans (L.subprob x B)

theorem tail_antitone (x : X) : Antitone (L.tail x) := fun _ _ h =>
  tsub_le_tsub_left (L.done_mono x h) 1

theorem done_add_tail (x : X) (B : ℕ) : L.done x B + L.tail x B = 1 :=
  add_tsub_cancel_of_le (L.done_le_one x B)

/-- **Positive probability of running forever costs infinitely many queries.** -/
theorem expected_eq_top {x : X} (h : ¬ L.Terminates x) : L.expected x = ⊤ := by
  have hle : ⨆ B, L.done x B ≤ 1 := iSup_le fun B => L.done_le_one x B
  have hlt : ⨆ B, L.done x B < 1 := lt_of_le_of_ne hle h
  have hpos : 1 - ⨆ B, L.done x B ≠ 0 := (tsub_pos_of_lt hlt).ne'
  rw [expected, eq_top_iff, ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hpos]
  exact ENNReal.tsum_le_tsum fun B => tsub_le_tsub_left (le_iSup (L.done x) B) 1

/-- A finite expected number of queries implies almost-sure termination. -/
theorem terminates_of_expected_ne_top {x : X} (h : L.expected x ≠ ⊤) : L.Terminates x := by
  by_contra hx
  exact h (L.expected_eq_top hx)

/-- The probability that the run returns after exactly `t` queries. -/
def haltAt (x : X) : ℕ → ℝ≥0∞
  | 0 => L.done x 0
  | t + 1 => L.done x (t + 1) - L.done x t

theorem sum_haltAt (x : X) (B : ℕ) : ∑ t ∈ Finset.range (B + 1), L.haltAt x t = L.done x B := by
  induction B with
  | zero => simp [haltAt]
  | succ B ih =>
      rw [Finset.sum_range_succ, ih, haltAt]
      exact add_tsub_cancel_of_le (L.done_mono x (Nat.le_succ B))

/-- **The expected cost counts the queries along the run**: for an almost surely terminating run it
is `∑_t t · Pr[the run returns after exactly t queries]`. -/
theorem expected_eq_tsum_haltAt {x : X} (h : L.Terminates x) :
    L.expected x = ∑' t : ℕ, (t : ℝ≥0∞) * L.haltAt x t := by
  have htot : ∑' t, L.haltAt x t = 1 := by
    rw [ENNReal.tsum_eq_iSup_nat' (Filter.tendsto_add_atTop_nat 1)]
    simp only [L.sum_haltAt]
    exact h
  have htail : ∀ B, L.tail x B = ∑' t, if B < t then L.haltAt x t else 0 := by
    intro B
    have hsplit : L.done x B + ∑' t, (if B < t then L.haltAt x t else 0) = 1 := by
      have hfin : ∑' t, (if t < B + 1 then L.haltAt x t else 0) = L.done x B := by
        rw [tsum_eq_sum (s := Finset.range (B + 1)), ← L.sum_haltAt x B]
        · exact Finset.sum_congr rfl fun t ht => ite_eq_left (Finset.mem_range.mp ht)
        · intro t ht
          exact ite_eq_right fun h' => ht (Finset.mem_range.mpr h')
      rw [← hfin, ← ENNReal.tsum_add, ← htot]
      refine tsum_congr fun t => ?_
      by_cases ht : t < B + 1
      · rw [ite_eq_left ht, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right ht, ite_eq_left (by omega), zero_add]
    have hne : L.done x B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (L.done_le_one x B)
    exact (ENNReal.add_right_inj hne).mp ((L.done_add_tail x B).trans hsplit.symm)
  rw [expected]
  simp only [htail]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun t => ?_
  rw [tsum_eq_sum (s := Finset.range t)]
  · rw [Finset.sum_congr rfl fun B hB => ite_eq_left (Finset.mem_range.mp hB), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  · intro B hB
    exact ite_eq_right fun h' => hB (Finset.mem_range.mpr h')

end PrefixLaw

/-! ## Realizability under classical postprocessing -/

/-- Relabeling the outcomes of a realized law. -/
theorem Realizes.mapOutcome {O₁ O₂ : Type} [Fintype O₁] [DecidableEq O₁] [DecidableEq O₂]
    {read : X → I → σ} {B : ℕ} {P : X → O₁ → ℝ} (h : Realizes read B P) (g : O₁ → O₂) :
    Realizes read B fun x o' => ∑ o ∈ Finset.univ.filter (fun o => g o = o'), P x o := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨W, hW, hW', A.postcomp g, fun x o' => ?_⟩
  simp only [← hA]
  rw [QAlg.prob, QAlg.postcomp_state, QAlg.postcomp_readout, qProb]
  simp only [QAlg.prob, qProb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq]
  simp

namespace StepLaw

variable {read : X → I → σ} (L : StepLaw read O)

/-- **The joint-law property**: the increments over rectangles of cutoffs are nonnegative, as they
are when `halted x B s o` is the probability that one run returns `o` after at most `B` queries and
at most `s` steps. Nothing below assumes it. -/
def IsJoint : Prop := ∀ x B s o,
  L.halted x (B + 1) s o + L.halted x B (s + 1) o ≤ L.halted x (B + 1) (s + 1) o + L.halted x B s o

/-- The cumulative law, with no bound on the second cutoff. -/
def limit (x : X) (B : ℕ) (o : O) : ℝ≥0∞ := ⨆ s, L.halted x B s o

/-- The probability of having returned some output after at most `B` queries. -/
def done (x : X) (B : ℕ) : ℝ≥0∞ := ∑ o, L.limit x B o

/-- The probability that the run makes more than `B` queries or computes forever. -/
def tail (x : X) (B : ℕ) : ℝ≥0∞ := 1 - L.done x B

/-- **The expected number of queries** on the input `x`. -/
def expected (x : X) : ℝ≥0∞ := ∑' B, L.tail x B

/-- Almost-sure termination on `x`. -/
def Terminates (x : X) : Prop := ⨆ B, L.done x B = 1

/-- **Zero error** for the relation `Good`: on every input the run terminates almost surely and
gives no mass to an incorrect output at any pair of cutoffs. -/
def ZeroError (Good : X → O → Prop) : Prop :=
  ∀ x, L.Terminates x ∧ ∀ B s o, ¬ Good x o → L.halted x B s o = 0

theorem done_eq (x : X) (B : ℕ) : L.done x B = ⨆ s, ∑ o, L.halted x B s o :=
  ENNReal.finsetSum_iSup_of_monotone fun o => L.mono_step x B o

theorem done_le_one (x : X) (B : ℕ) : L.done x B ≤ 1 := by
  rw [done_eq]
  exact iSup_le fun s => L.subprob x B s

theorem limit_mono (x : X) (o : O) : Monotone fun B => L.limit x B o := fun _ _ h =>
  iSup_mono fun s => L.mono_query x s o h

theorem done_mono (x : X) : Monotone (L.done x) := fun _ _ h =>
  Finset.sum_le_sum fun o _ => L.limit_mono x o h

theorem tail_antitone (x : X) : Antitone (L.tail x) := fun _ _ h =>
  tsub_le_tsub_left (L.done_mono x h) 1

theorem done_add_tail (x : X) (B : ℕ) : L.done x B + L.tail x B = 1 :=
  add_tsub_cancel_of_le (L.done_le_one x B)

/-- The Boolean law that accepts a completed output in `acc`, and rejects everything else,
including a timeout. -/
def acceptLaw (acc : O → Bool) (B s : ℕ) (x : X) : Bool → ℝ
  | true => ∑ o, if acc o = true then (L.halted x B s o).toReal else 0
  | false => ∑ o, (if acc o = true then 0 else (L.halted x B s o).toReal) +
      (1 - ∑ o, L.halted x B s o).toReal

theorem realizes_accept (acc : O → Bool) (B s : ℕ) : Realizes read B (L.acceptLaw acc B s) := by
  obtain ⟨W, hW, hW', A, hA⟩ := (L.realize B s).mapOutcome (fun o => (o.map acc).getD false)
  refine ⟨W, hW, hW', A, fun x b => (hA x b).trans ?_⟩
  beta_reduce
  rw [Finset.sum_filter, Fintype.sum_option]
  cases b
  · simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, ite_true,
      cutoffLaw, acceptLaw]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases ho : acc o = true
    · simp [ho]
    · simp [ho]
  · simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, cutoffLaw,
      acceptLaw, Bool.false_eq_true, ite_false, zero_add]

/-- **From one-sided fixed-budget bounds to expected cost, on the null distribution alone.** Let
`μ` be a distribution on null inputs `F ω` and `Bad` a class of inputs. Suppose every Boolean
algorithm that accepts with probability at least `1/2` under the null distribution and never
accepts an input of `Bad` makes at least `ℓ` queries. If a stopping algorithm returns only outputs
in `acc` on the null inputs, and none of them on `Bad`, its expected number of queries on the null
distribution is at least `ℓ / 4`. -/
theorem le_avg_expected {Ω : Type} [Fintype Ω] (acc : O → Bool) (μ : Ω → ℝ≥0∞)
    (hμ : ∑ ω, μ ω = 1) (F : Ω → X) (Bad : X → Prop)
    (hnull : ∀ ω B s o, acc o = false → L.halted (F ω) B s o = 0)
    (hbad : ∀ x, Bad x → ∀ B s o, acc o = true → L.halted x B s o = 0) {ℓ : ℝ}
    (hlb : ∀ (T : ℕ) (P : X → Bool → ℝ), Realizes read T P →
      1 / 2 ≤ ∑ ω, (μ ω).toReal * P (F ω) true → (∀ x, Bad x → P x true = 0) → ℓ ≤ T) :
    ENNReal.ofReal (ℓ / 4) ≤ ∑ ω, μ ω * L.expected (F ω) := by
  set M := ∑ ω, μ ω * L.expected (F ω) with hM
  by_cases hMtop : M = ⊤
  · rw [hMtop]
    exact le_top
  have hμtop : ∀ ω, μ ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top ENNReal.one_ne_top
    (hμ ▸ Finset.single_le_sum (f := μ) (fun _ _ => zero_le) (Finset.mem_univ ω))
  -- the averaged tail
  set u : ℕ → ℝ≥0∞ := fun t => ∑ ω, μ ω * L.tail (F ω) t with hu
  have huanti : Antitone u := fun a b h =>
    Finset.sum_le_sum fun ω _ => mul_le_mul' le_rfl (L.tail_antitone (F ω) h)
  have husum : ∑' t, u t = M := by
    rw [hM, hu, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact Finset.sum_congr rfl fun ω _ => ENNReal.tsum_mul_left
  set B : ℕ := ⌊4 * M.toReal⌋₊ with hB
  have hMr : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have htail : u B ≤ 1 / 4 := by
    have h₁ := cutoff_tail u huanti B
    rw [husum] at h₁
    have h₂ : 4 * M ≤ ((B + 1 : ℕ) : ℝ≥0∞) := by
      have hlt : 4 * M.toReal ≤ ((B + 1 : ℕ) : ℝ) := by
        push_cast
        exact (Nat.lt_floor_add_one (4 * M.toReal)).le
      calc 4 * M = ENNReal.ofReal (4 * M.toReal) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hMtop]
            norm_num
        _ ≤ ENNReal.ofReal ((B + 1 : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hlt
        _ = _ := ENNReal.ofReal_natCast _
    have hBne : ((B + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hBtop : ((B + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have h₃ : ((B + 1 : ℕ) : ℝ≥0∞) * (4 * u B) ≤ ((B + 1 : ℕ) : ℝ≥0∞) * 1 := by
      calc ((B + 1 : ℕ) : ℝ≥0∞) * (4 * u B) = 4 * (((B + 1 : ℕ) : ℝ≥0∞) * u B) := by ring
        _ ≤ 4 * M := mul_le_mul' le_rfl h₁
        _ ≤ _ := by rw [mul_one]; exact h₂
    have h₄ : 4 * u B ≤ 1 := (ENNReal.mul_le_mul_iff_right hBne hBtop).mp h₃
    rw [one_div, ENNReal.le_inv_iff_mul_le, mul_comm]
    exact h₄
  -- the averaged mass of the completed outputs, and a finite number of steps
  have hdone : ∑ ω, μ ω * L.done (F ω) B + u B = 1 := by
    rw [hu, ← Finset.sum_add_distrib, ← hμ]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← mul_add, L.done_add_tail, mul_one]
  have hhalf : (1 / 2 : ℝ≥0∞) < ∑ ω, μ ω * L.done (F ω) B := by
    by_contra hle
    push Not at hle
    have h₁ : (1 : ℝ≥0∞) ≤ 1 / 2 + 1 / 4 := hdone.symm.le.trans (add_le_add hle htail)
    have h₂ : (1 / 2 + 1 / 4 : ℝ≥0∞) < 1 := by
      have e₁ : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      have e₂ : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      rw [e₁, e₂, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact absurd h₁ (not_le.mpr h₂)
  have hsup : ∑ ω, μ ω * L.done (F ω) B = ⨆ s, ∑ ω, μ ω * ∑ o, L.halted (F ω) B s o := by
    have e : ∀ ω, μ ω * L.done (F ω) B = ⨆ s, μ ω * ∑ o, L.halted (F ω) B s o := fun ω => by
      rw [L.done_eq, ENNReal.mul_iSup]
    simp only [e]
    refine ENNReal.finsetSum_iSup_of_monotone fun ω a b h => mul_le_mul' le_rfl ?_
    exact Finset.sum_le_sum fun o _ => L.mono_step (F ω) B o h
  rw [hsup] at hhalf
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hhalf
  -- the accepted probability at `(B, s)`
  have hne : ∀ ω o, L.halted (F ω) B s o ≠ ⊤ := fun ω o => ne_top_of_le_ne_top ENNReal.one_ne_top
    ((Finset.single_le_sum (f := fun o => L.halted (F ω) B s o) (fun _ _ => zero_le)
      (Finset.mem_univ o)).trans (L.subprob (F ω) B s))
  have hacc : ∀ ω, L.acceptLaw acc B s (F ω) true = (∑ o, L.halted (F ω) B s o).toReal := by
    intro ω
    rw [ENNReal.toReal_sum fun o _ => hne ω o, acceptLaw]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases ho : acc o = true
    · rw [ite_eq_left ho]
    · rw [ite_eq_right ho, hnull ω B s o (by simpa using ho), ENNReal.toReal_zero]
  have hcomplete : 1 / 2 ≤ ∑ ω, (μ ω).toReal * L.acceptLaw acc B s (F ω) true := by
    have e : ∑ ω, (μ ω).toReal * L.acceptLaw acc B s (F ω) true =
        (∑ ω, μ ω * ∑ o, L.halted (F ω) B s o).toReal := by
      rw [ENNReal.toReal_sum fun ω _ => ENNReal.mul_ne_top (hμtop ω)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (L.subprob (F ω) B s))]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [ENNReal.toReal_mul, hacc]
    have hfin : ∑ ω, μ ω * ∑ o, L.halted (F ω) B s o ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← hμ]
      exact Finset.sum_le_sum fun ω _ => mul_le_of_le_one_right' (L.subprob (F ω) B s)
    rw [e]
    have h := ENNReal.toReal_mono hfin hs.le
    simpa using h
  have hsound : ∀ x, Bad x → L.acceptLaw acc B s x true = 0 := by
    intro x hx
    rw [acceptLaw]
    refine Finset.sum_eq_zero fun o _ => ?_
    split_ifs with ho
    · rw [hbad x hx B s o ho, ENNReal.toReal_zero]
    · rfl
  have hfinal := hlb B _ (L.realizes_accept acc B s) hcomplete hsound
  have hBle : (B : ℝ) ≤ 4 * M.toReal := Nat.floor_le (by positivity)
  rw [← ENNReal.ofReal_toReal hMtop]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end StepLaw

namespace PrefixLaw

variable {read : X → I → σ} (L : PrefixLaw read O)

/-- A prefix law is a step law that does not depend on the second cutoff. -/
def toStepLaw : StepLaw read O where
  halted x B _ o := L.halted x B o
  mono_query x _ o := L.mono_halted x o
  mono_step _ _ _ := monotone_const
  subprob x B _ := L.subprob x B
  realize B _ := L.realize B

theorem done_toStepLaw (x : X) (B : ℕ) : L.toStepLaw.done x B = L.done x B := by
  simp only [StepLaw.done, StepLaw.limit, toStepLaw, iSup_const, done]

/-- A prefix law has the joint-law property. -/
theorem isJoint_toStepLaw : L.toStepLaw.IsJoint := fun _ _ _ _ => le_rfl

/-- Zero error means the same for a prefix law and for its step law. -/
theorem zeroError_toStepLaw_iff (Good : X → O → Prop) :
    L.toStepLaw.ZeroError Good ↔ L.ZeroError Good := by
  refine forall_congr' fun x => and_congr ?_ ?_
  · simp only [StepLaw.Terminates, Terminates, done_toStepLaw]
  · exact ⟨fun h B o ho => h B 0 o ho, fun h B _ o ho => h B o ho⟩

theorem expected_toStepLaw (x : X) : L.toStepLaw.expected x = L.expected x := by
  simp only [StepLaw.expected, StepLaw.tail, StepLaw.done, StepLaw.limit, toStepLaw, iSup_const,
    expected, tail, done]

/-- **From one-sided fixed-budget bounds to expected cost** (`StepLaw.le_avg_expected` for prefix
laws). -/
theorem le_avg_expected {Ω : Type} [Fintype Ω] (acc : O → Bool) (μ : Ω → ℝ≥0∞)
    (hμ : ∑ ω, μ ω = 1) (F : Ω → X) (Bad : X → Prop)
    (hnull : ∀ ω B o, acc o = false → L.halted (F ω) B o = 0)
    (hbad : ∀ x, Bad x → ∀ B o, acc o = true → L.halted x B o = 0) {ℓ : ℝ}
    (hlb : ∀ (T : ℕ) (P : X → Bool → ℝ), Realizes read T P →
      1 / 2 ≤ ∑ ω, (μ ω).toReal * P (F ω) true → (∀ x, Bad x → P x true = 0) → ℓ ≤ T) :
    ENNReal.ofReal (ℓ / 4) ≤ ∑ ω, μ ω * L.expected (F ω) := by
  simp only [← L.expected_toStepLaw]
  exact L.toStepLaw.le_avg_expected acc μ hμ F Bad (fun ω B _ o => hnull ω B o)
    (fun x hx B _ o => hbad x hx B o) hlb

/-- The restriction of a prefix law to a subfamily of the inputs. -/
def comap {X' : Type} (f : X' → X) : PrefixLaw (fun x' => read (f x')) O where
  halted x' := L.halted (f x')
  mono_halted x' := L.mono_halted (f x')
  subprob x' := L.subprob (f x')
  realize B := by
    obtain ⟨W, hW, hW', A, hA⟩ := L.realize B
    refine ⟨W, hW, hW', A, fun x' o => ?_⟩
    rw [hA (f x') o]
    cases o <;> rfl

@[simp] theorem comap_expected {X' : Type} (f : X' → X) (x' : X') :
    (L.comap f).expected x' = L.expected (f x') := rfl

theorem ZeroError.comap {Good : X → O → Prop} (h : L.ZeroError Good) {X' : Type} (f : X' → X) :
    (L.comap f).ZeroError fun x' => Good (f x') := fun x' => h (f x')

/-! ### One more query after halting -/

section PostQuery

variable {O' : Type} [Fintype O'] [DecidableEq O']

/-- The cumulative law after one more query, to the address `sel o`, and a decoder `dec` of the
output and the answer. -/
def postHalted (sel : O → Option I) (dec : O → Option σ → O') (x : X) : ℕ → O' → ℝ≥0∞
  | 0, _ => 0
  | B + 1, o' => ∑ o ∈ Finset.univ.filter (fun o => dec o ((sel o).map (read x)) = o'),
      L.halted x B o

theorem sum_postHalted (sel : O → Option I) (dec : O → Option σ → O') (x : X) (B : ℕ) :
    ∑ o', L.postHalted sel dec x (B + 1) o' = L.done x B :=
  Finset.sum_fiberwise _ _ _

/-- **One more query after halting**: query the address `sel o` determined by the output `o`, and
return `dec o` of the answer. -/
def postQuery (sel : O → Option I) (dec : O → Option σ → O') : PrefixLaw read O' where
  halted := L.postHalted sel dec
  mono_halted x o' := by
    refine monotone_nat_of_le_succ fun B => ?_
    cases B with
    | zero => exact zero_le
    | succ B => exact Finset.sum_le_sum fun o _ => L.mono_halted x o (Nat.le_succ B)
  subprob x B := by
    cases B with
    | zero => simp [postHalted]
    | succ B => rw [sum_postHalted]; exact L.done_le_one x B
  realize B := by
    cases B with
    | zero =>
        refine ⟨Unit, inferInstance, inferInstance, constAlg I σ none, fun x o => ?_⟩
        have h : (constAlg I σ (none : Option O')).prob (read x) 0 o =
            if none = o then 1 else 0 := by
          simp [QAlg.prob, constAlg]
        rw [h]
        cases o with
        | none => simp [cutoffLaw, postHalted]
        | some o => simp [cutoffLaw, postHalted]
    | succ B =>
        obtain ⟨W, hW, hW', A, hA⟩ := L.realize B
        have hne : ∀ x o, L.halted x B o ≠ ⊤ := fun x o =>
          ne_top_of_le_ne_top ENNReal.one_ne_top (L.halted_le_one x B o)
        refine ⟨PQWork I σ W 1, inferInstance, inferInstance,
          A.postQuery (fun oo (_ : Fin 1) => oo.bind sel) B
            (fun oo ans => oo.map fun o => dec o (ans 0)), fun x o'' => ?_⟩
        rw [postQuery_prob_eq_sum, Finset.sum_filter, Fintype.sum_option]
        simp only [hA]
        cases o'' with
        | none =>
            simp only [Option.map_none, ite_true, Option.map_some, reduceCtorEq, ite_false,
              Finset.sum_const_zero, add_zero, cutoffLaw, sum_postHalted]
            rfl
        | some o' =>
            simp only [Option.map_none, reduceCtorEq, ite_false, zero_add, Option.map_some,
              Option.some.injEq, Option.bind_some, cutoffLaw, postHalted]
            rw [ENNReal.toReal_sum fun o _ => hne x o, Finset.sum_filter]

/-- **The extra query adds one to the expected cost.** -/
theorem expected_postQuery (sel : O → Option I) (dec : O → Option σ → O') (x : X) :
    (L.postQuery sel dec).expected x = 1 + L.expected x := by
  rw [expected, tsum_eq_zero_add' ENNReal.summable]
  have h0 : (L.postQuery sel dec).tail x 0 = 1 := by
    simp [tail, done, postQuery, postHalted]
  have h1 : ∀ B, (L.postQuery sel dec).tail x (B + 1) = L.tail x B := fun B => by
    simp only [tail, done, postQuery, sum_postHalted]
  rw [h0]
  simp only [h1]
  rfl

end PostQuery

end PrefixLaw

end

end QuantumQueryComplexity
