import QuantumQueryComplexity.Quantum.Program
import QuantumQueryComplexity.Quantum.Stopping.PrefixLaw

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option autoImplicit false

/-!
# Finite adaptive programs as stopping algorithms

A finite adaptive program `p : Prog I σ O` (`Program.lean`) is a stopping algorithm
(`Prog.toPrefixLaw`): with `B` queries available, run `p` and report a timeout instead of making a
call whose budget exceeds what remains (`Prog.cutoff`). A completed output of the cutoff program is
an output of `p`, and raising the cutoff can only add mass to it (`Prog.law_cutoff_mono`); in
particular **a timeout only removes mass from a completed output** (`Prog.law_cutoff_le`). The
opposite inequality, up to the overrun probability, is `Prog.law_cutoff_ge`.

A call is charged its fixed budget when it is made, and an output counts as returned once the
budgets along its path have been spent. From its largest budget on, the cutoff law is the law of
`p`, so `p` terminates (`Prog.terminates_toPrefixLaw`).
-/

namespace QuantumQueryComplexity

open scoped ENNReal
open Finset

noncomputable section

namespace Prog

variable {I σ : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ] {O : Type}

/-- Relabel the outputs of a program. -/
def mapOut {O₂ : Type} (g : O → O₂) : Prog I σ O → Prog I σ O₂
  | ret o => ret (g o)
  | call O' q P hP k => call O' q P hP fun o' => mapOut g (k o')

theorem budget_mapOut {O₂ : Type} (g : O → O₂) (p : Prog I σ O) :
    (p.mapOut g).budget = p.budget := by
  induction p with
  | ret o => rfl
  | call O' q P hP k ih =>
      simp only [mapOut, budget_call, ih]

/-- The program with completed outputs marked by `some`, cut off at `B` queries. -/
def timed (p : Prog I σ O) (B : ℕ) : Prog I σ (Option O) := (p.mapOut some).cutoff none B

theorem budget_timed_le (p : Prog I σ O) (B : ℕ) : (p.timed B).budget ≤ B :=
  budget_cutoff_le none _ B

variable [Fintype O] [DecidableEq O]

theorem timed_ret (o : O) (B : ℕ) : (ret o : Prog I σ O).timed B = ret (some o) := rfl

theorem timed_call (O' : Type) [Fintype O'] [DecidableEq O'] (q : ℕ) (P : (I → σ) → O' → ℝ)
    (hP : Realizes (id : (I → σ) → I → σ) q P) (k : O' → Prog I σ O) (B : ℕ) :
    (call O' q P hP k).timed B =
      if q ≤ B then call O' q P hP fun o' => (k o').timed (B - q) else ret none := rfl

/-- The law of a program with completed outputs marked. -/
theorem law_mapOut_some (a : I → σ) (p : Prog I σ O) (o : O) :
    (p.mapOut some).law a (some o) = p.law a o := by
  induction p with
  | ret o' => simp [mapOut, law]
  | call O' q P hP k ih => simp only [mapOut, law_call, ih]

/-- **A later cutoff only adds mass to a completed output.** -/
theorem law_cutoff_mono (a : I → σ) (p : Prog I σ O) (o : O) {B B' : ℕ} (h : B ≤ B') :
    (p.timed B).law a (some o) ≤ (p.timed B').law a (some o) := by
  induction p generalizing B B' with
  | ret o' => exact le_rfl
  | call O' q P hP k ih =>
      rw [timed_call, timed_call]
      by_cases hq : q ≤ B
      · rw [ite_eq_left hq, ite_eq_left (hq.trans h), law_call, law_call]
        exact Finset.sum_le_sum fun o' _ =>
          mul_le_mul_of_nonneg_left (ih o' (Nat.sub_le_sub_right h q)) (hP.nonneg a o')
      · rw [ite_eq_right hq]
        refine le_trans (le_of_eq ?_) (law_nonneg a _ _)
        simp [law]

/-- A cutoff past the largest budget changes nothing. -/
theorem law_timed_of_budget_le (a : I → σ) (p : Prog I σ O) (o : O) {B : ℕ} (h : p.budget ≤ B) :
    (p.timed B).law a (some o) = p.law a o := by
  rw [timed, cutoff_eq_self none _ (by rwa [budget_mapOut]), law_mapOut_some]

/-- **A timeout only removes mass from a completed output.** -/
theorem law_cutoff_le (a : I → σ) (p : Prog I σ O) (o : O) (B : ℕ) :
    (p.timed B).law a (some o) ≤ p.law a o := by
  rw [← law_timed_of_budget_le a p o (le_max_left p.budget B)]
  exact law_cutoff_mono a p o (le_max_right p.budget B)

variable {X : Type}

/-- **A finite adaptive program as a stopping algorithm**, on the inputs read by `read`. -/
def toPrefixLaw (p : Prog I σ O) (read : X → I → σ) : PrefixLaw read O where
  halted x B o := ENNReal.ofReal ((p.timed B).law (read x) (some o))
  mono_halted x o := fun _ _ h => ENNReal.ofReal_le_ofReal (law_cutoff_mono (read x) p o h)
  subprob x B := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => law_nonneg _ _ _, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := sum_law (read x) (p.timed B)
    rw [Fintype.sum_option] at h
    have h0 := law_nonneg (read x) (p.timed B) none
    linarith
  realize B := by
    obtain ⟨W, _, _, A, hA⟩ := (p.timed B).realizes
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (p.budget_timed_le B)
    refine ⟨CtrlWork I W, inferInstance, inferInstance, padAlg A (p.timed B).budget n,
      fun x o => ?_⟩
    have hpad : (padAlg A (p.timed B).budget n).prob (read x) B o =
        (p.timed B).law (read x) o := by
      have h := padAlg_prob A (p.timed B).budget n (read x) o
      rw [← hn] at h
      rw [h]
      exact hA (read x) o
    rw [hpad]
    have hsum := sum_law (read x) (p.timed B)
    rw [Fintype.sum_option] at hsum
    have hle : ∀ o, 0 ≤ (p.timed B).law (read x) (some o) := fun o => law_nonneg _ _ _
    cases o with
    | none =>
        rw [cutoffLaw, ← ENNReal.ofReal_sum_of_nonneg fun o _ => hle o, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun o _ => hle o), ENNReal.toReal_ofReal]
        · linarith
        · linarith [law_nonneg (read x) (p.timed B) none]
    | some o => rw [cutoffLaw, ENNReal.toReal_ofReal (hle o)]

/-- A finite program terminates. -/
theorem terminates_toPrefixLaw (p : Prog I σ O) (read : X → I → σ) (x : X) :
    (p.toPrefixLaw read).Terminates x := by
  refine le_antisymm (iSup_le fun B => (p.toPrefixLaw read).done_le_one x B) ?_
  refine le_trans (le_of_eq ?_) (le_iSup _ p.budget)
  rw [PrefixLaw.done]
  simp only [toPrefixLaw, law_timed_of_budget_le _ p _ le_rfl]
  rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => law_nonneg _ _ _, sum_law, ENNReal.ofReal_one]

/-- Every output of the stopping algorithm is an output of the program. -/
theorem halted_toPrefixLaw_le (p : Prog I σ O) (read : X → I → σ) (x : X) (B : ℕ) (o : O) :
    (p.toPrefixLaw read).halted x B o ≤ ENNReal.ofReal (p.law (read x) o) :=
  ENNReal.ofReal_le_ofReal (law_cutoff_le (read x) p o B)

/-- A program without incorrect outputs is a zero-error stopping algorithm. -/
theorem zeroError_toPrefixLaw (p : Prog I σ O) (read : X → I → σ) (Good : X → O → Prop)
    (h : ∀ x o, ¬ Good x o → p.law (read x) o = 0) :
    (p.toPrefixLaw read).ZeroError Good := fun x =>
  ⟨p.terminates_toPrefixLaw read x, fun B o ho => by
    have hle := p.halted_toPrefixLaw_le read x B o
    rw [h x o ho, ENNReal.ofReal_zero] at hle
    exact le_antisymm hle zero_le⟩

/-- The expected cost of a program is at most its largest budget. -/
theorem expected_toPrefixLaw_le (p : Prog I σ O) (read : X → I → σ) (x : X) :
    (p.toPrefixLaw read).expected x ≤ p.budget := by
  have hzero : ∀ B, p.budget ≤ B → (p.toPrefixLaw read).tail x B = 0 := by
    intro B hB
    have hdone : (p.toPrefixLaw read).done x B = 1 := by
      rw [PrefixLaw.done]
      simp only [toPrefixLaw, law_timed_of_budget_le _ p _ hB]
      rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => law_nonneg _ _ _, sum_law, ENNReal.ofReal_one]
    rw [PrefixLaw.tail, hdone, tsub_self]
  rw [PrefixLaw.expected, tsum_eq_sum (s := Finset.range p.budget)
    fun B hB => hzero B (not_lt.mp fun h => hB (Finset.mem_range.mpr h))]
  calc ∑ B ∈ Finset.range p.budget, (p.toPrefixLaw read).tail x B
      ≤ ∑ _B ∈ Finset.range p.budget, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun B _ => tsub_le_self
    _ = p.budget := by simp

end Prog

end

end QuantumQueryComplexity
