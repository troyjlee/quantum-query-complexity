import QuantumQueryComplexity.Quantum.OneHot
import QuantumQueryComplexity.Quantum.Control
import QuantumQueryComplexity.Quantum.JointState.Success

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Word-XOR queries

A **word oracle** answers a query with a whole word: on `|i, a⟩` it XORs the word `x i` into the
answer register, `|i, a⟩ ↦ |i, a ⊕ x i⟩`, and one such query costs one. This is the oracle of
the welded trees lower bound of Carolan, Childs, Coudron, Gilani, Miloschewsky and Podder
[WT26, (26)], and of permutation oracles with a direction bit [WT26, §2.1]. Words are
`Hot κ = κ → Bool` with the bitwise XOR `hotXor` of `OneHot.lean`.

The answer register of a `QAlg` is `Option (Hot κ)`. As for the Boolean and one-hot XOR
oracles, the oracle acts on `some a` and fixes the blank answer `none`, and it fixes the idle
index `none`. An algorithm that never uses the blank answer or the idle index is exactly an
algorithm with plain word queries. The idle index gives controlled queries at the cost of one
query (`ctrlWordQuery`). The one-hot oracle is the word oracle of the one-hot codes
(`oneHotOracleMat_eq_wordOracleMat`), and the word oracle simulates and is simulated by the
value oracle at two queries per query (`WordSimulation.lean`).

## Main definitions

* `wordOracleMap x`, `wordOracleMat x`: the word oracle on the basis and as a permutation matrix.
* `wordState A x t`: the state after `t` word queries.
* `wordSuccessProb A q x Good`: the probability that the readout after `q` queries satisfies
  `Good`; the output type needs no `Fintype` instance.
* `FinDist.avgWordSuccessProb`: its average over a finite input distribution.
* `FinDist.jointWordState`: the purification `∑ₓ √ρ(x) |x⟩ ⊗ ψₓ,ₜ` with the input in a register.
* `ctrlWordQuery x`: the controlled word query, one physical query.
* `permWordInput e φ`: forward and inverse queries to a permutation `φ` with a direction bit,
  answers encoded by `e`, as a word input.

## Main statements

* `wordOracleMat_mem_unitaryGroup`, `wordState_isQState`.
* `oneHotOracleMat_eq_wordOracleMat`.
* `FinDist.jointWordState_succ`, `FinDist.jNormSq_jointWordState`,
  `FinDist.avgWordSuccessProb_eq_jNormSq_goodMask`: the purification follows the algorithm and
  its masked squared norm is the average success.
* `ctrlWordQuery_qBasis_true`, `ctrlWordQuery_qBasis_false`.
-/

namespace QuantumQueryComplexity

open scoped Matrix
open Matrix

variable {ι κ σ W O Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype W] [DecidableEq W]

/-! ## The oracle -/

/-- **The word oracle** on the basis: `|i, a, w⟩ ↦ |i, a ⊕ x i, w⟩`; the idle index and the blank
answer are fixed. -/
def wordOracleMap (x : ι → Hot κ) : QBasis ι (Hot κ) W → QBasis ι (Hot κ) W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, optHotXor t (x i), w)

/-- The word oracle is an involution. -/
theorem wordOracleMap_involutive (x : ι → Hot κ) :
    Function.Involutive (wordOracleMap (W := W) x) := by
  rintro ⟨_ | i, t, w⟩ <;> simp [wordOracleMap, optHotXor_optHotXor]

/-- The word oracle as a permutation of the basis. -/
def wordOraclePerm (x : ι → Hot κ) : Equiv.Perm (QBasis ι (Hot κ) W) :=
  Function.Involutive.toPerm _ (wordOracleMap_involutive x)

/-- **The word oracle** as a permutation matrix. -/
noncomputable def wordOracleMat (x : ι → Hot κ) :
    Matrix (QBasis ι (Hot κ) W) (QBasis ι (Hot κ) W) ℂ :=
  qPerm (wordOraclePerm x)

/-- The word oracle is unitary. -/
theorem wordOracleMat_mem_unitaryGroup (x : ι → Hot κ) :
    wordOracleMat (W := W) x ∈ Matrix.unitaryGroup (QBasis ι (Hot κ) W) ℂ :=
  qPerm_mem_unitaryGroup _

/-- **The one-hot oracle is the word oracle of the one-hot codes.** -/
theorem oneHotOracleMat_eq_wordOracleMat (a : ι → σ) :
    oneHotOracleMat (W := W) a = wordOracleMat (fun i => hotCode (a i)) := by
  have hp : oneHotOraclePerm (W := W) a = wordOraclePerm (fun i => hotCode (a i)) := by
    apply Equiv.ext
    rintro ⟨(_ | i), t, w⟩ <;> rfl
  exact congrArg qPerm hp

/-! ## Runs and success -/

/-- **The state after `t` word queries**: `U_t O_x ⋯ O_x U_0 |init⟩`. -/
noncomputable def wordState (A : QAlg ι (Hot κ) O W) (x : ι → Hot κ) :
    ℕ → (QBasis ι (Hot κ) W → ℂ)
  | 0 => A.step 0 *ᵥ A.init
  | t + 1 => A.step (t + 1) *ᵥ (wordOracleMat x *ᵥ wordState A x t)

/-- The state stays a unit vector. -/
theorem wordState_isQState (A : QAlg ι (Hot κ) O W) (x : ι → Hot κ) (t : ℕ) :
    IsQState (wordState A x t) := by
  induction t with
  | zero => exact IsQState.mulVec (A.step_unitary 0) A.init_isQState
  | succ t ih =>
      exact IsQState.mulVec (A.step_unitary (t + 1))
        (IsQState.mulVec (wordOracleMat_mem_unitaryGroup x) ih)

/-- **The success probability** of `A` with `q` word queries to `x`, for a relation `Good` on
outputs: the probability that the readout of the final state satisfies `Good`. -/
noncomputable def wordSuccessProb (A : QAlg ι (Hot κ) O W) (q : ℕ) (x : ι → Hot κ)
    (Good : O → Prop) [DecidablePred Good] : ℝ :=
  goodProb A.readout Good (wordState A x q)

namespace FinDist

variable [Fintype Ω] (ρ : FinDist Ω)

/-- **The average success probability** over `ρ` of `A` with `q` word queries, the input `ω`
read as `read ω` and judged by `Good ω`. -/
noncomputable def avgWordSuccessProb (A : QAlg ι (Hot κ) O W) (q : ℕ) (read : Ω → ι → Hot κ)
    (Good : Ω → O → Prop) [∀ ω, DecidablePred (Good ω)] : ℝ :=
  ∑ ω, ρ.mass ω * wordSuccessProb A q (read ω) (Good ω)

variable [DecidableEq Ω]

/-- **The purification** `Ψₜ = ∑ₓ √ρ(x) |x⟩ ⊗ ψₓ,ₜ` of `A` after `t` word queries, for inputs
drawn from `ρ` and observed through `read`. -/
noncomputable def jointWordState (read : Ω → ι → Hot κ) (A : QAlg ι (Hot κ) O W) (t : ℕ) :
    JVec ρ.Supp (QBasis ι (Hot κ) W) :=
  ρ.ofWvec fun x => wordState A (read x) t

/-- **The purification follows the algorithm**: a query applies, in each input row, the word
oracle of that input, and a step applies the same unitary to every row. -/
theorem jointWordState_succ (read : Ω → ι → Hot κ) (A : QAlg ι (Hot κ) O W) (t : ℕ) :
    ρ.jointWordState read A (t + 1)
      = wsOp (A.step (t + 1)) (jOracle wordOracleMat (fun x : ρ.Supp => read x)
          (ρ.jointWordState read A t)) := by
  funext x
  simp only [jointWordState, ofWvec, wsOp, jOracle, wordState, Matrix.mulVec_smul]

/-- The purification is a unit vector. -/
theorem jNormSq_jointWordState (read : Ω → ι → Hot κ) (A : QAlg ι (Hot κ) O W) (t : ℕ) :
    jNormSq (ρ.jointWordState read A t) = 1 := by
  rw [jNormSq_eq_sum_wvec, ← ρ.sum_mass_supp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [jointWordState, wvec_ofWvec, (wordState_isQState _ _ _ : qNormSq _ = 1), mul_one]

/-- **Average success is the squared norm of the masked purification.** -/
theorem avgWordSuccessProb_eq_jNormSq_goodMask (A : QAlg ι (Hot κ) O W) (q : ℕ)
    (read : Ω → ι → Hot κ) (Good : Ω → O → Prop) [∀ ω, DecidablePred (Good ω)] :
    ρ.avgWordSuccessProb A q read Good
      = jNormSq (ρ.goodMask A.readout Good (ρ.jointWordState read A q)) := by
  rw [avgWordSuccessProb, jNormSq_eq_sum_wvec, sum_mass_mul_eq_sum_supp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [qNormSq_wvec_goodMask, jointWordState, wvec_ofWvec, wordSuccessProb]

end FinDist

/-! ## The controlled query -/

/-- **The controlled word query**: park, query, unpark (`Control.lean`). It contains a single
word-oracle factor, so it costs exactly one query. -/
noncomputable def ctrlWordQuery (x : ι → Hot κ) :
    Matrix (QBasis ι (Hot κ) (CtrlWork ι W)) (QBasis ι (Hot κ) (CtrlWork ι W)) ℂ :=
  parkMat * (wordOracleMat x * parkMat)

private theorem parkMat_mulVec_qBasis (p : QBasis ι (Hot κ) (CtrlWork ι W)) :
    parkMat *ᵥ qBasis p = qBasis (parkMap p) :=
  qPerm_mulVec_qBasis _ _

private theorem wordOracleMat_mulVec_qBasis (x : ι → Hot κ) (p : QBasis ι (Hot κ) W) :
    wordOracleMat x *ᵥ qBasis p = qBasis (wordOracleMap x p) :=
  qPerm_mulVec_qBasis _ _

/-- The controlled word query is unitary. -/
theorem ctrlWordQuery_mem_unitaryGroup (x : ι → Hot κ) :
    ctrlWordQuery (W := W) x ∈ Matrix.unitaryGroup (QBasis ι (Hot κ) (CtrlWork ι W)) ℂ :=
  mul_mem parkMat_mem_unitaryGroup
    (mul_mem (wordOracleMat_mem_unitaryGroup x) parkMat_mem_unitaryGroup)

/-- **On the control-true sector the controlled word query is the word query.** -/
theorem ctrlWordQuery_qBasis_true (x : ι → Hot κ) (k : Option ι) (t : Option (Hot κ))
    (s : Option ι) (w : W) :
    ctrlWordQuery x *ᵥ qBasis ((k, t, (true, s, w)) : QBasis ι (Hot κ) (CtrlWork ι W))
      = wordOracleMat x *ᵥ qBasis (k, t, (true, s, w)) := by
  rw [ctrlWordQuery, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    parkMat_mulVec_qBasis, parkMap_true, wordOracleMat_mulVec_qBasis, parkMat_mulVec_qBasis]
  cases k <;> rfl

/-- **On the control-false sector with a blank slot the controlled word query is the
identity**: the query is spent on the idle index. -/
theorem ctrlWordQuery_qBasis_false (x : ι → Hot κ) (k : Option ι) (t : Option (Hot κ)) (w : W) :
    ctrlWordQuery x *ᵥ qBasis ((k, t, (false, none, w)) : QBasis ι (Hot κ) (CtrlWork ι W))
      = qBasis (k, t, (false, none, w)) := by
  rw [ctrlWordQuery, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    parkMat_mulVec_qBasis, parkMap_false, wordOracleMat_mulVec_qBasis, parkMat_mulVec_qBasis]
  rfl

/-! ## Permutation queries -/

/-- **Forward and inverse queries to a permutation** `φ` of `α`, as a word input: the index
`(b, a)` is answered by the code `e (φ a)` for the direction bit `b = false` and by
`e (φ⁻¹ a)` for `b = true` [WT26, §2.1, `O_φ |b, x⟩|y⟩ = |b, x⟩|y ⊕ φ^{1−2b}(x)⟩`]. A forward or
an inverse query is therefore one word query. -/
def permWordInput {α : Type} (e : α → Hot κ) (φ : Equiv.Perm α) : Bool × α → Hot κ
  | (false, a) => e (φ a)
  | (true, a) => e (φ.symm a)

end QuantumQueryComplexity
