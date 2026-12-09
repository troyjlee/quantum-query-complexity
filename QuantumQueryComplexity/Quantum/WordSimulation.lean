import QuantumQueryComplexity.Quantum.WordOracle
import QuantumQueryComplexity.Quantum.OneHotSimulation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The word oracle and the value oracle agree within a factor of two

Let `e : σ → Hot κ` encode a finite alphabet `σ` by words. The value oracle on an input
`y : ι → σ` (`Oracle.lean`: `|i, ⊥⟩ ↔ |i, y i⟩`) and the word oracle on the encoded input
`fun i => e (y i)` simulate each other at two queries per query, with the foreign answer register
carried in the workspace. Success is transported exactly, for every input and every relation on
outputs.

* **Word simulates value** (`exists_wordSim_of_value`, needs `e` injective): one value query
  becomes *query, controlled swap, query*. The first word query writes `e (y i)` into a clean
  word register (`some hotZero`), an input-independent permutation decodes it and swaps
  `⊥ ↔ some (y i)` in the logical `Option σ` register (in the workspace), and the second query
  erases the word.
* **Value simulates word** (`exists_valueSim_of_word`, any `e`): one word query becomes
  *query, XOR-into, query*. The first value query writes `y i` into the blank register, an
  input-independent permutation XORs `e (y i)` into the logical word register (in the workspace),
  and the second query blanks the letter again.

Both middle permutations act only when the index is active, so the idle sector is fixed exactly.
The constructions follow `OneHotSimulation.lean`, which is the case `e = hotCode`, `κ = σ`.

## Main statements

* `exists_wordSim_of_value`, `exists_valueSim_of_word`.
-/

namespace QuantumQueryComplexity

open scoped Matrix
open Matrix

variable {ι κ σ W O : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype W] [DecidableEq W]

/-! ## The two gadgets -/

private theorem wordOracleMat_mulVec_apply' (x : ι → Hot κ) (ψ : QBasis ι (Hot κ) W → ℂ)
    (p : QBasis ι (Hot κ) W) :
    (wordOracleMat x *ᵥ ψ) p = ψ (wordOracleMap x p) := by
  rw [wordOracleMat, qPerm_mulVec_apply]
  rfl

/-- Decode a word: the letter it encodes, if any. -/
private noncomputable def wordDecode (e : σ → Hot κ) (h : Hot κ) : Option σ :=
  if hx : ∃ a, e a = h then some hx.choose else none

private theorem wordDecode_code (e : σ → Hot κ) (he : Function.Injective e) (a : σ) :
    wordDecode e (e a) = some a := by
  have hx : ∃ b, e b = e a := ⟨a, rfl⟩
  unfold wordDecode
  split_ifs
  exact congrArg some (he hx.choose_spec)

/-- Swap `⊥ ↔ some a` in the logical register, where `a` is the letter the word `h` encodes. -/
private noncomputable def wordCodeSwap (e : σ → Hot κ) (h : Hot κ) : Equiv.Perm (Option σ) :=
  match wordDecode e h with
  | some a => Equiv.swap none (some a)
  | none => 1

private theorem wordCodeSwap_code (e : σ → Hot κ) (he : Function.Injective e) (a : σ) :
    wordCodeSwap e (e a) = Equiv.swap none (some a) := by
  simp only [wordCodeSwap, wordDecode_code e he]

private theorem wordCodeSwap_twice (e : σ → Hot κ) (h : Hot κ) (a : Option σ) :
    wordCodeSwap e h (wordCodeSwap e h a) = a := by
  simp only [wordCodeSwap]
  rcases wordDecode e h with _ | b <;> simp

/-- The middle step of the word simulation of a value query: on an active index, swap the
logical register according to the word in the answer register. -/
private noncomputable def wordDecodeMap (e : σ → Hot κ) :
    QBasis ι (Hot κ) (Option σ × W) → QBasis ι (Hot κ) (Option σ × W)
  | (some i, some h, (t, w)) => (some i, some h, (wordCodeSwap e h t, w))
  | p => p

private theorem wordDecodeMap_involutive (e : σ → Hot κ) :
    Function.Involutive (wordDecodeMap (ι := ι) (W := W) e) := by
  rintro ⟨(_ | i), (_ | h), t, w⟩ <;> simp [wordDecodeMap, wordCodeSwap_twice]

private noncomputable def wordDecodeMat (e : σ → Hot κ) :
    Matrix (QBasis ι (Hot κ) (Option σ × W)) (QBasis ι (Hot κ) (Option σ × W)) ℂ :=
  qPerm (Function.Involutive.toPerm _ (wordDecodeMap_involutive e))

private theorem wordDecodeMat_apply (e : σ → Hot κ)
    (ψ : QBasis ι (Hot κ) (Option σ × W) → ℂ) (p : QBasis ι (Hot κ) (Option σ × W)) :
    (wordDecodeMat e *ᵥ ψ) p = ψ (wordDecodeMap e p) := by
  rw [wordDecodeMat, qPerm_mulVec_apply]
  rfl

/-- The middle step of the value simulation of a word query: on an active index with a letter
in the answer register, XOR its code into the logical word register. -/
private def wordXorIntoMap (e : σ → Hot κ) :
    QBasis ι σ (Option (Hot κ) × W) → QBasis ι σ (Option (Hot κ) × W)
  | (some i, some a, (h, w)) => (some i, some a, (optHotXor h (e a), w))
  | p => p

private theorem wordXorIntoMap_involutive (e : σ → Hot κ) :
    Function.Involutive (wordXorIntoMap (ι := ι) (W := W) e) := by
  rintro ⟨(_ | i), (_ | a), h, w⟩ <;> simp [wordXorIntoMap, optHotXor_optHotXor]

private noncomputable def wordXorIntoMat (e : σ → Hot κ) :
    Matrix (QBasis ι σ (Option (Hot κ) × W)) (QBasis ι σ (Option (Hot κ) × W)) ℂ :=
  qPerm (Function.Involutive.toPerm _ (wordXorIntoMap_involutive e))

private theorem wordXorIntoMat_apply (e : σ → Hot κ)
    (ψ : QBasis ι σ (Option (Hot κ) × W) → ℂ) (p : QBasis ι σ (Option (Hot κ) × W)) :
    (wordXorIntoMat e *ᵥ ψ) p = ψ (wordXorIntoMap e p) := by
  rw [wordXorIntoMat, qPerm_mulVec_apply]
  rfl

/-- *Query, decode, query* is one value query, for an injective encoding. -/
private theorem word_gadget (e : σ → Hot κ) (he : Function.Injective e) (y : ι → σ)
    (ψ : QBasis ι σ W → ℂ) :
    wordOracleMat (fun i => e (y i)) *ᵥ (wordDecodeMat e *ᵥ
      (wordOracleMat (fun i => e (y i)) *ᵥ crossEmbed (some hotZero) ψ)) =
      crossEmbed (some hotZero) (oracleMat y *ᵥ ψ) := by
  funext p
  rw [wordOracleMat_mulVec_apply', wordDecodeMat_apply, wordOracleMat_mulVec_apply']
  obtain ⟨idx, s, t, w⟩ := p
  rcases idx with _ | i
  · rcases s with _ | h <;> simp [wordOracleMap, wordDecodeMap, oracleMat_mulVec_apply]
  · rcases s with _ | h
    · simp [wordOracleMap, wordDecodeMap]
    · by_cases hh : h = hotZero
      · subst hh
        simp [wordOracleMap, wordDecodeMap, hotXor_self, wordCodeSwap_code e he,
          oracleMat_mulVec_apply]
      · simp [wordOracleMap, wordDecodeMap, hotXor_hotXor, hh]

/-- *Query, XOR into, query* is one word query, for any encoding. -/
private theorem value_gadget (e : σ → Hot κ) (y : ι → σ) (ψ : QBasis ι (Hot κ) W → ℂ) :
    oracleMat y *ᵥ (wordXorIntoMat e *ᵥ (oracleMat y *ᵥ crossEmbed none ψ)) =
      crossEmbed none (wordOracleMat (fun i => e (y i)) *ᵥ ψ) := by
  funext p
  rw [oracleMat_mulVec_apply, wordXorIntoMat_apply, oracleMat_mulVec_apply]
  obtain ⟨idx, s, h, w⟩ := p
  rcases idx with _ | i
  · rcases s with _ | a <;>
      simp [oracleMap, wordXorIntoMap, wordOracleMat_mulVec_apply', wordOracleMap]
  · rcases s with _ | a
    · simp [oracleMap, wordXorIntoMap, wordOracleMat_mulVec_apply', wordOracleMap]
    · by_cases ha : a = y i
      · subst ha
        simp [oracleMap, wordXorIntoMap]
      · simp [oracleMap, wordXorIntoMap, Equiv.swap_apply_def, ha]

private theorem goodProb_crossEmbed {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (rd : QBasis ι α W → O) (G : O → Prop) [DecidablePred G] (v : Option β)
    (ψ : QBasis ι α W → ℂ) :
    goodProb (fun p : QBasis ι β (Option α × W) => rd (p.1, p.2.2)) G (crossEmbed v ψ) =
      goodProb rd G ψ :=
  qProb_crossStrip_crossEmbed (fun p => decide (G (rd p))) v true ψ

/-! ## The two simulations -/

/-- The word simulation of a value-oracle algorithm: even steps are the original steps, odd
steps decode. -/
private noncomputable def simWordOfValue (e : σ → Hot κ) (A : QAlg ι σ O W) :
    QAlg ι (Hot κ) O (Option σ × W) where
  init := crossEmbed (some hotZero) A.init
  init_isQState := isQState_crossEmbed _ A.init_isQState
  step t := if t % 2 = 0 then crossLift (Hot κ) (A.step (t / 2)) else wordDecodeMat e
  step_unitary := by
    intro t
    split_ifs
    · exact crossLift_mem_unitaryGroup (A.step_unitary _)
    · exact qPerm_mem_unitaryGroup _
  readout p := A.readout (p.1, p.2.2)

/-- The value simulation of a word-oracle algorithm: even steps are the original steps, odd
steps XOR the code into the logical register. -/
private noncomputable def simValueOfWord (e : σ → Hot κ) (A : QAlg ι (Hot κ) O W) :
    QAlg ι σ O (Option (Hot κ) × W) where
  init := crossEmbed none A.init
  init_isQState := isQState_crossEmbed _ A.init_isQState
  step t := if t % 2 = 0 then crossLift σ (A.step (t / 2)) else wordXorIntoMat e
  step_unitary := by
    intro t
    split_ifs
    · exact crossLift_mem_unitaryGroup (A.step_unitary _)
    · exact qPerm_mem_unitaryGroup _
  readout p := A.readout (p.1, p.2.2)

private theorem wordState_simWordOfValue (e : σ → Hot κ) (he : Function.Injective e)
    (A : QAlg ι σ O W) (y : ι → σ) (q : ℕ) :
    wordState (simWordOfValue e A) (fun i => e (y i)) (2 * q) =
      crossEmbed (some hotZero) (A.state y q) := by
  induction q with
  | zero => exact crossLift_mulVec_embed (A.step 0) (some hotZero) A.init
  | succ q ih =>
      have hodd : (simWordOfValue e A).step (2 * q + 1) = wordDecodeMat e := by
        simp [simWordOfValue, Nat.add_mod]
      have heven : (simWordOfValue e A).step (2 * (q + 1)) =
          crossLift (Hot κ) (A.step (q + 1)) := by simp [simWordOfValue]
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, wordState, wordState,
        show (2 * q + 1) + 1 = 2 * (q + 1) by omega, heven, hodd, ih,
        word_gadget e he, crossLift_mulVec_embed]
      rfl

private theorem state_simValueOfWord (e : σ → Hot κ) (A : QAlg ι (Hot κ) O W)
    (y : ι → σ) (q : ℕ) :
    (simValueOfWord e A).state y (2 * q) =
      crossEmbed none (wordState A (fun i => e (y i)) q) := by
  induction q with
  | zero => exact crossLift_mulVec_embed (A.step 0) none A.init
  | succ q ih =>
      have hodd : (simValueOfWord e A).step (2 * q + 1) = wordXorIntoMat e := by
        simp [simValueOfWord, Nat.add_mod]
      have heven : (simValueOfWord e A).step (2 * (q + 1)) =
          crossLift σ (A.step (q + 1)) := by simp [simValueOfWord]
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, QAlg.state_succ,
        QAlg.state_succ, show (2 * q + 1) + 1 = 2 * (q + 1) by omega,
        heven, hodd, ih, value_gadget, crossLift_mulVec_embed]
      rfl

/-- **The word oracle simulates the value oracle** at two queries per query: for an injective
encoding `e`, every value-oracle algorithm `A` has a word-oracle algorithm `A'` on the workspace
`Option σ × W` whose success after `2q` word queries to `e ∘ y` equals that of `A` after `q`
value queries to `y`, for every input `y` and every relation `Good` on outputs. -/
theorem exists_wordSim_of_value (e : σ → Hot κ) (he : Function.Injective e)
    (A : QAlg ι σ O W) (q : ℕ) :
    ∃ A' : QAlg ι (Hot κ) O (Option σ × W),
      ∀ (y : ι → σ) (Good : O → Prop) [DecidablePred Good],
        wordSuccessProb A' (2 * q) (fun i => e (y i)) Good =
          goodProb A.readout Good (A.state y q) := by
  refine ⟨simWordOfValue e A, fun y Good _ => ?_⟩
  rw [wordSuccessProb, wordState_simWordOfValue e he]
  exact goodProb_crossEmbed A.readout Good _ _

/-- **The value oracle simulates the word oracle** at two queries per query: for any encoding
`e`, every word-oracle algorithm `A` has a value-oracle algorithm `A'` on the workspace
`Option (Hot κ) × W` whose success after `2q` value queries to `y` equals that of `A` after `q`
word queries to `e ∘ y`, for every input `y` and every relation `Good` on outputs. -/
theorem exists_valueSim_of_word (e : σ → Hot κ) (A : QAlg ι (Hot κ) O W) (q : ℕ) :
    ∃ A' : QAlg ι σ O (Option (Hot κ) × W),
      ∀ (y : ι → σ) (Good : O → Prop) [DecidablePred Good],
        goodProb A'.readout Good (A'.state y (2 * q)) =
          wordSuccessProb A q (fun i => e (y i)) Good := by
  refine ⟨simValueOfWord e A, fun y Good _ => ?_⟩
  rw [state_simValueOfWord, wordSuccessProb]
  exact goodProb_crossEmbed A.readout Good _ _

end QuantumQueryComplexity
