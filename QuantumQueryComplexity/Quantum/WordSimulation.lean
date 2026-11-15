import QuantumQueryComplexity.Quantum.WordOracle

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
  sorry

/-- **The value oracle simulates the word oracle** at two queries per query: for any encoding
`e`, every word-oracle algorithm `A` has a value-oracle algorithm `A'` on the workspace
`Option (Hot κ) × W` whose success after `2q` value queries to `y` equals that of `A` after `q`
word queries to `e ∘ y`, for every input `y` and every relation `Good` on outputs. -/
theorem exists_valueSim_of_word (e : σ → Hot κ) (A : QAlg ι (Hot κ) O W) (q : ℕ) :
    ∃ A' : QAlg ι σ O (Option (Hot κ) × W),
      ∀ (y : ι → σ) (Good : O → Prop) [DecidablePred Good],
        goodProb A'.readout Good (A'.state y (2 * q)) =
          wordSuccessProb A q (fun i => e (y i)) Good := by
  sorry

end QuantumQueryComplexity
