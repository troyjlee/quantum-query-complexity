import QuantumQueryComplexity.Quantum.Relabel
import QuantumQueryComplexity.Quantum.Stopping.PrefixLaw
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Matrix.Block

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option autoImplicit false

/-!
# Measured computations with persistent quantum memory

A **measured computation** (`MeasuredAlg`) keeps one quantum memory during the whole run. After the
initial state and after every query it applies a unitary and measures, in the computational basis
coarse-grained by a map to a finite set `M`; the unitary, the measurement and the decision to halt
may depend on all the earlier outcomes (the transcript, most recent outcome first). The run goes on
until the transcript says to halt, and there is no bound on its length.

`MeasuredAlg.branch a h` is the unnormalized state after the transcript `h`. For a transcript that
can occur (`MeasuredAlg.reach h`: no proper nonempty prefix has halted) its squared norm is the
probability of `h`; for other transcripts it is the probability of `h` in the run that ignores the
halting rule, and it is not used. `MeasuredAlg.halted a B o` is the probability of halting with the
output `o` after at most `B` queries: a transcript of length `t + 1` belongs to `t` queries.

`MeasuredAlg.toPrefixLaw` gives the stopping algorithm. The `B`-query cutoff is realized by one
library algorithm (`MeasuredAlg.compile`): every measurement is deferred by writing its outcome
into a transcript register, and a transcript that has halted is absorbing. Its branch is left
alone by all later gates and recordings. The oracle calls of the other branches still act on the
query registers of a halted branch, which changes neither its label nor its norm; so the law of the
label is the law of the run, and the number of queries of the cutoff is exactly `B`.
-/

namespace QuantumQueryComplexity

open scoped ENNReal Matrix
open Finset Matrix

noncomputable section

/-- **A measured computation with persistent quantum memory.** -/
structure MeasuredAlg (I σ M O W : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
    [Fintype W] [DecidableEq W] where
  /-- The initial state. -/
  init : QBasis I σ W → ℂ
  init_isQState : IsQState init
  /-- The unitary applied after the transcript. -/
  gate : List M → Matrix (QBasis I σ W) (QBasis I σ W) ℂ
  gate_unitary : ∀ h, gate h ∈ Matrix.unitaryGroup (QBasis I σ W) ℂ
  /-- The measurement after that unitary. -/
  outcome : List M → QBasis I σ W → M
  /-- The output with which a nonempty transcript halts, if it does. -/
  halt : List M → Option O

namespace MeasuredAlg

variable {I σ M O W : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
  [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
  (A : MeasuredAlg I σ M O W)

/-! ## The operational semantics -/

/-- The unnormalized state after a transcript, ignoring the halting rule. The first measurement is
made before any query; every later one is made after one more query. Its squared norm is the
probability of the transcript if `reach` holds for it. -/
def branch (a : I → σ) : List M → (QBasis I σ W → ℂ)
  | [] => A.init
  | [m] => qRestrict (A.outcome []) m (A.gate [] *ᵥ A.init)
  | m :: m' :: h =>
      qRestrict (A.outcome (m' :: h)) m (A.gate (m' :: h) *ᵥ (oracleMat a *ᵥ branch a (m' :: h)))

/-- No nonempty prefix of the transcript has halted. -/
def alive : List M → Bool
  | [] => true
  | m :: h => alive h && (A.halt (m :: h)).isNone

/-- The transcript can occur: no proper nonempty prefix has halted. -/
def reach : List M → Bool
  | [] => true
  | _ :: h => A.alive h

/-- The output of a transcript that has just halted. -/
def result : List M → Option O
  | [] => none
  | m :: h => if A.alive h = true then A.halt (m :: h) else none

theorem alive_cons (m : M) (h : List M) :
    A.alive (m :: h) = true ↔ A.alive h = true ∧ A.halt (m :: h) = none := by
  simp [alive]

theorem reach_of_alive {h : List M} (hh : A.alive h = true) : A.reach h = true := by
  cases h with
  | nil => rfl
  | cons m h => exact ((A.alive_cons m h).mp hh).1

theorem reach_of_result {h : List M} (hh : A.result h ≠ none) : A.reach h = true := by
  cases h with
  | nil => rfl
  | cons m h =>
      by_contra hn
      refine hh (ite_eq_right ?_)
      simpa [reach] using hn

theorem not_alive_of_result {h : List M} (hh : A.result h ≠ none) : ¬ A.alive h = true := by
  cases h with
  | nil => exact absurd rfl hh
  | cons m h =>
      intro ha
      obtain ⟨h₁, h₂⟩ := (A.alive_cons m h).mp ha
      refine hh ?_
      rw [result, ite_eq_left h₁, h₂]

theorem result_ne_none_of_reach {h : List M} (hr : A.reach h = true) (ha : ¬ A.alive h = true) :
    A.result h ≠ none := by
  cases h with
  | nil => exact absurd rfl ha
  | cons m h =>
      have hh : A.alive h = true := hr
      rw [result, ite_eq_left hh]
      intro hn
      exact ha ((A.alive_cons m h).mpr ⟨hh, hn⟩)

/-- The transcripts of length at most `n`. -/
def transcripts (M : Type) [Fintype M] (n : ℕ) : Finset (List M) :=
  (List.finite_length_le M n).toFinset

theorem mem_transcripts {n : ℕ} {h : List M} : h ∈ transcripts M n ↔ h.length ≤ n := by
  simp [transcripts]

variable [DecidableEq O]

/-- **The probability of halting with `o` after at most `B` queries.** -/
def halted (a : I → σ) (B : ℕ) (o : O) : ℝ≥0∞ :=
  ∑ h ∈ (transcripts M (B + 1)).filter (fun h => A.result h = some o),
    ENNReal.ofReal (qNormSq (A.branch a h))

theorem halted_mono (a : I → σ) (o : O) : Monotone fun B => A.halted a B o := by
  intro B B' h
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx
  rw [Finset.mem_filter, mem_transcripts] at hx ⊢
  exact ⟨by omega, hx.2⟩

/-! ## The compiled cutoff -/

/-- The transcript register of the `B`-query cutoff. -/
abbrev Tr (M : Type) (B : ℕ) : Type := {h : List M // h.length ≤ B + 1}

instance (B : ℕ) : Fintype (Tr M B) := (List.finite_length_le M (B + 1)).fintype

/-- The basis with a transcript register, as the original basis with a label. -/
def trEquiv (B : ℕ) : QBasis I σ (W × Tr M B) ≃ QBasis I σ W × Tr M B where
  toFun p := ((p.1, p.2.1, p.2.2.1), p.2.2.2)
  invFun x := (x.1.1, x.1.2.1, (x.1.2.2, x.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The part of a state with the transcript `r`. -/
def slice {B : ℕ} (Ψ : QBasis I σ (W × Tr M B) → ℂ) (r : Tr M B) : QBasis I σ W → ℂ :=
  fun k => Ψ (k.1, k.2.1, (k.2.2, r))

/-- Gates controlled by the transcript register. -/
def ctrlGate {B : ℕ} (G : Tr M B → Matrix (QBasis I σ W) (QBasis I σ W) ℂ) :
    Matrix (QBasis I σ (W × Tr M B)) (QBasis I σ (W × Tr M B)) ℂ :=
  (Matrix.blockDiagonal G).submatrix (trEquiv B) (trEquiv B)

theorem ctrlGate_mem {B : ℕ} {G : Tr M B → Matrix (QBasis I σ W) (QBasis I σ W) ℂ}
    (hG : ∀ r, G r ∈ Matrix.unitaryGroup (QBasis I σ W) ℂ) :
    ctrlGate G ∈ Matrix.unitaryGroup (QBasis I σ (W × Tr M B)) ℂ := by
  refine submatrix_mem_unitaryGroup _ ?_
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  have h : (fun r => (G r)ᴴ * G r) = 1 := by
    funext r
    have := hG r
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this
    exact this
  rw [h, Matrix.blockDiagonal_one]

theorem slice_ctrlGate {B : ℕ} (G : Tr M B → Matrix (QBasis I σ W) (QBasis I σ W) ℂ)
    (Ψ : QBasis I σ (W × Tr M B) → ℂ) (r : Tr M B) :
    slice (ctrlGate G *ᵥ Ψ) r = G r *ᵥ slice Ψ r := by
  funext k
  have h : (ctrlGate G *ᵥ Ψ) ((trEquiv B).symm (k, r)) =
      ∑ x : QBasis I σ W × Tr M B, Matrix.blockDiagonal G (k, r) x * Ψ ((trEquiv B).symm x) := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (trEquiv B).symm]
    simp [ctrlGate]
  change (ctrlGate G *ᵥ Ψ) ((trEquiv B).symm (k, r)) = _
  rw [h, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
  · simp only [Matrix.blockDiagonal_apply, ite_true]
    rfl
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [Matrix.blockDiagonal_apply, ite_eq_right (Ne.symm hr'), zero_mul]
  · simp

theorem slice_oracle {B : ℕ} (a : I → σ) (Ψ : QBasis I σ (W × Tr M B) → ℂ) (r : Tr M B) :
    slice (oracleMat a *ᵥ Ψ) r = oracleMat a *ᵥ slice Ψ r := by
  funext ⟨i, s, w⟩
  rw [slice, oracleMat_mulVec_apply, oracleMat_mulVec_apply]
  rcases i with _ | i <;> rfl

/-- Recording the outcome of measurement number `t` into the transcript register: the transcript
of length `t` and its extension by the outcome are exchanged. -/
def recTr {B : ℕ} (t : ℕ) (k : QBasis I σ W) (r : Tr M B) : Tr M B :=
  if h : r.1.length = t ∧ t ≤ B ∧ A.alive r.1 = true then
    ⟨A.outcome r.1 k :: r.1, by rw [List.length_cons]; omega⟩
  else if r.1 = A.outcome r.1.tail k :: r.1.tail ∧ r.1.tail.length = t ∧
      A.alive r.1.tail = true then
    ⟨r.1.tail, by have := r.2; rw [List.length_tail]; omega⟩
  else r

theorem recTr_alive {B t : ℕ} (ht : t ≤ B) (k : QBasis I σ W) {r : Tr M B}
    (hl : r.1.length = t) (ha : A.alive r.1 = true) :
    (A.recTr t k r).1 = A.outcome r.1 k :: r.1 := by
  rw [recTr, dite_eq_left ⟨hl, ht, ha⟩]

theorem recTr_cons {B t : ℕ} (k : QBasis I σ W) {h₀ : List M} {m : M}
    (hr : (m :: h₀).length ≤ B + 1) (hl : h₀.length = t) (ha : A.alive h₀ = true)
    (hm : A.outcome h₀ k = m) : (A.recTr t k (⟨m :: h₀, hr⟩ : Tr M B)).1 = h₀ := by
  have h₁ : ¬ ((m :: h₀).length = t ∧ t ≤ B ∧ A.alive (m :: h₀) = true) := fun h => by
    have := h.1
    rw [List.length_cons] at this
    omega
  rw [recTr, dite_eq_right h₁, ite_eq_left ⟨by rw [List.tail_cons, hm], hl, ha⟩]
  rfl

theorem recTr_fix {B t : ℕ} (k : QBasis I σ W) {r : Tr M B}
    (h₁ : ¬ (r.1.length = t ∧ t ≤ B ∧ A.alive r.1 = true))
    (h₂ : ¬ ∃ h₀, r.1 = A.outcome h₀ k :: h₀ ∧ h₀.length = t ∧ A.alive h₀ = true) :
    A.recTr t k r = r := by
  rw [recTr, dite_eq_right h₁, ite_eq_right fun h => h₂ ⟨_, h⟩]

theorem recTr_involutive {B : ℕ} (t : ℕ) (k : QBasis I σ W) :
    Function.Involutive (A.recTr (B := B) t k) := by
  intro r
  by_cases h₁ : r.1.length = t ∧ t ≤ B ∧ A.alive r.1 = true
  · have e : A.recTr t k r = ⟨A.outcome r.1 k :: r.1, by rw [List.length_cons]; omega⟩ :=
      Subtype.ext (A.recTr_alive h₁.2.1 k h₁.1 h₁.2.2)
    rw [e]
    exact Subtype.ext (A.recTr_cons k _ h₁.1 h₁.2.2 rfl)
  · by_cases h₂ : ∃ h₀, r.1 = A.outcome h₀ k :: h₀ ∧ h₀.length = t ∧ A.alive h₀ = true
    · obtain ⟨h₀, hr, hl, ha⟩ := h₂
      obtain ⟨r, hrB⟩ := r
      simp only at hr
      subst hr
      have e := A.recTr_cons (B := B) k hrB hl ha rfl
      have ht : t ≤ B := by
        rw [List.length_cons] at hrB
        omega
      have h₃ := A.recTr_alive ht k (r := A.recTr t k ⟨A.outcome h₀ k :: h₀, hrB⟩)
        (by rw [e]; exact hl) (by rw [e]; exact ha)
      refine Subtype.ext ?_
      rw [h₃, e]
    · rw [A.recTr_fix k h₁ h₂, A.recTr_fix k h₁ h₂]

/-- The recording permutation on the basis. -/
def recMap {B : ℕ} (t : ℕ) (p : QBasis I σ (W × Tr M B)) : QBasis I σ (W × Tr M B) :=
  (p.1, p.2.1, (p.2.2.1, A.recTr t (p.1, p.2.1, p.2.2.1) p.2.2.2))

theorem recMap_involutive {B : ℕ} (t : ℕ) :
    Function.Involutive (A.recMap (B := B) t) := by
  rintro ⟨i, s, w, r⟩
  simp only [recMap]
  rw [A.recTr_involutive t (i, s, w) r]

/-- The recording unitary. -/
def recMat {B : ℕ} (t : ℕ) :
    Matrix (QBasis I σ (W × Tr M B)) (QBasis I σ (W × Tr M B)) ℂ :=
  qPerm (Function.Involutive.toPerm _ (A.recMap_involutive t))

theorem slice_recMat {B : ℕ} (t : ℕ) (Ψ : QBasis I σ (W × Tr M B) → ℂ) (r : Tr M B)
    (k : QBasis I σ W) : slice (A.recMat t *ᵥ Ψ) r k = slice Ψ (A.recTr t k r) k := by
  rw [slice, recMat, qPerm_mulVec_apply]
  rfl

/-- **The compiled cutoff**: deferred measurements, recorded in the transcript register. -/
def compile (B : ℕ) : QAlg I σ (Option O) (W × Tr M B) where
  init p := if p.2.2.2 = ⟨[], Nat.zero_le _⟩ then A.init (p.1, p.2.1, p.2.2.1) else 0
  init_isQState := by
    have h := A.init_isQState
    rw [IsQState, qNormSq_def] at h ⊢
    rw [← Equiv.sum_comp (trEquiv B).symm, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_eq_single (⟨[], Nat.zero_le _⟩ : Tr M B)]
    · rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [trEquiv]
    · intro r _ hr
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [trEquiv, hr]
    · simp
  step t := A.recMat t *
    ctrlGate fun r => if r.1.length = t ∧ A.alive r.1 = true then A.gate r.1 else 1
  step_unitary t := by
    refine mul_mem (qPerm_mem_unitaryGroup _) (ctrlGate_mem fun r => ?_)
    split_ifs
    · exact A.gate_unitary _
    · exact one_mem_qUnitary
  readout p := A.result p.2.2.2.1

/-- What the compiled cutoff holds after `t` queries. -/
structure Holds {B : ℕ} (a : I → σ) (t : ℕ) (Ψ : QBasis I σ (W × Tr M B) → ℂ) : Prop where
  /-- The branches just measured hold their states. -/
  current : ∀ r : Tr M B, r.1.length = t + 1 → A.reach r.1 = true → slice Ψ r = A.branch a r.1
  /-- The branches that halted earlier keep their norms. -/
  stopped : ∀ r : Tr M B, r.1.length ≤ t → A.result r.1 ≠ none →
    qNormSq (slice Ψ r) = qNormSq (A.branch a r.1)
  /-- No other transcript is present. -/
  absent : ∀ r : Tr M B, ¬ (r.1.length = t + 1 ∧ A.reach r.1 = true) →
    ¬ (r.1.length ≤ t ∧ A.result r.1 ≠ none) → slice Ψ r = 0

theorem branch_cons_cons (a : I → σ) (m : M) {h : List M} (hh : h ≠ []) :
    A.branch a (m :: h) =
      qRestrict (A.outcome h) m (A.gate h *ᵥ (oracleMat a *ᵥ A.branch a h)) := by
  cases h with
  | nil => exact absurd rfl hh
  | cons m' h => rfl

theorem holds_zero {B : ℕ} (a : I → σ) : A.Holds a 0 ((A.compile B).state a 0) := by
  set G : Tr M B → Matrix (QBasis I σ W) (QBasis I σ W) ℂ := fun r =>
    if r.1.length = 0 ∧ A.alive r.1 = true then A.gate r.1 else 1 with hG
  set Φ := ctrlGate G *ᵥ (A.compile B).init with hΦ
  have hstate : (A.compile B).state a 0 = A.recMat 0 *ᵥ Φ := by
    rw [QAlg.state_zero, hΦ, Matrix.mulVec_mulVec]
    rfl
  have hnil : ∀ r : Tr M B, r.1 = [] → slice Φ r = A.gate [] *ᵥ A.init := by
    intro r hr
    have hr' : r = ⟨[], Nat.zero_le _⟩ := Subtype.ext hr
    rw [hΦ, slice_ctrlGate, hG]
    simp only [hr, List.length_nil, alive, and_self, ite_true]
    congr 1
    funext k
    simp [slice, compile, hr']
  have hne : ∀ r : Tr M B, r.1 ≠ [] → slice Φ r = 0 := by
    intro r hr
    have hr' : r ≠ ⟨[], Nat.zero_le _⟩ := fun h => hr (congrArg Subtype.val h)
    rw [hΦ, slice_ctrlGate]
    have : slice (A.compile B).init r = 0 := by
      funext k
      simp [slice, compile, hr']
    rw [this, Matrix.mulVec_zero]
  rw [hstate]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hrB⟩ hl -
    obtain ⟨m, rfl⟩ := List.length_eq_one_iff.mp hl
    funext k
    rw [slice_recMat, branch, qRestrict]
    by_cases hm : A.outcome [] k = m
    · rw [ite_eq_left hm, hnil _ (A.recTr_cons (t := 0) k hrB rfl rfl hm)]
    · rw [ite_eq_right hm, A.recTr_fix k, hne _ (by simp)]
      · rfl
      · simp
      · rintro ⟨h₀, h₁, h₂, -⟩
        obtain rfl := List.length_eq_zero_iff.mp h₂
        simp only [List.cons.injEq, and_true] at h₁
        exact hm h₁.symm
  · intro r hl hres
    have : r.1 = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    rw [this] at hres
    exact absurd rfl hres
  · intro r h₁ _
    funext k
    rw [slice_recMat]
    by_cases hr : r.1 = []
    · rw [hne _ (by rw [A.recTr_alive (Nat.zero_le B) k (by rw [hr]; rfl) (by rw [hr]; rfl)]; simp)]
    · rw [A.recTr_fix k, hne r hr]
      · intro h
        exact hr (List.length_eq_zero_iff.mp h.1)
      · rintro ⟨h₀, h₂, h₃, -⟩
        obtain rfl := List.length_eq_zero_iff.mp h₃
        refine h₁ ⟨by rw [h₂]; rfl, ?_⟩
        rw [h₂]
        rfl

theorem holds_succ {B : ℕ} (a : I → σ) {t : ℕ} (ht : t + 1 ≤ B)
    (h : A.Holds a t ((A.compile B).state a t)) :
    A.Holds a (t + 1) ((A.compile B).state a (t + 1)) := by
  set Ψ := (A.compile B).state a t with hΨ
  set G : Tr M B → Matrix (QBasis I σ W) (QBasis I σ W) ℂ := fun r =>
    if r.1.length = t + 1 ∧ A.alive r.1 = true then A.gate r.1 else 1 with hG
  set Φ := ctrlGate G *ᵥ (oracleMat a *ᵥ Ψ) with hΦ
  have hstate : (A.compile B).state a (t + 1) = A.recMat (t + 1) *ᵥ Φ := by
    change (A.recMat (t + 1) * ctrlGate G) *ᵥ (oracleMat a *ᵥ Ψ) = _
    rw [← Matrix.mulVec_mulVec]
  have hslice : ∀ r, slice Φ r = G r *ᵥ (oracleMat a *ᵥ slice Ψ r) := fun r => by
    rw [hΦ, slice_ctrlGate, slice_oracle]
  -- the active branches
  have hact : ∀ r : Tr M B, r.1.length = t + 1 → A.alive r.1 = true →
      slice Φ r = A.gate r.1 *ᵥ (oracleMat a *ᵥ A.branch a r.1) := by
    intro r hl ha
    rw [hslice, h.current r hl (A.reach_of_alive ha), hG]
    simp only [hl, ha, and_self, ite_true]
  -- the absent transcripts
  have habs : ∀ r : Tr M B, ¬ (r.1.length = t + 1 ∧ A.reach r.1 = true) →
      ¬ (r.1.length ≤ t ∧ A.result r.1 ≠ none) → slice Φ r = 0 := by
    intro r h₁ h₂
    rw [hslice, h.absent r h₁ h₂, Matrix.mulVec_zero, Matrix.mulVec_zero]
  rw [hstate]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hrB⟩ hl hr
    obtain ⟨m, h₀, rfl⟩ : ∃ m h₀, r = m :: h₀ := by
      cases r with
      | nil => simp at hl
      | cons m h₀ => exact ⟨m, h₀, rfl⟩
    have hl₀ : h₀.length = t + 1 := by
      simp only [List.length_cons] at hl
      omega
    have ha : A.alive h₀ = true := hr
    have hne : h₀ ≠ [] := by
      rintro rfl
      simp at hl₀
    funext k
    rw [slice_recMat, A.branch_cons_cons a m hne, qRestrict]
    by_cases hm : A.outcome h₀ k = m
    · have e := A.recTr_cons k hrB hl₀ ha hm
      rw [ite_eq_left hm, hact _ (by rw [e]; exact hl₀) (by rw [e]; exact ha), e]
    · rw [ite_eq_right hm, A.recTr_fix k, habs]
      · rfl
      · rintro ⟨h₁, -⟩
        simp only [List.length_cons] at h₁
        omega
      · rintro ⟨h₁, -⟩
        simp only [List.length_cons] at h₁
        omega
      · rintro ⟨h₁, -⟩
        simp only [List.length_cons] at h₁
        omega
      · rintro ⟨h₁, h₂, -⟩
        simp only [List.cons.injEq] at h₂
        obtain ⟨h₂, rfl⟩ := h₂
        exact hm h₂.symm
  · intro r hl hres
    have hna := A.not_alive_of_result hres
    have hfix : ∀ k, A.recTr (t + 1) k r = r := fun k => by
      refine A.recTr_fix k (fun h' => hna h'.2.2) ?_
      rintro ⟨h₀, h₁, h₂, -⟩
      have := congrArg List.length h₁
      rw [List.length_cons] at this
      omega
    have e : slice (A.recMat (t + 1) *ᵥ Φ) r = oracleMat a *ᵥ slice Ψ r := by
      funext k
      rw [slice_recMat, hfix, hslice, hG]
      simp only
      rw [ite_eq_right fun h' => hna h'.2, Matrix.one_mulVec]
    rw [e, qNormSq_mulVec (oracleMat_mem_unitaryGroup a)]
    by_cases hlt : r.1.length = t + 1
    · rw [h.current r hlt (A.reach_of_result hres)]
    · exact h.stopped r (by omega) hres
  · intro r h₁ h₂
    funext k
    rw [slice_recMat]
    by_cases hact' : r.1.length = t + 1 ∧ A.alive r.1 = true
    · have e := A.recTr_alive ht k hact'.1 hact'.2
      have hlen : (A.recTr (t + 1) k r).1.length = t + 2 := by
        rw [e, List.length_cons, hact'.1]
      rw [habs _ (fun h' => by have := h'.1; omega) (fun h' => by have := h'.1; omega)]
    · have hfix : A.recTr (t + 1) k r = r := by
        refine A.recTr_fix k (fun h' => hact' ⟨h'.1, h'.2.2⟩) ?_
        rintro ⟨h₀, h₃, h₄, h₅⟩
        refine h₁ ⟨by rw [h₃, List.length_cons, h₄], ?_⟩
        rw [h₃]
        exact h₅
      rw [hfix, habs r]
      · rintro ⟨hl, hr⟩
        have hna : ¬ A.alive r.1 = true := fun ha => hact' ⟨hl, ha⟩
        exact h₂ ⟨hl.le, A.result_ne_none_of_reach hr hna⟩
      · rintro ⟨hl, hres⟩
        exact h₂ ⟨by omega, hres⟩

theorem holds {B : ℕ} (a : I → σ) {t : ℕ} (ht : t ≤ B) :
    A.Holds a t ((A.compile B).state a t) := by
  induction t with
  | zero => exact A.holds_zero a
  | succ t ih => exact A.holds_succ a ht (ih (by omega))

/-- **The compiled cutoff has the law of the run.** -/
theorem prob_compile (a : I → σ) (B : ℕ) (o : O) :
    (A.compile B).prob a B (some o) = (A.halted a B o).toReal := by
  have hH := A.holds a (le_refl B)
  have h₁ : (A.compile B).prob a B (some o) =
      ∑ r : Tr M B, if A.result r.1 = some o then
        qNormSq (slice ((A.compile B).state a B) r) else 0 := by
    rw [QAlg.prob, qProb, ← Equiv.sum_comp (trEquiv B).symm, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hro : ∀ k, (A.compile B).readout ((trEquiv B).symm (k, r)) = A.result r.1 := fun _ => rfl
    simp only [hro]
    split_ifs
    · rfl
    · simp
  have h₂ : ∀ r : Tr M B, (if A.result r.1 = some o then
      qNormSq (slice ((A.compile B).state a B) r) else 0) =
      if A.result r.1 = some o then qNormSq (A.branch a r.1) else 0 := by
    intro r
    split_ifs with hr
    · have hres : A.result r.1 ≠ none := by rw [hr]; simp
      by_cases hl : r.1.length = B + 1
      · rw [hH.current r hl (A.reach_of_result hres)]
      · exact hH.stopped r (by have := r.2; omega) hres
    · rfl
  rw [h₁]
  simp only [h₂]
  rw [halted, ENNReal.toReal_sum fun h _ => ENNReal.ofReal_ne_top, Finset.sum_filter,
    ← Finset.sum_subtype (transcripts M (B + 1)) (fun h => mem_transcripts)
      (fun h => if A.result h = some o then qNormSq (A.branch a h) else 0)]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  · rw [ENNReal.toReal_ofReal (qNormSq_nonneg _)]
  · rfl

variable [Fintype O]

theorem halted_ne_top (a : I → σ) (B : ℕ) (o : O) : A.halted a B o ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

theorem sum_halted_le (a : I → σ) (B : ℕ) : ∑ o, A.halted a B o ≤ 1 := by
  have hsum := sum_qProb_eq_one ((A.compile B).state_isQState a B) (A.compile B).readout
  rw [Fintype.sum_option] at hsum
  have h0 := qProb_nonneg (A.compile B).readout ((A.compile B).state a B) none
  have h : (∑ o, A.halted a B o).toReal ≤ 1 := by
    rw [ENNReal.toReal_sum fun o _ => A.halted_ne_top a B o]
    simp only [← A.prob_compile]
    simp only [QAlg.prob]
    linarith
  have hne : ∑ o, A.halted a B o ≠ ⊤ := ENNReal.sum_ne_top.mpr fun o _ => A.halted_ne_top a B o
  rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

variable {X : Type}

/-- **A measured computation as a stopping algorithm.** -/
def toPrefixLaw (read : X → I → σ) : PrefixLaw read O where
  halted x := A.halted (read x)
  mono_halted x o := A.halted_mono (read x) o
  subprob x B := A.sum_halted_le (read x) B
  realize B := by
    refine ⟨W × Tr M B, inferInstance, inferInstance, A.compile B, fun x o => ?_⟩
    cases o with
    | some o => exact A.prob_compile (read x) B o
    | none =>
        have hsum := sum_qProb_eq_one ((A.compile B).state_isQState (read x) B)
          (A.compile B).readout
        rw [Fintype.sum_option] at hsum
        have hs : ∑ o, qProb (A.compile B).readout ((A.compile B).state (read x) B) (some o) =
            (∑ o, A.halted (read x) B o).toReal := by
          rw [ENNReal.toReal_sum fun o _ => A.halted_ne_top (read x) B o]
          exact Finset.sum_congr rfl fun o _ => A.prob_compile (read x) B o
        rw [cutoffLaw, ENNReal.toReal_sub_of_le (A.sum_halted_le (read x) B) ENNReal.one_ne_top,
          ENNReal.toReal_one, ← hs, QAlg.prob]
        linarith

end MeasuredAlg

end

end QuantumQueryComplexity
