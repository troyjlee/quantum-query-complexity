import QuantumQueryComplexity.LearningGraph.ArcSystem

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Extended learning graphs

Carette, Laurière and Magniez, *Extended learning graphs for triangle finding*, STACS 2017
(arXiv:1609.07786), Definitions 3.1 and 3.2 and Theorem 3.3, for a decision problem
`f : X → Bool` on a promise `read : X → ι → σ`.

An **extended learning graph** (`ExtLearningGraph`) is a directed graph with vertices `V`, edges
`E` and a root, whose vertices are labelled by sets of indices: the root has the label `∅`, and an
edge `e` from `tail e` to `head e` *loads* the index `load e`, so that
`label (head e) = insert (load e) (label (tail e))`. Each edge carries a weight `w₀ y e ≥ 0` for
every negative input `y` and a weight `w₁ x e ≥ 0` for every positive input `x`, and every positive
input `x` routes a unit flow `p x` from the root, conserved at every vertex other than the root and
the *sinks* of `x`, whose labels contain a 1-certificate for `x`. The two weights agree where a
positive and a negative input first separate: `w₀ y e = w₁ x e` whenever `x` and `y` agree on
`label (tail e)` and differ at `load e`. The negative complexity of `y` is `∑_e w₀ y e`, and the
positive complexity of `x` is `∑_e (p x e)² / w₁ x e`.

* `ExtLearningGraph.sum_cut`: for a positive `x` and a negative `y`, the flow of `x` along the edges
  that leave the vertices on whose labels `x` and `y` agree is `1`. Summing out-flow minus in-flow
  over those vertices leaves only the root; the edges that leave them are the edges whose tail label
  `x` and `y` agree on and whose loaded index they differ at.
* `ExtLearningGraph.hasDualOn` (CLM17 Theorem 3.3): if every negative input has complexity at most
  `C₀ > 0` and every positive input at most `C₁ > 0`, then `f` has a dual adversary solution of cost
  `√(C₀ C₁)` on the promise. The proof is CLM17's: the edges are the arcs of an arc system, the
  state of an input on an edge is its record on `label (tail e)`, a positive input has amplitude
  `λ p / √w₁` and a negative one `√w₀ / λ`, and feasibility is the cut identity.
* `ExtLearningGraph.ofPaths`: flows along paths. Each positive input follows a duplicate-free list
  of edges, starting at the root, each edge starting where the previous one ends
  (`head eₖ = tail eₖ₊₁`), and ending at a vertex whose label certifies the input; its flow is the
  indicator of the list. This is the form in which a classical query strategy gives an extended
  learning graph: Lin and Lin, and Beigi and Taghavi, use a decision tree, whose positive inputs
  each follow their own path. `ofPaths_posComplexity`: the positive complexity of a path is the
  sum of `1 / w₁` along it.

Compared with CLM17's definition, the hypotheses are weaker in three ways, none of which the dual
needs: the weights may depend on an input arbitrarily (CLM17 ask that they depend on `z` only
through its values on `label (head e)`, which makes the graph describe an algorithm); the graph need
not be acyclic and the flow need not be nonnegative; and an edge may load an index already in the
label of its tail (such an edge never leaves an agreement set).

The block arc systems of `LearningGraph/BlockSys` are the case in which one conductance, read from
the record on the incoming set, serves both weights. Here the two weights are separate and may
depend on the loaded value itself, as CLM17's consistency condition allows: a query strategy that
charges a negative input `w_{y_e}` and a positive one `w_{1−x_e}` is of this kind.
-/

namespace QuantumQueryComplexity

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {σ : Type} [DecidableEq σ]
variable {X : Type} [Fintype X]

/-- **An extended learning graph** (CLM17, Definition 3.1) for `f : X → Bool` on the promise
`read : X → ι → σ`, with vertices `V` and edges `E`. Positive inputs are the `x` with
`f x = true`, negative inputs the `y` with `f y = false`. -/
structure ExtLearningGraph (read : X → ι → σ) (f : X → Bool) (V E : Type) [Fintype E]
    [DecidableEq V] where
  /-- The root. -/
  root : V
  /-- The vertex an edge leaves. -/
  tail : E → V
  /-- The vertex an edge enters. -/
  head : E → V
  /-- The indices loaded on the way to a vertex. -/
  label : V → Finset ι
  /-- The index an edge loads. -/
  load : E → ι
  /-- Nothing is loaded at the root. -/
  label_root : label root = ∅
  /-- An edge loads one index on top of the label of its tail. -/
  label_head : ∀ e, label (head e) = insert (load e) (label (tail e))
  /-- The weight of an edge for a negative input. -/
  w₀ : X → E → ℝ
  /-- The weight of an edge for a positive input. -/
  w₁ : X → E → ℝ
  /-- The flow of a positive input. -/
  p : X → E → ℝ
  /-- The vertices at which the flow of a positive input may stop. -/
  sink : X → V → Prop
  /-- Negative weights are nonnegative. -/
  w₀_nonneg : ∀ y e, f y = false → 0 ≤ w₀ y e
  /-- Positive weights are nonnegative. -/
  w₁_nonneg : ∀ x e, f x = true → 0 ≤ w₁ x e
  /-- **The weights agree at a separation**: where a positive `x` and a negative `y` agree on the
  label of the tail and differ at the loaded index, `w₀ y e = w₁ x e`. -/
  consistent : ∀ x y e, f x = true → f y = false →
    (∀ i ∈ label (tail e), read x i = read y i) → read x (load e) ≠ read y (load e) →
    w₀ y e = w₁ x e
  /-- The flow only uses edges of positive weight. -/
  supp : ∀ x e, f x = true → w₁ x e = 0 → p x e = 0
  /-- A unit of flow leaves the root. -/
  source : ∀ x, f x = true → ∑ e ∈ univ.filter (fun e => tail e = root), p x e = 1
  /-- The flow is conserved at every vertex other than the root and the sinks. -/
  conserve : ∀ x, f x = true → ∀ v, v ≠ root → ¬ sink x v →
    ∑ e ∈ univ.filter (fun e => tail e = v), p x e
      = ∑ e ∈ univ.filter (fun e => head e = v), p x e
  /-- **A sink certifies the positive input**: every negative input differs from it on the
  label. -/
  sinkCert : ∀ x y, f x = true → f y = false → ∀ v, sink x v → ∃ i ∈ label v, read x i ≠ read y i

namespace ExtLearningGraph

variable {read : X → ι → σ} {f : X → Bool} {V E : Type} [Fintype E] [DecidableEq V]

omit [Fintype ι] [DecidableEq σ] [Fintype X] in
/-- No edge enters the root: the label of a head contains the loaded index. -/
lemma head_ne_root (L : ExtLearningGraph read f V E) (e : E) : L.head e ≠ L.root := by
  intro h
  have hl := L.label_head e
  rw [h, L.label_root] at hl
  exact Finset.insert_ne_empty _ _ hl.symm

omit [Fintype X] in
/-- **The cut identity**: for a positive `x` and a negative `y`, the flow of `x` along the edges
whose tail label `x` and `y` agree on and whose loaded index they differ at is `1`. -/
theorem sum_cut [Fintype V] (L : ExtLearningGraph read f V E) {x y : X} (hx : f x = true)
    (hy : f y = false) :
    (∑ e, if read x (L.load e) = read y (L.load e) then (0 : ℝ)
      else if setMask (read x) (L.label (L.tail e)) = setMask (read y) (L.label (L.tail e))
        then L.p x e else 0) = 1 := by
  classical
  -- the agreement indicator of a vertex
  let A : V → Prop := fun v => ∀ i ∈ L.label v, read x i = read y i
  let a : V → ℝ := fun v => if A v then 1 else 0
  have hhead : ∀ e, A (L.head e) ↔ A (L.tail e) ∧ read x (L.load e) = read y (L.load e) := by
    intro e
    simp only [A, L.label_head e, Finset.mem_insert, forall_eq_or_imp]
    exact and_comm
  -- each term is the flow times the drop of the indicator along the edge
  have hterm : ∀ e, (if read x (L.load e) = read y (L.load e) then (0 : ℝ)
      else if setMask (read x) (L.label (L.tail e)) = setMask (read y) (L.label (L.tail e))
        then L.p x e else 0) = L.p x e * a (L.tail e) - L.p x e * a (L.head e) := by
    intro e
    by_cases hd : read x (L.load e) = read y (L.load e)
    · have hiff : A (L.head e) ↔ A (L.tail e) := by rw [hhead e]; exact and_iff_left hd
      simp only [hd, ite_true, a, hiff, sub_self]
    · have hnh : ¬ A (L.head e) := fun h => hd ((hhead e).1 h).2
      rw [ite_eq_right hd]
      simp only [a, hnh, ite_false, mul_zero, sub_zero, setMask_eq_iff]
      by_cases ht : A (L.tail e)
      · rw [ite_eq_left ht, ite_eq_left ht, mul_one]
      · rw [ite_eq_right ht, ite_eq_right ht, mul_zero]
  -- out-flow and in-flow, vertex by vertex
  let out : V → ℝ := fun v => ∑ e ∈ univ.filter (fun e => L.tail e = v), L.p x e
  let inn : V → ℝ := fun v => ∑ e ∈ univ.filter (fun e => L.head e = v), L.p x e
  have hout : ∑ e, L.p x e * a (L.tail e) = ∑ v, a v * out v := by
    rw [← Finset.sum_fiberwise univ L.tail (fun e => L.p x e * a (L.tail e))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2, mul_comm]
  have hin : ∑ e, L.p x e * a (L.head e) = ∑ v, a v * inn v := by
    rw [← Finset.sum_fiberwise univ L.head (fun e => L.p x e * a (L.head e))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2, mul_comm]
  -- only the root survives
  have hv : ∀ v, a v * out v - a v * inn v = if v = L.root then 1 else 0 := by
    intro v
    by_cases hr : v = L.root
    · subst hr
      have hA : A L.root := fun i hi => by rw [L.label_root] at hi; exact absurd hi (by simp)
      have hinn : inn L.root = 0 := Finset.sum_eq_zero fun e he =>
        absurd (Finset.mem_filter.mp he).2 (L.head_ne_root e)
      simp only [a, hA, ite_true, one_mul, hinn, sub_zero, out]
      exact L.source x hx
    · rw [ite_eq_right hr]
      by_cases hA : A v
      · have hns : ¬ L.sink x v := fun hs => by
          obtain ⟨i, hi, hne⟩ := L.sinkCert x y hx hy v hs
          exact hne (hA i hi)
        simp only [a, hA, ite_true, one_mul, out, inn, L.conserve x hx v hr hns, sub_self]
      · simp only [a, hA, ite_false, zero_mul, sub_self]
  rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_sub_distrib, hout, hin,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun v _ => hv v]
  simp

/-- **The arc system of an extended learning graph**: the arcs are the edges, the state of an
input on an edge is its record on the label of the tail, and there is one component, carrying
`λ p / √w₁` for a positive input and `√w₀ / λ` for a negative one. -/
noncomputable def toArcSystem (L : ExtLearningGraph read f V E) (lam : ℝ) :
    ArcSystem read f E (ι → Option σ) Unit where
  load := L.load
  state e z := setMask (read z) (L.label (L.tail e))
  amp e z _ := if f z = true then lam * L.p z e / Real.sqrt (L.w₁ z e)
    else Real.sqrt (L.w₀ z e) / lam

omit [Fintype ι] [DecidableEq σ] [Fintype X] in
/-- At a separation the two amplitudes multiply to the flow. -/
lemma amp_mul_amp (L : ExtLearningGraph read f V E) {lam : ℝ} (hlam : lam ≠ 0) {x y : X}
    (hx : f x = true) (hy : f y = false) (e : E)
    (hagree : ∀ i ∈ L.label (L.tail e), read x i = read y i)
    (hd : read x (L.load e) ≠ read y (L.load e)) :
    (lam * L.p x e / Real.sqrt (L.w₁ x e)) * (Real.sqrt (L.w₀ y e) / lam) = L.p x e := by
  rw [L.consistent x y e hx hy hagree hd]
  by_cases hw : L.w₁ x e = 0
  · rw [L.supp x e hx hw]
    ring
  · have hs : Real.sqrt (L.w₁ x e) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (L.w₁_nonneg x e hx) (Ne.symm hw))).ne'
    field_simp

omit [Fintype X] in
/-- The arc system of an extended learning graph is feasible: its cross sum is the cut sum. -/
theorem toArcSystem_feasible [Fintype V] [Fintype σ] (L : ExtLearningGraph read f V E) {lam : ℝ}
    (hlam : lam ≠ 0) : (L.toArcSystem lam).Feasible := by
  intro x y hx hy
  rw [← L.sum_cut hx hy]
  unfold ArcSystem.cross
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [toArcSystem, Finset.univ_unique, Finset.sum_singleton, hx, hy, ite_true,
    Bool.false_eq_true, ite_false]
  by_cases hd : read x (L.load e) = read y (L.load e)
  · simp only [hd, ite_true]
  · rw [ite_eq_right hd, ite_eq_right hd]
    by_cases hm : setMask (read x) (L.label (L.tail e)) = setMask (read y) (L.label (L.tail e))
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact L.amp_mul_amp hlam hx hy e (setMask_eq_iff.mp hm) hd
    · rw [ite_eq_right hm, ite_eq_right hm]

omit [Fintype ι] [DecidableEq σ] [Fintype X] in
/-- The cost of an input in the arc system: `λ²` times its positive complexity if it is
positive, `λ⁻²` times its negative complexity if it is negative. -/
theorem toArcSystem_cost (L : ExtLearningGraph read f V E) (lam : ℝ) (z : X) :
    (L.toArcSystem lam).cost z
      = if f z = true then lam ^ 2 * ∑ e, L.p z e ^ 2 / L.w₁ z e
        else lam⁻¹ ^ 2 * ∑ e, L.w₀ z e := by
  unfold ArcSystem.cost
  simp only [toArcSystem, Finset.univ_unique, Finset.sum_singleton]
  by_cases hz : f z = true
  · simp only [hz, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (L.w₁_nonneg z e hz)]
    ring
  · have hz' : f z = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ite_false, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (L.w₀_nonneg z e hz')]
    ring

/-- **The extended learning graph complexity theorem** (CLM17, Theorem 3.3): if every negative
input has complexity `∑_e w₀ y e ≤ C₀` and every positive input has complexity
`∑_e (p x e)² / w₁ x e ≤ C₁`, then `f` has a dual adversary solution of cost `√(C₀ C₁)` on the
promise. Derived from `ArcSystem.hasDualOn` with `λ = (C₀/C₁)^{1/4}`. -/
theorem hasDualOn [Fintype V] [Fintype σ] (L : ExtLearningGraph read f V E) {C₀ C₁ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (h₀ : ∀ y, f y = false → ∑ e, L.w₀ y e ≤ C₀)
    (h₁ : ∀ x, f x = true → ∑ e, L.p x e ^ 2 / L.w₁ x e ≤ C₁) :
    HasDualOn read f (Real.sqrt (C₀ * C₁)) := by
  set lam := Real.sqrt (Real.sqrt (C₀ / C₁)) with hlam_def
  have hlampos : (0 : ℝ) < lam :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hC₀ hC₁))
  have hlamsq : lam ^ 2 = Real.sqrt (C₀ / C₁) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hkey1 : Real.sqrt (C₀ / C₁) * C₁ = Real.sqrt (C₀ * C₁) := by
    rw [show C₀ * C₁ = C₀ / C₁ * C₁ ^ 2 from by field_simp,
      Real.sqrt_mul (div_nonneg hC₀.le hC₁.le), Real.sqrt_sq hC₁.le]
  have hkey2 : Real.sqrt (C₁ / C₀) * C₀ = Real.sqrt (C₀ * C₁) := by
    rw [show C₀ * C₁ = C₁ / C₀ * C₀ ^ 2 from by field_simp,
      Real.sqrt_mul (div_nonneg hC₁.le hC₀.le), Real.sqrt_sq hC₀.le]
  have hlaminv : lam⁻¹ ^ 2 = Real.sqrt (C₁ / C₀) := by
    rw [inv_pow, hlamsq, ← Real.sqrt_inv, inv_div]
  refine (L.toArcSystem lam).hasDualOn (L.toArcSystem_feasible hlampos.ne') fun z => ?_
  rw [L.toArcSystem_cost lam z]
  by_cases hz : f z = true
  · simp only [hz, ite_true]
    rw [hlamsq, ← hkey1]
    exact mul_le_mul_of_nonneg_left (h₁ z hz) (Real.sqrt_nonneg _)
  · have hz' : f z = false := by simpa using hz
    simp only [hz]
    rw [hlaminv, ← hkey2]
    exact mul_le_mul_of_nonneg_left (h₀ z hz') (Real.sqrt_nonneg _)

end ExtLearningGraph

/-! ## Flows along paths -/

section Paths

variable {V E : Type} [DecidableEq V]

/-- Along a chain of edges `a, e₁, …, eₘ` with `head eₖ = tail eₖ₊₁`, the indicators of leaving
and entering a vertex telescope: out minus in is `[tail a = v] − [head eₘ = v]`. -/
lemma sum_map_tail_sub_head (tail head : E → V) (v : V) :
    ∀ (a : E) (l : List E), (a :: l).IsChain (fun e e' => head e = tail e') →
      ((a :: l).map fun e =>
          (if tail e = v then (1 : ℝ) else 0) - (if head e = v then 1 else 0)).sum
        = (if tail a = v then 1 else 0)
          - (if head ((a :: l).getLast (List.cons_ne_nil a l)) = v then 1 else 0)
  | a, [], _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.getLast_singleton]
    rfl
  | a, b :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.map_cons, List.sum_cons, sum_map_tail_sub_head tail head v b l h.2, h.1,
      List.getLast_cons (List.cons_ne_nil b l)]
    ring

/-- **Out-flow minus in-flow along a path**: for a duplicate-free chain of edges `l`, the number of
edges of `l` leaving `v` minus the number entering it is `[v is where l starts] − [v is where l
ends]`. -/
lemma path_out_sub_in [Fintype E] [DecidableEq E] (tail head : E → V) (v : V) {l : List E}
    (hl : l ≠ []) (hnd : l.Nodup) (hc : l.IsChain fun e e' => head e = tail e') :
    (∑ e ∈ Finset.univ.filter (fun e => tail e = v), (if e ∈ l then (1 : ℝ) else 0))
      - (∑ e ∈ Finset.univ.filter (fun e => head e = v), (if e ∈ l then (1 : ℝ) else 0))
      = (if tail (l.head hl) = v then 1 else 0) - (if head (l.getLast hl) = v then 1 else 0) := by
  have hsum : ∀ P : E → Prop, [DecidablePred P] →
      (∑ e ∈ Finset.univ.filter P, (if e ∈ l then (1 : ℝ) else 0))
        = ∑ e ∈ l.toFinset, (if P e then (1 : ℝ) else 0) := by
    intro P _
    rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ l.toFinset)]
    · refine Finset.sum_congr rfl fun e he => ?_
      simp [List.mem_toFinset.mp he]
    · intro e _ he
      have hel : e ∉ l := fun h => he (List.mem_toFinset.mpr h)
      simp [hel]
  rw [hsum, hsum, ← Finset.sum_sub_distrib, List.sum_toFinset _ hnd]
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  exact sum_map_tail_sub_head tail head v a l' hc

end Paths

namespace ExtLearningGraph

variable {read : X → ι → σ} {f : X → Bool} {V E : Type} [Fintype E] [DecidableEq E]
  [DecidableEq V]

/-- **An extended learning graph with path flows.** Each positive input `x` follows a nonempty,
duplicate-free list of edges `path x`, starting at the root, with `head eₖ = tail eₖ₊₁`, and
ending at a vertex on whose label every negative input differs from `x`; its weight `w₁` is
positive along the path. The flow of `x` is the indicator of its path, and its only sink is the
end of the path. -/
noncomputable def ofPaths (root : V) (tail head : E → V) (label : V → Finset ι) (load : E → ι)
    (label_root : label root = ∅)
    (label_head : ∀ e, label (head e) = insert (load e) (label (tail e)))
    (w₀ w₁ : X → E → ℝ) (w₀_nonneg : ∀ y e, f y = false → 0 ≤ w₀ y e)
    (w₁_nonneg : ∀ x e, f x = true → 0 ≤ w₁ x e)
    (consistent : ∀ x y e, f x = true → f y = false →
      (∀ i ∈ label (tail e), read x i = read y i) → read x (load e) ≠ read y (load e) →
      w₀ y e = w₁ x e)
    (path : X → List E) (path_ne : ∀ x, f x = true → path x ≠ [])
    (path_nodup : ∀ x, f x = true → (path x).Nodup)
    (path_chain : ∀ x, f x = true → (path x).IsChain fun e e' => head e = tail e')
    (path_start : ∀ x, f x = true → ∀ e ∈ (path x).head?, tail e = root)
    (path_w₁ : ∀ x e, f x = true → e ∈ path x → w₁ x e ≠ 0)
    (path_cert : ∀ x y, f x = true → f y = false →
      ∀ e ∈ (path x).getLast?, ∃ i ∈ label (head e), read x i ≠ read y i) :
    ExtLearningGraph read f V E where
  root := root
  tail := tail
  head := head
  label := label
  load := load
  label_root := label_root
  label_head := label_head
  w₀ := w₀
  w₁ := w₁
  p x e := if e ∈ path x then 1 else 0
  sink x v := ∃ e ∈ (path x).getLast?, v = head e
  w₀_nonneg := w₀_nonneg
  w₁_nonneg := w₁_nonneg
  consistent := consistent
  supp x e hx hw := ite_eq_right fun he => path_w₁ x e hx he hw
  source x hx := by
    have hno : ∀ e, head e ≠ root := fun e h => by
      have hl := label_head e
      rw [h, label_root] at hl
      exact Finset.insert_ne_empty _ _ hl.symm
    have h := path_out_sub_in tail head root (path_ne x hx) (path_nodup x hx) (path_chain x hx)
    rw [path_start x hx _ (List.head?_eq_some_head (path_ne x hx) ▸ rfl), ite_eq_left rfl,
      ite_eq_right (hno _),
      Finset.sum_eq_zero (s := Finset.univ.filter (fun e => head e = root))
        (fun e he => absurd (Finset.mem_filter.mp he).2 (hno e)), sub_zero, sub_zero] at h
    exact h
  conserve x hx v hv hs := by
    have h := path_out_sub_in tail head v (path_ne x hx) (path_nodup x hx) (path_chain x hx)
    rw [path_start x hx _ (List.head?_eq_some_head (path_ne x hx) ▸ rfl),
      ite_eq_right (Ne.symm hv),
      ite_eq_right (fun h' => hs ⟨_, List.getLast?_eq_some_getLast (path_ne x hx) ▸ rfl,
        h'.symm⟩), sub_zero, sub_eq_zero] at h
    exact h
  sinkCert x y hx hy v hs := by
    obtain ⟨e, he, rfl⟩ := hs
    exact path_cert x y hx hy e he

omit [Fintype ι] [DecidableEq σ] [Fintype X] in
/-- **The positive complexity of a path** is the sum of `1 / w₁` along it. -/
theorem ofPaths_posComplexity {root : V} {tail head : E → V} {label : V → Finset ι}
    {load : E → ι} {label_root} {label_head} {w₀ w₁ : X → E → ℝ} {w₀_nonneg} {w₁_nonneg}
    {consistent} {path : X → List E} {path_ne} {path_nodup} {path_chain} {path_start} {path_w₁}
    {path_cert} (x : X) :
    ∑ e, (ofPaths (read := read) (f := f) root tail head label load label_root label_head w₀ w₁
        w₀_nonneg w₁_nonneg consistent path path_ne path_nodup path_chain path_start path_w₁
        path_cert).p x e ^ 2
        / (ofPaths (read := read) (f := f) root tail head label load label_root label_head w₀ w₁
          w₀_nonneg w₁_nonneg consistent path path_ne path_nodup path_chain path_start path_w₁
          path_cert).w₁ x e
      = ∑ e, if e ∈ path x then 1 / w₁ x e else 0 := by
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ofPaths]
  split_ifs <;> simp

end ExtLearningGraph

end QuantumQueryComplexity
