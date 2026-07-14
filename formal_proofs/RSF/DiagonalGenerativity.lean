/-
  RSF — The Diagonal as Generator (T7)
  Pinnacle Quantum Group — July 2026

  Cantor's diagonal argument, re-read generatively: the diagonal does not
  reveal a completed uncountable totality — it is a GENERATOR. From any
  ℕ-indexed family it computes a sequence the family missed; iterated at
  finite stages it produces strictly growing, never-repeating, never-final
  populations. This is exactly RSF Axiom 5 (Recursive Infinity), which the
  construction witnesses as a Lean instance for the type ℕ → Bool.
  Reference: RSF README §From Cantor Generatively
-/
import Mathlib
import RSF.Axioms

noncomputable section
open Set

namespace RSF.DiagonalGenerativity

/-! ## 1. The diagonal escapes every enumeration -/

/-- Cantor's diagonal of a family `f : ℕ → (ℕ → Bool)`: flip the `n`-th bit
    of the `n`-th sequence. Read generatively, `diagonal f` is not a citizen
    of some larger completed totality — it is the sequence that the family
    `f` itself instructs us to generate next. Each bit is computed from one
    bit of one row: the generator never consults an infinite whole. -/
def diagonal (f : ℕ → (ℕ → Bool)) : ℕ → Bool := fun n => !(f n n)

/-- **L7.1 (Diagonal escape).** The diagonal differs from every row: it
    disagrees with `f n` at position `n`. This is the entire mathematical
    content of Cantor's argument — one bit of disagreement, at one finite
    position, for each finite index. No completed infinity appears. -/
theorem L7_1_diagonal_escapes (f : ℕ → (ℕ → Bool)) (n : ℕ) :
    diagonal f ≠ f n := by
  intro h
  have hn := congrFun h n
  simp only [diagonal] at hn
  -- hn : !(f n n) = f n n — a Boolean fixed point of negation: impossible.
  cases hb : f n n <;> rw [hb] at hn <;> exact absurd hn (by decide)

/-- **L7.2 (No completed enumeration).** No `ℕ`-indexed family of Boolean
    sequences is surjective. ZFC reads this as "`ℕ → Bool` is uncountable",
    treating the missing sequence as evidence of a strictly larger completed
    infinity. RSF reads the very same theorem as inexhaustibility of
    generation: every ℕ-indexed production stage determines — constructively,
    from its own data — an object it has not yet produced. Nothing "bigger"
    is invoked; only the refusal of the process to close — made explicit as
    a positive existential in `generator_extends` below. -/
theorem L7_2_no_completed_enumeration (f : ℕ → (ℕ → Bool)) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj (diagonal f)
  exact L7_1_diagonal_escapes f n hn.symm

/-- The positive form of L7.2: every enumeration attempt explicitly hands us
    a fresh sequence, computed from the attempt itself. The diagonal is a
    *function of the family* — generation, not transcendence. -/
theorem generator_extends (f : ℕ → (ℕ → Bool)) :
    ∃ g : ℕ → Bool, ∀ n, g ≠ f n :=
  ⟨diagonal f, fun n => L7_1_diagonal_escapes f n⟩

/-! ## 2. The finite-stage generator -/

/-- The diagonal at finite stages: given the finite list `L` of sequences
    generated so far, `freshSeq L` flips the `n`-th bit of the `n`-th entry
    (and is `true` beyond the end of the list). Every value is computed from
    finitely much data — this is the ruler discipline applied to Cantor's
    argument: at each stage, finitely many marks, and a rule for the next. -/
def freshSeq (L : List (ℕ → Bool)) : ℕ → Bool :=
  fun n => if h : n < L.length then !(L.get ⟨n, h⟩ n) else true

/-- **L7.3 (Freshness).** The finite-stage diagonal is genuinely new: it does
    not occur in the list it was generated from. The proof is L7.1 localized
    to a finite stage — the escape argument never needed the infinite table. -/
theorem L7_3_freshSeq_not_mem (L : List (ℕ → Bool)) : freshSeq L ∉ L := by
  intro hmem
  obtain ⟨i, hget⟩ := List.mem_iff_get.mp hmem
  -- Destructure the Fin index BEFORE applying congrFun (avoids Fin-eta).
  obtain ⟨iv, hiv⟩ := i
  -- hget : L.get ⟨iv, hiv⟩ = freshSeq L
  have h := congrFun hget iv
  simp only [freshSeq, dif_pos hiv] at h
  -- h : L.get ⟨iv, hiv⟩ iv = !(L.get ⟨iv, hiv⟩ iv)
  cases hb : L.get ⟨iv, hiv⟩ iv <;> rw [hb] at h <;> exact absurd h (by decide)

/-! ## 3. Iterated generation: strictly growing finite stages -/

/-- The generation process itself: stage `0` is empty, and stage `n + 1`
    extends stage `n` by the fresh sequence that stage `n` determines. At
    every stage the population is FINITE; the depth is unbounded. This is
    Cantor's diagonal running as an engine rather than posing as a limit. -/
def genStages : ℕ → List (ℕ → Bool)
  | 0 => []
  | n + 1 => freshSeq (genStages n) :: genStages n

/-- **L7.4 (Exact count).** Stage `n` contains exactly `n` sequences.
    Generation is quantitative: one new object per step, and the count of
    what exists at depth `n` is a finite number, not an aleph. -/
theorem L7_4_genStages_length (n : ℕ) : (genStages n).length = n := by
  induction n with
  | zero => simp [genStages]
  | succ n ih => simp [genStages, ih]

/-- One refinement step never discards: stage `n` sits inside stage `n + 1`. -/
private lemma genStages_subset_succ (n : ℕ) :
    ∀ x, x ∈ genStages n → x ∈ genStages (n + 1) := by
  intro x hx
  simp only [genStages]
  exact List.mem_cons_of_mem _ hx

/-- Monotonicity along an explicit distance `k` (structural induction on `k`
    keeps the argument in core recursion, with no order-theoretic API). -/
private lemma genStages_mono_add (n k : ℕ) :
    ∀ x, x ∈ genStages n → x ∈ genStages (n + k) := by
  induction k with
  | zero => exact fun _ hx => hx
  | succ k ih => exact fun x hx => genStages_subset_succ (n + k) x (ih x hx)

/-- **L7.5 (Monotonicity).** Generation only accumulates: everything present
    at stage `n` is still present at every later stage `m ≥ n`. Refinement
    extends; it never revokes. -/
theorem L7_5_genStages_mono {n m : ℕ} (h : n ≤ m) :
    ∀ x, x ∈ genStages n → x ∈ genStages m := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  exact genStages_mono_add n k

/-- **L7.6 (No duplication).** The stages never repeat an object: each fresh
    sequence is new relative to everything generated before it (L7.3), so the
    stage lists are duplicate-free and the count of L7.4 is an honest count
    of *distinct* sequences. -/
theorem L7_6_genStages_nodup (n : ℕ) : (genStages n).Nodup := by
  induction n with
  | zero => simp [genStages]
  | succ n ih =>
    simp only [genStages]
    rw [List.nodup_cons]
    exact ⟨L7_3_freshSeq_not_mem _, ih⟩

/-- **L7.7 (Strict growth).** Every stage is strictly extended by the next:
    the fresh sequence belongs to stage `n + 1` but not to stage `n`.
    Generation has no fixed point — there is no depth at which the process
    could honestly declare itself a completed totality. -/
theorem L7_7_strict_growth (n : ℕ) :
    ∃ g ∈ genStages (n + 1), g ∉ genStages n := by
  refine ⟨freshSeq (genStages n), ?_, L7_3_freshSeq_not_mem _⟩
  simp only [genStages]
  exact List.mem_cons_self _ _

/-- **L7.8 (Quantitative growth).** The population count strictly increases
    at every step. Combined with L7.4, the "size" of the process at depth `n`
    is the transparent finite number `n` — cardinality talk is replaced by
    counting along the generation. -/
theorem L7_8_stage_count_grows (n : ℕ) :
    (genStages n).length < (genStages (n + 1)).length := by
  rw [L7_4_genStages_length, L7_4_genStages_length]
  exact Nat.lt_succ_self n

/-! ## 4. The Axiom-5 witness: Recursive Infinity, exhibited -/

/-- The set of sequences generated by depth `n` — the extension OF A STAGE,
    never the extension of a completed run. These are the `Set`-valued
    snapshots that RSF Axiom 5 quantifies over. -/
def stageSet (n : ℕ) : Set (ℕ → Bool) := {f | f ∈ genStages n}

/-- Ordered separation of stages: the fresh sequence of stage `n` lies in
    every deeper stage (L7.5) but not in stage `n` (L7.3), so distinct depths
    have distinct snapshots. -/
theorem stageSet_ne_of_lt {n m : ℕ} (h : n < m) : stageSet n ≠ stageSet m := by
  intro heq
  have hstep : freshSeq (genStages n) ∈ genStages (n + 1) := by
    simp only [genStages]
    exact List.mem_cons_self _ _
  have hm : freshSeq (genStages n) ∈ genStages m :=
    L7_5_genStages_mono (Nat.succ_le_of_lt h) _ hstep
  have hn : freshSeq (genStages n) ∈ genStages n := by
    have hm' : freshSeq (genStages n) ∈ stageSet m := by
      simp only [stageSet, Set.mem_setOf_eq]
      exact hm
    rw [← heq] at hm'
    simpa only [stageSet, Set.mem_setOf_eq] using hm'
  exact L7_3_freshSeq_not_mem _ hn

/-- The stage map is injective: depth is faithfully recorded in the
    snapshots. The generation never stutters. -/
theorem stageSet_injective : Function.Injective stageSet := by
  intro n m hnm
  by_contra hne
  rcases Ne.lt_or_lt hne with h | h
  · exact stageSet_ne_of_lt h hnm
  · exact stageSet_ne_of_lt h hnm.symm

/-- **T7 (The diagonal witnesses Recursive Infinity).** There is a ℕ-indexed
    family of pairwise-distinct generation snapshots of `ℕ → Bool` — exactly
    the `infinite_depth` clause of RSF Axiom 5. The witness is Cantor's own
    diagonal, iterated at finite stages: what ZFC packages as "uncountability
    of the continuum of sequences", RSF unpacks as an explicit generator
    whose depth never bottoms out. The diagonal does not measure a completed
    infinity; it *is* the proof that generation never terminates. -/
theorem T7_diagonal_witnesses_recursive_infinity :
    ∃ gen : ℕ → Set (ℕ → Bool), ∀ n m, n ≠ m → gen n ≠ gen m :=
  ⟨stageSet, fun _ _ hnm heq => hnm (stageSet_injective heq)⟩

/-- The type of Boolean sequences carries Recursive Infinity (RSF Axiom 5),
    with Cantor's diagonal as the generating engine. In RSF this instance is
    the *conclusion* of the diagonal argument — not "there exist more reals
    than naturals", but "recursive depth is inexhaustible here". -/
instance : RSF.Axioms.RecursiveInfinity (ℕ → Bool) :=
  ⟨T7_diagonal_witnesses_recursive_infinity⟩

/-! ## 5. The power-collection diagonal (classical comparison) -/

/-- For any assignment `f : α → Set α`, the diagonal collection
    `{x | x ∉ f x}` differs from every value of `f`. In ZFC this observation
    launches the aleph tower: "the powerset is strictly bigger", iterated
    into a transfinite hierarchy of completed sizes. In RSF the diagonal
    collection is simply the NEXT GENERATED structure: Fractal Projection
    (Axiom 4) produces it from `f`, and Recursive Infinity (Axiom 5) is the
    observation that this production never halts. Generation implies no
    hierarchy of completed infinities — only that no stage is the last. -/
theorem T7_power_generative {α : Type*} (f : α → Set α) :
    ∀ a, f a ≠ {x | x ∉ f x} := by
  intro a h
  by_cases ha : a ∈ f a
  · have ha' : a ∈ {x | x ∉ f x} := by rw [← h]; exact ha
    simp only [Set.mem_setOf_eq] at ha'
    exact ha' ha
  · have ha' : a ∈ {x | x ∉ f x} := by simp only [Set.mem_setOf_eq]; exact ha
    rw [← h] at ha'
    exact ha ha'

/-- No map `f : α → Set α` is surjective (Cantor's theorem, power form).
    Same mathematics, generative reading: every attempt to collect "all"
    subcollections of `α` into an `α`-indexed table hands us — by an explicit
    formula — a collection the table lacks. The table was a stage, and the
    diagonal is its successor. -/
theorem T7_no_power_surjection {α : Type*} (f : α → Set α) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj {x | x ∉ f x}
  exact T7_power_generative f a ha

end RSF.DiagonalGenerativity
