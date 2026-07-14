/-
  RSF — Fractal Genesis: Cantor's Set, Generated (T8)
  Pinnacle Quantum Group — July 2026

  Cantor's own middle-thirds construction, re-read generatively: each stage is
  a finite refinement of the previous stage — never a completed totality. The
  interval COUNT explodes (2^n → ∞) while the retained DENSITY vanishes
  ((2/3)^n → 0): "how many" and "how much" come apart at the very object
  Cantor built. This grounds RSF's replacement of cardinality by fractal
  density (Axiom 9, RSSN bridge).
  Reference: RSF README §From Cantor Generatively
-/
import Mathlib

noncomputable section
open Set Filter Topology

-- Make every Prop decidable in this file so `Finset.image` / `Finset.union`
-- over `ℝ × ℝ` elaborate without explicit DecidableEq witnesses. Local-only.
attribute [local instance] Classical.propDecidable

namespace RSF.FractalGenesis

/-! ## 1. The Generated Stages -/

/-- Stage `n` of Cantor's middle-thirds construction, read as a *generator*:
    stage `n + 1` is produced from stage `n` by the two contractions
    `x ↦ x / 3` and `x ↦ (x + 2) / 3`. At no point does the construction
    invoke a completed infinite totality — each stage is generated from the
    last by finitely describable rules. -/
def cantorStage : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 => (fun x => x / 3) '' cantorStage n ∪ (fun x => (x + 2) / 3) '' cantorStage n

/-- Every generated stage stays inside the original ruler segment `[0, 1]`:
    generation refines, it never escapes the ambient interval. -/
theorem L8_1_stage_subset_unit (n : ℕ) : cantorStage n ⊆ Set.Icc 0 1 := by
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x hx
    have hx' : x ∈ (fun y => y / 3) '' cantorStage n ∪
        (fun y => (y + 2) / 3) '' cantorStage n := hx
    rcases hx' with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp (ih hy)
      show y / 3 ∈ Set.Icc (0 : ℝ) 1
      rw [Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp (ih hy)
      show (y + 2) / 3 ∈ Set.Icc (0 : ℝ) 1
      rw [Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩

/-- Each refinement is a *sub*-structure of the stage it refines: the
    generative process narrows, stage by stage, without ever needing the
    "final" set to exist. -/
theorem L8_2_stage_antitone (n : ℕ) : cantorStage (n + 1) ⊆ cantorStage n := by
  induction n with
  | zero =>
    show cantorStage 1 ⊆ Set.Icc (0 : ℝ) 1
    exact L8_1_stage_subset_unit 1
  | succ n ih =>
    show (fun x => x / 3) '' cantorStage (n + 1) ∪
          (fun x => (x + 2) / 3) '' cantorStage (n + 1) ⊆
        (fun x => x / 3) '' cantorStage n ∪ (fun x => (x + 2) / 3) '' cantorStage n
    exact Set.union_subset_union (Set.image_subset _ ih) (Set.image_subset _ ih)

/-! ## 2. Persistent Points: the Residue at Every Depth -/

/-- `0` survives every generation step (it is the fixed point of the left
    contraction). Persistence is witnessed stage by stage — no appeal to a
    completed intersection is needed to know that `0` is never discarded. -/
theorem L8_3_zero_mem (n : ℕ) : (0 : ℝ) ∈ cantorStage n := by
  induction n with
  | zero =>
    show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    exact Set.mem_Icc.mpr ⟨le_refl 0, by norm_num⟩
  | succ n ih =>
    show (0 : ℝ) ∈ (fun x => x / 3) '' cantorStage n ∪
        (fun x => (x + 2) / 3) '' cantorStage n
    exact Set.mem_union_left _ ⟨0, ih, by norm_num⟩

/-- `1` survives every generation step (fixed point of the right
    contraction). -/
theorem L8_4_one_mem (n : ℕ) : (1 : ℝ) ∈ cantorStage n := by
  induction n with
  | zero =>
    show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    exact Set.mem_Icc.mpr ⟨by norm_num, le_refl 1⟩
  | succ n ih =>
    show (1 : ℝ) ∈ (fun x => x / 3) '' cantorStage n ∪
        (fun x => (x + 2) / 3) '' cantorStage n
    exact Set.mem_union_right _ ⟨1, ih, by norm_num⟩

/-! ## 3. The Limit Residue -/

/-- The set of points persisting at *every* generative depth. In ZFC this is
    "the Cantor set", a completed object; in RSF it is simply the record of
    what generation never discards — each membership fact below is certified
    at every finite stage, which is all the `⋂` quantifier ever asks for. -/
def cantorLimit : Set ℝ := ⋂ n, cantorStage n

/-- The generative residue is nonempty: `0` persists at every depth. The
    residue *exists* without the process ever being "collected" into a
    finished totality. -/
theorem T8_limit_nonempty : cantorLimit.Nonempty :=
  ⟨0, Set.mem_iInter.mpr L8_3_zero_mem⟩

/-- `1` also persists at every depth. -/
theorem L8_9_one_mem_limit : (1 : ℝ) ∈ cantorLimit :=
  Set.mem_iInter.mpr L8_4_one_mem

/-- `1/3` persists at every depth: it is the left contraction's image of the
    persistent point `1`. Persistence propagates through the generator —
    given the already-established persistence of `1` (L8_4), no further
    induction is required, only one application of the generating rule. -/
theorem L8_10_third_mem_limit : (1 / 3 : ℝ) ∈ cantorLimit := by
  show (1 / 3 : ℝ) ∈ ⋂ n, cantorStage n
  refine Set.mem_iInter.mpr fun n => ?_
  cases n with
  | zero =>
    show (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    rw [Set.mem_Icc]
    constructor <;> norm_num
  | succ n =>
    show (1 / 3 : ℝ) ∈ (fun x => x / 3) '' cantorStage n ∪
        (fun x => (x + 2) / 3) '' cantorStage n
    exact Set.mem_union_left _ ⟨1, L8_4_one_mem n, by norm_num⟩

/-! ## 4. Interval Bookkeeping: the Honest Density Computation -/

/-- The endpoint pairs of the closed intervals making up stage `n`:
    stage `0` is the single interval `(0, 1)`; each step sends an interval
    `(a, b)` to its two generated children `(a/3, b/3)` and
    `((a+2)/3, (b+2)/3)`. Finite data at every stage — the bookkeeping a
    ruler-maker could actually carry out. (That `cantorStage n` is the union
    of these closed intervals is the standard correspondence; it is not
    needed for, and not formalized in, the density computation below, which
    is stated directly about this bookkeeping.) -/
def stageIntervals : ℕ → Finset (ℝ × ℝ)
  | 0 => {((0 : ℝ), (1 : ℝ))}
  | n + 1 =>
      (stageIntervals n).image (fun p => (p.1 / 3, p.2 / 3)) ∪
      (stageIntervals n).image (fun p => ((p.1 + 2) / 3, (p.2 + 2) / 3))

/-- Every recorded interval is well-formed and inside the unit segment:
    `0 ≤ a ≤ b ≤ 1` for each endpoint pair `(a, b)`. -/
theorem L8_5_endpoints_invariant (n : ℕ) :
    ∀ p ∈ stageIntervals n, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := by
  induction n with
  | zero =>
    intro p hp
    have hp' : p ∈ ({((0 : ℝ), (1 : ℝ))} : Finset (ℝ × ℝ)) := hp
    rw [Finset.mem_singleton] at hp'
    subst hp'
    norm_num
  | succ n ih =>
    intro p hp
    -- Unfold via the definition's own equation lemmas: a standalone type
    -- ascription of the unfolded form leaves the second lambda's projections
    -- as unresolved metavariables (CI run 29318292386).
    simp only [stageIntervals] at hp
    rw [Finset.mem_union] at hp
    rcases hp with hL | hR
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hL
      obtain ⟨hq0, hq12, hq21⟩ := ih q hq
      have h1 : q.1 / 3 = p.1 := congrArg Prod.fst hqe
      have h2 : q.2 / 3 = p.2 := congrArg Prod.snd hqe
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hR
      obtain ⟨hq0, hq12, hq21⟩ := ih q hq
      have h1 : (q.1 + 2) / 3 = p.1 := congrArg Prod.fst hqe
      have h2 : (q.2 + 2) / 3 = p.2 := congrArg Prod.snd hqe
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Every interval of stage `n` has width exactly `(1/3)^n`: the generator
    shrinks uniformly — refinement depth alone fixes the resolution. -/
theorem L8_6_width (n : ℕ) :
    ∀ p ∈ stageIntervals n, p.2 - p.1 = (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero =>
    intro p hp
    have hp' : p ∈ ({((0 : ℝ), (1 : ℝ))} : Finset (ℝ × ℝ)) := hp
    rw [Finset.mem_singleton] at hp'
    subst hp'
    norm_num
  | succ n ih =>
    intro p hp
    show p.2 - p.1 = (1 / 3 : ℝ) ^ (n + 1)
    -- Same equation-lemma unfolding as L8_5 (avoids the metavariable-laden
    -- type ascription that failed in CI run 29318292386).
    simp only [stageIntervals] at hp
    rw [Finset.mem_union] at hp
    rcases hp with hL | hR
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hL
      have hw := ih q hq
      have h1 : q.1 / 3 = p.1 := congrArg Prod.fst hqe
      have h2 : q.2 / 3 = p.2 := congrArg Prod.snd hqe
      -- pinned (v4.5.0) pow_succ is `a ^ (n+1) = a * a ^ n`; `ring` below
      -- absorbs the orientation, so do not "fix" this to `a ^ n * a`.
      rw [pow_succ, ← hw, ← h1, ← h2]
      ring
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hR
      have hw := ih q hq
      have h1 : (q.1 + 2) / 3 = p.1 := congrArg Prod.fst hqe
      have h2 : (q.2 + 2) / 3 = p.2 := congrArg Prod.snd hqe
      rw [pow_succ, ← hw, ← h1, ← h2]
      ring

/-- Left generated children lie in `[0, 1/3]`-land, right children in
    `[2/3, 1]`-land, so the two images never overlap. -/
private lemma images_disjoint (n : ℕ) :
    Disjoint ((stageIntervals n).image (fun p => (p.1 / 3, p.2 / 3)))
      ((stageIntervals n).image (fun p => ((p.1 + 2) / 3, (p.2 + 2) / 3))) := by
  rw [Finset.disjoint_left]
  intro x hxL hxR
  obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hxL
  obtain ⟨r, hr, hre⟩ := Finset.mem_image.mp hxR
  obtain ⟨-, hq12, hq21⟩ := L8_5_endpoints_invariant n q hq
  obtain ⟨hr0, -, -⟩ := L8_5_endpoints_invariant n r hr
  have hqx : q.1 / 3 = x.1 := congrArg Prod.fst hqe
  have hrx : (r.1 + 2) / 3 = x.1 := congrArg Prod.fst hre
  -- Left form: x.1 = q.1/3 ≤ 1/3.  Right form: x.1 = (r.1+2)/3 ≥ 2/3.
  linarith

/-- The left contraction on endpoint pairs is injective. -/
private lemma leftMap_injective :
    Function.Injective (fun p : ℝ × ℝ => (p.1 / 3, p.2 / 3)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : (a / 3, b / 3) = (c / 3, d / 3) := h
  rw [Prod.mk.injEq] at h'
  have ha : a = c := by linarith [h'.1]
  have hb : b = d := by linarith [h'.2]
  rw [ha, hb]

/-- The right contraction on endpoint pairs is injective. -/
private lemma rightMap_injective :
    Function.Injective (fun p : ℝ × ℝ => ((p.1 + 2) / 3, (p.2 + 2) / 3)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : ((a + 2) / 3, (b + 2) / 3) = ((c + 2) / 3, (d + 2) / 3) := h
  rw [Prod.mk.injEq] at h'
  have ha : a = c := by linarith [h'.1]
  have hb : b = d := by linarith [h'.2]
  rw [ha, hb]

-- Name-safe disjoint-union cardinality, derived from era-stable lemmas.
-- (`Finset.card_disjoint_union` exists at v4.5.0 but this derivation avoids
-- depending on the era-fragile name.)
private lemma card_union_of_disj {s t : Finset (ℝ × ℝ)} (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card := by
  have hcount := Finset.card_union_add_card_inter s t
  rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty] at hcount
  omega

/-- Stage `n` consists of exactly `2 ^ n` intervals: the generative count is
    finite at every stage and doubles with each refinement. This is Cantor's
    "explosion" stated honestly — as a growth law of a process, not as the
    size of a completed set. -/
theorem L8_7_card (n : ℕ) : (stageIntervals n).card = 2 ^ n := by
  induction n with
  | zero =>
    show ({((0 : ℝ), (1 : ℝ))} : Finset (ℝ × ℝ)).card = 2 ^ 0
    rw [Finset.card_singleton, pow_zero]
  | succ n ih =>
    show ((stageIntervals n).image (fun p => (p.1 / 3, p.2 / 3)) ∪
        (stageIntervals n).image (fun p => ((p.1 + 2) / 3, (p.2 + 2) / 3))).card
      = 2 ^ (n + 1)
    rw [card_union_of_disj (images_disjoint n),
        Finset.card_image_of_injective _ leftMap_injective,
        Finset.card_image_of_injective _ rightMap_injective, ih, pow_succ]
    ring

/-! ## 5. T8 — Count Explodes, Density Vanishes -/

/-- Total length retained at stage `n`: number of intervals times the common
    width `(1/3)^n`. This is the fractal-density bookkeeping of Axiom 9 —
    "how much" of the ruler segment the generation keeps. -/
def stageDensity (n : ℕ) : ℝ := ((stageIntervals n).card : ℝ) * (1 / 3 : ℝ) ^ n

/-- Closed form: the retained density at stage `n` is `(2/3)^n`. -/
theorem L8_8_density_eq (n : ℕ) : stageDensity n = (2 / 3 : ℝ) ^ n := by
  unfold stageDensity
  rw [L8_7_card]
  have h23 : (2 / 3 : ℝ) = 2 * (1 / 3) := by norm_num
  rw [h23, mul_pow]
  norm_cast

/-- The retained density vanishes: `(2/3)^n → 0`. Measured by "how much"
    (Axiom 9's density), Cantor's generation produces an ever-thinner
    structure. -/
theorem T8_density_vanishes : Tendsto stageDensity atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ) / 3) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact hpow.congr fun n => (L8_8_density_eq n).symm

/-- The interval count explodes: `2^n → ∞`. Measured by "how many", the same
    generation is inexhaustible — but at every stage the count is a *finite
    number*, never a transfinite cardinal. -/
theorem T8_count_explodes :
    Tendsto (fun n => (((stageIntervals n).card : ℕ) : ℝ)) atTop atTop := by
  have hle : ∀ n : ℕ, (n : ℝ) ≤ (((stageIntervals n).card : ℕ) : ℝ) := by
    intro n
    rw [L8_7_card]
    exact_mod_cast (Nat.lt_two_pow n).le
  exact tendsto_atTop_mono hle tendsto_nat_cast_atTop_atTop

/-- **T8 (Fractal Genesis).** At Cantor's own middle-thirds construction,
    "how many" and "how much" come apart: the interval count tends to
    infinity while the retained density tends to zero. In ZFC this ends in a
    completed uncountable set of measure zero, forcing the aleph tower to
    carry the whole explanatory weight. In RSF the same computation reads
    generatively: the count is a finite, ever-growing record of an
    inexhaustible process (Axiom 5), and the *measure of structure* is the
    convergent density (Axiom 9). Cardinality dissolves into a generative
    count that never needs completion; density is what remains measurable. -/
theorem T8_cardinality_density_divergence :
    Tendsto (fun n => (((stageIntervals n).card : ℕ) : ℝ)) atTop atTop ∧
    Tendsto stageDensity atTop (nhds 0) :=
  ⟨T8_count_explodes, T8_density_vanishes⟩

end RSF.FractalGenesis
