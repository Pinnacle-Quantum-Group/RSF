/-
  RSF — Generative Ruler (T6)
  Pinnacle Quantum Group — July 2026

  The continuum between two marks a < b on a ruler, as a generative refinement
  process: at every stage finitely many marks (L6.1), confined to [a, b]
  (L6.2), each stage extending the last (L6.3), every finite-precision
  measurement served by a finite stage (L6.4), yet no stage ever complete
  (T6). The full record of generation is countable and dense, and every point
  of [a, b] is a limit of the process. Cantor's phenomena survive; what
  dissolves is the completed uncountable totality as object of measurement.
  Reference: RSF README §From Cantor Generatively
-/
import Mathlib

noncomputable section
open Set Filter Topology

-- `Finset.image` over ℝ needs `DecidableEq ℝ`; make every Prop decidable,
-- local-only (corpus pattern from CardinalityTranscendence.lean).
attribute [local instance] Classical.propDecidable

namespace RSF.GenerativeRuler

/-! ## 1. The generative ruler -/

/-- The `k`-th mark at refinement depth `n` between the anchors `a` and `b`:
    `a + k·(b−a)/2ⁿ`. A mark is not plucked from a completed continuum — it is
    *produced* at depth `n` by the generator. -/
def mark (a b : ℝ) (n k : ℕ) : ℝ := a + k * ((b - a) / 2 ^ n)

/-- Stage `n` of the generative ruler: the (finite!) collection of marks of
    index `0, …, 2ⁿ` at depth `n` — exactly `2ⁿ + 1` of them once `a < b`
    (`L6_1_stage_card`). This is everything the ruler *is* at generation
    depth `n` — a `Finset`, never a completed infinity. -/
def rulerStage (a b : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ n + 1)).image (mark a b n)

/-- The complete generative record: the union over all depths of all marks
    ever produced. The union runs over the *process index* `n : ℕ`, never over
    a completed uncountable set — indeed it is countable (`T6_marks_countable`). -/
def rulerMarks (a b : ℝ) : Set ℝ :=
  ⋃ n, (rulerStage a b n : Set ℝ)

/-- The stage-`n` reading of a point `x`: for `a < b` and `x ∈ [a, b]`, the
    greatest depth-`n` mark not exceeding `x` (index `⌊(x−a)/δₙ⌋₊` with
    `δₙ = (b−a)/2ⁿ`). This is what a finite-precision measurement at depth
    `n` actually returns. -/
def approxMark (a b x : ℝ) (n : ℕ) : ℝ :=
  mark a b n ⌊(x - a) / ((b - a) / 2 ^ n)⌋₊

/-! ## 2. Arithmetic helpers -/

private lemma two_pow_ne_zero (n : ℕ) : ((2 : ℝ) ^ n) ≠ 0 := by positivity

/-- Walking `2ⁿ` steps of width `(b−a)/2ⁿ` covers exactly `b − a`. -/
private lemma last_step (a b : ℝ) (n : ℕ) :
    (2 : ℝ) ^ n * ((b - a) / 2 ^ n) = b - a := by
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := two_pow_ne_zero n
  rw [mul_comm, div_mul_eq_mul_div, mul_div_assoc, div_self h2, mul_one]

/-- Two steps at depth `n + 1` equal one step at depth `n`. -/
private lemma half_step (c : ℝ) (n : ℕ) :
    (2 : ℝ) * (c / 2 ^ (n + 1)) = c / 2 ^ n := by
  have h1 : ((2 : ℝ) ^ (n + 1)) ≠ 0 := two_pow_ne_zero (n + 1)
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := two_pow_ne_zero n
  field_simp
  ring

/-- The step width, rewritten in geometric form `c·(1/2)ⁿ`. -/
private lemma delta_eq (c : ℝ) (n : ℕ) :
    c / 2 ^ n = c * (1 / 2 : ℝ) ^ n := by
  rw [div_pow, one_pow, mul_one_div]

/-- Floor bracketing on a `δ`-scaled axis: `⌊t/δ⌋₊·δ ≤ t < ⌊t/δ⌋₊·δ + δ`. -/
private lemma floor_scaled_bounds {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    (⌊t / δ⌋₊ : ℝ) * δ ≤ t ∧ t < (⌊t / δ⌋₊ : ℝ) * δ + δ := by
  have h1 : (⌊t / δ⌋₊ : ℝ) ≤ t / δ := Nat.floor_le (div_nonneg ht hδ.le)
  have h2 : t / δ < (⌊t / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t / δ)
  constructor
  · exact (le_div_iff hδ).mp h1
  · have h3 : t < ((⌊t / δ⌋₊ : ℝ) + 1) * δ := (div_lt_iff hδ).mp h2
    have h4 : ((⌊t / δ⌋₊ : ℝ) + 1) * δ = (⌊t / δ⌋₊ : ℝ) * δ + δ := by ring
    linarith

/-! ## 3. Endpoints persist through every generation -/

/-- The left anchor is the `0`-th mark at every depth. -/
theorem mark_zero (a b : ℝ) (n : ℕ) : mark a b n 0 = a := by
  simp [mark]

/-- The right anchor is the last (`2ⁿ`-th) mark at every depth. -/
theorem mark_last (a b : ℝ) (n : ℕ) : mark a b n (2 ^ n) = b := by
  unfold mark
  push_cast
  rw [last_step]
  ring

/-- Every index `k ≤ 2ⁿ` produces a mark belonging to stage `n`. -/
theorem mark_mem_stage (a b : ℝ) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    mark a b n k ∈ rulerStage a b n := by
  unfold rulerStage
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk), rfl⟩

/-- The anchor `a` is present at every stage: generation never forgets its
    origin. -/
theorem endpoint_left_mem (a b : ℝ) (n : ℕ) : a ∈ rulerStage a b n := by
  have h := mark_mem_stage a b n 0 (Nat.zero_le _)
  rwa [mark_zero] at h

/-- The anchor `b` is present at every stage. -/
theorem endpoint_right_mem (a b : ℝ) (n : ℕ) : b ∈ rulerStage a b n := by
  have h := mark_mem_stage a b n (2 ^ n) (le_refl _)
  rwa [mark_last] at h

/-- A mark, once generated at any depth, belongs to the generative record
    forever. -/
theorem stage_subset_marks (a b : ℝ) (n : ℕ) {m : ℝ}
    (hm : m ∈ rulerStage a b n) : m ∈ rulerMarks a b := by
  unfold rulerMarks
  exact Set.mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr hm⟩

/-! ## 4. L6.1 — Every stage is finite, quantitatively -/

/-- Distinct indices give distinct marks (this is where `a < b` matters: on a
    degenerate ruler all marks coincide). -/
theorem mark_injective (a b : ℝ) (hab : a < b) (n : ℕ) :
    Function.Injective (mark a b n) := by
  intro k₁ k₂ h
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hδ : (0 : ℝ) < (b - a) / 2 ^ n := div_pos (by linarith) hpow
  unfold mark at h
  have h' : (k₁ : ℝ) * ((b - a) / 2 ^ n) = (k₂ : ℝ) * ((b - a) / 2 ^ n) := by
    linarith
  have hk : (k₁ : ℝ) = (k₂ : ℝ) := mul_right_cancel₀ hδ.ne' h'
  exact_mod_cast hk

/-- **L6.1 (Stage finiteness, exactly counted).** Stage `n` holds precisely
    `2ⁿ + 1` marks. Refinement multiplies the count but every stage remains a
    finite structure: the generative ruler never *contains* an infinity, it
    only ever *produces more*. -/
theorem L6_1_stage_card (a b : ℝ) (hab : a < b) (n : ℕ) :
    (rulerStage a b n).card = 2 ^ n + 1 := by
  unfold rulerStage
  rw [Finset.card_image_of_injective _ (mark_injective a b hab n),
    Finset.card_range]

/-! ## 5. L6.2 — Generation is confined between the anchors -/

/-- **L6.2 (Confinement).** Every mark of every stage lies in `[a, b]`: the
    generator refines the interior of the measurement span and never escapes
    it. -/
theorem L6_2_stage_subset_Icc (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    ∀ x ∈ rulerStage a b n, x ∈ Set.Icc a b := by
  intro x hx
  unfold rulerStage at hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hkR : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hδ : (0 : ℝ) ≤ (b - a) / 2 ^ n := div_nonneg (by linarith) hpow.le
  have h1 : (0 : ℝ) ≤ (k : ℝ) * ((b - a) / 2 ^ n) :=
    mul_nonneg (Nat.cast_nonneg k) hδ
  have h2 : (k : ℝ) * ((b - a) / 2 ^ n) ≤ (2 : ℝ) ^ n * ((b - a) / 2 ^ n) :=
    mul_le_mul_of_nonneg_right hkR hδ
  have h3 := last_step a b n
  rw [Set.mem_Icc]
  unfold mark
  constructor
  · linarith
  · linarith

/-! ## 6. L6.3 — Refinement extends, never discards -/

/-- **L6.3 (Nesting).** Every stage is contained in the next: the mark of
    index `k` at depth `n` reappears as the mark of index `2k` at depth
    `n + 1`. Generation is cumulative — refinement adds structure and revokes
    nothing, so the process has a coherent limit to speak about at all. -/
theorem L6_3_stage_nested (a b : ℝ) (n : ℕ) :
    rulerStage a b n ⊆ rulerStage a b (n + 1) := by
  intro x hx
  unfold rulerStage at hx ⊢
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  refine Finset.mem_image.mpr ⟨2 * k, ?_, ?_⟩
  · rw [Finset.mem_range]
    have h2 : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  · unfold mark
    push_cast
    rw [mul_comm (2 : ℝ) (k : ℝ), mul_assoc, half_step (b - a) n]

/-! ## 7. L6.4 — A finite stage suffices for every measurement -/

/-- The stage-`n` reading of `x` is a genuine stage-`n` mark, sits at or
    below `x`, and misses `x` by strictly less than one step width. This is
    the workhorse behind resolution, density, and convergence. -/
private lemma approxMark_bounds (a b : ℝ) (hab : a < b) (n : ℕ) {x : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) :
    approxMark a b x n ∈ rulerStage a b n ∧
      0 ≤ x - approxMark a b x n ∧
      x - approxMark a b x n < (b - a) / 2 ^ n := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hδ : (0 : ℝ) < (b - a) / 2 ^ n := div_pos (by linarith) hpow
  obtain ⟨hlow, hup⟩ := floor_scaled_bounds (by linarith : (0 : ℝ) ≤ x - a) hδ
  have hlast := last_step a b n
  have hkR : ((⌊(x - a) / ((b - a) / 2 ^ n)⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    refine le_of_mul_le_mul_right ?_ hδ
    linarith
  have hk : ⌊(x - a) / ((b - a) / 2 ^ n)⌋₊ ≤ 2 ^ n := by exact_mod_cast hkR
  refine ⟨?_, ?_, ?_⟩
  · unfold approxMark
    exact mark_mem_stage a b n _ hk
  · unfold approxMark mark
    linarith
  · unfold approxMark mark
    linarith

/-- **L6.4 (Finite resolution).** For every tolerance `ε > 0` a single finite
    stage measures *every* point of `[a, b]` to within `ε`. No completed
    uncountable point-set is ever consulted: a finite depth of generation
    serves every finite-precision measurement — which is all a measurement
    can ever be. -/
theorem L6_4_resolution (a b : ℝ) (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ x ∈ Set.Icc a b, ∃ m ∈ rulerStage a b n, |x - m| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hδε : (b - a) / 2 ^ N < ε := by
    have h1 : ((N : ℕ) : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow N
    have h2 : b - a < (N : ℝ) * ε := (div_lt_iff hε).mp hN
    have h3 : (N : ℝ) * ε ≤ (2 : ℝ) ^ N * ε :=
      mul_le_mul_of_nonneg_right h1.le hε.le
    rw [div_lt_iff hpow, mul_comm ε ((2 : ℝ) ^ N)]
    linarith
  refine ⟨N, fun x hx => ?_⟩
  rw [Set.mem_Icc] at hx
  obtain ⟨hmem, h0, hlt⟩ := approxMark_bounds a b hab N hx.1 hx.2
  refine ⟨approxMark a b x N, hmem, ?_⟩
  rw [abs_of_nonneg h0]
  linarith

/-! ## 8. T6 — Inexhaustible, countable, dense, and complete-in-the-limit -/

/-- **T6 (Never complete).** No stage exhausts the interval: at every depth
    there remains a point of `[a, b]` that is not yet a mark. Read
    set-theoretically this is "a finite set is not an infinite one"; read
    generatively it is the heart of the matter — refinement can always
    continue (RSF Axiom 5, Recursive Infinity). The "continuum" is not a
    completed totality any stage could equal; it is the inexhaustibility of
    the generation itself. -/
theorem T6_never_complete (a b : ℝ) (hab : a < b) (n : ℕ) :
    ∃ x ∈ Set.Icc a b, x ∉ rulerStage a b n := by
  by_contra h
  push_neg at h
  have hsub : Set.Icc a b ⊆ (↑(rulerStage a b n) : Set ℝ) := fun x hx =>
    Finset.mem_coe.mpr (h x hx)
  have hfin : (Set.Icc a b).Finite :=
    Set.Finite.subset (Finset.finite_toSet _) hsub
  exact (Set.Icc_infinite hab) hfin

/-- **T6 (Countability of the record).** The *entire* generative record —
    every mark ever produced, at any depth — is a countable set. The
    uncountable continuum is never needed as a completed object: a process
    whose total output is countable already supports all measurement (L6.4)
    and all approximation (below). -/
theorem T6_marks_countable (a b : ℝ) : (rulerMarks a b).Countable := by
  unfold rulerMarks
  exact Set.countable_iUnion fun n => Finset.countable_toSet _

/-- **T6 (Density of the record).** Every point of `[a, b]` is a closure
    point of the generative record: the marks come arbitrarily close to
    everything the interval holds. Closeness to every point — not
    containment of every point — is what a ruler ever delivers. -/
theorem T6_marks_dense (a b : ℝ) (hab : a < b) :
    ∀ x ∈ Set.Icc a b, x ∈ closure (rulerMarks a b) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := L6_4_resolution a b hab hε
  obtain ⟨m, hm, hxm⟩ := hn x hx
  exact ⟨m, stage_subset_marks a b n hm, by rw [Real.dist_eq]; exact hxm⟩

/-- **T6 (Generative approximation).** Every point `x ∈ [a, b]` is the limit
    of a sequence of marks, one from each stage. Points of the continuum are
    not pre-existing members of a completed set that the ruler discovers;
    they are *destinations of generation* — each fully determined by, and
    recovered from, the refinement process that converges to it. -/
theorem T6_generative_approximation (a b : ℝ) (hab : a < b) (x : ℝ)
    (hx : x ∈ Set.Icc a b) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ rulerStage a b n) ∧ Tendsto s atTop (nhds x) := by
  rw [Set.mem_Icc] at hx
  refine ⟨approxMark a b x,
    fun n => (approxMark_bounds a b hab n hx.1 hx.2).1, ?_⟩
  have hlow : Tendsto (fun n : ℕ => x - (b - a) * (1 / 2 : ℝ) ^ n) atTop
      (nhds x) := by
    have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := Filter.Tendsto.const_sub x (hpow.const_mul (b - a))
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · -- eventually the lower envelope sits below the stage readings
    apply Filter.eventually_of_forall
    intro n
    show x - (b - a) * (1 / 2 : ℝ) ^ n ≤ approxMark a b x n
    have h := (approxMark_bounds a b hab n hx.1 hx.2).2.2
    have hδeq := delta_eq (b - a) n
    linarith
  · -- the stage readings never overshoot x
    apply Filter.eventually_of_forall
    intro n
    show approxMark a b x n ≤ x
    have h := (approxMark_bounds a b hab n hx.1 hx.2).2.1
    linarith

/-- **T6 (Ruler Generativity, summary).** Every stage is exactly finite, the
    whole record of generation is countable, and no stage is ever complete.
    What Cantor read as a completed uncountable totality appears here as an
    inexhaustible finite-at-every-stage refinement process — sufficient for
    every measurement, complete for none. -/
theorem T6_ruler_generativity (a b : ℝ) (hab : a < b) :
    (∀ n, (rulerStage a b n).card = 2 ^ n + 1) ∧
      (rulerMarks a b).Countable ∧
      (∀ n, ∃ x ∈ Set.Icc a b, x ∉ rulerStage a b n) :=
  ⟨fun n => L6_1_stage_card a b hab n, T6_marks_countable a b,
    fun n => T6_never_complete a b hab n⟩

end RSF.GenerativeRuler
