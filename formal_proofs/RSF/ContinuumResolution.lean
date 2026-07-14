/-
  RSF — Continuum Resolution Lemmas (T2)
  Pinnacle Quantum Group — April 2026

  L4.1: Density spectrum is dense — ℚ ∩ (0,1] is dense in the unit interval.
  Realization: EVERY x ∈ [0,1] is genuinely attained as the limit of the
        counting ratios `naturalDensity S n = |S ∩ [0,n)| / n` for an
        explicit set S ⊆ ℕ — the Beatty jump set {n | ⌊(n+1)x⌋ ≠ ⌊nx⌋}
        (`density_realized`).
  L4.2 / T2: No-gap theorem for REALIZED densities — between any two
        densities d₁ < d₂ in (0,1] there is a third value that is itself
        realized as a natural-density limit. (Earlier revisions stated T2
        as a bare midpoint fact about ℝ; the statements below carry the
        realization content. The reading "the Continuum Hypothesis becomes
        irrelevant in RSF" is interpretive — what is formally proved is
        realization + no-gap, not a set-theoretic independence result.)
  Reference: LEMMA_DERIVATIONS.md RSF T2
-/
import Mathlib
import RSF.CardinalityTranscendence

noncomputable section
open Set Filter Topology
open RSF.CardinalityTranscendence (naturalDensity)

-- Make every Prop decidable in this file so `Finset.filter` over arbitrary
-- predicates (e.g. `(· ∈ jumpSet x)`) elaborates without explicit
-- DecidablePred witnesses. Local-only (same device as in
-- `CardinalityTranscendence.lean`, where `naturalDensity` lives).
attribute [local instance] Classical.propDecidable

namespace RSF.ContinuumResolution

/-! ## L4.1 — Density Spectrum Dense

    DEFINITION ALIGNED (was a specification mismatch): the spectrum was
    previously `{1/n : n ≥ 1} = {1, 1/2, 1/3, …}`, which accumulates only
    at 0 and is **not dense in (0, 1]** — e.g. (0.4, 0.5) contains no `1/n`.
    This file now uses the corrected spectrum ℚ ∩ (0, 1] (matching
    `ClosureAttempts.lean`'s `densitySpectrum'`), under which every density
    claim below is provable. The harmonic points `1/n` remain in the
    spectrum (`L4_1_spectrum_contains_harmonics`), so the accumulation-at-0
    statement is unchanged. Moreover every spectrum point is now REALIZED
    as an actual natural-density limit (`densitySpectrum_realized`). -/

def densitySpectrum : Set ℝ :=
  {x | (0 < x ∧ x ≤ 1) ∧ ∃ q : ℚ, x = (q : ℝ)}

/-- Density of the spectrum *inside the open unit interval*: every point of
    `(0,1)` is a closure point of `densitySpectrum ∩ (0,1)`. (Stated as
    closure containment — the spectrum is a subset of `(0,1]`, so it is not
    dense in all of ℝ; "dense in the unit interval" is the meaningful and
    true claim.) -/
theorem L4_1_spectrum_dense_in_unit :
    Set.Ioo (0:ℝ) 1 ⊆ closure (densitySpectrum ∩ Set.Ioo 0 1) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Pick a rational in (max (x−ε) 0, x) ⊆ (0, 1): it is ε-close to x.
  have hlt : max (x - ε) 0 < x := by
    rw [max_lt_iff]
    exact ⟨by linarith, hx.1⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq_pos : (0:ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hq_lt1 : (q:ℝ) < 1 := hq2.trans hx.2
  refine ⟨q, ⟨⟨⟨hq_pos, hq_lt1.le⟩, q, rfl⟩, hq_pos, hq_lt1⟩, ?_⟩
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  have := le_max_left (x - ε) 0
  linarith

theorem L4_1_one_over_n_approaches_zero :
    Tendsto (fun n : ℕ => (1 : ℝ) / ↑(n + 1)) atTop (nhds 0) := by
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat

theorem L4_1_spectrum_contains_rationals :
    ∀ n : ℕ, 0 < n → (1 : ℝ) / ↑n ∈ densitySpectrum := by
  intro n hn
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  refine ⟨⟨by positivity, ?_⟩, 1 / (n:ℚ), by push_cast; ring⟩
  rw [div_le_one hn']
  exact_mod_cast hn

/-- The harmonic points `{1/n}` of the spectrum accumulate at 0: for every
    ε > 0 there is some `1/n` in the spectrum with `1/n < ε`. Under the old
    harmonic-only spectrum this accumulation was the *only* true density
    statement; under the corrected ℚ ∩ (0,1] spectrum it remains true (the
    harmonic points are still members) and is now complemented by genuine
    interval density (`L4_1_spectrum_dense_in_unit`, `L4_1_density_between`). -/
theorem densitySpectrum_accumulates_at_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ d ∈ densitySpectrum, d < ε := by
  -- Pick n with 1/(n+1) < ε via the Archimedean property.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / (↑(n + 1) : ℝ), L4_1_spectrum_contains_rationals (n + 1) (Nat.succ_pos n), ?_⟩
  exact_mod_cast hn

theorem L4_1_density_between (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    ∃ d ∈ densitySpectrum, a < d ∧ d < b := by
  -- With the corrected ℚ ∩ (0,1] spectrum this is `exists_rat_btwn`.
  obtain ⟨q, ha_q, hq_b⟩ := exists_rat_btwn hab
  refine ⟨(q : ℝ), ⟨⟨?_, ?_⟩, q, rfl⟩, ha_q, hq_b⟩
  · linarith
  · linarith

/-! ## Realized densities — the Beatty jump-set construction

    `naturalDensity` (from `RSF.CardinalityTranscendence`) assigns to
    `S ⊆ ℕ` the counting ratio `|S ∩ [0,n)| / n`. The lemmas below show
    that EVERY real `x ∈ [0,1]` actually occurs as the limit of these
    ratios for an explicit witness set:
      `jumpSet x = {n | ⌊(n+1)·x⌋ ≠ ⌊n·x⌋}`,
    the set of indices at which the Beatty sequence `⌊n·x⌋` jumps. For
    `0 ≤ x ≤ 1` consecutive floors differ by 0 or 1, so the count of jump
    points below `n` telescopes to exactly `⌊n·x⌋`, giving the counting
    ratio `⌊n·x⌋ / n → x`. This is the content the previous revision of
    T2 (a bare midpoint statement about ℝ) was missing. -/

/-- The set of `n : ℕ` at which the Beatty sequence `⌊n·x⌋` jumps. Its
    natural density is exactly `x` when `0 ≤ x ≤ 1` (`density_realized`). -/
def jumpSet (x : ℝ) : Set ℕ := {n | ⌊((n : ℝ) + 1) * x⌋ ≠ ⌊(n : ℝ) * x⌋}

/-- Counting jump points below `n`: exactly `⌊n·x⌋` of `0, …, n−1` lie in
    `jumpSet x` — each jump raises the floor by exactly 1 when `x ≤ 1`,
    so the count telescopes. -/
private lemma card_jump_filter (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    ((Finset.filter (fun k => k ∈ jumpSet x) (Finset.range n)).card : ℤ)
      = ⌊(n : ℝ) * x⌋ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_succ, Finset.filter_insert]
    by_cases h : n ∈ jumpSet x
    · rw [if_pos h, Finset.card_insert_of_not_mem (by simp)]
      simp only [jumpSet, Set.mem_setOf_eq] at h
      -- The floor is monotone, and for x ≤ 1 it climbs by at most 1 per step;
      -- with the jump hypothesis it climbs by exactly 1.
      have hmono : ⌊(n : ℝ) * x⌋ ≤ ⌊((n : ℝ) + 1) * x⌋ :=
        Int.floor_le_floor _ _ (mul_le_mul_of_nonneg_right (by linarith) hx0)
      have hupper : ⌊((n : ℝ) + 1) * x⌋ < ⌊(n : ℝ) * x⌋ + 2 := by
        rw [Int.floor_lt]
        push_cast
        have hf := Int.lt_floor_add_one ((n : ℝ) * x)
        linarith
      push_cast
      rw [ih]
      omega
    · rw [if_neg h, ih]
      simp only [jumpSet, Set.mem_setOf_eq, not_ne_iff] at h
      push_cast
      exact h.symm

/-- Closed form of the counting ratio of the jump set: `⌊n·x⌋ / n`. -/
private lemma naturalDensity_jumpSet_eq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (n : ℕ) :
    naturalDensity (jumpSet x) n = ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ) / n := by
  unfold naturalDensity
  congr 1
  exact_mod_cast card_jump_filter x hx0 hx1 n

/-- **Realization theorem**: every real `x ∈ [0,1]` IS a natural density —
    the counting ratios of the explicit set `jumpSet x` converge to `x`.
    This upgrades the density spectrum from a set of labels to a spectrum
    of genuinely attained asymptotic densities: the map from subsets of ℕ
    to density limits is SURJECTIVE onto `[0,1]`. -/
theorem density_realized :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ S : Set ℕ,
      Tendsto (naturalDensity S) atTop (nhds x) := by
  intro x hx
  rw [Set.mem_Icc] at hx
  obtain ⟨hx0, hx1⟩ := hx
  refine ⟨jumpSet x, ?_⟩
  -- Squeeze ⌊n·x⌋/n between x − 1/n and x.
  have h_lower : Tendsto (fun n : ℕ => x - ((n : ℝ))⁻¹) atTop (nhds x) := by
    have h := Filter.Tendsto.const_sub x
      (tendsto_inv_atTop_zero.comp tendsto_nat_cast_atTop_atTop)
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds
  · -- eventually x − 1/n ≤ ⌊n·x⌋/n
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [naturalDensity_jumpSet_eq x hx0 hx1 n, le_div_iff hn_pos]
    have h1 : (n : ℝ) * x - 1 < ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ) :=
      Int.sub_one_lt_floor _
    have h2 : ((n : ℝ))⁻¹ * (n : ℝ) = 1 := inv_mul_cancel hn_pos.ne'
    linarith
  · -- eventually ⌊n·x⌋/n ≤ x
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [naturalDensity_jumpSet_eq x hx0 hx1 n, div_le_iff hn_pos]
    have h1 : ((⌊(n : ℝ) * x⌋ : ℤ) : ℝ) ≤ (n : ℝ) * x := Int.floor_le _
    linarith

/-- Every point of the density spectrum ℚ ∩ (0,1] is realized as an actual
    natural-density limit — the spectrum consists of attained densities,
    not mere labels. -/
theorem densitySpectrum_realized :
    ∀ d ∈ densitySpectrum, ∃ S : Set ℕ,
      Tendsto (naturalDensity S) atTop (nhds d) := by
  rintro d ⟨⟨hd0, hd1⟩, -⟩
  exact density_realized d (Set.mem_Icc.mpr ⟨hd0.le, hd1⟩)

/-- The harmonic spectrum points `1/n` in particular are realized densities
    (bridging L4.1 to the realization theorem). -/
theorem harmonic_density_realized (n : ℕ) (hn : 0 < n) :
    ∃ S : Set ℕ, Tendsto (naturalDensity S) atTop (nhds (1 / (n : ℝ))) :=
  densitySpectrum_realized _ (L4_1_spectrum_contains_rationals n hn)

/-! ## L4.2 — CH Dissolution (realized form)
    The realized density spectrum has no gaps: between any two density
    values `d₁ < d₂` in `(0,1]` there is a third value that is not merely
    a real number in between but is itself ATTAINED as the natural-density
    limit of an explicit set of naturals (`density_realized`). RSF reads
    this as replacing the countable/uncountable dichotomy by a continuous
    spectrum of attained densities; that reading is interpretive — the
    formal content is the realization + no-gap statements below. -/

theorem L4_2_intermediate_density (d₁ d₂ : ℝ)
    (h₁ : 0 < d₁) (h₂ : d₁ < d₂) (h₃ : d₂ ≤ 1) :
    ∃ d₃ : ℝ, d₁ < d₃ ∧ d₃ < d₂ ∧
      ∃ S : Set ℕ, Tendsto (naturalDensity S) atTop (nhds d₃) :=
  ⟨(d₁ + d₂) / 2, by linarith, by linarith,
    density_realized _ (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)⟩

/-- No gaps: strictly between any `0 < a < b` there is a `c`, and whenever
    the interval reaches into the unit interval (`a < 1`) the witness can
    be chosen inside `(0,1]` and REALIZED as a natural-density limit.
    (For `a ≥ 1` no point of `(a,b)` is a density of a subset of ℕ, so the
    realization clause is exactly as strong as it can be.) -/
theorem L4_2_no_gap (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ c : ℝ, a < c ∧ c < b ∧
      (a < 1 → c ≤ 1 ∧ ∃ S : Set ℕ, Tendsto (naturalDensity S) atTop (nhds c)) := by
  by_cases ha1 : a < 1
  · -- Midpoint of (a, min b 1): strictly between a and b, and inside (0,1].
    have hmin : a < min b 1 := lt_min hab ha1
    have hminb : min b 1 ≤ b := min_le_left _ _
    have hmin1 : min b 1 ≤ 1 := min_le_right _ _
    refine ⟨(a + min b 1) / 2, by linarith, by linarith, fun _ => ⟨by linarith, ?_⟩⟩
    exact density_realized _ (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
  · exact ⟨(a + b) / 2, by linarith, by linarith, fun h => absurd h ha1⟩

theorem L4_2_density_spectrum_no_jumps :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
    ∃ d ∈ densitySpectrum, |d - x| < ε := by
  -- With the ℚ-spectrum: pick a rational in (max (x−ε) 0, x).
  intro x hx ε hε
  have hlt : max (x - ε) 0 < x := by
    rw [max_lt_iff]
    exact ⟨by linarith, hx.1⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq_pos : (0:ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hq_lt1 : (q:ℝ) < 1 := hq2.trans hx.2
  refine ⟨(q : ℝ), ⟨⟨hq_pos, hq_lt1.le⟩, q, rfl⟩, ?_⟩
  rw [abs_sub_lt_iff]
  have := le_max_left (x - ε) 0
  constructor <;> linarith

/-! ## Theorem T2 — Continuum Resolution
    Between any two density values `0 < d₁ < d₂ ≤ 1` there is a third,
    lying in `(0,1]`, which is REALIZED as the natural-density limit of an
    explicit set of naturals. So the spectrum of attained densities is a
    gapless continuum: every point of `[0,1]` is hit (`density_realized`),
    and no interval of density values separates two attained values.
    (Earlier revisions proved only the midpoint fact about ℝ; the
    realization conjunct is what connects T2 to densities of subsets of ℕ.
    The claim that this makes CH "irrelevant" is an interpretation living
    outside the formal statement.) -/

theorem T2_continuum_resolution :
    ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ < d₂ → d₂ ≤ 1 →
    ∃ d₃ : ℝ, d₁ < d₃ ∧ d₃ < d₂ ∧ 0 < d₃ ∧ d₃ ≤ 1 ∧
      ∃ S : Set ℕ, Tendsto (naturalDensity S) atTop (nhds d₃) :=
  fun d₁ d₂ h₁ h₁₂ h₂ =>
    ⟨(d₁ + d₂) / 2, by linarith, by linarith, by linarith, by linarith,
      density_realized _ (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)⟩

end RSF.ContinuumResolution
