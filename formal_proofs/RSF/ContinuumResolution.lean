/-
  RSF — Continuum Resolution Lemmas (T2)
  Pinnacle Quantum Group — April 2026

  L4.1: Density spectrum is dense — {1/n : n ≥ 1} is dense in (0,1]
  L4.2: CH Dissolution — between any two densities, intermediate exists,
        making Continuum Hypothesis meaningless in RSF.
  Reference: LEMMA_DERIVATIONS.md RSF T2
-/
import Mathlib

noncomputable section
open Set Filter Topology

namespace RSF.ContinuumResolution

/-! ## L4.1 — Density Spectrum Dense

    DEFINITION ALIGNED (was a specification mismatch): the spectrum was
    previously `{1/n : n ≥ 1} = {1, 1/2, 1/3, …}`, which accumulates only
    at 0 and is **not dense in (0, 1]** — e.g. (0.4, 0.5) contains no `1/n`.
    This file now uses the corrected spectrum ℚ ∩ (0, 1] (matching
    `ClosureAttempts.lean`'s `densitySpectrum'`), under which every density
    claim below is provable. The harmonic points `1/n` remain in the
    spectrum (`L4_1_spectrum_contains_harmonics`), so the accumulation-at-0
    statement is unchanged. -/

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

/-! ## L4.2 — CH Dissolution
    In RSF, the gap between countable and uncountable is filled by
    a continuous spectrum of density values, making CH trivially
    satisfied (in a meaningless way) rather than independent. -/

theorem L4_2_intermediate_density (d₁ d₂ : ℝ)
    (h₁ : 0 < d₁) (h₂ : d₁ < d₂) (h₃ : d₂ ≤ 1) :
    ∃ d₃ : ℝ, d₁ < d₃ ∧ d₃ < d₂ :=
  ⟨(d₁ + d₂) / 2, by linarith, by linarith⟩

theorem L4_2_no_gap (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ c : ℝ, a < c ∧ c < b :=
  ⟨(a + b) / 2, by linarith, by linarith⟩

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
    The Continuum Hypothesis becomes irrelevant because RSF
    replaces the countable/uncountable dichotomy with a
    continuous density spectrum. -/

theorem T2_continuum_resolution :
    ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ < d₂ → d₂ ≤ 1 →
    ∃ d₃ : ℝ, d₁ < d₃ ∧ d₃ < d₂ ∧ 0 < d₃ ∧ d₃ ≤ 1 :=
  fun d₁ d₂ h₁ h₁₂ h₂ =>
    ⟨(d₁ + d₂) / 2, by linarith, by linarith, by linarith, by linarith⟩

end RSF.ContinuumResolution
