/-
  RSF — Cardinality Transcendence Lemmas (T1)
  Pinnacle Quantum Group — April 2026

  L2.1: Density non-collapse — same cardinality ≠ same density
  L2.2: No hidden hierarchy — D(X) > D(Y) does not imply |X| > |Y|
  These close the critical gap that density might secretly reconstruct cardinality.
  Reference: LEMMA_DERIVATIONS.md RSF T1
-/
import Mathlib

noncomputable section
open Set Filter Topology

-- Make every Prop decidable in this file so `Finset.filter` over arbitrary
-- predicates (e.g. `(· ∈ S)` for `S : Set ℕ`) elaborates without explicit
-- DecidablePred witnesses. Local-only.
attribute [local instance] Classical.propDecidable

namespace RSF.CardinalityTranscendence

/-! ## L2.1 — Density Non-Collapse
    N-successor {1,2,3,...} and N-even {2,4,6,...} have the same cardinality
    (both countable) but different densities under natural enumeration. -/

def naturalDensity (S : Set ℕ) (n : ℕ) : ℝ :=
  (Finset.filter (fun k => k ∈ S) (Finset.range n)).card / n

/-- Counting evens below `n`: exactly `⌈n/2⌉ = (n+1)/2` of `0,…,n−1` are even. -/
private lemma card_even_filter (n : ℕ) :
    (Finset.filter (fun k => k ∈ {m : ℕ | Even m}) (Finset.range n)).card
      = (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_succ, Finset.filter_insert]
    by_cases h : n ∈ {m : ℕ | Even m}
    · rw [if_pos h, Finset.card_insert_of_not_mem (by simp), ih]
      obtain ⟨m, rfl⟩ := h
      omega
    · rw [if_neg h, ih]
      have ho : Odd n := Nat.odd_iff_not_even.mpr h
      obtain ⟨m, rfl⟩ := ho
      omega

/-- Counting positives below `n`: exactly `n − 1` of `0,…,n−1` are positive. -/
private lemma card_pos_filter (n : ℕ) :
    (Finset.filter (fun k => k ∈ {m : ℕ | 0 < m}) (Finset.range n)).card
      = n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_succ, Finset.filter_insert]
    by_cases h : n ∈ {m : ℕ | 0 < m}
    · rw [if_pos h, Finset.card_insert_of_not_mem (by simp), ih]
      have : 0 < n := h
      omega
    · rw [if_neg h, ih]
      have : n = 0 := Nat.eq_zero_of_not_pos h
      omega

/-- `1/(2(n+…))`-style helper: `(2·n)⁻¹ → 0` over `ℕ`. -/
private lemma tendsto_inv_two_mul_atTop :
    Tendsto (fun n : ℕ => ((2 * (n : ℝ)))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_nat_cast_atTop_atTop)

theorem even_density_half :
    Tendsto (naturalDensity {n | Even n}) atTop (nhds (1 / 2)) := by
  -- density n = ((n+1)/2 : ℕ)/n with n ≤ ((n+1)/2)·2 ≤ n+1; squeeze
  -- between 1/2 and 1/2 + 1/(2n).
  have h_upper_lim : Tendsto (fun n : ℕ => 1 / 2 + ((2 * (n : ℝ)))⁻¹) atTop
      (nhds (1 / 2)) := by
    have h := Filter.Tendsto.const_add ((1:ℝ)/2) tendsto_inv_two_mul_atTop
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_lim
  · -- eventually 1/2 ≤ density n
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    unfold naturalDensity
    -- `naturalDensity` stores the generic `Classical.propDecidable` instance;
    -- normalize to the canonical instance so `card_even_filter` matches.
    simp only [Finset.filter_congr_decidable]
    rw [card_even_filter]
    have hn_pos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    rw [le_div_iff hn_pos]
    have hnat : n ≤ (n + 1) / 2 * 2 := by omega
    calc (1:ℝ)/2 * n = n / 2 := by ring
      _ ≤ ((n + 1) / 2 : ℕ) := by
          rw [div_le_iff (by norm_num : (0:ℝ) < 2)]
          exact_mod_cast hnat
  · -- eventually density n ≤ 1/2 + 1/(2n)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    unfold naturalDensity
    -- `naturalDensity` stores the generic `Classical.propDecidable` instance;
    -- normalize to the canonical instance so `card_even_filter` matches.
    simp only [Finset.filter_congr_decidable]
    rw [card_even_filter]
    have hn_pos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    rw [div_le_iff hn_pos]
    have h2 : (n + 1) / 2 * 2 ≤ n + 1 := by omega
    have hcast : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n:ℝ) + 1) / 2 := by
      rw [le_div_iff (by norm_num : (0:ℝ) < 2)]
      calc (((n + 1) / 2 : ℕ) : ℝ) * 2 = (((n + 1) / 2 * 2 : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ ((n:ℝ) + 1) := by exact_mod_cast h2
    calc (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n:ℝ) + 1) / 2 := hcast
      _ = (1 / 2 + (2 * (n:ℝ))⁻¹) * n := by
          field_simp [hn_pos.ne']
          ring

theorem successor_density_one :
    Tendsto (naturalDensity {n | 0 < n}) atTop (nhds 1) := by
  -- density n = (n−1)/n = 1 − 1/n → 1.
  have hlim : Tendsto (fun n : ℕ => 1 - ((n : ℝ))⁻¹) atTop (nhds 1) := by
    have h := Filter.Tendsto.const_sub (1:ℝ)
      (tendsto_inv_atTop_zero.comp tendsto_nat_cast_atTop_atTop)
    simpa using h
  apply hlim.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  unfold naturalDensity
  simp only [Finset.filter_congr_decidable]
  rw [card_pos_filter]
  have hn_pos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub hn]
  field_simp [hn_pos.ne']

theorem L2_1_density_non_collapse :
    ∃ (S T : Set ℕ), S.Countable ∧ T.Countable ∧
    ¬(∀ f : ℕ → ℝ, Tendsto (naturalDensity S) atTop (nhds (f 0)) →
      Tendsto (naturalDensity T) atTop (nhds (f 0))) := by
  -- Witnesses: evens (density 1/2) and positives (density 1). If every limit
  -- of the even-density were also a limit of the successor-density, then by
  -- uniqueness of limits 1/2 = 1.
  refine ⟨{n | Even n}, {n | 0 < n}, ({n | Even n} : Set ℕ).to_countable,
    ({n | 0 < n} : Set ℕ).to_countable, fun h => ?_⟩
  have h_half := h (fun _ => 1 / 2) even_density_half
  have : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique successor_density_one h_half
  norm_num at this

/-! ## L2.2 — No Hidden Hierarchy
    Even numbers {0,2,4,6,...} have natural density 1/2.
    Powers of 2 {1,2,4,8,...} have natural density 0.
    D(evens) = 1/2 > 0 = D(powers of 2), yet |evens| = |powers of 2| = ℵ₀. -/

def powersOf2Density (n : ℕ) : ℝ :=
  (Finset.filter (fun k => ∃ m, 2 ^ m = k) (Finset.range n)).card / n

/-- At most `log₂ n + 1` powers of two lie below `n`: map each power to its
    exponent — the map is injective and the exponents land in
    `{0, …, log₂ n}`. -/
private lemma card_powers_le (n : ℕ) (hn : 1 ≤ n) :
    (Finset.filter (fun k => ∃ m, 2 ^ m = k) (Finset.range n)).card
      ≤ Nat.log 2 n + 1 := by
  have hmaps : ∀ k ∈ Finset.filter (fun k => ∃ m, 2 ^ m = k) (Finset.range n),
      Nat.log 2 k ∈ Finset.range (Nat.log 2 n + 1) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkn, m, rfl⟩ := hk
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.log_pow (by norm_num : 1 < 2)]
    exact (Nat.pow_le_iff_le_log (by norm_num) (by omega)).mp hkn.le
  have hinj : ∀ a ∈ Finset.filter (fun k => ∃ m, 2 ^ m = k) (Finset.range n),
      ∀ b ∈ Finset.filter (fun k => ∃ m, 2 ^ m = k) (Finset.range n),
      Nat.log 2 a = Nat.log 2 b → a = b := by
    intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    obtain ⟨ma, rfl⟩ := ha.2
    obtain ⟨mb, rfl⟩ := hb.2
    rw [Nat.log_pow (by norm_num : 1 < 2), Nat.log_pow (by norm_num : 1 < 2)] at hab
    rw [hab]
  calc (Finset.filter (fun k => ∃ m, 2 ^ m = k) (Finset.range n)).card
      ≤ (Finset.range (Nat.log 2 n + 1)).card :=
        Finset.card_le_card_of_inj_on _ hmaps hinj
    _ = Nat.log 2 n + 1 := Finset.card_range _

/-- `Nat.log 2 n` is dominated by the real logarithm: `log₂ n ≤ log n / log 2`. -/
private lemma natLog_le_real_log (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  have hpow : (2:ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow' : ((2:ℝ)) ^ Nat.log 2 n ≤ (n:ℝ) := by exact_mod_cast hpow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff hlog2_pos]
  have hlogpow : (Nat.log 2 n : ℝ) * Real.log 2
      = Real.log ((2:ℝ) ^ Nat.log 2 n) := by rw [Real.log_pow]
  rw [hlogpow]
  have h2pow_pos : (0:ℝ) < (2:ℝ) ^ Nat.log 2 n := by positivity
  have hn_pos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  rw [← Real.exp_le_exp, Real.exp_log h2pow_pos, Real.exp_log hn_pos]
  exact hpow'

theorem L2_2_powers_density_zero :
    Tendsto powersOf2Density atTop (nhds 0) := by
  -- 0 ≤ density n ≤ (log n / log 2 + 1)/n, and the envelope tends to 0
  -- because log n / n → 0 (log is little-o of the identity).
  have h_logdiv : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      tendsto_nat_cast_atTop_atTop
  have h_env : Tendsto
      (fun n : ℕ => (Real.log 2)⁻¹ * (Real.log n / (n : ℝ)) + ((n : ℝ))⁻¹)
      atTop (nhds 0) := by
    have h1 := h_logdiv.const_mul (Real.log 2)⁻¹
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_nat_cast_atTop_atTop
    simpa using h1.add h2
  apply squeeze_zero (fun n => ?_) (fun n => ?_) h_env
  · -- 0 ≤ density
    unfold powersOf2Density
    positivity
  · -- density n ≤ (log 2)⁻¹·(log n / n) + n⁻¹
    unfold powersOf2Density
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.log_zero]
    · have hn_pos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
      have hcard : ((Finset.filter (fun k => ∃ m, 2 ^ m = k)
          (Finset.range n)).card : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
        calc ((Finset.filter (fun k => ∃ m, 2 ^ m = k)
            (Finset.range n)).card : ℝ)
            ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
              exact_mod_cast card_powers_le n hn
          _ ≤ Real.log n / Real.log 2 + 1 := by
              push_cast
              linarith [natLog_le_real_log n hn]
      calc ((Finset.filter (fun k => ∃ m, 2 ^ m = k)
          (Finset.range n)).card : ℝ) / n
          ≤ (Real.log n / Real.log 2 + 1) / n := by
            exact div_le_div_of_le hn_pos.le hcard
        _ = (Real.log 2)⁻¹ * (Real.log n / (n : ℝ)) + ((n : ℝ))⁻¹ := by
            field_simp
            ring

/-- L2.2: there exist countable sets of naturals with *equal* cardinality
    (`Cardinal.mk S = Cardinal.mk T`, both are countably infinite) whose
    natural densities converge to *different* limits (`1/2` for the evens,
    `0` for the powers of two). Density strictly refines cardinality: a
    density gap `1/2 > 0` coexists with `|S| = |T| = ℵ₀`. -/
theorem L2_2_no_hidden_hierarchy :
    ∃ (S T : Set ℕ), S.Countable ∧ T.Countable ∧
      Cardinal.mk S = Cardinal.mk T ∧
      Tendsto (naturalDensity S) atTop (nhds (1 / 2)) ∧
      Tendsto (naturalDensity T) atTop (nhds 0) := by
  refine ⟨{n | Even n}, {n | ∃ m, 2 ^ m = n},
    ({n | Even n} : Set ℕ).to_countable,
    ({n | ∃ m, 2 ^ m = n} : Set ℕ).to_countable, ?_, even_density_half, ?_⟩
  · -- Cardinality: both sets are countably infinite, hence mk = ℵ₀ on both sides.
    have hS_inf : ({n : ℕ | Even n}).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
        (fun a b h => by simp only at h; omega) (fun n => even_two_mul n)
    have hT_inf : ({n : ℕ | ∃ m, 2 ^ m = n}).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 ^ m)
        (Nat.pow_right_injective le_rfl) (fun m => ⟨m, rfl⟩)
    haveI := hS_inf.to_subtype
    haveI := hT_inf.to_subtype
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_eq_aleph0]
  · -- Density: naturalDensity of the powers set is definitionally powersOf2Density.
    have h : naturalDensity {n : ℕ | ∃ m, 2 ^ m = n} = powersOf2Density := rfl
    rw [h]
    exact L2_2_powers_density_zero

/-! ## Theorem T1 — Cardinality Transcendence
    Density ordering is not isomorphic to cardinality ordering. -/

structure DensityOrdering where
  density : Set ℕ → ℝ
  density_nonneg : ∀ S, 0 ≤ density S

/-- NOTE (specification fixed in place): the claim is FALSE for the bare
    `DensityOrdering` structure above — the constant-zero density
    `{density := fun _ => 0, density_nonneg := fun _ => le_refl 0}`
    satisfies `density S = density T` for all S, T, contradicting the
    negation. The corrected version anchors two density values
    (`density {n | Even n} = 1/2` and `density {n | 0 < n} = 1`, exactly
    the limits established by `even_density_half` / `successor_density_one`),
    which makes the negation provable: a density ordering that matches the
    natural-density anchors cannot be constant across countable sets, even
    though all the witnessing sets have the same cardinality ℵ₀.

    This matches `RSF.CardinalityTranscendence.Fix.T1_density_ordering_separates`
    in `formal_proofs/RSF/ClosureAttempts.lean` (same lens as the RLA
    `trivial_is_cocycle` catch: the validator caught a specification
    bug, not a proof bug; anchoring restores the obstruction). -/
theorem T1_cardinality_transcendence (d : DensityOrdering)
    (h_evens : d.density {n | Even n} = 1 / 2)
    (h_pos : d.density {n | 0 < n} = 1) :
    ¬(∀ S T : Set ℕ, S.Countable → T.Countable →
      d.density S = d.density T) := by
  intro h
  have h1 := h {n | Even n} {n | 0 < n}
    (({n | Even n} : Set ℕ).to_countable) (({n | 0 < n} : Set ℕ).to_countable)
  rw [h_evens, h_pos] at h1
  norm_num at h1

end RSF.CardinalityTranscendence
