/-
  Axiom audit — the machine-checked claim → theorem map for RSF.

  Each `#print axioms` below reports the complete axiom footprint of one
  headline result. CI (.github/workflows/lean.yml) runs this file and fails
  if any reported axiom falls outside the standard trust base:

    propext, Classical.choice, Quot.sound

  This makes the results falsifiable in two concrete ways:
  * an admitted proof anywhere beneath a listed theorem surfaces in the
    reported axioms as `sorryAx` and turns CI red (a plain `lake build`
    merely warns about admitted proofs);
  * any custom `axiom` smuggled into the development is listed by name and
    rejected by the CI allowlist.

  If a theorem is renamed or deleted, this file fails to elaborate, so the
  claim map cannot silently drift out of sync with the proofs.
-/
import RSF.Axioms
import RSF.CardinalityTranscendence
import RSF.ClosureAttempts
import RSF.ContinuumResolution
import RSF.DensityConvergence
import RSF.L3_2a_Tightened
import RSF.RecursiveFoundation
import RSF.RussellsTranscendence

-- T1: cardinality transcendence (density ordering is finer than cardinality)
#print axioms RSF.CardinalityTranscendence.T1_cardinality_transcendence
-- T1 (tightened restatement in ClosureAttempts)
#print axioms RSF.CardinalityTranscendence.Fix.T1_density_ordering_separates
-- T2: continuum resolution (density spectrum has no gaps)
#print axioms RSF.ContinuumResolution.T2_continuum_resolution
-- T2 (tightened restatement in ClosureAttempts)
#print axioms RSF.ContinuumResolution.Fix.T2_continuum_resolution
-- L2.2: powers have density zero — no hidden hierarchy collapse
#print axioms RSF.CardinalityTranscendence.L2_2_no_hidden_hierarchy
-- Axiom 7 (Recursive Foundation): Russell's paradox cannot arise
#print axioms RSF.RussellsTranscendence.no_russell_paradox
-- Structural induction is valid in founded systems
#print axioms RSF.RecursiveFoundation.structural_induction
-- Foundation excludes infinite descending generation chains
#print axioms RSF.RecursiveFoundation.foundation_implies_no_infinite_descent
-- Paired density sequences converge
#print axioms RSF.DensityConvergence.paired_density_converges
-- L3.2a (tightened): uniform convergence on compact sets
#print axioms FTC.CurvatureConvergence.L3_2a.L3_2a_uniform_on_compact
-- Density substitution under continuous maps
#print axioms RSF.Axioms.density_substitution
