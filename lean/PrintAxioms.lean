/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
import CatalanTranscendence.Paper.Statements

/-! # Public Verification Probe for Catalan's Constant and Its Cousins Are Transcendental

Run `lake env lean PrintAxioms.lean` from `lean/` to verify the types and standard-foundation
purity (strictly `[propext, Classical.choice, Quot.sound]`, zero custom declarations, zero
`sorryAx`) of all 26 frozen theorems.
-/

#check @CatalanTranscendence.Paper.lemma_2_1_prim_criterion
#print axioms CatalanTranscendence.Paper.lemma_2_1_prim_criterion

#check @CatalanTranscendence.Paper.lemma_3_1_part1
#print axioms CatalanTranscendence.Paper.lemma_3_1_part1

#check @CatalanTranscendence.Paper.lemma_3_1_part2
#print axioms CatalanTranscendence.Paper.lemma_3_1_part2

#check @CatalanTranscendence.Paper.lemma_3_1_part3
#print axioms CatalanTranscendence.Paper.lemma_3_1_part3

#check @CatalanTranscendence.Paper.lemma_3_2_galois_nonvanishing
#print axioms CatalanTranscendence.Paper.lemma_3_2_galois_nonvanishing

#check @CatalanTranscendence.Paper.thm_1_1_dirichlet_independence
#print axioms CatalanTranscendence.Paper.thm_1_1_dirichlet_independence

#check @CatalanTranscendence.Paper.thm_1_1_part1_catalan
#print axioms CatalanTranscendence.Paper.thm_1_1_part1_catalan

#check @CatalanTranscendence.Paper.thm_1_1_part2_conjugate_pairs
#print axioms CatalanTranscendence.Paper.thm_1_1_part2_conjugate_pairs

#check @CatalanTranscendence.Paper.lemma_4_1_step2_rogers_coproduct
#print axioms CatalanTranscendence.Paper.lemma_4_1_step2_rogers_coproduct

#check @CatalanTranscendence.Paper.lemma_4_1_step4_regulator_cancellation
#print axioms CatalanTranscendence.Paper.lemma_4_1_step4_regulator_cancellation

#check @CatalanTranscendence.Paper.lemma_4_1_descent_and_iso
#print axioms CatalanTranscendence.Paper.lemma_4_1_descent_and_iso

#check @CatalanTranscendence.Paper.lemma_4_2_conjugation_separation
#print axioms CatalanTranscendence.Paper.lemma_4_2_conjugation_separation

#check @CatalanTranscendence.Paper.thm_1_2_part1_exact_rank
#print axioms CatalanTranscendence.Paper.thm_1_2_part1_exact_rank

#check @CatalanTranscendence.Paper.thm_1_2_part2_volumes_and_D2
#print axioms CatalanTranscendence.Paper.thm_1_2_part2_volumes_and_D2

#check @CatalanTranscendence.Paper.thm_1_2_part3_cs_and_rny
#print axioms CatalanTranscendence.Paper.thm_1_2_part3_cs_and_rny

#check @CatalanTranscendence.Paper.example_4_3_whitehead
#print axioms CatalanTranscendence.Paper.example_4_3_whitehead

#check @CatalanTranscendence.Paper.example_4_4_figure_eight
#print axioms CatalanTranscendence.Paper.example_4_4_figure_eight

#check @CatalanTranscendence.Paper.example_4_5_weeks_cubic_and_s3
#print axioms CatalanTranscendence.Paper.example_4_5_weeks_cubic_and_s3

#check @CatalanTranscendence.Paper.example_4_5_triad_independence
#print axioms CatalanTranscendence.Paper.example_4_5_triad_independence

#check @CatalanTranscendence.Paper.thm_1_3_part1_period_iso
#print axioms CatalanTranscendence.Paper.thm_1_3_part1_period_iso

#check @CatalanTranscendence.Paper.thm_1_3_part2_deligne_bases
#print axioms CatalanTranscendence.Paper.thm_1_3_part2_deligne_bases

#check @CatalanTranscendence.Paper.table_2_basis_counts
#print axioms CatalanTranscendence.Paper.table_2_basis_counts

#check @CatalanTranscendence.Paper.table_2_hilbert_series
#print axioms CatalanTranscendence.Paper.table_2_hilbert_series

#check @CatalanTranscendence.Paper.thm_1_3_part3_galois_descent_transfer
#print axioms CatalanTranscendence.Paper.thm_1_3_part3_galois_descent_transfer

#check @CatalanTranscendence.Paper.sec5_weight1_cmzv_identities
#print axioms CatalanTranscendence.Paper.sec5_weight1_cmzv_identities

#check @CatalanTranscendence.Paper.sec5_weight3_lift_caveat
#print axioms CatalanTranscendence.Paper.sec5_weight3_lift_caveat
