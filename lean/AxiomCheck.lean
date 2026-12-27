import BVImprovements

/-!
Run `lake env lean AxiomCheck.lean` after `lake build`.  Every theorem below must depend only on
`propext`, `Classical.choice` and `Quot.sound` (Lean's standard axioms).  A theorem resting on
an unproved statement would list `sorryAx`; one resting on a custom axiom would list it by name.
-/

open FixedClass

-- Theorem 1.1: definitions, statement and sanity checks
#print axioms Theorem_1_1_pi_eta
#print axioms primeCountAP_one
#print axioms primeCountAP_example₁
#print axioms primeCountAP_example₂
#print axioms errPi_le_maxErrPi
#print axioms errPsi_le_maxErrPsi
-- Sections 2, 3, 5
#print axioms Column.complement_param
#print axioms Column.det_complement
#print axioms Column.complement_diff
#print axioms Column.complement_diff_mod
#print axioms Column.det_coords
#print axioms Column.cocycle
#print axioms Column.phase_identity
#print axioms Column.boundary_factorization
-- Lemma 4.1
#print axioms LocalPhase.norm_cubeSum_le
#print axioms LocalPhase.localCalculation
#print axioms LocalPhase.localCalculation_eP
-- Lemmas 6.3 and 8.1: roots of a monic quadratic
#print axioms QuadraticRoots.two_of_three_roots
#print axioms QuadraticRoots.card_root_classes_le_two
-- Section 7
#print axioms Fourier.u2_identity
#print axioms Fourier.gowersU2_eq
#print axioms Fourier.cubic_fourier
#print axioms Fourier.fixed_frequency
#print axioms Fourier.fixed_frequency_le
#print axioms Fourier.anticollision
-- Section 9
#print axioms Amplification.recover1
#print axioms Amplification.recover1₂
#print axioms Amplification.lift_iff
#print axioms Amplification.lift_iff₂
#print axioms Amplification.minor_integral
#print axioms Amplification.s_mul_b
#print axioms Amplification.det_X0_B
#print axioms Amplification.recover3
#print axioms Amplification.L1_eq
#print axioms Amplification.L2_eq
#print axioms Amplification.rows_det
#print axioms Amplification.repeated_p
#print axioms Amplification.repeated_r
#print axioms Amplification.repeated_k
#print axioms Amplification.repeated_coeff_ne_zero
-- Section 11
#print axioms Partitions.no_seven
#print axioms Partitions.cover_three
#print axioms Partitions.cover_four
#print axioms Partitions.cover_five
#print axioms Partitions.cover_six
#print axioms Partitions.testI_side
#print axioms Partitions.testIII_side
#print axioms Partitions.fouvryRadziwill_side
#print axioms Partitions.central_side
-- Exponent bookkeeping
#print axioms Params.sec5_errors
#print axioms Params.sec7_contradiction
#print axioms Params.sec8_savings
#print axioms Params.bootstrap
#print axioms Params.bootstrap_prop84
#print axioms Params.ratio_bounds
#print axioms Params.sec9_power_check
#print axioms Params.sec9_triples
#print axioms Params.sec10_BC
#print axioms Params.sec11_chain
#print axioms Params.sec11_three_intervals
#print axioms Params.appA_eta
#print axioms Params.appB_exponent
-- Appendix A
#print axioms AppendixA.V6_bits
#print axioms AppendixA.D6_bits
#print axioms AppendixA.A₁_lt
