import StationaryPH.Partition.CountableProduct
import StationaryPH.Extraction.Successor
import StationaryPH.Extraction.FinsetColoring
import StationaryPH.Square.ThreadOrderType
import StationaryPH.Square.LimitOrdinal
import StationaryPH.Square.JensenHeight
import StationaryPH.Square.JensenThread
import StationaryPH.Square.LeastWitness
import StationaryPH.Square.LevelComparison
import StationaryPH.Square.Hereditary
import StationaryPH.Square.AuxiliaryDefinition
import StationaryPH.Square.Uniformization
import StationaryPH.Square.Amenability
import StationaryPH.Square.OrdinalEnumeration
import StationaryPH.Square.SuccessorPairs
import StationaryPH.Square.StrongAdmissibility
import StationaryPH.Square.LChoice
import StationaryPH.Square.JensenNoThread
import StationaryPH.Square.GodelHierarchy
import StationaryPH.Square.Lower
import StationaryPH.CommonNeighborsPH
import StationaryPH.QuotientIdeal
import StationaryPH.LocalModel
import StationaryPH.Hereditary
import StationaryPH.Descent.Names
import StationaryPH.Forcing.FormulaTruth
import StationaryPH.Forcing.HereditaryExtension
import StationaryPH.Forcing.ExtensionAxioms
import StationaryPH.Forcing.SmallNameTheorem
import StationaryPH.Forcing.HereditaryReflection
import StationaryPH.Levy.Theorem
import StationaryPH.Levy.Countable
import StationaryPH.Levy.ChainCondition
import StationaryPH.Levy.Distributive
import StationaryPH.Levy.Successor
import StationaryPH.Forcing.CollapseSuccessor
import StationaryPH.Levy.Agreement
import StationaryPH.Levy.WeakCompactExtension
import StationaryPH.Forcing.LiftedColors
import StationaryPH.Forcing.LiftedName
import StationaryPH.NormalUltrapower
import StationaryPH.Forcing.ElementaryLift
import StationaryPH.Forcing.Elementary
import StationaryPH.Forcing.SeedUltrapower
import StationaryPH.Connectivity
import StationaryPH.Coherence.CechVanishing
import StationaryPH.Roos.GenericExtension
import StationaryPH.Levy.PartitionTop
import StationaryPH.Roos.FiniteProductExtension
import StationaryPH.Forcing.MasterPattern
import StationaryPH.Iteration.ForcedSecondLift
import StationaryPH.Iteration.LiftingDiagram
import StationaryPH.Iteration.CollapseModel
import StationaryPH.Iteration.Counting
import StationaryPH.Iteration.AuxiliaryLift
import StationaryPH.Iteration.AuxiliaryProduct
import StationaryPH.Iteration.AuxiliaryForcedLift
import StationaryPH.Iteration.UltrapowerClosure
import StationaryPH.Iteration.AuxiliaryRelativeLift
import StationaryPH.Iteration.ChosenFirstLift
import StationaryPH.Iteration.IntrinsicMaster
import StationaryPH.Iteration.ClosedMasterIteration
import StationaryPH.Iteration.InternalGeneric
import StationaryPH.Iteration.IntrinsicEmbedding
import StationaryPH.Iteration.PHSeparation
import StationaryPH.Iteration.Proposition81
import StationaryPH.Iteration.DenseRelation
import StationaryPH.Iteration.IntrinsicCollapseGroup
import StationaryPH.Iteration.CechExtension
import StationaryPH.Square.Product
import StationaryPH.Iteration.MasterClosure
import StationaryPH.Iteration.DenseGeneric
import StationaryPH.Iteration.MasterCodes
import StationaryPH.Iteration.Cone
import StationaryPH.Threading.Coefficients
import StationaryPH.Iteration.Equivalence
import StationaryPH.Threading.CechNonvanishing
import StationaryPH.Threading.Master

/-!
# Stationary common-neighborhood properties and partition hypotheses

Xiang Li, *Stationary common-neighborhood properties and partition hypotheses*,
[arXiv:2609.25092v3](https://arxiv.org/html/2609.25092v3), 6 October 2026.

| Target | Paper | Lean declaration |
| --- | --- | --- |
| A1 | Theorem 6.4 | `Partition.ph_of_tukey` |
| A2 | Lemma 6.3 | `Partition.ph_finite` |
| A3 | Lemma 8.3 | `Partition.PH.prod`, `Partition.PH.prod_cardinal` |
| A4 | Lemma 4.2 | `Extraction.exists_frequentSeq` |
| A4 | Lemma 4.3 | `Extraction.exceptional_null` |
| A4 | Theorem 4.4 | `Extraction.normal_extraction` |
| A4 | Theorem 4.1, normal ideal | `Extraction.common_neighbors_normal` |
| A4 | Theorem 4.1, general ideal | `Extraction.common_neighbors` |
| A4 | Theorem 4.1 | `Extraction.common_neighbor_extraction`, `Extraction.common_neighbor_extraction_finset` |
| §4 | Theorem 4.1 for $λ<μ$ colors | `Extraction.frequentSeq_of_closedBelow`, `Extraction.common_neighbors_of_closedBelow` |
| A5 | Proposition 6.1 | `Partition.ph_one_of_common_neighbors`, `Partition.ph_one_of_fcn` |
| A5 | Corollary 6.2 | `Partition.ph_one_of_stationary_pattern` |
| A6 | Propositions 2.1–2.2 | `Extraction.diameter_two`, `Extraction.diameter_four` |
| A7 | Lemma 6.5 | `Coherence.trivial_of_bounded_errors`, `Coherence.d_d` |
| A8 | Theorem 6.6 | `Coherence.trivial_of_ph`, `Coherence.CoverCech.ordinal_subsingleton_of_ph` |
| §6 | Degree $n>0$ on the initial-segment cover with finitely supported sections | `Coherence.Cech.quotientEquiv`, `Coherence.Cech.class_eq_zero_iff`, `Coherence.Cech.subsingleton_of_ph` |
| §2 | Lemmas 2.3–2.5 | `Descent.exists_cover_names`, `Descent.descend_cover_names`, `Descent.stationaryPattern_of_name` |
| §3 | Lemma 3.1(1) | `Forcing.exists_small_restriction` |
| §3 | Lemma 3.1(2) | `Forcing.hereditaryExtension_eq`, `Forcing.exists_small_name_of_forced_hereditary` |
| §3 | Lemma 3.3 | `Levy.ofUltrapower`, `Levy.lemma_3_3` |
| §3 | Lemma 3.4 | `Forcing.elementary_hereditary_extension`, `Forcing.positive_stationary_of_elementary` |
| §3 | Lemma 3.5 | `Forcing.exists_lifted_color_function`, `Forcing.decide_lifted_restriction` |
| §3 | Lemma 3.5, the Lévy product lift | `Forcing.BooleanLift.stationary_restriction`, `Forcing.BooleanLift.stationaryPattern` |
| §5 | Lemma 5.1 | `Extraction.closedDense_of_quotient` |
| §5 | Lemma 5.2 | `Forcing.same_subsets_forcing` |
| §5 | Lemma 5.3(1)–(2) | `Forcing.BooleanLift.completeOnSequences`, `Forcing.BooleanLift.diagonal_null`, `Forcing.BooleanLift.club_compl_null`, `Forcing.BooleanLift.null_indices` |
| §5 | Lemma 5.3(3) | `Forcing.BooleanLift.principal` |
| §5 | Lemma 5.4 | `Forcing.BooleanLift.closure`, `Forcing.BooleanLift.closedDense` |
| §5 | Lemma 5.5 | `Forcing.local_extraction`, `Forcing.BooleanLift.extraction`, `Forcing.BooleanLift.stationary_extraction` |
| §1 | Theorem 1.1 in a generic extension | `Levy.theorem_1_1_in_generic_extension` |
| §1 | Theorem 1.2 in a generic extension | `Levy.theorem_1_2_in_generic_extension` |
| §1 | Theorems 1.1–1.2, the coloring assertions at the top condition when V[G] is the ambient universe | `Levy.theorem_1_1_forces`, `Levy.theorem_1_2_forces` |
| §1 | Theorems 1.1–1.2, regularity of ν and κ, and κ = ν⁺ in the Lévy extension | `Levy.forces_regular_endpoints`, `Levy.regular_successor_in_extension` |
| §1 | Theorem 1.3, nonvanishing of Čech cohomology in the ambient generic extension of the threading forcing | `Threading.nontrivial_ordinalCech_all_coefficients`, `Threading.generic_nontrivial_ordinalCech` |
| §7 | Observation 7.1 | `Threading.addLast_coherent_iff`, `Threading.trivializes_iff_difference` |
| §7 | Lemma 7.2 | `Threading.exists_coherent_extension` |
| §7 | Lemma 7.3, closure, separativity, size, projection, and quotient of the equal-height pairs | `Threading.Paired.closedBelow`, `Threading.Paired.separative`, `Threading.Paired.cardinal`, `Threading.Paired.projection_lift`, `Threading.Thread.quotientIso` |
| §7 | Nontriviality of the generic family for nice graph names | `Threading.exists_nontrivial_omegaOne`, `Threading.GraphName.violations_dense`, `Threading.GraphName.not_trivializes_genericTwo` |
| §7 | Nontriviality of the generic family in the extension, for every nonzero abelian group coded there | `Threading.not_forces_trivializer`, `Threading.generic_projection`, `Threading.generic_nontrivial_all_coefficients` |
| §7 | Equal-height product and change of coefficients | `Threading.Approx.productIso`, `Threading.triviality_of_map` |
| §7 | Equation (7.1), the dense-suborder isomorphism for (R ∗ T) × C and C | `Threading.iteration_collapse_equivalence` |
| §7 | Lemma 7.4, $W=M[G,r]$, $κ^{<κ}=κ$, and the dense isomorphism (7.1) in $M[G]$ | `Threading.Material.collapse_model`, `Threading.Material.collapse_counting`, `Levy.Embedding.dense_isomorphism` |
| §7 | Lemma 7.4, the approximation forcing in $V[G]$, $W=M[G,r]$, and the ultrapower | `Threading.Material.internalApprox_noNewSequences`, `Threading.Material.intrinsic_collapse_ultrapower` |
| §7 | Lemma 7.4, $S₀$ forces the first lift $M[G]→N[K]$ | `Threading.Material.AuxiliaryModel.first_lift`, `Levy.Embedding.check_mem_namedProduct` |
| §1 | Theorem 1.3, (1.1), $\mathrm{PH}_1$, $¬\mathrm{PH}_2$, $\check H^1=0$ and $\check H^2≠0$ in the same two-step extension | `Threading.Material.theorem_1_3`, `Threading.Material.theorem_1_3_partition` |
| §1 | Theorem 1.3, $\check H^2(ω₃,B_d)≠0$ in the two-step extension, given the ground-model coefficient presentation, and $¬\mathrm{PH}_2(ω₃)$ over an $ω$-closed ground | `Threading.Material.cech_two_aleph_three`, `Threading.Material.cech_two_of_closedOmega` |
| §7 | Lemma 7.4, the first lift and the master condition from the weakly compact cardinal | `Threading.Material.intrinsic_collapse_master` |
| §7 | Lemma 7.4, countable closure of the two-step order and the name for the second generic filter | `Threading.Material.intrinsic_collapse_closed_iteration`, `Forcing.NameIteration.genericName_secondFilter` |
| §7 | Lemma 7.4, the elementary embedding forced over the two-step extension | `Threading.Material.intrinsic_collapse_embedding` |
| §7 | Lemma 7.4, the two generic lifts and the elementary embedding forced at the master condition | `Threading.Material.lifting_diagram`, `Threading.Material.forced_second_lift` |
| §7 | Lemma 7.5, nontriviality for both coefficient projections with nice names | `Threading.projections_nontrivial`, `Threading.CoefficientName.not_trivializes_genericTwo` |
| §8 | Proposition 8.1, the full-support iteration, dense-suborder isomorphism (8.1), and distributivity | `Threading.ordinal_iteration_equivalence`, `Threading.Material.proposition_8_1` |
| §8 | The generic family in $M[G]$ and its trivializer in $M[G][T]$ | `Threading.Material.generic_nontrivial_then_trivial` |
| §8 | Corollary 8.2 in the model of Eskew–Hayut, Theorem 56 | `Extraction.corollary_8_2_in_ideal_model` |
| §8 | Corollaries 8.4 and 8.6, the product partition hypotheses | `Partition.ph_one_prod`, `Partition.tukey_countable_product`, `Partition.ph_countable_product` |
| §8 | Corollary 8.4 in the extension by the two collapses | `Levy.smallCollapse_preservation`, `Levy.corollary_8_4`, `Levy.corollary_8_4_aleph` |
| §8 | Corollary 8.5, the upper consistency bound and $¬□(ℵ₂) ∧ ¬□(ℵ₅)$ | `Levy.corollary_8_5_upper`, `Square.corollary_8_5_no_square` |
| §8 | Corollary 8.6 and equation (8.2) for the first right derived inverse limit in the same extension | `Roos.h1EquivLimOne`, `Roos.sumLimOneEquiv`, `Levy.corollary_8_6`, `Levy.corollary_8_6_aleph` |
| §8 | Power Set and the cardinal arithmetic of the first collapse in Corollary 8.4 | `Levy.extension_powerSet`, `Levy.strongLimitIn_extension`, `Levy.smallCollapse_cardinalArithmetic` |

In §6.1, `Partition.PH P n C` is `PH_n(P, |C|)`. A tuple is a list of length
`1 ≤ length ≤ n + 1`, with repetitions. The order on tuples is `List.Sublist`.
A coloring is a function `(Fin (n + 1) → P) → C`. For nonempty `P` and empty
`C`, the type of colorings is empty. The universes of `P`, `Q`, and `C` are independent.

In Lemma 8.3 the color set on `Q` is `(Fin (n + 1) → P) → C`.
Its cardinality is `|C| ^ |P^{n+1}|`. Lemma 8.3 holds for every color set and
every pair of preorders with the two partition hypotheses. Corollary 6.2 quantifies over
every subset of `B` of cardinality less than `κ`, including the empty set.

In §4, `κ.ord.toType` has order type the initial ordinal of `κ`.
`Extraction.pairEquivFinset` identifies unordered pairs of distinct vertices with the
two-element subsets. In `Ideal.ClosedDense`, each descending ω-sequence in the dense
family has a lower bound in the family under inclusion. In `Ideal.Normal`, the ideal is
closed under diagonal unions.

Countable completeness and null singletons suffice in Lemma 4.2. Lemma 4.3 gives
`I.Null (exceptional I c i B F)` for every finite `F`. In Theorem 4.4, `isClub_finiteClosurePoints` gives the club of closure points of the coding
bijection. Normality gives `κ ∖ C ∈ I` and the null diagonal union of the exceptional sets.
Let `B = ⋃ n, B n`. Theorem 4.4 gives `X ⊆ B` and `B ∖ X ∈ I`.

In Theorem 4.1, the same `i, X` give $|\Gamma_i^X(F)|=\kappa$ and, when `I` is normal,
$\Gamma_i^X(F)\in I^+$. In particular, $\Gamma_i^X(\varnothing)=X$. For `Extraction.common_neighbors_normal` and
`Extraction.common_neighbors`, the cardinal hypothesis is $ℵ₀<κ$.
In Propositions 2.1–2.2 the deletion ideal is transported along
`Extraction.increasingEnumeration`. In Lemma 6.5 an `n`-family at coordinate
`ξ` is a function on increasing `n`-tuples above `ξ`. Let `B` be the ultrapower of the coefficient group `A` in the proof.
The error bound in `B` is the same `N`. The induction is in `B/A`. The result holds for any nonempty linear
order without a maximum.

In §2 the graph is a forcing name, and `Name.ForcesMem` is atomic forcing for
recursive names. In Lemmas 2.3 and 2.5, suppose a condition forces a ground graph
of size at most λ to be a subset of the named graph. By (2.1), the common
neighborhood of the ground graph is stationary. Lemma 2.4 includes all intersections
of fewer than κ sets below the chosen condition. In Lemma 5.5 the internal
subsets and sequences are ZF sets. `Forcing.local_extraction` gives the result for a countably closed model of ZFC⁻.
The ordinal pairing and the finite-subset coding bijection are in the model.
Lemma 5.2 gives the same subsets of κ in the two generic extensions.
`Forcing.SetFormula.PosetIn.definesForcing` and `PosetIn.forcingTheorem`
give definability and the truth lemma for every formula in the language of membership
over a transitive model of ZFC⁻. `PosetIn.extension_zfc` gives ZFC⁻ with Collection in the generic extension.
For a well-founded normal ultrapower, `normalEmbedding_fixed`, `normalEmbedding_moved`,
and `normalEmbedding_represent` give the critical point and representation of each element.
`SetFormula.GenericLift.ofGenerics` gives the elementary lift. For a product factorization,
the lift agrees with the ground embedding and sends $G$ to $H$.
In Lemma 3.1(2), `hereditary_val_in_model` gives the internal hereditary bound
by well-founded recursion on the subname relation. `ZFCMinus.collapse_graph_mem`
gives the collapse graph by Collection and Separation in the transitive model.
`OrdinalPairing.graph_mem` gives the ordinal pairing in the model.
`Forcing.niceRestriction_hereditary` gives the ground hereditary bound for the canonical
subset names. `hereditary_model` gives ZFC⁻ with Collection in the ground hereditary sets.
The equality in Lemma 3.1(2) holds with the hereditary bound indexed by the ground ordinal κ.
When κ remains a cardinal, the bound gives $H(κ^+)$ in the extension.
For the single-name assertion, `ForcedHereditary` is the forcing relation for the
membership formula defining $H(κ^+)$. For each ordinal label and condition the proof
chooses one active subname. Recursion on names gives the hereditary bound, and antichain
mixing gives equality at the top condition.
In Lemma 3.3, `Levy.Cut.iso` gives restriction and union at the cut κ. Its graph is in N.
In `hereditary_conditions` the forcing is the union of its bounded stages below κ.
`Levy.Embedding.lift` gives (3.4) for G generic over both M and N and H generic over N[G].
`Levy.ofUltrapower` gives the elementary embedding from the well-founded ultrapower.
`Levy.chainCondition` gives the κ-chain condition for the ground collapse.
`Levy.groundClosed` and `Levy.decide_short_sequence` give $<ν$-closure and
simultaneous decisions for fewer than ν names for elements of a ground set.
`Levy.genericSurjection` gives in the extension a surjection from ν onto
each nonempty ordinal in the interval of the collapse.
`Levy.forces_regular_endpoints` gives regularity of both checked ordinals.
`Levy.regular_successor_in_extension` gives regularity and $κ=ν^+$ in V[G].
In §5, the ideal is the kernel of the Boolean values in the tail forcing.
`Forcing.BooleanLift.stationary_extraction` gives a set in V[G] whose finite
common neighborhoods meet every club of κ in V[G], for a coloring in M[G].
`Levy.stationary_of_ramsey_models` gives the conclusion for every coloring in V[G]
from the model selection in Definition 3.2(2), regularity of κ and ν, and
membership of the full collapse in $H_{κ^+}^V$.
`Levy.hereditary_ground_of_sequences` gives the last hypothesis from the
strong limit property in V and membership in V of the ordinal sequences of length less than ν into κ.
In Proposition 8.1 the product has full support. The first coordinate is
distinguished and the other coordinates form a type of cardinality less than κ.

In Theorem 6.6 the signed subdivision and chain homotopy satisfy (6.4)–(6.5).
For the cover by initial segments with finitely supported sections,
`Coherence.Cech.classHom` sends a coherent $n$-family $Φ$ to $[dΦ]$.
Its kernel is the group of trivial families, and it is surjective in every positive degree.
Assume the partition hypothesis in degree $n>0$. For every open cover and every
$n$-cocycle with locally constant coefficients, `Coherence.CoverCech.exact_on_refinement`
gives a primitive on an open refinement. Thus, the Čech cohomology group is zero.
Integration gives a split injection from the finite-support group into the Čech group with locally
constant coefficients, with the jump homomorphism as retraction. In §7 the injection gives
the degree-two nonvanishing assertion for every nonzero abelian group in the ambient generic extension.
For (8.2), `Roos.bounded_support_of_ph` gives a cohomologous one-cocycle with uniformly finite support.
Restriction to each coordinate and the cocycle equation give the inverse of the canonical map
on degree-one Roos cohomology. `Roos.h1EquivLimOne` identifies the Roos group with the first right derived inverse limit.
The map in (8.2) is induced by the projections and the inclusions of the summands on injective resolutions.
`Roos.ResolutionComparison.naturality` gives its action on Roos classes.
In the ambient generic extension, the assertions for all colorings in Theorems 1.1–1.2
are forced at the top condition. Every condition is in a generic filter giving the same extension.
For Theorem 1.3, the two-step extension gives (1.1) and nonzero Čech cohomology for every nonzero coefficient group.
`Threading.GroupIn.coefficients_mem` gives the coefficient group and its subtraction table in the transitive ground.
In Proposition 8.1, if the approximation extension is the ambient model, each full-support
power $T(Φ)^η$ for $0<η<κ$ is $<κ$-distributive and preserves the regularity of $κ$.
For every uncountable cardinal $κ$, `Square.Jensen.level_eq_godel_ord` gives
$J_κ=L_κ$, and `Square.Jensen.mem_level_iff_hereditary` gives $J_κ=H_κ∩L$.

`Square.Jensen.aux_omega_mul` gives $S_{ωα}=J_α$.
`Square.Jensen.Auxiliary.realize_in_level` gives the uniform Σ₁ definition of the auxiliary hierarchy in $J_α$.

In Jensen’s Lemma 2.4, `Square.Jensen.CanonicalOrder.wellOrder` gives the canonical well-order of each $J_α$.
`Square.Jensen.CanonicalOrder.predecessors_iff` gives the uniform Σ₁ definition of its initial segments.
`Square.Jensen.PredicateDelta.uniformize` gives Σ₁ uniformization over $(J_α,∈,A)$.
`Square.Jensen.Skolem.skolem` gives a partial Σ₁ Skolem function for each amenable $(J_α,∈,A)$.
For every transitive $a$ and every Σ₁-elementary $j:a→J_α$, `Square.Jensen.SigmaOneElementary.condensation` gives $a=J_β$ for some $β$.
`Skolem.WitnessClosed.condensation` gives the collapse of a Σ₁ Skolem hull in $(J_α,∈,A)$ and its induced predicate.
`Skolem.image_eq_level` gives $\operatorname{Hull}_{Σ₁}(S)=J_β$ for a nonempty transitive $S⊆J_α$ closed under ordered pairs.
`OrdinalPairs.enumeration` gives a surjection $ωα→(ωα)^2$ with a $Σ₁$ graph and parameters in $J_α$.
`Square.Jensen.levelEnumeration` gives a surjection $ωα→J_α$ with a $Σ₁$ graph and parameters in $J_α$.
`Square.Jensen.strongAdmissible_iff` gives the three conditions in Jensen's Lemma 2.13 for $α>0$.
`Square.Constructible.wellOrder` gives a constructible ordinal enumeration of every constructible set.

In Jensen's hierarchy, `Square.Jensen.universeJ_eq_universeL` gives $J=L$, and `Square.Jensen.ordinal_mem_level` gives $\mathrm{Ord}∩J_α=ωα$.
`Square.ElementaryLimit.collapse_top` gives $j_i(θ_i)=\sup_j θ_j$ in the transitive direct limit.
`Square.Jensen.exists_level_of_elementarilyEquivalent` gives a J-level for the transitive
collapse of the elementary direct limit. `Square.ElementaryLimit.witness_in_L` gives the common witness in $L$.
`Square.Jensen.no_thread_of_elementary_maps` gives the absence of a thread from the coherent
sequence and elementary maps in Jensen's construction.
`Square.Jensen.least_witness_collapse` gives the least witness after collapse.
`Square.Jensen.Hull.hull_least` gives the least elementary hull with transitive intersection with α.
`Square.Jensen.WitnessHulls.limit` gives the elementary collapse and coherent club row at each limit point.
For Corollary 8.2 the hypothesis in Lean is the existence of the ideals in the Eskew–Hayut model.
For the lower bound in Corollary 8.5, `Square.corollary_8_5_regular_no_square` gives regularity
of $ω₂$ and $ω₅$ in $L$ and failure of square at both ordinals in $V$.

-/

#print axioms Partition.ph_of_tukey
#print axioms Partition.ph_finite
#print axioms Partition.PH.prod
#print axioms Partition.PH.prod_cardinal
#print axioms Partition.card_pair_colorings
#print axioms Partition.ph_one_prod
#print axioms Partition.tukey_countable_product
#print axioms Partition.ph_countable_product
#print axioms Extraction.exists_frequentSeq
#print axioms Extraction.exceptional_null
#print axioms Extraction.normal_extraction
#print axioms Extraction.common_neighbors_normal
#print axioms Extraction.extract_of_frequentSeq
#print axioms Extraction.common_neighbors
#print axioms Extraction.common_neighbor_extraction
#print axioms Extraction.common_neighbor_extraction_finset
#print axioms Extraction.gamma_empty

#print axioms Levy.realize_validF
#print axioms Levy.Valid.split
#print axioms Levy.Valid.union
#print axioms Levy.ofUltrapower
#print axioms Levy.lemma_3_3
#print axioms Levy.Embedding.booleanLift
#print axioms Levy.chainCondition
#print axioms Levy.groundClosed
#print axioms Levy.decide_short_sequence
#print axioms Levy.genericSurjection
#print axioms Levy.successor_in_extension
#print axioms Levy.forces_regular_endpoints
#print axioms Levy.regular_successor_in_extension
#print axioms Levy.ground_mem_iff_sequences
#print axioms Levy.hereditary_ground_of_sequences
#print axioms Levy.hereditary_in_hereditary
#print axioms Levy.Embedding.generic_target
#print axioms Levy.stationary_of_ultrapower
#print axioms Levy.hereditary_coloring
#print axioms Levy.RamseyModel.wellFounded
#print axioms Levy.stationary_of_ramsey_models
#print axioms Levy.closedSequences_alephOne
#print axioms Levy.Embedding.separative_tail
#print axioms Forcing.SetFormula.ZFCMinus.ofElementary
#print axioms Forcing.BooleanLift.completeOnSequences
#print axioms Forcing.BooleanLift.diagonal_null
#print axioms Forcing.BooleanLift.club_compl_null
#print axioms Forcing.BooleanLift.null_indices
#print axioms Forcing.BooleanLift.principal
#print axioms Forcing.BooleanLift.closure
#print axioms Forcing.BooleanLift.closedDense
#print axioms Forcing.BooleanLift.extraction
#print axioms Forcing.BooleanLift.stationary_extraction
#print axioms Forcing.BooleanLift.stationary_restriction
#print axioms Forcing.BooleanLift.stationaryPattern
#print axioms Forcing.exists_lifted_color_name
#print axioms Forcing.exists_lifted_color_function
#print axioms Forcing.decide_lifted_restriction
#print axioms Forcing.SetFormula.forces_modelNames_iff
#print axioms Forcing.ForcedEmbedding.assigned_iff_lifted
#print axioms Forcing.stationaryPattern_of_forced_embedding
#print axioms Forcing.BooleanLift.seedValue_eq
#print axioms Forcing.BooleanLift.quotientEmbedding

#print axioms Partition.ph_one_of_common_neighbors
#print axioms Partition.ph_one_of_fcn
#print axioms Partition.ph_one_of_stationary_pattern
#print axioms Extraction.closedDense_of_quotient

#print axioms Extraction.image_enumeration_null
#print axioms Extraction.diameter_two
#print axioms Extraction.diameter_four
#print axioms Extraction.extraction_on_subalgebra
#print axioms Coherence.d_d
#print axioms Coherence.exists_ultrapower_primitive
#print axioms Coherence.trivial_of_bounded_errors

#print axioms Descent.exists_cover_names
#print axioms Descent.descend_cover_names
#print axioms Descent.stationaryPattern_of_name
#print axioms Forcing.forcesMem_restriction
#print axioms Forcing.card_subsetNames_le
#print axioms Forcing.exists_small_restriction
#print axioms Forcing.exists_small_mix
#print axioms Forcing.hereditarySize_val
#print axioms Forcing.extension_transitive
#print axioms Forcing.small_name_of_generic_values
#print axioms Forcing.SetFormula.generic_truth
#print axioms Forcing.SeedSystem.principal_in_range
#print axioms Forcing.SeedSystem.principal_in_range_of_ultrapower
#print axioms Extraction.InternalSets.NormalMUltrafilter.ultrapower_of_closedOmega
#print axioms Forcing.SeedSystem.localIdealProperties
#print axioms Forcing.SeedSystem.closedDense
#print axioms Forcing.SeedSystem.extraction
#print axioms Forcing.AtomicGeneric.eq_iff
#print axioms Forcing.AtomicGeneric.mem_iff
#print axioms Forcing.same_subsets_generic_extensions
#print axioms Extraction.InternalSets.extraction_for_internal_sets
#print axioms Extraction.InternalSets.same_hereditary
#print axioms Coherence.Chains.boundary_subdivision
#print axioms Coherence.Chains.boundary_homotopy
#print axioms Coherence.Chains.subdivision_flags
#print axioms Coherence.bounded_correction_of_ph
#print axioms Coherence.trivial_of_ph
#print axioms Threading.addLast_coherent_iff
#print axioms Threading.trivializes_iff_difference
#print axioms Threading.exists_coherent_extension
#print axioms Threading.Thread.countably_closed
#print axioms Threading.Paired.closedBelow
#print axioms Threading.Approx.distributive
#print axioms Threading.Paired.separative
#print axioms Threading.Paired.cardinal
#print axioms Threading.Paired.projection_lift
#print axioms Threading.Thread.quotientIso
#print axioms Threading.genericQuotientIso
#print axioms Threading.thread_union
#print axioms Threading.Approx.productIso
#print axioms Threading.triviality_of_map
#print axioms Threading.exists_nontrivial_omegaOne
#print axioms Threading.GraphName.exists_violation
#print axioms Threading.GraphName.violations_dense
#print axioms Threading.GraphName.not_trivializes_genericTwo
#print axioms Threading.threadPowerIso
#print axioms Threading.powerOverEmbedding_dense
#print axioms Threading.differenceProduct_distributive
#print axioms Threading.threadsAtHeight_distributive
#print axioms Collapse.paired_collapse_equivalence

#print axioms Forcing.SetFormula.replacement
#print axioms Forcing.SetFormula.ZFCMinus.checkCode_mem
#print axioms Forcing.SetFormula.ZFCMinus.collapse_graph_mem
#print axioms Forcing.SetFormula.hereditary_val_in_model
#print axioms Forcing.hereditaryExtension_eq
#print axioms Forcing.Elementary.criticalLift
#print axioms Forcing.SetFormula.PosetIn.lift
#print axioms Forcing.SetFormula.PosetIn.lift_val
#print axioms Forcing.SetFormula.PosetIn.lift_ground
#print axioms Forcing.SetFormula.PosetIn.lift_generic
#print axioms Threading.Paired.inIteration_dense
#print axioms Threading.iteration_collapse_equivalence
#print axioms Threading.master_condition
#print axioms Threading.projections_nontrivial
#print axioms Threading.CoefficientName.not_trivializes_genericTwo
#print axioms Threading.iteration_power_equivalence
#print axioms Threading.iteration_power_distributive

#print axioms Forcing.SetFormula.ZFCMinus.separationReplacement
#print axioms Forcing.SetFormula.PosetIn.niceRestriction_mem
#print axioms Forcing.SetFormula.hereditary_of_subset
#print axioms Threading.cyclic_projection_nontrivial
#print axioms Threading.nontrivial_all_coefficients

#print axioms Forcing.SetFormula.OrdinalPairing.graph_mem
#print axioms Forcing.SetFormula.PosetIn.definesForcing
#print axioms Forcing.SetFormula.PosetIn.forcingTheorem
#print axioms Forcing.SetFormula.PosetIn.extension_separation
#print axioms Forcing.SetFormula.PosetIn.extension_collection
#print axioms Forcing.niceRestriction_hereditary
#print axioms Forcing.same_subsets_forcing
#print axioms Forcing.SetFormula.normalEmbedding_fixed
#print axioms Forcing.SetFormula.normalEmbedding_moved
#print axioms Forcing.SetFormula.normalEmbedding_represent
#print axioms Forcing.SetFormula.GenericLift.ofGenerics
#print axioms Forcing.GenericOver.product
#print axioms Forcing.ProductFactorization.null_indices
#print axioms Forcing.ProductFactorization.principal
#print axioms Forcing.ProductFactorization.extraction

#print axioms Forcing.SetFormula.ZFMinus.wellOrder_of_cover
#print axioms Forcing.SetFormula.PosetIn.extension_zfc
#print axioms Forcing.local_extraction

#print axioms Forcing.SetFormula.hereditary_model
#print axioms Forcing.SetFormula.realize_isHereditary
#print axioms Forcing.exists_small_name_of_forced_hereditary
#print axioms Forcing.elementary_hereditary_extension
#print axioms Forcing.positive_stationary_of_elementary
#print axioms Forcing.SetFormula.weaklyAmenable_iff_sameSubsets
#print axioms Forcing.ProductFactorization.closedDense
#print axioms Forcing.ProductFactorization.stationary_extraction

#print axioms Extraction.frequentSeq_of_closedBelow
#print axioms Extraction.common_neighbors_of_closedBelow
#print axioms Extraction.corollary_8_2_in_ideal_model
#print axioms Levy.chainCondition_in
#print axioms Levy.powerlt_of_ordinalSequences
#print axioms Forcing.SetFormula.PosetIn.sequence_mem_of_internallyClosed
#print axioms Forcing.SetFormula.GroundUltrapower.target_mem
#print axioms Levy.theorem_1_1_in_generic_extension
#print axioms Levy.theorem_1_2_in_generic_extension
#print axioms Coherence.Cech.quotientEquiv
#print axioms Coherence.Cech.class_eq_zero_iff
#print axioms Coherence.Cech.subsingleton_of_ph
#print axioms Threading.nontrivial_cech_all_coefficients

#print axioms Coherence.CoverCech.existsUnique_desc
#print axioms Coherence.CoverCech.exact_on_refinement
#print axioms Coherence.CoverCech.ordinal_subsingleton_of_ph
#print axioms Roos.bounded_support_of_ph
#print axioms Threading.not_forces_trivializer
#print axioms Threading.generic_projection

#print axioms Extraction.isClub_finiteClosurePoints
#print axioms Roos.sumH1Equiv
#print axioms Roos.corollary_8_6_roos

#print axioms Threading.generic_nontrivial_all_coefficients

#print axioms Coherence.CoverCech.jumpHom_integralHom
#print axioms Threading.generic_nontrivial_all_coefficients_univ
#print axioms Threading.nontrivial_ordinalCech_two
#print axioms Threading.generic_nontrivial_ordinalCech

#print axioms Roos.h1EquivLimOne
#print axioms Roos.ResolutionComparison.naturality
#print axioms Roos.sumLimOneEquiv_apply
#print axioms Roos.corollary_8_6
#print axioms Levy.extension_powerSet
#print axioms Levy.strongLimitIn_extension
#print axioms Levy.smallCollapse_cardinalArithmetic
#print axioms Forcing.DenseIso.extension_eq
#print axioms Threading.material_master_mem

#print axioms Levy.Neighborhood.realize_principle
#print axioms Levy.theorem_1_1_forcing_condition
#print axioms Levy.theorem_1_2_forcing_condition
#print axioms Threading.Material.second_lift
#print axioms Levy.extension_enumeration

#print axioms Levy.generic_through_condition
#print axioms Levy.theorem_1_1_forces
#print axioms Levy.theorem_1_2_forces
#print axioms Threading.Material.lifting_diagram
#print axioms Threading.Material.master_closed
#print axioms Levy.WeaklyCompactIn.small_extension
#print axioms Levy.smallCollapse_preservation
#print axioms Levy.corollary_8_4
#print axioms Levy.corollary_8_6

#print axioms Levy.preparation_preservation
#print axioms Levy.corollary_8_4_aleph

#print axioms Levy.corollary_8_5_upper
#print axioms Partition.corollary_8_5_coordinates
#print axioms Levy.corollary_8_6_aleph
#print axioms Forcing.ForcedEmbedding.ofMaster
#print axioms Forcing.ForcedEmbedding.stationaryPattern_countable
#print axioms Threading.Material.forced_second_lift

#print axioms Forcing.SetFormula.PosetIn.sequence_mem_of_distributive
#print axioms Forcing.SetFormula.hereditarySets_univ
#print axioms Levy.WeaklyCompactIn.weakModel_two_extensions
#print axioms Levy.smallPower_hereditary
#print axioms Levy.boundedPower_hereditary
#print axioms Levy.powerlt_two_extensions
#print axioms Threading.Material.hereditary_internalConditions
#print axioms Threading.Material.collapse_model
#print axioms Threading.Material.collapse_counting
#print axioms Levy.Embedding.dense_isomorphism
#print axioms Threading.Material.auxiliary_lift
#print axioms Square.not_onLimits_of_ph_one
#print axioms Square.corollary_8_5_no_square


#print axioms Threading.Material.internalApprox_noNewSequences
#print axioms Threading.Material.intrinsic_collapse_generic
#print axioms Threading.Material.intrinsic_collapse_ultrapower
#print axioms Threading.GroupIn.ordinal_presentation
#print axioms Threading.Material.AuxiliaryModel.dense_isomorphism
#print axioms Threading.Material.AuxiliaryModel.first_lift
#print axioms Threading.Material.named_first_lift
#print axioms Forcing.GenericFilterName.filterName_in_model
#print axioms Levy.Embedding.check_mem_namedProduct
#print axioms Threading.Material.auxiliary_relative_forced_lift
#print axioms Threading.Material.cech_two_in_extension
#print axioms Threading.Material.cech_two_after_collapse
#print axioms Threading.Material.cech_two_aleph_three
#print axioms Forcing.SetFormula.GroundUltrapower.closed_in_ground
#print axioms Levy.Embedding.named_coordinate_mem
#print axioms Threading.Material.cech_two_of_closedOmega
#print axioms Forcing.PartialProduct.readName_in_product
#print axioms Forcing.PartialProduct.niceName_in_namedProduct

#print axioms Threading.Material.intrinsic_collapse_master
#print axioms Threading.Material.master_forced_mem
#print axioms Threading.Material.master_forced_below

#print axioms Threading.Material.intrinsic_collapse_closed_iteration
#print axioms Forcing.NameIteration.genericName_secondFilter
#print axioms Forcing.NameIteration.image_mem_secondFilter

#print axioms Forcing.ForcedEmbedding.GenericName.forcing_theorem

#print axioms Forcing.ForcedEmbedding.liftGeneric

#print axioms Threading.Material.intrinsic_collapse_embedding
#print axioms Threading.Material.AuxiliaryModel.named_second_lift

#print axioms Threading.Material.theorem_1_3_in_generic_extension
#print axioms Threading.Material.theorem_1_3_of_closedOmega
#print axioms Threading.GroupIn.coefficients_mem
#print axioms Threading.Material.theorem_1_3
#print axioms Threading.Material.theorem_1_3_partition
#print axioms Threading.Material.generic_trivializer

#print axioms Threading.Material.generic_nontrivial_then_trivial
#print axioms Threading.ordinal_iteration_equivalence
#print axioms Threading.Material.proposition_8_1
#print axioms Square.no_thread_of_bounded_orderType
#print axioms Square.IsThread.chain_of_regressive_off
#print axioms Square.ElementaryLimit.collapse_val
#print axioms Square.ElementaryLimit.collapse_top
#print axioms Square.ElementaryLimit.collapse_inter
#print axioms Square.Jensen.ordinal_mem_level
#print axioms Square.Jensen.rank_level
#print axioms Square.Jensen.mem_Def_iff_rud
#print axioms Square.Constructible.elementary_levels
#print axioms Square.Constructible.zfMinus
#print axioms Square.Constructible.powerSet
#print axioms Square.Jensen.rud_subset_universeL
#print axioms Square.Constructible.corollary_8_5_regular_no_square

#print axioms Square.Jensen.realize_rudF
#print axioms Square.Jensen.level_mem_universeL
#print axioms Square.Jensen.exists_level_of_elementarilyEquivalent
#print axioms Square.ElementaryLimit.witness_in_L
#print axioms Square.Jensen.no_thread_of_elementary_maps

#print axioms Square.Jensen.least_witness_collapse
#print axioms Square.Jensen.regular_in_succ_iff
#print axioms Square.Jensen.Expression.finite_level_presentation
#print axioms Square.Jensen.Hull.hull_least

#print axioms Square.Jensen.WitnessHulls.club
#print axioms Square.Jensen.WitnessHulls.limit

#print axioms Square.Jensen.no_thread_of_witnessHulls

#print axioms Square.Jensen.godel_level_mem
#print axioms Square.Jensen.universeJ_eq_universeL

#print axioms Square.Jensen.mem_level_iff_hereditary
#print axioms Square.Jensen.level_eq_godel_ord

#print axioms Square.Jensen.aux_omega_mul
#print axioms Square.Jensen.Auxiliary.graph_mem
#print axioms Square.Jensen.Auxiliary.realize_in_level

#print axioms Square.Jensen.Auxiliary.order_below
#print axioms Square.Jensen.CanonicalOrder.wellOrder
#print axioms Square.Jensen.CanonicalOrder.predecessors_iff

#print axioms Square.Jensen.Uniformization.uniformize
#print axioms Square.Constructible.wellOrder
#print axioms Square.Constructible.zfcMinus

#print axioms Square.Jensen.PredicateDelta.uniformize
#print axioms Square.Jensen.SigmaOneElementary.condensation
#print axioms Square.Jensen.Skolem.universal_index
#print axioms Square.Jensen.Skolem.skolem
#print axioms Square.Jensen.Skolem.value_eq_some
#print axioms Square.Jensen.Skolem.witnessClosed
#print axioms Square.Jensen.Skolem.WitnessClosed.condensation
#print axioms Square.Jensen.Skolem.image_condensation
#print axioms Square.Jensen.Skolem.image_eq_level
#print axioms Square.Jensen.Projection.allAmenable_iff_no_bounded_surjection
#print axioms Square.Jensen.Projection.allAmenable_iff
#print axioms Square.Jensen.OrdinalPairs.sigma_pairing
#print axioms Square.Jensen.Skolem.image_ordinals
#print axioms Square.Jensen.Skolem.enumerationDef
#print axioms Square.Jensen.Skolem.enumeration_total
#print axioms Square.Jensen.Skolem.enumeration_onto
#print axioms Square.Jensen.OrdinalPairs.enumeration
#print axioms Square.Jensen.OrdinalPairs.Enumeration.inverse_mem
#print axioms Square.Jensen.levelEnumeration
#print axioms Square.Jensen.LevelEnumeration.graph_mem
#print axioms Square.Jensen.Projection.allAmenable_iff_no_ordinal_projection
#print axioms Square.Jensen.strongAdmissible_iff
