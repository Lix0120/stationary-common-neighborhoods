# Theorem statements

Xiang Li, *Stationary common-neighborhood properties and partition hypotheses*, §§1–8. The numbering is from arXiv v3. [Paper](https://arxiv.org/html/2609.25092v3)

Let $`\kappa`$ be regular uncountable. For $`c:[\kappa]^2\to\lambda`$, let $`\Gamma_i^X(F)`$ be the set of common neighbors of $`F`$ in $`X`$ in color $`i`$. Equation (1.1) says that for every $`F\in[B]^{<\kappa}`$, there are stationarily many $`z\in B`$ for which $`\Gamma_i^B(\{x,z\})`$ is stationary for every $`x\in F`$. [Equation (1.1) in Lean](StationaryPH/Stationary.lean#L199)

## §1. The results

**Theorem 1.1.** Suppose $`\kappa`$ is weakly compact and $`\nu<\kappa`$ is regular uncountable. In the $`\operatorname{Coll}(\nu,{<}\kappa)`$-extension, $`\kappa=\nu^+`$ and every coloring into an infinite $`\lambda<\nu`$ has $`B,i`$ as in (1.1). Lean gives the cardinal and coloring conclusions for a ground model $`V`$ and a generic $`G`$ under the hypothesis that $`V[G]`$ is the ambient universe. The declaration at the top condition also assumes a generic $`G`$ with the same property. [Generic extension](StationaryPH/Levy/WeakCompactExtension.lean#L84) · [Top condition](StationaryPH/Levy/PartitionTop.lean#L32)

**Theorem 1.2.** For $`T^{\kappa^+}_{\omega_1}`$-Ramsey $`\kappa`$, the same collapse gives $`\kappa=\nu^+`$ and $`\mathrm{SFCN}_\omega(\kappa)`$. The Lean conclusions include stationarity of $`X`$ and of every $`\Gamma_i^X(F)`$ for finite $`F\subseteq X`$. Both declarations have the ambient-universe hypothesis of Theorem 1.1. [Generic extension](StationaryPH/Levy/RamseyExtension.lean#L79) · [Top condition](StationaryPH/Levy/PartitionTop.lean#L46)

**Theorem 1.3.** Relative to a weakly compact cardinal, the paper gives a model with (1.1) for every countable coloring at $`\omega_3`$ and $`\check H^2(\omega_3,A_d)\ne0`$ for every nontrivial abelian group $`A`$. Lean gives both conclusions in the same two-step extension, given both generic filters and equality of the final extension with the ambient universe. The relative-consistency implication remains open in Lean. [Theorem](StationaryPH/Iteration/CoefficientPresentation.lean#L49) · [Hypotheses on the extension](StationaryPH/Iteration/CechExtension.lean#L88)

## §2. Stationary patterns and four-edge paths

**Proposition 2.1.** For $`I\supseteq NS_\kappa`$, positivity of every finite common neighborhood gives diameter at most two after each deletion in $`I_X`$. The Lean conclusion includes $`\kappa`$ surviving vertices. [Proposition](StationaryPH/Connectivity.lean#L74) · [Deletions](StationaryPH/Connectivity.lean#L54)

**Proposition 2.2.** Equation (1.1) gives diameter at most four after every deletion in $`(NS_\kappa)_B`$. [Proposition](StationaryPH/Connectivity.lean#L113)

For Lemmas 2.3–2.5, let $`\lambda<\kappa`$ be infinite. Suppose $`\theta^{<\lambda}<\kappa`$ for every infinite $`\theta<\kappa`$ and $`Q`$ is $`<\lambda^+`$-closed.

**Lemma 2.3.** Under the closure hypothesis, the totality and ground-model restriction clauses of (2.1) suffice in Lean. The conclusion gives a condition $`p`$, a ground-model stationary $`A`$, names for a cover of $`A`$ at $`p`$, and common neighbors in each ground-model club as in (2.2). [Lemma and forcing clauses](StationaryPH/Descent/Names.lean#L65)

**Lemma 2.4.** A forced cover of a ground-model stationary set $`A`$ gives $`p,i`$ with $`\bigcap_{q\in D}U_i(q)`$ stationary for each $`D`$ of size $`<\kappa`$ below $`p`$. Lean allows any initial condition forcing the cover. [Lemma](StationaryPH/Descent/Names.lean#L83)

**Lemma 2.5.** Under the closure and cardinal arithmetic hypotheses of §2, the clauses of (2.1) give (1.1) in the ground model. [Lemma](StationaryPH/Descent/Names.lean#L96)

## §3. The collapse and lifted embeddings

**Lemma 3.1.** Let $`\kappa`$ be infinite and $`P,S\in H(\kappa^+)`$. Part (1) gives at most $`2^\kappa`$ hereditarily small names for all restrictions to the ground set $`S`$. Part (2) identifies the evaluations of small names with the sets of hereditary size at most $`\kappa`$ in the extension. The bound uses the ground ordinal $`\kappa`$ and gives $`H(\kappa^+)`$ when $`\kappa`$ remains a cardinal. A name forced to have the hereditary bound is forced equal to one small name. [Part (1)](StationaryPH/Forcing/HereditarySize.lean#L96) · [Part (2)](StationaryPH/Forcing/HereditaryExtension.lean#L221) · [Equality at the top condition](StationaryPH/Forcing/SmallNameTheorem.lean#L98)

**Definition 3.2.** Lean uses the weak-model and ultrafilter characterizations. For weak compactness the weak $`\kappa`$-models are closed in $`V`$ under sequences of length $`<\kappa`$, as in the characterization cited after Definition 3.2. For the Ramsey hypothesis the weak $`\kappa`$-models are countably closed in $`V`$ and the ultrafilter is weakly amenable. [Weak compactness](StationaryPH/Levy/WeakCompactExtension.lean#L29) · [Ramsey hypothesis](StationaryPH/Levy/RamseyExtension.lean#L13) · [Weak amenability](StationaryPH/WeakAmenability.lean#L212)

**Lemma 3.3.** The well-founded ultrapower gives the ground and tail factors of $`j(\operatorname{Coll}(\nu,{<}\kappa))`$, the order isomorphism in $`N`$, internal closure of the tail, and the lifted embedding. The hereditary-size calculation uses inaccessibility of $`\kappa`$. [Factorization](StationaryPH/Levy/Theorem.lean#L62) · [Lift](StationaryPH/Levy/Lift.lean#L99)

**Lemma 3.4.** Under the paper’s preservation hypothesis, the inclusion of $`M[G]`$ in $`H(\kappa^+)^{V[G]}`$ is elementary. If the ideal contains complements of internal clubs, every positive set is stationary in the extension. [Elementarity](StationaryPH/Forcing/HereditaryReflection.lean#L11) · [Stationarity](StationaryPH/Forcing/HereditaryReflection.lean#L31)

**Lemma 3.5.** From the forced elementary embedding Lean gives a name for $`f:\kappa\to\lambda`$ and the stationarity clause for every ground restriction. Under the closure hypothesis, conditions deciding each named restriction of size at most $`\lambda`$ are dense. The declarations give the clauses of (2.1) separately. [Name](StationaryPH/Forcing/LiftedName.lean#L34) · [Restrictions](StationaryPH/Forcing/LiftedName.lean#L86)

## §4. Common-neighbor extraction

**Theorem 4.1.** Let $`I`$ be a proper uniform $`\kappa`$-complete ideal whose positive sets have a countably closed dense subset under inclusion. For every $`c:[\kappa]^2\to\omega`$, Lean gives $`X,i`$ with $`|X|=\kappa`$ and $`|\Gamma_i^X(F)|=\kappa`$ for every finite $`F\subseteq X`$. If $`I`$ is normal, the same $`X,i`$ also give $`\Gamma_i^X(F)\in I^+`$. For $`F=\varnothing`$, $`\Gamma_i^X(F)=X`$. [Normal case](StationaryPH/Extraction/Normal.lean#L68) · [General case](StationaryPH/Extraction/General.lean#L146) · [Colorings of two-element sets](StationaryPH/Extraction/FinsetColoring.lean#L8)

**Lemma 4.2.** Let $`I`$ be proper, uniform, and countably complete with a countably closed dense family in $`I^+`$. There are $`i<\omega`$ and positive sets $`B_n`$ with $`\mathrm{Freq}_i(B_n,B_m)`$ for every $`n<m`$. For uniformity the proof needs only $`\{x\}\in I`$ for every $`x`$. [Lemma](StationaryPH/Extraction/Frequent.lean#L136) · [Frequency](StationaryPH/Extraction/Basic.lean#L63)

**Lemma 4.3.** For every finite $`F\subseteq\kappa`$, the exceptional set $`E_F`$ is in $`I`$, including $`E_F=\varnothing`$ when $`F`$ is not good. [Lemma](StationaryPH/Extraction/Good.lean#L47) · [Definition of the exceptional set](StationaryPH/Extraction/Basic.lean#L73)

**Theorem 4.4.** Let $`I`$ be proper, uniform, normal, and $`\kappa`$-complete. Suppose $`(B_n)_{n<\omega}`$ is an $`i`$-frequent sequence and let $`B=\bigcup_{n<\omega}B_n`$. Lean gives $`X\subseteq B`$ with $`B\setminus X\in I`$ and $`\Gamma_i^X(F)\in I^+`$ for every finite $`F\subseteq X`$. [Theorem](StationaryPH/Extraction/Normal.lean#L14)

## §5. Local ideals and stationary common neighbors

**Lemma 5.1.** Let $`I`$ be $`\mu`$-complete on a Boolean algebra of sets closed under unions of length $`<\mu`$. Suppose $`E`$ is $`<\mu`$-closed and dense in the positive part of the target Boolean algebra and every $`e\in E`$ is in the range of the quotient embedding. The positive representatives of $`E`$ form a dense family under inclusion. Each descending sequence of length $`<\mu`$ in the family has a lower bound in the family. [Lemma](StationaryPH/QuotientIdeal.lean#L61)

**Lemma 5.2.** If $`M,N`$ have the same subsets of $`\kappa`$ and the forcing is hereditarily small in both, then $`M[G],N[G]`$ have the same subsets of $`\kappa`$ for a common generic $`G`$. [Lemma](StationaryPH/Forcing/HereditaryExtension.lean#L249)

**Lemma 5.3.** The seed ideal is proper and contains every bounded member of $`\mathcal P(\kappa)\cap W`$ and the complements of internal clubs. It is closed under the short internal unions and the internal diagonal unions of part (1). Ground-model powerset agreement gives the null index set in part (2) by Lemma 5.2. For an ultrapower, each principal regular open is a seed value as in part (3). [Short unions](StationaryPH/Forcing/BooleanCompleteness.lean#L129) · [Diagonal unions](StationaryPH/Forcing/BooleanCompleteness.lean#L149) · [Clubs](StationaryPH/Forcing/BooleanClubs.lean#L34) · [Null indices](StationaryPH/Forcing/BooleanIndices.lean#L88) · [Principal values](StationaryPH/Forcing/BooleanPrincipal.lean#L51)

**Lemma 5.4.** Suppose $`M`$ is $`<\mu`$-closed in $`V`$. In the ambient extension, the no-new-sequences and tail-closure hypotheses give closure of $`W`$ under sequences of length $`<\mu`$, $`\mu`$-completeness of the ideal, and a dense family of positive sets under inclusion. Each descending sequence of length $`<\mu`$ in the family has a lower bound in the family. [Closure](StationaryPH/Forcing/BooleanExtraction.lean#L60) · [Dense family](StationaryPH/Forcing/BooleanExtraction.lean#L76)

**Lemma 5.5.** Under the local ideal hypotheses, Lean gives $`i`$ and a positive $`X\in W`$ with an internal positive common neighborhood for every finite $`F\subseteq X`$. [Lemma](StationaryPH/Forcing/LocalExtraction.lean#L10) · [Application to the seed ideal](StationaryPH/Forcing/BooleanExtraction.lean#L111)

**Corollary 5.6.** Under CH and the $`T^{\kappa^+}_{\omega_1}`$-Ramsey hypothesis, $`\operatorname{Add}(\omega_1,\kappa)`$ gives $`\mathrm{SFCN}_\omega(\kappa)`$ and a weakly inaccessible $`\kappa=2^{\omega_1}`$ that is not weakly compact. Corollary 5.6 has no Lean declaration in the project.

## §6. Partition hypotheses and coherent families

**Proposition 6.1.** If every coloring has an unbounded $`X`$ and a color $`i`$ such that every $`\alpha<\beta`$ in $`X`$ has a common color-$`i`$ neighbor above $`\beta`$, then $`\mathrm{PH}_1(\kappa,\lambda)`$ holds. Lean also gives the implication from $`\mathrm{FCN}_\lambda(\kappa)`$. [Common neighbors](StationaryPH/CommonNeighborsPH.lean#L54) · [Finite common neighborhoods](StationaryPH/CommonNeighborsPH.lean#L95)

**Corollary 6.2.** If every $`\lambda`$-coloring has $`B,i`$ as in (1.1), then $`\mathrm{PH}_1(\kappa,\lambda)`$ holds by Proposition 6.1. [Corollary](StationaryPH/CommonNeighborsPH.lean#L111)

**Lemma 6.3.** For every nonempty directed quasi-order $`P`$, every $`n<\omega`$, and every finite color set $`C`$, Lean gives $`\mathrm{PH}_n(P,|C|)`$, including $`C=\varnothing`$. [Lemma](StationaryPH/Partition/Finite.lean#L113)

**Theorem 6.4.** For nonempty directed quasi-orders $`P\leq_T Q`$, every $`n<\omega`$, and every cardinal $`\lambda`$, Lean gives $`\mathrm{PH}_n(Q,\lambda)\Rightarrow\mathrm{PH}_n(P,\lambda)`$. [Theorem](StationaryPH/Partition/Tukey.lean#L72)

**Lemma 6.5.** For $`n\geq1`$, if the supports of the rows of $`d\Phi`$ have a common finite bound, there is an $`(n-1)`$-family $`\Psi`$ with $`\Phi=^*d\Psi`$ on every row. [Lemma](StationaryPH/Coherence/Triviality.lean#L143)

**Theorem 6.6.** For $`n\geq1`$, $`\mathrm{PH}_n(\kappa)`$ gives triviality of every $`n`$-coherent $`A`$-valued family and $`\check H^n(\kappa,A_d)=0`$. The cohomology in Lean is over open covers of the ordinal with its order topology and locally constant coefficients. [Triviality](StationaryPH/Coherence/Partition.lean#L48) · [Čech cohomology](StationaryPH/Coherence/CechVanishing.lean#L121)

## §7. Forcing nontrivial coherent families

**Observation 7.1.** The last row $`\phi_{\alpha\delta}=-\psi_\alpha`$ gives a two-coherent extension exactly when $`\Psi`$ trivializes $`\Phi`$. The last value of the trivializer is $`\psi_\delta=0`$. For the extension with last row $`-\Psi`$, the difference criterion gives that $`\Psi'`$ trivializes $`\Phi`$ exactly when $`\Psi'-\Psi`$ is one-coherent. [Last row](StationaryPH/Threading/Extension.lean#L17) · [Difference](StationaryPH/Threading/Extension.lean#L41) · [Last value](StationaryPH/Threading/Extension.lean#L66)

**Lemma 7.2.** Every two-coherent family on $`\delta+1`$ extends to one on $`\gamma+1`$ for $`\delta<\gamma`$. Lean also allows $`\delta=\gamma`$. [Lemma](StationaryPH/Threading/Extension.lean#L85)

**Lemma 7.3.** For the threading forcing $`T(\Phi)`$, Lean gives countable closure, separativity, and density of the conditions above each height. For the equal-height pairs $`D`$ in the iteration, Lean gives density, separativity, closure below $`\kappa`$, and $`|D|=\kappa`$. The size calculation uses $`\kappa^{<\kappa}=\kappa`$ and $`|A|\leq\kappa`$. [Counting in the collapse extension](StationaryPH/Iteration/Counting.lean#L47) · [Threads and heights](StationaryPH/Threading/Forcing.lean#L121) · [Separativity](StationaryPH/Threading/Separative.lean#L45) · [Closure of the pairs](StationaryPH/Threading/Paired.lean#L45) · [Density](StationaryPH/Iteration/Equivalence.lean#L40) · [Size](StationaryPH/Threading/Cardinal.lean#L36)

**Lemma 7.4.** For every $`x\in H(\kappa^+)`$, Lean gives a countably closed weak $`\kappa`$-model $`W\prec H(\kappa^+)`$ containing $`x`$, and a countably closed forcing for an elementary embedding of $`W`$ with critical point $`\kappa`$. The declaration assumes a ground model with the weak compactness hypothesis, both generic filters, ground codes for the coefficient group, and equality of the final extension with the ambient universe. [Lemma](StationaryPH/Iteration/IntrinsicEmbedding.lean#L11)

**Lemma 7.5.** For $`A=A_0\oplus A_1`$ with both summands nontrivial, both projections of the generic family are nontrivial in the extension. The Lean declaration is for any split surjection and every candidate trivializer coded in the extension. It assumes the entry codes and the relation coding the projection are in the ground model. [Projection in the extension](StationaryPH/Threading/Names/Generic.lean#L24)

## §8. Further consequences

**Proposition 8.1.** Lean gives the forcing equivalence (8.1) for every ordinal $`0<\eta<\kappa`$ with full support. Distributivity of $`T^\eta`$, preservation of regularity, and trivialization of the same nontrivial family are in the extension theorem. The extension theorem assumes a code for the coefficient group in the ground model and a generic filter whose extension is the ambient universe. [Forcing equivalence](StationaryPH/Iteration/OrdinalPower.lean#L25) · [Extension theorem](StationaryPH/Iteration/Proposition81.lean#L23)

**Corollary 8.2.** Given the ideals in the Eskew–Hayut model, Lean gives $`\mathrm{SFCN}_\lambda(\mu^+)`$ and the diameter bound $`<3`$ after nonstationary deletions simultaneously for regular $`\mu\geq\omega_1`$ and infinite $`\lambda<\mu`$. The construction of the model from a huge cardinal remains open in Lean. [Corollary under the ideal hypothesis](StationaryPH/Extraction/Successor.lean#L65)

**Lemma 8.3.** Let $`\tau=\lambda^{|P^{n+1}|}`$. Lean gives $`\mathrm{PH}_n(P\times Q,\lambda)`$ from $`\mathrm{PH}_n(P,\lambda)`$ and $`\mathrm{PH}_n(Q,\tau)`$. The product has the coordinatewise order. [Product](StationaryPH/Partition/Product.lean#L9) · [Cardinal form](StationaryPH/Partition/Product.lean#L26)

**Corollary 8.4.** Let $`\nu<\kappa<\mu<\Lambda`$, with $`\nu,\mu`$ regular uncountable and $`\kappa,\Lambda`$ weakly compact in the ground model. Suppose $`(2^\kappa)^V<\mu`$. Lean gives $`\mathrm{PH}_1(P)`$ for every nonempty directed $`P\leq_T\nu^+\times\mu^+`$, given the two collapse generics and equality of the final extension with the ambient universe. For $`2\leq a`$ and $`a+3\leq b`$, the declaration for $`\omega_a\times\omega_b`$ has an additional preparatory generic and the ambient bounds $`\aleph_{a-1}<\kappa`$, $`\kappa^+<\Lambda`$, and $`\aleph_{b-1}<\Lambda`$. Existence of the model from two weakly compact cardinals remains open in Lean. [Two collapses](StationaryPH/Levy/ProductExtension.lean#L111) · [Finite indices](StationaryPH/Levy/FiniteProductExtension.lean#L89) · [Extension hypothesis](StationaryPH/Levy/FiniteProductExtension.lean#L24)

**Corollary 8.5.** The paper gives equiconsistency of $`\mathrm{PH}_1(\omega_2\times\omega_5)`$ with two weakly compact cardinals. The upper direction in Lean has the generic-extension hypotheses of Corollary 8.4. In the lower direction Lean gives failure of square at both ordinals in $`V`$ and regularity of both in $`L`$. The conclusion that both ordinals are weakly compact in $`L`$ and the equiconsistency over ZFC remain open in Lean. [Upper direction](StationaryPH/Levy/FiniteProductExtension.lean#L109) · [Lower direction](StationaryPH/Square/Lower.lean#L45)

**Corollary 8.6.** The canonical map (8.2) from the direct sum of the first derived inverse limits to the first derived inverse limit of the direct-sum system is an isomorphism. Lean identifies the map itself and gives bijectivity under the product partition hypothesis. The two-collapse and finite-index statements have the respective generic-extension hypotheses of Corollary 8.4. [Canonical map](StationaryPH/Roos/Derived.lean#L82) · [Corollary](StationaryPH/Roos/Derived.lean#L94) · [Two collapses](StationaryPH/Roos/GenericExtension.lean#L11) · [Finite indices](StationaryPH/Roos/FiniteProductExtension.lean#L11)
