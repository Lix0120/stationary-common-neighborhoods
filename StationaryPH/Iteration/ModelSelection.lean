import StationaryPH.Forcing.GenericRestriction
import StationaryPH.Levy.WeakCompactExtension
import StationaryPH.Levy.SmallPreservationCard
import StationaryPH.Forcing.HereditaryReflection

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ μ : Cardinal.{u}} {P Q : Type u}
variable [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q]
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {G : Set P} {H : Set Q}

private theorem unpack {V : Set ZFSet.{u}} (tr : Transitive V) {a b : ZFSet.{u}} (h : ({a,b} : ZFSet) ∈ V) :
    a ∈ V ∧ b ∈ V := ⟨tr h (ZFSet.mem_pair.2 (Or.inl rfl)),tr h (ZFSet.mem_pair.2 (Or.inr rfl))⟩

omit [OrderTop P] in
private theorem posetOfPair {M : Set ZFSet.{u}} (tr : Transitive M)
    (h : ({ZFSet.range w,orderCode w} : ZFSet) ∈ M) : PosetIn M w := by
  obtain ⟨hP,hO⟩ := unpack tr h
  exact ⟨fun p => tr hP (ZFSet.mem_range.2 ⟨p,rfl⟩),hP,hO⟩

/-- A name in H(κ⁺) and a specified ground parameter are in the same weak κ-model. -/
theorem WeaklyCompactIn.select_extension (R : WeaklyCompactIn V κ) (V₀ : ZFCMinus V) (hk : ℵ₀ ≤ κ)
    (p : PosetIn V w) (hw : Function.Injective w) (g : GenericOver V w G)
    (hp : ZFSet.range w ∈ hereditarySets V κ.ord.toType) {z x : ZFSet.{u}}
    (hz : z ∈ hereditarySets V κ.ord.toType) (hx : x ∈ hereditarySets (extension V w G) κ.ord.toType) :
    ∃ (B : WeakCompactModel V κ) (_ : PosetIn B.carrier.toSet w),
      z ∈ B.carrier ∧ x ∈ extension B.carrier.toSet w G := by
  have he := hereditaryExtension_eq hk hw V₀ p R.mem hp g
  obtain ⟨τ,hτ,val⟩ := (Set.ext_iff.1 he x).2 hx
  have P₀ := p.hereditary V₀ hk R.mem hp
  have param := hereditary_pair V₀ hk R.mem (hereditary_pair V₀ hk R.mem hp P₀.order) (hereditary_pair V₀ hk R.mem hz hτ)
  obtain ⟨B,mem⟩ := R.models _ param
  obtain ⟨hP,hx'⟩ := unpack B.model.transitive (show _ ∈ B.carrier.toSet from mem)
  obtain ⟨bz,bt⟩ := unpack B.model.transitive hx'
  exact ⟨B,posetOfPair B.model.transitive hP,bz,τ,bt,val⟩

/-- Selection in Lemma 7.4 after two successive generic extensions. -/
theorem WeaklyCompactIn.select_two_extensions (R : WeaklyCompactIn V κ) (V₀ : ZFCMinus V) (hk : ℵ₀ ≤ κ)
    (p : PosetIn V w) (hw : Function.Injective w) (g : GenericOver V w G)
    (q : PosetIn (extension V w G) v) (hv : Function.Injective v) (h : GenericOver (extension V w G) v H)
    (hp : ZFSet.range w ∈ hereditarySets V κ.ord.toType)
    (hq : ZFSet.range v ∈ hereditarySets (extension V w G) κ.ord.toType)
    {z y x : ZFSet.{u}} (hz : z ∈ hereditarySets V κ.ord.toType)
    (hy : y ∈ hereditarySets (extension V w G) κ.ord.toType)
    (hx : x ∈ hereditarySets (extension (extension V w G) v H) κ.ord.toType) :
    ∃ (B : WeakCompactModel V κ) (_ : PosetIn B.carrier.toSet w) (_ : PosetIn (extension B.carrier.toSet w G) v),
      z ∈ B.carrier ∧ y ∈ extension B.carrier.toSet w G ∧ x ∈ extension (extension B.carrier.toSet w G) v H ∧
      ∃ e : extension (extension B.carrier.toSet w G) v H ↪ₑ[setLanguage]
        hereditarySets (extension (extension V w G) v H) κ.ord.toType, ∀ a, (e a).1 = a.1 := by
  let V₁ := p.extension_zfc V₀ hw g
  have k₁ := ground_subset_extension V₀ (p.conditions ⊤) (g.top_mem p) R.mem
  obtain ⟨τ,hτ,val⟩ := (Set.ext_iff.1 (hereditaryExtension_eq hk hv V₁ q k₁ hq h) x).2 hx
  have Q₀ := q.hereditary V₁ hk k₁ hq
  have param := hereditary_pair V₁ hk k₁ (hereditary_pair V₁ hk k₁ hq Q₀.order) (hereditary_pair V₁ hk k₁ hy hτ)
  obtain ⟨B,pM,bz,hb⟩ := R.select_extension V₀ hk p hw g hp hz param
  have bg := g.of_subset (show B.carrier.toSet ⊆ V from fun _ ht => V₀.transitive B.mem_ground ht)
  let B₁ := pM.extension_zfc B.model hw bg
  obtain ⟨hQ,hyτ⟩ := unpack B₁.transitive hb
  obtain ⟨by',bt⟩ := unpack B₁.transitive hyτ
  have qM := posetOfPair B₁.transitive hQ
  obtain ⟨j,hj⟩ := elementary_hereditary_extension hk V₀ B.model hw p pM R.mem hp B.inclusion B.inclusion_val g
  exact ⟨B,pM,qM,bz,by',⟨τ,bt,val⟩,elementary_hereditary_extension hk V₁ B₁ hv q qM k₁ hq j hj h⟩

/-- After both forcing steps, every sequence of length < μ into a ground set is in the ground model. -/
theorem noNewSequences_two_extensions (V₀ : ZFCMinus V)
    (p : PosetIn V w) (hw : Function.Injective w) (g : GenericOver V w G) (cl : InternallyClosed V w μ)
    (q : PosetIn (extension V w G) v) (hv : Function.Injective v) (h : GenericOver (extension V w G) v H)
    (dis : Descent.Distributive κ Q) (hm : ordinalSet μ ∈ V) (hk : ordinalSet κ ∈ V) (hlt : μ ≤ κ)
    (ambient : extension (extension V w G) v H = Set.univ) : NoNewSequences V μ := by
  have ground := ground_subset_extension V₀ (p.conditions ⊤) (g.top_mem p)
  intro δ hd f a ha hf
  have hδ := hd.trans_le (ord_le_ord.2 hlt)
  have hg := q.sequence_mem_of_distributive (p.extension_zfc V₀ hw g) hv h dis (ground hk) δ hδ f a (ground ha) hf
    (ambient.symm ▸ (show graph ordinalValue f ∈ Set.univ from trivial))
  exact p.sequence_mem_of_internallyClosed V₀ hw g cl hm δ hd f a ha hf hg

end
end Levy
