import StationaryPH.Forcing.HereditaryModel
import StationaryPH.Forcing.ExtensionChoice
import StationaryPH.Forcing.NameBound
import StationaryPH.Forcing.OrdinalPairing
import StationaryPH.Forcing.Evaluation


namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
variable {M V : Set ZFSet.{u}} {P K : Type u} [LinearOrder K] [WellFoundedLT K]

/-- The two indices code a child and parent joined by a condition in the filter. -/
noncomputable def activePair {α : Type} (z d g U H : α) : Fml α :=
  exIn d fun i a => exIn (i d) fun j b => isPair (j (i z)) (j a) b ⊓
    exIn (j (i U)) fun k x => isValue x (k (j (i g))) (k (j a)) ⊓
      exIn (k (j (i U))) fun l y => isValue y (l (k (j (i g)))) (l (k b)) ⊓
        exIn (l (k (j (i H)))) fun m p => hasEdge (m y) (m (l x)) p

/-- The forward inclusion of Lemma 3.1(2). The model containing the ground sets
and the generic filter computes the values of all the subnames by well-founded recursion. -/
theorem hereditary_val_in_model (hV : ZFCMinus V)
    (hMV : M ⊆ V) (w : P → ZFSet.{u}) (hw : Function.Injective w) (G : Set P)
    (hG : subsetCode w G ∈ V) (τ : Name P)
    (hτ : Hereditary M (ordinalValue (K := K)) (τ.code w)) :
    Hereditary V (ordinalValue (K := K)) (τ.val G) := by
  have ops := hV.separationReplacement
  obtain ⟨S,hS,f,_,hg,⟨top,htop⟩,htrans⟩ := hτ
  let v (a : S) := ordinalValue a.1
  have hv : Function.Injective v := ordinalValue_injective.comp Subtype.val_injective
  let d := ZFSet.range v
  let g := graph v f
  let U := ZFSet.range f
  let H := subsetCode w G
  have hd : d ∈ V := hMV hS
  have hgV : g ∈ V := hMV hg
  have hU : U ∈ V := by simpa only [g,graphRange_graph] using ops.range_mem hgV
  let r (a b : S) := ∃ p ∈ G, ZFSet.pair (f a) (w p) ∈ f b
  have wf : WellFounded r := by
    apply Subrelation.wf (r := InvImage (· < ·) (fun a : S => (f a).rank)) _ (InvImage.wf _ wellFounded_lt)
    rintro a b ⟨p,_,he⟩
    have hs : ({f a} : ZFSet) ∈ ZFSet.pair (f a) (w p) := ZFSet.mem_pair.2 (Or.inl rfl)
    exact (ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.2 rfl : f a ∈ ({f a} : ZFSet))).trans
      ((ZFSet.rank_lt_of_mem hs).trans (ZFSet.rank_lt_of_mem he))
  let φ := activePair (Sum.inl ()) (Sum.inr (0 : Fin 4)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)
  let ρ : Fin 4 → V := ![⟨d,hd⟩,⟨g,hgV⟩,⟨U,hU⟩,⟨H,hG⟩]
  let R := (ZFSet.prod d d).sep (fun z => ∃ a b, z = ZFSet.pair (v a) (v b) ∧ r a b)
  have hR : R ∈ V := hV.toSeparation.sep_mem hV.transitive φ ρ (ops.prod_mem hd hd) _ (by
    intro z _
    simp only [φ,activePair,realize_exIn hV.transitive,Language.Formula.realize_inf,
      realize_isPair hV.transitive,realize_isValue hV.transitive,realize_hasEdge hV.transitive,
      extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
    change (∃ a ∈ d, ∃ b ∈ d, z.1 = ZFSet.pair a b ∧ ∃ x ∈ U, x = valueAt g a ∧
      ∃ y ∈ U, y = valueAt g b ∧ ∃ p ∈ H, ZFSet.pair x p ∈ y) ↔ _
    constructor
    · rintro ⟨a,ha,b,hb,he,x,_,rfl,y,_,rfl,p,hp,hpair⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ha
      obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 hb
      obtain ⟨q,hq,rfl⟩ := mem_subsetCode.1 hp
      exact ⟨i,j,he,q,hq,by simpa only [g,valueAt_graph hv] using hpair⟩
    · rintro ⟨a,b,he,p,hp,hpair⟩
      exact ⟨v a,ZFSet.mem_range.2 ⟨a,rfl⟩,v b,ZFSet.mem_range.2 ⟨b,rfl⟩,he,
        f a,ZFSet.mem_range.2 ⟨a,rfl⟩,(valueAt_graph hv a).symm,
        f b,ZFSet.mem_range.2 ⟨b,rfl⟩,(valueAt_graph hv b).symm,
        w p,mem_subsetCode.2 ⟨p,hp,rfl⟩,hpair⟩)
  have hr (a b : S) : ZFSet.pair (v a) (v b) ∈ R ↔ r a b := by
    rw [show R = _ from rfl,ZFSet.mem_sep]
    constructor
    · rintro ⟨_,i,j,he,h⟩
      obtain ⟨hai,hbj⟩ := ZFSet.pair_inj.1 he
      exact hv hai ▸ hv hbj ▸ h
    · intro h
      exact ⟨ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨a,rfl⟩,ZFSet.mem_range.2 ⟨b,rfl⟩⟩,a,b,rfl,h⟩
  have eval (σ : Name P) (a : S) (he : f a = σ.code w) : collapse r wf a = σ.val G := by
    induction σ generalizing a with
    | mk ι c p ih =>
      let σ := Name.mk ι c p
      apply ZFSet.ext; intro z; rw [mem_collapse,Name.mem_val_iff_tag]
      constructor
      · rintro ⟨b,⟨q,hq,hpair⟩,rfl⟩
        obtain ⟨i,hi,hq'⟩ := Name.exists_tag_of_pair_mem_code w σ (he ▸ hpair)
        exact ⟨i,hw hq' ▸ hq,(ih i b hi.symm).symm⟩
      · rintro ⟨i,hi,rfl⟩
        have hpair := σ.pair_mem_code w i
        rw [← he] at hpair
        obtain ⟨b,hb⟩ := htrans a _ hpair
        have hs : ({(c i).code w} : ZFSet) ∈ f b :=
          hb ▸ ZFSet.mem_pair.2 (Or.inl rfl)
        obtain ⟨n,hn⟩ := htrans b _ hs
        obtain ⟨j,hj⟩ := htrans n _ (hn ▸ ZFSet.mem_singleton.2 rfl)
        exact ⟨j,⟨p i,hi,hj ▸ hpair⟩,ih i j hj⟩
  apply hereditary_of_surjection hV.toSeparation ops S hd (collapse r wf)
    (hV.collapse_graph_mem v hd wf ⟨R,hR⟩ hr)
  · exact ⟨top,eval τ top htop⟩
  · intro a z hz
    obtain ⟨b,_,he⟩ := (mem_collapse wf a z).1 hz
    exact ⟨b,he⟩

end Forcing.SetFormula

namespace Forcing
open Set Extraction.InternalSets SetFormula
universe u
variable {K P : Type u} [LinearOrder K] [WellFoundedLT K] [Preorder P] [OrderTop P]
variable {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} {G : Set P}

/-- The name model based on the ground model's internal hereditary size bound. -/
def hereditaryExtension (M : Set ZFSet.{u}) (v : K → ZFSet.{u}) (w : P → ZFSet.{u}) (G : Set P) :=
  extension {x | Hereditary M v x} w G

omit [LinearOrder K] [WellFoundedLT K] in
private theorem hereditary_mem {V : Set ZFSet.{u}} (hV : SetOperations V) {v : K → ZFSet.{u}}
    {x : ZFSet.{u}} (hx : Hereditary V v x) : x ∈ V := by
  obtain ⟨t,ht,_,hx,_⟩ := (hereditary_iff hV).1 hx
  exact hV.transitive ht hx

omit [LinearOrder K] [WellFoundedLT K] in
/-- Canonical subset names give the same subsets of the index ordinal in the two extensions. -/
theorem same_subsets_hereditaryExtension {v : K → ZFSet.{u}} (hM : SetOperations M)
    (ht : ⊤ ∈ G) (gen : GenericOver M w G) (defin : AtomicDefinability M w)
    (checks : ∀ a, (check (v a)).code w ∈ M)
    (nice : ∀ τ : Name P, τ.code w ∈ M → Hereditary M v (((niceRestriction τ v).toName v).code w)) :
    SameSubsets v (extension M w G) (hereditaryExtension M v w G) := by
  intro S
  constructor
  · exact small_name_in_extension ht nice (fun τ hτ a => by
      simpa only [val_check ht] using gen.atomic_mem_iff hM defin (checks a) hτ)
  · rintro ⟨τ,hτ,he⟩
    exact ⟨τ,hereditary_mem hM hτ,he⟩

local notation "vκ" => (ordinalValue (K := K))
local notation "Vg" => (extension M w G)
local notation "Tg" => (hereditaryExtension M vκ w G)

/-- Lemma 3.1(2), assuming ZFC⁻ in the two extensions, a hereditary bound for the rectangle of tags,
and the coding and definability hypotheses for the ground model. -/
theorem hereditaryExtension_eq_of_pairing (hw : Function.Injective w) (modM : ZFCMinus M)
    (m : PosetIn M w) (hκ : ZFSet.range vκ ∈ M) (e : K × K ≃ K)
    (modV : ZFCMinus Vg) (modT : ZFCMinus Tg)
    (heT : graph (prodCode vκ vκ) (vκ ∘ e) ∈ Tg)
    (ht : ⊤ ∈ G) (gen : GenericOver M w G) (defin : AtomicDefinability M w)
    (ψ : Fml (Fin 2 ⊕ Fin 3)) (hψ : DefinesForcing m (isMem (0 : Fin 2) 1) ψ)
    (small : Hereditary M vκ (ZFSet.prod (ZFSet.range (fun a => (check (vκ a)).code w)) (ZFSet.range w))) :
    Tg = {x | Hereditary Vg vκ x} := by
  have hM := modM.separationReplacement.toSetOperations
  have opsV := modV.separationReplacement
  have opsT := modT.separationReplacement
  have htop := m.conditions ⊤
  have hMV := ground_subset_extension modM htop ht
  have hG : subsetCode w G ∈ Vg := ⟨_,modM.genericCode_mem w htop m.carrier,val_generic w G ht⟩
  have checks (a : K) := modM.checkCode_mem w htop (modM.transitive hκ (ZFSet.mem_range.2 ⟨a,rfl⟩))
  have nice (τ : Name P) (hτ : τ.code w ∈ M) : Hereditary M vκ (((niceRestriction τ vκ).toName vκ).code w) := by
    apply hereditary_of_subset modM small (m.niceRestriction_mem modM _ hκ τ hτ ψ hψ)
    intro z hz
    obtain ⟨⟨⟨a,p⟩,_⟩,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨a,rfl⟩,ZFSet.mem_range.2 ⟨p,rfl⟩⟩
  have hs := same_subsets_hereditaryExtension hM ht gen defin checks nice
  obtain ⟨π,hπ,eqπ⟩ := heT
  have heV : graph (prodCode vκ vκ) (vκ ∘ e) ∈ Vg := ⟨π,hereditary_mem hM hπ,eqπ⟩
  have same := same_hereditary opsV opsT (modV.collapseClosed _ ordinalValue_injective)
    (modT.collapseClosed _ ordinalValue_injective) ordinalValue_injective e heV ⟨π,hπ,eqπ⟩ hs
  ext x
  constructor
  · rintro ⟨τ,hτ,rfl⟩
    exact SetFormula.hereditary_val_in_model modV hMV w hw G hG τ hτ
  · intro hx
    exact hereditary_mem opsT.toSetOperations ((same x).1 hx)

/-- Lemma 3.1(2) under ZFC⁻ in the extension of the hereditary sets. -/
theorem hereditaryExtension_eq_of_model {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (hd : ZFSet.range (ordinalValue (K := κ.ord.toType)) ∈ M)
    (hP : Hereditary M (ordinalValue (K := κ.ord.toType)) (ZFSet.range w))
    (modT : ZFCMinus (hereditaryExtension M (ordinalValue (K := κ.ord.toType)) w G))
    (gen : GenericOver M w G) :
    hereditaryExtension M (ordinalValue (K := κ.ord.toType)) w G =
      {x | Hereditary (extension M w G) (ordinalValue (K := κ.ord.toType)) x} := by
  let v := ordinalValue (K := κ.ord.toType)
  letI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hκ)
  have modV := m.extension_zfc modM hw gen
  let e := (OrdinalPairing.pairing hκ).toEquiv
  have heM := OrdinalPairing.graph_mem modM hκ hd
  have rect := checkRectangle_hereditary modM w hd e heM hP
  have ht : ⊤ ∈ G := by
    obtain ⟨p,hp,_⟩ := gen.meets univ (by rw [← range_eq_subsetCode]; exact m.carrier) (fun p => ⟨p,le_rfl,trivial⟩)
    exact gen.up le_top hp
  have hc : Hereditary M v ((check (ZFSet.range v)).code w) := by
    apply hereditary_of_subset modM rect (modM.checkCode_mem w (m.conditions ⊤) hd)
    intro z hz
    obtain ⟨a,ha,rfl⟩ := (mem_code_check w (ZFSet.range v) _).1 hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ha
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨i,rfl⟩,ZFSet.mem_range.2 ⟨⊤,rfl⟩⟩
  have hT : ZFSet.range v ∈ hereditaryExtension M v w G := ⟨_,hc,val_check ht _⟩
  exact hereditaryExtension_eq_of_pairing hw modM m hd e modV modT (OrdinalPairing.graph_mem modT hκ hT)
    ht gen (m.atomicDefinability modM hw) _ (m.definesForcing hw modM _) rect

/-- Lemma 3.1(2) when the ground hereditary sets form a model of ZFC⁻ containing the poset. -/
theorem hereditaryExtension_eq_of_ground_model {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (hd : ZFSet.range (ordinalValue (K := κ.ord.toType)) ∈ M)
    (H : ZFCMinus {x | Hereditary M (ordinalValue (K := κ.ord.toType)) x})
    (pH : PosetIn {x | Hereditary M (ordinalValue (K := κ.ord.toType)) x} w)
    (gen : GenericOver M w G) :
    hereditaryExtension M (ordinalValue (K := κ.ord.toType)) w G =
      {x | Hereditary (extension M w G) (ordinalValue (K := κ.ord.toType)) x} := by
  have genH : GenericOver {x | Hereditary M (ordinalValue (K := κ.ord.toType)) x} w G :=
    ⟨gen.up,gen.dir,fun D hD => gen.meets D (hereditary_mem modM.separationReplacement.toSetOperations hD)⟩
  exact hereditaryExtension_eq_of_model hκ hw modM m hd pH.carrier (pH.extension_zfc H hw genH) gen

omit [OrderTop P] in
theorem SetFormula.PosetIn.hereditary {κ : Cardinal.{u}} (m : PosetIn M w)
    (modM : ZFCMinus M) (hκ : Cardinal.aleph0 ≤ κ) (hd : ZFSet.range (ordinalValue (K := κ.ord.toType)) ∈ M)
    (hP : Hereditary M (ordinalValue (K := κ.ord.toType)) (ZFSet.range w)) :
    PosetIn (hereditarySets M κ.ord.toType) w := by
  exact ⟨fun p => hereditarySets_transitive hP (ZFSet.mem_range.2 ⟨p,rfl⟩),hP,hereditary_of_subset modM (hereditary_product modM hκ hd hP hP) m.order (by
    intro z hz
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_subsetCode.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨a,rfl⟩,ZFSet.mem_range.2 ⟨b,rfl⟩⟩)⟩

/-- The equality of Lemma 3.1(2), with hereditary size indexed by the ground ordinal κ. -/
theorem hereditaryExtension_eq {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (hd : ZFSet.range (ordinalValue (K := κ.ord.toType)) ∈ M)
    (hP : Hereditary M (ordinalValue (K := κ.ord.toType)) (ZFSet.range w))
    (gen : GenericOver M w G) :
    hereditaryExtension M (ordinalValue (K := κ.ord.toType)) w G =
      {x | Hereditary (extension M w G) (ordinalValue (K := κ.ord.toType)) x} := by
  apply hereditaryExtension_eq_of_ground_model hκ hw modM m hd (hereditary_model modM hκ hd) _ gen
  exact m.hereditary modM hκ hd hP

/-- The canonical name from (3.1) has the ground model's hereditary bound. -/
theorem niceRestriction_hereditary {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (modM : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w)
    (hd : ZFSet.range (ordinalValue (K := κ.ord.toType)) ∈ M)
    (hP : Hereditary M (ordinalValue (K := κ.ord.toType)) (ZFSet.range w))
    (τ : Name P) (hτ : τ.code w ∈ M) :
    let v := ordinalValue (K := κ.ord.toType)
    Hereditary M v (((niceRestriction τ v).toName v).code w) := by
  let v := ordinalValue (K := κ.ord.toType)
  letI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hκ)
  have rect := checkRectangle_hereditary modM w hd (OrdinalPairing.pairing hκ).toEquiv
    (OrdinalPairing.graph_mem modM hκ hd) hP
  apply hereditary_of_subset modM rect (m.niceRestriction_mem modM v hd τ hτ _ (m.definesForcing hw modM _))
  intro z hz
  obtain ⟨⟨⟨a,p⟩,_⟩,rfl⟩ := ZFSet.mem_range.1 hz
  exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨a,rfl⟩,ZFSet.mem_range.2 ⟨p,rfl⟩⟩

/-- Lemma 5.2. Both models compute hereditary size internally. -/
theorem same_subsets_forcing {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {N : Set ZFSet.{u}} (hM : ZFCMinus M) (hN : ZFCMinus N) (hw : Function.Injective w)
    (m : PosetIn M w) (n : PosetIn N w)
    (hdM : ZFSet.range (ordinalValue (K := κ.ord.toType)) ∈ M)
    (hdN : ZFSet.range (ordinalValue (K := κ.ord.toType)) ∈ N)
    (hPM : Hereditary M (ordinalValue (K := κ.ord.toType)) (ZFSet.range w))
    (hPN : Hereditary N (ordinalValue (K := κ.ord.toType)) (ZFSet.range w))
    (hs : SameSubsets (ordinalValue (K := κ.ord.toType)) M N)
    (gM : GenericOver M w G) (gN : GenericOver N w G) :
    SameSubsets (ordinalValue (K := κ.ord.toType)) (extension M w G) (extension N w G) := by
  have ht : ⊤ ∈ G := by
    obtain ⟨p,hp,_⟩ := gM.meets univ (by rw [← range_eq_subsetCode]; exact m.carrier) (fun p => ⟨p,le_rfl,trivial⟩)
    exact gM.up le_top hp
  apply same_subsets_generic_extensions hM.separationReplacement hN.separationReplacement
    (hM.collapseClosed _ ordinalValue_injective) (hN.collapseClosed _ ordinalValue_injective) ordinalValue_injective
    (OrdinalPairing.pairing hκ).toEquiv (OrdinalPairing.graph_mem hM hκ hdM) (OrdinalPairing.graph_mem hN hκ hdN)
    hs w G ht gM gN (m.atomicDefinability hM hw) (n.atomicDefinability hN hw)
  · intro W hW a
    rcases hW with rfl | hW
    · exact hM.checkCode_mem w (m.conditions ⊤) (hM.transitive hdM (ZFSet.mem_range.2 ⟨a,rfl⟩))
    · obtain rfl := mem_singleton_iff.1 hW
      exact hN.checkCode_mem w (n.conditions ⊤) (hN.transitive hdN (ZFSet.mem_range.2 ⟨a,rfl⟩))
  · intro W hW τ hτ
    rcases hW with rfl | hW
    · exact niceRestriction_hereditary hκ hM m hw hdM hPM τ hτ
    · obtain rfl := mem_singleton_iff.1 hW
      exact niceRestriction_hereditary hκ hN n hw hdN hPN τ hτ

end Forcing
