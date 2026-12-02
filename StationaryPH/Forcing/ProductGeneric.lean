import StationaryPH.Forcing.ForcingTheorem
import StationaryPH.Forcing.GenericLift

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {P Q R : Type u}

namespace SetFormula.GenericLift

/-- The lifting criterion for generic filters over transitive models of ZFC⁻. -/
def ofGenerics [Preorder P] [Preorder R] {w : P → ZFSet.{u}} {v : R → ZFSet.{u}}
    (m : PosetIn M w) (n : PosetIn N v) (j : M ↪ₑ[setLanguage] N) (hM : ZFCMinus M) (hN : ZFCMinus N)
    (hc : (j ⟨ZFSet.range w,m.carrier⟩).1 = ZFSet.range v)
    (e : P → R) (he : ∀ p, (j ⟨w p,m.conditions p⟩).1 = v (e p))
    (ho : (j ⟨orderCode w,m.order⟩).1 = orderCode v) (hw : Function.Injective w) (hv : Function.Injective v)
    {G : Set P} {H : Set R} (gG : GenericOver M w G) (gH : GenericOver N v H)
    (hg : ∀ p ∈ G, e p ∈ H) : GenericLift j w v G H :=
  ofDefinability m n j hM hN.transitive hc e he ho hv
    (fun φ => ⟨forcingDefinition φ,m.definesForcing hw hM φ,n.definesForcing hv hN φ⟩)
    (m.formulaGeneric hw hM gG) (n.formulaGeneric hv hN gH) hg

end SetFormula.GenericLift

theorem GenericOver.top_mem [Preorder P] [OrderTop P] {w : P → ZFSet.{u}} {G : Set P}
    (g : GenericOver M w G) (m : PosetIn M w) : ⊤ ∈ G := by
  obtain ⟨p,hp,_⟩ := g.meets univ (by rw [← range_eq_subsetCode]; exact m.carrier) (fun p => ⟨p,le_rfl,trivial⟩)
  exact g.up le_top hp

theorem restrict_image {I : Type u} {a t b : I → ZFSet.{u}} {z : ZFSet.{u}} (model : SeparationReplacement M)
    (ha : ZFSet.range a ∈ M) (ht : Term M a t) (hb : Term M a b) (hz : z ∈ M) :
    ZFSet.range (fun i : {i : I // t i ∈ z} => b i.1) ∈ M :=
  model.image_mem (model.sep_mem ha ht (.param hz)) (hb.subst Subtype.val .input)

theorem restrict_image_eq {I J : Type u} {S : Set I} (w : J → ZFSet.{u}) (f : I → J)
    (T : I → Prop) (t b : S → ZFSet.{u}) (z : ZFSet.{u}) (ht : ∀ i, t i ∈ z ↔ T i)
    (hb : ∀ i, b i = w (f i)) :
    ZFSet.range (fun i : {i : S // t i ∈ z} => b i.1) = subsetCode w {j | ∃ i ∈ S, T i ∧ f i = j} := by
  apply ZFSet.ext; intro y
  rw [ZFSet.mem_range,mem_subsetCode]
  constructor
  · rintro ⟨⟨i,hi⟩,rfl⟩
    exact ⟨_,⟨i,i.2,(ht _).1 hi,rfl⟩,(hb _).symm⟩
  · rintro ⟨j,⟨i,hi,hT,rfl⟩,rfl⟩
    exact ⟨⟨⟨i,hi⟩,(ht _).2 hT⟩,hb _⟩

/-- If G is P-generic over N and H is Q-generic over N[G], the inverse image
of G × H under the internal factorization R ≃ P × Q is R-generic over N. -/
theorem GenericOver.product [Preorder P] [OrderTop P] [Preorder Q] [Preorder R]
    {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {r : R → ZFSet.{u}}
    (n : ZFCMinus N) (m : PosetIn N w) (k : PosetIn N v)
    (hw : Function.Injective w) (hv : Function.Injective v) (hr : Function.Injective r)
    (π : R ≃o P × Q) (hπ : graph r (prodCode w v ∘ π) ∈ N)
    {G : Set P} {H : Set Q} (g : GenericOver N w G) (h : GenericOver (extension N w G) v H)
    (ng : SeparationReplacement (extension N w G)) : GenericOver N r {s | (π s).1 ∈ G ∧ (π s).2 ∈ H} := by
  let c := prodCode w v
  have ht := g.top_mem m
  have hNV {z : ZFSet.{u}} (hz : z ∈ N) : z ∈ extension N w G :=
    ⟨check z,n.checkCode_mem w (m.conditions ⊤) hz,val_check ht z⟩
  have hG : subsetCode w G ∈ extension N w G :=
    ⟨genericTags.toName w,n.genericCode_mem w (m.conditions ⊤) m.carrier,val_generic _ _ ht⟩
  refine ⟨fun _ _ hab ha => ⟨g.up (π.monotone hab).1 ha.1,h.up (π.monotone hab).2 ha.2⟩,?_,?_⟩
  · intro s hs t ht'
    obtain ⟨p,hp,hps,hpt⟩ := g.dir _ hs.1 _ ht'.1
    obtain ⟨q,hq,hqs,hqt⟩ := h.dir _ hs.2 _ ht'.2
    exact ⟨π.symm (p,q),by simpa using And.intro hp hq,
      π.le_iff_le.1 (by simpa using And.intro hps hqs),π.le_iff_le.1 (by simpa using And.intro hpt hqt)⟩
  · intro D hd hD
    let C := π '' D
    have hC : subsetCode c C ∈ N := by
      have hm := n.separationReplacement.image_mem hd (Term.app (Term.param hπ) Term.input)
      have he : ZFSet.range (fun i : D => valueAt (graph r (c ∘ π)) (r i)) = subsetCode c C := by
        apply ZFSet.ext; intro y
        simp only [ZFSet.mem_range,mem_subsetCode,C,mem_image,valueAt_graph hr,Function.comp_apply]
        exact ⟨fun ⟨i,hi⟩ => ⟨_,⟨i,i.2,rfl⟩,hi⟩,fun ⟨_,⟨i,hi,rfl⟩,he⟩ => ⟨⟨i,hi⟩,he⟩⟩
      exact he ▸ hm
    let E (q : Q) := {p : P | ∃ i ∈ C, i.2 ≤ q ∧ i.1 = p}
    have hE (q : Q) : subsetCode w (E q) ∈ N := by
      let a (i : C) := c i.1
      let t (i : C) := ZFSet.pair (secondCoord (a i)) (v q)
      let b (i : C) := firstCoord (a i)
      have he := restrict_image_eq (S := C) w Prod.fst (fun i => i.2 ≤ q) t b (orderCode v)
        (fun i => by
          change ZFSet.pair (secondCoord (ZFSet.pair _ _)) _ ∈ orderCode v ↔ _
          rw [secondCoord_pair]
          exact val_mem_subsetCode (prodCode_injective hv hv) (a := (i.1.2,q)))
        (fun i => firstCoord_pair _ _)
      exact he ▸ restrict_image (a := a) n.separationReplacement hC
        (.pair (.second .input) (.param (k.conditions q))) (.first .input) k.order
    have dense (q : Q) : (G ∩ E q).Nonempty := by
      apply g.meets _ (hE q)
      intro p
      obtain ⟨s,hle,hs⟩ := hD (π.symm (p,q))
      have h' : π s ≤ (p,q) := by simpa using π.monotone hle
      exact ⟨_,h'.1,π s,⟨s,hs,rfl⟩,h'.2,rfl⟩
    let A := {q : Q | ∃ i ∈ C, i.1 ∈ G ∧ i.2 = q}
    have hA : subsetCode v A ∈ extension N w G := by
      let a (i : C) := c i.1
      have he := restrict_image_eq (S := C) v Prod.snd (fun i => i.1 ∈ G)
        (fun i => firstCoord (a i)) (fun i => secondCoord (a i)) (subsetCode w G)
        (fun i => by
          change firstCoord (ZFSet.pair _ _) ∈ _ ↔ _
          rw [firstCoord_pair]; exact val_mem_subsetCode hw)
        (fun i => secondCoord_pair _ _)
      exact he ▸ restrict_image (a := a) ng (hNV hC) (.first .input) (.second .input) hG
    obtain ⟨_,hq,i,⟨s,hs,rfl⟩,hp,rfl⟩ := h.meets A hA (fun q => by
      obtain ⟨_,hp,i,hi,hq,rfl⟩ := dense q
      exact ⟨_,hq,i,hi,hp,rfl⟩)
    exact ⟨s,⟨hp,hq⟩,hs⟩

end
end Forcing
