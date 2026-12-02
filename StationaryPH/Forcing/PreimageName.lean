import StationaryPH.Forcing.BooleanCompleteness

namespace Forcing
open Set FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {P R : Type u}

def preimageCode [Top P] (w : P → ZFSet.{u}) (d F : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun x : d.toSet => ZFSet.pair ((check x.1).code w) (valueAt F x.1))

theorem mem_preimageCode [Top P] (w : P → ZFSet.{u}) (d F z : ZFSet.{u}) :
    z ∈ preimageCode w d F ↔ ∃ x ∈ d, z = ZFSet.pair ((check x).code w) (valueAt F x) := by
  rw [preimageCode,ZFSet.mem_range]
  exact ⟨fun ⟨x,h⟩ => ⟨x,x.2,h.symm⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h.symm⟩⟩

namespace SetFormula
private def preimagePair {α : Type} (z x F t : α) : Fml α :=
  exSets fun i c => exSets fun j y => isCheck (j (i x)) (j c) (j (i t)) ⊓
    isValue y (j (i F)) (j (i x)) ⊓ isPair (j (i z)) (j c) y

private theorem realize_preimagePair {α : Type} [Top P] (hM : ZFCMinus M) (ρ : α → M) (z x F t : α)
    (w : P → ZFSet.{u}) (ht : (ρ t).1 = w ⊤) : (preimagePair z x F t).Realize ρ ↔
    (ρ z).1 = ZFSet.pair ((check (ρ x).1).code w) (valueAt (ρ F).1 (ρ x).1) := by
  simp only [preimagePair,realize_exSets,Language.Formula.realize_inf,realize_isValue hM.transitive,
    realize_isPair hM.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  let c : M := ⟨_,hM.checkCode_mem w (ht ▸ (ρ t).2) (ρ x).2⟩
  let y : M := ⟨_,valueAt_mem_model hM.separationReplacement (ρ F).2 (ρ x).2⟩
  have hc (a b : M) := realize_isCheck_iff hM (extend (extend ρ a) b) (.inl (.inl x)) (.inl (.inr ())) (.inl (.inl t)) w ht
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,he⟩
    exact he.trans (congrArg₂ ZFSet.pair ((hc a b).1 ha) hb)
  · intro H; exact ⟨c,y,⟨(hc c y).2 rfl,rfl⟩,H⟩

theorem ZFCMinus.preimageCode_mem [Top P] (hM : ZFCMinus M) (w : P → ZFSet.{u}) (t : w ⊤ ∈ M) (d F : M) :
    preimageCode w d.1 F.1 ∈ M := by
  let f (x : d.1.toSet) : M := ⟨_,hM.pairCode_mem (hM.checkCode_mem w t (hM.transitive d.2 x.2))
    (valueAt_mem_model hM.separationReplacement F.2 (hM.transitive d.2 x.2))⟩
  let φ : Fml (Unit ⊕ (Unit ⊕ Bool)) := preimagePair (.inr (.inl ())) (.inl ()) (.inr (.inr true)) (.inr (.inr false))
  apply replacement hM.transitive hM.toSeparation hM.toCollection φ (Bool.rec ⟨w ⊤,t⟩ F) d f
  intro x y
  let ρ := Sum.elim (fun _ : Unit => (⟨x.1,hM.transitive d.2 x.2⟩ : M))
    (Sum.elim (fun _ : Unit => y) (Bool.rec ⟨w ⊤,t⟩ F))
  have H := realize_preimagePair hM ρ (.inr (.inl ())) (.inl ()) (.inr (.inr true)) (.inr (.inr false)) w rfl
  change φ.Realize ρ ↔ y = f x
  exact H.trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

private def isPreimageName {α : Type} (s d F t : α) : Fml α :=
  allSets fun i z => (isMem z (i s)).iff (exIn (i d) fun j x => preimagePair (j z) x (j (i F)) (j (i t)))

private theorem realize_isPreimageName {α : Type} [Top P] (hM : ZFCMinus M) (ρ : α → M) (s d F t : α)
    (w : P → ZFSet.{u}) (ht : (ρ t).1 = w ⊤) : (isPreimageName s d F t).Realize ρ ↔
    (ρ s).1 = preimageCode w (ρ d).1 (ρ F).1 := by
  rw [isPreimageName,realize_allSets]
  have he (z : M) : (exIn (.inl d) fun j x => preimagePair (j (.inr ())) x (j (.inl F)) (j (.inl t))).Realize
      (extend ρ z) ↔ z.1 ∈ preimageCode w (ρ d).1 (ρ F).1 := by
    rw [realize_exIn hM.transitive,mem_preimageCode]
    have ev (x : ZFSet.{u}) (hx : x ∈ (ρ d).1) := realize_preimagePair hM (extend (extend ρ z) ⟨x,hM.transitive (ρ d).2 hx⟩)
      (.inl (.inr ())) (.inr ()) (.inl (.inl F)) (.inl (.inl t)) w ht
    exact ⟨fun ⟨x,hx,H⟩ => ⟨x,hx,(ev x hx).1 H⟩,fun ⟨x,hx,H⟩ => ⟨x,hx,(ev x hx).2 H⟩⟩
  simp only [Language.Formula.realize_iff,realize_isMem,he,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨ext_on (fun _ => hM.transitive (ρ s).2) (fun _ => hM.transitive (hM.preimageCode_mem w (ht ▸ (ρ t).2) (ρ d) (ρ F))),
    fun H _ => H ▸ Iff.rfl⟩

theorem map_preimageCode [Top P] [Top R] (hM : ZFCMinus M) (hN : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (w : P → ZFSet.{u}) (v : R → ZFSet.{u}) (ht : w ⊤ ∈ M) (he : (j ⟨_,ht⟩).1 = v ⊤) (d F : M) :
    (j ⟨_,hM.preimageCode_mem w ht d F⟩).1 = preimageCode v (j d).1 (j F).1 := by
  let ρ : Fin 4 → M := ![⟨_,hM.preimageCode_mem w ht d F⟩,d,F,⟨w ⊤,ht⟩]
  exact (realize_isPreimageName hN (j ∘ ρ) 0 1 2 3 v he).1 ((j.map_formula _ ρ).2
    ((realize_isPreimageName hM ρ 0 1 2 3 w rfl).2 rfl))

end SetFormula

theorem memValue_preimage [PartialOrder R] [OrderTop R] {w : R → ZFSet.{u}} (hw : Function.Injective w)
    (b : Name R) {d F k : ZFSet.{u}} (hb : b.code w = preimageCode w d F)
    (hk : k ∈ d) (c : R) (hval : valueAt F k = w c) : memValue (check k) b = iota c := by
  cases b with | mk I b r =>
    let τ := Name.mk I b r
    obtain ⟨i,hi,hr⟩ := Name.exists_tag_of_pair_mem_code w τ (show ZFSet.pair ((check k).code w) (w c) ∈ τ.code w by
      rw [show τ.code w = _ from hb,mem_preimageCode]; exact ⟨k,hk,hval ▸ rfl⟩)
    apply Subtype.ext; apply SetLike.ext; intro p
    change (check k).ForcesMem (Name.mk I b r) p ↔ p ∈ (Heyting.Regular.toRegular (LowerSet.Iic c)).val
    rw [mem_regularize]
    constructor
    · intro H q hq
      obtain ⟨s,hs,j,hsj,hej⟩ := H q hq
      have hpair := τ.pair_mem_code w j
      rw [show τ.code w = _ from hb,mem_preimageCode] at hpair
      obtain ⟨x,_,hx⟩ := hpair
      obtain ⟨hc,hv⟩ := ZFSet.pair_inj.1 hx
      have heq := Name.forcesEq_trans hej (Name.forcesEq_of_code_eq hw _ _ hc s)
      have hxk := (Name.forcesEq_check_iff _ _ s).1 heq
      exact ⟨s,hs,hsj.trans_eq (hw (hv.trans ((congrArg (valueAt F) hxk.symm).trans hval)))⟩
    · intro H q hq
      obtain ⟨s,hs,hs'⟩ := H q hq
      exact ⟨s,hs,i,hs'.trans_eq (hw hr).symm,Name.forcesEq_symm (Name.forcesEq_of_code_eq hw _ _ hi s)⟩

end
end Forcing
