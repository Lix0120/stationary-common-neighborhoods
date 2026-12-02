import StationaryPH.Forcing.CheckNames

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P R : Type u} {M N : Set ZFSet.{u}} {A : Type}

theorem mem_genericCode [Top P] (w : P → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (genericTags.toName w).code w ↔
      ∃ a ∈ ZFSet.range w, z = ZFSet.pair ((check a).code w) a := by
  change z ∈ ZFSet.range _ ↔ _
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨p,q⟩,hp⟩,rfl⟩
    obtain rfl : p = q := hp
    exact ⟨w p,ZFSet.mem_range.2 ⟨p,rfl⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.1 ha
    exact ⟨⟨(p,p),rfl⟩,rfl⟩

theorem val_generic [Top P] (w : P → ZFSet.{u}) (G : Set P) (ht : ⊤ ∈ G) :
    (genericTags.toName w).val G = subsetCode w G := by
  rw [SubsetName.val_eq _ ht]
  congr 1; ext p
  change (∃ q ∈ G, p = q) ↔ p ∈ G
  simp

def genericPair (z a t : A) : Fml A :=
  (allSets (fun i c => (isCheck (i a) c (i t) ⊓ isPair (i z) c (i a)).not)).not

theorem realize_genericPair [Top P] (hM : ZFCMinus M) (ρ : A → M) (z a t : A)
    (w : P → ZFSet.{u}) (ht : (ρ t).1 = w ⊤) :
    (genericPair z a t).Realize ρ ↔ (ρ z).1 = ZFSet.pair ((check (ρ a).1).code w) (ρ a).1 := by
  simp only [genericPair,Language.Formula.realize_not,realize_allSets,Language.Formula.realize_inf,
    realize_isPair hM.transitive,extend,Sum.elim_inl,Sum.elim_inr,not_forall,not_not]
  constructor
  · rintro ⟨c,hc,hz⟩
    have he := (realize_isCheck_iff hM (extend ρ c) (Sum.inl a) (Sum.inr ()) (Sum.inl t) w ht).1 hc
    exact hz.trans (congrArg (fun y => ZFSet.pair y (ρ a).1) he)
  · intro hz
    let c : M := ⟨(check (ρ a).1).code w,hM.checkCode_mem w (ht ▸ (ρ t).2) (ρ a).2⟩
    exact ⟨c,(realize_isCheck_iff hM (extend ρ c) (Sum.inl a) (Sum.inr ()) (Sum.inl t) w ht).2 rfl,hz⟩

theorem ZFCMinus.genericCode_mem [Top P] (hM : ZFCMinus M) (w : P → ZFSet.{u}) (ht : w ⊤ ∈ M)
    (hd : ZFSet.range w ∈ M) : (genericTags.toName w).code w ∈ M := by
  let d : M := ⟨ZFSet.range w,hd⟩
  let f (x : d.1.toSet) : M := ⟨ZFSet.pair ((check x.1).code w) x.1,
    hM.pairCode_mem (hM.checkCode_mem w ht (hM.transitive hd x.2)) (hM.transitive hd x.2)⟩
  let ψ := genericPair (Sum.inr (Sum.inl ())) (Sum.inl ()) (Sum.inr (Sum.inr ()))
  have hi := replacement hM.transitive hM.toSeparation hM.toCollection ψ (fun _ => (⟨w ⊤,ht⟩ : M)) d f
    (fun x y => (realize_genericPair hM _ _ _ _ w rfl).trans ⟨fun H => Subtype.ext H,fun H => congrArg Subtype.val H⟩)
  have he : ZFSet.range (fun x => (f x).1) = (genericTags.toName w).code w := by
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_range,mem_genericCode]
    exact ⟨fun ⟨x,h⟩ => ⟨x,x.2,h.symm⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h.symm⟩⟩
  exact he ▸ hi

def isGenericName (s d t : A) : Fml A :=
  allSets fun i z => (isMem z (i s)).iff (exIn (i d) fun j a => genericPair (j z) a (j (i t)))

theorem realize_isGenericName [Top P] (hM : ZFCMinus M) (ρ : A → M) (s d t : A)
    (w : P → ZFSet.{u}) (ht : (ρ t).1 = w ⊤) (hd : (ρ d).1 = ZFSet.range w) :
    (isGenericName s d t).Realize ρ ↔ (ρ s).1 = (genericTags.toName w).code w := by
  rw [isGenericName,realize_allSets]
  have he (z : M) : (exIn (Sum.inl d) fun j a => genericPair (j (Sum.inr ())) a (j (Sum.inl t))).Realize
      (extend ρ z) ↔ z.1 ∈ (genericTags.toName w).code w := by
    rw [realize_exIn hM.transitive,mem_genericCode]
    have H (a : ZFSet.{u}) (ha : a ∈ (ρ d).1) := realize_genericPair hM
      (extend (extend ρ z) ⟨a,hM.transitive (ρ d).2 ha⟩) (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl t)) w ht
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨a,hd ▸ ha,(H a ha).1 h⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨a,hd.symm ▸ ha,(H a (hd.symm ▸ ha)).2 h⟩
  simp only [Language.Formula.realize_iff,realize_isMem,he,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨ext_on (fun _ h => hM.transitive (ρ s).2 h)
    (fun _ h => hM.transitive (hM.genericCode_mem w (ht ▸ (ρ t).2) (hd ▸ (ρ d).2)) h),fun h _ => h ▸ Iff.rfl⟩

theorem map_genericName [Top P] [Top R] (hM : ZFCMinus M) (hN : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (w : P → ZFSet.{u}) (v : R → ZFSet.{u}) (ht : w ⊤ ∈ M) (hjt : (j ⟨w ⊤,ht⟩).1 = v ⊤)
    (hd : ZFSet.range w ∈ M) (hjd : (j ⟨ZFSet.range w,hd⟩).1 = ZFSet.range v) :
    (j ⟨(genericTags.toName w).code w,hM.genericCode_mem w ht hd⟩).1 = (genericTags.toName v).code v := by
  let ρ : Fin 3 → M := ![⟨_,hM.genericCode_mem w ht hd⟩,⟨_,hd⟩,⟨_,ht⟩]
  exact (realize_isGenericName hN (j ∘ ρ) 0 1 2 v hjt hjd).1
    ((j.map_formula _ ρ).2 ((realize_isGenericName hM ρ 0 1 2 w rfl rfl).2 rfl))

namespace PosetIn
variable [Preorder P] [OrderTop P] [Preorder R] [OrderTop R] {w : P → ZFSet.{u}} {v : R → ZFSet.{u}}
    (m : PosetIn M w) (n : PosetIn N v) (j : M ↪ₑ[setLanguage] N)
    (hM : ZFCMinus M) (hN : ZFCMinus N) (ops : SeparationReplacement M) (hω : ClosedOmega M)
    (hcarrier : (j ⟨ZFSet.range w,m.carrier⟩).1 = ZFSet.range v)
    (e : P → R) (he : ∀ p, (j ⟨w p,m.conditions p⟩).1 = v (e p)) (htop : e ⊤ = ⊤)
    (horder : (j ⟨orderCode w,m.order⟩).1 = orderCode v)
    (hdef : ∀ {k} (φ : Fml (Fin k)), ∃ ψ, DefinesForcing m φ ψ ∧ DefinesForcing n φ ψ)
    {G : Set P} {H : Set R} (gG : FormulaGeneric (internalNames M w) G) (gH : FormulaGeneric (internalNames N v) H)
    (hg : ∀ p ∈ G, e p ∈ H) (hv : Function.Injective v)

private theorem top_in_filter {Q : Type u} [Preorder Q] [OrderTop Q] {T : Set (Name Q)} {F : Set Q}
    (h : FormulaGeneric T F) : ⊤ ∈ F := by
  obtain ⟨p,hp,_⟩ := (h.deciders 0).imp (.falsum : setLanguage.BoundedFormula (Fin 0) 0) .falsum Fin.elim0 Fin.elim0
  exact h.atomic.up le_top hp

include htop hv hM in
/-- The elementary lift extends the ground embedding on all ground elements. -/
theorem lift_ground (a : M) (ha : a.1 ∈ extension M w G) :
    (m.lift n j ops hN.transitive hω hcarrier e he horder hdef gG gH hg ⟨a.1,ha⟩).1 = (j a).1 := by
  let τ : internalNames M w := ⟨check a.1,hM.checkCode_mem w (m.conditions ⊤) a.2⟩
  have hvG : τ.1.val G = a.1 := val_check (top_in_filter gG) _
  let b : extension M w G := ⟨τ.1.val G,⟨τ.1,τ.2,rfl⟩⟩
  have hb : (⟨a.1,ha⟩ : extension M w G) = b := Subtype.ext hvG.symm
  rw [hb]
  have H := m.lift_val n j ops hN.transitive hω hcarrier e he horder hdef gG gH hg τ
  have hcode := (m.imageName_code j ops hN.transitive hω hcarrier τ).trans
    (map_check hM hN.transitive j w v (m.conditions ⊤) ((he ⊤).trans (congrArg v htop)) a)
  exact H.trans ((Name.val_eq_of_code_eq v hv _ hcode).trans (val_check (top_in_filter gH) _))

include htop hv hM in
/-- The image of the source generic filter under the lift is the target generic filter. -/
theorem lift_generic (hG : subsetCode w G ∈ extension M w G) :
    (m.lift n j ops hN.transitive hω hcarrier e he horder hdef gG gH hg ⟨subsetCode w G,hG⟩).1 = subsetCode v H := by
  let τ : internalNames M w := ⟨genericTags.toName w,hM.genericCode_mem w (m.conditions ⊤) m.carrier⟩
  have hvG : τ.1.val G = subsetCode w G := val_generic w G (top_in_filter gG)
  let b : extension M w G := ⟨τ.1.val G,⟨τ.1,τ.2,rfl⟩⟩
  have hb : (⟨subsetCode w G,hG⟩ : extension M w G) = b := Subtype.ext hvG.symm
  rw [hb]
  have hi := m.lift_val n j ops hN.transitive hω hcarrier e he horder hdef gG gH hg τ
  have hcode := (m.imageName_code j ops hN.transitive hω hcarrier τ).trans
    (map_genericName hM hN j w v (m.conditions ⊤) ((he ⊤).trans (congrArg v htop)) m.carrier hcarrier)
  exact hi.trans ((Name.val_eq_of_code_eq v hv _ hcode).trans (val_generic v H (top_in_filter gH)))

end PosetIn

end
end Forcing.SetFormula
