import StationaryPH.Forcing.BooleanWitness

namespace Forcing.BooleanLift
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : BooleanLift κ M N P Q R)

abbrev groundW (x : M) : A.W := ⟨x.1,ground_subset_extension A.ground (A.poset.conditions ⊤)
  (A.groundGeneric.top_mem A.poset) x.2⟩

include A in
theorem vertexM (i : κ.ord.toType) : vertex κ i ∈ M :=
  A.ground.transitive A.kappa_mem (mem_subsetCode.2 ⟨i,trivial,rfl⟩)

include A in
theorem vertexN (i : κ.ord.toType) : vertex κ i ∈ N :=
  A.model.transitive A.kappaN (mem_subsetCode.2 ⟨i,trivial,rfl⟩)

abbrev checkIn (x : N) := A.pR.checkInternal A.model x

abbrev evalArgs (b : A.names) (x : N) : Fin 3 → A.names := ![A.seedCheck,b,A.checkIn x]

abbrev evalAssertion (b : A.names) (x : N) : LowerSet R :=
  A.assertion (memEval (0 : Fin 3) 1 2) (A.evalArgs b x)

/-- A condition in the section may be strengthened below any (p,1) with p ∈ G. -/
theorem refine_axis {s : R} (hs : (A.π s).1 ∈ A.G) {p : P} (hp : p ∈ A.G) :
    ∃ t ≤ s, t ≤ A.axis p ∧ (A.π t).1 ∈ A.G ∧ (A.π t).2 = (A.π s).2 := by
  obtain ⟨k,hk,hks,hkp⟩ := A.generic.dir _ hs _ hp
  let t := A.π.symm (k,(A.π s).2)
  refine ⟨t,A.π.le_iff_le.1 ?_,A.π.symm.monotone ⟨hkp,le_top⟩,by simpa [t] using hk,by simp [t]⟩
  rw [show t = _ from rfl,A.π.apply_symm_apply]
  exact ⟨hks,le_rfl⟩

theorem positive_iff (a : A.algebra) : a ∉ A.ideal ↔ ∃ s ∈ A.groundValue a, (A.π s).1 ∈ A.G := by
  change A.seedValue a ≠ ⊥ ↔ _
  rw [← A.project_seed]; exact A.toPartialProduct.project_ne_bot

theorem agree_row (F : A.W) (a : A.algebra) (x : M) (hx : (A.j x).1 = x.1)
    (h : valueAt F.1 x.1 = (A.subsetVal a).1) :
    ∃ p ∈ A.G, ∀ s ≤ A.axis p, s ∈ A.groundValue a ↔ s ∈ A.evalAssertion (A.name F) ⟨x.1,hx ▸ (A.j x).2⟩ := by
  let z : Fin 3 → A.W := ![A.subsetVal a,F,A.groundW x]
  let φ := isValue (0 : Fin 3) 1 2
  obtain ⟨p,hp,H⟩ := A.forced φ z ((realize_isValue A.modelW.transitive z 0 1 2).2 h.symm)
  have H' := (holds_allSets _ _ _).1 H A.seedCheck
  obtain ⟨p',hp',he⟩ := A.name_check x
  rw [hx] at he
  obtain ⟨t,ht,htp,htp'⟩ := A.generic.dir _ hp _ hp'
  refine ⟨t,ht,fun s hs => ?_⟩
  have sp := hs.trans (A.π.symm.monotone (show (t,⊤) ≤ (p,⊤) from ⟨htp,le_rfl⟩))
  have sp' := hs.trans (A.π.symm.monotone (show (t,⊤) ≤ (p',⊤) from ⟨htp',le_rfl⟩))
  have H'' := holds_iff_at H' sp
  let B : Fin 3 → A.names := ![A.seedCheck,A.name F,A.name (A.groundW x)]
  have hh : s ∈ A.groundValue a ↔ Holds A.names (memEval (0 : Fin 3) 1 2) B s := by
    change _ ↔ Holds A.names _ B s
    have rel := holds_relabel (T := A.names) (memEval (0 : Fin 3) 1 2)
      ![(Sum.inr () : Fin 3 ⊕ Unit),.inl 1,.inl 2] (addArg (A.name ∘ z) A.seedCheck) s
    have ee : (addArg (A.name ∘ z) A.seedCheck) ∘ ![(Sum.inr () : Fin 3 ⊕ Unit),.inl 1,.inl 2] = B := by
      funext i; fin_cases i <;> rfl
    rw [ee] at rel
    exact H''.trans rel
  apply hh.trans
  apply forces_congr _ _ _ Fin.elim0 Fin.elim0 _ _ (fun i => i.elim0)
  intro i
  fin_cases i
  · exact Name.forcesEq_refl _ _
  · exact Name.forcesEq_refl _ _
  · exact Name.forcesEq_mono sp' he

theorem value_row (F : A.W) (a : A.algebra) (x : M) (hx : (A.j x).1 = x.1)
    (h : valueAt F.1 x.1 = (A.subsetVal a).1) :
    A.seedValue a = A.project (A.evalAssertion (A.name F) ⟨x.1,hx ▸ (A.j x).2⟩) := by
  obtain ⟨p,hp,hh⟩ := A.agree_row F a x hx h
  exact (A.project_seed a).symm.trans (A.project_agree hp hh)

theorem bounded_null (a : A.algebra) (i : κ.ord.toType) (hb : ∀ b ∈ a.1, b < i) : a ∈ A.ideal := by
  by_contra h
  obtain ⟨s,hsa,hs⟩ := (A.positive_iff a).1 h
  let x : M := ⟨vertex κ i,A.vertexM i⟩
  let z : Fin 2 → A.W := ![A.subsetVal a,A.groundW x]
  let φ : Fml (Fin 2) := allSets fun j y => (isMem y (j 0)).imp (isMem y (j 1))
  have H : φ.Realize z := by
    rw [show φ = _ from rfl,realize_allSets]; intro b
    rw [Language.Formula.realize_imp,realize_isMem,realize_isMem]
    rintro hb'
    obtain ⟨t,ht,he⟩ := mem_subsetCode.1 hb'
    exact he ▸ ordinalValue_mem.2 (hb t ht)
  obtain ⟨p,hp,hp'⟩ := A.forced φ z H
  obtain ⟨r,hrs,hrp,hr,_⟩ := A.refine_axis hs hp
  have hmem := ((holds_allSets _ _ _).1 hp' A.seedCheck) r hrp (Name.forcesMem_mono hrs hsa)
  obtain ⟨q,hq,hq'⟩ := A.name_check x
  obtain ⟨u,hur,huq,_,_⟩ := A.refine_axis hr hq
  have h := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono huq hq') (Name.forcesMem_mono hur hmem)
  change (check (kappaSet κ)).ForcesMem (check (A.j x).1) u at h
  have hab := (Name.forcesMem_check_iff _ _ u).1 h
  change kappaSet κ ∈ (A.j ⟨vertex κ i,A.vertexM i⟩).1 at hab
  rw [A.fixed i] at hab
  exact ZFSet.mem_asymm hab (mem_subsetCode.2 ⟨i,trivial,rfl⟩)

end
end Forcing.BooleanLift
