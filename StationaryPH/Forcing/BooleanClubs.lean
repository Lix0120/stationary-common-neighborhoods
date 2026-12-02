import StationaryPH.Forcing.BooleanCompleteness

namespace Forcing.BooleanLift
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : BooleanLift κ M N P Q R)

theorem checked_mem_name (a : A.algebra) {i : κ.ord.toType} (hi : i ∈ a.1) :
    ∃ p ∈ A.G, (check (vertex κ i)).ForcesMem (A.name (A.subsetVal a)).1 (A.axis p) := by
  let x : M := ⟨_,A.vertexM i⟩
  let z : Fin 2 → A.W := ![A.groundW x,A.subsetVal a]
  obtain ⟨p,hp,H⟩ := A.forced (isMem (0 : Fin 2) 1) z ((realize_isMem _ _ _).2 (mem_subsetCode.2 ⟨i,hi,rfl⟩))
  obtain ⟨q,hq,Hq⟩ := A.name_check x
  rw [show (A.j x).1 = vertex κ i from A.fixed i _] at Hq
  obtain ⟨t,ht,htp,htq⟩ := A.generic.dir _ hp _ hq
  have htp' : A.axis t ≤ A.axis p := A.π.symm.monotone ⟨htp,le_rfl⟩
  have htq' : A.axis t ≤ A.axis q := A.π.symm.monotone ⟨htq,le_rfl⟩
  exact ⟨t,ht,Name.forcesMem_congr (Name.forcesEq_mono htq' Hq) (Name.forcesEq_refl _ _) (Name.forcesMem_mono htp' H)⟩

private def gap : Fml (Fin 2) := exIn 0 fun j x => allSets fun k b =>
  (isMem b (k (j 1))).imp ((isMem b (k (j 0))).imp (isMem (k x) b).not)

private theorem realize_gap {V : Set ZFSet.{u}} (hV : Transitive V) (a : Fin 2 → V) :
    gap.Realize a ↔ ∃ x ∈ (a 0).1, ∀ b ∈ (a 1).1, b ∈ (a 0).1 → x ∉ b := by
  simp only [gap,realize_exIn hV,realize_allSets,Language.Formula.realize_imp,Language.Formula.realize_not,
    realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  exact exists_congr fun x => and_congr_right fun _ => ⟨fun H b hb => H ⟨b,hV (a 1).2 hb⟩ hb,
    fun H b hb => H b.1 hb⟩

/-- Every internal club has null complement. -/
theorem club_compl_null (a : A.algebra) (hC : IsClub a.1) (hne : Nonempty κ.ord.toType) : aᶜ ∈ A.ideal := by
  by_contra hn
  obtain ⟨s,hsa,hG⟩ := (A.positive_iff aᶜ).1 hn
  let b₀ := hne.some
  let x₀ : M := ⟨_,A.vertexM b₀⟩
  let z : Fin 3 → A.W := ![A.subsetVal aᶜ,A.groundW x₀,A.subsetVal a]
  let φ : Fml (Fin 3) := allIn 0 fun i y =>
    (isMem (i 1) y).imp (gap.relabel ![y,i 2])
  have hφ : φ.Realize z := by
    rw [show φ = _ from rfl,realize_allIn A.modelW.transitive]
    intro y hy
    rw [Language.Formula.realize_imp,realize_isMem,Language.Formula.realize_relabel,realize_gap A.modelW.transitive]
    intro h₀
    obtain ⟨b,hb,hy'⟩ := mem_subsetCode.1 hy
    change b ∉ a.1 at hb
    change vertex κ b₀ ∈ y at h₀
    change ∃ x ∈ y, ∀ d ∈ subsetCode (vertex κ) a.1, d ∈ y → x ∉ d
    subst y
    by_contra! h
    apply hb
    apply hC.closed b ⟨b₀,ordinalValue_mem.1 h₀⟩
    intro d hd
    obtain ⟨y,hy,hyb,hdy⟩ := h (vertex κ d) (ordinalValue_mem.2 hd)
    obtain ⟨c,hc,rfl⟩ := mem_subsetCode.1 hy
    exact ⟨c,hc,ordinalValue_mem.1 hdy,ordinalValue_mem.1 hyb⟩
  obtain ⟨p,hp,Hp⟩ := A.forced φ z hφ
  obtain ⟨t,ht,htp,htG,_⟩ := A.refine_axis hG hp
  have Ht := ((holds_allSets _ _ _).1 Hp A.seedCheck) t htp (Name.forcesMem_mono ht hsa)
  obtain ⟨p',hp',He⟩ := A.name_check x₀
  rw [show (A.j x₀).1 = vertex κ b₀ from A.fixed b₀ _] at He
  obtain ⟨r,hrt,hrp,hrG,_⟩ := A.refine_axis htG hp'
  have hm : (A.name (A.groundW x₀)).1.ForcesMem A.seedCheck.1 r :=
    Name.forcesMem_congr (Name.forcesEq_symm (Name.forcesEq_mono hrp He)) (Name.forcesEq_refl _ _)
      ((Name.forcesMem_check_iff (vertex κ b₀) (kappaSet κ) r).2 (mem_subsetCode.2 ⟨b₀,trivial,rfl⟩))
  have Hr := Ht r hrt hm
  let t' : Fin 2 → Fin 3 ⊕ Unit := ![.inr (),.inl 2]
  let a' := addArg (A.name ∘ z) A.seedCheck
  have Hrel := (holds_relabel (T := A.names) gap t' a' r).1 Hr
  let ρ : Fin 2 → A.names := ![A.seedCheck,A.name (A.subsetVal a)]
  have eρ : a' ∘ t' = ρ := by funext j; fin_cases j <;> rfl
  rw [eρ] at Hrel
  obtain ⟨u,_,hu,_,y,hy,Hy⟩ := A.checked_witness_below (0 : Fin 2) _ ρ (D := ⟨_,A.kappaN⟩) rfl hrG Hrel _ le_rfl
  obtain ⟨i,_,hi⟩ := mem_subsetCode.1 hy
  obtain ⟨j,hj,hij⟩ := hC.unbounded i
  obtain ⟨p'',hp'',Hj⟩ := A.checked_mem_name a hj
  obtain ⟨v,hvu,hvp,_,_⟩ := A.refine_axis hu hp''
  let n := A.checkIn ⟨_,A.vertexN j⟩
  have H := (holds_allSets _ _ _).1 Hy n v hvu (Name.forcesMem_mono hvp Hj) v le_rfl
    ((Name.forcesMem_check_iff (vertex κ j) (kappaSet κ) v).2 (mem_subsetCode.2 ⟨j,trivial,rfl⟩))
  apply H v le_rfl
  apply (Name.forcesMem_check_iff _ _ v).2
  change y.1 ∈ vertex κ j
  rw [← hi]
  exact ordinalValue_mem.2 hij

end
end Forcing.BooleanLift
