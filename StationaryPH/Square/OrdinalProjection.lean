import StationaryPH.Square.LevelEnumeration

namespace Square.Jensen.Projection
open Set Function Extraction.InternalSets
open OrdinalPairs (Index ord ord_mem Enumeration)
open Constructible (ordinal mem_ordinal ordinal_rank_eq rank_ordinal)
open scoped Ordinal
universe u
noncomputable section

/-- A Σ₁ partial function from a subset of d onto Jα. -/
def Projects (α : Ordinal.{u}) (d : ZFSet.{u}) : Prop :=
  ∃ R : (Fin 2 → (level α).toSet) → Prop, SigmaAt α R ∧
    (∀ x y z : (level α).toSet, x.1 ∈ d → R ![x,y] → R ![x,z] → y = z) ∧
    ∀ y : (level α).toSet, ∃ x : (level α).toSet, x.1 ∈ d ∧ R ![x,y]

theorem bounded_iff_projects (α : Ordinal.{u}) :
    BoundedSurjection α ↔ ∃ d : (level α).toSet, Projects α d.1 := by
  constructor
  · rintro ⟨n,F,hF,p,d,uniq,onto⟩
    let f : Option (Option (Fin n)) → Fin 2 ⊕ Fin n := fun i => i.elim (Sum.inl 1)
      (fun j => j.elim (Sum.inl 0) Sum.inr)
    let R (v : Fin 2 → (level α).toSet) := F α ∅ (add (add p (v 0)) (v 1))
    have hR : SigmaAt α R := by
      apply (SigmaAt.param p (hF.map f)).congr
      intro v
      have e : Sum.elim v p ∘ f = add (add p (v 0)) (v 1) := by funext i; rcases i with _|(_|i) <;> rfl
      rw [e]
    exact ⟨d,R,hR,uniq,onto⟩
  · rintro ⟨d,R,hR,uniq,onto⟩
    obtain ⟨p,F,hF,h⟩ := hR.oneParameter ⟨d.1,d.2⟩
    let f : Option (Fin 2) → Option (Option (Fin 1)) := fun i => i.elim (some (some 0)) (fun j => ![some none,none] j)
    let q : Fin 1 → (level α).toSet := fun _ => p
    have e (x y : (level α).toSet) : add (add q x) y ∘ f = add ![x,y] p := by
      funext i; rcases i with _|j
      · rfl
      · fin_cases j <;> rfl
    refine ⟨1,_,hF.map f,q,d,fun x y z hd hy hz => ?_,fun y => ?_⟩
    · apply uniq x y z hd ((h ![x,y]).1 (e x y ▸ hy)) ((h ![x,z]).1 (e x z ▸ hz))
    · obtain ⟨x,hx,hr⟩ := onto y
      exact ⟨x,hx,e x y ▸ (h _).2 hr⟩

private theorem pull {α γ : Ordinal.{u}} (lt : γ < α) {d : ZFSet.{u}} (sub : d ⊆ level γ)
    (dx : d ∈ level α) (hd : Projects α d) : Projects α (ordinal (ω*γ)) := by
  obtain ⟨R,hR,unique,onto⟩ := hd
  let E := levelEnumeration γ
  let G : (level α).toSet := ⟨E.graph,level_mono (Order.succ_le_iff.2 lt) E.graph_mem⟩
  let D : (level α).toSet := ⟨d,dx⟩
  let V := Option (Fin 2)
  let mem := SigmaAt.param (fun _ : Unit => D) (SigmaDef.ofDelta (PredicateDelta.pure (Delta.mem (Sum.inl (none : V)) (Sum.inr ()))))
  let F := ((SigmaAt.appConst (some (0 : Fin 2)) none G).conj (mem.conj (hR.map ![none,some 1]))).ex
  refine ⟨_,F,?_,?_⟩
  · rintro x y z _ ⟨a,ea,ha,ra⟩ ⟨b,eb,hb,rb⟩
    change a.1 = valueAt G.1 x.1 at ea
    change b.1 = valueAt G.1 x.1 at eb
    have e : b = a := Subtype.ext (eb.trans ea.symm)
    subst b
    apply unique a y z ha
    · have eq : (add ![x,y] a) ∘ ![none,some 1] = ![a,y] := by funext i; fin_cases i <;> rfl
      exact eq ▸ ra
    · have eq : (add ![x,z] a) ∘ ![none,some 1] = ![a,z] := by funext i; fin_cases i <;> rfl
      exact eq ▸ rb
  · intro y
    obtain ⟨x,hx,hr⟩ := onto y
    obtain ⟨i,ei⟩ := E.onto ⟨x.1,sub hx⟩
    let a : (level α).toSet := ⟨ord i,level_mono lt.le (ord_mem i)⟩
    refine ⟨a,mem_ordinal.2 ⟨i.1,i.2,rfl⟩,x,(congrArg Subtype.val ei).symm.trans (E.apply_graph i).symm,hx,?_⟩
    have eq : add ![a,y] x ∘ ![none,some 1] = ![x,y] := by funext j; fin_cases j <;> rfl
    exact eq ▸ hr

private theorem succ_projects {γ : Ordinal.{u}} (nz : 0 < γ) : Projects (Order.succ γ) (ordinal (ω*γ)) := by
  let α := Order.succ γ
  let E := levelEnumeration α
  let C := OrdinalPairs.successorCompression nz (OrdinalPairs.enumeration γ)
  let F := ((C.definable.map ![none,some (0 : Fin 2)]).conj (E.definable.map ![none,some (1 : Fin 2)])).ex
  refine ⟨_,F,?_,?_⟩
  · rintro x y z _ ⟨a,⟨i,ei,ef⟩,j,ej,ey⟩ ⟨b,⟨k,ek,ekf⟩,l,el,ez⟩
    change a.1 = ord i at ei; change a.1 = ord j at ej
    change b.1 = ord k at ek; change b.1 = ord l at el
    change x.1 = ord (C.push i) at ef; change x.1 = ord (C.push k) at ekf
    have eq := C.inj (OrdinalPairs.ord_inj γ (ef.symm.trans ekf))
    have jl := (OrdinalPairs.ord_inj α (ej.symm.trans ei)).trans (eq.trans (OrdinalPairs.ord_inj α (ek.symm.trans el)))
    exact ey.trans ((congrArg E.value jl).trans ez.symm)
  · intro y; obtain ⟨i,h⟩ := E.onto y
    let a : (level α).toSet := ⟨ord i,ord_mem i⟩
    let x : (level α).toSet := ⟨ord (C.push i),level_mono (Order.le_succ γ) (ord_mem _)⟩
    exact ⟨x,mem_ordinal.2 ⟨_,(C.push i).2,rfl⟩,a,⟨i,rfl,rfl⟩,i,rfl,h.symm⟩

/-- Jensen, Lemma 2.13(ii) ↔ (iii). Every Σ₁ predicate on Jα is amenable
iff no Σ₁ function on a subset of an ordinal below ωα maps onto Jα. -/
theorem allAmenable_iff_no_ordinal_projection (α : Ordinal.{u}) :
    AllAmenable α ↔ ¬∃ η < ω*α, Projects α (ordinal η) := by
  refine ⟨fun h ⟨η,hη,p⟩ => (allAmenable_iff α).1 h ((bounded_iff_projects α).2 ⟨⟨_,(ordinal_mem_level _ _).2 hη⟩,p⟩),?_⟩
  intro none
  induction α using Ordinal.limitRecOn with
  | H₁ =>
    intro n P hR q d hd; exact (ZFSet.not_mem_empty _ (level_zero ▸ hd)).elim
  | H₂ γ _ =>
    rcases eq_or_lt_of_le (Ordinal.zero_le γ) with e|nz
    · subst γ; rw [Order.succ_eq_add_one,zero_add]; exact fun _ _ _ _ => amenable_one _
    · exact (none ⟨ω*γ,Ordinal.mul_lt_mul_of_pos_left (Order.lt_succ γ) Ordinal.omega0_pos,succ_projects nz⟩).elim
  | H₃ α lim _ =>
    apply (allAmenable_iff α).2
    intro h
    obtain ⟨d,hd⟩ := (bounded_iff_projects α).1 h
    obtain ⟨γ,lt,hγ⟩ := mem_level.1 d.2
    let δ := Order.succ γ
    have δlt : δ < α := lim.succ_lt lt
    have hm : d.1 ∈ level δ := level_succ γ ▸ hγ
    exact none ⟨ω*δ,Ordinal.mul_lt_mul_of_pos_left δlt Ordinal.omega0_pos,pull δlt (fun _ h => level_transitive _ _ hm h) d.2 hd⟩

end
end Square.Jensen.Projection
