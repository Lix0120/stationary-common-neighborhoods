import StationaryPH.Square.ParameterImage

namespace Square.Jensen.Skolem
open Set Function
open Projection (add)
universe u
noncomputable section

private def unary (F : SigmaDef.Pred.{u} (Option Unit)) (α : Ordinal.{u})
    (x p : (level α).toSet) := F α ∅ (add (fun _ => x) p)

private theorem unary_def {F : SigmaDef.Pred.{u} (Option Unit)} (defF : SigmaDef F)
    {α : Ordinal.{u}} (p : (level α).toSet) : SigmaAt α (fun v : Unit → (level α).toSet => unary F α (v ()) p) := by
  let f : Option Unit → Unit ⊕ Unit := fun i => i.elim (Sum.inr ()) Sum.inl
  apply (SigmaAt.param (fun _ : Unit => p) (defF.map f)).congr
  intro v
  have eq : Sum.elim v (fun _ : Unit => p) ∘ f = add (fun _ => v ()) p := by
    funext i; rcases i with _|⟨⟩ <;> rfl
  exact iff_of_eq (congrArg (F α ∅) eq)

private theorem unary_lift {X : Set ZFSet.{u}} {α β : Ordinal.{u}} (j : CollapseMap X α β)
    {F : SigmaDef.Pred.{u} (Option Unit)} (defF : SigmaDef F) (x p : (level β).toSet) :
    unary F α (j.toFun x) (j.toFun p) ↔ unary F β x p := by
  let v : Option Unit → (level β).toSet := add (fun _ => x) p
  have eq : j.toFun ∘ v = add (fun _ => j.toFun x) (j.toFun p) := by funext i; cases i <;> rfl
  have h := j.lift F defF v ⟨x.1,x.2⟩
  rw [eq] at h
  exact h

private theorem recover {α γ : Ordinal.{u}} (le : γ ≤ α) {B : ZFSet.{u}} (sub : B ⊆ level γ)
    {F : SigmaDef.Pred.{u} (Option Unit)} (defF : SigmaDef F) (p : (level α).toSet)
    (h : ∀ (x : (level α).toSet), x.1 ∈ level γ → (unary F α x p ↔ x.1 ∈ B)) :
    B ∈ level (Order.succ α) := by
  rcases le.eq_or_lt with rfl|lt
  · exact SigmaAt.mem_succ sub (unary_def defF p) (fun x => (h x x.2).symm)
  · let l : (level α).toSet := ⟨level γ,level_mem_level lt⟩
    let m := SigmaAt.param (fun _ : Unit => l)
      (SigmaDef.ofDelta.{u} (PredicateDelta.pure (Delta.mem (Sum.inl ()) (Sum.inr ()))))
    apply SigmaAt.mem_succ (sub.trans (level_mono lt.le)) (m.conj (unary_def defF p))
    intro x
    exact ⟨fun hx => ⟨sub hx,(h x (sub hx)).2 hx⟩,fun ⟨hx,b⟩ => (h x hx).1 b⟩

private theorem fixed_range {α γ : Ordinal.{u}} (le : γ ≤ α) (p : (level α).toSet)
    (j : CollapseMap (image ∅ α (paramSeed (level γ).toSet p.1)) α α) (jp : j.toFun p = p)
    (fixes : ∀ x : (level α).toSet, x.1 ∈ level γ → j.toFun x = x) :
    image ∅ α (paramSeed (level γ).toSet p.1) = (level α).toSet := by
  apply Set.Subset.antisymm (image_subset _ _ _)
  intro y hy
  let z : (level α).toSet := ⟨y,hy⟩
  have hj : (j.toFun z).1 ∈ image ∅ α (paramSeed (level γ).toSet p.1) := j.range_eq.subset (Set.mem_range_self z)
  obtain ⟨i,t,w,⟨a,e⟩,hi,ew⟩ := hj
  let a' : (level α).toSet := ⟨a.1,level_mono le a.2⟩
  have ht : (j.toFun t).1 = ZFSet.pair (j.toFun a').1 (j.toFun p).1 :=
    (j.lift _ (SigmaDef.pair.{u} (0 : Fin 3) 1 2) ![t,a',p] ⟨y,hy⟩).2 e.symm
  rw [jp,fixes a' a.2] at ht
  have fixed : j.toFun t = t := Subtype.ext (ht.trans e)
  have hh : value ∅ α i (j.toFun t) = some (j.toFun z) := by rw [fixed,hi,Subtype.ext ew]
  have back : value ∅ α i t = some z := (j.lift _ (SigmaDef.graph i (0 : Fin 2) 1) ![t,z] ⟨y,hy⟩).1 hh
  exact ⟨i,t,z,⟨a,e⟩,back,rfl⟩

/-- Jensen, proof of Lemma 3.1 for Σ₁. A new definable subset of Jγ
gives a parameter p with h″(ω × {⟨x,p⟩ | x ∈ Jγ}) = Jα. -/
theorem newSubset_image {α γ : Ordinal.{u}} (pos : 0 < γ) (le : γ ≤ α)
    {B : ZFSet.{u}} (sub : B ⊆ level γ) (missing : B ∉ level α)
    (defB : SigmaAt α (fun v : Unit → (level α).toSet => (v ()).1 ∈ B)) :
    ∃ p : (level α).toSet, image ∅ α (paramSeed (level γ).toSet p.1) = (level α).toSet := by
  have ne : (level γ).toSet.Nonempty := ⟨level 0,level_mem_level pos⟩
  obtain ⟨p,F,defF,spec⟩ := defB.oneParameter (ne.mono (level_mono le))
  let Good : Set (level α).toSet := {z | ∀ x : (level α).toSet, x.1 ∈ level γ → (unary F α x z ↔ x.1 ∈ B)}
  have good : Good.Nonempty := ⟨p,fun x _ => spec (fun _ => x)⟩
  let r := fun x y : (level α).toSet => CanonicalOrder.before x.1 y.1
  letI : IsWellOrder _ r := CanonicalOrder.wellOrder α
  let wf := IsWellFounded.wf (r := r)
  let q := wf.min Good good
  have hq : q ∈ Good := wf.min_mem _ good
  let X := image ∅ α (paramSeed (level γ).toSet q.1)
  have pairs : ∀ a ∈ level γ, ∀ b ∈ level γ, ZFSet.pair a b ∈ level γ :=
    fun _ ha _ hb => Closed.pairCode (level_closed _) ha hb
  have closed : WitnessClosed ∅ X α := ParamImage.closed q (level_mono le) ne pairs
  obtain ⟨sx,qx⟩ := ParamImage.contains q (level_mono le) ne pairs
  obtain ⟨β,hβα,⟨j⟩⟩ := WitnessClosed.collapseMap closed (image_subset _ _ _)
  have fixed := @CollapseMap.fixes _ _ _ j (level γ).toSet (fun _ _ hx hy => level_transitive γ _ hx hy) sx
  have ge : γ ≤ β := by
    by_contra! lt
    obtain ⟨t,e,_⟩ := fixed (level_mem_level lt)
    exact ZFSet.mem_irrefl _ (e ▸ t.2)
  have range_q : q.1 ∈ Set.range (fun t => (j.toFun t).1) := by rw [j.range_eq]; exact qx
  obtain ⟨q',eq⟩ := range_q
  have h (x : (level β).toSet) (hx : x.1 ∈ level γ) : unary F β x q' ↔ x.1 ∈ B := by
    obtain ⟨t,e,fe⟩ := fixed hx
    have jt : (j.toFun x).1 = x.1 := (congrArg (fun b => (j.toFun b).1) (Subtype.ext e).symm).trans fe
    have H := (unary_lift j defF x q').symm
    rw [show j.toFun q' = q from Subtype.ext eq] at H
    have hqj := hq (j.toFun x) (jt.symm ▸ hx)
    rw [jt] at hqj
    exact H.trans hqj
  have same : β = α := hβα.eq_of_not_lt (fun lt => missing (level_mono (Order.succ_le_iff.2 lt) (recover ge sub defF q' h)))
  subst β
  have q'e : q' = q := by
    rcases trichotomous_of r q' q with lt|e|lt
    · exact (wf.not_lt_min Good good h lt).elim
    · exact e
    · exact (j.nondecreasing q' (show r (j.toFun q') q' from (Subtype.ext eq : j.toFun q' = q) ▸ lt)).elim
  subst q'
  refine ⟨q,fixed_range le q j (Subtype.ext eq) ?_⟩
  intro x hx
  obtain ⟨t,e,fe⟩ := fixed hx
  exact Subtype.ext ((congrArg (fun b => (j.toFun b).1) (Subtype.ext e).symm).trans fe)

end
end Square.Jensen.Skolem
