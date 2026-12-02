import StationaryPH.Square.SigmaMaps

namespace Square.Jensen.Skolem
open Set Function
universe u
noncomputable section

def paramSeed (S : Set ZFSet.{u}) (p : ZFSet.{u}) : Set ZFSet.{u} :=
  Set.range (fun s : S => ZFSet.pair s.1 p)

namespace ParamImage
variable {α : Ordinal.{u}} {S : Set ZFSet.{u}} (p : (level α).toSet)

def pair (s t : (level α).toSet) : (level α).toSet :=
  ⟨ZFSet.pair s.1 t.1,Closed.pairCode (level_closed α) s.2 t.2⟩

theorem seed_subset (sub : S ⊆ (level α).toSet) : paramSeed S p.1 ⊆ (level α).toSet := by
  rintro _ ⟨s,rfl⟩; exact Closed.pairCode (level_closed α) (sub s.2) p.2

private theorem image_pairs (sub : S ⊆ (level α).toSet)
    (pairs : ∀ a ∈ S, ∀ b ∈ S, ZFSet.pair a b ∈ S) :
    ∀ x ∈ image ∅ α (paramSeed S p.1), ∀ y ∈ image ∅ α (paramSeed S p.1),
    ZFSet.pair x y ∈ image ∅ α (paramSeed S p.1) := by
  rintro _ ⟨i,s,x,⟨a,ea⟩,hi,rfl⟩ _ ⟨j,t,y,⟨b,eb⟩,hj,rfl⟩
  let V := Fin 2 ⊕ Fin 8
  let m : Fin 2 → V := Sum.inl
  let n : Fin 8 → V := Sum.inr
  let R := (SigmaDef.pair.{u} (m 1) (n 0) (n 1)).conj ((SigmaDef.pair (n 0) (n 2) (n 3)).conj
    ((SigmaDef.pair (n 4) (n 2) (n 1)).conj ((SigmaDef.pair (n 5) (n 3) (n 1)).conj
    ((SigmaDef.graph i (n 4) (n 6)).conj ((SigmaDef.graph j (n 5) (n 7)).conj (SigmaDef.pair (m 0) (n 6) (n 7)))))))
  obtain ⟨k,hk⟩ := R.exTuple.witness
  let a' : (level α).toSet := ⟨a.1,sub a.2⟩
  let b' : (level α).toSet := ⟨b.1,sub b.2⟩
  let ab := pair a' b'
  let w := pair ab p
  let v : Fin 8 → (level α).toSet := ![ab,p,a',b',s,t,x,y]
  obtain ⟨z,hz,r,er0,er2,er4,er5,e6,e7,ez⟩ := hk α ∅ (amenable_empty _) w
    ⟨pair x y,v,rfl,rfl,ea.symm,eb.symm,hi,hj,rfl⟩
  change ZFSet.pair ab.1 p.1 = ZFSet.pair (r 0).1 (r 1).1 at er0
  change (r 0).1 = ZFSet.pair (r 2).1 (r 3).1 at er2
  change (r 4).1 = ZFSet.pair (r 2).1 (r 1).1 at er4
  change (r 5).1 = ZFSet.pair (r 3).1 (r 1).1 at er5
  change value ∅ α i (r 4) = some (r 6) at e6
  change value ∅ α j (r 5) = some (r 7) at e7
  change z.1 = ZFSet.pair (r 6).1 (r 7).1 at ez
  obtain ⟨e0,e1⟩ := ZFSet.pair_inj.1 er0
  obtain ⟨e2,e3⟩ := ZFSet.pair_inj.1 (e0.trans er2)
  rw [show r 4 = s from Subtype.ext (er4.trans ((congrArg₂ ZFSet.pair e2.symm e1.symm).trans ea))] at e6
  rw [show r 5 = t from Subtype.ext (er5.trans ((congrArg₂ ZFSet.pair e3.symm e1.symm).trans eb))] at e7
  rw [Option.some.inj (e6.symm.trans hi),Option.some.inj (e7.symm.trans hj)] at ez
  exact ⟨k,w,z,⟨⟨_,pairs _ a.2 _ b.2⟩,rfl⟩,hz,ez⟩

theorem closed (sub : S ⊆ (level α).toSet) (ne : S.Nonempty)
    (pairs : ∀ a ∈ S, ∀ b ∈ S, ZFSet.pair a b ∈ S) :
    WitnessClosed ∅ (image ∅ α (paramSeed S p.1)) α := by
  obtain ⟨a,ha⟩ := ne
  have h : (paramSeed S p.1).Nonempty := ⟨_,⟨⟨a,ha⟩,rfl⟩⟩
  intro ι _ φ v
  exact witnessClosed (amenable_empty _) (image_subset _ _ _) (h.mono (subset_image (amenable_empty _) (seed_subset p sub)))
    (image_pairs p sub pairs) (image_closed (amenable_empty _)) φ v

theorem contains (sub : S ⊆ (level α).toSet) (ne : S.Nonempty)
    (pairs : ∀ a ∈ S, ∀ b ∈ S, ZFSet.pair a b ∈ S) :
    S ⊆ image ∅ α (paramSeed S p.1) ∧ p.1 ∈ image ∅ α (paramSeed S p.1) := by
  have c := @WitnessClosed.rud _ _ _ (closed p sub ne pairs) (image_subset _ _ _)
  have h (s : S) : ZFSet.pair s.1 p.1 ∈ image ∅ α (paramSeed S p.1) :=
    subset_image (amenable_empty _) (seed_subset p sub) ⟨s,rfl⟩
  have g (s : S) (b : Bool) := Closed.term c (RudHistory.field b (Term.var (0 : Fin 1))) ![ZFSet.pair s.1 p.1]
    (fun i => by fin_cases i; exact h s)
  simp only [RudHistory.eval_field,Term.eval,Matrix.cons_val_zero,Auxiliary.part_pair] at g
  exact ⟨fun x hx => g ⟨x,hx⟩ false,g ⟨ne.choose,ne.choose_spec⟩ true⟩

end ParamImage
end
end Square.Jensen.Skolem
