import StationaryPH.Square.SkolemGraphs

namespace Square.Jensen.Skolem
open Set
universe u
noncomputable section

/-- The image of ω × S under the canonical partial Σ₁ Skolem function. -/
def image (A : Set ZFSet.{u}) (α : Ordinal.{u}) (S : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {z | ∃ (i : ℕ) (x y : (level α).toSet), x.1 ∈ S ∧ value A α i x = some y ∧ y.1 = z}

theorem image_subset (A : Set ZFSet.{u}) (α : Ordinal.{u}) (S : Set ZFSet.{u}) :
    image A α S ⊆ (level α).toSet := by
  rintro _ ⟨_,_,y,_,_,rfl⟩
  exact y.2

theorem subset_image {A S : Set ZFSet.{u}} {α : Ordinal.{u}} (am : Amenable (level α).toSet A)
    (sub : S ⊆ (level α).toSet) : S ⊆ image A α S := by
  obtain ⟨i,hi⟩ := (SigmaDef.eq.{u} (0 : Fin 2) 1).witness
  intro t ht
  let x : (level α).toSet := ⟨t,sub ht⟩
  obtain ⟨y,hy,h⟩ := hi α A am x ⟨x,rfl⟩
  exact ⟨i,x,y,ht,hy,congrArg Subtype.val h⟩

theorem image_closed {A S : Set ZFSet.{u}} {α : Ordinal.{u}}
    (am : Amenable (level α).toSet A) (j : ℕ) (x y : (level α).toSet)
    (hx : x.1 ∈ image A α S) (h : value A α j x = some y) : y.1 ∈ image A α S := by
  obtain ⟨i,t,x',ht,hi,ex⟩ := hx
  have ex' : x' = x := Subtype.ext ex
  subst x'
  let ij := ((SigmaDef.graph.{u} i (some (1 : Fin 2)) none).conj (SigmaDef.graph j none (some 0))).ex
  obtain ⟨k,hk⟩ := ij.witness
  obtain ⟨z,hz,m,hm,hz'⟩ := hk α A am t ⟨y,x,hi,h⟩
  change value A α i t = some m at hm
  change value A α j m = some z at hz'
  have em := Option.some.inj (hm.symm.trans hi)
  subst m
  exact ⟨k,t,z,ht,hz,congrArg Subtype.val (Option.some.inj (hz'.symm.trans h))⟩

theorem image_pairs {A S : Set ZFSet.{u}} {α : Ordinal.{u}} (am : Amenable (level α).toSet A)
    (pairs : ∀ x ∈ S, ∀ y ∈ S, ZFSet.pair x y ∈ S) :
    ∀ x ∈ image A α S, ∀ y ∈ image A α S, ZFSet.pair x y ∈ image A α S := by
  rintro _ ⟨i,s,x,hs,hi,rfl⟩ _ ⟨j,t,y,ht,hj,rfl⟩
  let F := Fin 2 ⊕ Fin 4
  let a : Fin 2 → F := Sum.inl
  let b : Fin 4 → F := Sum.inr
  let R := (SigmaDef.pair.{u} (a 1) (b 0) (b 1)).conj
    ((SigmaDef.graph i (b 0) (b 2)).conj
    ((SigmaDef.graph j (b 1) (b 3)).conj (SigmaDef.pair (a 0) (b 2) (b 3))))
  obtain ⟨k,hk⟩ := R.exTuple.witness
  let pair (v w : (level α).toSet) : (level α).toSet := ⟨ZFSet.pair v.1 w.1,Closed.pairCode (level_closed α) v.2 w.2⟩
  obtain ⟨z,hz,f,hp,h1,h2,hz'⟩ := hk α A am (pair s t) ⟨pair x y,![s,t,x,y],rfl,hi,hj,rfl⟩
  change ZFSet.pair s.1 t.1 = ZFSet.pair (f 0).1 (f 1).1 at hp
  change value A α i (f 0) = some (f 2) at h1
  change value A α j (f 1) = some (f 3) at h2
  change z.1 = ZFSet.pair (f 2).1 (f 3).1 at hz'
  obtain ⟨e1,e2⟩ := ZFSet.pair_inj.1 hp
  rw [← (Subtype.ext e1 : s = f 0)] at h1
  rw [← (Subtype.ext e2 : t = f 1)] at h2
  rw [Option.some.inj (h1.symm.trans hi),Option.some.inj (h2.symm.trans hj)] at hz'
  exact ⟨k,pair s t,z,pairs _ hs _ ht,hz,hz'⟩

/-- Jensen, remarks following Lemma 2.8. If S is closed under pairing, the image
of ω × S under h is a Σ₁ elementary substructure of (Jα,A). -/
theorem image_witnessClosed {A S : Set ZFSet.{u}} {α : Ordinal.{u}} (am : Amenable (level α).toSet A)
    (sub : S ⊆ (level α).toSet) (ne : S.Nonempty) (pairs : ∀ x ∈ S, ∀ y ∈ S, ZFSet.pair x y ∈ S) :
    WitnessClosed A (image A α S) α :=
  witnessClosed am (image_subset _ _ _) (ne.mono (subset_image am sub)) (image_pairs am pairs) (image_closed am)

/-- The collapse of the image of h on ω × S is some Jβ. -/
theorem image_condensation {A S : Set ZFSet.{u}} {α : Ordinal.{u}} (am : Amenable (level α).toSet A)
    (sub : S ⊆ (level α).toSet) (ne : S.Nonempty) (pairs : ∀ x ∈ S, ∀ y ∈ S, ZFSet.pair x y ∈ S) :
    ∃ β : Ordinal.{u}, ∃ j : (level β).toSet → (level α).toSet,
      Set.range (fun z => (j z).1) = image A α S ∧
      ∀ {ι : Type} [Fintype ι] (φ : PredicateDelta (Option ι)) (v : ι → (level β).toSet),
        (∃ y : (level α).toSet, φ.eval A (env (fun i => (j (v i)).1) y.1)) ↔
        ∃ y : (level β).toSet, φ.eval (collapsedPredicate (image A α S) A) (env (fun i => (v i).1) y.1) := by
  obtain ⟨β,j,rj,_,ej⟩ := WitnessClosed.condensation (image_subset A α S) (image_witnessClosed am sub ne pairs)
  exact ⟨β,j,rj,@ej⟩

end
end Square.Jensen.Skolem
