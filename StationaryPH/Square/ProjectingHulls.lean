import StationaryPH.Square.TransitiveSkolem

namespace Square.Jensen.Skolem
open Set Function
open Constructible (ordinal)
open scoped Ordinal
universe u
noncomputable section

/-- A transitive, Σ₁ witness-closed substructure contains witnesses for Σ₁
formulas with parameters from the substructure. -/
theorem WitnessClosed.sigma {A X : Set ZFSet.{u}} {α : Ordinal.{u}} (hc : WitnessClosed A X α) (sub : X ⊆ (level α).toSet)
    (tr : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ X → y ∈ x → y ∈ X) {ι : Type} [Fintype ι]
    {P : SigmaDef.Pred.{u} (Option ι)} (defP : SigmaDef P) (v : ι → (level α).toSet)
    (hX : ∀ i, (v i).1 ∈ X) (h : ∃ y : (level α).toSet, P α A (fun i => i.elim y v)) :
    ∃ y : (level α).toSet, y.1 ∈ X ∧ P α A (fun i => i.elim y v) := by
  obtain ⟨y,hy⟩ := h
  have nw : (level α).toSet.Nonempty := ⟨y.1,y.2⟩
  obtain ⟨φ,hφ⟩ := defP
  obtain ⟨d,hd⟩ := (hφ α A nw _).2 hy
  let f (j : Option (Option ι)) : Option (Option (Option ι)) :=
    j.elim none (fun k => k.elim (some none) (fun i => some (some (some i))))
  let ψ := PredicateDelta.atPair.{u} none (φ.map f)
  let w (i) := (v i).1
  have sem (p : ZFSet.{u}) (x t : (level α).toSet) :
      (φ.map f).eval A (env (env (env w p) x.1) t.1) ↔ φ.eval A (env (fun j : Option ι => (j.elim x v).1) t.1) := by
    rw [PredicateDelta.eval_map]
    have e : env (env (env w p) x.1) t.1 ∘ f = env (fun j : Option ι => (j.elim x v).1) t.1 := by
      funext j; rcases j with _|(_|_) <;> rfl
    rw [e]
  have h : ∃ z : (level α).toSet, ψ.eval A (env w z.1) :=
    ⟨⟨_,Closed.pairCode (level_closed _) y.2 d.2⟩,(PredicateDelta.eval_atPair A _ _ _).2
      ⟨y.1,d.1,rfl,(sem _ _ _).2 hd⟩⟩
  obtain ⟨p,hp⟩ := hc ψ (fun i => ⟨w i,hX i⟩) h
  obtain ⟨a,b,e,he⟩ := (PredicateDelta.eval_atPair A _ _ _).1 hp
  change p.1 = ZFSet.pair a b at e
  have pair_components {S : Set ZFSet.{u}} (tr : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ S → y ∈ x → y ∈ S) {a b : ZFSet.{u}}
      (h : ZFSet.pair a b ∈ S) : a ∈ S ∧ b ∈ S := by
    have ht : ({a,b} : ZFSet.{u}) ∈ S := tr h (ZFSet.mem_pair.2 (Or.inr rfl))
    exact ⟨tr ht (ZFSet.mem_pair.2 (Or.inl rfl)),tr ht (ZFSet.mem_pair.2 (Or.inr rfl))⟩
  have hx := pair_components tr (e ▸ p.2)
  have hα : ZFSet.pair a b ∈ level α := e ▸ sub p.2
  have ab := pair_components (S := (level α).toSet) (fun {_ _} h ht => level_transitive α _ h ht) hα
  exact ⟨⟨a,ab.1⟩,hx.1,(hφ α A nw _).1 ⟨⟨b,ab.2⟩,(sem _ ⟨a,ab.1⟩ ⟨b,ab.2⟩).1 he⟩⟩

/-- A Σ₁ map on a subset of a J-level with cofinal range in the ordinals
of Jα makes its Skolem hull all of Jα (Jensen, proof of Lemma 2.13). -/
theorem image_eq_of_cofinal {S : Set ZFSet.{u}} {α : Ordinal.{u}} (sub : S ⊆ (level α).toSet)
    (ne : S.Nonempty) (tr : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ S → y ∈ x → y ∈ S)
    (pairs : ∀ x ∈ S, ∀ y ∈ S, ZFSet.pair x y ∈ S) {n : ℕ}
    {P : SigmaDef.Pred.{u} (Option (Fin (n+1)))} (defP : SigmaDef P)
    (p : Fin n → (level α).toSet) (hp : ∀ i, (p i).1 ∈ S)
    (unique : ∀ x y z : (level α).toSet, P α ∅ (fun i => i.elim y (Fin.cons x p)) →
      P α ∅ (fun i => i.elim z (Fin.cons x p)) → y = z)
    (cofinal : ∀ ξ < ω * α, ∃ (x y : (level α).toSet) (η : Ordinal.{u}), x.1 ∈ S ∧ ξ ≤ η ∧
      y.1 = ordinal η ∧ P α ∅ (fun i => i.elim y (Fin.cons x p))) :
    image ∅ α S = (level α).toSet := by
  obtain ⟨β,le,eq⟩ := image_eq_level sub ne tr pairs
  have am := amenable_empty α
  have sX := subset_image am sub
  have hc := @image_witnessClosed _ _ _ am sub ne pairs
  suffices β = α from this ▸ eq
  by_contra! hn
  have lt : β < α := lt_of_le_of_ne le hn
  obtain ⟨x,y,η,hx,he,ey,hy⟩ := cofinal (ω*β) (Ordinal.mul_lt_mul_of_pos_left lt Ordinal.omega0_pos)
  let v : Fin (n+1) → (level α).toSet := Fin.cons x p
  have hv (i : Fin (n+1)) : (v i).1 ∈ image ∅ α S := by
    exact Fin.cases (sX hx) (fun j => sX (hp j)) i
  have htr : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ image ∅ α S → y ∈ x → y ∈ image ∅ α S := by
    rw [eq]; exact fun _ _ h ht => level_transitive β _ h ht
  obtain ⟨z,hz,hz'⟩ := WitnessClosed.sigma hc (image_subset _ _ _) htr defP v hv ⟨y,hy⟩
  have e := unique x z y hz' hy
  rw [e,ey,eq] at hz
  exact not_lt_of_ge he ((ordinal_mem_level β η).1 hz)

end
end Square.Jensen.Skolem
