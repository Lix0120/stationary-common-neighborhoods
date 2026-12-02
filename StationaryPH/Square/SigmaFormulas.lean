import StationaryPH.Square.SkolemCondensation

namespace Square.Jensen
open Set Function
universe u
noncomputable section

/-- Uniform Σ₁ definability over the nonempty structures (Jα,A). -/
def SigmaDef {ι : Type} (P : (α : Ordinal.{u}) → Set ZFSet.{u} → (ι → (level α).toSet) → Prop) : Prop :=
  ∃ φ : PredicateDelta (Option ι), ∀ α A, (level α).toSet.Nonempty → ∀ v,
    (∃ t : (level α).toSet, φ.eval A (env (fun i => (v i).1) t.1)) ↔ P α A v

namespace SigmaDef
variable {ι σ : Type}
abbrev Pred (ι : Type) := (α : Ordinal.{u}) → Set ZFSet.{u} → (ι → (level α).toSet) → Prop

theorem congr {P Q : Pred.{u} ι} (h : SigmaDef P)
    (e : ∀ α A v, P α A v ↔ Q α A v) : SigmaDef Q :=
  ⟨h.choose,fun α A ne v => (h.choose_spec α A ne v).trans (e α A v)⟩

theorem ofDelta (φ : PredicateDelta ι) : SigmaDef (fun _ A v => φ.eval A (fun i => (v i).1)) := by
  refine ⟨φ.map some,?_⟩
  rintro α A ⟨x,hx⟩ v
  simp only [PredicateDelta.eval_map]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨⟨x,hx⟩,h⟩⟩

theorem map {P : Pred.{u} ι} (h : SigmaDef P) (f : ι → σ) :
    SigmaDef (fun α A v => P α A (v ∘ f)) := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ.map (Option.map f),fun α A ne v => ?_⟩
  simpa only [PredicateDelta.eval_map,env_comp_map,Function.comp_apply] using hφ α A ne (v ∘ f)

private theorem parts {α : Ordinal.{u}} {x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ level α) :
    x ∈ level α ∧ y ∈ level α := by
  have ht : ({x,y} : ZFSet.{u}) ∈ level α := level_transitive α _ h (ZFSet.mem_pair.2 (Or.inr rfl))
  exact ⟨level_transitive α _ ht (ZFSet.mem_pair.2 (Or.inl rfl)),
    level_transitive α _ ht (ZFSet.mem_pair.2 (Or.inr rfl))⟩

private abbrev old (i : ι) : Option (Option (Option ι)) := some (some (some i))

theorem conj {P Q : Pred.{u} ι} (hP : SigmaDef P) (hQ : SigmaDef Q) :
    SigmaDef (fun α A v => P α A v ∧ Q α A v) := by
  obtain ⟨φ,hφ⟩ := hP
  obtain ⟨ψ,hψ⟩ := hQ
  let f (j : Option ι) := j.elim (some none) old
  let g (j : Option ι) := j.elim none old
  let χ := PredicateDelta.atPair.{u} none ((φ.map f).conj (ψ.map g))
  refine ⟨χ,fun α A ne v => ?_⟩
  change _ ↔ P α A v ∧ Q α A v
  rw [← hφ α A ne v,← hψ α A ne v]
  let w (i) := (v i).1
  have sem (p x y : ZFSet.{u}) : ((φ.map f).conj (ψ.map g)).eval A (env (env (env w p) x) y) ↔
      φ.eval A (env w x) ∧ ψ.eval A (env w y) := by
    have ef : env (env (env w p) x) y ∘ f = env w x := by funext i; cases i <;> rfl
    have eg : env (env (env w p) x) y ∘ g = env w y := by funext i; cases i <;> rfl
    simp only [PredicateDelta.eval,PredicateDelta.eval_map,ef,eg]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨x,y,e,h⟩ := (PredicateDelta.eval_atPair A _ _ _).1 h
    change p.1 = ZFSet.pair x y at e
    have xy := parts (e ▸ p.2)
    exact ⟨⟨⟨x,xy.1⟩,((sem _ _ _).1 h).1⟩,⟨⟨y,xy.2⟩,((sem _ _ _).1 h).2⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨⟨_,Closed.pairCode (level_closed α) x.2 y.2⟩,(PredicateDelta.eval_atPair A _ _ _).2
      ⟨x.1,y.1,rfl,(sem _ _ _).2 ⟨hx,hy⟩⟩⟩

theorem ex {P : Pred.{u} (Option ι)} (hP : SigmaDef P) :
    SigmaDef (fun α A v => ∃ x : (level α).toSet, P α A (fun i => i.elim x v)) := by
  obtain ⟨φ,hφ⟩ := hP
  let f (i : Option (Option ι)) := i.elim none (fun j => j.elim (some none) old)
  let χ := PredicateDelta.atPair.{u} none (φ.map f)
  refine ⟨χ,fun α A ne v => ?_⟩
  let w (i) := (v i).1
  have sem (p : ZFSet.{u}) (x t : (level α).toSet) : (φ.map f).eval A (env (env (env w p) x.1) t.1) ↔
      φ.eval A (env (fun j : Option ι => (j.elim x v).1) t.1) := by
    rw [PredicateDelta.eval_map]
    have e : env (env (env w p) x.1) t.1 ∘ f = env (fun j : Option ι => (j.elim x v).1) t.1 := by
      funext j; rcases j with _|(_|_) <;> rfl
    rw [e]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨x,t,e,h⟩ := (PredicateDelta.eval_atPair A _ _ _).1 h
    change p.1 = ZFSet.pair x t at e
    have xt : x ∈ level α ∧ t ∈ level α := parts (e ▸ p.2)
    exact ⟨⟨x,xt.1⟩,(hφ _ _ ne _).1 ⟨⟨t,xt.2⟩,(sem _ ⟨x,xt.1⟩ ⟨t,xt.2⟩).1 h⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht⟩ := (hφ _ _ ne _).2 hx
    exact ⟨⟨_,Closed.pairCode (level_closed α) x.2 t.2⟩,(PredicateDelta.eval_atPair A _ _ _).2
      ⟨x.1,t.1,rfl,(sem _ x t).2 ht⟩⟩

/-- Every nonempty Σ₁ section over an amenable structure contains h(i,x). -/
theorem witness {P : Pred.{u} (Fin 2)} (hP : SigmaDef P) : ∃ i : ℕ, ∀ α A,
    Amenable (level α).toSet A → ∀ x : (level α).toSet, (∃ y, P α A ![y,x]) →
    ∃ y, Skolem.value A α i x = some y ∧ P α A ![y,x] := by
  obtain ⟨φ,hφ⟩ := hP
  let f (j : Option (Fin 2)) : Fin 3 := j.elim 0 Fin.succ
  obtain ⟨i,hi⟩ := Skolem.skolem.{u} (φ.map f)
  refine ⟨i,fun α A am x h => ?_⟩
  have E (y t : (level α).toSet) : (φ.map f).eval A ![t.1,y.1,x.1] ↔
      φ.eval A (env (fun j => ((![y,x] : Fin 2 → (level α).toSet) j).1) t.1) := by
    rw [PredicateDelta.eval_map]
    have e : ![t.1,y.1,x.1] ∘ f = env (fun j => ((![y,x] : Fin 2 → (level α).toSet) j).1) t.1 := by
      funext j; rcases j with _ | k
      · rfl
      · fin_cases k <;> rfl
    rw [e]
  obtain ⟨y,hy⟩ := h
  obtain ⟨t,ht⟩ := (hφ _ _ ⟨x.1,x.2⟩ _).2 hy
  obtain ⟨b,hb,d,hd⟩ := hi α A am x ⟨y,t,(E _ _).2 ht⟩
  exact ⟨b,hb,(hφ _ _ ⟨x.1,x.2⟩ _).1 ⟨d,(E _ _).1 hd⟩⟩

end SigmaDef
end
end Square.Jensen
