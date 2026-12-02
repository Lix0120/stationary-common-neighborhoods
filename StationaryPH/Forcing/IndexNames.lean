import StationaryPH.Forcing.ProductNameCodes

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section

theorem interpretations_transitive {P : Type u} {T : Set (Name P)} (hT : HereditaryNames T) (G : Set P) :
    Transitive (interpretations T G) := by
  rintro x y ⟨⟨τ,hτ⟩,rfl⟩ hx
  cases τ with
  | mk I c r =>
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hx
    exact ⟨⟨c i.1,hT _ _ _ hτ i.1⟩,hi⟩

namespace PosetIn
variable {Q : Type u} [Preorder Q] [OrderTop Q] {V : Set ZFSet.{u}} {w : Q → ZFSet.{u}}
    (n : PosetIn V w) (m : ZFCMinus V)

def checkInternal (a : V) : internalNames V w := ⟨check a.1,m.checkCode_mem w (n.conditions ⊤) a.2⟩

def names3 (a b : internalNames V w) (x : V) : Fin 3 → internalNames V w := ![a,b,n.checkInternal m x]

private def positiveFormula (ψ : Fml (Fin 3 ⊕ Fin 3)) : Fml (Unit ⊕ Fin 5) :=
  exSets fun i c => isCheck (i (Sum.inl ())) c (i (Sum.inr 0)) ⊓
    exIn (i (Sum.inr 3)) fun j q => ψ.relabel (Sum.elim ![j (i (Sum.inr 1)),j (i (Sum.inr 2)),j c]
      ![q,j (i (Sum.inr 3)),j (i (Sum.inr 4))])

private def params5 (a b : internalNames V w) : Fin 5 → V :=
  ![⟨w ⊤,n.conditions ⊤⟩,⟨a.1.code w,a.2⟩,⟨b.1.code w,b.2⟩,⟨ZFSet.range w,n.carrier⟩,⟨orderCode w,n.order⟩]

private theorem realize_positiveFormula (φ : Fml (Fin 3)) (ψ : Fml (Fin 3 ⊕ Fin 3)) (hψ : DefinesForcing n φ ψ)
    (a b : internalNames V w) (x : V) :
    (positiveFormula ψ).Realize (Sum.elim (fun _ => x) (n.params5 a b)) ↔
      ∃ p : Q, Forces (internalNames V w) φ (n.names3 m a b x) Fin.elim0 p := by
  let env := Sum.elim (fun _ : Unit => x) (n.params5 a b)
  let α := n.names3 m a b x
  have he (c : V) (hc : c.1 = (check x.1).code w) (q : V) (p : Q) (hp : q.1 = w p) :
      (extend (extend env c) q) ∘ Sum.elim ![Sum.inl (Sum.inl (Sum.inr 1)),Sum.inl (Sum.inl (Sum.inr 2)),Sum.inl (Sum.inr ())]
        ![Sum.inr (),Sum.inl (Sum.inl (Sum.inr 3)),Sum.inl (Sum.inl (Sum.inr 4))] = forcingParameters n α p := by
    funext i; apply Subtype.ext
    rcases i with i | i
    · rcases i with ⟨_|_|_|v,h⟩
      · rfl
      · rfl
      · exact hc
      · omega
    · rcases i with ⟨_|_|_|v,h⟩
      · exact hp
      · rfl
      · rfl
      · omega
  simp only [positiveFormula,realize_exSets,Language.Formula.realize_inf,realize_exIn m.transitive,
    Language.Formula.realize_relabel]
  constructor
  · rintro ⟨c,hc,q,hq,hf⟩
    have hc' := (realize_isCheck_iff m (extend env c) (Sum.inl (Sum.inl ())) (Sum.inr ()) (Sum.inl (Sum.inr 0)) w rfl).1 hc
    obtain ⟨p,hp⟩ := ZFSet.mem_range.1 hq
    exact ⟨p,(hψ α p).1 (he c hc' ⟨q,m.transitive n.carrier hq⟩ p hp.symm ▸ hf)⟩
  · rintro ⟨p,hp⟩
    let c : V := ⟨(check x.1).code w,m.checkCode_mem w (n.conditions ⊤) x.2⟩
    refine ⟨c,(realize_isCheck_iff m (extend env c) (Sum.inl (Sum.inl ())) (Sum.inr ()) (Sum.inl (Sum.inr 0)) w rfl).2 rfl,
      w p,ZFSet.mem_range.2 ⟨p,rfl⟩,?_⟩
    exact (he c rfl ⟨w p,n.conditions p⟩ p rfl).symm ▸ (hψ α p).2 hp

/-- Separation of the indices for which some condition forces a fixed formula. -/
theorem forcedIndices {I : Type u} {d : I → ZFSet.{u}} (hd : Function.Injective d) (hI : ZFSet.range d ∈ V)
    (φ : Fml (Fin 3)) (ψ : Fml (Fin 3 ⊕ Fin 3)) (hψ : DefinesForcing n φ ψ) (a b : internalNames V w) :
    subsetCode d {i | ∃ p, Forces (internalNames V w) φ
      (n.names3 m a b ⟨d i,m.transitive hI (ZFSet.mem_range.2 ⟨i,rfl⟩)⟩) Fin.elim0 p} ∈ V := by
  let S := {i | ∃ p, Forces (internalNames V w) φ
    (n.names3 m a b ⟨d i,m.transitive hI (ZFSet.mem_range.2 ⟨i,rfl⟩)⟩) Fin.elim0 p}
  have he : (ZFSet.range d).sep (fun z => ∃ i ∈ S, d i = z) = subsetCode d S := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep,mem_subsetCode]
    exact ⟨And.right,fun h => ⟨ZFSet.mem_range.2 ⟨h.choose,h.choose_spec.2⟩,h⟩⟩
  rw [← he]
  apply m.toSeparation.sep_mem m.transitive (positiveFormula ψ) (n.params5 a b) hI
  intro z hz
  obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hz
  have HE : (⟨d i,m.transitive hI (ZFSet.mem_range.2 ⟨i,rfl⟩)⟩ : V) = z := Subtype.ext hi
  rw [realize_positiveFormula n m φ ψ hψ,← HE]
  exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨k,hk,ek⟩ => hd ek ▸ hk⟩

end PosetIn
end
end Forcing.SetFormula
