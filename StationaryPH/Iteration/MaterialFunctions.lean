import StationaryPH.Iteration.MaterialPredicates

namespace Threading.GroupIn.Presentation
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {X Y : Type u} (D : Presentation V X) (E : Presentation V Y)

def funCode (f : X → Y) := graph D.code (E.code ∘ f)

theorem funCode_apply (f : X → Y) (x : X) : valueAt (funCode D E f) (D.code x) = E.code (f x) :=
  valueAt_graph D.code.injective x

theorem funCode_injective : Function.Injective (funCode D E) := by
  intro f g h; funext x
  exact E.code.injective ((funCode_apply D E f x).symm.trans ((congrArg (fun b => valueAt b (D.code x)) h).trans (funCode_apply D E g x)))

def functions (W : ZFCMinus V) (pw : HasPowerSet V) (all : ∀ f, funCode D E f ∈ V) : Presentation V (X → Y) where
  code := ⟨funCode D E,funCode_injective D E⟩
  carrier := by
    let B := powerIn V (ZFSet.prod (ZFSet.range D.code) (ZFSet.range E.code))
    let good (s : ZFSet.{u}) := Functional s ∧ ∀ x : X, ∃ y : Y, ZFSet.pair (D.code x) (E.code y) ∈ s
    have h : B.sep good ∈ V := by
      let φ : Fml (Unit ⊕ Fin 2) := functionF (.inl ()) ⊓ allIn (.inr 0) fun i x =>
        exIn (i (.inr 1)) fun j y => hasEdge (j (i (.inl ()))) (j x) y
      apply W.toSeparation.sep_mem W.transitive φ ![⟨_,D.carrier⟩,⟨_,E.carrier⟩] (pw _ (W.prod_mem D.carrier E.carrier))
      intro z _
      simp only [φ,good,Language.Formula.realize_inf,realize_functionF W,realize_allIn W.transitive,realize_exIn W.transitive,
        realize_hasEdge W.transitive,extend,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_fin_one,Matrix.head_cons,exists_prop,ZFSet.mem_range,Set.mem_range,forall_exists_index,
        forall_apply_eq_imp_iff,exists_exists_eq_and]
    have e : ZFSet.range (funCode D E) = B.sep good := by
      ext z; rw [ZFSet.mem_range,ZFSet.mem_sep,mem_powerIn]
      constructor
      · rintro ⟨f,rfl⟩
        refine ⟨⟨?_,all f⟩,?_,fun x => ⟨f x,pair_mem_graph.2 ⟨x,rfl,rfl⟩⟩⟩
        · intro b hb; obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 hb
          exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨x,rfl⟩,ZFSet.mem_range.2 ⟨_,rfl⟩⟩
        · intro a b c hb hc
          obtain ⟨x,ex,eb⟩ := pair_mem_graph.1 hb
          obtain ⟨y,ey,ec⟩ := pair_mem_graph.1 hc
          obtain rfl := D.code.injective (ex.trans ey.symm)
          exact eb.symm.trans ec
      · rintro ⟨⟨sub,_⟩,func,tot⟩
        choose f hf using tot
        refine ⟨f,?_⟩; ext b
        constructor
        · intro hb; obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 hb; exact hf x
        · intro hb
          obtain ⟨a,ha,c,hc,rfl⟩ := ZFSet.mem_prod.1 (sub hb)
          obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 ha
          have eq := func _ _ _ (hf x) hb
          exact pair_mem_graph.2 ⟨x,rfl,eq⟩
    exact e.symm ▸ h

end
end Threading.GroupIn.Presentation
