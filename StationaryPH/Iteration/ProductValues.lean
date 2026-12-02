import StationaryPH.Iteration.ProductFactors

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P Q R : Type u} [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q] [Preorder R] [OrderTop R]
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {r : R → ZFSet.{u}}

theorem GenericOver.extension_prod (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v) (hw : Function.Injective w) (hv : Function.Injective v)
    {G : Set P} {H : Set Q} (g : GenericOver M w G) (h : GenericOver (extension M w G) v H) :
    extension M (prodCode w v) (G ×ˢ H) = extension (extension M w G) v H := by
  let f := g.prod_filter W m n hw hv h
  have hG : G.Nonempty := ⟨⊤,g.top_mem m⟩
  have hH : H.Nonempty := ⟨⊤,h.top_mem (n.of_subset (ground_subset_extension W (m.conditions ⊤) (g.top_mem m)))⟩
  have fst : Prod.fst '' (G ×ˢ H) = G := by
    ext s; exact ⟨fun ⟨p,hp,he⟩ => he ▸ hp.1,fun hp => ⟨(s,hH.choose),⟨hp,hH.choose_spec⟩,rfl⟩⟩
  have snd : Prod.snd '' (G ×ˢ H) = H := by
    ext s; exact ⟨fun ⟨p,hp,he⟩ => he ▸ hp.2,fun hp => ⟨(hG.choose,s),⟨hG.choose_spec,hp⟩,rfl⟩⟩
  simpa only [fst,snd] using f.product_extension W m n hw hv

/-- The extension by an internal product decomposition is the successive extension by its two coordinates. -/
theorem GenericOver.factor_extension (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v) (k : PosetIn M r)
    (hw : Function.Injective w) (hv : Function.Injective v) (hr : Function.Injective r) (e : R ≃o P × Q)
    (he : graph r (prodCode w v ∘ e) ∈ M) {G : Set P} {H : Set Q} (g : GenericOver M w G) (h : GenericOver (extension M w G) v H) :
    let F := {s : R | (e s).1 ∈ G ∧ (e s).2 ∈ H}
    GenericOver M r F ∧ extension M r F = extension (extension M w G) v H := by
  let t := prodCode w v
  let F := {s : R | (e s).1 ∈ G ∧ (e s).2 ∈ H}
  let gen := g.product W m n hw hv hr e he h (m.extension_zfc W hw g).separationReplacement
  let prod := g.prod_filter W m n hw hv h
  let pp := posetIn_prod W m n
  let L := k.extension_zfc W hr gen
  let U := pp.extension_zfc W (prodCode_injective hw hv) prod
  have ml := ground_subset_extension W (k.conditions ⊤) (gen.top_mem k)
  have mu := ground_subset_extension W (pp.conditions ⊤) (prod.top_mem pp)
  have left : subsetCode r F ∈ extension M t (G ×ˢ H) := by
    have sep := U.separationReplacement.sep_mem (mu k.carrier) (.app (.param (mu he)) .input) (.param (prod.code_mem_extension W pp))
    simpa only [valueAt_graph hr,Function.comp_apply,val_mem_subsetCode (prodCode_injective hw hv),Set.mem_prod,F] using sep
  have right : subsetCode t (G ×ˢ H) ∈ extension M r F := by
    let a (p : F) := r p.1
    have im := L.termImage_mem (show ZFSet.range a ∈ extension M r F from gen.code_mem_extension W k) (.app (.param (ml he)) .input)
    have eq : ZFSet.range (fun p : F => valueAt (graph r (t ∘ e)) (a p)) = subsetCode t (G ×ˢ H) := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_range,mem_subsetCode]
      simp only [a,valueAt_graph hr,Function.comp_apply]
      exact ⟨fun ⟨p,hp⟩ => ⟨e p.1,p.2,hp⟩,fun ⟨p,hp,hi⟩ => ⟨⟨e.symm p,by change (e (e.symm p)) ∈ G ×ˢ H; simpa⟩,by simpa using hi⟩⟩
    exact eq ▸ im
  have eq : extension M r F = extension M t (G ×ˢ H) := Subset.antisymm (extension_subset_of_generic_mem U mu hr left)
    (extension_subset_of_generic_mem L ml (prodCode_injective hw hv) right)
  exact ⟨gen,eq.trans (g.extension_prod W m n hw hv h)⟩

end
end Forcing
