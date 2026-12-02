import StationaryPH.Forcing.GenericRestriction
import StationaryPH.Iteration.PairedOrder
import StationaryPH.Threading.Names.Generic

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
variable {M N : Set ZFSet.{u}} {P Q : Type u} [Preorder P] [Preorder Q]

theorem GenericOver.code_mem_extension [OrderTop P] {w : P → ZFSet.{u}} {G : Set P}
    (g : GenericOver M w G) (W : ZFCMinus M) (p : PosetIn M w) : subsetCode w G ∈ extension M w G :=
  ⟨genericTags.toName w,W.genericCode_mem w (p.conditions ⊤) p.carrier,val_generic _ _ (g.top_mem p)⟩

theorem GenericOver.prod_filter [OrderTop P] {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} (W : ZFCMinus M)
    (m : PosetIn M w) (n : PosetIn M v) (hw : Function.Injective w) (hv : Function.Injective v)
    {G : Set P} {H : Set Q} (g : GenericOver M w G) (h : GenericOver (extension M w G) v H) :
    GenericOver M (prodCode w v) (G ×ˢ H) := by
  let t := prodCode w v
  have pp := posetIn_prod W m n
  have he : graph t (prodCode w v ∘ OrderIso.refl (P × Q)) ∈ M := W.termImage_mem pp.carrier (.pair .input .input)
  exact GenericOver.product W m n hw hv (prodCode_injective hw hv) (OrderIso.refl _) he g h (m.extension_zfc W hw g).separationReplacement

omit [Preorder P] [Preorder Q] in
theorem subsetCode_prod (w : P → ZFSet.{u}) (v : Q → ZFSet.{u}) (G : Set P) (H : Set Q) :
    subsetCode (prodCode w v) (G ×ˢ H) = (subsetCode w G).prod (subsetCode v H) := by
  apply ZFSet.ext; intro z; rw [mem_subsetCode,ZFSet.mem_prod]
  constructor
  · rintro ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩; exact ⟨_,mem_subsetCode.2 ⟨p,hp,rfl⟩,_,mem_subsetCode.2 ⟨q,hq,rfl⟩,rfl⟩
  · rintro ⟨x,hx,y,hy,he⟩
    obtain ⟨p,hp,rfl⟩ := mem_subsetCode.1 hx; obtain ⟨q,hq,rfl⟩ := mem_subsetCode.1 hy
    exact ⟨(p,q),⟨hp,hq⟩,he.symm⟩

end Forcing

namespace Threading
open Set
universe u
variable {K : Type u} [LinearOrder K] [OrderBot K] {A : Type u} [AddCommGroup A]

instance {Φ : Total K A} : OrderTop (Thread Φ) where
  top := ⟨⊥,fun _ => 0,fun _ b h => ((not_lt_of_ge (b.prop.trans bot_le)) h).elim⟩
  le_top _ := ⟨bot_le,fun a => funext fun x => (not_lt_of_ge (show a.1 ≤ x.1 from a.2.trans bot_le) x.2).elim⟩

instance : OrderTop (Paired K A) where
  top := ⟨⊤,fun _ => 0,fun _ b h => ((not_lt_of_ge (b.prop.trans bot_le)) h).elim⟩
  le_top _ := ⟨le_top,fun a => funext fun x => (not_lt_of_ge (show a.1 ≤ x.1 from a.2.trans bot_le) x.2).elim⟩

end Threading

namespace Threading.Material
open Set FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] (c : A ↪ ZFSet.{u})
variable {M : Set ZFSet.{u}}
private abbrev w := Approx.code (entryCoding (K := K) c)

variable {r : Set (Approx K A)} (high : ∀ a, ∃ p ∈ r, a ≤ p.height) (gd : DirectedOn (· ≥ ·) r) (gu : IsUpperSet r)

abbrev threadCode := pairedCode c ∘ ofThread high gd gu

theorem threadCode_injective : Function.Injective (threadCode c high gd gu) :=
  (pairedCode_injective c).comp (Subtype.val_injective.comp (genericQuotientIso high gd gu).injective)

set_option maxHeartbeats 1200000 in
theorem thread_poset (W : ZFCMinus M) (D : PosetIn M (pairedCode (K := K) c)) (rm : subsetCode (w c) r ∈ M) :
    PosetIn M (threadCode c high gd gu) := by
  let v := threadCode c high gd gu
  let e := genericQuotientIso high gd gu
  have car : ZFSet.range v ∈ M := by
    have h := W.separationReplacement.sep_mem D.carrier (.first .input) (.param rm)
    have he : ZFSet.range (fun i : {p : Paired K A // firstCoord (pairedCode c p) ∈ subsetCode (w c) r} => pairedCode c i.1) = ZFSet.range v := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_range]
      have cond (p : Paired K A) : firstCoord (pairedCode c p) ∈ subsetCode (w c) r ↔ p.condition ∈ r := by
        rw [pairedCode,firstCoord_pair]; exact val_mem_subsetCode (Approx.code_injective _)
      constructor
      · rintro ⟨⟨p,hp⟩,rfl⟩
        let b : {q : Paired K A // q.condition ∈ r} := ⟨p,(cond p).1 hp⟩
        refine ⟨e.symm b,?_⟩
        change pairedCode c (e (e.symm b)).1 = pairedCode c b.val
        rw [e.apply_symm_apply]
      · rintro ⟨t,rfl⟩; exact ⟨⟨(e t).1,(cond _).2 (e t).2⟩,rfl⟩
    exact he ▸ h
  have hp : ZFSet.range (prodCode v v) ∈ M := range_prodCode v v ▸ W.prod_mem car car
  have h := W.separationReplacement.sep_mem hp .input (.param D.order)
  have ord (p : Thread (genericTwo r high) × Thread (genericTwo r high)) : prodCode v v p ∈ orderCode (pairedCode c) ↔ p.1 ≤ p.2 :=
    (pair_mem_orderCode (pairedCode_injective c) _ _).trans e.le_iff_le
  exact ⟨fun p => W.transitive car (ZFSet.mem_range.2 ⟨p,rfl⟩),car,by simpa only [ord] using h⟩

theorem pairedFilter_code (T : Set (Thread (genericTwo r high))) :
    subsetCode (pairedCode c) (pairedFilter high gd gu T) = subsetCode (threadCode c high gd gu) T := by
  apply ZFSet.ext; intro z; rw [mem_subsetCode,mem_subsetCode]
  exact ⟨fun ⟨_,⟨p,hp,rfl⟩,he⟩ => ⟨p,hp,he⟩,fun ⟨p,hp,he⟩ => ⟨_,⟨p,hp,rfl⟩,he⟩⟩

private theorem ord_le (i j : K) : ordinalValue i ∈ insert (ordinalValue j) (ordinalValue j) ↔ i ≤ j := by
  rw [ZFSet.mem_insert_iff,ordinalValue_mem,ordinalValue_injective.eq_iff]
  exact ⟨fun h => h.elim Eq.le le_of_lt,fun h => (lt_or_eq_of_le h).symm⟩

theorem approximation_heights (W : ZFCMinus M) (hK : ZFSet.range (ordinalValue (K := K)) ∈ M) (rc : ZFSet.range (w (K := K) c) ∈ M)
    (gr : GenericOver M (w c) r) (a : K) : ∃ p ∈ r, a ≤ p.height := by
  have h := (Term.input (W := M) (v := w (K := K) c)).fiber (.param W.empty_mem)
  have s := W.separationReplacement.sep_mem rc (.param (W.transitive hK (ZFSet.mem_range.2 ⟨a,rfl⟩))) (h.insert h)
  apply gr.meets {p | a ≤ p.height} _ (fun p => p.unbounded_heights a)
  simpa only [code_height,ord_le] using s

theorem thread_heights [NoMaxOrder K] (W : ZFCMinus M) (hK : ZFSet.range (ordinalValue (K := K)) ∈ M)
    (tp : PosetIn M (threadCode c high gd gu)) {T : Set (Thread (genericTwo r high))} (gT : GenericOver M (threadCode c high gd gu) T)
    (a : K) : ∃ t ∈ T, a ≤ t.height := by
  have h := (Term.input (W := M) (v := threadCode c high gd gu)).first.fiber (.param W.empty_mem)
  have hm (t : Thread (genericTwo r high)) : sectionAt (firstCoord (threadCode c high gd gu t)) ∅ = ordinalValue t.height := by
    rw [show firstCoord (threadCode c high gd gu t) = w c (ofThread high gd gu t).condition from firstCoord_pair _ _,code_height]; rfl
  have s := W.separationReplacement.sep_mem tp.carrier (.param (W.transitive hK (ZFSet.mem_range.2 ⟨a,rfl⟩))) (h.insert h)
  apply gT.meets {t | a ≤ t.height} _ (fun t => Thread.unbounded_heights (genericTwo_coherent high gd) t a)
  simpa only [hm,ord_le] using s

end
end Threading.Material
