import StationaryPH.Iteration.FilterNameProduct

namespace Forcing.DenseIso
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R] {M : Set ZFSet.{u}}
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {r : R → ZFSet.{u}} {A : Set P} {B : Set Q}

def prodRight (e : A ≃o B) : (A ×ˢ (univ : Set R)) ≃o (B ×ˢ (univ : Set R)) where
  toFun a := ⟨((e ⟨a.1.1,a.2.1⟩).1,a.1.2),(e _).2,trivial⟩
  invFun b := ⟨((e.symm ⟨b.1.1,b.2.1⟩).1,b.1.2),(e.symm _).2,trivial⟩
  left_inv a := by rcases a with ⟨⟨x,r⟩,hx⟩; exact Subtype.ext (congrArg (fun y : A => (y.1,r)) (e.symm_apply_apply ⟨x,hx.1⟩))
  right_inv b := by rcases b with ⟨⟨x,r⟩,hx⟩; exact Subtype.ext (congrArg (fun y : B => (y.1,r)) (e.apply_symm_apply ⟨x,hx.1⟩))
  map_rel_iff' := and_congr e.le_iff_le Iff.rfl

theorem prodRight_mem (W : ZFCMinus M) (e : A ≃o B) (he : code w v e ∈ M) (hr : ZFSet.range r ∈ M) :
    code (prodCode w r) (prodCode v r) (prodRight e) ∈ M := by
  let f (i : A) := ZFSet.pair (w i.1) (v (e i).1)
  let z := prodCode f r
  have src : ZFSet.range z ∈ M := range_prodCode f r ▸ W.prod_mem he hr
  let t := Term.input (v := z) (W := M)
  have im := W.termImage_mem src ((t.first.first.pair t.second).pair (t.first.second.pair t.second))
  have eq : ZFSet.range (fun k : A × R => ZFSet.pair ((w k.1.1).pair (r k.2)) ((v (e k.1).1).pair (r k.2))) =
      code (prodCode w r) (prodCode v r) (prodRight e) := by
    apply ZFSet.ext; intro s; rw [ZFSet.mem_range,code,graph,ZFSet.mem_range]
    exact ⟨fun ⟨⟨a,q⟩,h⟩ => ⟨⟨(a.1,q),a.2,trivial⟩,h⟩,fun ⟨a,ha⟩ => ⟨(⟨a.1.1,a.2.1⟩,a.1.2),ha⟩⟩
  rw [← eq]; simpa only [z,f,prodCode,firstCoord_pair,secondCoord_pair] using im

theorem product_dense (d : ∀ p, ∃ q ∈ A, q ≤ p) : ∀ p : P × R, ∃ q ∈ A ×ˢ (univ : Set R), q ≤ p := by
  intro p; obtain ⟨q,hq,hl⟩ := d p.1; exact ⟨(q,p.2),⟨hq,trivial⟩,hl,le_rfl⟩

end
end Forcing.DenseIso

namespace Threading.Material
open Set FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A C Q : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] [Preorder C] [Preorder Q]
variable (c : A ↪ ZFSet.{u}) {M : Set ZFSet.{u}} {r : Set (Approx K A)}
private abbrev w := Approx.code (entryCoding (K := K) c)
private abbrev π (p : (Paired K A × C) × Q) := p.1.1.condition
variable (high : ∀ a, ∃ p ∈ r, a ≤ p.height) (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r)

private def threadProductIso : ((Thread (genericTwo r high) × C) × Q) ≃o {p : (Paired K A × C) × Q // π p ∈ r} where
  toFun t := ⟨((ofThread high dir up t.1.1,t.1.2),t.2),(genericQuotientIso high dir up t.1.1).2⟩
  invFun p := (((genericQuotientIso high dir up).symm ⟨p.1.1.1,p.2⟩,p.1.1.2),p.1.2)
  left_inv t := by
    apply Prod.ext _ rfl; apply Prod.ext _ rfl; exact (genericQuotientIso high dir up).symm_apply_apply _
  right_inv p := by
    rcases p with ⟨⟨⟨d,x⟩,y⟩,hd⟩; exact Subtype.ext (congrArg (fun b : {q : Paired K A // q.condition ∈ r} => ((b.1,x),y)) ((genericQuotientIso high dir up).apply_symm_apply ⟨d,hd⟩))
  map_rel_iff' := and_congr (and_congr (genericQuotientIso high dir up).le_iff_le Iff.rfl) Iff.rfl

/-- The name for the generic on (D × C) × Q′ obtained from the three coordinates in S₀. -/
def pairedProductName [OrderBot K] (W : ZFCMinus M) (rc : ZFSet.range (w (K := K) c) ∈ M)
    (D : PosetIn M (pairedCode (K := K) c)) {v : C → ZFSet.{u}} {z : Q → ZFSet.{u}}
    (cp : PosetIn M v) (qp : PosetIn M z) (hv : Function.Injective v) (hz : Function.Injective z)
    (g : GenericOver M (w c) r) :
    GenericFilterName M (prodCode (prodCode (pairedCode (K := K) c) v) z) ((Thread (genericTwo r high) × C) × Q) := by
  let u := prodCode (prodCode (pairedCode (K := K) c) v) z
  let pos := posetIn_prod W (posetIn_prod W D cp) qp
  have inj := prodCode_injective (prodCode_injective (pairedCode_injective (K := K) c) hv) hz
  have proj : graph u (w c ∘ π) ∈ M := by
    let t := Term.input (v := u) (W := M)
    simpa only [u,prodCode,pairedCode,firstCoord_pair,graph,Function.comp_apply] using W.termImage_mem pos.carrier (t.pair t.first.first.first)
  apply GenericFilterName.ofQuotient W (Approx.posetIn (entryCoding c) W rc) pos (Approx.code_injective _) inj π
    (fun _ _ h => h.1.1.condition) proj _ g (threadProductIso high g.dir g.up)
  intro s p hp; obtain ⟨q,hq,eq⟩ := Paired.projection_lift s.1.1 p hp
  exact ⟨((q,s.1.2),s.2),⟨⟨hq,le_rfl⟩,le_rfl⟩,eq.le⟩

end
end Threading.Material
