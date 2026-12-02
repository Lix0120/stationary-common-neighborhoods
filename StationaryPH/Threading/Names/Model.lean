import StationaryPH.Threading.Names.Nontrivial
import StationaryPH.Forcing.ExtensionModel

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets FirstOrder
universe u
noncomputable section

/-- Replace the first coordinate of a ground tag by its check name. -/
def checkEntryF (x y t : α) : Fml α := exSets fun i a => exSets fun j b =>
  isPair (j (i x)) (j a) b ⊓ exSets (fun k c => isCheck (k (j a)) c (k (j (i t))) ⊓ isPair (k (j (i y))) c (k b))

theorem realize_checkEntryF {P : Type u} [Top P] {M : Set ZFSet.{u}} (W : ZFCMinus M) (w : P → ZFSet.{u})
    (ρ : α → M) (x y t : α) (ht : (ρ t).1 = w ⊤) : (checkEntryF x y t).Realize ρ ↔
    ∃ a b : M, (ρ x).1 = ZFSet.pair a.1 b.1 ∧ (ρ y).1 = ZFSet.pair ((check a.1 : Name P).code w) b.1 := by
  simp only [checkEntryF,realize_exSets,Language.Formula.realize_inf,realize_isPair W.transitive,
    extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨a,b,hx,c,hc,hy⟩
    have he := (realize_isCheck_iff W (extend (extend (extend ρ a) b) c) (.inl (.inl (.inr ()))) (.inr ()) (.inl (.inl (.inl t))) w ht).1 hc
    exact ⟨a,b,hx,hy.trans (congrArg (fun z => ZFSet.pair z b.1) he)⟩
  · rintro ⟨a,b,hx,hy⟩
    let c : M := ⟨(check a.1 : Name P).code w,W.checkCode_mem w (ht ▸ (ρ t).2) a.2⟩
    exact ⟨a,b,hx,c,(realize_isCheck_iff W (extend (extend (extend ρ a) b) c) (.inl (.inl (.inr ()))) (.inr ()) (.inl (.inl (.inl t))) w ht).2 rfl,hy⟩

def tagRelation {P Y : Type u} (w : P → ZFSet.{u}) (v : Y → ZFSet.{u}) (a : SubsetName P Y) : ZFSet.{u} :=
  subsetCode (fun z : Y × P => ZFSet.pair (v z.1) (w z.2)) a

theorem code_of_tagRelation {P Y : Type u} [Top P] {M : Set ZFSet.{u}} (W : ZFCMinus M)
    (w : P → ZFSet.{u}) (ht : w ⊤ ∈ M) (v : Y → ZFSet.{u}) (a : SubsetName P Y)
    (h : tagRelation w v a ∈ M) : (a.toName v).code w ∈ M := by
  let D : M := ⟨tagRelation w v a,h⟩
  let f (z : a) := ZFSet.pair (v z.1.1) (w z.1.2)
  let g (z : a) := ZFSet.pair ((check (v z.1.1) : Name P).code w) (w z.1.2)
  have mem (z : a) : f z ∈ D.1 := ZFSet.mem_range.mpr ⟨z,rfl⟩
  choose k hk using fun x : D.1.toSet => (ZFSet.mem_range.mp x.prop : ∃ i : a, f i = x.val)
  have ground (z : a) := coordinates_mem W.transitive h (mem z)
  let H (x : D.1.toSet) : M := ⟨g (k x),W.pairCode_mem (W.checkCode_mem w ht (ground _).1) (ground _).2⟩
  let t : M := ⟨w ⊤,ht⟩
  have rep := replacement W.transitive W.toSeparation W.toCollection
    (checkEntryF (.inl ()) (.inr (.inl ())) (.inr (.inr ()))) (fun _ : Unit => t) D H (fun x y => by
      rw [realize_checkEntryF W w _ _ _ _ rfl]
      constructor
      · rintro ⟨a',b',ha,hb⟩
        have eq := ZFSet.pair_inj.mp ((hk x).trans ha)
        exact Subtype.ext (hb.trans (congrArg₂ ZFSet.pair (congrArg (fun z => (check z : Name P).code w) eq.1.symm) eq.2.symm))
      · rintro rfl
        exact ⟨⟨_,(ground (k x)).1⟩,⟨_,(ground (k x)).2⟩,(hk x).symm,rfl⟩)
  have eq : ZFSet.range (fun x => (H x).1) = (a.toName v).code w := by
    ext y
    change y ∈ ZFSet.range _ ↔ y ∈ ZFSet.range g
    rw [ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨k x,hx⟩
    · rintro ⟨z,rfl⟩
      let x : D.1.toSet := ⟨f z,mem z⟩
      have eq := ZFSet.pair_inj.mp (hk x)
      exact ⟨x,congrArg₂ ZFSet.pair (congrArg (fun z => (check z : Name P).code w) eq.1) eq.2⟩
  exact eq ▸ rep

end
end Threading
