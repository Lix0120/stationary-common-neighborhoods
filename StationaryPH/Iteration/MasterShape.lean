import StationaryPH.Iteration.MasterAtoms
import StationaryPH.Iteration.MasterEntries

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
open private Threading.Material.shapeF Threading.Material.atHeight from StationaryPH.Iteration.Validity
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
variable {A : Type u} [AddCommGroup A] {r : Set (Approx (K κ) A)}
variable (c : A ↪ ZFSet.{u}) (high : ∀ a, ∃ p ∈ r, a ≤ p.height) (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r)

private theorem shape_part (p : Paired (K κ) A) {z : ZFSet.{u}} (hz : z ∈ masterPart c p) :
    (∃ a : K κ, z = mark (ordinalValue a)) ∨ ∃ (a x : K κ) (b : ZFSet.{u}) (y : A),
      (b ∈ Levy.ordinalSet κ ∨ b = Levy.ordinalSet κ) ∧ ordinalValue a ∈ b ∧ x < a ∧
      z = tag (ordinalValue a) b (ordinalValue x) (c y) := by
  rcases ZFSet.mem_union.1 hz with old | last
  · obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 old
    rcases i with a | t
    · exact .inl ⟨a,rfl⟩
    · exact .inr ⟨t.a,t.x.1,ordinalValue t.b,t.value,.inl (ZFSet.mem_range.2 ⟨t.b,rfl⟩),ordinalValue_mem.2 t.lt,t.x.2,rfl⟩
  · obtain ⟨a,x,eq⟩ := (threadRows_mem_iff c p.rows _).1 last
    exact .inr ⟨a.1,x.1,_,_,.inr rfl,ZFSet.mem_range.2 ⟨a.1,rfl⟩,x.2,eq.symm⟩

private theorem ex_in {P : Type u} [Preorder P] {T : Set (Name P)} {α : Type} {a : α} {B : Body α}
    {ρ : α → T} {p : P} (x : T) (hx : x.1.ForcesMem (ρ a).1 p) (h : Holds T (B Sum.inl (.inr ())) (addArg ρ x) p) :
    Holds T (exIn a B) ρ p := (holds_exIn ..).2 fun q hq => ⟨q,le_rfl,x,Name.forcesMem_mono hq hx,forces_mono _ _ _ _ hq h⟩

private theorem either_holds {P : Type u} [Preorder P] {T : Set (Name P)} {α : Type} {φ ψ : Fml α} {ρ : α → T} {p : P}
    (h : Holds T φ ρ p ∨ Holds T ψ ρ p) : Holds T (φ ⊔ ψ) ρ p :=
  (holds_sup_dense ..).2 fun q hq => ⟨q,le_rfl,h.imp (forces_mono _ _ _ _ hq) (forces_mono _ _ _ _ hq)⟩

private theorem checked_mem {P : Type u} [Preorder P] [OrderTop P] {a b : Name P} {q : P} {x y : ZFSet.{u}}
    (ha : a.ForcesEq (check x) q) (hb : b.ForcesEq (check y) q) (mem : x ∈ y) : a.ForcesMem b q :=
  Name.forcesMem_congr (Name.forcesEq_symm ha) (Name.forcesEq_symm hb) ((Name.forcesMem_check_iff _ _ _).2 mem)

variable [OrderBot (K κ)] [NoMaxOrder (K κ)] {W : Set ZFSet.{u}} {α : Type} [Finite α]

theorem mark_forced (i : K κ) (s : AuxiliaryOrder E high) :
    (check (mark (ordinalValue i))).ForcesMem (masterName E c high dir up) s := by
  rw [masterName_mem_iff]
  intro t _
  obtain ⟨a,hi⟩ := exists_gt i
  obtain ⟨b,hb,ha⟩ := Thread.unbounded_heights (genericTwo_coherent high dir) t.1.1 a
  exact ⟨((b,t.1.2),t.2),⟨⟨hb,le_rfl⟩,le_rfl⟩,ZFSet.mem_union.2 (.inl (mem_subsetCode.2 ⟨.inl i,hi.trans_le ha,rfl⟩))⟩

set_option maxHeartbeats 1400000 in
theorem holds_master_shape (j : ForcedEmbedding W κ (AuxiliaryOrder E high) ⊤) (ρ : α → j.T) (s o h d e : α)
    (q : AuxiliaryOrder E high) (hs : (ρ s).1 = masterName E c high dir up)
    (hh : (ρ h).1.ForcesEq (check (Levy.ordinalSet κ)) q)
    (hd : (ρ d).1.ForcesEq (check (ZFSet.range c)) q) (he : (ρ e).1.ForcesEq (check ∅) q)
    (old : ∀ i : K κ, (check (ordinalValue i)).ForcesMem (ρ o).1 q)
    (last : (check (Levy.ordinalSet κ)).ForcesMem (ρ o).1 q) (hc : ∀ a, c a ∈ Levy.ordinalSet κ) :
    Holds j.T (Threading.Material.shapeF s o h d e) ρ q ∧ Holds j.T (allIn h fun i a => hasEdge (i s) (i e) a) ρ q := by
  constructor
  · rw [Threading.Material.shapeF,allIn,holds_allSets]
    intro X u hu hm
    change X.1.ForcesMem (ρ s).1 u at hm
    rw [hs] at hm
    apply forces_of_dense
    intro v hv
    obtain ⟨t,ht,idx,_,eq⟩ := hm v hv
    let zz := (equivShrink (masterPart c (ofThread high dir up idx.1.1.1)).toSet).symm idx.2
    have ex : X.1.ForcesEq (check zz.1) t := eq
    let R₁ := addArg ρ X
    have tq : t ≤ q := ht.trans (hv.trans hu)
    refine ⟨t,ht,either_holds ?_⟩
    rcases shape_part c _ zz.2 with ⟨a,ha⟩ | ⟨a,x,B,y,bo,ab,xa,tag⟩
    · left
      refine ex_in (ρ := R₁) (a := .inl h) (j.checked a) ?_ ?_
      · exact checked_mem (Name.forcesEq_refl _ _) (Name.forcesEq_mono tq hh) (ZFSet.mem_range.2 ⟨a,rfl⟩)
      exact (holds_ground_pair j (addArg R₁ (j.checked a)) le_top (.inl (.inr ())) (.inl (.inl e)) (.inr ()) ex (Name.forcesEq_mono tq he) (Name.forcesEq_refl _ _)).2 ha
    · right
      have be : ∃ b : j.T, b.1.ForcesEq (check B) t ∧ b.1.ForcesMem (ρ o).1 t ∧
          (b.1.ForcesMem (ρ h).1 t ∨ b.1.ForcesEq (ρ h).1 t) := by
        rcases bo with hB | rfl
        · obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hB
          exact ⟨j.checked b,Name.forcesEq_refl _ _,Name.forcesMem_mono tq (old b),.inl (checked_mem (Name.forcesEq_refl _ _) (Name.forcesEq_mono tq hh) (ZFSet.mem_range.2 ⟨b,rfl⟩))⟩
        · exact ⟨ρ h,Name.forcesEq_mono tq hh,Name.forcesMem_congr (Name.forcesEq_symm (Name.forcesEq_mono tq hh)) (Name.forcesEq_refl _ _) (Name.forcesMem_mono tq last),.inr (Name.forcesEq_refl _ _)⟩
      obtain ⟨b,hb,hm,bh⟩ := be
      let R₂ := addArg R₁ b
      let R₃ := addArg R₂ (j.checked a)
      let R₄ := addArg R₃ (j.checked x)
      refine ex_in (ρ := R₁) (a := .inl o) b ?_ ?_
      · exact hm
      apply (holds_inf ..).2
      refine ⟨either_holds bh,?_⟩
      refine ex_in (ρ := R₂) (a := .inr ()) (j.checked a) ?_ ?_
      · exact checked_mem (Name.forcesEq_refl _ _) hb ab
      refine ex_in (ρ := R₃) (a := .inr ()) (j.checked x) ?_ ?_
      · exact (Name.forcesMem_check_iff _ _ _).2 (ordinalValue_mem.2 xa)
      obtain ⟨l,hl⟩ := ZFSet.mem_range.1 (hc y)
      have hy : (j.checked l).1.ForcesEq (check (c y)) t := (Name.forcesEq_check_iff _ _ _).2 hl
      refine ex_in (ρ := R₄) (a := .inl (.inl (.inl (.inl d)))) (j.checked l) ?_ ?_
      · exact checked_mem hy (Name.forcesEq_mono tq hd) (ZFSet.mem_range.2 ⟨y,rfl⟩)
      exact (holds_ground_tag j (addArg R₄ (j.checked l)) le_top (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ()) ex (Name.forcesEq_refl _ _) hb (Name.forcesEq_refl _ _) hy).2 tag
  · let Y (z : (Levy.ordinalSet κ).toSet) := j.checked (ZFSet.mem_range.1 z.2).choose
    have ye (z : (Levy.ordinalSet κ).toSet) : (Y z).1.ForcesEq (check z.1) q := (Name.forcesEq_check_iff _ _ _).2 (ZFSet.mem_range.1 z.2).choose_spec
    apply (holds_allIn_ground h _ ρ q _ hh Y ye).2
    intro z
    have cm : CheckedMembers (ρ s).1 := hs ▸ checkedMembers_unionBelow _
    apply (holds_ground_edge j (addArg ρ (Y z)) le_top (.inl s) (.inl e) (.inr ()) cm he (ye z)).2
    change (check (mark z.1)).ForcesMem (ρ s).1 q
    rw [hs,← (ZFSet.mem_range.1 z.2).choose_spec]
    exact mark_forced E c high dir up _ q

end
end Threading.Material
