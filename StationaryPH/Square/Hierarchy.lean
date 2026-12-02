import StationaryPH.Square.RudDefinition

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
open Constructible (ordinal mem_ordinal)
universe u
noncomputable section


structure Hierarchy where
  next : ZFSet.{u} → ZFSet.{u} → Prop
  formula {ι : Type} (x a : ι) : Fml ι
  realize_formula {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W) {ι : Type} (ρ : ι → W) (x a : ι) :
    (formula x a).Realize ρ ↔ next (ρ a).1 (ρ x).1
  next_mem {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W) {a x : ZFSet.{u}} :
    a ∈ W → next a x → x ∈ W
  level : Ordinal.{u} → ZFSet.{u}
  mem_iff {α : Ordinal.{u}} {x : ZFSet.{u}} : x ∈ level α ↔ ∃ β < α, next (level β) x

namespace Hierarchy
variable (R : Hierarchy.{u})
private def row (g i x : ZFSet.{u}) : Prop :=
  ∃ j ∈ i, ∃ y, ZFSet.pair j y ∈ g ∧ R.next y x

private def stage (g i y : ZFSet.{u}) : Prop := ∀ x, x ∈ y ↔ R.row g i x

private def history (g a : ZFSet.{u}) : Prop := ∀ i ∈ a,
  (∃ y, ZFSet.pair i y ∈ g) ∧ ∀ y, ZFSet.pair i y ∈ g → R.stage g i y

def rowF {α : Type} (g i x : α) : Fml α := exIn i fun l j => exSets fun m y =>
  hasEdge (m (l g)) (m j) y ⊓ R.formula (m (l x)) y

private def stageF {α : Type} (g i y : α) : Fml α := allSets fun l x =>
  (isMem x (l y)).iff (R.rowF (l g) (l i) x)

private def historyF {α : Type} (g a : α) : Fml α := allIn a fun l i =>
  (exSets fun m y => hasEdge (m (l g)) (m i) y) ⊓
  (allSets fun m y => (hasEdge (m (l g)) (m i) y).imp (R.stageF (m (l g)) (m i) y))

/-- The formula for a level, with a set coding the preceding levels. -/
def levelF {α : Type} (i y : α) : Fml α := exSets fun l g =>
  R.historyF g (l i) ⊓ R.stageF g (l i) (l y)

private theorem row_mem {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {g i x : ZFSet.{u}} (hg : g ∈ W) (h : R.row g i x) : x ∈ W := by
  obtain ⟨j,_,y,he,hz⟩ := h
  have hy := (coordinates_mem hw hg he).2
  exact R.next_mem hw closed hy hz

theorem realize_rowF {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {α : Type} (ρ : α → W) (g i x : α) : (R.rowF g i x).Realize ρ ↔ R.row (ρ g).1 (ρ i).1 (ρ x).1 := by
  simp only [rowF,realize_exIn hw,realize_exSets,Language.Formula.realize_inf,realize_hasEdge hw,
    R.realize_formula hw closed,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  exact ⟨fun ⟨j,hj,y,h⟩ => ⟨j,hj,y.1,h⟩,fun ⟨j,hj,y,he,hy⟩ => ⟨j,hj,⟨y,(coordinates_mem hw (ρ g).2 he).2⟩,he,hy⟩⟩

private theorem realize_stageF {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {α : Type} (ρ : α → W) (g i y : α) : (R.stageF g i y).Realize ρ ↔ R.stage (ρ g).1 (ρ i).1 (ρ y).1 := by
  simp only [stageF,realize_allSets,Language.Formula.realize_iff,realize_isMem,R.realize_rowF hw closed,
    extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun h x => ⟨fun hx => (h ⟨x,hw (ρ y).2 hx⟩).1 hx,fun hx => (h ⟨x,R.row_mem hw closed (ρ g).2 hx⟩).2 hx⟩,
    fun h x => h x.1⟩

private theorem realize_historyF {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {α : Type} (ρ : α → W) (g a : α) : (R.historyF g a).Realize ρ ↔ R.history (ρ g).1 (ρ a).1 := by
  simp only [historyF,realize_allIn hw,realize_exSets,realize_allSets,Language.Formula.realize_inf,
    Language.Formula.realize_imp,realize_hasEdge hw,R.realize_stageF hw closed,extend,Sum.elim_inl,Sum.elim_inr]
  apply forall_congr'; intro z
  apply forall_congr'; intro hz
  apply and_congr
  · exact ⟨fun ⟨y,hy⟩ => ⟨y.1,hy⟩,fun ⟨y,hy⟩ => ⟨⟨y,(coordinates_mem hw (ρ g).2 hy).2⟩,hy⟩⟩
  · exact ⟨fun h y hy => h ⟨y,(coordinates_mem hw (ρ g).2 hy).2⟩ hy,fun h y hy => h y.1 hy⟩

def levelGraph (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun β : Iio α => ZFSet.pair (ordinal β.1) (R.level β.1))

theorem edge_levelGraph {α β : Ordinal.{u}} {y : ZFSet.{u}} :
    ZFSet.pair (ordinal β) y ∈ R.levelGraph α ↔ β < α ∧ y = R.level β := by
  rw [levelGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨γ,hγ⟩,h⟩
    obtain ⟨hΓ,hy⟩ := ZFSet.pair_inj.1 h
    have hβ : γ = β := by simpa only [Constructible.rank_ordinal] using congrArg ZFSet.rank hΓ
    subst β; exact ⟨hγ,hy.symm⟩
  · rintro ⟨h,rfl⟩; exact ⟨⟨β,h⟩,rfl⟩

private theorem row_iff {β : Ordinal.{u}} {g x : ZFSet.{u}}
    (edge : ∀ γ < β, ∀ y, ZFSet.pair (ordinal γ) y ∈ g ↔ y = R.level γ) :
    R.row g (ordinal β) x ↔ x ∈ R.level β := by
  rw [R.mem_iff]
  constructor
  · rintro ⟨j,hj,y,hy,hx⟩
    obtain ⟨γ,hγ,rfl⟩ := mem_ordinal.1 hj
    exact ⟨γ,hγ,(edge γ hγ y).1 hy ▸ hx⟩
  · rintro ⟨γ,hγ,hx⟩
    exact ⟨ordinal γ,mem_ordinal.2 ⟨γ,hγ,rfl⟩,R.level γ,(edge γ hγ _).2 rfl,hx⟩

theorem graph_stage {α β : Ordinal.{u}} (hβ : β ≤ α) : R.stage (R.levelGraph α) (ordinal β) (R.level β) :=
  fun _ => (R.row_iff (fun _ hγ _ => R.edge_levelGraph.trans (and_iff_right (hγ.trans_le hβ)))).symm

private theorem graph_history (α : Ordinal.{u}) : R.history (R.levelGraph α) (ordinal α) := by
  intro i hi
  obtain ⟨β,hβ,rfl⟩ := mem_ordinal.1 hi
  refine ⟨⟨R.level β,R.edge_levelGraph.2 ⟨hβ,rfl⟩⟩,?_⟩
  intro y hy
  exact (R.edge_levelGraph.1 hy).2 ▸ R.graph_stage hβ.le

private theorem history_edge {α : Ordinal.{u}} {g : ZFSet.{u}} (h : R.history g (ordinal α))
    (β : Ordinal.{u}) (hβ : β < α) (y : ZFSet.{u}) : ZFSet.pair (ordinal β) y ∈ g ↔ y = R.level β := by
  induction β using WellFoundedLT.induction generalizing y with
  | ind β ih =>
    have H := h (ordinal β) (mem_ordinal.2 ⟨β,hβ,rfl⟩)
    have eq (y : ZFSet) (hy : ZFSet.pair (ordinal β) y ∈ g) : y = R.level β := ZFSet.ext fun x =>
      (H.2 y hy x).trans (R.row_iff (fun γ hγ z => ih γ hγ (hγ.trans hβ) z))
    refine ⟨eq y,?_⟩
    rintro rfl
    obtain ⟨z,hz⟩ := H.1
    exact eq z hz ▸ hz

theorem eq_level_of_realize {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {ι : Type} (ρ : ι → W) {i y : ι} {α : Ordinal.{u}} (hi : (ρ i).1 = ordinal α)
    (h : (R.levelF i y).Realize ρ) : (ρ y).1 = R.level α := by
  simp only [levelF,realize_exSets,Language.Formula.realize_inf,R.realize_historyF hw closed,
    R.realize_stageF hw closed,extend,Sum.elim_inl,Sum.elim_inr,hi] at h
  obtain ⟨g,hg,hs⟩ := h
  exact ZFSet.ext fun x => (hs x).trans (R.row_iff (R.history_edge hg))

theorem realize_levelF_of_graph {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {ι : Type} (ρ : ι → W) {i y : ι} {α : Ordinal.{u}} (hi : (ρ i).1 = ordinal α) (hg : R.levelGraph α ∈ W)
    (hy : (ρ y).1 = R.level α) : (R.levelF i y).Realize ρ := by
  simp only [levelF,realize_exSets,Language.Formula.realize_inf,R.realize_historyF hw closed,
    R.realize_stageF hw closed,extend,Sum.elim_inl,Sum.elim_inr,hi,hy]
  exact ⟨⟨_,hg⟩,R.graph_history α,R.graph_stage le_rfl⟩

end Hierarchy
end
end Square.Jensen
