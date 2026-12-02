import StationaryPH.Square.OrderFormula
import StationaryPH.Square.AuxiliaryDefinition

namespace Square.Jensen
open Set FiniteClosure
open scoped Ordinal
universe u
noncomputable section

namespace Auxiliary

/-- Jensen's well-orders of the successive auxiliary sets Sξ. -/
def order (ξ : Ordinal.{u}) : ZFSet.{u} := Ordinal.limitRecOn ξ ∅ (fun a r => extendOrder r (aux a))
  (fun a _ f => ZFSet.sUnion (ZFSet.range (fun i : Iio a => f i.1 i.2)))

theorem order_zero : order (0 : Ordinal.{u}) = ∅ := Ordinal.limitRecOn_zero ..
theorem order_succ (ξ : Ordinal.{u}) : order (Order.succ ξ) = extendOrder (order ξ) (aux ξ) := Ordinal.limitRecOn_succ ..

theorem order_limit {θ : Ordinal.{u}} (h : Order.IsSuccLimit θ) : order θ = ZFSet.sUnion (ZFSet.range (fun i : Iio θ => order i.1)) :=
  Ordinal.limitRecOn_limit _ _ _ _ h

theorem mem_order_limit {θ : Ordinal.{u}} (h : Order.IsSuccLimit θ) {p : ZFSet.{u}} :
    p ∈ order θ ↔ ∃ ξ < θ, p ∈ order ξ := by
  rw [order_limit h,ZFSet.mem_sUnion]
  exact ⟨fun ⟨_,hs,hp⟩ => by obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hs; exact ⟨i.1,i.2,hp⟩,
    fun ⟨ξ,lt,hp⟩ => ⟨order ξ,ZFSet.mem_range.2 ⟨⟨ξ,lt⟩,rfl⟩,hp⟩⟩

theorem order_subset_prod (ξ : Ordinal.{u}) : order ξ ⊆ ZFSet.prod (aux ξ) (aux ξ) := by
  induction ξ using Ordinal.limitRecOn with
  | H₁ => rw [order_zero]; exact fun _ h => (ZFSet.not_mem_empty _ h).elim
  | H₂ ξ ih =>
    intro p hp
    obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_extendOrder.1 (order_succ ξ ▸ hp)
    rw [aux_succ]
    exact ZFSet.mem_prod.2 ⟨x,hx,y,hy,rfl⟩
  | H₃ ξ lim ih =>
    intro p hp
    obtain ⟨ν,lt,hp⟩ := (mem_order_limit lim).1 hp
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.1 (ih ν lt hp)
    exact ZFSet.mem_prod.2 ⟨x,aux_mono lt.le hx,y,aux_mono lt.le hy,rfl⟩

private theorem in_aux {ξ : Ordinal.{u}} {x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ order ξ) : x ∈ aux ξ ∧ y ∈ aux ξ := by
  obtain ⟨a,ha,b,hb,e⟩ := ZFSet.mem_prod.1 (order_subset_prod _ h)
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 e
  exact ⟨ha,hb⟩

private theorem order_subset_succ (ξ : Ordinal.{u}) : order ξ ⊆ order (Order.succ ξ) := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.1 (order_subset_prod _ hp)
  rw [order_succ]
  exact (extendOrder_old hx hy).2 hp

theorem order_mono {ξ θ : Ordinal.{u}} (le : ξ ≤ θ) : order ξ ⊆ order θ := by
  induction θ using Ordinal.limitRecOn generalizing ξ with
  | H₁ => exact (Ordinal.le_zero.1 le) ▸ fun _ h => h
  | H₂ θ ih =>
    rcases lt_or_eq_of_le le with h | rfl
    · exact fun _ hz => order_subset_succ θ (ih (Order.lt_succ_iff.1 h) hz)
    · exact fun _ h => h
  | H₃ θ lim ih =>
    rcases lt_or_eq_of_le le with h | rfl
    · exact fun _ hz => (mem_order_limit lim).2 ⟨ξ,h,hz⟩
    · exact fun _ h => h

private theorem old_of_less {r a x y : ZFSet.{u}} (hy : y ∈ a) (h : less r a x y) : x ∈ a := by
  obtain ⟨p,hp,h⟩ := h
  let t : Base a := ⟨y,ZFSet.mem_insert_iff.2 (Or.inr hy)⟩
  have e := h (.inl t) rfl
  rcases p with s | z
  · exact hp ▸ e.1
  · exact False.elim e

/-- The predecessors of any member of Sξ are unchanged at all later stages. -/
theorem order_below {ξ θ : Ordinal.{u}} (le : ξ ≤ θ) {x y : ZFSet.{u}} (hy : y ∈ aux ξ) :
    ZFSet.pair x y ∈ order θ ↔ ZFSet.pair x y ∈ order ξ := by
  refine ⟨?_,fun h => order_mono le h⟩
  induction θ using Ordinal.limitRecOn generalizing ξ with
  | H₁ => exact (Ordinal.le_zero.1 le) ▸ fun h => h
  | H₂ θ ih =>
    rcases lt_or_eq_of_le le with h | rfl
    · intro p
      have hξ := Order.lt_succ_iff.1 h
      have yθ := aux_mono hξ hy
      rw [order_succ] at p
      obtain ⟨s,_,t,_,e,hp⟩ := mem_extendOrder.1 p
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 e
      exact ih hξ hy ((extendOrder_old (old_of_less yθ hp) yθ).1 p)
    · exact id
  | H₃ θ lim ih =>
    rcases lt_or_eq_of_le le with h | rfl
    · intro p
      obtain ⟨ν,lt,hp⟩ := (mem_order_limit lim).1 p
      rcases le_total ξ ν with le | le
      · exact ih ν lt le hy hp
      · exact order_mono le hp
    · exact id

/-- The material relation on Sξ well-orders Sξ, also at limit stages. -/
theorem wellOrder (θ : Ordinal.{u}) : IsWellOrder (aux θ).toSet (rel (order θ) (aux θ)) := by
  induction θ using Ordinal.limitRecOn with
  | H₁ =>
    rw [aux_zero,order_zero]
    exact { trichotomous := fun x => (ZFSet.not_mem_empty _ x.2).elim
            trans := fun x => (ZFSet.not_mem_empty _ x.2).elim
            wf := ⟨fun x => (ZFSet.not_mem_empty _ x.2).elim⟩ }
  | H₂ θ ih =>
    rw [aux_succ,order_succ]
    letI := ih
    exact extendOrder_wellOrder _ _
  | H₃ θ lim ih =>
    let R (ν : Ordinal.{u}) := rel (order ν) (aux ν)
    let lift {ν : Ordinal.{u}} (lt : ν < θ) (a : (aux ν).toSet) : (aux θ).toSet := ⟨a.1,aux_mono lt.le a.2⟩
    refine { trichotomous := ?_, trans := ?_, wf := ?_ }
    · intro x y
      obtain ⟨ξ,hξ,hx⟩ := (mem_aux_limit lim).1 x.2
      obtain ⟨η,hη,hy⟩ := (mem_aux_limit lim).1 y.2
      let ν := max ξ η
      have hν : ν < θ := max_lt hξ hη
      letI := ih ν hν
      let a : (aux ν).toSet := ⟨x.1,aux_mono (le_max_left _ _) hx⟩
      let b : (aux ν).toSet := ⟨y.1,aux_mono (le_max_right _ _) hy⟩
      rcases trichotomous_of (R ν) a b with h | e | h
      · exact Or.inl (order_mono hν.le h)
      · exact Or.inr (Or.inl (Subtype.ext (congrArg (fun t : (aux ν).toSet => t.1) e)))
      · exact Or.inr (Or.inr (order_mono hν.le h))
    · intro x y z xy yz
      obtain ⟨ν,hν,hz⟩ := (mem_aux_limit lim).1 z.2
      letI := ih ν hν
      have yz' := (order_below hν.le hz).1 yz
      have hy := (in_aux yz').1
      have xy' := (order_below hν.le hy).1 xy
      let a : (aux ν).toSet := ⟨x.1,(in_aux xy').1⟩
      let b : (aux ν).toSet := ⟨y.1,hy⟩
      let c : (aux ν).toSet := ⟨z.1,hz⟩
      exact order_mono hν.le (trans_of (R ν) (a := a) (b := b) (c := c) xy' yz')
    · apply WellFounded.wellFounded_iff_has_min.2
      rintro s ⟨z,hz⟩
      obtain ⟨ν,hν,h⟩ := (mem_aux_limit lim).1 z.2
      letI := ih ν hν
      let t : Set (aux ν).toSet := {a | lift hν a ∈ s}
      have n : t.Nonempty := ⟨⟨z.1,h⟩,hz⟩
      obtain ⟨m,hm,least⟩ := (IsWellFounded.wf (r := R ν)).has_min t n
      refine ⟨lift hν m,hm,?_⟩
      intro x hx pred
      have p := (order_below hν.le m.2).1 pred
      exact least ⟨x.1,(in_aux p).1⟩ hx p

end Auxiliary
end
end Square.Jensen
