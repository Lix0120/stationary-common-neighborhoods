import StationaryPH.Square.FiniteClosure
import Mathlib.Data.Prod.Lex

namespace Square.Jensen
open Set Function
universe u
noncomputable section
namespace FiniteClosure
open Classical

def rel (r a : ZFSet.{u}) (x y : a.toSet) : Prop := ZFSet.pair x.1 y.1 ∈ r

def baseLess (r a x y : ZFSet.{u}) : Prop :=
  x ∈ a ∧ (y = a ∨ y ∈ a ∧ ZFSet.pair x y ∈ r)

abbrev Base (a : ZFSet.{u}) := (Insert.insert a a : ZFSet).toSet

private def rank {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] (x : Base a) : Ordinal.{u+1} :=
  if h : x.1 ∈ a then Ordinal.typein (rel r a) ⟨x.1,h⟩ else Ordinal.type (rel r a)

private theorem base_eq {a : ZFSet.{u}} (x : Base a) (h : x.1 ∉ a) : x.1 = a :=
  (ZFSet.mem_insert_iff.1 x.2).resolve_right h

private theorem rank_lt {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] (x y : Base a) :
    rank (r := r) x < rank (r := r) y ↔ baseLess r a x.1 y.1 := by
  by_cases hx : x.1 ∈ a <;> by_cases hy : y.1 ∈ a
  · have hn : y.1 ≠ a := fun e => ZFSet.mem_irrefl a (by rwa [e] at hy)
    rw [rank,rank,dif_pos hx,dif_pos hy,Ordinal.typein_lt_typein]
    simp [baseLess,rel,hx,hy,hn]
  · rw [rank,rank,dif_pos hx,dif_neg hy]
    exact iff_of_true (Ordinal.typein_lt_type _ _) ⟨hx,Or.inl (base_eq y hy)⟩
  · simp only [rank,dif_neg hx,dif_pos hy,baseLess,hx,false_and,iff_false]
    exact not_lt_of_ge (Ordinal.typein_lt_type _ _).le
  · simp [rank,hx,hy,baseLess]

private theorem rank_inj {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] :
    Injective (rank (a := a) (r := r)) := by
  intro x y e
  apply Subtype.ext
  by_cases hx : x.1 ∈ a <;> by_cases hy : y.1 ∈ a
  · simpa [rank,hx,hy] using e
  · exact False.elim ((Ordinal.typein_lt_type (rel r a) ⟨x.1,hx⟩).ne (by simpa [rank,hx,hy] using e))
  · exact False.elim ((Ordinal.typein_lt_type (rel r a) ⟨y.1,hy⟩).ne' (by simpa [rank,hx,hy] using e))
  · exact (base_eq x hx).trans (base_eq y hy).symm

abbrev Code (a : ZFSet.{u}) := Base a ⊕ (Basis × Base a × Base a × Base a)

def decode {a : ZFSet.{u}} : Code a → ZFSet.{u}
  | .inl x => x.1
  | .inr (k,x,y,z) => k.eval x.1 y.1 z.1

theorem exists_code {a z : ZFSet.{u}} : z ∈ step a ↔ ∃ p : Code a, decode p = z := by
  rw [mem_step]
  constructor
  · rintro (h | ⟨k,x,hx,y,hy,w,hw,e⟩)
    · exact ⟨.inl ⟨z,h⟩,rfl⟩
    · exact ⟨.inr (k,⟨x,hx⟩,⟨y,hy⟩,⟨w,hw⟩),e⟩
  · rintro ⟨x | ⟨k,x,y,w⟩,rfl⟩
    · exact Or.inl x.2
    · exact Or.inr ⟨k,x.1,x.2,y.1,y.2,w.1,w.2,rfl⟩

def index (k : Basis) : ℕ := (Fintype.equivFin Basis k).val

private theorem index_inj : Injective index := Fin.val_injective.comp (Fintype.equivFin Basis).injective

def codeLess (r a : ZFSet.{u}) : Code a → Code a → Prop
  | .inl x, .inl y => baseLess r a x.1 y.1
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr (k,x,y,z), .inr (l,b,c,d) => index k < index l ∨ k = l ∧
    (baseLess r a x.1 b.1 ∨ x = b ∧ (baseLess r a y.1 c.1 ∨ y = c ∧ baseLess r a z.1 d.1))

private abbrev Key := ℕ ×ₗ Ordinal.{u+1} ×ₗ Ordinal.{u+1} ×ₗ Ordinal.{u+1}

private def key {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] : Code a → Key.{u}
  | .inl x => toLex (0,toLex (rank (r := r) x,toLex (0,0)))
  | .inr (k,x,y,z) => toLex (index k + 1,toLex (rank (r := r) x,toLex (rank (r := r) y,rank (r := r) z)))

private theorem key_lt {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] (p q : Code a) :
    key (r := r) p < key (r := r) q ↔ codeLess r a p q := by
  rcases p with x | ⟨k,x,y,z⟩ <;> rcases q with b | ⟨l,b,c,d⟩ <;>
    simp [key,codeLess,Prod.Lex.toLex_lt_toLex,rank_lt,(rank_inj (r := r)).eq_iff,index_inj.eq_iff]

set_option linter.unnecessarySimpa false in
private theorem key_inj {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] : Injective (key (a := a) (r := r)) := by
  rintro (x | ⟨k,x,y,z⟩) (b | ⟨l,b,c,d⟩) h <;>
    simpa [key,(rank_inj (r := r)).eq_iff,index_inj.eq_iff,Prod.ext_iff] using h

/-- The order of least codes under the nine rudimentary operations. -/
def less (r a x y : ZFSet.{u}) : Prop :=
  ∃ p : Code a, decode p = x ∧ ∀ q : Code a, decode q = y → codeLess r a p q

private def candidates {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] (x : (step a).toSet) : Set Key.{u} :=
  {i | ∃ p : Code a, decode p = x.1 ∧ key (r := r) p = i}

private theorem has_candidate {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] (x : (step a).toSet) :
    (candidates (r := r) x).Nonempty := by
  obtain ⟨p,h⟩ := exists_code.1 x.2
  exact ⟨_,p,h,rfl⟩

private def least {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] (x : (step a).toSet) : Key.{u} :=
  wellFounded_lt.min _ (has_candidate (r := r) x)

private theorem least_spec {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] (x : (step a).toSet) :
    ∃ p : Code a, decode p = x.1 ∧ key (r := r) p = least (r := r) x :=
  wellFounded_lt.min_mem (candidates (r := r) x) (has_candidate x)

private theorem least_le {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] (x : (step a).toSet)
    (p : Code a) (h : decode p = x.1) : least (r := r) x ≤ key (r := r) p :=
  wellFounded_lt.min_le (s := candidates (r := r) x) ⟨p,h,rfl⟩

private theorem least_lt {r a : ZFSet.{u}} [IsWellOrder a.toSet (rel r a)] (x y : (step a).toSet) :
    least (r := r) x < least (r := r) y ↔ less r a x.1 y.1 := by
  constructor
  · intro h
    obtain ⟨p,hp,e⟩ := least_spec (r := r) x
    exact ⟨p,hp,fun q hq => (key_lt p q).1 (e.symm ▸ h.trans_le (least_le y q hq))⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨q,hq,e⟩ := least_spec (r := r) y
    exact e ▸ (least_le x p hp).trans_lt ((key_lt p q).2 (h q hq))

/-- The order of least codes well-orders S(a). -/
theorem wellOrder_less (r a : ZFSet.{u}) [IsWellOrder a.toSet (rel r a)] :
    IsWellOrder (step a).toSet (fun x y => less r a x.1 y.1) := by
  let e : (fun x y : (step a).toSet => less r a x.1 y.1) ↪r ((· < ·) : Key.{u} → Key.{u} → Prop) :=
    { toFun := least (r := r)
      inj' := by
        intro x y h
        obtain ⟨p,hp,ep⟩ := least_spec (r := r) x
        obtain ⟨q,hq,eq⟩ := least_spec (r := r) y
        exact Subtype.ext (hp.symm.trans ((congrArg decode (key_inj (ep.trans (h.trans eq.symm)))).trans hq))
      map_rel_iff' := least_lt _ _ }
  exact e.isWellOrder

theorem less_base {r a : ZFSet.{u}} (x y : Base a) :
    less r a x.1 y.1 ↔ baseLess r a x.1 y.1 := by
  constructor
  · rintro ⟨p,hp,h⟩
    have hy := h (.inl y) rfl
    rcases p with s | b
    · exact hp ▸ hy
    · exact False.elim hy
  · intro h
    refine ⟨.inl x,rfl,?_⟩
    rintro (t | _) ht
    · change t.1 = y.1 at ht
      change baseLess r a x.1 t.1
      rwa [ht]
    · trivial

theorem less_new {r a : ZFSet.{u}} (x : Base a) {y : ZFSet.{u}} (hy : y ∉ Insert.insert a a) :
    less r a x.1 y := by
  refine ⟨.inl x,rfl,?_⟩
  rintro (t | _) ht
  · exact False.elim (hy (ht ▸ t.2))
  · trivial

end FiniteClosure
end
end Square.Jensen
