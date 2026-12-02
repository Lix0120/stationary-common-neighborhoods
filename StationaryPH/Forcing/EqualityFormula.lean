import StationaryPH.Forcing.CanonicalNames

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {α : Type}

/-- Collection on the part of the domain on which a witness exists. -/
theorem ZFCMinus.partial_collection (modM : ZFCMinus M) {β : Type}
    (φ : Fml (Unit ⊕ (Unit ⊕ β))) (ρ : β → M) (a : M) (R : M → M → Prop)
    (he : ∀ x y, φ.Realize (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) ρ)) ↔ R x y) :
    ∃ b : M, (∀ x : M, x.1 ∈ a.1 → (∃ y, R x y) → ∃ y : M, y.1 ∈ b.1 ∧ R x y) ∧
      ∀ y : M, y.1 ∈ b.1 → ∃ x : M, x.1 ∈ a.1 ∧ R x y := by
  let ψ : Fml (Unit ⊕ β) := exSets fun i y =>
    φ.relabel (Sum.elim (fun _ => i (Sum.inl ())) (Sum.elim (fun _ => y) (fun p => i (Sum.inr p))))
  obtain ⟨s,hs⟩ := modM.separate ψ ρ a
  have dom (x : M) : x.1 ∈ s.1 ↔ x.1 ∈ a.1 ∧ ∃ y : M, R x y := by
    rw [hs]; apply and_congr_right; intro _
    simp only [ψ,realize_exSets,Language.Formula.realize_relabel]
    apply exists_congr; intro y
    convert he x y using 2
    funext t; rcases t with ⟨⟩ | (⟨⟩ | t) <;> rfl
  obtain ⟨b,hb,hgood⟩ := strong_collection modM.transitive modM.toSeparation modM.toCollection φ ρ s R he
    (fun x hx => ((dom x).1 hx).2)
  exact ⟨b,fun x hx H => hb x ((dom x).2 ⟨hx,H⟩),fun y hy => by
    obtain ⟨x,hx,H⟩ := hgood y hy; exact ⟨x,((dom x).1 hx).1,H⟩⟩

namespace EqualityFormula

abbrev tag (a b p : ZFSet.{u}) := ZFSet.pair (ZFSet.pair a b) p

def inGraph (g a b p : α) : Fml α :=
  exSets fun i t => isPair t (i a) (i b) ⊓ hasEdge (i g) t (i p)

theorem realize_inGraph (hM : Transitive M) (ρ : α → M) (g a b p : α) :
    (inGraph g a b p).Realize ρ ↔ tag (ρ a).1 (ρ b).1 (ρ p).1 ∈ (ρ g).1 := by
  simp only [inGraph,realize_exSets,Language.Formula.realize_inf,realize_isPair hM,
    realize_hasEdge hM,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨_,he,h⟩ => by simpa only [he] using h,fun h => ⟨⟨_,(coordinates_mem hM (ρ g).2 h).1⟩,rfl,h⟩⟩

/-- A stronger condition and a matching tag in the other name. -/
def Answer (rev : Bool) (d o g a x q : ZFSet.{u}) : Prop :=
  ∃ y t, ZFSet.pair y t ∈ a ∧ ∃ r ∈ d, ZFSet.pair r q ∈ o ∧ ZFSet.pair r t ∈ o ∧
    (if rev then tag y x r else tag x y r) ∈ g

def answer (rev : Bool) (d o g a x q : α) : Fml α :=
  exSets fun i y => exSets fun j t => hasEdge (j (i a)) (j y) t ⊓
    exIn (j (i d)) fun k r => hasEdge (k (j (i o))) r (k (j (i q))) ⊓
      hasEdge (k (j (i o))) r (k t) ⊓
      inGraph (k (j (i g))) (if rev then k (j y) else k (j (i x)))
        (if rev then k (j (i x)) else k (j y)) r

theorem realize_answer (hM : Transitive M) (ρ : α → M) (rev : Bool) (d o g a x q : α) :
    (answer rev d o g a x q).Realize ρ ↔ Answer rev (ρ d).1 (ρ o).1 (ρ g).1 (ρ a).1 (ρ x).1 (ρ q).1 := by
  cases rev <;>
    simp only [answer,Answer,realize_exSets,Language.Formula.realize_inf,realize_exIn hM,
      realize_hasEdge hM,realize_inGraph hM,extend,Sum.elim_inl,Sum.elim_inr,exists_prop,
      Bool.false_eq_true,↓reduceIte,and_assoc] <;>
    exact ⟨fun ⟨y,t,ha,H⟩ => ⟨y.1,t.1,ha,H⟩,fun ⟨y,t,ha,H⟩ =>
      ⟨⟨y,(coordinates_mem hM (ρ a).2 ha).1⟩,⟨t,(coordinates_mem hM (ρ a).2 ha).2⟩,ha,H⟩⟩

def Side (rev : Bool) (d o g a b p : ZFSet.{u}) : Prop :=
  ∀ x t, ZFSet.pair x t ∈ a → ∀ q ∈ d, ZFSet.pair q p ∈ o → ZFSet.pair q t ∈ o → Answer rev d o g b x q

def side (rev : Bool) (d o g a b p : α) : Fml α :=
  allSets fun i x => allSets fun j t => (hasEdge (j (i a)) (j x) t).imp
    (allIn (j (i d)) fun k q => (hasEdge (k (j (i o))) q (k (j (i p)))).imp
      ((hasEdge (k (j (i o))) q (k t)).imp
        (answer rev (k (j (i d))) (k (j (i o))) (k (j (i g))) (k (j (i b))) (k (j x)) q)))

theorem realize_side (hM : Transitive M) (ρ : α → M) (rev : Bool) (d o g a b p : α) :
    (side rev d o g a b p).Realize ρ ↔ Side rev (ρ d).1 (ρ o).1 (ρ g).1 (ρ a).1 (ρ b).1 (ρ p).1 := by
  simp only [side,realize_allSets,Language.Formula.realize_imp,realize_allIn hM,
    realize_hasEdge hM,realize_answer hM,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun H x t ht => H ⟨x,(coordinates_mem hM (ρ a).2 ht).1⟩ ⟨t,(coordinates_mem hM (ρ a).2 ht).2⟩ ht,
    fun H x t ht => H x.1 t.1 ht⟩

/-- Every triple in the relation satisfies both dense containment clauses for forced equality. -/
def Valid (d o g : ZFSet.{u}) : Prop :=
  ∀ a b p, tag a b p ∈ g → Side false d o g a b p ∧ Side true d o g b a p

def valid (d o g : α) : Fml α :=
  allSets fun i a => allSets fun j b => allSets fun k p =>
    (inGraph (k (j (i g))) (k (j a)) (k b) p).imp
      (side false (k (j (i d))) (k (j (i o))) (k (j (i g))) (k (j a)) (k b) p ⊓
       side true (k (j (i d))) (k (j (i o))) (k (j (i g))) (k b) (k (j a)) p)

theorem realize_valid (hM : Transitive M) (ρ : α → M) (d o g : α) :
    (valid d o g).Realize ρ ↔ Valid (ρ d).1 (ρ o).1 (ρ g).1 := by
  simp only [valid,realize_allSets,Language.Formula.realize_imp,Language.Formula.realize_inf,
    realize_inGraph hM,realize_side hM,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro H a b p hp
    obtain ⟨hab,hp'⟩ := coordinates_mem hM (ρ g).2 hp
    have h := hM hab (ZFSet.mem_pair.2 (Or.inr rfl) : ({a,b} : ZFSet) ∈ ZFSet.pair a b)
    exact H ⟨a,hM h (ZFSet.mem_pair.2 (Or.inl rfl))⟩ ⟨b,hM h (ZFSet.mem_pair.2 (Or.inr rfl))⟩ ⟨p,hp'⟩ hp
  · exact fun H a b p => H a.1 b.1 p.1

theorem Answer.mono {rev d o g b x q g'} (h : Answer rev d o g b x q) (hsub : g ⊆ g') :
    Answer rev d o g' b x q := by
  obtain ⟨y,t,ht,r,hr,hq,hs,hg⟩ := h
  exact ⟨y,t,ht,r,hr,hq,hs,hsub hg⟩

theorem Side.mono {rev d o g a b p g'} (h : Side rev d o g a b p) (hsub : g ⊆ g') :
    Side rev d o g' a b p := fun x t ht q hq hp hqt => (h x t ht q hq hp hqt).mono hsub

theorem Valid.union {d o C : ZFSet.{u}} (hg : ∀ g ∈ C, Valid d o g) : Valid d o (⋃₀ C) := by
  intro a b p hp
  obtain ⟨g,hg',h⟩ := ZFSet.mem_sUnion.1 hp
  obtain ⟨hl,hr⟩ := hg g hg' a b p h
  have hs : g ⊆ ⋃₀ C := fun _ hx => ZFSet.mem_sUnion_of_mem hx hg'
  exact ⟨hl.mono hs,hr.mono hs⟩

theorem Valid.insert_tag {d o g a b p : ZFSet.{u}} (hg : Valid d o g)
    (hl : Side false d o g a b p) (hr : Side true d o g b a p) : Valid d o (insert (tag a b p) g) := by
  intro a' b' p' hp
  have hs : g ⊆ insert (tag a b p) g := fun _ hx => ZFSet.mem_insert_iff.2 (Or.inr hx)
  rcases ZFSet.mem_insert_iff.1 hp with he | h
  · obtain ⟨hab,rfl⟩ := ZFSet.pair_inj.1 he
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 hab
    exact ⟨hl.mono hs,hr.mono hs⟩
  · obtain ⟨hl',hr'⟩ := hg a' b' p' h
    exact ⟨hl'.mono hs,hr'.mono hs⟩

end EqualityFormula
end
end Forcing.SetFormula
