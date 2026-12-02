import StationaryPH.Threading.Decision

namespace Threading

open Set Cardinal
universe u
variable {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal) := κ.ord.toType
private abbrev R (κ : Cardinal.{u}) (A : Type u) [AddCommGroup A] := Approx (K κ) A

/-- A bounded one-family, before imposing the trivializing equations. -/
structure BoundedOne (K A : Type u) [LinearOrder K] where
  height : K
  rows : One (Iic height) A

instance {K : Type u} [LinearOrder K] : PartialOrder (BoundedOne K A) where
  le f g := ∃ h : g.height ≤ f.height, ∀ a : Iic g.height, f.rows ⟨a.val,a.prop.trans h⟩ = g.rows a
  le_refl _ := ⟨le_rfl,fun _ => rfl⟩
  le_trans f g t hf hg := ⟨hg.choose.trans hf.choose,fun a => (hf.choose_spec ⟨a.val,a.prop.trans hg.choose⟩).trans (hg.choose_spec a)⟩
  le_antisymm f g hf hg := by
    obtain ⟨a,f⟩ := f
    obtain ⟨b,g⟩ := g
    have h : a = b := le_antisymm hg.choose hf.choose
    subst b
    exact congrArg (BoundedOne.mk a) (funext hf.choose_spec)

/-- Nice names for the height and the graph of a bounded one-family. -/
structure ThreadName (κ : Cardinal.{u}) (A : Type u) [AddCommGroup A] where
  height : Forcing.SubsetName (R κ A) (K κ)
  graph : GraphName κ A

namespace ThreadName

def Reads (n : ThreadName κ A) (q : R κ A) (t : BoundedOne (K κ) A) :=
  n.height.Forces q t.height ∧ ∀ a : Iic t.height, n.graph.Decides q a.val (t.rows a)

theorem reads_mono {n : ThreadName κ A} {p q : R κ A} {t} (hp : q ≤ p) (h : n.Reads p t) : n.Reads q t :=
  ⟨n.height.forces_mono hp h.1,fun a => n.graph.decides_mono hp (h.2 a)⟩

/-- The forcing clauses for a name for a bounded one-family, and for the equation dψ = Φ. -/
structure Valid (n : ThreadName κ A) (p : R κ A) : Prop where
  height_total : ∀ q ≤ p, ∃ r ≤ q, ∃ b, n.height.Forces r b
  row_total : ∀ q ≤ p, ∀ b, n.height.Forces q b → ∀ (a : Iic b) (x : Iio a.val),
    ∃ r ≤ q, ∃ c, n.graph.Forces r ⟨a.val,x,c⟩
  unique : ∀ q ≤ p, ∀ s t, n.Reads q s → n.Reads q t → s = t
  thread : ∀ q ≤ p, ∀ t, n.Reads q t → ∀ h : t.height ≤ q.height,
    Trivializes (restrictTwo (Iic_subset_Iic.mpr h) q.rows) t.rows

theorem Valid.decide {n : ThreadName κ A} {p : R κ A} (v : n.Valid p) (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (q : R κ A) (hq : q ≤ p) : ∃ r ≤ q, ∃ t, n.Reads r t := by
  obtain ⟨s,hs,b,hb⟩ := v.height_total q hq
  obtain ⟨r,hr,rows⟩ := n.graph.decide_bounded hκ hu s b
    (fun t ht => v.row_total t ((ht.trans hs).trans hq) b (n.height.forces_mono ht hb)) s le_rfl
  exact ⟨r,hr.trans hs,⟨b,fun a => (rows a).choose⟩,n.height.forces_mono hr hb,fun a => (rows a).choose_spec⟩

private def constSet {P X : Type u} (S : Set X) : Forcing.SubsetName P X := {z | z.1 ∈ S}

private theorem forces_constSet {P X : Type u} [Preorder P] {S : Set X} (p : P) (x : X) :
    (constSet S).Forces p x ↔ x ∈ S := by
  constructor
  · rintro h
    obtain ⟨_,_,_,_,hx⟩ := h p le_rfl
    exact hx
  · exact fun h => Forcing.SubsetName.forces_of_tag _ h

def check (t : BoundedOne (K κ) A) : ThreadName κ A :=
  ⟨constSet {t.height}, constSet {z | ∃ h : z.1 ≤ t.height, t.rows ⟨z.1,h⟩ z.2.1 = z.2.2}⟩

theorem reads_check (t : BoundedOne (K κ) A) (q : R κ A) (s : BoundedOne (K κ) A) :
    (check t).Reads q s ↔ s = t := by
  constructor
  · rintro ⟨hh,hf⟩
    have he : s.height = t.height := (forces_constSet q s.height).mp hh
    obtain ⟨b,f⟩ := s
    obtain ⟨a,g⟩ := t
    change b = a at he
    subst b
    apply congrArg (BoundedOne.mk a)
    funext y x
    obtain ⟨_,hy⟩ := (forces_constSet q _).mp (hf y x)
    exact hy.symm
  · rintro rfl
    exact ⟨(forces_constSet q _).mpr rfl,fun a x => (forces_constSet q _).mpr ⟨a.prop,rfl⟩⟩

theorem check_valid (d : Paired (K κ) A) :
    (check (BoundedOne.mk d.condition.height d.rows)).Valid d.condition := by
  refine ⟨fun q _ => ⟨q,le_rfl,_,(forces_constSet q _).mpr rfl⟩,?_,?_,?_⟩
  · intro q _ b hb a x
    have eqn : b = d.condition.height := (forces_constSet q _).mp hb
    exact ⟨q,le_rfl,d.rows ⟨a.val,a.prop.trans_eq eqn⟩ x,(forces_constSet q _).mpr ⟨a.prop.trans_eq eqn,rfl⟩⟩
  · intro q _ s t hs ht
    exact ((reads_check _ _ _).mp hs).trans ((reads_check _ _ _).mp ht).symm
  · intro q hq t ht _
    obtain rfl := (reads_check _ _ _).mp ht
    intro a b hab
    change rowClass (q.rows _ _ hab) = _
    rw [hq.rows a b hab]
    exact d.thread a b hab

end ThreadName
end Threading
