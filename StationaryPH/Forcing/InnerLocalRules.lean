import StationaryPH.Forcing.InnerDeciding

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {H : Name Q}
variable {w : P → ZFSet.{u}} {ι I : Type}
variable {j : ForcedEmbedding W κ Q ⊤} {m : PosetIn W w}

abbrev InnerAssertion.Local (A : InnerAssertion ι) (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w)
    (H : Name Q) (a : ι → j.T) (s : Q) := j.locallyInner m H A.formula (a ∘ A.free) (a ∘ A.bound) s

theorem InnerAssertion.local_of (A : InnerAssertion ι) {a : ι → j.T} {x : j.T} {s : Q}
    (h : x.1.ForcesMem H s) (f : A.HoldsAt j m a x s) : A.Local j m H a s :=
  fun t ht => ⟨t,le_rfl,x,Name.forcesMem_mono ht h,forces_mono _ _ _ _ ht f⟩

theorem GenericName.common (g : j.GenericName (j.innerCarrier m) H) {x y : j.T} {s : Q}
    (hx : x.1.ForcesMem H s) (hy : y.1.ForcesMem H s) : ∃ t ≤ s, ∃ z : j.T, z.1.ForcesMem H t ∧
      x.1.ForcesSubset z.1 t ∧ y.1.ForcesSubset z.1 t := by
  obtain ⟨t,ht,z,hz,hx',hy'⟩ := g.dir hx hy s le_rfl
  obtain ⟨Z,eq⟩ := j.local_member le_top (Name.forcesMem_mono le_top (j.innerCarrier m).2) (g.subset z t le_top hz)
  exact ⟨t,ht,Z,Name.forcesMem_congr (Name.forcesEq_symm eq) (Name.forcesEq_refl _ _) hz,
    Name.forcesSubset_trans hx' (Name.forcesSubset_of_eq (Name.forcesEq_symm eq)),
    Name.forcesSubset_trans hy' (Name.forcesSubset_of_eq (Name.forcesEq_symm eq))⟩

theorem InnerAssertion.antitone [Finite ι] (A : InnerAssertion ι) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) {a : ι → j.T} {s : Q} (valid : ∀ i, j.InnerName (j.innerCarrier m) (a i) s)
    {x y : j.T} (hx : x.1.ForcesMem (j.innerCarrier m).1 s) (hy : y.1.ForcesMem (j.innerCarrier m).1 s)
    (le : x.1.ForcesSubset y.1 s) (h : A.HoldsAt j m a x s) : A.HoldsAt j m a y s := by
  exact j.inner_rule m hw ord (fun _ : Unit => A) (fun _ => false) A
    (fun _ _ _ lt hh => forces_mono _ _ _ _ lt (hh ())) a s valid x y hx hy le (fun _ => h)

theorem GenericName.common_finite [Finite ι] (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (G : I → InnerAssertion ι) {a : ι → j.T} {s : Q}
    (valid : ∀ i, j.InnerName (j.innerCarrier m) (a i) s)
    (L : Finset I) (h : ∀ i ∈ L, (G i).Local j m H a s) (p : Q) (hp : p ≤ s) :
    ∃ t ≤ p, ∃ x : j.T, x.1.ForcesMem H t ∧ ∀ i ∈ L, (G i).HoldsAt j m a x t := by
  classical
  induction L using Finset.induction_on generalizing p with
  | empty =>
    obtain ⟨z,hz⟩ := g.inhabited
    obtain ⟨Z,he⟩ := j.local_member le_top (j.innerCarrier m).2 (g.subset z ⊤ le_rfl hz)
    exact ⟨p,le_rfl,Z,Name.forcesMem_mono le_top (Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl _ _) hz),by simp⟩
  | @insert i L _ ih =>
    obtain ⟨t,ht,x,hx,hL⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) p hp
    obtain ⟨u,hu,y,hy,hi⟩ := h i (Finset.mem_insert_self ..) t (ht.trans hp)
    obtain ⟨v,hv,z,hz,xz,yz⟩ := g.common (Name.forcesMem_mono hu hx) hy
    have hvt := hv.trans hu
    have val (i) := forces_mono _ _ _ _ (hvt.trans (ht.trans hp)) (valid i)
    have hzd := g.subset _ v le_top hz
    refine ⟨v,hvt.trans ht,z,hz,?_⟩
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact (G k).antitone hw ord val (g.subset _ v le_top (Name.forcesMem_mono hv hy)) hzd yz
        (forces_mono _ _ _ _ hv hi)
    · exact (G k).antitone hw ord val (g.subset _ v le_top (Name.forcesMem_mono hvt hx)) hzd xz
        (forces_mono _ _ _ _ hvt (hL k hk))

theorem GenericName.local_rule [Finite ι] [Finite I] (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (G : I → InnerAssertion ι) (goal : InnerAssertion ι)
    (source : ∀ (a : ι → internalNames W w) (p : P), (∀ i, (G i).Realized a p) → goal.Realized a p)
    {a : ι → j.T} {s : Q} (valid : ∀ i, j.InnerName (j.innerCarrier m) (a i) s)
    (h : ∀ i, (G i).Local j m H a s) : goal.Local j m H a s := by
  classical
  letI := Fintype.ofFinite I
  intro t ht
  obtain ⟨v,hv,x,hx,all⟩ := g.common_finite hw ord G valid Finset.univ (fun k _ => h k) t ht
  have hd := g.subset x.1 v le_top hx
  exact ⟨v,hv,x,hx,j.inner_rule m hw ord G (fun _ => true) goal (fun a _ p _ hh => source a p hh)
    a v (fun k => forces_mono _ _ _ _ (hv.trans ht) (valid k)) x x hd hd (Name.forcesSubset_refl _ v) (fun i => all i (Finset.mem_univ i))⟩

end
end Forcing.ForcedEmbedding
