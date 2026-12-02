import StationaryPH.Iteration.MasterTotal

namespace Threading.Material
open Set FirstOrder Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q} {α : Type}
open private Threading.Material.equationF Threading.Material.coherentF from StationaryPH.Iteration.Validity

theorem holds_equation_of_values [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (s a b g x d sub : α) {A B G X D S : ZFSet.{u}} (hm : CheckedMembers (ρ s).1)
    (ea : (ρ a).1.ForcesEq (check A) q) (eb : (ρ b).1.ForcesEq (check B) q)
    (eg : (ρ g).1.ForcesEq (check G) q) (ex : (ρ x).1.ForcesEq (check X) q)
    (ed : (ρ d).1.ForcesEq (check D) q) (es : (ρ sub).1.ForcesEq (check S) q)
    (H : ∀ t ≤ q, ∀ y ∈ D, ∀ z ∈ D, ∀ k ∈ D, (check (tag A B X y)).ForcesMem (ρ s).1 t →
      (check (tag B G X z)).ForcesMem (ρ s).1 t → (check (tag A G X k)).ForcesMem (ρ s).1 t →
        ZFSet.pair (ZFSet.pair k y) z ∈ S) :
    Holds j.T (Threading.Material.equationF s a b g x d sub) ρ q := by
  unfold Threading.Material.equationF
  apply holds_allIn_of_checked _ _ _ ed
  intro t ht y hy Y ey
  refine holds_allIn_of_checked (S := D) _ _ _ ?_ ?_
  · exact Name.forcesEq_mono ht ed
  intro u hu z hz Z ez
  refine holds_allIn_of_checked (S := D) _ _ _ ?_ ?_
  · exact Name.forcesEq_mono (hu.trans ht) ed
  intro v hv k hk K ek w hw H'
  let η := addArg (addArg (addArg ρ Y) Z) K
  let j₃ (i : α) : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit := .inl (.inl (.inl i))
  have wq := hw.trans (hv.trans (hu.trans ht))
  have wp := wq.trans hq
  have w₁ := (holds_inf _ _ _ _).1 H'
  have w₂ := (holds_inf _ _ _ _).1 w₁.1
  have E₁ := (holds_ground_at j η wp (j₃ s) (j₃ a) (j₃ b) (j₃ x) (.inl (.inl (.inr ()))) hm
    (Name.forcesEq_mono wq ea) (Name.forcesEq_mono wq eb) (Name.forcesEq_mono wq ex)
    (Name.forcesEq_mono (hw.trans (hv.trans hu)) ey)).1 w₂.1
  have E₂ := (holds_ground_at j η wp (j₃ s) (j₃ b) (j₃ g) (j₃ x) (.inl (.inr ())) hm
    (Name.forcesEq_mono wq eb) (Name.forcesEq_mono wq eg) (Name.forcesEq_mono wq ex)
    (Name.forcesEq_mono (hw.trans hv) ez)).1 w₂.2
  have E₃ := (holds_ground_at j η wp (j₃ s) (j₃ a) (j₃ g) (j₃ x) (.inr ()) hm
    (Name.forcesEq_mono wq ea) (Name.forcesEq_mono wq eg) (Name.forcesEq_mono wq ex) (Name.forcesEq_mono hw ek)).1 w₁.2
  exact (holds_ground_sub j η wp (j₃ sub) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())
    (Name.forcesEq_mono wq es) (Name.forcesEq_mono (hw.trans (hv.trans hu)) ey)
    (Name.forcesEq_mono (hw.trans hv) ez) (Name.forcesEq_mono hw ek)).2 (H w wq y hy z hz k hk E₁ E₂ E₃)

theorem holds_finite_image [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (ω b : α) (v : W) (hv : v.1.toSet.Finite)
    (eo : (j.image ⟨_,j.source.infinity⟩).1.ForcesEq (ρ ω).1 q) (ev : (j.image v).1.ForcesEq (ρ b).1 q) :
    Holds j.T (finiteSetF ω b) ρ q := by
  let φ := finiteSetF (0 : Fin 2) 1
  let f : Fin 2 → α := ![ω,b]
  let v₀ : Fin 2 → W := ![⟨_,j.source.infinity⟩,v]
  have hh : ∀ t : α → W, (finiteSetF ω b).Realize t ↔ (φ.relabel f).Realize t := by
    intro t
    simp only [φ,f,Language.Formula.realize_relabel,finiteSetF,realize_exIn j.source.transitive,realize_exSets,
      realize_allIn j.source.transitive,realize_isValue j.source.transitive,extend,Sum.elim_inl,Sum.elim_inr]
    rfl
  apply (j.formula_iff _ _ hh ρ hq).2
  apply (holds_relabel φ f ρ q).2
  have H := j.elementary φ v₀ ((realize_finiteSetF j.source _ _ _ rfl).2 hv)
  have e (i : Fin 2) : ((j.image ∘ v₀) i).1.ForcesEq ((ρ ∘ f) i).1 q := by
    fin_cases i
    · exact eo
    · exact ev
  exact (forces_congr φ _ _ Fin.elim0 Fin.elim0 _ e (fun i => i.elim0)).1 (forces_mono _ _ _ _ hq H)

theorem holds_coherent_of_entries [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (s o h d sub ω : α) {H D S : ZFSet.{u}} (eh : (ρ h).1.ForcesEq (check H) q)
    (ed : (ρ d).1.ForcesEq (check D) q) (es : (ρ sub).1.ForcesEq (check S) q)
    (eω : (j.image ⟨_,j.source.infinity⟩).1.ForcesEq (ρ ω).1 q) (hm : CheckedMembers (ρ s).1)
    (read : ∀ g, AtHeight g H → ∀ b ∈ g, ∀ a ∈ b, ∀ t ≤ q, ∃ u ≤ t, ∃ v : W, v.1.toSet.Finite ∧
      (j.image v).1.ForcesEq (check v.1) u ∧ ∀ w ≤ u, ∀ x ∈ a, x ∉ v.1 → ∀ y ∈ D, ∀ z ∈ D, ∀ k ∈ D,
      (check (tag a b x y)).ForcesMem (ρ s).1 w → (check (tag b g x z)).ForcesMem (ρ s).1 w →
      (check (tag a g x k)).ForcesMem (ρ s).1 w → ZFSet.pair (ZFSet.pair k y) z ∈ S) :
    Holds j.T (Threading.Material.coherentF s o h d sub ω) ρ q := by
  unfold Threading.Material.coherentF
  apply (holds_allIn _ _ _ _).2
  intro G r hr _
  refine holds_height_imp (H := H) _ _ _ _ ?_ ?_
  · exact Name.forcesEq_mono hr eh
  intro r' hr' g hg eg
  apply holds_allIn_of_checked (.inr ()) _ (addArg ρ G) eg
  intro r₁ hr₁ b hb B eb
  refine holds_allIn_of_checked (S := b) _ _ _ ?_ ?_
  · exact eb
  intro r₂ hr₂ a ha A ea
  apply (holds_exSets _ _ _).2
  intro t ht
  have htq := ht.trans (hr₂.trans (hr₁.trans (hr'.trans hr)))
  obtain ⟨u,hu,v,fin,ev,law⟩ := read g hg b hb a ha t htq
  have huq := hu.trans htq
  refine ⟨u,hu,j.image v,(holds_inf _ _ _ _).2 ⟨?_,?_⟩⟩
  · refine holds_finite_image j _ (huq.trans hq) _ _ v fin ?_ ?_
    · exact Name.forcesEq_mono huq eω
    · exact Name.forcesEq_refl _ _
  · refine holds_allIn_of_checked (S := a) _ _ _ ?_ ?_
    · exact Name.forcesEq_mono (hu.trans ht) ea
    intro t' ht' x hx X ex w hw neg
    have hwu := hw.trans ht'
    have hwq := hwu.trans huq
    have no : x ∉ v.1 := fun h => neg w le_rfl (Name.forcesMem_congr
      (Name.forcesEq_symm (Name.forcesEq_mono hw ex)) (Name.forcesEq_symm (Name.forcesEq_mono hwu ev))
      ((Name.forcesMem_check_iff _ _ w).2 h))
    refine holds_equation_of_values (A := a) (B := b) (G := g) (X := x) (D := D) (S := S) j _ (hwq.trans hq) _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hm
    · exact Name.forcesEq_mono (hwu.trans (hu.trans ht)) ea
    · exact Name.forcesEq_mono (hwu.trans (hu.trans (ht.trans hr₂))) eb
    · exact Name.forcesEq_mono (hwu.trans (hu.trans (ht.trans (hr₂.trans hr₁)))) eg
    · exact Name.forcesEq_mono hw ex
    · exact Name.forcesEq_mono hwq ed
    · exact Name.forcesEq_mono hwq es
    · exact fun k hk => law k (hk.trans hwu) x hx no

end
end Threading.Material

namespace Threading.Material
open Set FirstOrder Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N W : Set ZFSet.{u}} {A : Type u} [AddCommGroup A]
variable [OrderBot κ.ord.toType] [NoMaxOrder κ.ord.toType]
open private Threading.Material.coherentF from StationaryPH.Iteration.Validity

omit [OrderBot κ.ord.toType] [NoMaxOrder κ.ord.toType] in
private theorem finite_support {P : Type u} [Preorder P] [OrderTop P] {p : P} (j : ForcedEmbedding W κ P p)
    (hu : ℵ₀ < κ) (a : κ.ord.toType) (bad : Finset (Iio a)) :
    ∃ v : W, v.1.toSet.Finite ∧ (j.image v).1.ForcesEq (check v.1) p ∧ ∀ x : Iio a, x ∈ bad → ordinalValue x.1 ∈ v.1 := by
  let f (x : bad) := ordinalValue x.1.1
  let d : W := ⟨ZFSet.range f,j.source.finiteRange_mem f (fun i => (j.ord i.1.1).2)⟩
  have hfin : d.1.toSet.Finite := (finite_range f).subset (fun _ hx => ZFSet.mem_range.1 hx)
  have e : (j.image d).1.ForcesEq (check d.1) p := by
    refine j.fixed_small d ((card_range_le f).trans_lt ((mk_le_aleph0 (α := bad)).trans_lt hu)) ?_
    intro z hz
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hz
    exact j.fixed_of_mem_ordinal (ZFSet.mem_range.2 ⟨i.1.1,hi⟩)
  exact ⟨d,hfin,e,fun x hx => ZFSet.mem_range.2 ⟨⟨x,hx⟩,rfl⟩⟩

theorem master_coherent (E : Levy.Embedding ν κ M N) (hu : ℵ₀ < κ) (c : A ↪ ZFSet.{u}) {r : Set (Approx κ.ord.toType A)}
    (high : ∀ a, ∃ t ∈ r, a ≤ t.height) (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r)
    (j : ForcedEmbedding W κ (AuxiliaryOrder E high) ⊤) {α : Type} [Finite α] (ρ : α → j.T)
    (s o h d sub ω : α) (q : AuxiliaryOrder E high) (hm : (ρ s).1 = masterName E c high dir up)
    (eh : (ρ h).1.ForcesEq (check (Levy.ordinalSet κ)) q) (ed : (ρ d).1.ForcesEq (check (ZFSet.range c)) q)
    (es : (ρ sub).1.ForcesEq (check (groupSub c)) q) (eω : (j.image ⟨_,j.source.infinity⟩).1.ForcesEq (ρ ω).1 q) :
    Holds j.T (Threading.Material.coherentF s o h d sub ω) ρ q := by
  have H : CheckedMembers (ρ s).1 := hm ▸ checkedMembers_unionBelow _
  apply holds_coherent_of_entries j ρ le_top _ _ _ _ _ _ eh ed es eω H
  intro g hg b hb a ha t _
  have calcSupport (a b : κ.ord.toType) (g : ZFSet.{u})
      (law : ∃ u ≤ t, ∃ bad : Finset (Iio a), ∀ w ≤ u, ∀ x : Iio a, x ∉ bad → ∀ y z k : A,
        (check (oldEntry c a b x.1 y)).ForcesMem (masterName E c high dir up) w →
        (check (tag (ordinalValue b) g (ordinalValue x.1) (c z))).ForcesMem (masterName E c high dir up) w →
        (check (tag (ordinalValue a) g (ordinalValue x.1) (c k))).ForcesMem (masterName E c high dir up) w → k-y=z) :
      ∃ u ≤ t, ∃ v : W, v.1.toSet.Finite ∧ (j.image v).1.ForcesEq (check v.1) u ∧
        ∀ w ≤ u, ∀ x ∈ ordinalValue a, x ∉ v.1 → ∀ y ∈ ZFSet.range c, ∀ z ∈ ZFSet.range c, ∀ k ∈ ZFSet.range c,
        (check (tag (ordinalValue a) (ordinalValue b) x y)).ForcesMem (ρ s).1 w →
        (check (tag (ordinalValue b) g x z)).ForcesMem (ρ s).1 w →
        (check (tag (ordinalValue a) g x k)).ForcesMem (ρ s).1 w → ZFSet.pair (ZFSet.pair k y) z ∈ groupSub c := by
    obtain ⟨u,hut,bad,law⟩ := law
    obtain ⟨v,fin,eqv,hbad⟩ := finite_support j hu a bad
    refine ⟨u,hut,v,fin,Name.forcesEq_mono le_top eqv,?_⟩
    intro w hw x hx hgood y hy z hz k hk
    obtain ⟨i,hi,rfl⟩ := mem_ordinalValue_iff.1 hx
    obtain ⟨y,rfl⟩ := ZFSet.mem_range.1 hy
    obtain ⟨z,rfl⟩ := ZFSet.mem_range.1 hz
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.1 hk
    rw [hm]; intro h₁ h₂ h₃
    let x' : Iio a := ⟨i,hi⟩
    have eq := law w hw x' (fun h => hgood (hbad _ h)) y z k h₁ h₂ h₃
    exact ZFSet.mem_range.2 ⟨(k,y),congrArg (ZFSet.pair (ZFSet.pair (c k) (c y))) (congrArg c eq)⟩
  rcases hg with hg|rfl
  · obtain ⟨g,rfl⟩ := ZFSet.mem_range.1 hg
    obtain ⟨b,hbg,rfl⟩ := mem_ordinalValue_iff.1 hb
    obtain ⟨a,hab,rfl⟩ := mem_ordinalValue_iff.1 ha
    exact calcSupport a b _ (old_triangle E c high dir up t a b g hab hbg)
  · obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hb
    obtain ⟨a,hab,rfl⟩ := mem_ordinalValue_iff.1 ha
    exact calcSupport a b _ (last_triangle E c high dir up t a b hab)

end
end Threading.Material
