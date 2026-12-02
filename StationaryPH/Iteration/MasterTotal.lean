import StationaryPH.Iteration.MasterAtoms
import StationaryPH.Iteration.MasterEntries

namespace Threading.Material
open Set FirstOrder Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q} {α : Type}

open private Threading.Material.totalF Threading.Material.atHeight from StationaryPH.Iteration.Validity

omit [OrderTop Q] in
theorem holds_allIn {T : Set (Name Q)} (b : α) (B : Body α) (ρ : α → T) (q : Q) :
    Holds T (allIn b B) ρ q ↔ ∀ y : T, ∀ r ≤ q, y.1.ForcesMem (ρ b).1 r → Holds T (B Sum.inl (.inr ())) (addArg ρ y) r :=
  holds_allSets _ _ _

theorem holds_allIn_of_checked {T : Set (Name Q)} (b : α) (B : Body α) (ρ : α → T) {q : Q} {S : ZFSet.{u}}
    (h : (ρ b).1.ForcesEq (check S) q)
    (test : ∀ r ≤ q, ∀ x ∈ S, ∀ t : T, t.1.ForcesEq (check x) r → Holds T (B Sum.inl (.inr ())) (addArg ρ t) r) :
    Holds T (allIn b B) ρ q := by
  unfold allIn
  apply (holds_allSets _ _ _).2
  intro t r hr ht
  have hm := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono hr h) ht
  apply forces_of_dense
  intro s hs
  obtain ⟨v,hv,x,hx,he⟩ := Name.dense_check_eq hm s hs
  exact ⟨v,hv,test v (hv.trans (hs.trans hr)) x hx t he⟩

theorem holds_height_imp {T : Set (Name Q)} (b h : α) (B : Fml α) (ρ : α → T) {q : Q} {H : ZFSet.{u}}
    (eqh : (ρ h).1.ForcesEq (check H) q)
    (test : ∀ r ≤ q, ∀ x, AtHeight x H → (ρ b).1.ForcesEq (check x) r → Holds T B ρ r) :
    Holds T ((Threading.Material.atHeight b h).imp B) ρ q := by
  intro r hr hh
  apply forces_of_dense
  intro s hs
  obtain ⟨u,hu,hm | he⟩ := (holds_sup_dense _ _ _ _).1 hh s hs
  · have H' := Name.forcesMem_congr (Name.forcesEq_refl (ρ b).1 _) (Name.forcesEq_mono (hu.trans (hs.trans hr)) eqh) hm
    obtain ⟨v,hv,x,hx,he⟩ := Name.dense_check_eq H' u le_rfl
    exact ⟨v,hv.trans hu,test _ (hv.trans (hu.trans (hs.trans hr))) x (.inl hx) he⟩
  · have huq := hu.trans (hs.trans hr)
    exact ⟨u,hu,test _ huq H (.inr rfl) (Name.forcesEq_trans he (Name.forcesEq_mono huq eqh))⟩

/-- At each fixed pair of vertices the master has exactly one value at each argument. -/
theorem holds_total_of_entries [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (s o h d : α) {H D : ZFSet.{u}} (eh : (ρ h).1.ForcesEq (check H) q) (ed : (ρ d).1.ForcesEq (check D) q)
    (hm : CheckedMembers (ρ s).1)
    (read : ∀ b, AtHeight b H → ∀ a ∈ b, ∀ x ∈ a, ∀ t ≤ q, ∃ u ≤ t, ∃ y ∈ D,
      (check (tag a b x y)).ForcesMem (ρ s).1 u ∧ ∀ v ≤ u, ∀ z ∈ D,
        (check (tag a b x z)).ForcesMem (ρ s).1 v → z = y) :
    Holds j.T (Threading.Material.totalF s o h d) ρ q := by
  unfold Threading.Material.totalF
  apply (holds_allIn _ _ _ _).2
  intro B r hr _
  refine holds_height_imp (H := H) _ _ _ _ ?_ ?_
  · exact Name.forcesEq_mono hr eh
  intro r' hr' b hb eb
  apply holds_allIn_of_checked (.inr ()) _ (addArg ρ B) eb
  intro r₁ hr₁ a ha A ea
  refine holds_allIn_of_checked (S := a) _ _ _ ?_ ?_
  · exact ea
  intro r₂ hr₂ x hx X ex
  apply (holds_exIn _ _ _ _).2
  intro t ht
  have htq := ht.trans (hr₂.trans (hr₁.trans (hr'.trans hr)))
  obtain ⟨u,hu,y,hy,hyv,unique⟩ := read b hb a ha x hx t htq
  have huq := hu.trans htq
  have yd := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm (Name.forcesEq_mono huq ed))
    ((Name.forcesMem_check_iff y D u).2 hy)
  obtain ⟨Y,ey⟩ := extend_local_name j.target p u j.seed (check y)
    (j.transitive _ _ u (huq.trans hq) (Name.forcesMem_mono (huq.trans hq) (ρ d).2) yd)
  refine ⟨u,hu,Y,Name.forcesMem_congr (Name.forcesEq_symm ey) (Name.forcesEq_refl _ _) yd,(holds_inf _ _ _ _).2 ⟨?_,?_⟩⟩
  · refine (holds_ground_at j _ (huq.trans hq) _ _ _ _ _ ?_ ?_ ?_ ?_ ?_).2 hyv
    · exact hm
    · exact Name.forcesEq_mono (hu.trans (ht.trans hr₂)) ea
    · exact Name.forcesEq_mono (hu.trans (ht.trans (hr₂.trans hr₁))) eb
    · exact Name.forcesEq_mono (hu.trans ht) ex
    · exact ey
  · refine holds_allIn_of_checked (S := D) _ _ _ ?_ ?_
    · exact Name.forcesEq_mono huq ed
    intro v hv z hz Z ez w hw H'
    have hwu := hw.trans hv
    have eav := Name.forcesEq_mono (hwu.trans (hu.trans (ht.trans hr₂))) ea
    have ebv := Name.forcesEq_mono (hwu.trans (hu.trans (ht.trans (hr₂.trans hr₁)))) eb
    have exv := Name.forcesEq_mono (hwu.trans (hu.trans ht)) ex
    have ezw := Name.forcesEq_mono hw ez
    have zw : (check (tag a b x z)).ForcesMem (ρ s).1 w := by
      refine (holds_ground_at j (addArg (addArg (addArg (addArg (addArg ρ B) A) X) Y) Z) (hwu.trans (huq.trans hq)) (.inl (.inl (.inl (.inl (.inl s))))) _ _ _ _ ?_ ?_ ?_ ?_ ?_).1 H'
      · exact hm
      · exact eav
      · exact ebv
      · exact exv
      · exact ezw
    obtain rfl := unique w hwu z hz zw
    exact Name.forcesEq_trans ezw (Name.forcesEq_symm (Name.forcesEq_mono hwu ey))

end
end Threading.Material

namespace Threading.Material
open Set FirstOrder Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {W M N : Set ZFSet.{u}} {A : Type u} [AddCommGroup A]
variable [OrderBot κ.ord.toType] [NoMaxOrder κ.ord.toType]
open private Threading.Material.totalF from StationaryPH.Iteration.Validity

theorem master_total (E : Levy.Embedding ν κ M N) (c : A ↪ ZFSet.{u}) {r : Set (Approx κ.ord.toType A)}
    (high : ∀ a, ∃ t ∈ r, a ≤ t.height) (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r)
    (j : ForcedEmbedding W κ (AuxiliaryOrder E high) ⊤) {α : Type} [Finite α] (ρ : α → j.T)
    (s o h d : α) (q : AuxiliaryOrder E high) (hm : (ρ s).1 = masterName E c high dir up)
    (eh : (ρ h).1.ForcesEq (check (Levy.ordinalSet κ)) q) (ed : (ρ d).1.ForcesEq (check (ZFSet.range c)) q) :
    Holds j.T (Threading.Material.totalF s o h d) ρ q := by
  have H : CheckedMembers (ρ s).1 := hm ▸ checkedMembers_unionBelow _
  apply holds_total_of_entries j ρ le_top _ _ _ _ eh ed H
  intro B hB a ha x hx t _
  have read {a x B : ZFSet.{u}} (f : ∃ u ≤ t, ∃ y : A,
      (check (tag a B x (c y))).ForcesMem (masterName E c high dir up) u ∧ ∀ v ≤ u, ∀ z : A,
      (check (tag a B x (c z))).ForcesMem (masterName E c high dir up) v → z = y) :
      ∃ u ≤ t, ∃ y ∈ ZFSet.range c, (check (tag a B x y)).ForcesMem (ρ s).1 u ∧ ∀ v ≤ u, ∀ z ∈ ZFSet.range c,
        (check (tag a B x z)).ForcesMem (ρ s).1 v → z = y := by
    obtain ⟨u,hu,y,hy,H⟩ := f
    rw [hm]; refine ⟨u,hu,c y,ZFSet.mem_range.2 ⟨y,rfl⟩,hy,?_⟩
    intro v hv z hz
    obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hz
    exact fun h' => congrArg c (H v hv b h')
  rcases hB with hB|rfl
  · obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hB
    obtain ⟨a,ha,rfl⟩ := mem_ordinalValue_iff.1 ha
    obtain ⟨x,hx,rfl⟩ := mem_ordinalValue_iff.1 hx
    exact read (oldEntry_unique E c high dir up t a b (ordinalValue_mem.1 ha) ⟨x,ordinalValue_mem.1 hx⟩)
  · obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 ha
    obtain ⟨x,hx,rfl⟩ := mem_ordinalValue_iff.1 hx
    exact read (lastEntry_unique E c high dir up t a ⟨x,ordinalValue_mem.1 hx⟩)

end
end Threading.Material
