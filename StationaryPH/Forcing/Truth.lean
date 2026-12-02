import StationaryPH.Forcing.Extension

namespace Forcing

open Set Extraction.InternalSets
universe u
variable {P : Type u} [Preorder P]

/-- Conditions that give a witness for atomic membership or exclude all witnesses. -/
def Name.memDeciders (a : Name P) : Name P → Set P
  | .mk _ b t => {p | (∃ j, p ≤ t j ∧ a.ForcesEq (b j) p) ∨
    ∀ r ≤ p, ∀ j, r ≤ t j → ¬ a.ForcesEq (b j) r}

theorem Name.memDeciders_dense (a b : Name P) (p : P) : ∃ q ≤ p, q ∈ a.memDeciders b := by
  classical
  cases b with | mk _ b t =>
    by_cases h : ∃ q ≤ p, ∃ j, q ≤ t j ∧ a.ForcesEq (b j) q
    · obtain ⟨q,hq,j,hj,he⟩ := h
      exact ⟨q,hq,Or.inl ⟨j,hj,he⟩⟩
    · exact ⟨p,le_rfl,Or.inr (fun r hr j hj he => h ⟨r,hr,j,hj,he⟩)⟩

/-- Conditions forcing equality or forcing a specified tag to witness unequal values. -/
def Name.eqDeciders : Name P → Name P → Set P
  | .mk ι a s, .mk η b t =>
    {p | (Name.mk ι a s).ForcesEq (.mk η b t) p ∨
      (∃ i, p ≤ s i ∧ ∀ r ≤ p, ∀ j, r ≤ t j → ¬ (a i).ForcesEq (b j) r) ∨
      (∃ j, p ≤ t j ∧ ∀ r ≤ p, ∀ i, r ≤ s i → ¬ (a i).ForcesEq (b j) r)}

theorem Name.eqDeciders_dense (a b : Name P) (p : P) : ∃ q ≤ p, q ∈ a.eqDeciders b := by
  classical
  cases a with | mk ι a s =>
    cases b with | mk η b t =>
      by_cases h : (Name.mk ι a s).ForcesEq (.mk η b t) p
      · exact ⟨p,le_rfl,Or.inl h⟩
      · unfold Name.ForcesEq at h
        rw [not_and_or] at h
        push_neg at h
        rcases h with ⟨i,q,hq,hi,hn⟩ | ⟨j,q,hq,hj,hn⟩
        · exact ⟨q,hq,Or.inr (Or.inl ⟨i,hi,hn⟩)⟩
        · exact ⟨q,hq,Or.inr (Or.inr ⟨j,hj,hn⟩)⟩

/-- The family of names is closed under taking subnames. -/
def HereditaryNames (T : Set (Name P)) : Prop :=
  ∀ (ι : Type u) (a : ι → Name P) (s : ι → P), Name.mk ι a s ∈ T → ∀ i, a i ∈ T

/-- The filter meets the two ground dense sets for each atomic formula on the
given family of names. -/
structure AtomicGeneric (T : Set (Name P)) (G : Set P) : Prop where
  up : IsUpperSet G
  dir : DirectedOn (· ≥ ·) G
  mem : ∀ a ∈ T, ∀ b ∈ T, (G ∩ a.memDeciders b).Nonempty
  eq : ∀ a ∈ T, ∀ b ∈ T, (G ∩ a.eqDeciders b).Nonempty

omit [Preorder P] in
private theorem mem_val_iff {ι : Type u} (a : ι → Name P) (s : ι → P)
    (G : Set P) (z : ZFSet.{u}) :
    z ∈ (Name.mk ι a s).val G ↔ ∃ i, s i ∈ G ∧ (a i).val G = z := by
  simp [Name.val,ZFSet.mem_range]

namespace AtomicGeneric
variable {T : Set (Name P)} {G : Set P} (hG : AtomicGeneric T G)

include hG

private theorem witness {a : Name P} {η : Type u} {b : η → Name P} {t : η → P}
    (ha : a ∈ T) (hb : Name.mk η b t ∈ T) {p : P} (hp : p ∈ G)
    (hf : a.ForcesMem (.mk η b t) p) :
    ∃ q ∈ G, ∃ j, q ≤ t j ∧ a.ForcesEq (b j) q := by
  obtain ⟨q,hq,hh | hh⟩ := hG.mem a ha _ hb
  · exact ⟨q,hq,hh⟩
  · obtain ⟨r,_,hr,hq'⟩ := hG.dir p hp q hq
    obtain ⟨s,hs,j,hst,hf⟩ := hf r hr
    exact (hh s (hs.trans hq') j hst hf).elim

/-- Atomic truth for equality of arbitrary recursive names in the family. -/
theorem eq_iff (hT : HereditaryNames T) {a b : Name P} (ha : a ∈ T) (hb : b ∈ T) :
    a.val G = b.val G ↔ ∃ p ∈ G, a.ForcesEq b p := by
  induction a generalizing b with
  | mk ι a s ih =>
    cases b with | mk η b t =>
      have hsub (i : ι) : a i ∈ T := hT _ _ _ ha i
      have hsub' (j : η) : b j ∈ T := hT _ _ _ hb j
      constructor
      · intro he
        obtain ⟨p,hp,hh | hleft | hright⟩ := hG.eq _ ha _ hb
        · exact ⟨p,hp,hh⟩
        · obtain ⟨i,hi,hn⟩ := hleft
          have hv := (mem_val_iff a s G _).2 ⟨i,hG.up hi hp,rfl⟩
          rw [he] at hv
          obtain ⟨j,hj,hv⟩ := (mem_val_iff b t G _).1 hv
          obtain ⟨q,hq,hf⟩ := (ih i (hsub i) (hsub' j)).1 hv.symm
          obtain ⟨r,hr,hrp,hrq⟩ := hG.dir p hp q hq
          obtain ⟨u,_,hur,huj⟩ := hG.dir r hr (t j) hj
          exact (hn u (hur.trans hrp) j huj (Name.forcesEq_mono (hur.trans hrq) hf)).elim
        · obtain ⟨j,hj,hn⟩ := hright
          have hv := (mem_val_iff b t G _).2 ⟨j,hG.up hj hp,rfl⟩
          rw [← he] at hv
          obtain ⟨i,hi,hv⟩ := (mem_val_iff a s G _).1 hv
          obtain ⟨q,hq,hf⟩ := (ih i (hsub i) (hsub' j)).1 hv
          obtain ⟨r,hr,hrp,hrq⟩ := hG.dir p hp q hq
          obtain ⟨u,_,hur,hui⟩ := hG.dir r hr (s i) hi
          exact (hn u (hur.trans hrp) i hui (Name.forcesEq_mono (hur.trans hrq) hf)).elim
      · rintro ⟨p,hp,he⟩
        apply ZFSet.ext
        intro z
        rw [mem_val_iff,mem_val_iff]
        constructor
        · rintro ⟨i,hi,rfl⟩
          obtain ⟨q,hq,hqp,hqi⟩ := hG.dir p hp (s i) hi
          have hf : (a i).ForcesMem (.mk η b t) q := fun r hr =>
            he.1 i r (hr.trans hqp) (hr.trans hqi)
          obtain ⟨r,hr,j,hj,he'⟩ := hG.witness (hsub i) hb hq hf
          exact ⟨j,hG.up hj hr,((ih i (hsub i) (hsub' j)).2 ⟨r,hr,he'⟩).symm⟩
        · rintro ⟨j,hj,rfl⟩
          obtain ⟨q,hq,hqp,hqj⟩ := hG.dir p hp (t j) hj
          have hf : (b j).ForcesMem (.mk ι a s) q := by
            intro r hr
            obtain ⟨u,hu,i,hi,he'⟩ := he.2 j r (hr.trans hqp) (hr.trans hqj)
            exact ⟨u,hu,i,hi,Name.forcesEq_symm he'⟩
          obtain ⟨r,hr,i,hi,he'⟩ := hG.witness (hsub' j) ha hq hf
          exact ⟨i,hG.up hi hr,(ih i (hsub i) (hsub' j)).2 ⟨r,hr,Name.forcesEq_symm he'⟩⟩

/-- Atomic truth for membership of arbitrary recursive names in the family. -/
theorem mem_iff (hT : HereditaryNames T) {a b : Name P} (ha : a ∈ T) (hb : b ∈ T) :
    a.val G ∈ b.val G ↔ ∃ p ∈ G, a.ForcesMem b p := by
  cases b with | mk η b t =>
    rw [mem_val_iff]
    constructor
    · rintro ⟨j,hj,he⟩
      obtain ⟨p,hp,hf⟩ := (hG.eq_iff hT ha (hT _ _ _ hb j)).1 he.symm
      obtain ⟨r,hr,hrp,hrj⟩ := hG.dir p hp _ hj
      exact ⟨r,hr,fun s hs => ⟨s,le_rfl,j,hs.trans hrj,Name.forcesEq_mono (hs.trans hrp) hf⟩⟩
    · rintro ⟨p,hp,hf⟩
      obtain ⟨r,hr,j,hj,he⟩ := hG.witness ha hb hp hf
      exact ⟨j,hG.up hj hr,((hG.eq_iff hT ha (hT _ _ _ hb j)).2 ⟨r,hr,he⟩).symm⟩

end AtomicGeneric

/-- A filter is generic over the class when it meets every dense set in the class. -/
structure GenericOver (W : Set ZFSet.{u}) (w : P → ZFSet.{u}) (G : Set P) : Prop where
  up : IsUpperSet G
  dir : DirectedOn (· ≥ ·) G
  meets : ∀ D : Set P, subsetCode w D ∈ W → (∀ p, ∃ q ≤ p, q ∈ D) → (G ∩ D).Nonempty

omit [Preorder P] in
/-- Internal names form a hereditary family in a transitive ground class. -/
theorem hereditaryNames_of_transitive (W : Set ZFSet.{u}) (w : P → ZFSet.{u})
    (hW : ∀ {x y}, y ∈ W → x ∈ y → x ∈ W) : HereditaryNames {a : Name P | a.code w ∈ W} := by
  intro ι a s h i
  have hi : ZFSet.pair ((a i).code w) (w (s i)) ∈ (Name.mk ι a s).code w :=
    ZFSet.mem_range.2 ⟨i,rfl⟩
  have h₁ := hW h hi
  have h₂ := hW h₁ (ZFSet.mem_pair.2 (Or.inl rfl) :
    ({(a i).code w} : ZFSet) ∈ ZFSet.pair ((a i).code w) (w (s i)))
  exact hW h₂ (ZFSet.mem_singleton.2 rfl)

/-- Ground-model definability of the atomic forcing relation makes every generic
filter meet the atomic deciding sets. -/
theorem GenericOver.atomicGeneric {W : Set ZFSet.{u}} {w : P → ZFSet.{u}} {G : Set P}
    (hG : GenericOver W w G) {T : Set (Name P)}
    (hM : ∀ a ∈ T, ∀ b ∈ T, subsetCode w (a.memDeciders b) ∈ W)
    (hE : ∀ a ∈ T, ∀ b ∈ T, subsetCode w (a.eqDeciders b) ∈ W) : AtomicGeneric T G :=
  ⟨hG.up,hG.dir,fun a ha b hb => hG.meets _ (hM a ha b hb) (a.memDeciders_dense b),
    fun a ha b hb => hG.meets _ (hE a ha b hb) (a.eqDeciders_dense b)⟩

/-- The fragment of the definability lemma for atomic forcing used by the truth lemma. -/
structure AtomicDefinability (W : Set ZFSet.{u}) (w : P → ZFSet.{u}) : Prop where
  mem : ∀ a : Name P, a.code w ∈ W → ∀ b : Name P, b.code w ∈ W → subsetCode w (a.memDeciders b) ∈ W
  eq : ∀ a : Name P, a.code w ∈ W → ∀ b : Name P, b.code w ∈ W → subsetCode w (a.eqDeciders b) ∈ W

theorem GenericOver.atomic_mem_iff {W : Set ZFSet.{u}} {w : P → ZFSet.{u}} {G : Set P}
    (hG : GenericOver W w G) (hW : SetOperations W) (hd : AtomicDefinability W w)
    {a b : Name P} (ha : a.code w ∈ W) (hb : b.code w ∈ W) :
    a.val G ∈ b.val G ↔ ∃ p ∈ G, a.ForcesMem b p := by
  let T := {a : Name P | a.code w ∈ W}
  have h := hG.atomicGeneric (T := T) hd.mem hd.eq
  exact h.mem_iff (hereditaryNames_of_transitive W w hW.transitive) ha hb

/-- Lemma 5.2, with model closure under the atomic deciding sets and the
canonical small names of Lemma 3.1(1) as explicit hypotheses. -/
theorem same_subsets_generic_extensions [OrderTop P] {M N : Set ZFSet.{u}} {v : K → ZFSet.{u}}
    (hM : SeparationReplacement M) (hN : SeparationReplacement N)
    (hcM : CollapseClosed M v) (hcN : CollapseClosed N v)
    (hv : Function.Injective v) (e : K × K ≃ K) (heM : graph (prodCode v v) (v ∘ e) ∈ M)
    (heN : graph (prodCode v v) (v ∘ e) ∈ N) (hs : SameSubsets v M N)
    (w : P → ZFSet.{u}) (G : Set P) (ht : ⊤ ∈ G)
    (hGM : GenericOver M w G) (hGN : GenericOver N w G)
    (hDM : AtomicDefinability M w) (hDN : AtomicDefinability N w)
    (hcheck : ∀ W ∈ ({M,N} : Set (Set ZFSet.{u})), ∀ x, (check (v x)).code w ∈ W)
    (hsmall : ∀ W ∈ ({M,N} : Set (Set ZFSet.{u})), ∀ τ : Name P, τ.code w ∈ W →
      Hereditary W v (((niceRestriction τ v).toName v).code w)) :
    SameSubsets v (extension M w G) (extension N w G) := by
  apply same_subsets_extension hM hN hcM hcN hv e heM heN hs w G ht hsmall
  intro W hW τ hτ x
  rcases hW with rfl | hW
  · simpa only [val_check ht] using hGM.atomic_mem_iff hM.toSetOperations hDM (hcheck _ (Or.inl rfl) x) hτ
  · obtain rfl := mem_singleton_iff.1 hW
    simpa only [val_check ht] using hGN.atomic_mem_iff hN.toSetOperations hDN (hcheck _ (Or.inr rfl) x) hτ

end Forcing
