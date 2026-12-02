import StationaryPH.Forcing.InnerCollapse
import StationaryPH.Forcing.InnerImp

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {w : P → ZFSet.{u}}
variable {j : ForcedEmbedding W κ Q ⊤} {m : PosetIn W w} {H : Name Q} {α : Type}

private def binAt (φ : Fml (Fin 2)) (d o a b p : α) := forcingAt φ ![a,b] Fin.elim0 d o p

private theorem realize_binAt (hw : Function.Injective w) (W₀ : ZFCMinus W)
    (φ : Fml (Fin 2)) (ρ : α → W) (d o a b t : α) (m : PosetIn W w)
    (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (A B : internalNames W w) (p : P) (ha : (ρ a).1 = A.1.code w) (hb : (ρ b).1 = B.1.code w)
    (hp : (ρ t).1 = w p) : (binAt φ d o a b t).Realize ρ ↔ Holds (internalNames W w) φ ![A,B] p := by
  exact realize_forcingAt m hw W₀ φ _ _ d o t ρ hd ho ![A,B] Fin.elim0 p (fun i => by fin_cases i; exacts [ha,hb]) (fun i => i.elim0) hp

private theorem holds_binAt (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w)
    (φ : Fml (Fin 2)) (ρ : α → j.T) (d o a b t : α) (hd : ρ d = j.innerCarrier m) (ho : ρ o = j.innerOrder m) (s : Q) :
    Holds j.T (binAt φ d o a b t) ρ s ↔ j.innerForces m φ ![ρ a,ρ b] Fin.elim0 (ρ t) s := by
  have e : ρ ∘ ![a,b] = ![ρ a,ρ b] := by funext i; fin_cases i <;> rfl
  have e' : ρ ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 := by funext i; exact i.elim0
  simpa only [binAt,e,e'] using holds_forcingAt j m φ ![a,b] Fin.elim0 d o t ρ hd ho s

private def matchF (d o a b p : α) := exTag b fun i x l =>
  isMem l (i d) ⊓ (isSubset l (i p) ⊓ binAt (isEq 0 1) (i d) (i o) (i a) x (i p))

private theorem realize_matchF (hw : Function.Injective w) (rev : ∀ p q, w q ⊆ w p ↔ p ≤ q) (W₀ : ZFCMinus W)
    (ρ : α → W) (d o a b t : α) (m : PosetIn W w)
    (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (A B : internalNames W w) (p : P) (ha : (ρ a).1 = A.1.code w) (hb : (ρ b).1 = B.1.code w)
    (hp : (ρ t).1 = w p) :
    (matchF d o a b t).Realize ρ ↔ ∃ i : B.1.index, p ≤ B.1.condition i ∧ A.1.ForcesEq (B.1.child i) p := by
  rw [matchF,realize_exTag W₀ m ρ b B.1 hb]
  apply exists_congr; intro i
  let z : internalNames W w := ⟨B.1.child i,(coordinates_mem W₀.transitive B.2 (B.1.pair_mem_code w i)).1⟩
  let η := extend (extend ρ (⟨z.1.code w,z.2⟩ : W)) (⟨w (B.1.condition i),m.conditions _⟩ : W)
  let k : α → TagVars α := Sum.inl ∘ Sum.inl
  let x : TagVars α := .inl (.inr ())
  let l : TagVars α := .inr ()
  change (isMem l (k d) ⊓ (isSubset l (k t) ⊓ binAt (isEq 0 1) (k d) (k o) (k a) x (k t))).Realize η ↔ _
  rw [Language.Formula.realize_inf,Language.Formula.realize_inf,realize_binAt hw W₀ _ η (k d) (k o) (k a) x (k t) m hd ho A z p ha rfl hp,
    realize_isSubset W₀.transitive,realize_isMem]
  have mem : (η l).1 ∈ (η (k d)).1 := hd ▸ ZFSet.mem_range.2 ⟨_,rfl⟩
  rw [and_iff_right mem]
  apply and_congr_left; intro _
  change w (B.1.condition i) ⊆ (ρ t).1 ↔ _
  rw [hp,rev]

private theorem holds_matchF [Finite α] (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w)
    (ρ : α → j.T) (d o a b p : α) (hd : ρ d = j.innerCarrier m) (ho : ρ o = j.innerOrder m)
    (q : Q) (h : Holds j.T (matchF d o a b p) ρ q) : ∃ t ≤ q, ∃ x l : j.T,
      (x.1.orderedPair l.1).ForcesMem (ρ b).1 t ∧ l.1.ForcesMem (j.innerCarrier m).1 t ∧
      l.1.ForcesSubset (ρ p).1 t ∧ j.innerForces m (isEq (0 : Fin 2) 1) ![ρ a,x] Fin.elim0 (ρ p) t := by
  obtain ⟨r,hr,x,hr'⟩ := (holds_exSets _ ρ q).1 h q le_rfl
  obtain ⟨t,ht,l,hL⟩ := (holds_exSets _ (addArg ρ x) r).1 hr' r le_rfl
  let η := addArg (addArg ρ x) l
  let k : α → TagVars α := Sum.inl ∘ Sum.inl
  let i : TagVars α := .inl (.inr ())
  let e : TagVars α := .inr ()
  obtain ⟨tag,A⟩ := (holds_inf _ _ η t).1 hL
  obtain ⟨c,B⟩ := (holds_inf _ _ η t).1 A
  obtain ⟨sub,eq⟩ := (holds_inf _ _ η t).1 B
  refine ⟨t,ht.trans hr,x,l,(j.holds_edge η le_top (k b) i e).1 tag,?_,(j.holds_subset η le_top e (k p)).1 sub,?_⟩
  · change l.1.ForcesMem (ρ d).1 t at c
    exact hd ▸ c
  · exact (holds_binAt j m _ η (k d) (k o) (k a) i (k p) hd ho t).1 eq

private theorem valid_two {a b : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q) :
    ∀ i : Fin 2, j.Valid m (![a,b] i) q := by intro i; fin_cases i; exacts [va,vb]

theorem GenericName.matching_of_mem (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) {a b : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q)
    (h : j.LMem m H a b q) (s : Q) (hs : s ≤ q) : ∃ t ≤ s, ∃ x l : j.T, j.active H x l b t ∧ j.LEq m H a x t := by
  let V := Unit ⊕ (Fin 2 ⊕ Fin 2)
  let d : V := .inr (.inl 0)
  let o : V := .inr (.inl 1)
  let A : V := .inr (.inr 0)
  let B : V := .inr (.inr 1)
  let c : V := .inl ()
  let φ := isMem (0 : Fin 2) 1
  let F := binAt φ.not d o A B c ⊔ matchF d o A B c
  have ground (f : Fin 2 → internalNames W w) (p : P) : ∃ t ≤ p, F.Realize (Sum.elim (fun _ => (⟨w t,m.conditions t⟩ : W)) (denseSource m f)) := by
    by_cases e : ∃ r ≤ p, (f 0).1.ForcesMem (f 1).1 r
    · obtain ⟨r,hr,e⟩ := e
      obtain ⟨t,ht,i,hi,ei⟩ := Name.forcesMem_iff.1 e r le_rfl
      let ρ := Sum.elim (fun _ : Unit => (⟨w t,m.conditions t⟩ : W)) (denseSource m f)
      exact ⟨t,ht.trans hr,Language.Formula.realize_sup.2 (.inr ((realize_matchF hw ord j.source ρ d o A B c m rfl rfl (f 0) (f 1) t rfl rfl rfl).2 ⟨i,hi,ei⟩))⟩
    · let ρ := Sum.elim (fun _ : Unit => (⟨w p,m.conditions p⟩ : W)) (denseSource m f)
      exact ⟨p,le_rfl,Language.Formula.realize_sup.2 (.inl ((realize_binAt hw j.source φ.not ρ d o A B c m rfl rfl (f 0) (f 1) p rfl rfl rfl).2 (fun r hr er => e ⟨r,hr,er⟩)))⟩
  let f : Fin 2 → j.T := ![a,b]
  obtain ⟨r,hr,y,hy,hF⟩ := g.meets_of_dense ord F ground f q (valid_two va vb) s hs
  let ρ := Sum.elim (fun _ : Unit => y) (j.denseTarget m f)
  obtain ⟨u,hu,n | pos⟩ := (holds_sup_dense _ _ ρ r).1 hF r le_rfl
  · have un := (holds_binAt j m φ.not ρ d o A B c rfl rfl u).1 n
    have hn : j.locallyInner m H φ.not f Fin.elim0 u := fun v hv =>
      ⟨v,le_rfl,y,Name.forcesMem_mono (hv.trans hu) hy,forces_mono _ _ _ _ hv un⟩
    have uq := hu.trans (hr.trans hs)
    apply (local_contradiction g hw ord φ f Fin.elim0 u _ (locallyInner_mono _ uq h) hn).elim
    rintro (i|i)
    · exact forces_mono _ _ _ _ uq (valid_two va vb i)
    · exact i.elim0
  · obtain ⟨t,ht,x,l,tag,hl,sub,eq⟩ := holds_matchF j m ρ d o A B c rfl rfl u pos
    have yt := Name.forcesMem_mono (ht.trans hu) hy
    exact ⟨t,ht.trans (hu.trans hr),x,l,⟨tag,g.up yt hl sub⟩,fun v hv => ⟨v,le_rfl,y,Name.forcesMem_mono hv yt,forces_mono _ _ _ _ hv eq⟩⟩

theorem GenericName.mem_of_active (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    {x b l : j.T} {s : Q} (vx : j.Valid m x s) (vb : j.Valid m b s) (act : j.active H x l b s) : j.LMem m H x b s := by
  let V := TransferVars (Fin 2) Unit
  let d : V := .inl 0
  let o : V := .inl 1
  let a : V := .inr (.inl 0)
  let B : V := .inr (.inl 1)
  let t : V := .inr (.inr ())
  let φ := isMem (0 : Fin 2) 1
  let F := (isMem t d).imp ((hasEdge B a t).imp (binAt φ d o a B t))
  have source (f : Fin 2 → internalNames W w) (v : Unit → W) : F.Realize (sourceArgs m f v) := by
    let ρ := sourceArgs m f v
    intro mem edge
    obtain ⟨p,hp⟩ := ZFSet.mem_range.1 ((realize_isMem ρ t d).1 mem)
    have htag := (realize_hasEdge j.source.transitive ρ B a t).1 edge
    obtain ⟨i,hi,hl⟩ := Name.exists_tag_of_pair_mem_code w (f 1).1 htag
    apply (realize_binAt hw j.source φ ρ d o a B t m rfl rfl (f 0) (f 1) p rfl rfl hp.symm).2
    apply Name.forcesMem_iff.2
    intro r hr
    exact ⟨r,le_rfl,i,hr.trans_eq (hw (hp.trans hl.symm)),Name.forcesEq_of_code_eq hw _ _ hi.symm r⟩
  let f : Fin 2 → j.T := ![x,b]
  let v : Unit → j.T := fun _ => l
  let ρ := j.targetArgs m f v
  have edge := (j.holds_edge ρ le_top B a t).2 act.1
  have L := (j.transfer_names m F source f v s (valid_two vx vb)) s le_rfl (g.subset l.1 s le_top act.2) s le_rfl edge
  have h := (holds_binAt j m φ ρ d o a B t rfl rfl s).1 L
  exact fun r hr => ⟨r,le_rfl,l,Name.forcesMem_mono hr act.2,forces_mono _ _ _ _ hr h⟩

theorem GenericName.mem_of_match (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) {a b x l : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q)
    (act : j.active H x l b q) (eq : j.LEq m H a x q) : j.LMem m H a b q := by
  have vx := j.inner_subname m b x l le_top vb act.1
  have mem := g.mem_of_active hw vx vb act
  let f : Fin 3 → j.T := ![a,x,b]
  let E : InnerAssertion (Fin 3) := ⟨Fin 2,0,isEq 0 1,![0,1],Fin.elim0⟩
  let M : InnerAssertion (Fin 3) := ⟨Fin 2,0,isMem 0 1,![1,2],Fin.elim0⟩
  let R : InnerAssertion (Fin 3) := ⟨Fin 2,0,isMem 0 1,![0,2],Fin.elim0⟩
  have he : f ∘ E.free = ![a,x] := by funext i; fin_cases i <;> rfl
  have hm : f ∘ M.free = ![x,b] := by funext i; fin_cases i <;> rfl
  have hr : f ∘ R.free = ![a,b] := by funext i; fin_cases i <;> rfl
  have h0 : f ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 := by funext i; exact i.elim0
  have e0 : f ∘ E.bound = Fin.elim0 := h0
  have m0 : f ∘ M.bound = Fin.elim0 := h0
  have r0 : f ∘ R.bound = Fin.elim0 := h0
  have L := g.rule_two hw ord E M R (fun _ p he hm => Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl _ p) hm)
    (a := f) (s := q) (fun i => by fin_cases i; exacts [va,vx,vb])
  simpa only [InnerAssertion.Local,hr,r0] using L (by simpa only [InnerAssertion.Local,he,e0] using eq) (by simpa only [InnerAssertion.Local,hm,m0] using mem)

theorem GenericName.local_membership (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) {a b : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q) :
    j.LMem m H a b q ↔ ∀ t ≤ q, ∃ u ≤ t, ∃ x l : j.T, j.active H x l b u ∧ j.LEq m H a x u := by
  refine ⟨g.matching_of_mem hw ord va vb,fun h => j.locallyInner_of_dense m H ?_⟩
  intro t ht
  obtain ⟨u,hu,x,l,act,eq⟩ := h t ht
  exact ⟨u,hu,g.mem_of_match hw ord (Valid.mono j m (hu.trans ht) va) (Valid.mono j m (hu.trans ht) vb) act eq⟩

end
end Forcing.ForcedEmbedding
