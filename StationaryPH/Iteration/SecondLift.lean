import StationaryPH.Iteration.FixedConditions

namespace Threading.Material
open Set FirstOrder Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
open scoped InitialSeg
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

private def ordF {α : Type} (c o : α) : Fml α :=
  allSets fun i z => (isMem z (i o)).iff (Levy.Poset.orderPairF z (i c))

private theorem ordF_iff (W : ZFCMinus M) {α : Type} (ρ : α → M) (c o : α) :
    (ordF c o).Realize ρ ↔ ∀ z : M, z.1 ∈ (ρ o).1 ↔
      ∃ a ∈ (ρ c).1, ∃ b ∈ (ρ c).1, z.1 = ZFSet.pair a b ∧ b ⊆ a := by
  simp only [ordF,realize_allSets,Language.Formula.realize_iff,realize_isMem,Levy.Poset.realize_orderPairF W,
    extend,Sum.elim_inl,Sum.elim_inr]

theorem image_order [OrderBot (K κ)] (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (v : K κ ⊕ TwoEntry (K κ) A ↪ ZFSet.{u}) (hR : ZFSet.range (Approx.code v) ∈ M) (D : Levy.Poset.{u})
    (hc : D.carrier = (j ⟨_,hR⟩).1) :
    (j ⟨_,(Approx.posetIn v W hR).order⟩).1 = orderCode D.code := by
  let ρ : Fin 2 → M := ![⟨_,hR⟩,⟨_,(Approx.posetIn v W hR).order⟩]
  have H := (ordF_iff W ρ 0 1).2 (fun z => by
    change z.1 ∈ orderCode (Approx.code v) ↔ _
    rw [Approx.orderCode_eq]; exact (Approx.poset v).mem_orderCode _)
  have hD := D.posetIn V (hc ▸ (j ⟨_,hR⟩).2)
  apply ext_on (fun _ h => V.transitive (j ⟨_,(Approx.posetIn v W hR).order⟩).2 h) (fun _ h => V.transitive hD.order h)
  intro z
  have t := (ordF_iff V (j ∘ ρ) 0 1).1 ((j.map_formula _ ρ).2 H) z
  exact t.trans (hc ▸ (D.mem_orderCode _).symm)

private theorem j_mem (j : M ↪ₑ[setLanguage] N) (x y : M) (h : x.1 ∈ y.1) : (j x).1 ∈ (j y).1 := by
  let ρ : Fin 2 → M := ![x,y]
  exact (realize_isMem (j ∘ ρ) 0 1).1 ((j.map_formula _ ρ).2 ((realize_isMem ρ 0 1).2 h))

/-- The master extends the image of every condition in G. -/
theorem master_below_image [OrderBot (K κ)] [NoMaxOrder (K κ)] [Countable A]
    (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N) (hu : ℵ₀ < κ)
    (o : Levy.ordinalSet κ ∈ M) (fixed : ∀ x ∈ Levy.ordinalSet κ, Elementary.map j x = x)
    (moved : Levy.ordinalSet κ ∈ (j ⟨_,o⟩).1) (c : A ↪ ZFSet.{u}) (coeff : ∀ a, c a ∈ Levy.ordinalSet κ)
    (d : ZFSet.range c ∈ M) (sub : groupSub c ∈ M)
    (r : ZFSet.range (Approx.code (entryCoding (K := K κ) c)) ∈ M)
    {G : Set (Approx (K κ) A)} (gen : GenericOver M (Approx.code (entryCoding c)) G)
    (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    {J : Type u} [LinearOrder J] [WellFoundedLT J] (e : K κ <i J)
    {T : Set (Thread (genericTwo G high))} (ht : ∀ a, ∃ t ∈ T, a ≤ t.height) (dir : DirectedOn (· ≥ ·) T)
    (rN : subsetCode (Approx.code (entryCoding c)) G ∈ N) (hN : subsetCode (lastCode e.orderIsoIio (entryCoding c)) T ∈ N) :
    let P := Approx.posetIn (entryCoding c) W r
    ∃ (D : Levy.Poset.{u}) (_ : D.carrier = (j ⟨_,r⟩).1) (m : D.Condition) (f : Approx (K κ) A → D.Condition),
      (∀ p, (j ⟨_,P.conditions p⟩).1 = D.code (f p)) ∧
        (j ⟨_,P.conditions ⊤⟩).1 = D.code ⊤ ∧ ∀ p ∈ G, m ≤ f p := by
  intro P
  let v := entryCoding (K := K κ) c
  have vals (a) := fixed _ (coeff a)
  have inω := Levy.omega_mem_ordinalSet hu
  have fix0 := fixed _ ((Levy.ordinalSet_isOrdinal κ).mem_trans ZFSet.omega_zero inω)
  have h0 := (Elementary.map_val j W.empty_mem).symm.trans fix0
  have hω := (Elementary.map_val j W.infinity).symm.trans (fixed _ inω)
  obtain ⟨hcar,hsub⟩ := fixed_group W V j hu fixed c vals d sub
  obtain ⟨a,_,ha,hl⟩ := master_in_image c W V j o d sub r h0 hω
    ((Elementary.map_val _ d).symm.trans hcar) ((Elementary.map_val _ sub).symm.trans hsub)
    moved e high gen.dir ht dir rN hN
  let D : Levy.Poset.{u} := ⟨(j ⟨_,r⟩).1,h0 ▸ j_mem j ⟨_,W.empty_mem⟩ ⟨_,r⟩ (ZFSet.mem_range.2 ⟨⊤,Approx.code_top v⟩)⟩
  let m := D.ofMem _ ha
  let f (p : Approx (K κ) A) := D.ofMem _ (j_mem j ⟨_,P.conditions p⟩ ⟨_,r⟩ (ZFSet.mem_range.2 ⟨p,rfl⟩))
  have hf (p) : (j ⟨_,P.conditions p⟩).1 = D.code (f p) := (D.code_ofMem _ _).symm
  have top : (j ⟨_,P.conditions ⊤⟩).1 = D.code ⊤ := by
    rw [D.code_top,← Elementary.map_val j (P.conditions ⊤),Approx.code_top]; exact fix0
  refine ⟨D,rfl,m,f,hf,top,fun p hp => ?_⟩
  change D.code (f p) ⊆ D.code m
  rw [← hf,D.code_ofMem,← Elementary.map_val j (P.conditions p),fixed_code W V j hu fixed fix0 c vals p (P.conditions p)]
  exact hl p hp

/-- The second lifting square in Lemma 7.4. The target forcing is j(R).
The generic for its cone generates the target filter and preserves the critical point. -/
theorem second_lift [OrderBot (K κ)] [NoMaxOrder (K κ)] [Countable A]
    (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N) (hu : ℵ₀ < κ)
    (o : Levy.ordinalSet κ ∈ M) (fixed : ∀ x ∈ Levy.ordinalSet κ, Elementary.map j x = x)
    (moved : Levy.ordinalSet κ ∈ (j ⟨_,o⟩).1) (c : A ↪ ZFSet.{u}) (coeff : ∀ a, c a ∈ Levy.ordinalSet κ)
    (d : ZFSet.range c ∈ M) (sub : groupSub c ∈ M)
    (r : ZFSet.range (Approx.code (entryCoding (K := K κ) c)) ∈ M)
    {G : Set (Approx (K κ) A)} (gen : GenericOver M (Approx.code (entryCoding c)) G)
    (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    {J : Type u} [LinearOrder J] [WellFoundedLT J] (e : K κ <i J)
    {T : Set (Thread (genericTwo G high))} (ht : ∀ a, ∃ t ∈ T, a ≤ t.height) (dir : DirectedOn (· ≥ ·) T)
    (rN : subsetCode (Approx.code (entryCoding c)) G ∈ N) (hN : subsetCode (lastCode e.orderIsoIio (entryCoding c)) T ∈ N) :
    ∃ (D : Levy.Poset.{u}) (_ : D.carrier = (j ⟨_,r⟩).1) (m : D.Condition),
      ∀ (H : Set (Iic m)), GenericOver N (fun q : Iic m => D.code q.1) H →
        ∃ L : GenericLift j (Approx.code (entryCoding c)) D.code G (Cone.generate m H),
          (∀ x ∈ Levy.ordinalSet κ, Elementary.map L.embedding x = x) ∧
          Levy.ordinalSet κ ∈ Elementary.map L.embedding (Levy.ordinalSet κ) := by
  let v := entryCoding (K := K κ) c
  let P := Approx.posetIn v W r
  obtain ⟨D,hd,m,f,hf,top,hm⟩ := master_below_image W V j hu o fixed moved c coeff d sub r gen high e ht dir rN hN
  let pD := D.posetIn V (hd.symm ▸ (j ⟨_,r⟩).2)
  refine ⟨D,hd,m,fun H h => ?_⟩
  have hH := Cone.generic V pD D.code_injective m h
  have L := Cone.lift W V P pD j (Approx.code_injective v) D.code_injective (hd.symm.trans D.range_code.symm)
    (image_order W V j v r D hd) f hf gen m hm h
  have ext (x : M) : Elementary.map L.embedding x.1 = (j x).1 := by
    have g := ground_subset_extension W (P.conditions ⊤) (gen.top_mem P) x.2
    rw [Elementary.map_val _ g]
    exact L.ground W V (P.conditions ⊤) top (gen.top_mem P) (hH.top_mem pD) x g
  refine ⟨L,?_,?_⟩
  · intro y hy
    have hyM := W.transitive o hy
    exact (ext ⟨y,hyM⟩).trans ((Elementary.map_val _ hyM).symm.trans (fixed y hy))
  · rw [show Elementary.map L.embedding (Levy.ordinalSet κ) = (j ⟨_,o⟩).1 from ext ⟨_,o⟩]
    exact moved

end
end Threading.Material
