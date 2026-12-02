import StationaryPH.Forcing.MasterEmbedding

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
variable {P S : Type u} [Preorder P] [Preorder S] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}

/-- A name for an M-generic filter. The relation records conditions witnessing membership. -/
structure GenericFilterName (M : Set ZFSet.{u}) (w : P → ZFSet.{u}) (S : Type u) [Preorder S] where
  mem : S → P → Prop
  mono : ∀ {s t p}, t ≤ s → mem s p → mem t p
  up : ∀ {s p q}, p ≤ q → mem s p → mem s q
  directed : ∀ {s p q}, mem s p → mem s q → ∃ t ≤ s, ∃ r ≤ p, r ≤ q ∧ mem t r
  meets : ∀ D : Set P, subsetCode w D ∈ M → (∀ p, ∃ q ≤ p, q ∈ D) → ∀ s : S, ∃ t ≤ s, ∃ q ∈ D, mem t q

namespace GenericFilterName
variable (g : GenericFilterName M w S)

def tags (I : Type u) (b : I → P) := (i : I) × {s : S // g.mem s (b i)}

/-- The S-name for the value of a P-name at the named generic filter. -/
def eval : Name P → Name S
  | .mk I a b => .mk (g.tags I b) (fun j => eval (a j.1)) (fun j => j.2.1)

def locally (D : P → Prop) (s : S) := ∀ t ≤ s, ∃ u ≤ t, ∃ p, g.mem u p ∧ D p

theorem locally_of {D : P → Prop} {s : S} {p : P} (hp : g.mem s p) (hd : D p) : g.locally D s :=
  fun t ht => ⟨t,le_rfl,p,g.mono ht hp,hd⟩

theorem witness (defn : AtomicDefinability M w) {x y : Name P} (hx : x.code w ∈ M) (hy : y.code w ∈ M)
    {s : S} {p : P} (hs : g.mem s p) (h : x.ForcesMem y p) :
    ∃ t ≤ s, ∃ q, g.mem t q ∧ ∃ j : y.index, q ≤ y.condition j ∧ x.ForcesEq (y.child j) q := by
  obtain ⟨t,ht,q,hq,hg⟩ := g.meets _ (defn.mem x hx y hy) (x.memDeciders_dense y) s
  cases y with | mk J b d =>
    rcases hq with yes | no
    · exact ⟨t,ht,q,hg,yes⟩
    · obtain ⟨u,_,r,hr,hrq,_⟩ := g.directed (g.mono ht hs) hg
      obtain ⟨a,ha,j,hj,he⟩ := h r hr
      exact (no a (ha.trans hrq) j hj he).elim

private theorem exclude {I J : Type u} {a : I → Name P} {b : J → Name P} {c : I → P} {d : J → P} {s : S} {p : P}
    (hp : g.mem s p) (i : I) (hi : p ≤ c i)
    (no : ∀ r ≤ p, ∀ j, r ≤ d j → ¬ (a i).ForcesEq (b j) r)
    (ih : ∀ j u, (g.eval (a i)).ForcesEq (g.eval (b j)) u → g.locally ((a i).ForcesEq (b j)) u)
    (he : ∀ x : g.tags I c, ∀ t ≤ s, t ≤ x.2.1 → ∃ u ≤ t, ∃ y : g.tags J d,
      u ≤ y.2.1 ∧ (g.eval (a x.1)).ForcesEq (g.eval (b y.1)) u) : False := by
  obtain ⟨t,ht,j,hj,eq⟩ := he ⟨i,s,g.up hi hp⟩ s le_rfl le_rfl
  obtain ⟨u,hu,r,hr,heq⟩ := ih j.1 t eq t le_rfl
  obtain ⟨v,hv,l,hp',hl,hm⟩ := g.directed (g.mono (hu.trans ht) hp) hr
  obtain ⟨_,_,k,hk,hj',_⟩ := g.directed hm (g.mono (hv.trans (hu.trans hj)) j.2.2)
  exact no k (hk.trans hp') j.1 hj' (Name.forcesEq_mono (hk.trans hl) heq)

private theorem matchTag (defn : AtomicDefinability M w) {I J : Type u} {a : I → Name P} {b : J → Name P} {c : I → P} {d : J → P}
    (ha : ∀ i, (a i).code w ∈ M) (hb : (Name.mk J b d).code w ∈ M)
    (ih : ∀ i j s, g.locally ((a i).ForcesEq (b j)) s → (g.eval (a i)).ForcesEq (g.eval (b j)) s)
    {p : P} {s : S} (hp : g.mem s p)
    (he : ∀ i r, r ≤ p → r ≤ c i → ∃ t ≤ r, ∃ j, t ≤ d j ∧ (a i).ForcesEq (b j) t)
    (i : g.tags I c) (t : S) (ht : t ≤ s) (hi : t ≤ i.2.1) :
    ∃ u ≤ t, ∃ j : g.tags J d, u ≤ j.2.1 ∧ (g.eval (a i.1)).ForcesEq (g.eval (b j.1)) u := by
  obtain ⟨u,hu,r,hr,hrc,hm⟩ := g.directed (g.mono ht hp) (g.mono hi i.2.2)
  have mem : (a i.1).ForcesMem (.mk J b d) r := fun l hl => he i.1 l (hl.trans hr) (hl.trans hrc)
  obtain ⟨v,hv,k,hk,j,hj,hEq⟩ := g.witness defn (ha i.1) hb hm mem
  exact ⟨v,hv.trans hu,⟨j,v,g.up hj hk⟩,le_rfl,ih i.1 j v (g.locally_of hk hEq)⟩

theorem eq_iff (defn : AtomicDefinability M w) (trans : Transitive M) {x y : Name P} (hx : x.code w ∈ M) (hy : y.code w ∈ M) (s : S) :
    (g.eval x).ForcesEq (g.eval y) s ↔ g.locally (x.ForcesEq y) s := by
  induction x generalizing y s with | mk I a c ih =>
    cases y with | mk J b d =>
      have ha := hereditaryNames_of_transitive M w trans I a c hx
      have hb := hereditaryNames_of_transitive M w trans J b d hy
      constructor
      · intro he t ht
        obtain ⟨u,hu,p,hp,hg⟩ := g.meets _ (defn.eq _ hx _ hy) (Name.eqDeciders_dense _ _) t
        have h := Name.forcesEq_mono (hu.trans ht) he
        rcases hp with yes | ⟨i,hi,no⟩ | ⟨j,hj,no⟩
        · exact ⟨u,hu,p,hg,yes⟩
        · exact (g.exclude hg i hi no (fun j s => (ih i (ha i) (hb j) s).1) h.1).elim
        · apply False.elim
          apply g.exclude hg j hj (fun r hr i hri e => no r hr i hri (Name.forcesEq_symm e))
          · intro i s eq t ht
            obtain ⟨v,hv,k,hk,heq⟩ := (ih i (ha i) (hb j) s).1 (Name.forcesEq_symm eq) t ht
            exact ⟨v,hv,k,hk,Name.forcesEq_symm heq⟩
          · intro i t ht ht'
            obtain ⟨v,hv,k,hk,eq⟩ := h.2 i t ht ht'
            exact ⟨v,hv,k,hk,Name.forcesEq_symm eq⟩
      · intro H
        apply Name.forcesEq_of_dense; intro t ht
        obtain ⟨u,hu,p,hp,eq⟩ := H t ht
        refine ⟨u,hu,?_,?_⟩
        · exact g.matchTag defn ha hy (fun i j r => (ih i (ha i) (hb j) r).2) hp eq.1
        · intro j z hz hzj
          have left := (Name.forcesEq_symm eq).1
          obtain ⟨v,hv,k,hk,he⟩ := g.matchTag defn hb hx (fun j i z loc => Name.forcesEq_symm ((ih i (ha i) (hb j) z).2
            (fun u hu => by obtain ⟨t,ht,r,hr,e⟩ := loc u hu; exact ⟨t,ht,r,hr,Name.forcesEq_symm e⟩))) hp left j z hz hzj
          exact ⟨v,hv,k,hk,Name.forcesEq_symm he⟩

theorem mem_iff (defn : AtomicDefinability M w) (trans : Transitive M) {x y : Name P} (hx : x.code w ∈ M) (hy : y.code w ∈ M) (s : S) :
    (g.eval x).ForcesMem (g.eval y) s ↔ g.locally (x.ForcesMem y) s := by
  cases y with | mk J b d =>
    have hb := hereditaryNames_of_transitive M w trans J b d hy
    constructor
    · intro he t ht
      obtain ⟨u,hu,j,hj,hEq⟩ := he t ht
      obtain ⟨v,hv,p,hp,eq⟩ := (g.eq_iff defn trans hx (hb j.1) u).1 hEq u le_rfl
      obtain ⟨z,hz,r,hr,hd,hm⟩ := g.directed hp (g.mono (hv.trans hj) j.2.2)
      refine ⟨z,hz.trans (hv.trans hu),r,hm,?_⟩
      exact fun l hl => ⟨l,le_rfl,j.1,hl.trans hd,Name.forcesEq_mono (hl.trans hr) eq⟩
    · intro H t ht
      obtain ⟨u,hu,p,hp,hm⟩ := H t ht
      obtain ⟨v,hv,r,hr,j,hj,he⟩ := g.witness defn hx hy hp hm
      exact ⟨v,hv.trans hu,⟨j,v,g.up hj hr⟩,le_rfl,(g.eq_iff defn trans hx (hb j) v).2 (g.locally_of hr he)⟩

end GenericFilterName
end Forcing
