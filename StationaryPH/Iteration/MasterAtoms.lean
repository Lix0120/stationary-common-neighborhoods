import Mathlib.Data.Finite.Sum
import StationaryPH.Forcing.CheckedQuantifiers
import StationaryPH.Iteration.ForcedMasterImage

namespace Threading.Material
open Set FirstOrder Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q}
variable {α : Type}

open private Threading.Material.tagF Threading.Material.atF Threading.Material.sumF
  Threading.Material.realize_tagF Threading.Material.realize_sumF from StationaryPH.Iteration.Validity

private def tagBound (t a b x y : α) : Fml α :=
  exIn t fun i d => exIn d fun j l => exIn (j (i t)) fun k e => exIn e fun n r =>
    isPair (n (k (j (i t)))) (n (k l)) r ⊓
    isPair (n (k l)) (n (k (j (i a)))) (n (k (j (i b)))) ⊓
    isPair r (n (k (j (i x)))) (n (k (j (i y))))

private theorem tagBound_realize {V : Set ZFSet.{u}} (tr : Transitive V) (v : α → V) (t a b x y : α) :
    (tagBound t a b x y).Realize v ↔ (v t).1 = tag (v a).1 (v b).1 (v x).1 (v y).1 := by
  simp only [tagBound,realize_exIn tr,Language.Formula.realize_inf,realize_isPair tr,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,⟨ht,rfl⟩,rfl⟩; exact ht
  · intro he
    let l := ZFSet.pair (v a).1 (v b).1
    let r := ZFSet.pair (v x).1 (v y).1
    rw [he]
    exact ⟨{l},ZFSet.mem_pair.2 (.inl rfl),l,ZFSet.mem_singleton.2 rfl,
      {l,r},ZFSet.mem_pair.2 (.inr rfl),r,ZFSet.mem_pair.2 (.inr rfl),⟨rfl,rfl⟩,rfl⟩

private theorem tagBound_absolute {D : Name Q} (tr : TransitiveName D p) (t a b x y : α) :
    CheckAbsolute D p (tagBound t a b x y) :=
  CheckAbsolute.exIn_checked tr _ _ (CheckAbsolute.exIn_checked tr _ _
    (CheckAbsolute.exIn_checked tr _ _ (CheckAbsolute.exIn_checked tr _ _
      (((CheckAbsolute.pair tr _ _ _).inf (CheckAbsolute.pair tr _ _ _)).inf (CheckAbsolute.pair tr _ _ _)))))

private def sumBound (s x y z : α) : Fml α :=
  exIn s fun i e => exIn e fun j d => exIn d fun k l =>
    isPair l (k (j (i z))) (k (j (i x))) ⊓ isPair (k (j e)) l (k (j (i y)))

private theorem sumBound_realize {V : Set ZFSet.{u}} (tr : Transitive V) (v : α → V) (s x y z : α) :
    (sumBound s x y z).Realize v ↔ ZFSet.pair (ZFSet.pair (v z).1 (v x).1) (v y).1 ∈ (v s).1 := by
  simp only [sumBound,realize_exIn tr,Language.Formula.realize_inf,realize_isPair tr,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  constructor
  · rintro ⟨_,h,_,_,_,_,rfl,rfl⟩; exact h
  · intro h
    let l := ZFSet.pair (v z).1 (v x).1
    exact ⟨_,h,{l},ZFSet.mem_pair.2 (.inl rfl),l,ZFSet.mem_singleton.2 rfl,rfl,rfl⟩

private theorem sumBound_absolute {D : Name Q} (tr : TransitiveName D p) (s x y z : α) :
    CheckAbsolute D p (sumBound s x y z) :=
  CheckAbsolute.exIn_checked tr _ _ (CheckAbsolute.exIn_checked tr _ _
    (CheckAbsolute.exIn_checked tr _ _ ((CheckAbsolute.pair tr _ _ _).inf (CheckAbsolute.pair tr _ _ _))))

private theorem ground_formula [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    {n : ℕ} (φ : Fml α) (ψ : Fml (Fin n)) (f : Fin n → α)
    (equiv : ∀ v : α → W, φ.Realize v ↔ ψ.Realize (v ∘ f)) (abs : CheckAbsolute j.target p ψ)
    (v : Fin n → ZFSet.{u}) (e : ∀ i, (ρ (f i)).1.ForcesEq (check (v i)) q) :
    Holds j.T φ ρ q ↔ ψ.Realize (fun i => (⟨v i,trivial⟩ : (Set.univ : Set ZFSet.{u}))) :=
  (j.formula_iff φ (ψ.relabel f) (fun t => (equiv t).trans Language.Formula.realize_relabel.symm) ρ hq).trans
    ((holds_relabel ψ f ρ q).trans (abs _ _ _ hq e))

theorem holds_ground_tag [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (t a b x y : α) {g A B X Y : ZFSet.{u}} (ht : (ρ t).1.ForcesEq (check g) q)
    (ha : (ρ a).1.ForcesEq (check A) q) (hb : (ρ b).1.ForcesEq (check B) q)
    (hx : (ρ x).1.ForcesEq (check X) q) (hy : (ρ y).1.ForcesEq (check Y) q) :
    Holds j.T (Threading.Material.tagF t a b x y) ρ q ↔ g = tag A B X Y := by
  let f : Fin 5 → α := ![t,a,b,x,y]
  let v : Fin 5 → ZFSet.{u} := ![g,A,B,X,Y]
  have e (i : Fin 5) : (ρ (f i)).1.ForcesEq (check (v i)) q := by fin_cases i <;> first | exact ht | exact ha | exact hb | exact hx | exact hy
  apply (ground_formula j ρ hq _ (tagBound 0 1 2 3 4) f (fun w =>
    (Threading.Material.realize_tagF j.source w t a b x y).trans (tagBound_realize j.source.transitive (w ∘ f) 0 1 2 3 4).symm)
    (tagBound_absolute j.transitive _ _ _ _ _) v e).trans
  exact tagBound_realize (fun _ _ => trivial) _ _ _ _ _ _

theorem holds_ground_sub [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (s x y z : α) {S X Y Z : ZFSet.{u}} (hs : (ρ s).1.ForcesEq (check S) q)
    (hx : (ρ x).1.ForcesEq (check X) q) (hy : (ρ y).1.ForcesEq (check Y) q) (hz : (ρ z).1.ForcesEq (check Z) q) :
    Holds j.T (Threading.Material.sumF s x y z) ρ q ↔ ZFSet.pair (ZFSet.pair Z X) Y ∈ S := by
  let f : Fin 4 → α := ![s,x,y,z]
  let v : Fin 4 → ZFSet.{u} := ![S,X,Y,Z]
  have e (i : Fin 4) : (ρ (f i)).1.ForcesEq (check (v i)) q := by fin_cases i <;> first | exact hs | exact hx | exact hy | exact hz
  apply (ground_formula j ρ hq _ (sumBound 0 1 2 3) f (fun w =>
    (Threading.Material.realize_sumF j.source w s x y z).trans (sumBound_realize j.source.transitive (w ∘ f) 0 1 2 3).symm)
    (sumBound_absolute j.transitive _ _ _ _) v e).trans
  exact sumBound_realize (fun _ _ => trivial) _ _ _ _ _

theorem holds_ground_pair [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (t a b : α) {g A B : ZFSet.{u}} (ht : (ρ t).1.ForcesEq (check g) q)
    (ha : (ρ a).1.ForcesEq (check A) q) (hb : (ρ b).1.ForcesEq (check B) q) :
    Holds j.T (isPair t a b) ρ q ↔ g = ZFSet.pair A B := by
  let f : Fin 3 → α := ![t,a,b]
  let v : Fin 3 → ZFSet.{u} := ![g,A,B]
  have e (i : Fin 3) : (ρ (f i)).1.ForcesEq (check (v i)) q := by fin_cases i <;> first | exact ht | exact ha | exact hb
  apply (ground_formula j ρ hq _ (isPair 0 1 2) f (fun w =>
    (realize_isPair j.source.transitive w t a b).trans (realize_isPair j.source.transitive (w ∘ f) 0 1 2).symm)
    (CheckAbsolute.pair j.transitive _ _ _) v e).trans
  exact realize_isPair (fun _ _ => trivial) _ _ _ _

/-- Every forced member is densely equal to a check name. -/
def CheckedMembers (m : Name Q) : Prop :=
  ∀ y : Name Q, ∀ q, y.ForcesMem m q → ∃ r ≤ q, ∃ v : ZFSet.{u}, y.ForcesEq (check v) r

theorem checkedMembers_unionBelow (f : Q → ZFSet.{u}) : CheckedMembers (Name.unionBelow f) := by
  intro y q hy
  obtain ⟨r,hr,⟨i,k⟩,_,he⟩ := hy q le_rfl
  exact ⟨r,hr,groundElement (f i) k,he⟩

theorem checkedMembers_congr (s t : Name Q) (he : ∀ q, s.ForcesEq t q) (h : CheckedMembers t) :
    CheckedMembers s := fun y q hy => h y q (Name.forcesMem_congr (Name.forcesEq_refl _ _) (he q) hy)

private theorem read_checked (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (m : α) (B : Body α) (v : ZFSet.{u}) (hm : CheckedMembers (ρ m).1)
    (test : ∀ (y : j.T) (r : Q), r ≤ q → ∀ x : ZFSet.{u}, y.1.ForcesEq (check x) r →
      (Holds j.T (B Sum.inl (.inr ())) (addArg ρ y) r ↔ x = v)) :
    Holds j.T (exIn m B) ρ q ↔ (check v).ForcesMem (ρ m).1 q := by
  rw [holds_exIn]
  constructor
  · intro H
    apply Name.forcesMem_of_dense
    intro r hr
    obtain ⟨t,ht,y,hy,h⟩ := H r hr
    obtain ⟨u,hu,x,he⟩ := hm y.1 t hy
    obtain rfl := (test y u (hu.trans (ht.trans hr)) x he).1 (forces_mono _ _ _ _ hu h)
    exact ⟨u,hu.trans ht,Name.forcesMem_congr he (Name.forcesEq_refl _ _) (Name.forcesMem_mono hu hy)⟩
  · intro H r hr
    have h := Name.forcesMem_mono hr H
    obtain ⟨y,he⟩ := extend_local_name j.target p r j.seed (check v)
      (j.transitive _ _ r (hr.trans hq) (Name.forcesMem_mono (hr.trans hq) (ρ m).2) h)
    exact ⟨r,le_rfl,y,Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl _ _) h,(test y r hr v he).2 rfl⟩

theorem holds_ground_at [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (m a b x y : α) (hm : CheckedMembers (ρ m).1) {A B X Y : ZFSet.{u}}
    (ha : (ρ a).1.ForcesEq (check A) q) (hb : (ρ b).1.ForcesEq (check B) q)
    (hx : (ρ x).1.ForcesEq (check X) q) (hy : (ρ y).1.ForcesEq (check Y) q) :
    Holds j.T (Threading.Material.atF m a b x y) ρ q ↔ (check (tag A B X Y)).ForcesMem (ρ m).1 q := by
  apply read_checked j ρ hq m _ _ hm
  intro t r hr v ht
  exact holds_ground_tag j _ (hr.trans hq) _ _ _ _ _ ht
    (Name.forcesEq_mono hr ha) (Name.forcesEq_mono hr hb) (Name.forcesEq_mono hr hx) (Name.forcesEq_mono hr hy)

theorem holds_ground_edge [Finite α] (j : ForcedEmbedding W κ Q p) (ρ : α → j.T) {q : Q} (hq : q ≤ p)
    (m a b : α) (hm : CheckedMembers (ρ m).1) {A B : ZFSet.{u}}
    (ha : (ρ a).1.ForcesEq (check A) q) (hb : (ρ b).1.ForcesEq (check B) q) :
    Holds j.T (hasEdge m a b) ρ q ↔ (check (ZFSet.pair A B)).ForcesMem (ρ m).1 q := by
  apply read_checked j ρ hq m _ _ hm
  intro t r hr v ht
  exact holds_ground_pair j _ (hr.trans hq) _ _ _ ht (Name.forcesEq_mono hr ha) (Name.forcesEq_mono hr hb)

end
end Threading.Material
