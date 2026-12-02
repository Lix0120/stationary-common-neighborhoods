import StationaryPH.Threading.Names.Forcing
import StationaryPH.Forcing.CheckedQuantifiers

namespace Threading.Checked.Ground
open Set Forcing Forcing.SetFormula FirstOrder
universe u
noncomputable section
variable {P : Type u} [Preorder P] [OrderTop P] {T : Set (Name P)} {M : Set ZFSet.{u}}
variable (m : Checked.Ground T M) {α : Type}

def checkedName (x : M) : T := ⟨check x.1,m.checked x.1 x.2⟩

def Absolute (φ : Fml α) := ∀ (v : α → M) (p : P), Holds T φ (m.checkedName ∘ v) p ↔ φ.Realize v

theorem absMem (x y : α) : m.Absolute (isMem x y) := fun v s =>
  (Name.forcesMem_check_iff (v x).1 (v y).1 s).trans (realize_isMem ..).symm

theorem absEq (x y : α) : m.Absolute (isEq x y) := fun v s =>
  (Name.forcesEq_check_iff (v x).1 (v y).1 s).trans (realize_isEq ..).symm

theorem absBot : m.Absolute (⊥ : Fml α) := fun _ _ => Iff.rfl

theorem absImp {φ ψ : Fml α} (h : m.Absolute φ) (k : m.Absolute ψ) : m.Absolute (φ.imp ψ) := by
  intro v p; rw [Language.Formula.realize_imp]
  exact ⟨fun H f => (k v p).1 (H p le_rfl ((h v p).2 f)),fun H s _ f => (k v s).2 (H ((h v s).1 f))⟩

theorem absNot {φ : Fml α} (h : m.Absolute φ) : m.Absolute φ.not := m.absImp h m.absBot
theorem absInf {φ ψ : Fml α} (h : m.Absolute φ) (k : m.Absolute ψ) : m.Absolute (φ ⊓ ψ) :=
  m.absNot (m.absImp h (m.absNot k))
theorem absSup {φ ψ : Fml α} (h : m.Absolute φ) (k : m.Absolute ψ) : m.Absolute (φ ⊔ ψ) :=
  m.absImp (m.absNot h) k

theorem absAllIn (a : α) (B : Body α) (h : m.Absolute (B Sum.inl (.inr ()))) :
    m.Absolute (allIn a B) := by
  intro v p
  let c (i : Shrink.{u} (v a).1.toSet) := (⟨groundElement (v a).1 i,
    m.transitive (v a).2 ((equivShrink _).symm i).2⟩ : M)
  have hc : (m.checkedName (v a)).1 = check (ZFSet.range (groundElement (v a).1)) := by rw [range_groundElement]; rfl
  rw [Checked.allIn_iff (groundElement _) (m.checkedName ∘ c) (fun _ => rfl) a B (m.checkedName ∘ v) hc p,
    realize_allIn m.transitive]
  have eq (i) : addArg (m.checkedName ∘ v) ((m.checkedName ∘ c) i) = m.checkedName ∘ extend v (c i) := by
    funext t; rcases t with t | ⟨⟩ <;> rfl
  simp only [eq]
  constructor
  · intro A z hz
    let i := equivShrink _ (⟨z,hz⟩ : (v a).1.toSet)
    have e : c i = (⟨z,m.transitive (v a).2 hz⟩ : M) := Subtype.ext (congrArg (fun j : (v a).1.toSet => j.1) ((equivShrink _).symm_apply_apply _))
    exact e ▸ (h _ p).1 (A i)
  · exact fun A i => (h _ p).2 (A (c i).1 ((equivShrink _).symm i).2)

theorem absExIn (a : α) (B : Body α) (h : m.Absolute (B Sum.inl (.inr ()))) : m.Absolute (exIn a B) :=
  m.absNot (m.absAllIn a _ (m.absNot h))

theorem absSingleton (a b : α) : m.Absolute (isSingleton a b) :=
  m.absInf (m.absMem _ _) (m.absAllIn _ _ (m.absEq _ _))

theorem absUnorderedPair (a b c : α) : m.Absolute (isUnorderedPair a b c) :=
  m.absInf (m.absInf (m.absMem _ _) (m.absMem _ _)) (m.absAllIn _ _ (m.absSup (m.absEq _ _) (m.absEq _ _)))

theorem absPair (a b c : α) : m.Absolute (isPair a b c) :=
  m.absExIn _ _ (m.absInf (m.absSingleton _ _) (m.absExIn _ _ (m.absInf (m.absUnorderedPair _ _ _) (m.absUnorderedPair _ _ _))))

theorem absEdge (a b c : α) : m.Absolute (hasEdge a b c) := m.absExIn _ _ (m.absPair _ _ _)

end
end Threading.Checked.Ground
