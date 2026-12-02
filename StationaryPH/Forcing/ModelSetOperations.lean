import StationaryPH.Forcing.ModelTerm

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {W : Set ZFSet.{u}}

private def swapPair (rev : Bool) (a b : ZFSet.{u}) := if rev then ZFSet.pair b a else ZFSet.pair a b

private def swapPairF {α : Type} (rev : Bool) (t a b : α) :=
  if rev then isPair t b a else isPair t a b

private theorem swapPairF_realize {α : Type} (M : ZFCMinus W) (ρ : α → W) (rev : Bool) (t a b : α) :
    (swapPairF rev t a b).Realize ρ ↔ (ρ t).val = swapPair rev (ρ a).val (ρ b).val := by
  cases rev <;> exact realize_isPair M.transitive _ _ _ _

/-- Extensionality turns a membership formula into the formula for the resulting set. -/
def operationOfMembership (M : ZFCMinus W) {op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (closed : ∀ {a b}, a ∈ W → b ∈ W → op a b ∈ W)
    (mem : ∀ {α : Type}, α → α → α → Fml α)
    (hm : ∀ {α : Type} (ρ : α → W) (z a b : α), (mem z a b).Realize ρ ↔ (ρ z).val ∈ op (ρ a).val (ρ b).val) :
    OperationFormula W op where
  formula y a b := allSets fun i z => (isMem z (i y)).iff (mem z (i a) (i b))
  realize ρ y a b := by
    simp only [realize_allSets,Language.Formula.realize_iff,realize_isMem,hm,extend,Sum.elim_inl,Sum.elim_inr]
    exact ⟨ext_on (fun _ => M.transitive (ρ y).prop) (fun _ => M.transitive (closed (ρ a).prop (ρ b).prop)),
      fun h _ => h ▸ Iff.rfl⟩
  closed := closed

def pairOperation (M : ZFCMinus W) : OperationFormula W ZFSet.pair :=
  ⟨isPair,realize_isPair M.transitive, M.pairCode_mem⟩

def upairOperation (M : ZFCMinus W) : OperationFormula W (fun a b => ({a,b} : ZFSet)) :=
  ⟨isUnorderedPair,realize_isUnorderedPair M.transitive,M.pair_mem⟩

def unionOperation (M : ZFCMinus W) : OperationFormula W (fun a b => a ∪ b) :=
  operationOfMembership M (fun ha hb => ZFSet.sUnion_pair ▸ M.union_mem (M.pair_mem ha hb))
    (fun z a b => isMem z a ⊔ isMem z b) (fun _ _ _ _ => by simp)

theorem ZFCMinus.diff_mem (M : ZFCMinus W) {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) : a \ b ∈ W := by
  have hd : a \ b = a.sep (fun z => z ∉ b) := by apply ZFSet.ext; simp
  rw [hd]
  exact M.toSeparation.sep_mem M.transitive (isMem (Sum.inl ()) (Sum.inr ())).not (fun _ : Unit => ⟨b,hb⟩) ha (fun z => z ∉ b)
    (fun _ _ => by simp)

def diffOperation (M : ZFCMinus W) : OperationFormula W (fun a b => a \ b) :=
  operationOfMembership M M.diff_mem (fun z a b => isMem z a ⊓ (isMem z b).not) (fun _ _ _ _ => by simp)

def insertOperation (M : ZFCMinus W) : OperationFormula W (fun a b => insert a b) :=
  operationOfMembership M M.insert_mem (fun z a b => isEq z a ⊔ isMem z b) (fun _ _ _ _ => by simp)

def sUnionOperation (M : ZFCMinus W) : OperationFormula W (fun a _ => ZFSet.sUnion a) :=
  operationOfMembership M (fun ha _ => M.union_mem ha) (fun z a _ => exIn a fun i t => isMem (i z) t)
    (fun _ _ _ _ => by simp only [realize_exIn M.transitive,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,ZFSet.mem_sUnion,exists_prop])

private def fiberOp (rev : Bool) (r x : ZFSet.{u}) := if rev then inverseSectionAt r x else sectionAt r x

private theorem fiber_mem (rev : Bool) (r x z : ZFSet.{u}) :
    z ∈ fiberOp rev r x ↔ swapPair rev x z ∈ r := by cases rev <;> simp [fiberOp,swapPair]

def fiberOperation (M : ZFCMinus W) (rev : Bool) : OperationFormula W (fiberOp rev) := by
  let φ : ∀ {α : Type}, α → α → α → Fml α := fun z r x => exIn r fun i t => swapPairF rev t (i x) (i z)
  have realize {α : Type} (ρ : α → W) (z r x : α) :
      (φ z r x).Realize ρ ↔ swapPair rev (ρ x).val (ρ z).val ∈ (ρ r).val := by
    simp only [φ,realize_exIn M.transitive,swapPairF_realize M,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
    simp
  apply operationOfMembership M _ φ (fun ρ z r x => (realize ρ z r x).trans (fiber_mem rev _ _ _).symm)
  intro r x hr hx
  have h := M.toSeparation.sep_mem M.transitive (φ (Sum.inl ()) (Sum.inr true) (Sum.inr false))
    (Bool.rec (⟨x,hx⟩ : W) ⟨r,hr⟩) (M.union_mem (M.union_mem hr)) (fun z => swapPair rev x z ∈ r) (fun z _ => realize (Sum.elim (fun _ => z) (Bool.rec ⟨x,hx⟩ ⟨r,hr⟩)) _ _ _)
  cases rev <;> exact h

private def coordOp (rev : Bool) (p : ZFSet.{u}) := if rev then secondCoord p else firstCoord p

private theorem coord_set (rev : Bool) (p : ZFSet.{u}) :
    coordOp rev p = ZFSet.sUnion ((ZFSet.sUnion p).sep (fun a => ∃ b ∈ ZFSet.sUnion p, p = swapPair rev a b)) := by
  cases rev <;> rfl

/-- The graph of each coordinate operation on all sets, with its value outside the ordered pairs. -/
def coordOperation (M : ZFCMinus W) (rev : Bool) : OperationFormula W (fun p _ => coordOp rev p) := by
  let φ : ∀ {α : Type}, α → α → α → Fml α := fun a p s => exIn s fun i b => swapPairF rev (i p) (i a) b
  have realize {α : Type} (ρ : α → W) (a p s : α) :
      (φ a p s).Realize ρ ↔ ∃ b ∈ (ρ s).val, (ρ p).val = swapPair rev (ρ a).val b := by
    simp only [φ,realize_exIn M.transitive,swapPairF_realize M,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  let ψ : ∀ {α : Type}, α → α → α → Fml α := fun z p _ => exSets fun i a => exSets fun j b =>
    swapPairF rev (j (i p)) (j a) b ⊓ isMem (j (i z)) (j a)
  refine operationOfMembership M ?_ ψ ?_
  · intro p _ hp _
    rw [coord_set]
    apply M.union_mem
    exact M.toSeparation.sep_mem M.transitive (φ (Sum.inl ()) (Sum.inr true) (Sum.inr false))
      (Bool.rec (⟨_,M.union_mem hp⟩ : W) ⟨p,hp⟩) (M.union_mem hp) _ (fun _ _ => realize _ _ _ _)
  · intro α ρ z p _
    simp only [ψ,realize_exSets,Language.Formula.realize_inf,swapPairF_realize M,realize_isMem,extend,
      Sum.elim_inl,Sum.elim_inr,coord_set,ZFSet.mem_sUnion,ZFSet.mem_sep,exists_prop]
    have coordinates (a b : ZFSet.{u}) (h : (ρ p).val = swapPair rev a b) :
        a ∈ ZFSet.sUnion (ρ p).val ∧ b ∈ ZFSet.sUnion (ρ p).val := by
      rw [h]
      cases rev <;> constructor <;> exact ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (by first | left; rfl | right; rfl))
        (ZFSet.mem_pair.2 (Or.inr rfl))
    constructor
    · rintro ⟨a,b,he,hz⟩
      obtain ⟨ha,hb⟩ := coordinates a.val b.val he
      exact ⟨a.val,⟨ZFSet.mem_sUnion.1 ha,b.val,ZFSet.mem_sUnion.1 hb,he⟩,hz⟩
    · rintro ⟨a,⟨ha,b,hb,he⟩,hz⟩
      exact ⟨⟨a,M.transitive (M.union_mem (ρ p).prop) (ZFSet.mem_sUnion.2 ha)⟩,⟨b,M.transitive (M.union_mem (ρ p).prop) (ZFSet.mem_sUnion.2 hb)⟩,he,hz⟩

end
end Forcing.SetFormula
