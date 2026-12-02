import StationaryPH.Threading.Union

namespace Threading
open Set Cardinal Extraction
universe u v w
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {J : Type w}

def zeroTwo (D : Set K) (A : Type v) [Zero A] : Two D A := fun _ _ _ _ => 0

/-- The forcing adding a one-coherent family. A thread through zero is one-coherent. -/
abbrev OneApprox (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] :=
  Thread (zeroTwo (univ : Set K) A)

theorem trivializes_zero_iff {D : Set K} (ψ : One D A) :
    Trivializes (zeroTwo D A) ψ ↔ OneCoherent ψ := by
  constructor
  · intro h a b hab
    exact sub_eq_zero.mp (h a b hab).symm
  · intro h a b hab
    exact (sub_eq_zero.mpr (h a b hab)).symm

/-- Equal-height conditions with one distinguished trivializer and J other trivializers. -/
abbrev ThreadsAtHeight (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] (J : Type w) :=
  {p : Paired K A × (J → Paired K A) // ∀ j, (p.2 j).condition = p.1.condition}

/-- The equal-height suborder of D × P(1,κ,A)^J. -/
abbrev DifferencesAtHeight (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] (J : Type w) :=
  {p : Paired K A × (J → OneApprox K A) // ∀ j, (p.2 j).height = p.1.condition.height}

private def subtractThread (p q : Paired K A) (h : q.condition = p.condition) : OneApprox K A := by
  let cast (a : Iic p.condition.height) : Iic q.condition.height := ⟨a.val,h.symm ▸ a.prop⟩
  refine ⟨p.condition.height,fun a => q.rows (cast a) - p.rows a,?_⟩
  obtain ⟨s,u,hu⟩ := p
  obtain ⟨t,v,hv⟩ := q
  change t = s at h
  subst t
  intro a b hab
  have eqn := (hv a b hab).symm.trans (hu a b hab)
  change (0 : Filter.Germ _ A) = (rowClass (res hab.le (v b)) - rowClass (res hab.le (u b))) -
    (rowClass (v a) - rowClass (u a))
  rw [sub_sub_sub_comm,eqn,sub_self]

private def addThread (p : Paired K A) (q : OneApprox K A)
    (h : q.height = p.condition.height) : Paired K A := by
  let cast (a : Iic p.condition.height) : Iic q.height := ⟨a.val,h.symm ▸ a.prop⟩
  refine ⟨p.condition,fun a => q.rows (cast a) + p.rows a,?_⟩
  intro a b hab
  have he := (trivializes_zero_iff q.rows).1 q.thread (cast a) (cast b) hab
  rw [p.thread a b hab]
  change _ = (rowClass (res hab.le (q.rows (cast b))) + rowClass (res hab.le (p.rows b))) -
    (rowClass (q.rows (cast a)) + rowClass (p.rows a))
  rw [he]
  abel

private def subtractThreads (p : ThreadsAtHeight K A J) : DifferencesAtHeight K A J :=
  ⟨(p.val.1,fun j => subtractThread p.val.1 (p.val.2 j) (p.prop j)),fun _ => rfl⟩

private def addThreads (p : DifferencesAtHeight K A J) : ThreadsAtHeight K A J :=
  ⟨(p.val.1,fun j => addThread p.val.1 (p.val.2 j) (p.prop j)),fun _ => rfl⟩

private theorem add_subtract (p q : Paired K A) (h : q.condition = p.condition) :
    addThread p (subtractThread p q h) rfl = q := by
  obtain ⟨s,u,hu⟩ := p
  obtain ⟨t,v,hv⟩ := q
  change t = s at h
  subst t
  simp only [addThread,subtractThread,sub_add_cancel]

private theorem subtract_add (p : Paired K A) (q : OneApprox K A) (h : q.height = p.condition.height) :
    subtractThread p (addThread p q h) rfl = q := by
  obtain ⟨⟨s,φ,hφ⟩,u,hu⟩ := p
  obtain ⟨t,v,hv⟩ := q
  change t = s at h
  subst t
  simp only [subtractThread,addThread,add_sub_cancel_right]

private theorem monotone_subtract : Monotone (subtractThreads (K := K) (A := A) (J := J)) := by
  intro p q h
  refine ⟨h.1,fun j => ⟨h.1.condition.height,fun a => ?_⟩⟩
  exact congrArg₂ (· - ·) ((h.2 j).rows ⟨a.val,(q.prop j).symm ▸ a.prop⟩) (h.1.rows a)

private theorem monotone_add : Monotone (addThreads (K := K) (A := A) (J := J)) := by
  intro p q h
  refine ⟨h.1,fun j => ⟨h.1.condition,fun a => ?_⟩⟩
  exact congrArg₂ (· + ·) ((h.2 j).rows ⟨a.val,(q.prop j).symm ▸ a.prop⟩) (h.1.rows a)

/-- The isomorphism in (8.1) on the equal-height suborders. -/
def threadPowerIso : ThreadsAtHeight K A J ≃o DifferencesAtHeight K A J := by
  let e : ThreadsAtHeight K A J ≃ DifferencesAtHeight K A J :=
    { toFun := subtractThreads, invFun := addThreads,
      left_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun j => add_subtract _ _ (p.prop j))),
      right_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun j => subtract_add _ _ (p.prop j))) }
  exact { e with map_rel_iff' := fun {p q} => ⟨fun h => by
    have hh : e.symm (e p) ≤ e.symm (e q) := monotone_add h
    simpa only [e.symm_apply_apply] using hh,
    fun h => monotone_subtract h⟩ }

private theorem coherent_zero : TwoCoherent (zeroTwo (univ : Set K) A) := by
  intro a b c hab hbc
  change (0 : Filter.Germ _ A) = 0 + 0
  rw [add_zero]

/-- Regularity of κ gives a common height for all the coordinates of the right-hand product. -/
theorem differencesAtHeight_dense {κ : Cardinal.{u}} {J : Type u} (hκ : κ.IsRegular) (hJ : #J < κ)
    (p : Paired κ.ord.toType A × (J → OneApprox κ.ord.toType A)) :
    ∃ q : DifferencesAtHeight κ.ord.toType A J, q.val ≤ p := by
  obtain ⟨β,hβ⟩ := exists_strict_bound hκ (mk_range_le.trans_lt hJ : #(range (fun j => (p.2 j).height)) < κ)
  let η := max β p.1.condition.height
  obtain ⟨d,he,hd⟩ := Paired.lower_at (fun _ : Unit => p.1) (fun _ _ _ => le_rfl) η (fun _ => le_max_right _ _)
  have extend (j : J) := Thread.lower_at (Φ := (zeroTwo (univ : Set κ.ord.toType) A)) coherent_zero
    (fun _ : ℕ => p.2 j) (fun _ _ _ => le_rfl) η
    (fun _ => lt_of_lt_of_le (hβ _ ⟨j,rfl⟩) (le_max_left _ _))
  choose t ht hl using extend
  exact ⟨⟨(d,t),fun j => (ht j).trans he.symm⟩,hd (),fun j => hl j 0⟩

end Threading
