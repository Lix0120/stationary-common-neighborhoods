import StationaryPH.Threading.Nontrivial

namespace Threading

open Set Cardinal
universe u v w
variable {K : Type u} [LinearOrder K] [WellFoundedLT K] {J : Type w} [LinearOrder J]
variable {A : Type v} [AddCommGroup A] {D : Set J}

/-- A nontrivial coherent one-family transfers along a cofinal order embedding. -/
theorem nontrivial_of_cofinal (e : K ↪o J) (him : ∀ k, e k ∈ D) (hcof : ∀ b : D, ∃ k, b.val ≤ e k)
    (φ : One (univ : Set K) A) (hφ : OneCoherent φ) (hn : ∀ g, ¬OneTrivializes φ g) :
    ∃ ψ : One D A, OneCoherent ψ ∧ ∀ g, ¬OneTrivializes ψ g := by
  classical
  let v (a : K) : (univ : Set K) := ⟨a,trivial⟩
  let k (b : D) := wellFounded_lt.min {a | b.val ≤ e a} (hcof b)
  have hk (b : D) : b.val ≤ e (k b) := wellFounded_lt.min_mem {a | b.val ≤ e a} (hcof b)
  have least (b : D) (a : K) (h : b.val ≤ e a) : k b ≤ a := le_of_not_gt (wellFounded_lt.not_lt_min _ _ h)
  have ke (a : K) : k ⟨e a,him a⟩ = a := le_antisymm (least _ _ le_rfl) (e.le_iff_le.mp (hk ⟨e a,him a⟩))
  let w (b : D) (x : Iio b.val) : A := if h : ∃ a, e a = x.val then
    φ (v (k b)) ⟨h.choose,e.lt_iff_lt.mp (h.choose_spec.symm ▸ x.prop.trans_le (hk b))⟩ else 0
  have hw (b : D) (a : K) (h : e a < b.val) : w b ⟨e a,h⟩ = φ (v (k b)) ⟨a,e.lt_iff_lt.mp (h.trans_le (hk b))⟩ := by
    have he : ∃ j, e j = e a := ⟨a,rfl⟩
    rw [show w b ⟨e a,h⟩ = _ from dif_pos he]
    exact congrArg (φ _) (Subtype.ext (e.injective he.choose_spec))
  have agreement (i j : K) (h : i ≤ j) :
      {x : Iio i | φ (v j) ⟨x.val,x.prop.trans_le h⟩ ≠ φ (v i) x}.Finite := by
    rcases lt_or_eq_of_le h with hij | rfl
    · exact (rowClass_eq_iff _ _).mp (hφ (v i) (v j) hij)
    · exact finite_empty.subset (fun x hx => (hx rfl).elim)
  have eval {i j : K} (heq : i = j) {x : K} (hi : x < i) (hj : x < j) :
      φ (v i) ⟨x,hi⟩ = φ (v j) ⟨x,hj⟩ := by subst j; rfl
  refine ⟨w,?_,?_⟩
  · intro a b hab
    have hle := least a (k b) (hab.le.trans (hk b))
    have hfin := agreement (k a) (k b) hle
    apply (rowClass_eq_iff _ _).mpr
    apply ((hfin.image (fun x : Iio (k a) => e x.val)).preimage (Subtype.val_injective (p := (· ∈ Iio a.val))).injOn).subset
    intro x hx
    by_cases he : ∃ j, e j = x.val
    · obtain ⟨j,hj⟩ := he
      have ha : e j < a.val := hj.symm ▸ x.prop
      let y : Iio (k a) := ⟨j,e.lt_iff_lt.mp (ha.trans_le (hk a))⟩
      refine ⟨y,?_,hj⟩
      change w b ⟨x.val,x.prop.trans hab⟩ ≠ w a x at hx
      intro hh
      apply hx
      obtain ⟨x,hx⟩ := x
      dsimp only at hj
      subst x
      rw [hw,hw]
      exact hh
    · exact (hx (by change w b ⟨x.val,x.prop.trans hab⟩ = w a x; simp [w,he])).elim
  · intro g hg
    apply hn (fun a => g (e a))
    intro a
    let b : D := ⟨e a.val,him _⟩
    let f (x : Iio a.val) : Iio b.val := ⟨e x.val,e.strictMono x.prop⟩
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (e.injective (congrArg (fun z : Iio b.val => z.val) he))
    apply (rowClass_eq_iff _ _).mpr
    apply (((rowClass_eq_iff _ _).mp (hg b)).preimage hf.injOn).subset
    intro x hx he
    apply hx
    change w b (f x) = g (e x.val) at he
    have hh := hw b x.val (e.strictMono x.prop)
    change w b (f x) = _ at hh
    rw [hh] at he
    exact (eval (ke a.val) _ x.prop).symm.trans he

end Threading
