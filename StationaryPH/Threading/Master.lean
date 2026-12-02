import StationaryPH.Threading.Union

namespace Threading

open Set Filter
universe u v w
variable {K : Type u} [LinearOrder K] {J : Type w} [LinearOrder J] {A : Type v} [AddCommGroup A] {δ : J}

private def rowEquiv (e : K ≃o Iio δ) (a : Iio δ) : Iio a.val ≃ Iio (e.symm a) where
  toFun x := ⟨e.symm ⟨x.val,x.prop.trans a.prop⟩,e.symm.strictMono (show (⟨x.val,x.prop.trans a.prop⟩ : Iio δ) < a from x.prop)⟩
  invFun y := ⟨(e y.val).val,by have h := e.strictMono y.prop; rwa [e.apply_symm_apply] at h⟩
  left_inv x := Subtype.ext (congrArg (fun z : Iio δ => z.val) (e.apply_symm_apply ⟨x.val,x.prop.trans a.prop⟩))
  right_inv y := Subtype.ext (e.symm_apply_apply _)

private def transportTwo (e : K ≃o Iio δ) (φ : Total K A) : Two (Iio δ) A := fun a b hab x =>
  φ ⟨e.symm a,trivial⟩ ⟨e.symm b,trivial⟩ (e.symm.strictMono (show a < b from hab)) (rowEquiv e a x)

private def transportOne (e : K ≃o Iio δ) (ψ : One (univ : Set K) A) : One (Iio δ) A := fun a x =>
  ψ ⟨e.symm a,trivial⟩ (rowEquiv e a x)

private theorem transport_thread (e : K ≃o Iio δ) {φ : Total K A} {ψ : One (univ : Set K) A} (ht : Trivializes φ ψ) :
    Trivializes (transportTwo e φ) (transportOne e ψ) := by
  intro a b hab
  let a' : (univ : Set K) := ⟨e.symm a,trivial⟩
  let b' : (univ : Set K) := ⟨e.symm b,trivial⟩
  have h' : a'.val < b'.val := e.symm.strictMono (show a < b from hab)
  have he : ∀ᶠ x in cofinite, φ a' b' h' x = res h'.le (ψ b') x - ψ a' x := Germ.coe_eq.mp (ht a' b' h')
  exact Germ.coe_eq.mpr ((rowEquiv e a).injective.tendsto_cofinite.eventually he)

/-- The height-δ master condition from Lemma 7.4, where e identifies the old ordinals
with the ordinals below δ. Every condition in the old filter has an end-extension at δ. -/
theorem master_condition (e : K ≃o Iio δ) {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    (hd : DirectedOn (· ≥ ·) G) {H : Set (Thread (genericTwo G high))}
    (highT : ∀ a, ∃ t ∈ H, a ≤ t.height) (dirT : DirectedOn (· ≥ ·) H) :
    ∃ (m : Approx J A) (hδ : m.height = δ) (ψ : One (univ : Set K) A),
      (∀ t ∈ H, restrictOne (D := Iic t.height) (subset_univ _) ψ = t.rows) ∧
      (∀ a : K, ∀ x : Iio a, m.rows ⟨(e a).val,(e a).prop.le.trans_eq hδ.symm⟩ ⟨δ,hδ.ge⟩ (e a).prop
          ⟨(e x.val).val,e.strictMono x.prop⟩ = -ψ ⟨a,trivial⟩ x) ∧
      ∀ p ∈ G, ∃ q : Approx J A, m ≤ q ∧ ∃ he : q.height = (e p.height).val,
        ∀ (a b : Iic p.height) (hab : a.val < b.val) (x : Iio a.val),
          q.rows ⟨(e a.val).val,(show (e a.val).val ≤ (e p.height).val from e.monotone a.prop).trans_eq he.symm⟩
            ⟨(e b.val).val,(show (e b.val).val ≤ (e p.height).val from e.monotone b.prop).trans_eq he.symm⟩ (e.strictMono hab)
            ⟨(e x.val).val,e.strictMono x.prop⟩ = p.rows a b hab x := by
  obtain ⟨ψ,ht,hr⟩ := thread_union highT dirT
  let φ := transportTwo e (genericTwo G high)
  let v := transportOne e ψ
  have hv : Trivializes φ v := transport_thread e ht
  let m : Approx J A := ⟨δ,addLast φ v,(addLast_coherent_iff φ hv.coherent v).mpr hv⟩
  have twoeval (a b x y z w : K) (ha : a = y) (hb : b = z) (hx : x = w) (hab : a < b) (hyz : y < z) (hxa : x < a) (hwy : w < y) :
      genericTwo G high ⟨a,trivial⟩ ⟨b,trivial⟩ hab ⟨x,hxa⟩ = genericTwo G high ⟨y,trivial⟩ ⟨z,trivial⟩ hyz ⟨w,hwy⟩ := by subst y; subst z; subst w; rfl
  have oneeval (a x b y : K) (ha : a = b) (hx : x = y) (hxa : x < a) (hyb : y < b) :
      ψ ⟨a,trivial⟩ ⟨x,hxa⟩ = ψ ⟨b,trivial⟩ ⟨y,hyb⟩ := by subst b; subst y; rfl
  have inv (x : K) (hx : (e x).val < δ) : e.symm ⟨(e x).val,hx⟩ = x := e.symm_apply_apply x
  refine ⟨m,rfl,ψ,hr,fun a x => ?_,fun p hp => ?_⟩
  · simp only [m,addLast,lt_irrefl,dif_neg,Pi.neg_apply,v,transportOne,rowEquiv,Equiv.coe_fn_mk]
    simp only [dite_false,Pi.neg_apply,transportOne,rowEquiv,Equiv.coe_fn_mk]
    exact congrArg Neg.neg (oneeval _ _ _ _ (inv a _) (inv x.val _) _ _)
  · let h : (e p.height).val ≤ δ := (e p.height).prop.le
    let q : Approx J A := ⟨(e p.height).val,restrictTwo (Iic_subset_Iic.mpr h) m.rows,
      fun _ _ _ ha hb => m.coherent _ _ _ ha hb⟩
    refine ⟨q,⟨h,fun _ _ _ => rfl⟩,rfl,fun a b hab x => ?_⟩
    have eqn := congrFun (congrArg (fun f : Two (Iic p.height) A => f a b hab) (genericTwo_restrict high hd p hp)) x
    simp only [q,restrictTwo,m,addLast,dif_pos (show (e b.val).val < δ from (e b.val).prop),φ,transportTwo,
      rowEquiv,Equiv.coe_fn_mk]
    exact (twoeval _ _ _ _ _ _ (inv a.val _) (inv b.val _) (inv x.val _) _ _ _ _).trans eqn

end Threading
