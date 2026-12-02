import StationaryPH.Threading.Separative

namespace Threading

open Set Cardinal
universe u
variable {K : Type u} [LinearOrder K] {A : Type u} [AddCommGroup A]

private abbrev RowIndex (a : K) := (Iic a × Iic a) ⊕ (Iic a × Iic a × Iic a)

private def code (p : Paired K A) : Σ a : K, RowIndex a → A :=
  ⟨p.condition.height, fun t => match t with
    | .inl (x,a) => if h : x.val < a.val then p.rows a ⟨x.val,h⟩ else 0
    | .inr (x,a,b) => if h : x.val < a.val ∧ a.val < b.val then p.condition.rows a b h.2 ⟨x.val,h.1⟩ else 0⟩

private theorem code_injective : Function.Injective (code (A := A) (K := K)) := by
  rintro ⟨⟨a,φ,hφ⟩,ψ,hψ⟩ ⟨⟨b,χ,hχ⟩,τ,hτ⟩ h
  have hab : a = b := congrArg Sigma.fst h
  subst b
  have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have h₁ : ψ = τ := by
    funext i ξ
    let x : Iic a := ⟨ξ.val,ξ.prop.le.trans i.prop⟩
    have hl : x.val < i.val := ξ.prop
    exact (show _ from (by simpa only [code,dif_pos hl] using congrFun he (Sum.inl (x,i))))
  have h₂ : φ = χ := by
    funext i j hij ξ
    let x : Iic a := ⟨ξ.val,ξ.prop.le.trans i.prop⟩
    have hl : x.val < i.val ∧ i.val < j.val := ⟨ξ.prop,hij⟩
    simpa only [code,dif_pos hl] using congrFun he (Sum.inr (x,i,j))
  subst χ
  subst τ
  rfl

/-- The equal-height poset has cardinal κ when κ^{<κ}=κ and the coefficient group has size at most κ. -/
theorem Paired.cardinal {κ : Cardinal.{u}} (hu : ℵ₀ < κ) (hp : κ ^< κ ≤ κ) (hA : #A ≤ κ) :
    #(Paired κ.ord.toType A) = κ := by
  have hi (a : κ.ord.toType) : #(RowIndex a) < κ := by
    have h := Extraction.mk_Iic_lt hu a
    simp only [RowIndex,mk_sum,mk_prod,lift_id]
    exact add_lt_of_lt hu.le (mul_lt_of_lt hu.le h h) (mul_lt_of_lt hu.le h (mul_lt_of_lt hu.le h h))
  apply le_antisymm
  · apply (mk_le_of_injective code_injective).trans
    rw [mk_sigma]
    calc
      _ ≤ sum (fun _ : κ.ord.toType => κ) := sum_le_sum _ _ fun a => by
        simp only [mk_arrow,lift_id]
        exact ((Cardinal.power_le_power_right hA).trans (Cardinal.le_powerlt κ (hi a))).trans hp
      _ = κ := by simp [sum_const',mul_eq_self hu.le]
  · let z (a : κ.ord.toType) : Paired κ.ord.toType A :=
      ⟨⟨a,fun _ _ _ => 0,fun _ _ _ _ _ => by simp⟩,fun _ => 0,fun _ _ _ => by simp⟩
    have hz : Function.Injective z := fun _ _ h => congrArg (fun p : Paired κ.ord.toType A => p.condition.height) h
    simpa using mk_le_of_injective hz

end Threading
