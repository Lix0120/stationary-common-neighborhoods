import StationaryPH.Square.JensenQ

namespace Square.Jensen.Hull
open Set FirstOrder Forcing Forcing.SetFormula
universe u
noncomputable section

/-- Collapsing the range of an elementary embedding of a transitive set
recovers every element of its domain. -/
theorem collapse_range {S W : Set ZFSet.{u}} (tr : Transitive S) (j : S ↪ₑ[setLanguage] W) (x : S) :
    collapse (Set.range (fun t : S => (j t).1)) (j x).1 = x.1 := by
  obtain ⟨x,hx⟩ := x
  induction x using ZFSet.inductionOn with
  | h x ih =>
    apply ZFSet.ext; intro z
    rw [mem_collapse]
    constructor
    · rintro ⟨y,hy,⟨t,rfl⟩,e⟩
      have h : t.1 ∈ x := (j.map_formula (isMem (0 : Fin 2) 1) ![t,⟨x,hx⟩]).1 hy
      have eq : t.1 = z := (ih t.1 h t.2).symm.trans e
      exact eq ▸ h
    · intro hz
      let t : S := ⟨z,tr hx hz⟩
      exact ⟨(j t).1,(j.map_formula (isMem (0 : Fin 2) 1) ![t,⟨x,hx⟩]).2 hz,⟨t,rfl⟩,ih z hz t.2⟩

theorem eq_of_range {S W : Set ZFSet.{u}} (tr : Transitive S) {j k : S ↪ₑ[setLanguage] W}
    (e : Set.range (fun x : S => (j x).1) = Set.range (fun x : S => (k x).1)) : j = k := by
  ext1 x
  have h : (j x).1 ∈ Set.range (fun x : S => (k x).1) := e ▸ Set.mem_range_self x
  obtain ⟨y,hy⟩ := h
  have eq : x.1 = y.1 := (collapse_range tr j x).symm.trans ((congrArg₂ collapse e hy.symm).trans (collapse_range tr k y))
  exact Subtype.ext (hy.symm.trans (congrArg (fun z : S => (k z).1) (Subtype.ext eq).symm))

end
end Square.Jensen.Hull
