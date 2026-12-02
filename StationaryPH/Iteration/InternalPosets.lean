import StationaryPH.Iteration.HereditaryConditions
import StationaryPH.Iteration.PairedOrder

namespace Threading.Material
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

abbrev InternalApprox (M : Set ZFSet.{u}) (c : A ↪ ZFSet.{u}) :=
  {p : Approx κ.ord.toType A // p.code (entryCoding c) ∈ M}

abbrev InternalPaired (M : Set ZFSet.{u}) (c : A ↪ ZFSet.{u}) :=
  {p : Paired κ.ord.toType A // pairedCode c p ∈ M}

variable {M : Set ZFSet.{u}} (c : A ↪ ZFSet.{u})

theorem InternalApprox.range_code :
    ZFSet.range (fun p : InternalApprox (κ := κ) M c => p.1.code (entryCoding c)) = internalCarrier M κ c := by
  apply ZFSet.ext
  intro s
  rw [internalCarrier,ZFSet.mem_sep,ZFSet.mem_range,ZFSet.mem_range]
  exact ⟨fun ⟨p,e⟩ => ⟨⟨p.1,e⟩,e ▸ p.2⟩,fun ⟨⟨p,e⟩,h⟩ => ⟨⟨p,by change p.code (entryCoding c) = s at e; rw [e]; exact h⟩,e⟩⟩

def InternalApprox.orderTop [OrderBot κ.ord.toType] (W : ZFCMinus M) :
    OrderTop (InternalApprox (κ := κ) M c) where
  top := ⟨⊤,by rw [Approx.code_top]; exact W.empty_mem⟩
  le_top p := show p.1 ≤ ⊤ from le_top

def InternalPaired.projection (W : ZFCMinus M) (p : InternalPaired (κ := κ) M c) : InternalApprox (κ := κ) M c :=
  ⟨p.1.condition,by
    exact (coordinates_mem W.transitive (W.insert_mem p.2 W.empty_mem) (ZFSet.mem_singleton.2 rfl)).1⟩

theorem InternalPaired.projection_mono (W : ZFCMinus M) : Monotone (InternalPaired.projection (κ := κ) c W) :=
  fun _ _ h => h.condition

end
end Threading.Material
