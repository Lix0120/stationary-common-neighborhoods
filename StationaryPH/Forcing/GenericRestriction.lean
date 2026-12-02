import StationaryPH.Forcing.Lift

namespace Forcing
open Set SetFormula
universe u
variable {M N : Set ZFSet.{u}} {P : Type u} [Preorder P]

theorem GenericOver.of_subset {w : P → ZFSet.{u}} {G : Set P} (g : GenericOver N w G) (sub : M ⊆ N) : GenericOver M w G :=
  ⟨g.up,g.dir,fun D hD => g.meets D (sub hD)⟩

theorem SetFormula.PosetIn.of_subset {w : P → ZFSet.{u}} (p : PosetIn M w) (sub : M ⊆ N) : PosetIn N w :=
  ⟨fun x => sub (p.conditions x),sub p.carrier,sub p.order⟩

end Forcing
