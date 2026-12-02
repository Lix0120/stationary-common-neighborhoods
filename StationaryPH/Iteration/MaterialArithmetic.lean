import StationaryPH.Iteration.MaterialIteration

namespace Threading.GroupIn.Presentation
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
open scoped Classical
variable {V : Set ZFSet.{u}} {X Y : Type u}
variable (D : Presentation V X) (W : ZFCMinus V) (pw : HasPowerSet V)
abbrev NatTerm (f : X → ℕ) := D.TermOf (fun x => natCode (f x))

include W pw

theorem addTable : graph (prodCode nc.{u} nc) (fun t : N × N => natCode (t.1.down+t.2.down)) ∈ V := by
  let Q := naturals W
  apply Q.iterateTable W pw (fun x => ⟨x.down+1⟩) _ (fun n x => ⟨n+x.down⟩)
    (fun x => by cases x; simp) (fun n x => by simp [Nat.succ_add])
  exact W.termImage_mem Q.carrier (.pair .input (.insert .input .input))

theorem addTerm {f g : X → ℕ} (tf : D.NatTerm f) (tg : D.NatTerm g) : D.NatTerm (fun x => f x+g x) := by
  let a := graph (prodCode nc.{u} nc) (fun t : N × N => natCode (t.1.down+t.2.down))
  have h := (Term.param (show a ∈ V from addTable W pw)).app (tf.pair tg)
  have eq (x : X) : valueAt a (ZFSet.pair (natCode (f x)) (natCode (g x))) = natCode (f x+g x) :=
    valueAt_graph (f := fun t : N.{u} × N.{u} => natCode (t.1.down+t.2.down))
      (prodCode_injective (naturals W).code.injective (naturals W).code.injective) (⟨f x⟩,⟨g x⟩)
  simpa only [eq] using h

theorem mulTable : graph (prodCode nc.{u} nc) (fun t : N × N => natCode (t.1.down*t.2.down)) ∈ V := by
  let Q := naturals W
  let P := Q.prod Q W
  let f (x : N.{u} × N.{u}) := (x.1,(⟨x.1.down+x.2.down⟩ : N.{u}))
  have hm : graph P.code (P.code ∘ f) ∈ V :=
    W.termImage_mem P.carrier (.pair .input ((Q.left Q W).pair (P.addTerm W pw (Q.left Q W) (Q.right Q W))))
  let g (n : ℕ) (x : N.{u} × N.{u}) := (x.1,(⟨n*x.1.down+x.2.down⟩ : N.{u}))
  have rec := P.iterateTable W pw f hm g (fun x => by simp [g]) (fun n x => by simp [f,g,Nat.succ_mul]; omega)
  have val := ((Term.param rec).app ((Q.left Q W).pair ((Q.right Q W).pair (.param (nat_mem W 0))))).second
  have eq (t : N.{u} × N.{u}) :
      valueAt (graph (prodCode nc P.code) (fun t : N × (N × N) => P.code (g t.1.down t.2)))
        (ZFSet.pair (nc t.1) (ZFSet.pair (nc t.2) (natCode 0))) =
        P.code (g t.1.down (t.2,⟨0⟩)) :=
    valueAt_graph (f := fun t : N.{u} × (N × N) => P.code (g t.1.down t.2))
      (prodCode_injective Q.code.injective P.code.injective) (t.1,(t.2,⟨0⟩))
  have v : P.NatTerm (fun t => t.1.down*t.2.down) := by
    change Term V P.code (fun x => secondCoord (valueAt (graph (prodCode nc P.code)
      (fun t : N × (N × N) => P.code (g t.1.down t.2))) (ZFSet.pair (nc x.1) (ZFSet.pair (nc x.2) (natCode 0))))) at val
    simp_rw [eq] at val
    simpa only [P,prod_code,secondCoord_pair,g,Nat.add_zero,Q,naturals_code] using val
  exact W.termImage_mem P.carrier (.pair .input v)

theorem mulTerm {f g : X → ℕ} (tf : D.NatTerm f) (tg : D.NatTerm g) : D.NatTerm (fun x => f x*g x) := by
  let a := graph (prodCode nc.{u} nc) (fun t : N × N => natCode (t.1.down*t.2.down))
  have h := (Term.param (show a ∈ V from mulTable W pw)).app (tf.pair tg)
  have eq (x : X) : valueAt a (ZFSet.pair (natCode (f x)) (natCode (g x))) = natCode (f x*g x) :=
    valueAt_graph (f := fun t : N.{u} × N.{u} => natCode (t.1.down*t.2.down))
      (prodCode_injective (naturals W).code.injective (naturals W).code.injective) (⟨f x⟩,⟨g x⟩)
  simpa only [eq] using h

omit pw in
theorem eqNat {f g : X → ℕ} (tf : D.NatTerm f) (tg : D.NatTerm g) : D.Pred (fun x => f x = g x) := by
  simpa only [Coding.natCode_injective.eq_iff] using D.eqPred W tf tg

omit pw in
theorem ltNat {f g : X → ℕ} (tf : D.NatTerm f) (tg : D.NatTerm g) : D.Pred (fun x => f x < g x) := by
  have h (a b : ℕ) : natCode.{u} a ∈ natCode b ↔ a < b := by
    rw [mem_natCode_iff]
    exact ⟨fun ⟨i,hi⟩ => Coding.natCode_injective hi ▸ i.2,fun e => ⟨⟨a,e⟩,rfl⟩⟩
  simpa only [h] using D.memPred W tf tg

theorem dvdNat {f g : X → ℕ} (tf : D.NatTerm f) (tg : D.NatTerm g) : D.Pred (fun x => f x ∣ g x) := by
  let Q := naturals W
  let K := D.prod Q W
  have t₁ : K.NatTerm (fun x => f x.1) := tf.subst Prod.fst (D.left Q W)
  have t₂ : K.NatTerm (fun x => g x.1) := tg.subst Prod.fst (D.left Q W)
  have h := D.exPred Q W (K.eqNat W t₂ (K.mulTerm W pw t₁ (D.right Q W)))
  have eq (x : X) : (∃ i : N.{u}, g x = f x*i.down) ↔ f x ∣ g x :=
    ⟨fun ⟨i,e⟩ => ⟨i.down,e⟩,fun ⟨i,e⟩ => ⟨⟨i⟩,e⟩⟩
  simpa only [eq] using h

theorem primeNat {f : X → ℕ} (tf : D.NatTerm f) : D.Pred (fun x => (f x).Prime) := by
  let Q := naturals W
  let K := D.prod Q W
  have t₁ : K.NatTerm (fun x => f x.1) := tf.subst Prod.fst (D.left Q W)
  have t₂ : K.NatTerm (fun x => x.2.down) := D.right Q W
  have d := K.dvdNat W pw t₂ t₁
  have one := K.eqNat W t₂ (.param (nat_mem W 1))
  have same := K.eqNat W t₂ t₁
  have all := D.allPred Q W (K.orPred W (K.notPred W d) (K.orPred W one same))
  have two := D.notPred W (D.ltNat W tf (.param (nat_mem W 2)))
  have h := D.andPred W two all
  have eq (x : X) : (¬ f x < 2) ∧ (∀ y : N.{u}, ¬y.down ∣ f x ∨ y.down = 1 ∨ y.down = f x) ↔ (f x).Prime := by
    rw [Nat.prime_def,not_lt]
    exact and_congr_right fun _ => ⟨fun h m hm => (h ⟨m⟩).resolve_left (not_not_intro hm),
      fun h y => Classical.or_iff_not_imp_left.2 fun hn => h _ (not_not.1 hn)⟩
  simpa only [eq] using h

end
end Threading.GroupIn.Presentation
