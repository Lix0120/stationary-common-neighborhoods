import StationaryPH.Threading.Cardinal
import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Threading

open Set Filter
universe u v w
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {B : Type w} [AddCommGroup B] {D : Set K}

def mapTwo (g : A → B) (φ : Two D A) : Two D B := fun a b hab x => g (φ a b hab x)

theorem TwoCoherent.map (g : A →+ B) {φ : Two D A} (h : TwoCoherent φ) : TwoCoherent (mapTwo g φ) := by
  intro a b c hab hbc
  have he : ∀ᶠ x in cofinite, φ a c (hab.trans hbc) x = res hab.le (φ b c hbc) x + φ a b hab x := Germ.coe_eq.mp (h a b c hab hbc)
  apply Germ.coe_eq.mpr
  filter_upwards [he] with x hx
  simpa only [map_add] using congrArg g hx

private def pairTwo (φ : Two D A) (χ : Two D B) : Two D (A × B) :=
  fun a b hab ξ => (φ a b hab ξ,χ a b hab ξ)

private theorem pairTwo_coherent {φ : Two D A} {χ : Two D B} (hφ : TwoCoherent φ) (hχ : TwoCoherent χ) :
    TwoCoherent (pairTwo φ χ) := by
  intro a b c hab hbc
  have hx : ∀ᶠ x in cofinite, φ a c (hab.trans hbc) x = res hab.le (φ b c hbc) x + φ a b hab x := Germ.coe_eq.mp (hφ a b c hab hbc)
  have hy : ∀ᶠ x in cofinite, χ a c (hab.trans hbc) x = res hab.le (χ b c hbc) x + χ a b hab x := Germ.coe_eq.mp (hχ a b c hab hbc)
  apply Germ.coe_eq.mpr
  filter_upwards [hx,hy] with x hx hy
  exact Prod.ext hx hy

private def proj (g : A →+ B) (p : Approx K A) : Approx K B := ⟨p.height,mapTwo g p.rows,p.coherent.map g⟩

/-- The first coordinate of a pair with equal heights determines the common height. -/
abbrev EqualHeight (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] (B : Type w) [AddCommGroup B] :=
  {p : Approx K A × Approx K B // p.1.height = p.2.height}

private def pairAtHeight (p : EqualHeight K A B) : Approx K (A × B) := by
  obtain ⟨⟨⟨η,φ,hφ⟩,⟨γ,χ,hχ⟩⟩,he⟩ := p
  change η = γ at he
  subst γ
  exact ⟨η,pairTwo φ χ,pairTwo_coherent hφ hχ⟩

/-- The equal-height suborder in the proof of Lemma 7.5. -/
def Approx.productIso : Approx K (A × B) ≃o EqualHeight K A B := by
  let f (p : Approx K (A × B)) : EqualHeight K A B := ⟨(proj (AddMonoidHom.fst A B) p,proj (AddMonoidHom.snd A B) p),rfl⟩
  refine { toFun := f, invFun := pairAtHeight, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }
  · rintro ⟨a,φ,hφ⟩
    rfl
  · rintro ⟨⟨⟨a,φ,hφ⟩,⟨b,χ,hχ⟩⟩,he⟩
    change a = b at he
    subst b
    rfl
  · intro p q
    constructor
    · rintro ⟨h₁,h₂⟩
      refine ⟨h₁.height,fun a b hab => ?_⟩
      funext ξ
      exact Prod.ext (congrFun (h₁.rows a b hab) ξ) (congrFun (h₂.rows a b hab) ξ)
    · intro h
      refine ⟨⟨h.height,fun a b hab => ?_⟩,⟨h.height,fun a b hab => ?_⟩⟩
      · exact congrArg (fun z : Row a.val (A × B) => fun ξ => (z ξ).1) (h.rows a b hab)
      · exact congrArg (fun z : Row a.val (A × B) => fun ξ => (z ξ).2) (h.rows a b hab)

theorem Approx.equalHeight_dense (p : Approx K A × Approx K B) : ∃ q : EqualHeight K A B, q.val ≤ p := by
  let η := max p.1.height p.2.height
  obtain ⟨φ,hφ,heφ⟩ := exists_coherent_extension (le_max_left p.1.height p.2.height) p.1.rows p.1.coherent
  obtain ⟨χ,hχ,heχ⟩ := exists_coherent_extension (le_max_right p.1.height p.2.height) p.2.rows p.2.coherent
  refine ⟨⟨(⟨η,φ,hφ⟩,⟨η,χ,hχ⟩),rfl⟩,⟨le_max_left _ _,fun a b h => ?_⟩,⟨le_max_right _ _,fun a b h => ?_⟩⟩
  · exact congrArg (fun f : Two (Iic p.1.height) A => f a b h) heφ
  · exact congrArg (fun f : Two (Iic p.2.height) B => f a b h) heχ

/-- An injection of coefficient groups reflects triviality of a two-family. -/
theorem triviality_of_map (f : A →+ B) (hf : Function.Injective f) (φ : Two D A)
    (ψ : One D B) (ht : Trivializes (mapTwo f φ) ψ) : ∃ ψ' : One D A, Trivializes φ ψ' := by
  classical
  let q := QuotientAddGroup.mk' f.range
  let r (b : B) := Function.invFun q (q b)
  have hr (b : B) : q (r b) = q b := Function.rightInverse_invFun (QuotientAddGroup.mk'_surjective _) _
  have hmem (b : B) : b - r b ∈ f.range := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q (b - r b) = 0
    rw [map_sub,hr,sub_self]
  let ρ (b : B) := Function.invFun f (b-r b)
  have hρ (b : B) : f (ρ b) = b-r b := Function.invFun_eq (hmem b)
  refine ⟨fun a ξ => ρ (ψ a ξ),?_⟩
  intro a b hab
  have he : ∀ᶠ x in cofinite, f (φ a b hab x) = res hab.le (ψ b) x - ψ a x := Germ.coe_eq.mp (ht a b hab)
  apply Germ.coe_eq.mpr
  filter_upwards [he] with x hx
  let y := res hab.le (ψ b) x
  let z := ψ a x
  have hq : q y = q z := by
    apply sub_eq_zero.mp
    rw [← map_sub,← show f (φ a b hab x) = y-z from hx]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  have heq : r y = r z := congrArg (Function.invFun q) hq
  change φ a b hab x = ρ y - ρ z
  apply hf
  rw [map_sub,hρ,hρ,heq,hx]
  change y-z = y-r z-(z-r z)
  abel

end Threading
