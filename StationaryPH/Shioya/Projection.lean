import StationaryPH.Forcing.NameProjection

namespace Shioya
open Set Cardinal Forcing
universe u
variable {κ : Cardinal.{u}} {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- Infima of descending well-ordered sequences of size < κ. The empty sequence has the top element as its infimum. -/
def CompletelyClosed (κ : Cardinal.{u}) (P : Type u) [PartialOrder P] : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], #I < κ →
    ∀ f : I → P, Antitone f → ∃ p, IsGLB (range f) p

def Closed (κ : Cardinal.{u}) (D : Set P) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], #I < κ →
    ∀ f : I → P, Antitone f → (∀ i, f i ∈ D) → ∀ p, IsGLB (range f) p → p ∈ D

def Dense (D : Set P) : Prop := ∀ p : P, ∃ d ∈ D, d ≤ p

/-- A κ-continuous forcing projection on a κ-closed dense domain. -/
structure Projection (κ : Cardinal.{u}) (P Q : Type u) [PartialOrder P] [PartialOrder Q] where
  dom : Set P
  dense : Dense dom
  closed : Closed κ dom
  toProjection : ForcingProjection dom Q
  denseRange : ∀ q : Q, ∃ d, toProjection.map d ≤ q
  continuous : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], #I < κ →
    ∀ (f : I → dom), Antitone f → ∀ d : dom, IsGLB (range fun i => (f i).val) d.val →
      IsGLB (range fun i => toProjection.map (f i)) (toProjection.map d)

namespace Projection
variable (π : Projection κ P Q)

abbrev map := π.toProjection.map

def preimage (E : Set Q) : Set P := {p | ∃ hd : p ∈ π.dom, π.map ⟨p,hd⟩ ∈ E}

theorem preimage_closed {E : Set Q} (hc : Closed κ E) : Closed κ (π.preimage E) := by
  intro I _ _ small f anti mem p glb
  let g (i : I) : π.dom := ⟨f i,(mem i).choose⟩
  have hm := π.closed I small f anti (fun i => (g i).prop) p glb
  exact ⟨hm,hc I small (fun i => π.map (g i)) (fun _ _ h => π.toProjection.mono (anti h))
    (fun i => (mem i).choose_spec) _ (π.continuous I small g anti ⟨p,hm⟩ glb)⟩

/-- Eskew–Hayut, Lemma 9. The two descending sequences have the same image infimum. -/
theorem preimage_dense (hu : ℵ₀ < κ) (complete : CompletelyClosed κ P) {E : Set Q}
    (hc : Closed κ E) (hd : Dense E) : Dense (π.preimage E) := by
  classical
  intro p
  obtain ⟨d,md,dp⟩ := π.dense p
  choose e he e_le using fun s : π.dom => hd (π.map s)
  choose next below image_le using fun s : π.dom => π.toProjection.lift s (e s) (e_le s)
  let a : ℕ → π.dom := Nat.rec ⟨d,md⟩ (fun _ s => next s)
  have anti : Antitone a := antitone_nat_of_succ_le fun n => below (a n)
  let I := ULift.{u} ℕ
  letI : WellFoundedLT I := ⟨InvImage.wf ULift.down Nat.lt_wfRel.wf⟩
  have small : #I < κ := by simpa [I] using hu
  let f (i : I) := a i.down
  have af : Antitone f := fun _ _ hij => anti hij
  obtain ⟨b,hb⟩ := complete I small (fun i => (f i).val) af
  have mb := π.closed I small _ af (fun i => (f i).prop) b hb
  let s : π.dom := ⟨b,mb⟩
  have hs := π.continuous I small f af s hb
  have lower (n : ℕ) : π.map s ≤ π.map (a n) := hs.1 ⟨ULift.up n,rfl⟩
  have inter : IsGLB (range fun i : I => e (f i)) (π.map s) := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact (lower (i.down + 1)).trans (image_le (f i))
    · intro q hq
      apply hs.2
      rintro _ ⟨i,rfl⟩
      exact (hq ⟨i,rfl⟩).trans (e_le (f i))
  have ae : Antitone (fun i : I => e (f i)) := by
    intro i j hij
    rcases eq_or_lt_of_le (show i.down ≤ j.down from hij) with h | h
    · cases i; cases j; cases h; exact le_rfl
    · exact (e_le (f j)).trans ((π.toProjection.mono (anti (Nat.succ_le_of_lt h))).trans (image_le (f i)))
  exact ⟨b,⟨mb,hc I small _ ae (fun i => he (f i)) _ inter⟩,(hb.1 ⟨ULift.up 0,rfl⟩).trans dp⟩

def id (κ : Cardinal.{u}) (P : Type u) [PartialOrder P] : Projection κ P P where
  dom := univ
  dense p := ⟨p,trivial,le_rfl⟩
  closed := fun _ _ _ _ _ _ _ _ _ => trivial
  toProjection := ⟨Subtype.val,fun _ _ h => h,fun _ q h => ⟨⟨q,trivial⟩,h,le_rfl⟩⟩
  denseRange q := ⟨⟨q,trivial⟩,le_rfl⟩
  continuous := fun _ _ _ _ _ _ _ h => h

/-- Eskew–Hayut, Lemma 10. -/
noncomputable def comp (ψ : Projection κ Q R) (hu : ℵ₀ < κ) (complete : CompletelyClosed κ P) :
    Projection κ P R := by
  let D := π.preimage ψ.dom
  have dense : Dense D := π.preimage_dense hu complete ψ.closed ψ.dense
  let fst (d : D) : π.dom := ⟨d.val,d.prop.choose⟩
  let snd (d : D) : ψ.dom := ⟨π.map (fst d),d.prop.choose_spec⟩
  have ms : Monotone snd := fun _ _ h => π.toProjection.mono (show fst _ ≤ fst _ from h)
  refine ⟨D,dense,π.preimage_closed ψ.closed,
    ⟨fun d => ψ.map (snd d),ψ.toProjection.mono.comp ms,?_⟩,?_,?_⟩
  · intro d r hr
    obtain ⟨q,hq,qr⟩ := ψ.toProjection.lift (snd d) r hr
    obtain ⟨x,hx,xq⟩ := π.toProjection.lift (fst d) q.val hq
    obtain ⟨z,mz,zx⟩ := dense x.val
    have h : snd ⟨z,mz⟩ ≤ q := (π.toProjection.mono (show fst ⟨z,mz⟩ ≤ x from zx)).trans xq
    exact ⟨⟨z,mz⟩,zx.trans hx,(ψ.toProjection.mono h).trans qr⟩
  · intro r
    obtain ⟨q,qr⟩ := ψ.denseRange r
    obtain ⟨x,xq⟩ := π.denseRange q.val
    obtain ⟨z,mz,zx⟩ := dense x.val
    have h : snd ⟨z,mz⟩ ≤ q := (π.toProjection.mono (show fst ⟨z,mz⟩ ≤ x from zx)).trans xq
    exact ⟨⟨z,mz⟩,(ψ.toProjection.mono h).trans qr⟩
  · intro I _ _ small f af d glb
    exact ψ.continuous I small (fun i => snd (f i)) (fun _ _ h => ms (af h)) (snd d)
      (π.continuous I small (fun i => fst (f i)) (fun _ _ h => af h) (fst d) glb)

end Projection
end Shioya
