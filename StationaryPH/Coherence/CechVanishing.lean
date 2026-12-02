import StationaryPH.Coherence.CoverCech
import StationaryPH.Coherence.CechSubdivision

namespace Coherence.CoverCech
open Set Order Filter Topology OrdinalCovers CanonicalSections Chains
universe u v w
noncomputable section
variable {K : Type u} [LinearOrder K] [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K]
    [TopologicalSpace K] [OrderTopology K] {A : Type v} [AddCommGroup A] {I : Type w} {m n : ℕ}

omit [AddCommGroup A] in
theorem val_congr {X : Type*} [TopologicalSpace X] {U : Cover X I} (φ : Cochains U A m)
    {a b : Raw I m} (h : a = b) (x : X) (ha : x ∈ intersection U a) (hb : x ∈ intersection U b) :
    φ a ⟨x,ha⟩ = φ b ⟨x,hb⟩ := by subst b; rfl

omit [AddCommGroup A] in
theorem local_eval {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U : Cover X I}
    (φ : Cochains U A m) (q : Y → X) (hq : Continuous q) (r : Y → Raw I m)
    (hr : ∀ j, IsLocallyConstant (fun y => r y j)) (h : ∀ y, q y ∈ intersection U (r y)) :
    IsLocallyConstant (fun y => φ (r y) ⟨q y,h y⟩) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have same : ∀ᶠ y in 𝓝 x, r y = r x := by
    filter_upwards [(Filter.eventually_all.2 (fun j => (hr j).eventually_eq x))] with y hy
    exact funext hy
  obtain ⟨O,hO,hx,ho⟩ := (φ (r x)).isLocallyConstant.exists_open ⟨q x,h x⟩
  obtain ⟨S,hS,rfl⟩ := isOpen_induced_iff.1 hO
  filter_upwards [same,(hS.preimage hq).mem_nhds (show q x ∈ S from hx)] with y hy hS'
  have hmem : q y ∈ intersection U (r x) := hy ▸ h y
  exact (val_congr φ hy (q y) _ hmem).trans (ho ⟨q y,hmem⟩ hS')

def low (s : Raw K (m+1)) := Finset.univ.inf' Finset.univ_nonempty s

omit [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K] [TopologicalSpace K] [OrderTopology K] in
theorem low_le (s : Raw K (m+1)) (j) : low s ≤ s j := Finset.inf'_le s (Finset.mem_univ j)

variable {U : Cover K I}
variable (F : K → LocallyConstant K I) (hF : ∀ b x, x ≤ b → x ∈ U.obj (F b x))

/-- Restriction of a cochain along locally constant choices on compact initial intervals. -/
def onProjection {J : Type*} (p : J → K) (F : J → LocallyConstant K I)
    (hF : ∀ j x, x ≤ p j → x ∈ U.obj (F j x)) (φ : Cochains U A (m+1)) (s : Raw J (m+1)) : LocallyConstant K A :=
  let q (x : K) := min x (low (p ∘ s))
  let r (x : K) (j : Fin (m+1)) := F (s j) (q x)
  let h (x : K) (j : Fin (m+1)) := hF (s j) (q x) ((min_le_right _ _).trans (low_le (p ∘ s) j))
  ⟨fun x => φ (r x) ⟨q x,h x⟩,local_eval φ q (continuous_id.min continuous_const) r
    (fun j => (F (s j)).isLocallyConstant.comp_continuous (continuous_id.min continuous_const)) h⟩

omit [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K] [AddCommGroup A] in
theorem onProjection_apply {J : Type*} (p : J → K) (F : J → LocallyConstant K I)
    (hF : ∀ j x, x ≤ p j → x ∈ U.obj (F j x)) (φ : Cochains U A (m+1)) (s : Raw J (m+1)) (x : K)
    (h : ∀ j, x ≤ p (s j)) : onProjection p F hF φ s x = φ (fun j => F (s j) x) ⟨x,fun j => hF _ _ (h j)⟩ := by
  have he : min x (low (p ∘ s)) = x := min_eq_left ((Finset.le_inf'_iff _ (p ∘ s)).2 (fun j _ => h j))
  let v (y : K) (h : ∀ j, y ≤ p (s j)) := φ (fun j => F (s j) y) ⟨y,fun j => hF _ _ (h j)⟩
  exact (show ∀ z (hz : z = x) (hh : ∀ j, z ≤ p (s j)), v z hh = v x h from
    fun z hz hh => by subst z; rfl) _ he (fun j => (min_le_right _ _).trans (low_le (p ∘ s) j))

def onInitial (φ : Cochains U A (m+1)) : Rows K A (m+1) := onProjection id F hF φ

omit [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K] [AddCommGroup A] in
theorem onInitial_apply (φ : Cochains U A (m+1)) (s : Raw K (m+1)) (x : K) (h : ∀ j, x ≤ s j) :
    onInitial F hF φ s x = φ (fun j => F (s j) x) ⟨x,fun j => hF _ _ (h j)⟩ :=
  onProjection_apply id F hF φ s x h

omit [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K] in
theorem closed_onInitial (φ : Cochains U A (m+1)) (h : differential φ = 0) :
    Closed (onInitial F hF φ) := by
  intro s x hs
  let t (j : Fin (m+2)) := F (s j) x
  let y : intersection U t := ⟨x,fun j => hF _ _ (hs j)⟩
  have e := congrArg (fun ψ : Cochains U A (m+2) => ψ t y) h
  change differential φ t y = 0 at e
  rw [differential_apply] at e
  apply Eq.trans _ e
  apply Finset.sum_congr rfl; intro j _
  exact congrArg ((-1 : ℤ)^j.val • ·) (onInitial_apply F hF φ (erase s j) x (fun k => hs _))

private def partitionCover (F : K → LocallyConstant K I) : Cover K (K × I) where
  obj p := Iic p.1 ∩ {x | F p.1 x = p.2}
  isOpen p := (isOpen_initial p.1).inter ((F p.1).isLocallyConstant.isOpen_fiber _)
  covers x := ⟨(x,F x x),le_rfl,rfl⟩

private def partitionRefinement : Refines (partitionCover F) U where
  ind := Prod.snd
  sub _ x hx := hx.2 ▸ hF _ x hx.1

/-- Every closed cochain of locally constant functions becomes a coboundary on an open refinement. -/
theorem exact_on_refinement (hPH : Partition.PH K (n+1) ℕ) (U : Cover K I)
    (φ : Cochains U A (n+2)) (closed : differential φ = 0) :
    ∃ (W : Cover K (K × I)) (r : Refines W U) (ψ : Cochains W A (n+1)), differential ψ = pull r φ := by
  choose F hF using bounded_selection U
  let W := partitionCover F
  let r := partitionRefinement F hF
  let Φ := onInitial F hF φ
  obtain ⟨Ψ,hΨ⟩ := primitive hPH Φ (closed_onInitial F hF φ closed)
  let ψ : Cochains W A (n+1) := fun s => (Ψ (fun j => (s j).1)).comap ⟨Subtype.val,continuous_subtype_val⟩
  refine ⟨W,r,ψ,?_⟩
  funext s; ext x
  let t (j : Fin (n+2)) := (s j).1
  have hx (j) : x.1 ≤ t j := (x.2 j).1
  rw [differential_apply]
  apply (hΨ t x.1 hx).trans
  apply (onInitial_apply F hF φ t x.1 hx).trans
  exact val_congr φ (funext (fun j => (x.2 j).2)) x.1 _ _

/-- Theorem 6.6. Under PH in positive degree, the Čech cohomology of the ordinal with
the sheaf of locally constant A-valued functions vanishes. -/
theorem subsingleton_of_ph (hPH : Partition.PH K (n+1) ℕ) :
    Subsingleton (cohomology.{u,v,u} K A (n+1)) := by
  apply subsingleton_of_refinement
  intro z
  obtain ⟨W,r,ψ,h⟩ := exact_on_refinement hPH z.cover z.val z.closed
  exact ⟨K × z.index,W,r,ψ,h⟩

/-- Čech cohomology of an ordinal with its order topology and locally constant coefficients. -/
abbrev ordinalCohomology (δ : Ordinal.{u}) (A : Type v) [AddCommGroup A] (d : ℕ) :=
  letI := Preorder.topology δ.toType
  cohomology.{u,v,u} δ.toType A d

/-- The ordinal form of the Čech conclusion in Theorem 6.6. -/
theorem ordinal_subsingleton_of_ph {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hPH : Partition.PH κ.ord.toType (n+1) ℕ) : Subsingleton (ordinalCohomology κ.ord A (n+1)) := by
  letI := Cardinal.toTypeOrderBot (Cardinal.aleph0_pos.trans_le hκ).ne'
  letI := Cardinal.noMaxOrder hκ
  letI := Preorder.topology κ.ord.toType
  haveI : OrderTopology κ.ord.toType := ⟨rfl⟩
  exact subsingleton_of_ph hPH

end
end Coherence.CoverCech
