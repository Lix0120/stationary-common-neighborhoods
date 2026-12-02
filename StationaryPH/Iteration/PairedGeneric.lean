import StationaryPH.Iteration.SecondLift
import StationaryPH.Iteration.QuotientGeneric

namespace Threading.Material
open Set FirstOrder Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
open scoped InitialSeg
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] (c : A ↪ ZFSet.{u})
private abbrev w := Approx.code (entryCoding (K := K) c)

/-- The entries of a bounded thread, in the row with last vertex κ. -/
def threadRows {h : K} (ψ : One (Iic h) A) := ZFSet.range fun i : (a : Iic h) × Iio a.1 =>
  tag (ordinalValue i.1.1) (ZFSet.range (ordinalValue (K := K))) (ordinalValue i.2.1) (c (-ψ i.1 i.2))

def pairedCode (p : Paired K A) := ZFSet.pair (w c p.condition) (threadRows c p.rows)

theorem row_mem {h : K} (ψ : One (Iic h) A) (a : Iic h) (x : Iio a.1) (z : A) :
    tag (ordinalValue a.1) (ZFSet.range (ordinalValue (K := K))) (ordinalValue x.1) (c (-z)) ∈ threadRows c ψ ↔ ψ a x = z := by
  rw [threadRows,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨a',ha'⟩,⟨x',hx'⟩⟩,he⟩
    obtain ⟨hp,hq⟩ := ZFSet.pair_inj.1 he
    obtain rfl := ordinalValue_injective (ZFSet.pair_inj.1 hp).1
    obtain rfl := ordinalValue_injective (ZFSet.pair_inj.1 hq).1
    exact neg_inj.mp (c.injective (ZFSet.pair_inj.1 hq).2)
  · intro h; exact ⟨⟨a,x⟩,congrArg (fun y => tag (ordinalValue a.1) _ (ordinalValue x.1) (c (-y))) h⟩

theorem pairedCode_injective : Function.Injective (pairedCode (K := K) c) := by
  rintro ⟨p,ψ,h⟩ ⟨q,χ,h'⟩ eq
  obtain ⟨hp,hr⟩ := ZFSet.pair_inj.1 eq
  obtain rfl := Approx.code_injective (entryCoding c) hp
  change threadRows c ψ = threadRows c χ at hr
  have he : ψ = χ := by
    funext a x
    exact (row_mem c ψ a x _).1 (hr ▸ (row_mem c χ a x _).2 rfl)
  subst χ; rfl

variable {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height) (gd : DirectedOn (· ≥ ·) G) (gu : IsUpperSet G)
abbrev ofThread (t : Thread (genericTwo G high)) : Paired K A := (genericQuotientIso high gd gu t).1

def pairedFilter (T : Set (Thread (genericTwo G high))) := ofThread high gd gu '' T

omit [WellFoundedLT K] in
private theorem restrictCondition (p : Approx K A) (hp : p ∈ G) :
    (⟨p.height,restrictTwo (subset_univ _) (genericTwo G high),fun _ _ _ h k => genericTwo_coherent high gd _ _ _ h k⟩ : Approx K A) = p := by
  have h := genericTwo_restrict high gd p hp
  have he (a b : Iic p.height) (hab : a.1 < b.1) := congrArg (fun φ : Two (Iic p.height) A => φ a b hab) h
  exact le_antisymm (Approx.Extends.mk le_rfl he) (Approx.Extends.mk le_rfl (fun a b hab => (he a b hab).symm))

private def cut {Φ : Threading.Total K A} (t : Thread Φ) (a : K) (ha : a ≤ t.height) : Thread Φ :=
  ⟨a,restrictOne (Iic_subset_Iic.2 ha) t.rows,fun i j h => t.thread ⟨i.1,i.2.trans ha⟩ ⟨j.1,j.2.trans ha⟩ h⟩

omit [WellFoundedLT K] in
theorem image_pairedFilter {T : Set (Thread (genericTwo G high))} (tu : IsUpperSet T) (th : ∀ a, ∃ t ∈ T, a ≤ t.height) :
    Paired.condition '' pairedFilter high gd gu T = G := by
  ext p
  constructor
  · rintro ⟨_,⟨t,_,rfl⟩,rfl⟩
    exact (genericQuotientIso high gd gu t).2
  · intro hp
    obtain ⟨t,ht,hle⟩ := th p.height
    let s := cut t p.height hle
    have hs : t ≤ s := ⟨hle,fun _ => rfl⟩
    exact ⟨_,⟨s,tu hs ht,rfl⟩,restrictCondition high gd p hp⟩

theorem lastCode_eq_rows {J : Type u} [LinearOrder J] [WellFoundedLT J] (e : K <i J) (t : Thread (genericTwo G high)) :
    lastCode e.orderIsoIio (entryCoding c) t = threadRows c t.rows := by
  unfold lastCode threadRows
  congr 1
  funext i
  change tag (ordinalValue (e i.1.1)) (ordinalValue e.top) (ordinalValue (e i.2.1)) (c (-t.rows i.1 i.2)) = _
  rw [← range_ordinalValue_principal e,ordinalValue_principal e,ordinalValue_principal e]

variable {V : Set ZFSet.{u}}

/-- Projection of the material filter h_D recovers both r and the last rows of h_T. -/
theorem reconstruct (W : ZFCMinus V) {T : Set (Thread (genericTwo G high))} (tu : IsUpperSet T)
    (th : ∀ a, ∃ t ∈ T, a ≤ t.height)
    (hD : subsetCode (pairedCode c) (pairedFilter high gd gu T) ∈ V) :
    subsetCode (w c) G ∈ V ∧ subsetCode (fun t : Thread (genericTwo G high) => threadRows c t.rows) T ∈ V := by
  let S := pairedFilter high gd gu T
  let f (i : S) := pairedCode c i.1
  have src : ZFSet.range f ∈ V := hD
  have h₁ := W.separationReplacement.image_mem src (.first .input)
  have h₂ := W.separationReplacement.image_mem src (.second .input)
  have eq₁ : ZFSet.range (fun i : S => firstCoord (f i)) = subsetCode (w c) (Paired.condition '' S) := by
    ext z; rw [ZFSet.mem_range,mem_subsetCode]
    simp only [f,pairedCode,firstCoord_pair,mem_image]
    exact ⟨fun ⟨i,he⟩ => ⟨_,⟨i.1,i.2,rfl⟩,he⟩,fun ⟨_,⟨i,hi,rfl⟩,he⟩ => ⟨⟨i,hi⟩,he⟩⟩
  have eq₂ : ZFSet.range (fun i : S => secondCoord (f i)) = subsetCode (fun t : Thread (genericTwo G high) => threadRows c t.rows) T := by
    ext z; rw [ZFSet.mem_range,mem_subsetCode]
    constructor
    · rintro ⟨⟨_,⟨t,ht,rfl⟩⟩,he⟩; exact ⟨t,ht,(secondCoord_pair _ _).symm.trans he⟩
    · rintro ⟨t,ht,rfl⟩; exact ⟨⟨_,⟨t,ht,rfl⟩⟩,secondCoord_pair _ _⟩
  exact ⟨image_pairedFilter high gd gu tu th ▸ eq₁ ▸ h₁,eq₂ ▸ h₂⟩

theorem paired_projection_mem (W : ZFCMinus V) (hD : ZFSet.range (pairedCode (K := K) c) ∈ V) :
    graph (pairedCode (K := K) c) (w c ∘ Paired.condition) ∈ V := by
  have h := W.separationReplacement.image_mem hD (Term.pair .input (.first .input))
  simpa only [pairedCode,firstCoord_pair,graph,Function.comp_def] using h

/-- The quotient is T(Φ), and r followed by a thread-generic gives a D-generic. -/
theorem paired_generic [OrderBot K] (W : ZFCMinus V) (r : ZFSet.range (w (K := K) c) ∈ V)
    (D : PosetIn V (pairedCode (K := K) c)) (g : GenericOver V (w c) G)
    {T : Set (Thread (genericTwo G high))} (Ht : GenericOver (extension V (w c) G) (pairedCode c ∘ ofThread high gd gu) T) :
    GenericOver V (pairedCode c) (pairedFilter high gd gu T) := by
  let e := genericQuotientIso high gd gu
  have hT := Projection.generic_iso (v := fun q : Projection.quotient Paired.condition G => pairedCode c q.1) e Ht
  have H := Projection.generic W (Approx.posetIn (entryCoding c) W r) D (Approx.code_injective _) (pairedCode_injective c)
    Paired.condition Paired.projection_mono (paired_projection_mem c W D.carrier)
    (fun s p h => by obtain ⟨d,hd,eq⟩ := s.projection_lift p h; exact ⟨d,hd,eq.le⟩) g hT
  simpa only [Set.image_image,Function.comp_def,ofThread] using H

end
end Threading.Material
