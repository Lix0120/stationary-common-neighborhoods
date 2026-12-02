import StationaryPH.Square.RudEmbedding
import StationaryPH.Square.JensenCondensation
import StationaryPH.Forcing.RegularPreservation

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

private theorem simple_app {ι : Type} (r i : ι) : Simple (fun v : ι → ZFSet.{u} => valueAt (v r) (v i)) := by
  let t : Term (Fin 2) := (Term.var 0).app (.var 1)
  let f : Fin 2 → ι := ![r,i]
  have he : (fun v : ι → ZFSet.{u} => (t.code id).eval (v ∘ f)) = (fun v => valueAt (v r) (v i)) := by
    funext v; simp only [Term.eval_code,t,Term.eval_app]; rfl
  exact he ▸ (t.code id).simple.map f

private theorem bounded_on {ι : Type} (g k d b : ι) : Bounded (fun v : ι → ZFSet.{u} =>
    ∀ i ∈ v d, valueAt (v g) i ∈ v k → valueAt (v g) i ∈ v b) := by
  exact Bounded.all d ((simple_mem (simple_app (some g) none) (simple_var (some k))).imp
    (simple_mem (simple_app (some g) none) (simple_var (some b))))

theorem bounded_regularValues {ι : Type} (g k : ι) : Bounded (fun v : ι → ZFSet.{u} =>
    ∀ d ∈ v k, ∃ b ∈ v k, ∀ i ∈ d, valueAt (v g) i ∈ v k → valueAt (v g) i ∈ b) := by
  exact Bounded.all k ((simple_var (some k)).exists_mem id (bounded_on (some (some g)) (some (some k)) (some none) none))

private theorem not_regular_iff {W : Set ZFSet.{u}} (hw : Transitive W) (k : W) :
    ¬ regularOrdinalF.Realize (fun _ => k) ↔ ∃ g : W,
      ¬ (∀ d ∈ k.1, ∃ b ∈ k.1, ∀ i ∈ d, valueAt g.1 i ∈ k.1 → valueAt g.1 i ∈ b) := by
  rw [realize_regularOrdinalF hw]; push_neg
  exact ⟨fun ⟨d,hd,g,h⟩ => ⟨g,d,hd,h⟩,fun ⟨g,d,hd,h⟩ => ⟨d,hd,g,h⟩⟩

/-- Regularity in the successor J-level is preserved and reflected by an
elementary embedding of the preceding levels (Jensen, §6). -/
theorem regular_in_succ_iff {α β : Ordinal.{u}}
    (j : (level α).toSet ↪ₑ[setLanguage] (level β).toSet) (k : (level α).toSet) :
    let ka : (level (Order.succ α)).toSet := ⟨k.1,level_mono (Order.le_succ α) k.2⟩
    let kb : (level (Order.succ β)).toSet := ⟨(j k).1,level_mono (Order.le_succ β) (j k).2⟩
    regularOrdinalF.Realize (fun _ => kb) ↔ regularOrdinalF.Realize (fun _ => ka) := by
  dsimp only
  let u : (rud (level α)).toSet := ⟨k.1,subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inr k.2))⟩
  let v := RudEmbedding.map j u
  have ev : v.1 = (j k).1 := RudEmbedding.map_old (level_transitive _) (level_transitive _) j k
  have htA : Transitive (rud (level α)).toSet := fun {_ _} h hx => rud_transitive (level_transitive α) _ h hx
  have htB : Transitive (rud (level β)).toSet := fun {_ _} h hx => rud_transitive (level_transitive β) _ h hx
  have e : regularOrdinalF.Realize (fun _ => v) ↔
      regularOrdinalF.Realize (fun _ => u) := by
    apply not_iff_not.mp
    rw [not_regular_iff htB,not_regular_iff htA]
    obtain ⟨φ,hφ⟩ := (bounded_regularValues (none : Option Unit) (some ())).neg
    have H := RudEmbedding.exists_bounded (level_transitive _) (level_transitive _) j φ (fun _ : Unit => u)
    refine (exists_congr (fun g => ?_)).trans (H.trans (exists_congr (fun g => ?_)))
    · exact (hφ (env (fun _ : Unit => v.1) g.1)).symm
    · exact hφ (env (fun _ : Unit => u.1) g.1)
  convert e using 1
  all_goals
    rw [realize_regularOrdinalF (show Transitive (level (Order.succ _)).toSet from fun {_ _} h hx => level_transitive _ _ h hx),
      realize_regularOrdinalF (show Transitive (rud (level _)).toSet from fun {_ _} h hx => rud_transitive (level_transitive _) _ h hx)]
    simp only [Subtype.forall,ZFSet.mem_toSet,level_succ,ev,u]

end
end Square.Jensen
