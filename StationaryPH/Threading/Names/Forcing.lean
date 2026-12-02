import StationaryPH.Threading.Names.Equations

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets Cardinal
universe u v
noncomputable section

namespace Checked
variable {P : Type u} [Preorder P] [OrderTop P] {T : Set (Name P)} {M : Set ZFSet.{u}}
structure Ground (T : Set (Name P)) (M : Set ZFSet.{u}) : Prop where
  transitive : Transitive M
  checked : ∀ x ∈ M, (check x : Name P) ∈ T

def Ground.tag (m : Ground T M) {J : Type v} [Small.{u} J] (v : J → ZFSet.{u}) (h : ZFSet.range v ∈ M) (j : J) : T :=
  ⟨check (v j),m.checked _ (m.transitive h (ZFSet.mem_range.mpr ⟨j,rfl⟩))⟩

theorem Ground.member (m : Ground T M) {J : Type v} [Small.{u} J] {v : J → ZFSet.{u}} (h : ZFSet.range v ∈ M) (j : J) : v j ∈ M :=
  m.transitive h (ZFSet.mem_range.mpr ⟨j,rfl⟩)

end Checked

namespace EntryCode
variable {P K B : Type u} [Preorder P] [OrderTop P] [LinearOrder K] [AddCommGroup B]
variable (v : EntryCode K B) {T : Set (Name P)} {M : Set ZFSet.{u}} (m : Checked.Ground T M)

include m in
omit [AddCommGroup B] in
theorem forced_total {p : P} (ρ : α → T) (d g : α) (hD : v.coordinates ∈ M)
    (hd : (ρ d).1 = check v.coordinates) (h : Holds T (totalRowsF d g) ρ p) :
    ∀ q ≤ p, ∀ (a : K) (x : Iio a), ∃ r ≤ q, ∃ b : B, (check (v.one ⟨a,x,b⟩)).ForcesMem (ρ g).1 r := by
  intro q hq a x
  let i : OneCoord K := ⟨a,x⟩
  let ρ' := addArg ρ (m.tag v.choices hD i)
  have h₁ := (Checked.allIn_iff v.choices (m.tag _ hD) (fun _ => rfl) _ _ _ hd p).1 h i
  let f (b : B) := v.one ⟨a,x,b⟩
  have hc : ZFSet.range f ∈ M := m.member (v := v.choices) hD i
  obtain ⟨r,hr,b,hb⟩ := (Checked.exIn_iff f (m.tag _ hc) (fun _ => rfl) (.inr ()) _ ρ' rfl p).1 h₁ q hq
  exact ⟨r,hr,b,hb⟩

include m in
theorem forced_exceptions {p : P} (ρ : α → T) (d g f : α) (hD : v.rows ∈ M)
    (hd : (ρ d).1 = check v.rows) (h : Holds T (trivialRowsF d g f) ρ p)
    (i : RowPair K) (q : P) (hq : q ≤ p) :
    ∃ r ≤ q, ∃ s : Finset (Iio i.1.1), ∀ (z : Violation i s B),
      ¬ ((check (v.two ⟨i.1.1,i.1.2,i.2,z.x,z.value⟩)).ForcesMem (ρ f).1 r ∧
        (check (v.one ⟨i.1.1,z.x,z.first⟩)).ForcesMem (ρ g).1 r ∧
        (check (v.one ⟨i.1.2,⟨z.x.val,z.x.prop.trans i.2⟩,z.second⟩)).ForcesMem (ρ g).1 r) := by
  let ρ₁ := addArg ρ (m.tag v.row hD i)
  have hh := (Checked.allIn_iff v.row (m.tag _ hD) (fun _ => rfl) _ _ _ hd p).1 h i
  have hrow : v.row i ∈ M := m.member (v := v.row) hD i
  obtain ⟨r,hr,s,hs⟩ := (Checked.exIn_iff (v.exceptions i) (m.tag _ hrow) (fun _ => rfl) (.inr ()) _ ρ₁ rfl p).1 hh q hq
  let ρ₂ := addArg ρ₁ (m.tag (v.exceptions i) hrow s)
  have hexc := m.member (v := v.exceptions i) hrow s
  refine ⟨r,hr,s,fun z ⟨hφ,ha,hb⟩ => ?_⟩
  have hv := (Checked.allIn_iff (v.triple (i := i) (s := s)) (m.tag _ hexc) (fun _ => rfl) (.inr ()) _ ρ₂ rfl r).1 hs z
  let ρ₃ := addArg ρ₂ (m.tag v.triple hexc z)
  let t : Fin 3 → ZFSet.{u} := ![v.two ⟨i.1.1,i.1.2,i.2,z.x,z.value⟩,v.one ⟨i.1.1,z.x,z.first⟩,
    v.one ⟨i.1.2,⟨z.x.val,z.x.prop.trans i.2⟩,z.second⟩]
  have ht : ZFSet.range t ∈ M := m.member (v := v.triple) hexc z
  apply (holds_not _ _ _).1 hv r le_rfl
  have eq₃ : (ρ₃ (.inr ())).1 = check (ZFSet.range t) := rfl
  apply (Checked.allIn_iff t (m.tag t ht) (fun _ => rfl) (.inr ()) _ ρ₃ eq₃ r).2
  intro j k hk hn
  fin_cases j
  · exact Name.forcesMem_mono hk hφ
  · exact (hn k le_rfl (Name.forcesMem_mono hk ha)).elim
  · exact (hn k le_rfl (Name.forcesMem_mono hk hb)).elim

end EntryCode
end
end Threading
