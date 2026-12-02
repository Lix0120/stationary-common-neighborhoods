import StationaryPH.Coherence.CanonicalSections

namespace Coherence.CanonicalSections
open Set Order Chains OrdinalSections FreeAbelianGroup
universe u v
noncomputable section
variable {K : Type u} [LinearOrder K] [OrderBot K] [SuccOrder K] [NoMaxOrder K] {n : ℕ}

def label : {m : ℕ} → Raw K (m+1) → K
  | 0,s => s 0
  | m+1,s => succ (max (Finset.univ.sup s) (Finset.univ.sup fun j => label (m := m) (erase s j)))

omit [NoMaxOrder K] in
theorem le_label (s : Raw K (n+1)) (j) : s j ≤ label s := by
  cases n with
  | zero => exact le_of_eq (congrArg s (Fin.ext (by omega)))
  | succ n => exact ((Finset.le_sup (f := s) (Finset.mem_univ j)).trans (le_max_left _ _)).trans (le_succ _)

theorem label_face_lt (s : Raw K (n+2)) (j) : label (erase s j) < label s :=
  ((Finset.le_sup (f := fun j => label (erase s j)) (Finset.mem_univ j)).trans (le_max_right _ _)).trans_lt (lt_succ _)

def span {m : ℕ} (p : Raw K m → Prop) : AddSubgroup (Chain K m) :=
  AddSubgroup.closure (of '' {s | p s})

omit [LinearOrder K] [OrderBot K] [SuccOrder K] [NoMaxOrder K] in
theorem span_of {p : Raw K n → Prop} {s : Raw K n} (h : p s) : of s ∈ span p :=
  AddSubgroup.subset_closure ⟨s,h,rfl⟩

omit [LinearOrder K] [OrderBot K] [SuccOrder K] [NoMaxOrder K] in
theorem span_le {p : Raw K n → Prop} {H : AddSubgroup (Chain K n)}
    (h : ∀ s, p s → of s ∈ H) : span p ≤ H :=
  (AddSubgroup.closure_le H).2 (by rintro _ ⟨s,hs,rfl⟩; exact h s hs)

omit [LinearOrder K] [OrderBot K] [SuccOrder K] [NoMaxOrder K] in
private theorem cone_span {p : Raw K n → Prop} {q : Raw K (n+1) → Prop} (b : K)
    (h : ∀ s, p s → q (append s b)) : span p ≤ (span q).comap (cone n b) := by
  apply span_le; intro s hs
  change cone n b (of s) ∈ span q
  rw [cone_of]; exact (span q).zsmul_mem (span_of (h s hs)) _

omit [OrderBot K] [SuccOrder K] [NoMaxOrder K] in
private theorem strict_append {s : Raw K n} (hs : StrictMono s) {b : K} (hb : ∀ j, s j < b) :
    StrictMono (append s b) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact (lt_irrefl _ hij).elim
    | cast i => simpa [append] using hb i
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | cast i => simpa [append] using hs (Fin.castSucc_lt_castSucc_iff.1 hij)

def increasing (x b : K) (s : Raw K n) := StrictMono s ∧ ∀ j, x ≤ s j ∧ s j ≤ b
def domain (x : K) (s : Raw K n) := ∀ j, x ≤ s j

theorem subdivision_span (n : ℕ) (s : Raw K (n+1)) (x : K) (h : domain x s) :
    subdivision label _ (of s) ∈ span (increasing x (label s)) := by
  have hxb := (h 0).trans (le_label s 0)
  rw [subdivision_of]
  let p (t : Raw K n) := StrictMono t ∧ ∀ j, x ≤ t j ∧ t j < label s
  refine cone_span (p := p) (q := increasing x (label s)) (label s) (fun t ⟨hs,ht⟩ => ?_) ?_
  · refine ⟨strict_append hs (fun j => (ht j).2),fun j => ?_⟩
    induction j using Fin.lastCases with
    | last => simpa [append] using And.intro hxb (le_refl (label s))
    | cast j => simpa [append] using And.intro (ht j).1 (ht j).2.le
  · rw [boundary_of,map_sum]
    apply AddSubgroup.sum_mem; intro j _
    rw [map_zsmul]; apply AddSubgroup.zsmul_mem
    cases n with
    | zero =>
      apply span_of
      exact ⟨fun i => i.elim0,fun i => i.elim0⟩
    | succ n =>
      apply span_le (p := increasing x (label (erase s j))) (H := span p) _ (subdivision_span n (erase s j) x (fun k => h _))
      intro t ht
      exact span_of ⟨ht.1,fun k => ⟨(ht.2 k).1,(ht.2 k).2.trans_lt (label_face_lt s j)⟩⟩

omit [NoMaxOrder K] in
private theorem homotopy_span (n : ℕ) (s : Raw K (n+1)) (x : K) (h : domain x s) :
    homotopy label _ (of s) ∈ span (domain x) := by
  rw [homotopy_of]
  apply AddSubgroup.neg_mem
  refine cone_span (p := domain x) (q := domain x) (label s) (fun t ht j => ?_) ?_
  · induction j using Fin.lastCases with
    | last => simpa [append] using (h 0).trans (le_label s 0)
    | cast j => simpa [append] using ht j
  · apply AddSubgroup.add_mem _ (span_of h)
    cases n with
    | zero => exact (span _).zero_mem
    | succ n =>
      rw [boundary_of,map_sum]
      apply AddSubgroup.sum_mem; intro j _
      rw [map_zsmul]; apply AddSubgroup.zsmul_mem
      exact homotopy_span n (erase s j) x (fun k => h _)

variable [WellFoundedLT K] [TopologicalSpace K] [OrderTopology K] {A : Type v} [AddCommGroup A]

def evaluateAt (x : K) (φ : Rows K A n) : Chain K n →+ A :=
  FreeAbelianGroup.lift (fun s => φ s x)

omit [LinearOrder K] [OrderBot K] [SuccOrder K] [NoMaxOrder K] [WellFoundedLT K] [OrderTopology K] in
theorem eval_boundary (x : K) (φ : Rows K A n) (s : Raw K (n+1)) :
    evaluateAt x φ (boundary n (of s)) = cob φ s x := by
  simp only [evaluateAt,boundary_of,map_sum,map_zsmul,FreeAbelianGroup.lift.of,cob]

omit [OrderBot K] [SuccOrder K] [NoMaxOrder K] [WellFoundedLT K] [OrderTopology K] in
private theorem eval_closed (x : K) (φ : Rows K A n) (h : Closed φ) :
    span (domain x) ≤ ((evaluateAt x φ).comp (boundary n)).ker := by
  apply span_le; intro s hs
  exact (eval_boundary x φ s).trans (h s x hs)

private def orderedExtend (ψ : (Fin n ↪o K) → LocallyConstant K A) : Rows K A n := by
  classical exact fun s => if h : StrictMono s then ψ (OrderEmbedding.ofStrictMono s h) else 0

omit [OrderBot K] [SuccOrder K] [NoMaxOrder K] [WellFoundedLT K] [OrderTopology K] in
private theorem orderedExtend_eq (ψ : (Fin n ↪o K) → LocallyConstant K A) (s : Fin n ↪o K) :
    orderedExtend ψ s = ψ s := by
  classical rw [orderedExtend,dif_pos s.strictMono]; rfl

/-- A primitive on ordered tuples gives a primitive on all tuples by subdivision and its chain homotopy. -/
theorem primitive (hPH : Partition.PH K (n+1) ℕ) (φ : Rows K A (n+2)) (hφ : Closed φ) :
    ∃ ψ : Rows K A (n+1), ∀ s : Raw K (n+2), ∀ x : K, domain x s → cob ψ s x = φ s x := by
  classical
  obtain ⟨ψ,hψ⟩ := orderedPrimitive hPH φ hφ
  let f := orderedExtend ψ
  let C : Chain K (n+2) →+ LocallyConstant K A := lift φ
  let B : Chain K (n+1) →+ LocallyConstant K A := lift f
  let g := B.comp (subdivision label (n+1)) - C.comp (homotopy label (n+1))
  refine ⟨fun s => g (of s),fun s x hx => ?_⟩
  let e : LocallyConstant K A →+ A := (Pi.evalAddMonoidHom _ x).comp LocallyConstant.coeFnAddMonoidHom
  have comp {m : ℕ} (v : Rows K A m) : e.comp (lift v) = evaluateAt x v := by
    apply FreeAbelianGroup.lift.ext; intro t; simp [e,evaluateAt]
  have eval_g : evaluateAt x (fun t => g (of t)) = e.comp g := by
    apply FreeAbelianGroup.lift.ext; intro t; simp [e,evaluateAt]
  have eqOn (b : K) : span (increasing x b) ≤
      (((evaluateAt x f).comp (boundary (n+1))) - evaluateAt x φ).ker := by
    apply span_le; intro t ht
    let z := OrderEmbedding.ofStrictMono t ht.1
    change evaluateAt x f (boundary (n+1) (of t)) - evaluateAt x φ (of t) = 0
    rw [eval_boundary,sub_eq_zero,show evaluateAt x φ (of t) = _ from lift.of _ _]
    change (∑ j : Fin (n+2), (-1 : ℤ)^j.val • f (erase t j) x) = φ t x
    apply Eq.trans _ (hψ z x (ht.2 0).1)
    apply Finset.sum_congr rfl; intro j _
    exact congrArg ((-1 : ℤ)^j.val • ·) (congrFun (congrArg DFunLike.coe (orderedExtend_eq ψ (face z j))) x)
  have S := eqOn (label s) (subdivision_span _ s x hx)
  change evaluateAt x f (boundary _ (subdivision label _ (of s))) - evaluateAt x φ (subdivision label _ (of s)) = 0 at S
  have H := congrArg (evaluateAt x φ) (boundary_homotopy label (n+1) (of s))
  rw [map_add,map_sub] at H
  have H₀ : evaluateAt x φ (boundary _ (homotopy label _ (of s))) = 0 :=
    eval_closed x φ hφ (homotopy_span _ s x hx)
  rw [H₀,zero_add] at H
  rw [← eval_boundary,eval_g]
  change e (B (subdivision label _ (boundary _ (of s))) - C (homotopy label _ (boundary _ (of s)))) = _
  rw [map_sub,← boundary_subdivision]
  change (e.comp (lift f)) _ - (e.comp (lift φ)) _ = _
  rw [comp,comp,sub_eq_zero.1 S,H,sub_sub_cancel]
  exact FreeAbelianGroup.lift.of _ _

end
end Coherence.CanonicalSections
