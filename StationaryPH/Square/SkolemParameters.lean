import StationaryPH.Square.SkolemFunction

namespace Square.Jensen.Skolem
open Set Function
universe u
noncomputable section

def pack (d : ZFSet.{u}) : {n : ℕ} → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0,_ => d
  | _+1,v => ZFSet.pair (v 0) (pack d (fun i => v i.succ))

def unpack : (n : ℕ) → {σ : Type} → σ → PredicateDelta (σ ⊕ Fin n) → PredicateDelta σ
  | 0,_,_,φ => φ.map (Sum.elim id Fin.elim0)
  | n+1,_,i,φ => PredicateDelta.atPair.{u} i (unpack n none
    (φ.map (Sum.elim (fun j => Sum.inl (some (some j))) (Fin.cons (Sum.inl (some none)) Sum.inr))))

theorem eval_unpack (A : Set ZFSet.{u}) (n : ℕ) {σ : Type} (i : σ) (φ : PredicateDelta (σ ⊕ Fin n))
    (v : σ → ZFSet.{u}) (w : Fin n → ZFSet.{u}) (d : ZFSet.{u}) (hi : v i = pack d w) :
    (unpack.{u} n i φ).eval A v ↔ φ.eval A (Sum.elim v w) := by
  induction n generalizing σ with
  | zero =>
    rw [unpack,PredicateDelta.eval_map]
    have e : v ∘ Sum.elim id Fin.elim0 = Sum.elim v w := by
      funext j; cases j with
      | inl => rfl
      | inr k => exact k.elim0
    rw [e]
  | succ n ih =>
    rw [unpack,PredicateDelta.eval_atPair,hi]
    let t := pack d (fun i : Fin n => w i.succ)
    have h := ih none (φ.map (Sum.elim (fun j => Sum.inl (some (some j))) (Fin.cons (Sum.inl (some none)) Sum.inr)))
      (env (env v (w 0)) t) (fun i => w i.succ) rfl
    rw [PredicateDelta.eval_map] at h
    have e : Sum.elim (env (env v (w 0)) t) (fun i => w i.succ) ∘
        Sum.elim (fun j => Sum.inl (some (some j))) (Fin.cons (Sum.inl (some none)) Sum.inr) = Sum.elim v w := by
      funext j; cases j with
      | inl => rfl
      | inr k => exact Fin.cases rfl (fun _ => rfl) k
    rw [e] at h
    constructor
    · rintro ⟨x,y,ep,hφ⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 ep
      exact h.1 hφ
    · exact fun hφ => ⟨w 0,t,rfl,h.2 hφ⟩

/-- The Σ₁ reflection criterion for a subset of Jα in the predicate language. -/
def WitnessClosed (A S : Set ZFSet.{u}) (α : Ordinal.{u}) : Prop :=
  ∀ {ι : Type} [Fintype ι] (φ : PredicateDelta (Option ι)) (v : ι → S),
    (∃ y : (level α).toSet, φ.eval A (env (fun i => (v i).1) y.1)) →
    ∃ y : S, φ.eval A (env (fun i => (v i).1) y.1)

/-- Closure under Jensen's Skolem function and ordered pairs supplies witnesses
for all finite parameter tuples. -/
theorem witnessClosed {α : Ordinal.{u}} {A S : Set ZFSet.{u}} (am : Amenable (level α).toSet A)
    (sub : S ⊆ (level α).toSet) (ne : S.Nonempty)
    (pairs : ∀ x ∈ S, ∀ y ∈ S, ZFSet.pair x y ∈ S)
    (closed : ∀ (i : ℕ) (x y : (level α).toSet), x.1 ∈ S → value A α i x = some y → y.1 ∈ S) : WitnessClosed A S α := by
  intro ι _ φ v h
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let p (j : Fin n) := (v (e.symm j)).1
  obtain ⟨d,hd⟩ := ne
  have pack_mem {m} (q : Fin m → ZFSet.{u}) (hq : ∀ j, q j ∈ S) : pack d q ∈ S := by
    induction m with
    | zero => exact hd
    | succ m ih => exact pairs (q 0) (hq _) _ (ih _ (fun j => hq j.succ))
  let x := pack d p
  have hx : x ∈ S := pack_mem p (fun j => (v _).2)
  let xx : (level α).toSet := ⟨x,sub hx⟩
  let r : Option ι → Fin 3 ⊕ Fin n := fun j => j.elim (Sum.inl 1) (fun i => Sum.inr (e i))
  let ψ := unpack.{u} n (2 : Fin 3) (φ.map r)
  have sem (z y : ZFSet.{u}) : ψ.eval A ![z,y,x] ↔ φ.eval A (env (fun i => (v i).1) y) := by
    apply (eval_unpack A n _ _ _ p d rfl).trans
    rw [PredicateDelta.eval_map]
    have eq : Sum.elim ![z,y,x] p ∘ r = env (fun i => (v i).1) y := by
      funext j; cases j with
      | none => rfl
      | some j => exact congrArg (fun k => (v k).1) (e.symm_apply_apply j)
    rw [eq]
  obtain ⟨y,hy⟩ := h
  obtain ⟨i,find⟩ := skolem.{u} ψ
  obtain ⟨b,eb,z,hz⟩ := find α A am xx ⟨y,y,(sem _ _).2 hy⟩
  exact ⟨⟨b.1,closed i xx b hx eb⟩,(sem _ _).1 hz⟩

end
end Square.Jensen.Skolem
