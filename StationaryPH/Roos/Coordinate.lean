import StationaryPH.Roos.Complex
import Mathlib.Order.Directed

namespace Roos
open CategoryTheory Opposite
open scoped DirectSum
universe u v
variable {P : ℕ → Type u} [∀ j, Preorder (P j)] (G : ∀ j, System.{u,v} (P j))
noncomputable section

private abbrev single (x : (j : ℕ) → P j) (j : ℕ) := DirectSum.of (fun i => ↥(Obj (G i) (x i))) j

/-- Inclusion of a coordinate system, on one-cocycles. -/
def includeCocycle (j : ℕ) : cocycles (G j) →+ cocycles (sumSystem P G) where
  toFun f := ⟨fun e => single G e.src j (f.1 ⟨e.src j,e.tgt j,e.le j⟩),by
    intro x y z h k
    ext i
    change single G x j _ i = single G x j _ i + res (G i) (h i) (single G y j _ i)
    by_cases hi : j = i
    · subst i
      simpa only [single,DirectSum.of_eq_same] using f.2 (x j) (y j) (z j) (h j) (k j)
    · simp [single,DirectSum.of_eq_of_ne _ _ _ hi]⟩
  map_zero' := Subtype.ext (by funext e; exact map_zero _)
  map_add' f g := Subtype.ext (by funext e; exact map_add _ _ _)

theorem include_coboundary (j : ℕ) (a : (y : P j) → Obj (G j) y) :
    includeCocycle G j (coboundary (G j) a) =
      coboundary (sumSystem P G) (fun x => DirectSum.of _ j (a (x j))) := by
  apply Subtype.ext
  funext e
  ext i
  change single G e.src j (a _ - _) i = single G e.src j _ i - res (G i) _ (single G e.tgt j _ i)
  by_cases hi : j = i
  · subst i; simp only [single,DirectSum.of_eq_same]
  · simp [single,DirectSum.of_eq_of_ne _ _ _ hi]

def includeH1 (j : ℕ) : H1 (G j) →+ H1 (sumSystem P G) :=
  QuotientAddGroup.map _ _ (includeCocycle G j) (by
    rintro f ⟨a,rfl⟩
    exact ⟨_,(include_coboundary G j a).symm⟩)

/-- The canonical map in (8.2) for the first cohomology of the Roos complex. -/
def sumH1 : (⨁ j, H1 (G j)) →+ H1 (sumSystem P G) := DirectSum.toAddMonoid (includeH1 G)

variable (base : ((j : ℕ) → P j)) (j : ℕ)
private def slice (a : P j) : ((j : ℕ) → P j) := Function.update base j a

omit [∀ j, Preorder (P j)] in
private theorem slice_self (a : P j) : slice base j a j = a := Function.update_self _ _ _

private theorem slice_mono : Monotone (slice base j) := by
  intro a b h i
  by_cases he : i = j
  · subst i; simpa only [slice_self] using h
  · simp [slice,Function.update_of_ne he]

variable (f : cocycles (sumSystem P G))

private abbrev value {x y : ((j : ℕ) → P j)} (h : x ≤ y) {a : P j} (ha : a ≤ x j) : Obj (G j) a :=
  res (G j) ha (f.1 ⟨x,y,h⟩ j)

private theorem value_trans {x y z : ((j : ℕ) → P j)} (h : x ≤ y) (k : y ≤ z) {a : P j} (ha : a ≤ x j) :
    value G j f (h.trans k) ha = value G j f h ha + value G j f k (ha.trans (h j)) := by
  have eq := congrArg (fun s : Obj (sumSystem P G) x => s j) (f.2 x y z h k)
  change f.1 ⟨x,z,_⟩ j = f.1 ⟨x,y,h⟩ j + res (G j) (h j) (f.1 ⟨y,z,k⟩ j) at eq
  simpa only [value,map_add,res_trans] using congrArg (res (G j) ha) eq

/-- Restriction to the chosen coordinate slice. -/
def restrictCocycle : cocycles (sumSystem P G) →+ cocycles (G j) where
  toFun z := ⟨fun e => value G j z (slice_mono base j e.le) (slice_self base j _).symm.le,by
    intro a b c h k
    dsimp only [value]
    rw [res_trans]
    exact value_trans G j z (slice_mono base j h) (slice_mono base j k) _⟩
  map_zero' := Subtype.ext (by funext e; exact map_zero _)
  map_add' _ _ := Subtype.ext (by funext e; exact map_add _ _ _)

theorem restrict_coboundary (a : (x : ((j : ℕ) → P j)) → Obj (sumSystem P G) x) :
    restrictCocycle G base j (coboundary (sumSystem P G) a) =
    coboundary (G j) (fun t => res (G j) (slice_self base j t).symm.le (a (slice base j t) j)) := by
  apply Subtype.ext
  funext e
  let x := slice base j e.src
  let y := slice base j e.tgt
  have h : x ≤ y := slice_mono base j e.le
  have hx : e.src ≤ x j := (slice_self base j _).symm.le
  have hy : e.tgt ≤ y j := (slice_self base j _).symm.le
  change res (G j) hx (a x j - res (G j) (h j) (a y j)) =
    res (G j) hx (a x j) - res (G j) e.le (res (G j) hy (a y j))
  rw [map_sub,res_trans,res_trans]

def restrictH1 : H1 (sumSystem P G) →+ H1 (G j) :=
  QuotientAddGroup.map _ _ (restrictCocycle G base j) (by
    rintro f ⟨a,rfl⟩
    exact ⟨_,(restrict_coboundary G base j a).symm⟩)

private theorem res_edge_of_eq (g : cocycles (G j)) {a b a' b' : P j}
    (ha : a' = a) (hb : b' = b) (h : a' ≤ b') (h' : a ≤ b) :
    res (G j) ha.symm.le (g.1 ⟨a',b',h⟩) = g.1 ⟨a,b,h'⟩ := by
  subst a; subst b
  exact res_refl _ _ _

private theorem restrict_include_self (g : cocycles (G j)) :
    restrictCocycle G base j (includeCocycle G j g) = g := by
  apply Subtype.ext
  funext e
  let x := slice base j e.src
  let y := slice base j e.tgt
  have h : x ≤ y := slice_mono base j e.le
  change res (G j) _ (single G x j (g.1 ⟨x j,y j,h j⟩) j) = _
  simp only [single,DirectSum.of_eq_same]
  exact res_edge_of_eq G j g (slice_self base j _) (slice_self base j _) _ _

private theorem restrict_include_other {i : ℕ} (h : i ≠ j) (g : cocycles (G i)) :
    restrictCocycle G base j (includeCocycle G i g) = 0 := by
  apply Subtype.ext
  funext e
  change res (G j) _ (single G (slice base j e.src) i _ j) = 0
  simp [single,DirectSum.of_eq_of_ne _ _ _ h]

private theorem restrict_sum (a : ⨁ i, H1 (G i)) :
    restrictH1 G base j (sumH1 G a) = a j := by
  induction a using DirectSum.induction_on with
  | H_zero => simp
  | H_basic i v =>
    rw [sumH1,DirectSum.toAddMonoid_of]
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (G i)).range v
    by_cases hi : i = j
    · subst i
      rw [DirectSum.of_eq_same]
      exact congrArg (QuotientAddGroup.mk' _) (restrict_include_self G base j g)
    · rw [DirectSum.of_eq_of_ne _ _ _ hi]
      change QuotientAddGroup.mk' _ (restrictCocycle G base j (includeCocycle G i g)) = 0
      rw [restrict_include_other G base j hi,map_zero]
  | H_plus x y hx hy => rw [map_add,map_add,hx,hy]; rfl

theorem sumH1_injective (base : (j : ℕ) → P j) : Function.Injective (sumH1 G) := by
  intro x y h
  ext j
  simpa only [restrict_sum] using congrArg (restrictH1 G base j) h

variable [∀ j, IsDirected (P j) (· ≤ ·)]

private theorem common_bound (x y : (j : ℕ) → P j) : ∃ t, x ≤ t ∧ y ≤ t := by
  choose t hx hy using fun i => directed_of (· ≤ ·) (x i) (y i)
  exact ⟨t,hx,hy⟩

/-- The zero-cochain comparing a cocycle with its restriction to one coordinate. -/
def potential (x : (j : ℕ) → P j) : Obj (G j) (x j) :=
  let t := (common_bound x (slice base j (x j))).choose_spec
  value G j f t.1 le_rfl - value G j f t.2 (slice_self base j _).symm.le

private theorem potential_eq (x t : (j : ℕ) → P j) (h : x ≤ t) (k : slice base j (x j) ≤ t) :
    potential G base j f x = value G j f h le_rfl - value G j f k (slice_self base j _).symm.le := by
  let s := (common_bound x (slice base j (x j))).choose
  have hs := (common_bound x (slice base j (x j))).choose_spec
  obtain ⟨u,hsu,htu⟩ := common_bound s t
  have eq₁ := (value_trans G j f hs.1 hsu le_rfl).symm.trans (value_trans G j f h htu le_rfl)
  have eq₂ := (value_trans G j f hs.2 hsu (slice_self base j _).symm.le).symm.trans
    (value_trans G j f k htu (slice_self base j _).symm.le)
  unfold potential
  dsimp only
  have cancel (a b c : Obj (G j) (x j)) : (a+c)-(b+c) = a-b := by abel
  simpa only [cancel] using congrArg₂ (· - ·) eq₁ eq₂

theorem coordinate_difference (x y : (j : ℕ) → P j) (h : x ≤ y) :
    f.1 ⟨x,y,h⟩ j - (restrictCocycle G base j f).1 ⟨x j,y j,h j⟩ =
      potential G base j f x - res (G j) (h j) (potential G base j f y) := by
  let sx := slice base j (x j)
  let sy := slice base j (y j)
  have hs : sx ≤ sy := slice_mono base j (h j)
  obtain ⟨t,hy,ht⟩ := common_bound y sy
  rw [potential_eq G base j f x t (h.trans hy) (hs.trans ht),potential_eq G base j f y t hy ht]
  rw [value_trans G j f h hy le_rfl,value_trans G j f hs ht (slice_self base j _).symm.le]
  change f.1 ⟨x,y,h⟩ j - value G j f hs _ = _
  simp only [value,map_sub,res_trans,res_refl]
  abel

end
end Roos
