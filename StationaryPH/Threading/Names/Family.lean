import StationaryPH.Threading.AllCoefficients
import StationaryPH.Forcing.Extension

namespace Threading
open Set Cardinal Forcing Extraction.InternalSets
universe u
variable {K A B : Type u} [LinearOrder K] [AddCommGroup A] [AddCommGroup B]

/-- The height-zero condition is the largest condition of R. -/
instance [OrderBot K] : OrderTop (Approx K A) where
  top := ⟨⊥,fun _ _ _ _ => 0,fun _ b _ h _ => ((not_lt_of_ge (b.prop.trans bot_le)) h).elim⟩
  le_top _ := ⟨bot_le,fun _ b h => ((not_lt_of_ge (b.prop.trans bot_le)) h).elim⟩

abbrev OneEntry (K A : Type u) [LinearOrder K] := (a : K) × Iio a × A
structure TwoEntry (K A : Type u) [LinearOrder K] where
  a : K
  b : K
  lt : a < b
  x : Iio a
  value : A

/-- The conditions which contain a given entry of the projected two-family. -/
def approximationTags (π : A →+ B) : SubsetName (Approx K A) (TwoEntry K B) :=
  {z | ∃ h : z.1.b ≤ z.2.height,
    π (z.2.rows ⟨z.1.a,z.1.lt.le.trans h⟩ ⟨z.1.b,h⟩ z.1.lt z.1.x) = z.1.value}

theorem approximationTags_eval {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    (hd : DirectedOn (· ≥ ·) G) (π : A →+ B) (t : TwoEntry K B) :
    t ∈ (approximationTags π).evalSet G ↔
      (mapTwo π (genericTwo G high) ⟨t.a,trivial⟩ ⟨t.b,trivial⟩ t.lt t.x) = t.value := by
  have read (p : Approx K A) (hp : p ∈ G) (hb : t.b ≤ p.height) :
      (mapTwo π (genericTwo G high) ⟨t.a,trivial⟩ ⟨t.b,trivial⟩ t.lt t.x) =
        π (p.rows ⟨t.a,t.lt.le.trans hb⟩ ⟨t.b,hb⟩ t.lt t.x) :=
    congrArg (fun s : Two (Iic p.height) A => π (s ⟨t.a,t.lt.le.trans hb⟩ ⟨t.b,hb⟩ t.lt t.x)) (genericTwo_restrict high hd p hp)
  refine ⟨fun ⟨p,hp,hb,he⟩ => (read p hp hb).trans he,fun he => ?_⟩
  obtain ⟨p,hp,hb⟩ := high t.b
  exact ⟨p,hp,hb,(read p hp hb).symm.trans he⟩

def twoGraph (φ : Total K B) : Set (TwoEntry K B) :=
  {t | φ ⟨t.a,trivial⟩ ⟨t.b,trivial⟩ t.lt t.x = t.value}

def oneGraph (ψ : One (univ : Set K) B) : Set (OneEntry K B) :=
  {t | ψ ⟨t.1,trivial⟩ t.2.1 = t.2.2}

/-- The valuation of the material set-forcing name is the graph of the union. -/
theorem val_approximationTags [OrderBot K] {G : Set (Approx K A)} (ht : ⊤ ∈ G)
    (high : ∀ a, ∃ p ∈ G, a ≤ p.height) (hd : DirectedOn (· ≥ ·) G)
    (π : A →+ B) (v : TwoEntry K B → ZFSet.{u}) :
    ((approximationTags π).toName v).val G = subsetCode v (twoGraph (mapTwo π (genericTwo G high))) := by
  rw [SubsetName.val_eq _ ht]
  exact congrArg (subsetCode v) (Set.ext (approximationTags_eval high hd π))

omit [AddCommGroup B] in
theorem forces_niceRestriction [OrderBot K] {τ : Name (Approx K A)} {v : OneEntry K B → ZFSet.{u}}
    (x : OneEntry K B) (p : Approx K A) :
    (niceRestriction τ v).Forces p x ↔ (check (v x)).ForcesMem τ p := by
  refine ⟨fun h => Name.forcesMem_of_dense ?_,fun h => (niceRestriction τ v).forces_of_tag h⟩
  intro q hq
  obtain ⟨r,hr,t,ht,hx⟩ := h q hq
  exact ⟨r,hr,Name.forcesMem_mono ht hx⟩

end Threading
