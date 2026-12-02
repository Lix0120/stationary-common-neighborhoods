import StationaryPH.Iteration.MaterialFunctions
import StationaryPH.Iteration.PowerProjection
import StationaryPH.Iteration.PairedOrder

namespace Threading.Material
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy GroupIn
universe u
noncomputable section
variable {K A J : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] {V : Set ZFSet.{u}}
variable (c : A ↪ ZFSet.{u}) (i : J ↪ ZFSet.{u})
private abbrev D := Paired K A
private abbrev Q := ThreadsAtHeight K A J

def powerCode (q : Q (K := K) (A := A) (J := J)) :=
  ZFSet.pair (pairedCode c q.val.1) (graph i (fun j => pairedCode c (q.val.2 j)))

theorem powerCode_injective : Function.Injective (powerCode (K := K) c i) := by
  intro f g h
  obtain ⟨a,b⟩ := ZFSet.pair_inj.1 h
  apply Subtype.ext; apply Prod.ext ((pairedCode_injective c) a)
  funext j; apply pairedCode_injective c
  calc
    _ = valueAt (graph i (fun k => pairedCode c (f.val.2 k))) (i j) := (valueAt_graph i.injective j).symm
    _ = valueAt (graph i (fun k => pairedCode c (g.val.2 k))) (i j) := congrArg (fun z => valueAt z (i j)) b
    _ = _ := valueAt_graph i.injective j

set_option maxHeartbeats 1200000 in
theorem powerCode_carrier (W : ZFCMinus V) (pw : HasPowerSet V) (idx : ZFSet.range i ∈ V)
    (pairs : ZFSet.range (pairedCode (K := K) c) ∈ V)
    (all : ∀ f : J → D (K := K) (A := A), graph i (pairedCode c ∘ f) ∈ V) :
    ZFSet.range (powerCode (K := K) c i) ∈ V := by
  let E : Presentation V (D (K := K) (A := A)) := ⟨⟨pairedCode c,pairedCode_injective c⟩,pairs⟩
  let I : Presentation V J := ⟨i,idx⟩
  let F := I.functions E W pw all
  let B := E.prod F W
  have e : ∀ (f : J → D (K := K) (A := A)) (j : J), valueAt (F.code f) (i j) = pairedCode c (f j) :=
    I.funCode_apply E
  have bc (x) : B.code x = ZFSet.pair (pairedCode c x.1) (F.code x.2) := rfl
  have ic (j) : I.code j = i j := rfl
  have t := Term.input (W := V) (v := (B.prod I W).code)
  have same := B.allPred I W ((B.prod I W).eqPred W ((t.first.second.app t.second).first) t.first.first.first)
  have test (x : J → D (K := K) (A := A)) (y : D (K := K) (A := A)) (j : J) :
      firstCoord (valueAt (F.code x) (i j)) = firstCoord (pairedCode c y) ↔ (x j).condition = y.condition := by
    rw [e,pairedCode,firstCoord_pair,pairedCode,firstCoord_pair,(Approx.code_injective _).eq_iff]
  simp only [Presentation.prod_code,bc,ic,firstCoord_pair,secondCoord_pair,test] at same
  exact same

set_option maxHeartbeats 1200000 in
theorem powerCode_poset (W : ZFCMinus V) (idx : ZFSet.range i ∈ V)
    (pairs : ZFSet.range (pairedCode (K := K) c) ∈ V) (qc : ZFSet.range (powerCode (K := K) c i) ∈ V) :
    PosetIn V (powerCode (K := K) c i) := by
  let B : Presentation V (Q (K := K) (A := A) (J := J)) := ⟨⟨powerCode c i,powerCode_injective c i⟩,qc⟩
  let I : Presentation V J := ⟨i,idx⟩
  let E := B.prod B W
  have ec (x) : E.code x = ZFSet.pair (B.code x.1) (B.code x.2) := rfl
  have bcode (q) : B.code q = ZFSet.pair (pairedCode c q.val.1) (graph i (fun j => pairedCode c (q.val.2 j))) := rfl
  have bf (q) : firstCoord (B.code q) = pairedCode c q.val.1 := by rw [bcode,firstCoord_pair]
  have ic (j) : I.code j = i j := rfl
  have po := paired_order_mem c W pairs
  have t := Term.input (W := V) (v := E.code)
  have ref := E.memPred W (t.first.first.pair t.second.first) (.param po)
  have ref' : E.Pred (fun x => x.1.val.1 ≤ x.2.val.1) := by
    simpa only [ec,firstCoord_pair,secondCoord_pair,bf,pair_mem_orderCode (pairedCode_injective c)] using ref
  have t := Term.input (W := V) (v := (E.prod I W).code)
  have oth := E.allPred I W ((E.prod I W).memPred W
    ((t.first.first.second.app t.second).pair (t.first.second.second.app t.second)) (.param po))
  have e (q : Q (K := K) (A := A) (J := J)) (j : J) :
      valueAt (secondCoord (B.code q)) (i j) = pairedCode c (q.val.2 j) := by
    rw [bcode,secondCoord_pair]; exact valueAt_graph (f := fun k => pairedCode c (q.val.2 k)) i.injective j
  simp only [Presentation.prod_code,ec,ic,firstCoord_pair,secondCoord_pair,e,pair_mem_orderCode (pairedCode_injective c)] at oth
  exact ⟨B.mem W,qc,E.andPred W ref' oth⟩

end
end Threading.Material
