import ShrincsGolfCandidate.S2795.RedSignRun
import ShrincsGolfCandidate.S2795.RedBillLaw
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
def edgeLabs (g : GoodDigest) : List Label := (List.finRange 15).flatMap fun r => (List.finRange (roundL r.val)).map (needEdge g r)
theorem ownerSib_lt (g : GoodDigest) (k : Fin g.pos.uLog) :
    k.val ≤ posULog (posFin g.pos).val - 1 ∧ g.owner 0 / 2 ^ k.val ^^^ 1 < 2 ^ (posULog (posFin g.pos).val - k.val) := by
  have eL : posULog (posFin g.pos).val = g.pos.uLog := posULog_nat g.pos
  have hk := k.isLt
  have ho : g.owner 0 < 2 ^ posULog (posFin g.pos).val := gd_owner_zero g
  refine ⟨by omega, ?_⟩
  have e : 2 ^ (posULog (posFin g.pos).val - k.val) = 2 * 2 ^ (posULog (posFin g.pos).val - k.val - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : g.owner 0 / 2 ^ k.val < 2 ^ (posULog (posFin g.pos).val - k.val) := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add]; rwa [show k.val + (posULog (posFin g.pos).val - k.val) = posULog (posFin g.pos).val by omega]
  rw [e] at h1 ⊢; exact xor_one_lt h1
def ownerLabs (g : GoodDigest) : List Label :=
  (List.finRange g.pos.uLog).map fun k => .inr (ownerNode (posFin g.pos) k.val (g.owner 0 / 2 ^ k.val ^^^ 1) (ownerSib_lt g k).1 (ownerSib_lt g k).2)
def openLabs (w : WotsLeaf) (ds : List Nat) : List Label :=
  (List.finRange (htL w.l.val)).map fun c => chainLabel w.l w.tree w.leaf c (htW w.l.val - 1 - ds.getD c.val 0) (Nat.sub_le _ _)
theorem pathSib_lt (w : WotsLeaf) (j : Fin (htHeight w.l.val - shallow w.l.val w.leaf.val)) : shallow w.l.val w.leaf.val + j.val < htHeight w.l.val ∧
    leafIdx w.l.val w.leaf.val / 2 ^ j.val ^^^ 1 < htWidth w.l.val (shallow w.l.val w.leaf.val + j.val) := by
  have hj := j.isLt
  have := leafIdx_div_lt w.leaf.isLt j.val (by omega)
  refine ⟨by omega, ?_⟩
  rw [htWidth_eq (by omega)] at this ⊢; exact xor_one_lt this
def pathLabs (w : WotsLeaf) : List Label :=
  (List.finRange (htHeight w.l.val - shallow w.l.val w.leaf.val)).map fun j =>
    .inr (htNode w.l w.tree (shallow w.l.val w.leaf.val + j.val) (leafIdx w.l.val w.leaf.val / 2 ^ j.val ^^^ 1) (pathSib_lt w j).1.le (pathSib_lt w j).2)
section
variable (v : CircuitVals)
end
def topSibLab (lf3 : Nat) : Label := .inr (topChild (if topHalf lf3 = 0 then 1 else 0))
def chainLabs (g : GoodDigest) (x : Fin 4 → Nat × List Nat) : List Label :=
  edgeLabs g ++ openLabs (wotsLeafAt 0 g.pos) (x 0).2 ++ openLabs (wotsLeafAt 1 g.pos) (x 1).2 ++ openLabs (wotsLeafAt 2 g.pos) (x 2).2 ++
    openLabs (wotsLeafAt 3 g.pos) (x 3).2
def singleLabs (w : WotsLeaf) : List Label := ((pathLabs w).drop 1).take ((pathLabs w).length - 1 - htDbl w.l.val)
def doubleLabs (w : WotsLeaf) : List Label := (pathLabs w).drop ((pathLabs w).length - htDbl w.l.val)
def nodeLabs (g : GoodDigest) : List Label :=
  ownerLabs g ++ singleLabs (wotsLeafAt 0 g.pos) ++ singleLabs (wotsLeafAt 1 g.pos) ++ singleLabs (wotsLeafAt 2 g.pos) ++ singleLabs (wotsLeafAt 3 g.pos) ++
    doubleLabs (wotsLeafAt 0 g.pos) ++ doubleLabs (wotsLeafAt 1 g.pos) ++ doubleLabs (wotsLeafAt 2 g.pos) ++ (doubleLabs (wotsLeafAt 3 g.pos)).take (htDbl 3 - 1)
section
variable {sd : List GoodDigest} {sw : Words} {g : GoodDigest} {x : Fin 4 → Nat × List Nat}
end
def CWords.words (W : CWords) : Words := fun w => (W w).map Prod.snd
open Classical in
noncomputable def signedWords (T : Words) (sd : List GoodDigest) : Words := fun w => if ∃ g ∈ sd, w = wotsLeafAt w.l g.pos then T w else none
def TabOk (T : Words) : Prop := ∀ w ds, T w = some ds → WotsOK w.l.val ds ∧ startsOf w.l.val ds ≤ START_MAX
def signedAt (h : Hash) (v : CircuitVals) (sk : SecretKey) (msg : Message) : Option (Nat × GoodDigest × (Fin 4 → Nat × List Nat)) :=
  signRun (trialDigest h v (saltOf h sk msg) msg) (leafWord h v) M_FTS 0 0 [] []
def signedList (h : Hash) (v : CircuitVals) (sk : SecretKey) (ms : List Message) : List GoodDigest := ms.filterMap fun m => (signedAt h v sk m).map fun y => y.2.1
end ShrincsGolfCandidate.S2795.Red
