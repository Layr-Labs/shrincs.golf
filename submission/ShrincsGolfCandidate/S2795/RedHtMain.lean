import ShrincsGolfCandidate.S2795.RedHtLayer
import ShrincsGolfCandidate.S2795.RedFtsStrike
import ShrincsGolfCandidate.S2795.CodecProof
import ShrincsGolfCandidate.S2795.DigestProof
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (covL)
def honestLayer (v : CircuitVals) (sw : Words) (sc : Ctrs) (p : HTPos) (l : Fin 4) : LayerOut where
  ctr := sc (wotsLeafAt l p)
  a0Rem := (auth0Strip l.val (labelNode v (.inr (auth0Site (wotsLeafAt l p))))).1
  chains := openedAt v l (treeAt l p) (wotsLeafAt l p).leaf ((sw (wotsLeafAt l p)).getD [])
  path := authPath ((List.range (htHeight l.val)).map (htRow v l (treeAt l p))) l.val (p.leafAt l.val)
  top := if l.val = 3 then (0, 0) else (htVal v l (treeAt l p) (htHeight l.val - 1) 0, htVal v l (treeAt l p) (htHeight l.val - 1) 1)
def honestFts (v : CircuitVals) (g : GoodDigest) : Node × List Node × List Node :=
  (guardVal v (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0),
    (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut v (posFin g.pos) r (g.owner r) (g.ch.leaf r) (g.ch.digits r)),
    (List.range g.pos.uLog).map fun j => ownerVal v (posFin g.pos) j (g.owner 0 / 2 ^ j ^^^ 1))
def honestTopSib (v : CircuitVals) (p : HTPos) : Node := labelNode v (.inr (topChild (if topHalf p.lf3.val = 0 then 1 else 0)))
def honestSig (v : CircuitVals) (sw : Words) (sc : Ctrs) (r : RVal) (g : GoodDigest) : ParsedSig :=
  mkSig r (honestTopSib v g.pos) (honestFts v g).1
    (fun l => [honestLayer v sw sc g.pos 0, honestLayer v sw sc g.pos 1, honestLayer v sw sc g.pos 2, honestLayer v sw sc g.pos 3].getD l
      (honestLayer v sw sc g.pos 3)) (honestFts v g).2.1 (honestFts v g).2.2
section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q : Query → Prop}
end
end ShrincsGolfCandidate.S2795.Red
