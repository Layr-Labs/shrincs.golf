import ShrincsGolfCandidate.S2795.RedHt
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
def layerPath (p : HTPos) (sg : ParsedSig) (authTop : Node) (l : Nat) (a0 : Node) : List Node :=
  a0 :: (List.range (singleLen p l)).map (fun j => sg.node (singleOff p l + j)) ++
    (List.range (htDbl l)).map fun j => if l = 3 ∧ j + 1 = htDbl l then authTop else sg.node (dblOff l + j)
def layerN (p : HTPos) (l : Nat) : Nat := htHeight l - shallow l (p.leafAt l) - 1
def layerRestM (p : HTPos) (sg : ParsedSig) (authTop : Node) (l : Nat) (ds : List Nat) (a0 : Node) : OracleComp HashSpec (Option ((Node × Node) × BitVec 256)) :=
  leafEndsM l (htTree l p.nat) (p.leafAt l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun ends =>
  hQuery (wireWotsLeaf l (htTree l p.nat) (p.leafAt l) ends) >>= fun la =>
  if l = 3 then htVerifyClimbM l (htTree l p.nat) (layerN p l + 1) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l)) (merkleNodeOf 0 la) 0
      (layerPath p sg authTop l a0) >>= fun x => pure (some ((0, 0), x.2))
  else htVerifyClimbM l (htTree l p.nat) (layerN p l) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l)) (merkleNodeOf 0 la) 0
      (layerPath p sg authTop l a0) >>= fun x =>
        pure (some (order (leafIdx l (p.leafAt l) / 2 ^ layerN p l) x.1 ((layerPath p sg authTop l a0).getD (layerN p l) 0), 0))
section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q : Query → Prop}
structure LayerOk (v : CircuitVals) (sw : Words) (sc : Ctrs) (p : HTPos) (sg : ParsedSig) (authTop : Node) (l : Fin 4) (msg : Node × Node) : Prop where
  pair : msg = msgPair v (wotsLeafAt l p)
  ctr : sg.ctr l = sc (wotsLeafAt l p)
  word : ∃ ds, sw (wotsLeafAt l p) = some ds ∧
    (List.range (htL l.val)).map (fun c => sg.chainLike (1 + htChainOff l.val + c)) = openedAt v l (treeAt l p) (wotsLeafAt l p).leaf ds
  rem : sg.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site (wotsLeafAt l p))))).1
  path : layerPath p sg authTop l.val (labelNode v (.inr (auth0Site (wotsLeafAt l p)))) =
    authPath ((List.range (htHeight l.val)).map (htRow v l (treeAt l p))) l.val (p.leafAt l.val)
def EndGood (v : CircuitVals) (p : HTPos) (l : Fin 4) (out : (Node × Node) × BitVec 256) : Prop :=
  if l.val = 3 then pkRootOf out.2 = pkRootOf (v.av topRootSite)
  else out.1 = (htVal v l (treeAt l p) (htHeight l.val - 1) 0, htVal v l (treeAt l p) (htHeight l.val - 1) 1)
end
end ShrincsGolfCandidate.S2795.Red
