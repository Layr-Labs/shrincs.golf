import ShrincsGolfCandidate.Bgs4.WidthCanonicalRoots
import ShrincsGolfCandidate.Bgs4.WidthWitness

namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme Security.Circuit
local instance : NeZero D_LAYERS := ⟨by decide⟩
set_option maxHeartbeats 350000

theorem canonical_step (h : Hash) (seed : BitVec 128) (v : CircuitVals)
    (hag : AgreesOnCircuit (WidthProjected.hash h) seed v) (gd : GoodDigest)
    (p : ParsedSig) (cs : WidthSigner.Counters) (cw : WidthSigner.Words)
    (hs : WidthSigner.Digests h v (posOf gd) cs cw)
    (hnodes : p.nodes = canonicalSigNodes v gd cw)
    (hc : ∀ l, (p.ctrsHt l).toNat = cs l) (n : Nat) (fs : List Bool) :
    let l : Fin D_LAYERS := ⟨D_LAYERS-(n+1),by unfold D_LAYERS;omega⟩
    longPath h p (n+1) (gd.pos.toNat/2^(htBitOffset l.val)) (beforeRoot v (posOf gd) l) fs =
    longPath h p n (htTree l.val gd.pos.toNat) (afterRoot v (posOf gd) l)
      (fs++WidthFlags.ht l.val (cw l)) := by
  let l : Fin D_LAYERS := ⟨D_LAYERS-(n+1),by unfold D_LAYERS;omega⟩
  let w := wotsLeafOfPos l (posOf gd)
  have hw := (evalWithAnswerFn_searchLoop_some _ _ _ _ _ _ _ (hs l)).2.2
  have hl : WidthBook.decode l.val (h (wireHWots l.val (htTree l.val gd.pos.toNat) (htLeaf l.val gd.pos.toNat)
      (cs l) (beforeRoot v (posOf gd) l))) = some (cw l) := hw
  have et := tree_correct hag gd cw l (WidthSigner.valid hs l).1
  let rp := gd.pos.toNat/2^htBitOffset l.val
  have rtree : rp/2^htHeight l.val = htTree l.val gd.pos.toNat := ht_remPos_div _ _
  have rleaf : rp%2^htHeight l.val = htLeaf l.val gd.pos.toNat := ht_remPos_mod _ _
  have used : WidthBook.decode l.val (h (wireHWots l.val (rp/2^htHeight l.val) (rp%2^htHeight l.val)
      (p.ctrsHt l).toNat (beforeRoot v (posOf gd) l))) = some (cw l) := by
    rw [rtree,rleaf,hc];exact hl
  change longPath h p (n+1) rp (beforeRoot v (posOf gd) l) fs = _
  rw [longPath]
  rw [used]
  dsimp only [Option.bind_some]
  rw [rtree,rleaf]
  rw [hnodes]
  exact congrArg (fun root => longPath h p n (htTree l.val gd.pos.toNat) root (fs++WidthFlags.ht l.val (cw l))) et

theorem canonical_path (h : Hash) (seed : BitVec 128) (v : CircuitVals)
    (hag : AgreesOnCircuit (WidthProjected.hash h) seed v) (gd : GoodDigest)
    (p : ParsedSig) (cs : WidthSigner.Counters) (cw : WidthSigner.Words)
    (hs : WidthSigner.Digests h v (posOf gd) cs cw)
    (hnodes : p.nodes = canonicalSigNodes v gd cw)
    (hc : ∀ l, (p.ctrsHt l).toNat = cs l) :
    longPath h p D_LAYERS gd.pos.toNat (evalWithAnswerFn (WidthProjected.hash h) (bgsVerifyFtsM gd p.nodes))
      (WidthFlags.forest gd) = some (v.nv topRootSite,WidthFlags.mask gd cw) := by
  have hf : evalWithAnswerFn (WidthProjected.hash h) (bgsVerifyFtsM gd p.nodes) = beforeRoot v (posOf gd) 0 := by
    rw [hnodes]; exact forest_correct hag gd cw
  rw [hf]
  let step := canonical_step h seed v hag gd p cs cw hs hnodes hc
  have e0 := step 3 (WidthFlags.forest gd)
  let m1 := WidthFlags.forest gd ++ WidthFlags.ht 0 (cw 0)
  let m2 := m1 ++ WidthFlags.ht 1 (cw 1)
  let m3 := m2 ++ WidthFlags.ht 2 (cw 2)
  have e1 := step 2 m1
  have e2 := step 1 m2
  have e3 := step 0 m3
  change longPath h p 4 (gd.pos.toNat / 2 ^ htBitOffset 0) (beforeRoot v (posOf gd) 0) _ = _ at e0
  change longPath h p 3 (gd.pos.toNat / 2 ^ htBitOffset 1) (beforeRoot v (posOf gd) 1) _ = _ at e1
  change longPath h p 2 (gd.pos.toNat / 2 ^ htBitOffset 2) (beforeRoot v (posOf gd) 2) _ = _ at e2
  change longPath h p 1 (gd.pos.toNat / 2 ^ htBitOffset 3) (beforeRoot v (posOf gd) 3) _ = _ at e3
  simp only [show htBitOffset 0=0 from rfl,pow_zero,Nat.div_one] at e0
  change longPath h p 4 gd.pos.toNat (beforeRoot v (posOf gd) 0) _ = _
  rw [e0]
  change longPath h p 3 (htTree 0 gd.pos.toNat) (afterRoot v (posOf gd) 0) m1 = _
  have root0 : afterRoot v (posOf gd) 0 = beforeRoot v (posOf gd) 1 := after_next v _ 0 (by decide)
  have pos0 : htTree 0 gd.pos.toNat=gd.pos.toNat/2^htBitOffset 1 := ht_remPos_next 0 (by decide) _
  rw [root0,pos0,e1]
  change longPath h p 2 (htTree 1 gd.pos.toNat) (afterRoot v (posOf gd) 1) m2 = _
  have root1 : afterRoot v (posOf gd) 1 = beforeRoot v (posOf gd) 2 := after_next v _ 1 (by decide)
  have pos1 : htTree 1 gd.pos.toNat=gd.pos.toNat/2^htBitOffset 2 := ht_remPos_next 1 (by decide) _
  rw [root1,pos1,e2]
  change longPath h p 1 (htTree 2 gd.pos.toNat) (afterRoot v (posOf gd) 2) m3 = _
  have root2 : afterRoot v (posOf gd) 2 = beforeRoot v (posOf gd) 3 := after_next v _ 2 (by decide)
  have pos2 : htTree 2 gd.pos.toNat=gd.pos.toNat/2^htBitOffset 3 := ht_remPos_next 2 (by decide) _
  rw [root2,pos2,e3]
  change some (afterRoot v (posOf gd) 3,m3 ++ WidthFlags.ht 3 (cw 3)) = _
  rw [after_top]
  change some (_,(((WidthFlags.forest gd ++ _) ++ _) ++ _) ++ _) =
    some (_,WidthFlags.forest gd ++ (WidthFlags.ht 0 (cw 0) ++ (WidthFlags.ht 1 (cw 1) ++
       (WidthFlags.ht 2 (cw 2) ++ (WidthFlags.ht 3 (cw 3) ++ [])))))
  simp only [List.append_nil,List.append_assoc]
#print axioms canonical_path
end ShrincsGolfCandidate.Bgs4.WidthPublic
