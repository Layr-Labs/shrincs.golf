import ShrincsGolfCandidate.Bgs4.CarryScheme
import ShrincsGolfCandidate.Bgs4.CarryTopPath
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Localize

namespace ShrincsGolfCandidate.Bgs4.CarryLocalize

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Codebook Scheme Wire Security.Circuit Ext2899.BlindGame2899

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- Root binding authenticates the restored byte, recovering the strict per-key
H_MSG event before the R97 family is invoked. Canonicality is for the skeleton. -/
theorem localize_forgery {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests)
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (CarryScheme.verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some ()) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeSig (CarryWire.restore (HMsgCarry.answerByte (h (wireHMsg p.r msg))) sig) = some p ∧
      HMsgCarry.strict (CarryCircuit.topPair v) (h (wireHMsg p.r msg)) = some gd ∧
      bgsDigestCoveredGT signedDigests gd ∧
      (∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
      p = canonicalParsedSig v gd cws p.r ctrs ∧
      sig = CarryWire.skeleton (encodeSig (canonicalParsedSig v gd cws p.r ctrs)) := by
  unfold CarryScheme.verifyIdeal at hver
  dsimp only at hver
  by_cases hcarry : CarryWire.carry sig = 0
  case neg => simp only [hcarry, ne_eq, not_false_eq_true, if_true, evalWithAnswerFn_pure] at hver; cases hver
  rw [if_neg (not_not_intro hcarry)] at hver
  cases hs : decodeSig sig with
  | none => simp only [hs, evalWithAnswerFn_pure] at hver; cases hver
  | some skel =>
    simp only [hs, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
    cases hmsg : HMsgCarry.weak (h (wireHMsg skel.r msg)) with
    | none => simp only [hmsg, evalWithAnswerFn_pure] at hver; cases hver
    | some gd =>
      rw [hmsg] at hver
      obtain ⟨p, hd, hr⟩ := CarryCodec.decode_restore_exists hs (HMsgCarry.answerByte (h (wireHMsg skel.r msg)))
      rw [hd] at hver
      dsimp only at hver
      rw [evalWithAnswerFn_bind] at hver
      set frRoot := evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf p)) with hfr_def
      rw [evalWithAnswerFn_bind] at hver
      cases hht : evalWithAnswerFn h (verifyHtLoop p D_LAYERS gd.pos.toNat frRoot) with
      | none => rw [hht] at hver; simp at hver
      | some topRoot =>
        rw [hht] at hver
        dsimp only at hver
        split_ifs at hver with htop
        · let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
          have henc := decodeSig_encodable hd
          have hctr24 : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24 := fun l =>
            lt_of_lt_of_le (henc.1 l) (le_trans (htMaxCtr_le l.val) (by decide))
          obtain ⟨hfrEq, hhtAll⟩ := verifyHtLoop_backward hrun.toUniv p hctr24 pos gd.inRange frRoot topRoot hht htop
          obtain ⟨hcov, hbgsLayers, hbgsAuth⟩ := bgsVerifyFtsM_backward2899 hrun gd (bgsNodesOf p)
            (by rw [← hfr_def]; exact hfrEq)
          let ctrs : Fin D_LAYERS → Nat := fun l => Classical.choose (hhtAll l)
          let cws : Fin D_LAYERS → WotsDigits := fun l => Classical.choose (Classical.choose_spec (hhtAll l))
          have hlayerSpec : ∀ l : Fin D_LAYERS,
              let w := wotsLeafOfPos l pos
              signedWots w = some (ctrs l, cws l) ∧
              p.ctrsHt l = ctrs l ∧
              reconstructWotsChains l.val (cws l) (htStep1Of p l.val) (htOthersOf p l.val) =
                htSavedChains v l w.tree w.leaf (cws l) ∧
              htAuthOf p l.val = htAuthPiece v pos l :=
            fun l => Classical.choose_spec (Classical.choose_spec (hhtAll l))
          have hpieces : ∀ l : Fin D_LAYERS,
              [htStep1Of p l.val] = htStep1Piece v pos cws l ∧
              htOthersOf p l.val = htOthersPiece v pos cws l ∧
              htAuthOf p l.val = htAuthPiece v pos l := by
            intro l
            obtain ⟨_, _, hrec, hauth⟩ := hlayerSpec l
            have hlen : (htSavedChains v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l)).length =
                htL l.val := by simp only [htSavedChains, List.length_map, List.length_finRange]
            have hsplit := reconstructWotsChains_split (v := cws l) hlen
            rw [← hsplit] at hrec
            have hlenRm : (removeAt (step1Idx l.val (cws l))
                (htSavedChains v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l))).length =
                htL l.val - 1 := by
              rw [length_removeAt (by rw [hlen]; exact step1Idx_lt _ _), hlen]
            obtain ⟨h1, h2⟩ := reconstructWotsChains_inj (length_htOthersOf p l.val) hlenRm hrec
            exact ⟨by rw [h1]; rfl, h2, hauth⟩
          have hbgsAll := bgsSlices_eq_canonical v gd (bgsNodesOf p) hbgsLayers hbgsAuth
          have hpEq : p = canonicalParsedSig v gd cws p.r ctrs :=
            parsedSig_eq_canonical hbgsAll hpieces (fun l => (hlayerSpec l).2.1)
          have hbyte : CarryWire.carry (encodeSig p) = HMsgCarry.answerByte (h (wireHMsg skel.r msg)) := by
            rw [encodeSig_of_decodeSig hd]
            exact CarryWire.carry_widen _ _
          have hauth : htAuthOf p 3 = htAuthPiece v pos ⟨3, by decide⟩ := (hlayerSpec ⟨3, by decide⟩).2.2.2
          have hstrict := CarryTopPath.strict_of_auth hmsg hauth hbyte
          have hnorm := CarryCodec.normalized_of_decode hs
          have hskel : CarryWire.skeleton sig = sig :=
            (CarryWire.skeleton_eq_self_iff sig).mpr ⟨hnorm, hcarry⟩
          refine ⟨p, gd, ctrs, cws, ?_, ?_, hcov, fun l => (hlayerSpec l).1, hpEq, ?_⟩
          · exact (congrArg (fun r => decodeSig (CarryWire.restore
              (HMsgCarry.answerByte (h (wireHMsg r msg))) sig)) hr).trans hd
          · exact (congrArg (fun r => HMsgCarry.strict (CarryCircuit.topPair v)
              (h (wireHMsg r msg))) hr).trans hstrict
          · rw [← hpEq, encodeSig_of_decodeSig hd, CarryWire.skeleton_restore, hskel]
        · simp at hver

end ShrincsGolfCandidate.Bgs4.CarryLocalize
