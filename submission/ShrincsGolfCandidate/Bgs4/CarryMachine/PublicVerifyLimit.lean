import ShrincsGolfCandidate.Bgs4.CarryMachine.PublicRefinement

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.PublicVerifyLimit
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook
open PublicImages (submission)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
attribute [local irreducible] bgsVerifyFtsM verifyHtLoop decodeSig HMsgCarry.weak

theorem compBlocks_carry_le (h : Hash) (input : Message × PublicKey × Bytes S_BYTES) :
    compBlocks h (CarryScheme.verifyIdeal input) ≤ VERIFY_MAX_BLOCKS := by
  rcases input with ⟨msg,pk,sig⟩
  unfold CarryScheme.verifyIdeal
  dsimp only
  split
  · simp only [compBlocks_pure]; omega
  · cases hd : decodeSig sig with
    | none => simp only [compBlocks_pure]; omega
    | some p =>
      rw [compBlocks_bind,compBlocks_hQuery,blocks_wireHMsg,evalWithAnswerFn_hQuery]
      cases hw : HMsgCarry.weak (h (wireHMsg p.r msg)) with
      | none => simp only [compBlocks_pure]; exact (by decide)
      | some gd =>
        cases hr : decodeSig (CarryWire.restore (HMsgCarry.answerByte (h (wireHMsg p.r msg))) sig) with
        | none => simp only [compBlocks_pure]; exact (by decide)
        | some p' =>
          rw [compBlocks_bind,compBlocks_bgsVerifyFtsM,compBlocks_bind]
          have hht4 := compBlocks_verifyHtLoop_le h p' D_LAYERS gd.pos.toNat
            (evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf p'))) le_rfl
          generalize evalWithAnswerFn h (verifyHtLoop p' D_LAYERS gd.pos.toNat
            (evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf p')))) = res
          cases res with
          | none =>
            simp only [compBlocks_pure]
            simp only [D_LAYERS,BGS_VERIFY_BLOCKS,VERIFY_MAX_BLOCKS,htVerBound] at hht4 ⊢
            omega
          | some tr =>
            dsimp only
            split <;> (try simp only [compBlocks_pure])
            all_goals
              simp only [D_LAYERS,BGS_VERIFY_BLOCKS,VERIFY_MAX_BLOCKS,htVerBound] at hht4 ⊢
              omega

theorem compressionLimit : submission.VerificationCompressionLimit := by
  intro h input
  rw [PublicRefinement.verify_compressions h input]
  rcases input with ⟨msg,pk,sig⟩
  exact le_trans (Nat.mul_le_mul_left _ (compBlocks_carry_le h (msg,pk,CarryPublicWire.widen sig))) (by decide)
end ShrincsGolfCandidate.Bgs4.CarryMachine.PublicVerifyLimit
