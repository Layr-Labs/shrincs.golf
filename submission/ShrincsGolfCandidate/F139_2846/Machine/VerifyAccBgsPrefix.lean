import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsPrefix

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain (stack)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields (At)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 8000

private theorem target_eq {s t u : MachineState} {k c d : Nat}
    (ht : Steps verifyImage s k c t) (hu : Steps verifyImage s k d u) : t = u := by
  induction ht generalizing u d with
  | refl => cases hu; rfl
  | @step s s' t i k c hfetch hstep _ ih =>
    cases hu with
    | step hf hs htail =>
      rw [hfetch, Option.some.injEq] at hf
      subst_vars
      rw [hstep, Option.some.injEq] at hs
      subst_vars
      exact ih htail

private theorem steps_le_cycles {s t : MachineState} {k c : Nat}
    (h : Steps verifyImage s k c t) : k ≤ c := by
  induction h with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have hi : 0 < instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

open private startState start_eq from ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsEntry

abbrev ranges : List (Nat × Nat) :=
  VerifyBgsEntry.payloadRange ++ VerifyAccBgsDecodeEntry.frames ++ stackRanges

/-- Run digest decoding and initialize the BGS frame from an accepted H_MSG answer. -/
theorem run (s : MachineState) (a : BitVec 256)
    (hpc : s.pc = 0x108c#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hc : s.getReg .x22 = 1#64) (ha : AnswerAt s a) (hr : RodataAt verifyImage s) :
    ∃ t n c, Steps verifyImage s n c t ∧ n ≤ 5000 ∧ c ≤ 5000 ∧
      t.pc = 0x1df0#64 ∧ Saved t ∧ At t (decodeHMsg a) ∧
      t.getReg .x19 = 12#64 ∧ t.getReg .x15 = 24#64 ∧ t.getReg .x17 = 0x2000#64 ∧
      t.getReg .x27 = (chainSlot zeroNodeC).1 ∧ t.getReg .x23 = (chainSlot zeroNodeC).2.1 ∧
      t.getReg .x24 = (chainSlot zeroNodeC).2.2 ∧
      t.getMem payloadSlot = BitVec.ofNat 64 (hmsgPayload a) ∧ MemEqOutside ranges s t := by
  obtain ⟨u, hsu, hupc, hura, hud, hPayload, huAnswer, huMem, huReg⟩ :=
    VerifyBgsEntry.enter s a hpc hsp ha
  have he := (symRunAux_sound {} verifyImage s verify_block_108c 0x108c#64 14 startState
    VerifyBgsEntry.toDecode.res VerifyBgsEntry.toDecode codeAt_verify_block_108c
    (by simp [VerifyBgsEntry.toDecode.res])).1
  rw [start_eq s _ hpc hsp] at he
  have hu := target_eq hsu he
  subst u
  have hu22 := (huReg .x22 (by decide)).trans hc
  have huRo := rodata_frame huMem (by decide) (by decide) hr
  obtain ⟨v, vn, vc, huv, hvc, hvPc, hvAt, hvReg, hvMem⟩ :=
    VerifyAccBgsDecodeMain.decode_hmsg_spec _ a hupc rfl hud huAnswer huRo
      (by rw [hura]; decide)
  rw [hura] at hvPc
  have hvSp : v.getReg .x2 = VerifyStart.stack := hvReg _ (by decide)
  obtain ⟨w, hvw, hwPc, hwRa, hwDigest, hwMem, hwReg⟩ := VerifyBgsEntry.callBgs v hvPc hvSp
  have he' := (symRunAux_sound {} verifyImage v verify_block_10c0 0x10c0#64 4 startState
    VerifyBgsEntry.toBgs.res VerifyBgsEntry.toBgs codeAt_verify_block_10c0
    (by simp [VerifyBgsEntry.toBgs.res])).1
  rw [start_eq v _ hvPc hvSp] at he'
  have hu' := target_eq hvw he'
  subst w
  have hw (r : Reg) (h : r ∉ [.x1, .x2, .x10])
      (h' : r ∉ VerifyAccBgsDecodeMain.callerClobbers) :
      (VerifyBgsEntry.toBgs.res.toState v).getReg r = (VerifyBgsEntry.toDecode.res.toState s).getReg r :=
    (hwReg r h).trans (hvReg r h')
  obtain ⟨t, hwt, htPc, htSaved, htCount, htSize, htBase, ht0, ht1, ht2, htMem⟩ :=
    start _ hwPc rfl hwDigest hwRa (hw _ (by decide) (by decide))
      (hw _ (by decide) (by decide)) ((hw _ (by decide) (by decide)).trans hu22)
      (hw _ (by decide) (by decide))
  have hFrame : MemEqOutside stackRanges v t := by
    intro addr hadd
    rw [htMem addr hadd]
    simp only [MachineState.getMem, hwMem]
  have hvn := steps_le_cycles huv
  refine ⟨t, 13 + vn + 3 + 35, 16 + vc + 3 + 35,
    (((hsu.trans huv).trans hvw).trans hwt), by omega, by omega, htPc, htSaved,
    digest_frame hvAt hFrame, htCount, htSize, htBase, ht0, ht1, ht2, ?_, ?_⟩
  · exact (hFrame _ (by decide)).trans ((hvMem _ (by decide)).trans hPayload)
  · simpa only [ranges, List.append_assoc] using (huMem.append hvMem).append hFrame

theorem initial_owner {s : MachineState} {d : HMsgDecoded} (h : At s d) :
    (s.getWord32 (digest + 8#64)).signExtend 64 = BitVec.ofNat 64 d.uInit.val := by
  have hw : s.getWord32 (digest + 8#64) = BitVec.ofNat 32 d.uInit.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let j : Fin 4 := ⟨i / 8, by omega⟩
    have hword (j : Fin 4) :
        s.getByte (digest + BitVec.ofNat 64 (8 + j.val)) =
          extractByte (s.getMem (digest + 8#64)) j.val := by fin_cases j <;> rfl
    have hu := (hword j).symm.trans (h.initialOwner j)
    have he := congrArg (fun b : Byte => b.getLsbD (i % 8)) hu
    rw [extractByte_getLsbD, BitVec.getLsbD_extractLsb'] at he
    have hj : j.val * 8 + i % 8 = i := by dsimp [j]; omega
    have hj' : 8 * j.val + i % 8 = i := by dsimp [j]; omega
    have hk : i % 8 < 8 := Nat.mod_lt _ (by decide)
    simp only [hk, hj, hj', decide_true, Bool.true_and] at he
    change (extractWord32 (s.getMem (digest + 8#64)) 0).getLsbD i = _
    simp only [extractWord32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ofNat, Nat.zero_mul, Nat.shiftRight_zero, Nat.zero_add,
      show i < 64 by omega, hi, decide_true, Bool.true_and] at he ⊢
    exact he
  rw [hw, VerifyAccBgsDecodeEntry.sign_extend_small]
  have := d.uInit.isLt
  change d.uInit.val < 32 at this
  omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsPrefix
