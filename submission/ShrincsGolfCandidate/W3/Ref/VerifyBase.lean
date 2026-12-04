import ShrincsGolfCandidate.W3.Ref.OctMerge
import ShrincsGolfCandidate.W3.Prog.Verify
import ShrincsGolfCandidate.ShrincsRvTactic

/-!
# Wave 3 Verifier Base Infrastructure: `shrincs_block` Witnesses, `InputMem`, Wire Extraction, and `stagePkCheck`

Shared foundation for `VerifyCpors`, `VerifyHt`, and `VerifyTop`:
* `pcOf`, `codeAt_of_stage`, `fetch_stage_at`, `codeAt_entry`, and all 28 kernel-checked
  `shrincs_block` witnesses for straight-line segments of `verifyMain`.
* `InputMem`, `inputMem_of_mem_lt`, `inputMem_of_byte_lt`, `initialState_verify_ok`.
* Wire-codec slice extraction from `BytesAt s 0x80 (encodeSig p)` for `rlo`, `cp.chain`,
  `cp.oct` (including `AuthListAt`), `rhc`, HT layer nodes (`wotsSig`, `xmssAuth`), and `wotsCtr`.
* Stage 4 (`exec_stagePkCheck`, `idx 502..509`, `≤ 10` cycles).
-/

namespace ShrincsGolfCandidate.W3.Ref
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Asm ShrincsGolfCandidate.W3.Spec ShrincsGolfCandidate.W3.Prog
open RiscvZkvm.Rv64 MachineState OracleComp

/-! ### 1. Concrete PC helper, `CodeAt` slices, and `shrincs_block` witnesses -/

/-- Byte address of instruction index `i` in `verifyImage`. -/
def pcOf (i : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * i)

theorem codeAt_of_stage {baseIdx off len : Nat} {stage : List (BitVec 32)}
    (hstage : CodeAt verifyImage (pcOf baseIdx) stage)
    (hle : off + len ≤ stage.length) :
    CodeAt verifyImage (pcOf (baseIdx + off)) ((stage.drop off).take len) := by
  have hsplit : stage = stage.take off ++ ((stage.drop off).take len ++ stage.drop (off + len)) := by
    conv_lhs => rw [← List.take_append_drop off stage]
    congr 1
    conv_lhs => rw [← List.take_append_drop len (stage.drop off)]
    rw [List.drop_drop]
  have hsub := codeAt_slice (pre := stage.take off) (mid := (stage.drop off).take len)
    (post := stage.drop (off + len)) (by rw [List.append_assoc, ← hsplit]; exact hstage)
  have hpc : pcOf baseIdx + BitVec.ofNat 64 (4 * (stage.take off).length) = pcOf (baseIdx + off) := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
    unfold pcOf; rw [add_word_const]
    exact congrArg (0x1000#64 + ·) (congrArg (BitVec.ofNat 64) (by omega))
  rwa [hpc] at hsub

theorem fetch_stage_at {baseIdx off : Nat} {stage : List (BitVec 32)} {w : BitVec 32}
    {ins : Instruction} {s : MachineState}
    (hstage : CodeAt verifyImage (pcOf baseIdx) stage)
    (hget : stage[off]? = some w)
    (hdec : decodeInstruction w = some ins)
    (hpc : s.pc = pcOf (baseIdx + off)) :
    fetch verifyImage s = some ins := by
  have hpc' : s.pc = pcOf baseIdx + BitVec.ofNat 64 (4 * off) := by
    rw [hpc]; unfold pcOf; rw [add_word_const]
    exact congrArg (0x1000#64 + ·) (congrArg (BitVec.ofNat 64) (by omega))
  exact codeAt_fetch_at hstage hget hdec hpc'

theorem codeAt_entry : CodeAt verifyImage (pcOf 0) [j (fwd21 0 OFF_VERIFY_MAIN)] := by
  have h : CodeAt verifyImage 0x1000#64 ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ (verifyHelpers ++ verifyMain)) := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · have : ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ (verifyHelpers ++ verifyMain)).length = 510 := by
        simp only [List.length_append, List.length_singleton, verifyHelpers_length, verifyMain_length]
      rw [this]; decide
    · change ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ (verifyHelpers ++ verifyMain)) <+: verifyCode.drop 0
      simp only [List.drop_zero, verifyCode, List.append_assoc]; exact List.prefix_rfl
  have hsub := codeAt_slice (pre := []) (mid := [j (fwd21 0 OFF_VERIFY_MAIN)])
    (post := verifyHelpers ++ verifyMain) (by simpa using h)
  simpa [pcOf] using hsub

-- Kernel-checked `shrincs_block` straight-line witnesses for `verifyMain`
shrincs_block blk_entry := symRun {} [j (fwd21 0 OFF_VERIFY_MAIN)] (pcOf 0) 4

-- stageHmsg (base 290, len 70)
shrincs_block blk_H1    := symRun {} ((stageHmsg.drop 0).take 4) (pcOf 290) 8
shrincs_block blk_H2b   := symRun {} ((stageHmsg.drop 6).take 4) (pcOf 296) 8
shrincs_block blk_H3    := symRun {} ((stageHmsg.drop 10).take 5) (pcOf 300) 8
shrincs_block blk_H4    := symRun {} ((stageHmsg.drop 15).take 4) (pcOf 305) 8
shrincs_block blk_H5    := symRun {} ((stageHmsg.drop 24).take 4) (pcOf 314) 8
shrincs_block blk_H6    := symRun {} ((stageHmsg.drop 30).take 5) (pcOf 320) 8
shrincs_block blk_H_unp := symRun { noAlias := true } ((stageHmsg.drop 35).take 15) (pcOf 325) 20
shrincs_block blk_H7    := symRun {} ((stageHmsg.drop 51).take 3) (pcOf 341) 8
shrincs_block blk_H8    := symRun {} ((stageHmsg.drop 54).take 4) (pcOf 344) 8
shrincs_block blk_H9    := symRun {} ((stageHmsg.drop 61).take 7) (pcOf 351) 12

-- stageCpors (base 360, len 44)
shrincs_block blk_C0    := symRun {} ((stageCpors.drop 0).take 7) (pcOf 360) 10
shrincs_block blk_C1    := symRun { noAlias := true } ((stageCpors.drop 7).take 19) (pcOf 367) 24
shrincs_block blk_C2    := symRun { noAlias := true } ((stageCpors.drop 26).take 7) (pcOf 386) 10
shrincs_block blk_C3    := symRun {} ((stageCpors.drop 34).take 6) (pcOf 394) 10
shrincs_block blk_C4    := symRun { noAlias := true } ((stageCpors.drop 40).take 4) (pcOf 400) 8

-- stageHt (base 404, len 98)
shrincs_block blk_T0    := symRun {} ((stageHt.drop 0).take 6) (pcOf 404) 10
shrincs_block blk_T_hp9 := symRun {} ((stageHt.drop 8).take 4) (pcOf 412) 8
shrincs_block blk_T_hp8 := symRun {} ((stageHt.drop 12).take 3) (pcOf 416) 8
shrincs_block blk_T1    := symRun {} ((stageHt.drop 15).take 6) (pcOf 419) 10
shrincs_block blk_T2    := symRun { noAlias := true } ((stageHt.drop 21).take 11) (pcOf 425) 16
shrincs_block blk_T3    := symRun {} ((stageHt.drop 41).take 3) (pcOf 445) 8
shrincs_block blk_W1    := symRun { noAlias := true } ((stageHt.drop 44).take 5) (pcOf 448) 8
shrincs_block blk_W2    := symRun {} ((stageHt.drop 50).take 10) (pcOf 454) 14
shrincs_block blk_W3    := symRun { noAlias := true } ((stageHt.drop 60).take 7) (pcOf 464) 10
shrincs_block blk_T4    := symRun {} ((stageHt.drop 68).take 7) (pcOf 472) 10
shrincs_block blk_T5    := symRun {} ((stageHt.drop 75).take 3) (pcOf 479) 8
shrincs_block blk_T6    := symRun { noAlias := true } ((stageHt.drop 83).take 10) (pcOf 487) 14
shrincs_block blk_T7    := symRun {} ((stageHt.drop 93).take 4) (pcOf 497) 8

/-! ### 2. `InputMem`, `initialState`, and wire-codec extraction -/

/-- Immutable input region (`< 0x2000`): `message`, `publicKey`, and `signature`. -/
def InputMem (s : MachineState) (msg : Message) (pk : PublicKey) (sig : Bytes SIG_BYTES) : Prop :=
  BytesAt s (BitVec.ofNat 64 ADDR_MESSAGE) msg ∧
  Words16At s (BitVec.ofNat 64 ADDR_PUBLICKEY) pk ∧
  BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) sig

theorem inputMem_of_mem_lt {s1 s2 : MachineState} {msg : Message} {pk : PublicKey}
    {sig : Bytes SIG_BYTES} (h : InputMem s1 msg pk sig)
    (hmem : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → s2.getMem wa = s1.getMem wa) :
    InputMem s2 msg pk sig := by
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hlt : (BitVec.ofNat 64 ADDR_MESSAGE + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
      have : ADDR_MESSAGE = 0 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [getByte_eq_of_getMem_lt hlt hmem]; exact h.1 i hi
  · constructor
    · rw [hmem _ (by decide) (by decide)]; exact h.2.1.1
    · rw [hmem _ (by decide) (by decide)]; exact h.2.1.2
  · intro i hi
    have hSIG : SIG_BYTES = 3939 := rfl
    have hAS : ADDR_SIGNATURE = 0x80 := rfl
    have hlt : (BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [getByte_eq_of_getMem_lt hlt hmem]; exact h.2.2 i hi

theorem inputMem_of_byte_lt {s1 s2 : MachineState} {msg : Message} {pk : PublicKey}
    {sig : Bytes SIG_BYTES} (h : InputMem s1 msg pk sig)
    (hb : ∀ a : Word, a.toNat < ADDR_HASH_IN → s2.getByte a = s1.getByte a) :
    InputMem s2 msg pk sig := by
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hlt : (BitVec.ofNat 64 ADDR_MESSAGE + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
      have : ADDR_MESSAGE = 0 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hb _ hlt]; exact h.1 i hi
  · apply words16At_of_bytesAt (by decide) (by decide)
    intro i hi
    have hlt : (BitVec.ofNat 64 ADDR_PUBLICKEY + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
      have : ADDR_PUBLICKEY = 0x40 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hb _ hlt]
    exact bytesAt_of_words16At (by decide) (by decide) h.2.1 i hi
  · intro i hi
    have hSIG : SIG_BYTES = 3939 := rfl
    have hAS : ADDR_SIGNATURE = 0x80 := rfl
    have hlt : (BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hb _ hlt]; exact h.2.2 i hi

theorem initialState_verify_ok (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .verify = verifyImage)
    (msg : Message) (pk : PublicKey) (sig : Bytes Spec.W3_SIZES.signature) :
    let s0 := initialState submission .verify
      (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig)
    s0.pc = pcOf 0 ∧ InputMem s0 msg pk sig := by
  rcases submission with ⟨sizes, layout, image⟩
  dsimp only at hs hl hi
  subst hs; subst hl
  dsimp only [initialState, cast_eq, inputBuffers, W3_LAYOUT, List.foldl]
  rw [hi]
  have hdata : verifyImage.data = [] := rfl
  rw [hdata]; simp only [MachineState.writeBytesAsWords]
  set s1 := Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 ADDR_MESSAGE) (ShrincsGolf.bytes msg)
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 ADDR_PUBLICKEY) (ShrincsGolf.bytes pk)
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 ADDR_SIGNATURE) (ShrincsGolf.bytes sig)
  have hlenM : (ShrincsGolf.bytes msg).length = 32 := by simp [ShrincsGolf.bytes]
  have hlenP : (ShrincsGolf.bytes pk).length = 16 := by simp [ShrincsGolf.bytes]
  have hlenS : (ShrincsGolf.bytes sig).length = SIG_BYTES := by simp [ShrincsGolf.bytes, Spec.W3_SIZES]
  have hpc0 : (s3.setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage))).pc = pcOf 0 := by
    simp only [s3, s2, s1, pc_setReg, pc_writeBytesAsWords]
    rfl
  refine ⟨hpc0, ?_, ?_, ?_⟩
  · intro i hi_lt
    simp only [getByte_setReg]
    have hto : (BitVec.ofNat 64 ADDR_MESSAGE + BitVec.ofNat 64 i).toNat = i := by
      have : ADDR_MESSAGE = 0 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [getByte_writeBytesAsWords_out s2 _ _ (by decide) (by rw [hlenS]; decide) _
          (Or.inl (by rw [hto, show (BitVec.ofNat 64 ADDR_SIGNATURE).toNat = 0x80 by decide]; omega))]
    rw [getByte_writeBytesAsWords_out s1 _ _ (by decide) (by rw [hlenP]; decide) _
          (Or.inl (by rw [hto, show (BitVec.ofNat 64 ADDR_PUBLICKEY).toNat = 0x40 by decide]; omega))]
    exact bytesAt_of_writeBytesAsWords (by decide) (by decide) msg i hi_lt
  · apply words16At_of_bytesAt (by decide) (by decide)
    intro i hi_lt
    simp only [getByte_setReg]
    have hto : (BitVec.ofNat 64 ADDR_PUBLICKEY + BitVec.ofNat 64 i).toNat = 0x40 + i := by
      have : ADDR_PUBLICKEY = 0x40 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [getByte_writeBytesAsWords_out s2 _ _ (by decide) (by rw [hlenS]; decide) _
          (Or.inl (by rw [hto, show (BitVec.ofNat 64 ADDR_SIGNATURE).toNat = 0x80 by decide]; omega))]
    exact bytesAt_of_writeBytesAsWords (by decide) (by decide) pk i hi_lt
  · intro i hi_lt
    simp only [getByte_setReg]
    exact bytesAt_of_writeBytesAsWords (by decide) (by decide) sig i hi_lt

/-! #### Wire-codec slice extraction from `BytesAt s 0x80 (encodeSig p)` -/

theorem bytesAt_sig_rlo {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) :
    BytesAt s (BitVec.ofNat 64 0x80) p.rlo := by
  have h := bytesAt_slice hsig 0 16 (by decide)
  have hextr : (encodeSig p).extractLsb' 0 128 = p.rlo := by
    simp only [encodeSig, BitVec.extractLsb'_cast]
    exact extractLsb'_leCat_left _ _
  have haddr : BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x80 := by decide
  rw [haddr] at h; simpa only [Nat.mul_zero, hextr] using h

theorem bytesAt_sig_cp {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) :
    BytesAt s (BitVec.ofNat 64 0x90) (encodeCp p.cp) := by
  have h := bytesAt_slice hsig 16 CP_BYTES (by decide)
  have hextr : (encodeSig p).extractLsb' (8 * 16) (8 * CP_BYTES) = encodeCp p.cp := by
    simp only [encodeSig, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_ge _ _ (by omega)]
    exact extractLsb'_leCat_left _ _
  have haddr : BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 16 = BitVec.ofNat 64 0x90 := by decide
  rwa [haddr, hextr] at h

theorem words16At_sig_cpChain {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) (j : Fin 9) :
    Words16At s (BitVec.ofNat 64 (0x90 + 16 * j.val)) (p.cp.chain j) := by
  have hj : j.val < 9 := j.isLt
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hC := bytesAt_sig_cp hsig
  have hB := bytesAt_slice hC (16 * j.val) 16 (by unfold CP_BYTES CP_K CP_MMAX; omega)
  have haddr : BitVec.ofNat 64 0x90 + BitVec.ofNat 64 (16 * j.val) =
      BitVec.ofNat 64 (0x90 + 16 * j.val) := by rw [← BitVec.ofNat_add]
  have hextr : (encodeCp p.cp).extractLsb' (8 * (16 * j.val)) (8 * 16) = p.cp.chain j := by
    simp only [encodeCp, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_le _ _ (by omega)]
    have hidx : 8 * (16 * j.val) = j.val * 128 := by omega
    rw [hidx]; exact extractLsb'_leCatVec p.cp.chain j
  rw [haddr, hextr] at hB
  have hto : (BitVec.ofNat 64 (0x90 + 16 * j.val)).toNat = 0x90 + 16 * j.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact words16At_of_bytesAt (by rw [hto]; omega) (by rw [hto]; omega) hB

theorem words16At_sig_cpOct {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) (j : Fin 92) :
    Words16At s (BitVec.ofNat 64 (0x120 + 16 * j.val)) (p.cp.oct j) := by
  have hj : j.val < 92 := j.isLt
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hC := bytesAt_sig_cp hsig
  have hB := bytesAt_slice hC (144 + 16 * j.val) 16 (by unfold CP_BYTES CP_K CP_MMAX; omega)
  have haddr : BitVec.ofNat 64 0x90 + BitVec.ofNat 64 (144 + 16 * j.val) =
      BitVec.ofNat 64 (0x120 + 16 * j.val) := by
    rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hextr : (encodeCp p.cp).extractLsb' (8 * (144 + 16 * j.val)) (8 * 16) = p.cp.oct j := by
    simp only [encodeCp, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_ge _ _ (by omega)]
    have hsub : 8 * (144 + 16 * j.val) - 9 * 128 = j.val * 128 := by omega
    rw [hsub]; exact extractLsb'_leCatVec p.cp.oct j
  rw [haddr, hextr] at hB
  have hto : (BitVec.ofNat 64 (0x120 + 16 * j.val)).toNat = 0x120 + 16 * j.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact words16At_of_bytesAt (by rw [hto]; omega) (by rw [hto]; omega) hB

theorem authListAt_sig_cpOct {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) :
    AuthListAt s 0x120#64 (List.ofFn p.cp.oct) := by
  intro j hj
  have hj92 : j < 92 := by simpa [List.length_ofFn] using hj
  have h := words16At_sig_cpOct hsig ⟨j, hj92⟩
  have haddr : 0x120#64 + BitVec.ofNat 64 (16 * j) = BitVec.ofNat 64 (0x120 + 16 * j) := by
    rw [← BitVec.ofNat_add]
  rw [haddr, List.getElem_ofFn]; exact h

theorem bytesAt_sig_rhc {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) :
    BytesAt s (BitVec.ofNat 64 0x0FD0) p.rhc := by
  have h := bytesAt_slice hsig OFF_RHC 4 (by unfold OFF_RHC SIG_BYTES; omega)
  have hextr : (encodeSig p).extractLsb' (8 * OFF_RHC) (8 * 4) = p.rhc := by
    simp only [encodeSig, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_ge _ _ (by unfold OFF_RHC; omega)]
    rw [extractLsb'_leCat_of_ge _ _ (by unfold OFF_RHC CP_BYTES CP_K CP_MMAX; omega)]
    rw [extractLsb'_leCat_of_ge _ _ (by unfold OFF_RHC CP_BYTES CP_K CP_MMAX HT_NODE_BYTES; omega)]
    have hsub : 8 * OFF_RHC - 8 * 16 - 8 * CP_BYTES - 8 * HT_NODE_BYTES = 0 := by
      unfold OFF_RHC CP_BYTES CP_K CP_MMAX HT_NODE_BYTES; omega
    rw [hsub]; exact extractLsb'_leCat_left _ _
  have haddr : BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 OFF_RHC = BitVec.ofNat 64 0x0FD0 := by decide
  rwa [haddr, hextr] at h

theorem bytesAt_sig_htCtrs {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) :
    BytesAt s (BitVec.ofNat 64 0x0FD4) p.ht.l0.wotsCtr ∧
    BytesAt s (BitVec.ofNat 64 0x0FD7) p.ht.l1.wotsCtr ∧
    BytesAt s (BitVec.ofNat 64 0x0FDA) p.ht.l2.wotsCtr ∧
    BytesAt s (BitVec.ofNat 64 0x0FDD) p.ht.l3.wotsCtr ∧
    BytesAt s (BitVec.ofNat 64 0x0FE0) p.ht.l4.wotsCtr := by
  have hC := bytesAt_slice hsig OFF_WOTS_CTR 15 (by unfold OFF_WOTS_CTR SIG_BYTES; omega)
  have hextrC : (encodeSig p).extractLsb' (8 * OFF_WOTS_CTR) (8 * 15) = encodeCtrs p.ht := by
    simp only [encodeSig, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_ge _ _ (by unfold OFF_WOTS_CTR; omega)]
    rw [extractLsb'_leCat_of_ge _ _ (by unfold OFF_WOTS_CTR CP_BYTES CP_K CP_MMAX; omega)]
    rw [extractLsb'_leCat_of_ge _ _ (by unfold OFF_WOTS_CTR CP_BYTES CP_K CP_MMAX HT_NODE_BYTES; omega)]
    have hsub : 8 * OFF_WOTS_CTR - 8 * 16 - 8 * CP_BYTES - 8 * HT_NODE_BYTES = 8 * 4 := by
      unfold OFF_WOTS_CTR CP_BYTES CP_K CP_MMAX HT_NODE_BYTES; omega
    rw [hsub]; exact extractLsb'_leCat_right _ _
  have haddrC : BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 OFF_WOTS_CTR = BitVec.ofNat 64 0x0FD4 := by decide
  rw [haddrC, hextrC] at hC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := bytesAt_slice hC 0 3 (by omega)
    have hx : (encodeCtrs p.ht).extractLsb' 0 24 = p.ht.l0.wotsCtr := by
      simp only [encodeCtrs, BitVec.extractLsb'_cast]; exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 0x0FD4 + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x0FD4 := by decide
    rw [ha] at h; simpa only [Nat.mul_zero, hx] using h
  · have h := bytesAt_slice hC 3 3 (by omega)
    have hx : (encodeCtrs p.ht).extractLsb' (8 * 3) (8 * 3) = p.ht.l1.wotsCtr := by
      simp only [encodeCtrs, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by omega)]; exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 0x0FD4 + BitVec.ofNat 64 3 = BitVec.ofNat 64 0x0FD7 := by decide
    rwa [ha, hx] at h
  · have h := bytesAt_slice hC 6 3 (by omega)
    have hx : (encodeCtrs p.ht).extractLsb' (8 * 6) (8 * 3) = p.ht.l2.wotsCtr := by
      simp only [encodeCtrs, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by omega), extractLsb'_leCat_of_ge _ _ (by omega)]
      exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 0x0FD4 + BitVec.ofNat 64 6 = BitVec.ofNat 64 0x0FDA := by decide
    rwa [ha, hx] at h
  · have h := bytesAt_slice hC 9 3 (by omega)
    have hx : (encodeCtrs p.ht).extractLsb' (8 * 9) (8 * 3) = p.ht.l3.wotsCtr := by
      simp only [encodeCtrs, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by omega), extractLsb'_leCat_of_ge _ _ (by omega),
        extractLsb'_leCat_of_ge _ _ (by omega)]
      exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 0x0FD4 + BitVec.ofNat 64 9 = BitVec.ofNat 64 0x0FDD := by decide
    rwa [ha, hx] at h
  · have h := bytesAt_slice hC 12 3 (by omega)
    have hx : (encodeCtrs p.ht).extractLsb' (8 * 12) (8 * 3) = p.ht.l4.wotsCtr := by
      simp only [encodeCtrs, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by omega), extractLsb'_leCat_of_ge _ _ (by omega),
        extractLsb'_leCat_of_ge _ _ (by omega)]
      exact extractLsb'_leCat_right _ _
    have ha : BitVec.ofNat 64 0x0FD4 + BitVec.ofNat 64 12 = BitVec.ofNat 64 0x0FE0 := by decide
    rwa [ha, hx] at h

theorem bytesAt_sig_htLayers {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) :
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0)) (encodeLayerNodes p.ht.l0) ∧
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L1)) (encodeLayerNodes p.ht.l1) ∧
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L2)) (encodeLayerNodes p.ht.l2) ∧
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L3)) (encodeLayerNodes p.ht.l3) ∧
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L4)) (encodeLayerNodes p.ht.l4) := by
  have hln9 : layerNodeBytes 9 = 464 := rfl
  have hln8 : layerNodeBytes 8 = 448 := rfl
  have hH := bytesAt_slice hsig OFF_HT_L0 HT_NODE_BYTES (by unfold OFF_HT_L0 HT_NODE_BYTES SIG_BYTES; omega)
  have hextrH : (encodeSig p).extractLsb' (8 * OFF_HT_L0) (8 * HT_NODE_BYTES) = encodeHtNodes p.ht := by
    simp only [encodeSig, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_ge _ _ (by unfold OFF_HT_L0; omega),
      extractLsb'_leCat_of_ge _ _ (by unfold OFF_HT_L0 CP_BYTES CP_K CP_MMAX; omega)]
    have hsub : 8 * OFF_HT_L0 - 8 * 16 - 8 * CP_BYTES = 0 := by unfold OFF_HT_L0 CP_BYTES CP_K CP_MMAX; omega
    rw [hsub]; exact extractLsb'_leCat_left _ _
  have haddrH : BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 OFF_HT_L0 =
      BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) := by rw [← BitVec.ofNat_add]
  rw [haddrH, hextrH] at hH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := bytesAt_slice hH 0 (layerNodeBytes 9) (by rw [hln9]; unfold HT_NODE_BYTES; omega)
    have hx : (encodeHtNodes p.ht).extractLsb' 0 (8 * layerNodeBytes 9) = encodeLayerNodes p.ht.l0 := by
      simp only [encodeHtNodes, BitVec.extractLsb'_cast]; exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) + BitVec.ofNat 64 0 =
        BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) := by decide
    rw [ha] at h; simpa only [Nat.mul_zero, hx] using h
  · have h := bytesAt_slice hH 464 (layerNodeBytes 9) (by rw [hln9]; unfold HT_NODE_BYTES; omega)
    have hx : (encodeHtNodes p.ht).extractLsb' (8 * 464) (8 * layerNodeBytes 9) = encodeLayerNodes p.ht.l1 := by
      simp only [encodeHtNodes, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by simp only [hln9]; omega)]
      have hsub : 8 * 464 - 8 * layerNodeBytes 9 = 0 := by simp only [hln9]
      rw [hsub]; exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) + BitVec.ofNat 64 464 =
        BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L1) := by decide
    rwa [ha, hx] at h
  · have h := bytesAt_slice hH 928 (layerNodeBytes 9) (by rw [hln9]; unfold HT_NODE_BYTES; omega)
    have hx : (encodeHtNodes p.ht).extractLsb' (8 * 928) (8 * layerNodeBytes 9) = encodeLayerNodes p.ht.l2 := by
      simp only [encodeHtNodes, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by simp only [hln9]; omega),
        extractLsb'_leCat_of_ge _ _ (by simp only [hln9]; omega)]
      have hsub : 8 * 928 - 8 * layerNodeBytes 9 - 8 * layerNodeBytes 9 = 0 := by simp only [hln9]
      rw [hsub]; exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) + BitVec.ofNat 64 928 =
        BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L2) := by decide
    rwa [ha, hx] at h
  · have h := bytesAt_slice hH 1392 (layerNodeBytes 8) (by rw [hln8]; unfold HT_NODE_BYTES; omega)
    have hx : (encodeHtNodes p.ht).extractLsb' (8 * 1392) (8 * layerNodeBytes 8) = encodeLayerNodes p.ht.l3 := by
      simp only [encodeHtNodes, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by simp only [hln9]; omega),
        extractLsb'_leCat_of_ge _ _ (by simp only [hln9]; omega),
        extractLsb'_leCat_of_ge _ _ (by simp only [hln9]; omega)]
      have hsub : 8 * 1392 - 8 * layerNodeBytes 9 - 8 * layerNodeBytes 9 - 8 * layerNodeBytes 9 = 0 := by simp only [hln9]
      rw [hsub]; exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) + BitVec.ofNat 64 1392 =
        BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L3) := by decide
    rwa [ha, hx] at h
  · have h := bytesAt_slice hH 1840 (layerNodeBytes 8) (by rw [hln8]; unfold HT_NODE_BYTES; omega)
    have hx : (encodeHtNodes p.ht).extractLsb' (8 * 1840) (8 * layerNodeBytes 8) = encodeLayerNodes p.ht.l4 := by
      simp only [encodeHtNodes, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by simp only [hln9]; omega),
        extractLsb'_leCat_of_ge _ _ (by simp only [hln9]; omega),
        extractLsb'_leCat_of_ge _ _ (by simp only [hln9]; omega)]
      have hsub : 8 * 1840 - 8 * layerNodeBytes 9 - 8 * layerNodeBytes 9 - 8 * layerNodeBytes 9 = 8 * layerNodeBytes 8 := by
        simp only [hln9, hln8]
      rw [hsub]; exact extractLsb'_leCat_right _ _
    have ha : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) + BitVec.ofNat 64 1840 =
        BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L4) := by decide
    rwa [ha, hx] at h

theorem words16At_layerNodes_wotsSig {s : MachineState} {hp : Nat} {base : Word} {lsig : LayerSig hp}
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + 320 ≤ MEMORY_BYTES)
    (hL : BytesAt s base (encodeLayerNodes lsig)) (c : Fin 20) :
    Words16At s (base + BitVec.ofNat 64 (16 * c.val)) (lsig.wotsSig c) := by
  have hc : c.val < 20 := c.isLt
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have h := bytesAt_slice hL (16 * c.val) 16
    (by unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; omega)
  have hextr : (encodeLayerNodes lsig).extractLsb' (8 * (16 * c.val)) 128 = lsig.wotsSig c := by
    simp only [encodeLayerNodes, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_le _ _ (by omega)]
    have hidx : 8 * (16 * c.val) = c.val * 128 := by omega
    rw [hidx]; exact extractLsb'_leCatVec lsig.wotsSig c
  rw [hextr] at h
  have hto : (base + BitVec.ofNat 64 (16 * c.val)).toNat = base.toNat + 16 * c.val := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * c.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact words16At_of_bytesAt (by rw [hto]; omega) (by rw [hto]; omega) h

theorem words16At_layerNodes_xmssAuth {s : MachineState} {hp : Nat} {base : Word} {lsig : LayerSig hp}
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + 320 + 16 * hp ≤ MEMORY_BYTES)
    (hL : BytesAt s base (encodeLayerNodes lsig)) (j : Fin hp) :
    Words16At s ((base + 320#64) + BitVec.ofNat 64 (16 * j.val)) (lsig.xmssAuth j) := by
  have hj : j.val < hp := j.isLt
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hlen : layerNodeBytes hp = 320 + 16 * hp := by
    unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; omega
  have h := bytesAt_slice hL (320 + 16 * j.val) 16 (by omega)
  have haddr : base + BitVec.ofNat 64 (320 + 16 * j.val) =
      (base + 320#64) + BitVec.ofNat 64 (16 * j.val) := by
    rw [add_word_const]
  have hextr : (encodeLayerNodes lsig).extractLsb' (8 * (320 + 16 * j.val)) 128 = lsig.xmssAuth j := by
    simp only [encodeLayerNodes, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_ge _ _ (by omega)]
    have hsub : 8 * (320 + 16 * j.val) - 20 * 128 = j.val * 128 := by omega
    rw [hsub]; exact extractLsb'_leCatVec lsig.xmssAuth j
  rw [haddr, hextr] at h
  have hto : ((base + 320#64) + BitVec.ofNat 64 (16 * j.val)).toNat = base.toNat + 320 + 16 * j.val := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (320#64 : Word).toNat = 320 by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * j.val < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact words16At_of_bytesAt (by rw [hto]; omega) (by rw [hto]; omega) h

/-! ### 3. Stage 4 (`stagePkCheck`, `idx 502..509`, `≤ 10` cycles) -/

theorem exec_stagePkCheck {fuel : Nat} {s : MachineState} {candPk pk : PublicKey}
    (hfuel : 10 ≤ fuel)
    (hpc : s.pc = pcOf IDX_PK)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hcand : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) candPk)
    (hpk : Words16At s (BitVec.ofNat 64 ADDR_PUBLICKEY) pk) :
    ExecMatches verifyImage fuel s
      (pure (if candPk == pk then .success else .failure, 0)) 10 := by
  have hcode : CodeAt verifyImage (pcOf IDX_PK) stagePkCheck := codeAt_verify_stagePkCheck
  set cw0 := candPk.extractLsb' 0 64
  set cw1 := candPk.extractLsb' 64 64
  set pw0 := pk.extractLsb' 0 64
  set pw1 := pk.extractLsb' 64 64
  have hC0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 = BitVec.ofNat 64 ADDR_CUR_NODE := by decide
  have hC1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by decide
  have hP0 : 0#64 + signExtend12 0x40#12 = BitVec.ofNat 64 ADDR_PUBLICKEY := by decide
  have hP1 : 0#64 + signExtend12 0x48#12 = BitVec.ofNat 64 ADDR_PUBLICKEY + 8#64 := by decide
  have hpc0 : pcOf IDX_PK + 4#64 = pcOf (IDX_PK + 1) := by decide
  have hpc1 : pcOf (IDX_PK + 1) + 4#64 = pcOf (IDX_PK + 2) := by decide
  have hpc2 : pcOf (IDX_PK + 2) + 4#64 = pcOf (IDX_PK + 3) := by decide
  have hpc3 : pcOf (IDX_PK + 3) + 4#64 = pcOf (IDX_PK + 4) := by decide
  have hpc4 : pcOf (IDX_PK + 4) + 4#64 = pcOf (IDX_PK + 5) := by decide
  have hpc5 : pcOf (IDX_PK + 5) + 4#64 = pcOf (IDX_PK + 6) := by decide
  have hpc_b1 : pcOf (IDX_PK + 2) + signExtend13 20#13 = pcOf (IDX_PK + 7) := by decide
  have hpc_b2 : pcOf (IDX_PK + 5) + signExtend13 8#13 = pcOf (IDX_PK + 7) := by decide
  have hpc_ok : pcOf (IDX_PK + 6) + signExtend21 (back21 508 OFF_HALT_OK) = pcOf OFF_HALT_OK := by decide
  have hpc_fail : pcOf (IDX_PK + 7) + signExtend21 (back21 509 OFF_HALT_FAIL) = pcOf OFF_HALT_FAIL := by decide
  have heq_iff : (candPk == pk) = true ↔ cw0 = pw0 ∧ cw1 = pw1 := by
    rw [beq_iff_eq]; constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hlt : i < 64
      · have := congrArg (fun x : BitVec 64 => x.getLsbD i) h0
        simpa [cw0, pw0, BitVec.getLsbD_extractLsb', hlt] using this
      · have hsub : i - 64 < 64 := by omega
        have := congrArg (fun x : BitVec 64 => x.getLsbD (i - 64)) h1
        have hadd : 64 + (i - 64) = i := by omega
        simpa [cw1, pw1, BitVec.getLsbD_extractLsb', hsub, hadd] using this
  let s1 := (s.setReg t0 cw0).setPC (pcOf (IDX_PK + 1))
  have st0 : Steps verifyImage s 1 1 s1 :=
    (Asm.step_ld (fetch_stage_at hcode (off := 0) (by rfl) (decode_ld ..) (by simpa using hpc))
      (by rw [hgp, hC0]; decide)).of_state_eq
      (by simp only [s1, hgp, hC0, hcand.1, hpc, hpc0]; rfl)
  let s2 := ((s.setReg t0 cw0).setReg t1 pw0).setPC (pcOf (IDX_PK + 2))
  have st1 : Steps verifyImage s1 1 1 s2 :=
    (Asm.step_ld (fetch_stage_at hcode (off := 1) (by rfl) (decode_ld ..) rfl)
      (by rw [getReg_zero, hP0]; decide)).of_state_eq
      (by simp only [s1, s2, getReg_zero, hP0, getMem_setPC, getMem_setReg, hpk.1,
            pc_setPC', setReg_setPC, setPC_setPC, hpc1]; rfl)
  by_cases h0 : cw0 = pw0
  · let p3 := (s.setReg t0 cw0).setReg t1 pw0
    let s3 := p3.setPC (pcOf (IDX_PK + 3))
    have st2 : Steps verifyImage s2 1 1 s3 :=
      (step_bne_not_taken (fetch_stage_at hcode (off := 2) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
        (by simp only [s2, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_eq (by decide), getReg_setReg_eq (by decide), h0])).of_state_eq
        (by simp only [s2, s3, p3, pc_setPC', setPC_setPC, hpc2])
    let s4 := (p3.setReg t0 cw1).setPC (pcOf (IDX_PK + 4))
    have st3 : Steps verifyImage s3 1 1 s4 :=
      (Asm.step_ld (fetch_stage_at hcode (off := 3) (by rfl) (decode_ld ..) rfl)
        (by simp only [s3, p3, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_ne _ _ _ _ (by decide), hgp, hC1]; decide)).of_state_eq
        (by simp only [s3, s4, p3, getReg_setPC]
            rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
              hgp, hC1, getMem_setPC, getMem_setReg, getMem_setReg, hcand.2,
              pc_setPC', setReg_setPC, setPC_setPC, hpc3])
    let s5 := ((p3.setReg t0 cw1).setReg t1 pw1).setPC (pcOf (IDX_PK + 5))
    have st4 : Steps verifyImage s4 1 1 s5 :=
      (Asm.step_ld (fetch_stage_at hcode (off := 4) (by rfl) (decode_ld ..) rfl)
        (by rw [getReg_zero, hP1]; decide)).of_state_eq
        (by simp only [s4, s5, p3, getReg_zero, hP1, getMem_setPC, getMem_setReg, hpk.2,
              pc_setPC', setReg_setPC, setPC_setPC, hpc4]; rfl)
    by_cases h1 : cw1 = pw1
    · have hok : (candPk == pk) = true := heq_iff.mpr ⟨h0, h1⟩
      let s6 := ((p3.setReg t0 cw1).setReg t1 pw1).setPC (pcOf (IDX_PK + 6))
      have st5 : Steps verifyImage s5 1 1 s6 :=
        (step_bne_not_taken (fetch_stage_at hcode (off := 5) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
          (by simp only [s5, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_eq (by decide), getReg_setReg_eq (by decide), h1])).of_state_eq
          (by simp only [s5, s6, pc_setPC', setPC_setPC, hpc5])
      let sOk := ((p3.setReg t0 cw1).setReg t1 pw1).setPC (pcOf OFF_HALT_OK)
      have st6 : Steps verifyImage s6 1 1 sOk :=
        (step_jal (fetch_stage_at hcode (off := 6) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq
          (by simp only [s6, sOk, setReg_zero, pc_setPC', setPC_setPC, hpc_ok])
      have hsteps : Steps verifyImage s 7 7 sOk :=
        Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st4 (Steps.trans st5 st6))))))
          (by omega) (by omega)
      rw [hok, if_pos rfl]
      exact (ExecMatches.of_steps (by omega : 7 ≤ fuel) hsteps
        (ExecMatches.of_haltOk (by omega) codeAt_verify_haltOk rfl)).mono_cycles (by omega)
    · have hbad : (candPk == pk) = false := Bool.eq_false_iff.mpr (fun ht => h1 (heq_iff.mp ht).2)
      let s7 := ((p3.setReg t0 cw1).setReg t1 pw1).setPC (pcOf (IDX_PK + 7))
      have st5 : Steps verifyImage s5 1 1 s7 :=
        (step_bne_taken (fetch_stage_at hcode (off := 5) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
          (by simp only [s5, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_eq (by decide), getReg_setReg_eq (by decide)]; exact h1)).of_state_eq
          (by simp only [s5, s7, pc_setPC', setPC_setPC, hpc_b2])
      let sFail := ((p3.setReg t0 cw1).setReg t1 pw1).setPC (pcOf OFF_HALT_FAIL)
      have st7 : Steps verifyImage s7 1 1 sFail :=
        (step_jal (fetch_stage_at hcode (off := 7) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq
          (by simp only [s7, sFail, setReg_zero, pc_setPC', setPC_setPC, hpc_fail])
      have hsteps : Steps verifyImage s 7 7 sFail :=
        Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st4 (Steps.trans st5 st7))))))
          (by omega) (by omega)
      rw [hbad]; simp only [Bool.false_eq_true, ite_false]
      exact (ExecMatches.of_steps (by omega : 7 ≤ fuel) hsteps
        (ExecMatches.of_haltFail (by omega) codeAt_verify_haltFail rfl)).mono_cycles (by omega)
  · have hbad : (candPk == pk) = false := Bool.eq_false_iff.mpr (fun ht => h0 (heq_iff.mp ht).1)
    let s7 := ((s.setReg t0 cw0).setReg t1 pw0).setPC (pcOf (IDX_PK + 7))
    have st2 : Steps verifyImage s2 1 1 s7 :=
      (step_bne_taken (fetch_stage_at hcode (off := 2) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
        (by simp only [s2, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_eq (by decide), getReg_setReg_eq (by decide)]; exact h0)).of_state_eq
        (by simp only [s2, s7, pc_setPC', setPC_setPC, hpc_b1])
    let sFail := ((s.setReg t0 cw0).setReg t1 pw0).setPC (pcOf OFF_HALT_FAIL)
    have st7 : Steps verifyImage s7 1 1 sFail :=
      (step_jal (fetch_stage_at hcode (off := 7) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq
        (by simp only [s7, sFail, setReg_zero, pc_setPC', setPC_setPC, hpc_fail])
    have hsteps : Steps verifyImage s 4 4 sFail :=
      Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 st7))) (by omega) (by omega)
    rw [hbad]; simp only [Bool.false_eq_true, ite_false]
    exact (ExecMatches.of_steps (by omega : 4 ≤ fuel) hsteps
      (ExecMatches.of_haltFail (by omega) codeAt_verify_haltFail rfl)).mono_cycles (by omega)

end ShrincsGolfCandidate.W3.Ref
