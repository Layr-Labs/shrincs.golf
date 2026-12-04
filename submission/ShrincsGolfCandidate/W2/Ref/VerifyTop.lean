import ShrincsGolfCandidate.W2.Ref.VerifyFors

/-!
# Wave 3 (`S = 3,987 B`) End-to-End RV64IM Verifier Refinement (`verifyImage`)

Proves exact `OracleComp HashSpec` refinement (`RefinesVerify`) and universal verification
cycle ceiling (`≤ 522,362 ≤ VERIFY_MAX_CYCLES = 797,400`) for `W2.Prog.verifyImage` on any
submission with `sizes = W2_SIZES`, `layout = W2_LAYOUT`, and `image .verify = verifyImage`.

* Section 1: Entry `CodeAt` slice and kernel-checked `shrincs_block` witnesses for `stageHmsg`
  and `stageHt`.
* Section 2: `InputMem` invariant, `initialState` loading lemma, and wire-codec byte-slice
  lemmas for `r`, `powCtr`, PORS+FP (`skVals`, `auth`), and HT layers (`wotsCtr`, `wotsSig`, `xmssAuth`).
* Section 3: Stage 4 (`stagePkCheck`, `≤ 10` cycles).
* Section 4: Stage 1 (`stageHmsg`, `qHmsg` + `procPorsCheck` + 44-bit `pos`, `≤ 1,350` cycles).
* Section 5: Stage 2 (`stageFors`, PORS+FP 9 leaves + 17-level Octopus + zero-pad, `≤ 46,000` cycles).
* Section 6: Stage 3 (`stageHt`, 5 layers `(9,9,9,9,8)` + WOTS 20-chain loop, `≤ 475,001` cycles).
* Section 7: Full `verifyImage` refinement (`RefinesVerify`) and universal cycle ceiling (`522,362`).
-/

namespace ShrincsGolfCandidate.W2.Ref
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm ShrincsGolfCandidate.W2.Spec ShrincsGolfCandidate.W2.Prog
open RiscvZkvm.Rv64 MachineState OracleComp

/-! ### 1. Entry `CodeAt` slice and `shrincs_block` witnesses for `verifyMain` -/

private theorem codeAt_entry : CodeAt verifyImage (pcOf 0) [j (fwd21 0 OFF_VERIFY_MAIN)] := by
  have h : CodeAt verifyImage 0x1000#64 ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ (verifyHelpers ++ verifyMain)) := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · have : ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ (verifyHelpers ++ verifyMain)).length = 446 := by
        simp only [List.length_append, List.length_singleton, verifyHelpers_length, verifyMain_length]
      rw [this]; decide
    · change ([j (fwd21 0 OFF_VERIFY_MAIN)] ++ (verifyHelpers ++ verifyMain)) <+: verifyCode.drop 0
      simp only [List.drop_zero, verifyCode, List.append_assoc]; exact List.prefix_rfl
  have hsub := codeAt_slice (pre := []) (mid := [j (fwd21 0 OFF_VERIFY_MAIN)])
    (post := verifyHelpers ++ verifyMain) (by simpa using h)
  simpa [pcOf] using hsub

shrincs_block blk_entry := symRun {} [j (fwd21 0 OFF_VERIFY_MAIN)] (pcOf 0) 4

-- stageHmsg (base 197)
shrincs_block blk_H1  := symRun {} ((stageHmsg.drop 0).take 4) (pcOf 197) 8
shrincs_block blk_H2b := symRun {} ((stageHmsg.drop 6).take 4) (pcOf 203) 8
shrincs_block blk_H3  := symRun {} ((stageHmsg.drop 10).take 4) (pcOf 207) 8
shrincs_block blk_H5  := symRun {} ((stageHmsg.drop 22).take 3) (pcOf 219) 6

-- stageHt (base 347)
shrincs_block blk_T0    := symRun {} ((stageHt.drop 0).take 1) (pcOf 347) 4
shrincs_block blk_T_hp9 := symRun {} ((stageHt.drop 3).take 4) (pcOf 350) 8
shrincs_block blk_T_hp8 := symRun {} ((stageHt.drop 7).take 3) (pcOf 354) 8
shrincs_block blk_T1    := symRun {} ((stageHt.drop 10).take 6) (pcOf 357) 10
shrincs_block blk_T2    := symRun {} ((stageHt.drop 16).take 11) (pcOf 363) 16
shrincs_block blk_T3    := symRun {} ((stageHt.drop 36).take 3) (pcOf 383) 8
shrincs_block blk_W1    := symRun {} ((stageHt.drop 39).take 4) (pcOf 386) 8
shrincs_block blk_W2    := symRun {} ((stageHt.drop 45).take 9) (pcOf 392) 12
shrincs_block blk_W3    := symRun { noAlias := true } ((stageHt.drop 54).take 7) (pcOf 401) 12
shrincs_block blk_T4    := symRun {} ((stageHt.drop 62).take 7) (pcOf 409) 12
shrincs_block blk_T5    := symRun {} ((stageHt.drop 69).take 3) (pcOf 416) 8
shrincs_block blk_T6    := symRun {} ((stageHt.drop 77).take 9) (pcOf 424) 12
shrincs_block blk_T7    := symRun {} ((stageHt.drop 86).take 4) (pcOf 433) 8

/-! ### 2. `InputMem`, `initialState`, and wire-codec byte-slice extraction -/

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
    have hSIG : SIG_BYTES = 3987 := rfl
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
  · constructor
    · rw [getMem_eq_of_getByte_eq (s1 := s2) (s2 := s1) (by decide) (by decide) (fun k hk => by
        apply hb; have : ADDR_PUBLICKEY = 0x40 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
      exact h.2.1.1
    · rw [getMem_eq_of_getByte_eq (s1 := s2) (s2 := s1) (by decide) (by decide) (fun k hk => by
        apply hb; have h1 : (BitVec.ofNat 64 ADDR_PUBLICKEY + 8#64).toNat = 0x48 := by decide
        rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
      exact h.2.1.2
  · intro i hi
    have hSIG : SIG_BYTES = 3987 := rfl
    have hAS : ADDR_SIGNATURE = 0x80 := rfl
    have hlt : (BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hb _ hlt]; exact h.2.2 i hi

theorem initialState_verify_ok (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES) (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .verify = verifyImage)
    (msg : Message) (pk : PublicKey) (sig : Bytes Spec.W2_SIZES.signature) :
    let s0 := initialState submission .verify
      (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig)
    s0.pc = pcOf 0 ∧ InputMem s0 msg pk sig := by
  rcases submission with ⟨sizes, layout, image⟩
  dsimp only at hs hl hi
  subst hs; subst hl
  dsimp only [initialState, cast_eq, inputBuffers, W2_LAYOUT, List.foldl]
  rw [hi]
  have hdata : verifyImage.data = [] := rfl
  rw [hdata]; simp only [MachineState.writeBytesAsWords]
  set s1 := Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 ADDR_MESSAGE) (ShrincsGolf.bytes msg)
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 ADDR_PUBLICKEY) (ShrincsGolf.bytes pk)
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 ADDR_SIGNATURE) (ShrincsGolf.bytes sig)
  have hlenM : (ShrincsGolf.bytes msg).length = 32 := by simp [ShrincsGolf.bytes]
  have hlenP : (ShrincsGolf.bytes pk).length = 16 := by simp [ShrincsGolf.bytes]
  have hlenS : (ShrincsGolf.bytes sig).length = SIG_BYTES := by simp [ShrincsGolf.bytes, Spec.W2_SIZES]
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

/-! #### Wire-codec byte-slice extraction from `BytesAt s 0x80 (encodeSig parsed)` -/

theorem bytesAt_sig_rc {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) :
    BytesAt s (BitVec.ofNat 64 0x80) (rcEncode p.powCtr p.r) := by
  intro i hi
  have hb := hsig i (by have : SIG_BYTES = 3987 := rfl; omega)
  rw [show (BitVec.ofNat 64 0x80 : Word) = BitVec.ofNat 64 ADDR_SIGNATURE from rfl, hb, ← extractLsb'_encodeSig_rc]
  apply BitVec.eq_of_getLsbD_eq; intro b hb'
  simp only [BitVec.getLsbD_extractLsb', hb', decide_true, Bool.true_and, OFF_R, RC_BYTES, Nat.mul_zero, Nat.zero_add]
  have : 8 * i + b < 8 * 20 := by omega
  simp [this]

theorem bytesAt_sig_fors_skVal {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) (t : Fin 9) :
    BytesAt s (BitVec.ofNat 64 (0x94 + 16 * t.val)) (p.fors.skVals t) := by
  have ht_lt : t.val < 9 := t.isLt
  have hF := bytesAt_slice hsig OFF_FORS FORS_BYTES (by decide)
  rw [extractLsb'_encodeSig_fors] at hF
  have hS := bytesAt_slice hF (16 * t.val) 16 (by unfold FORS_BYTES PORS_BYTES PORS_K PORS_MAX_AUTH; omega)
  have haddr : (BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 OFF_FORS) + BitVec.ofNat 64 (16 * t.val) =
      BitVec.ofNat 64 (0x94 + 16 * t.val) := by
    have h94 : BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 OFF_FORS = BitVec.ofNat 64 0x94 := by decide
    rw [h94, ← BitVec.ofNat_add]
  have hextr : (encodeForsSig p.fors).extractLsb' (8 * (16 * t.val)) 128 = p.fors.skVals t := by
    simp only [encodeForsSig, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_le _ _ (by unfold PORS_K; omega)]
    have hidx : 8 * (16 * t.val) = t.val * 128 := by omega
    rw [hidx]; exact extractLsb'_leCatVec p.fors.skVals t
  rwa [haddr, hextr] at hS

theorem bytesAt_sig_fors_auth {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) (j : Fin PORS_MAX_AUTH) :
    BytesAt s (BitVec.ofNat 64 (0x124 + 16 * j.val)) (p.fors.auth j) := by
  have hj_lt : j.val < PORS_MAX_AUTH := j.isLt
  have hF := bytesAt_slice hsig OFF_FORS FORS_BYTES (by decide)
  rw [extractLsb'_encodeSig_fors] at hF
  have hA := bytesAt_slice hF (144 + 16 * j.val) 16
    (by unfold PORS_MAX_AUTH at hj_lt; unfold FORS_BYTES PORS_BYTES PORS_K PORS_MAX_AUTH; omega)
  have haddr : (BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 OFF_FORS) + BitVec.ofNat 64 (144 + 16 * j.val) =
      BitVec.ofNat 64 (0x124 + 16 * j.val) := by
    have h94 : BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 OFF_FORS = BitVec.ofNat 64 0x94 := by decide
    rw [h94, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hextr : (encodeForsSig p.fors).extractLsb' (8 * (144 + 16 * j.val)) 128 = p.fors.auth j := by
    simp only [encodeForsSig, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_ge _ _ (by unfold PORS_K; omega)]
    have hsub : 8 * (144 + 16 * j.val) - PORS_K * 128 = j.val * 128 := by unfold PORS_K; omega
    rw [hsub]; exact extractLsb'_leCatVec p.fors.auth j
  rwa [haddr, hextr] at hA

theorem bytesAt_layer_wotsCtr {s : MachineState} {hp : Nat} {base : Word} {lsig : LayerSig hp}
    (hL : BytesAt s base (encodeLayerSig lsig)) :
    BytesAt s base lsig.wotsCtr := by
  have h := bytesAt_slice hL 0 3
    (by unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega)
  have hextr : (encodeLayerSig lsig).extractLsb' 0 24 = lsig.wotsCtr := by
    simp only [encodeLayerSig, BitVec.extractLsb'_cast]; exact extractLsb'_leCat_left _ _
  simpa [hextr] using h

theorem bytesAt_layer_wotsSig {s : MachineState} {hp : Nat} {base : Word} {lsig : LayerSig hp}
    (hL : BytesAt s base (encodeLayerSig lsig)) (c : Fin 20) :
    BytesAt s (base + BitVec.ofNat 64 (3 + 16 * c.val)) (lsig.wotsSig c) := by
  have hc : c.val < 20 := c.isLt
  have h := bytesAt_slice hL (3 + 16 * c.val) 16
    (by unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega)
  have hextr : (encodeLayerSig lsig).extractLsb' (8 * (3 + 16 * c.val)) 128 = lsig.wotsSig c := by
    simp only [encodeLayerSig, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_ge _ _ (by omega)]
    rw [extractLsb'_leCat_of_le _ _ (by omega)]
    have hsub : 8 * (3 + 16 * c.val) - 24 = c.val * 128 := by omega
    rw [hsub]; exact extractLsb'_leCatVec lsig.wotsSig c
  rwa [hextr] at h

theorem bytesAt_layer_xmssAuth {s : MachineState} {hp : Nat} {base : Word} {lsig : LayerSig hp}
    (hL : BytesAt s base (encodeLayerSig lsig)) (j : Fin hp) :
    BytesAt s ((base + 323#64) + BitVec.ofNat 64 (16 * j.val)) (lsig.xmssAuth j) := by
  have hj : j.val < hp := j.isLt
  have hlen : layerSigBytes hp = 323 + 16 * hp := by
    unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega
  have h := bytesAt_slice hL (323 + 16 * j.val) 16 (by omega)
  have haddr : base + BitVec.ofNat 64 (323 + 16 * j.val) =
      (base + 323#64) + BitVec.ofNat 64 (16 * j.val) := by
    rw [add_word_const]
  have hextr : (encodeLayerSig lsig).extractLsb' (8 * (323 + 16 * j.val)) 128 = lsig.xmssAuth j := by
    simp only [encodeLayerSig, BitVec.extractLsb'_cast]
    rw [extractLsb'_leCat_of_ge _ _ (by omega)]
    rw [extractLsb'_leCat_of_ge _ _ (by omega)]
    have hsub : 8 * (323 + 16 * j.val) - 24 - 20 * 128 = j.val * 128 := by omega
    rw [hsub]; exact extractLsb'_leCatVec lsig.xmssAuth j
  rwa [haddr, hextr] at h

theorem bytesAt_sig_htLayers {s : MachineState} {p : ParsedSig}
    (hsig : BytesAt s (BitVec.ofNat 64 ADDR_SIGNATURE) (encodeSig p)) :
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0)) (encodeLayerSig p.ht.l0) ∧
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L1)) (encodeLayerSig p.ht.l1) ∧
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L2)) (encodeLayerSig p.ht.l2) ∧
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L3)) (encodeLayerSig p.ht.l3) ∧
    BytesAt s (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L4)) (encodeLayerSig p.ht.l4) := by
  have hH := bytesAt_slice hsig OFF_HT_L0 HT_SIG_BYTES (by decide)
  rw [extractLsb'_encodeSig_ht] at hH
  have hbase : BitVec.ofNat 64 ADDR_SIGNATURE + BitVec.ofNat 64 OFF_HT_L0 =
      BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) := by decide
  rw [hbase] at hH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := bytesAt_slice hH 0 (layerSigBytes 9) (by decide)
    have hextr : (encodeHtSig p.ht).extractLsb' 0 (8 * layerSigBytes 9) = encodeLayerSig p.ht.l0 := by
      simp only [encodeHtSig, BitVec.extractLsb'_cast]; exact extractLsb'_leCat_left _ _
    simpa [hextr] using h
  · have h := bytesAt_slice hH 467 (layerSigBytes 9) (by decide)
    have hextr : (encodeHtSig p.ht).extractLsb' (8 * 467) (8 * layerSigBytes 9) = encodeLayerSig p.ht.l1 := by
      simp only [encodeHtSig, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by decide)]
      have hsub : 8 * 467 - 8 * layerSigBytes 9 = 0 := by decide
      rw [hsub]; exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) + BitVec.ofNat 64 467 =
        BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L1) := by decide
    rwa [ha, hextr] at h
  · have h := bytesAt_slice hH 934 (layerSigBytes 9) (by decide)
    have hextr : (encodeHtSig p.ht).extractLsb' (8 * 934) (8 * layerSigBytes 9) = encodeLayerSig p.ht.l2 := by
      simp only [encodeHtSig, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by decide), extractLsb'_leCat_of_ge _ _ (by decide)]
      have hsub : 8 * 934 - 8 * layerSigBytes 9 - 8 * layerSigBytes 9 = 0 := by decide
      rw [hsub]; exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) + BitVec.ofNat 64 934 =
        BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L2) := by decide
    rwa [ha, hextr] at h
  · have h := bytesAt_slice hH 1401 (layerSigBytes 9) (by decide)
    have hextr : (encodeHtSig p.ht).extractLsb' (8 * 1401) (8 * layerSigBytes 9) = encodeLayerSig p.ht.l3 := by
      simp only [encodeHtSig, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by decide), extractLsb'_leCat_of_ge _ _ (by decide),
        extractLsb'_leCat_of_ge _ _ (by decide)]
      have hsub : 8 * 1401 - 8 * layerSigBytes 9 - 8 * layerSigBytes 9 - 8 * layerSigBytes 9 = 0 := by decide
      rw [hsub]; exact extractLsb'_leCat_left _ _
    have ha : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) + BitVec.ofNat 64 1401 =
        BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L3) := by decide
    rwa [ha, hextr] at h
  · have h := bytesAt_slice hH 1868 (layerSigBytes 8) (by decide)
    have hextr : (encodeHtSig p.ht).extractLsb' (8 * 1868) (8 * layerSigBytes 8) = encodeLayerSig p.ht.l4 := by
      simp only [encodeHtSig, BitVec.extractLsb'_cast]
      rw [extractLsb'_leCat_of_ge _ _ (by decide), extractLsb'_leCat_of_ge _ _ (by decide),
        extractLsb'_leCat_of_ge _ _ (by decide)]
      have hsub : 8 * 1868 - 8 * layerSigBytes 9 - 8 * layerSigBytes 9 - 8 * layerSigBytes 9 = 8 * layerSigBytes 9 := by decide
      rw [hsub]; exact extractLsb'_leCat_right _ _
    have ha : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) + BitVec.ofNat 64 1868 =
        BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L4) := by decide
    rwa [ha, hextr] at h

/-! ### 3. Stage 4 (`stagePkCheck`, `idx 398..405`, `≤ 10` cycles) -/

theorem exec_stagePkCheck {fuel : Nat} {s : MachineState} {candPk pk : PublicKey}
    (hfuel : 10 ≤ fuel)
    (hpc : s.pc = pcOf IDX_PK)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hcand : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) candPk)
    (hpk : Words16At s (BitVec.ofNat 64 ADDR_PUBLICKEY) pk) :
    ExecMatches verifyImage fuel s
      (pure (if candPk == pk then .success else .failure, 0)) 10 := by
  have hcode : CodeAt verifyImage (pcOf IDX_PK) stagePkCheck := codeAt_verify_stagePkCheck
  have hA0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 = BitVec.ofNat 64 ADDR_CUR_NODE := by decide
  have hA1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by decide
  have hP0 : (0#64 : Word) + signExtend12 0x40#12 = BitVec.ofNat 64 ADDR_PUBLICKEY := by decide
  have hP1 : (0#64 : Word) + signExtend12 0x48#12 = BitVec.ofNat 64 ADDR_PUBLICKEY + 8#64 := by decide
  let cw0 := candPk.extractLsb' 0 64
  let cw1 := candPk.extractLsb' 64 64
  let pw0 := pk.extractLsb' 0 64
  let pw1 := pk.extractLsb' 64 64
  have hpc0 : pcOf IDX_PK + 4#64 = pcOf (IDX_PK + 1) := by decide
  have hpc1 : pcOf (IDX_PK + 1) + 4#64 = pcOf (IDX_PK + 2) := by decide
  have hpc2 : pcOf (IDX_PK + 2) + 4#64 = pcOf (IDX_PK + 3) := by decide
  have hpc3 : pcOf (IDX_PK + 3) + 4#64 = pcOf (IDX_PK + 4) := by decide
  have hpc4 : pcOf (IDX_PK + 4) + 4#64 = pcOf (IDX_PK + 5) := by decide
  have hpc5 : pcOf (IDX_PK + 5) + 4#64 = pcOf (IDX_PK + 6) := by decide
  have hpc_b1 : pcOf (IDX_PK + 2) + signExtend13 20#13 = pcOf (IDX_PK + 7) := by decide
  have hpc_b2 : pcOf (IDX_PK + 5) + signExtend13 8#13 = pcOf (IDX_PK + 7) := by decide
  have hpc_ok : pcOf (IDX_PK + 6) + signExtend21 (back21 444 OFF_HALT_OK) = pcOf OFF_HALT_OK := by decide
  have hpc_fail : pcOf (IDX_PK + 7) + signExtend21 (back21 445 OFF_HALT_FAIL) = pcOf OFF_HALT_FAIL := by decide
  -- insns 0..1: ld t0 gp 0x1A0; ld t1 zero 0x40
  let s1 := (s.setReg t0 cw0).setPC (pcOf (IDX_PK + 1))
  have st0 : Steps verifyImage s 1 1 s1 :=
    (Asm.step_ld (fetch_stage_at hcode (off := 0) (by rfl) (decode_ld ..) hpc)
      (by rw [hgp, hA0]; decide)).of_state_eq
      (by rw [hgp, hA0, hcand.1, hpc, hpc0])
  let s2 := ((s.setReg t0 cw0).setReg t1 pw0).setPC (pcOf (IDX_PK + 2))
  have st1 : Steps verifyImage s1 1 1 s2 :=
    (Asm.step_ld (fetch_stage_at hcode (off := 1) (by rfl) (decode_ld ..) rfl)
      (by rw [getReg_zero, hP0]; decide)).of_state_eq
      (by simp only [s1, s2, getReg_zero, hP0, getMem_setPC, getMem_setReg, hpk.1,
            pc_setPC', setReg_setPC, setPC_setPC, hpc1]; rfl)
  have heq_iff : (candPk == pk) = true ↔ cw0 = pw0 ∧ cw1 = pw1 := by
    rw [beq_iff_eq]; constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h64 : i < 64
      · have hb := congrArg (fun w : Word => w.getLsbD i) h0
        simpa [cw0, pw0, h64] using hb
      · have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) h1
        have hlt : i - 64 < 64 := by omega
        have hadd : 64 + (i - 64) = i := by omega
        simpa [cw1, pw1, hlt, hadd] using hb
  by_cases h0 : cw0 = pw0
  · -- insn 2: bne t0 t1 20 (not taken)
    let s3 := ((s.setReg t0 cw0).setReg t1 pw0).setPC (pcOf (IDX_PK + 3))
    have st2 : Steps verifyImage s2 1 1 s3 :=
      (step_bne_not_taken (fetch_stage_at hcode (off := 2) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
        (by simp only [s2, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_eq (by decide), getReg_setReg_eq (by decide), h0])).of_state_eq
        (by simp only [s2, s3, pc_setPC', setPC_setPC, hpc2])
    -- insns 3..4: ld t0 gp 0x1A8; ld t1 zero 0x48
    let p3 := (s.setReg t0 cw0).setReg t1 pw0
    let s4 := (p3.setReg t0 cw1).setPC (pcOf (IDX_PK + 4))
    have st3 : Steps verifyImage s3 1 1 s4 :=
      (Asm.step_ld (fetch_stage_at hcode (off := 3) (by rfl) (decode_ld ..) rfl)
        (by simp only [s3, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_ne _ _ _ _ (by decide), hgp, hA1]; decide)).of_state_eq
        (by simp only [s3, s4, p3, getReg_setPC]
            rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
              hgp, hA1, getMem_setPC, getMem_setReg, getMem_setReg, hcand.2,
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


/-! ### 3b. Bit-extraction and header-packing lemmas for Stages 1–3 -/

private theorem alignToDword_of_lt8 {k : Nat} (hk : k < 8) :
    alignToDword (BitVec.ofNat 64 k) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h0 : (0#64 : Word).toNat = 0 := rfl
  rw [h0]; omega

private theorem hmsgPos_shift_extract (d : BitVec 256) :
    ((d.extractLsb' 0 64 <<< 20) >>> 20) = (hmsgPos d).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hmsgPos, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h44 : i < 44
  · simp [h44, hi, show 20 + i < 64 by omega, show ¬ 20 + i < 20 by omega]
  · simp [h44, show ¬ 20 + i < 64 by omega]

private theorem fuel_sub_le {f f' a b c : Nat} (h : f - a ≤ f') (hle : a + b ≤ c) :
    f - c ≤ f' - b := by omega

private theorem fuel_sub_le_trans {f f' f'' a b c d : Nat}
    (h1 : f - a ≤ f') (h2 : f' - b - c ≤ f'') (hle : a + b + c ≤ d) :
    f - d ≤ f'' := by omega

private theorem accessValid8_of_toNat {a : Word}
    (hal : a.toNat % 8 = 0) (hrng : a.toNat + 8 ≤ MEMORY_BYTES) :
    accessValid a 8 = true := by
  unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hrng, hal⟩

private theorem getMem_toState_frame_lt {r : Result} {s : MachineState} {a : Word}
    (h : ∀ p ∈ r.st.mem, a ≠ p.1.eval s) :
    (r.toState s).getMem a = s.getMem a :=
  Result.toState_getMem_frame r s a h

/-! ### 4. Stage 1 (`stageHmsg`, `idx 197..221`, `≤ 1,350` cycles) -/

theorem exec_stageHmsg {fuel maxRestCyc : Nat} {s : MachineState}
    {msg : Message} {pk : PublicKey} {p : ParsedSig}
    (hfuel : 1350 ≤ fuel)
    (hpc : s.pc = pcOf IDX_HMSG)
    (hin : InputMem s msg pk (encodeSig p))
    (hpr : p.InRange)
    (cont : BitVec 256 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (d : BitVec 256) (s' : MachineState) (fuel' : Nat),
      powGood d = true →
      fuel - 1250 ≤ fuel' →
      s'.pc = pcOf IDX_FORS →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s0 = (hmsgPos d).zeroExtend 64 →
      PorsIdxsAt s' (porsSorted (hmsgForsIdx d)) →
      InputMem s' msg pk (encodeSig p) →
      ExecMatches verifyImage fuel' s' (cont d) maxRestCyc) :
    ExecMatches verifyImage fuel s
      (hashHmsg p.powCtr msg p.r >>= fun d =>
        if !powGood d then pure (.failure, 1)
        else (fun r => (r.1, 1 + r.2)) <$> cont d)
      (1350 + maxRestCyc) := by
  have hst := codeAt_verify_stageHmsg
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  -- 1. blk_H1 (197..200): gp := 0x2000; a0 := HASH_IN; a1 := 8; callBack OFF_ZERO_WORDS
  have hH1 : Steps verifyImage s 4 4 (blk_H1.res.toState s) :=
    symRun_sound blk_H1 (codeAt_of_stage hst (off := 0) (len := 4) (by decide)) s hpc
      (by simp [blk_H1.res, Result.obligs, Oblig.all])
  set b1 := blk_H1.res.toState s
  have hb1_pc : b1.pc = pcOf OFF_ZERO_WORDS := by simp [b1, blk_H1.res, E.eval, pcOf, OFF_ZERO_WORDS]
  have hb1_gp : b1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    simp [b1, blk_H1.res, RegFile.get, E.eval, SCRATCH_BASE]
  have hb1_a0 : b1.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN := by
    simp [b1, blk_H1.res, RegFile.get, E.eval, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb1_a1 : b1.getReg a1 = 8#64 := by simp [b1, blk_H1.res, RegFile.get, E.eval]
  have hb1_ra : b1.getReg ra = pcOf 201 := by simp [b1, blk_H1.res, RegFile.get, E.eval, pcOf]
  have hb1_in : InputMem b1 msg pk (encodeSig p) :=
    inputMem_of_mem_lt hin (fun wa _ _ => by simp [b1, blk_H1.res, memEval])
  -- call procZeroWords(8)
  obtain ⟨z1, hz1, hz1_pc, hz1_reg, hz1_zero, hz1_frame⟩ :=
    procZeroWords_spec codeAt_verify_zeroWords 8 b1 hb1_pc hb1_a1
      (by rw [hb1_a0]; decide) (by rw [hb1_a0]; decide) (by rw [hb1_ra]; decide)
  have hz1_pc' : z1.pc = pcOf 201 := by rw [hz1_pc, hb1_ra]
  have hz1_gp : z1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hz1_reg gp (by decide) (by decide), hb1_gp]
  have hz1_in : InputMem z1 msg pk (encodeSig p) :=
    inputMem_of_mem_lt hb1_in (fun wa _ hlt => hz1_frame wa (Or.inl (by rw [hb1_a0]; simpa [ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN] using hlt)))
  have hz1_bytes : ∀ i < 64, z1.getByte (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i) = 0#8 := by
    intro i hi
    have hj : i / 8 < 8 := by omega
    have hw := hz1_zero (i / 8) hj
    rw [hb1_a0] at hw
    have hal : (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 (8 * (i / 8))).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, show (BitVec.ofNat 64 ADDR_HASH_IN).toNat = 0x2000 by decide,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (i / 8) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x2000 + 8 * (i / 8) < 2 ^ 64)]; omega
    have hsplit : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i =
        (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 (i % 8) := by
      rw [add_word_const]; exact congrArg (BitVec.ofNat 64 ADDR_HASH_IN + ·) (congrArg (BitVec.ofNat 64) (by omega))
    rw [hsplit]; unfold MachineState.getByte
    obtain ⟨ha1, ha2⟩ := aligned_add _ (BitVec.ofNat 64 (i % 8)) hal
    rw [ha1, ha2, byteOffset_eq, alignToDword_of_lt8 (Nat.mod_lt i (by omega)), BitVec.add_zero, hw]
    simp [extractByte]
  -- 2. insns 201..202: addi t0 zero 2; sb gp t0 0
  let s202 := (z1.setReg t0 2#64).setPC (pcOf 202)
  have st201 : Steps verifyImage z1 1 1 s202 :=
    (step_addi (fetch_stage_at hst (off := 4) (by rfl) (decode_addi ..) hz1_pc')).of_state_eq
      (by rw [getReg_zero, signExtend12_val (by omega), BitVec.zero_add, hz1_pc']; rfl)
  let s203 := ((z1.setReg t0 2#64).setByte (BitVec.ofNat 64 ADDR_HASH_IN) 2#8).setPC (pcOf 203)
  have st202 : Steps verifyImage s202 1 1 s203 :=
    (Asm.step_sb (fetch_stage_at hst (off := 5) (by rfl) (decode_sb ..) rfl)
      (by simp only [s202, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hz1_gp]; decide)).of_state_eq
      (by simp only [s202, s203, getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), hz1_gp, getReg_setReg_eq (by decide),
            show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0#12 = BitVec.ofNat 64 ADDR_HASH_IN by decide,
            show (2#64 : Word).truncate 8 = 2#8 by rfl, pc_setPC', setByte_setPC, setPC_setPC]; rfl)
  have hs203_gp : s203.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    simp only [s203, getReg_setPC, getReg_setByte]; rw [getReg_setReg_ne _ _ _ _ (by decide), hz1_gp]
  have hs203_in : InputMem s203 msg pk (encodeSig p) :=
    inputMem_of_byte_lt hz1_in (fun a ha => by
      simp only [s203, getByte_setPC]
      rw [getByte_setByte_ne _ (by intro heq; subst heq; revert ha; decide) _, getByte_setReg])
  -- 3. blk_H2b (203..206) + procMemcpyBytes(20): RC -> HASH_IN+8
  have hH2b : Steps verifyImage s203 4 4 (blk_H2b.res.toState s203) :=
    symRun_sound blk_H2b (codeAt_of_stage hst (off := 6) (len := 4) (by decide)) s203 rfl
      (by simp [blk_H2b.res, Result.obligs, Oblig.all])
  set b2 := blk_H2b.res.toState s203
  have hb2_pc : b2.pc = pcOf OFF_MEMCPY_BYTES := by simp [b2, blk_H2b.res, E.eval, pcOf, OFF_MEMCPY_BYTES]
  have hb2_gp : b2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b2, blk_H2b.res, RegFile.get, E.eval, hs203_gp]
  have hb2_a0 : b2.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by
    simp [b2, blk_H2b.res, RegFile.get, E.eval, BinOp.eval, hs203_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb2_a1 : b2.getReg a1 = BitVec.ofNat 64 0x80 := by simp [b2, blk_H2b.res, RegFile.get, E.eval]
  have hb2_a2 : b2.getReg a2 = 20#64 := by simp [b2, blk_H2b.res, RegFile.get, E.eval]
  have hb2_ra : b2.getReg ra = pcOf 207 := by simp [b2, blk_H2b.res, RegFile.get, E.eval, pcOf]
  have hb2_byte : ∀ a, b2.getByte a = s203.getByte a := fun _ => rfl
  obtain ⟨m1, hm1, hm1_pc, hm1_reg, hm1_cp, hm1_fr⟩ :=
    procMemcpyBytes_spec codeAt_verify_memcpyBytes 20 b2 hb2_pc hb2_a2
      (by rw [hb2_a0]; decide) (by rw [hb2_a1]; decide) (Or.inr (by rw [hb2_a0, hb2_a1]; decide))
      (by rw [hb2_ra]; decide)
  have hm1_pc' : m1.pc = pcOf 207 := by rw [hm1_pc, hb2_ra]
  have hm1_gp : m1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    rw [hm1_reg gp (by decide) (by decide) (by decide) (by decide), hb2_gp]
  have hm1_in : InputMem m1 msg pk (encodeSig p) :=
    inputMem_of_byte_lt hs203_in (fun a ha => by
      rw [hm1_fr a (Or.inl (by rw [hb2_a0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb2_byte])
  -- 4. blk_H3 (207..210) + procMemcpyWords(4): msg -> HASH_IN+32
  have hH3 : Steps verifyImage m1 4 4 (blk_H3.res.toState m1) :=
    symRun_sound blk_H3 (codeAt_of_stage hst (off := 10) (len := 4) (by decide)) m1 hm1_pc'
      (by simp [blk_H3.res, Result.obligs, Oblig.all])
  set b3 := blk_H3.res.toState m1
  have hb3_pc : b3.pc = pcOf OFF_MEMCPY_WORDS := by simp [b3, blk_H3.res, E.eval, pcOf, OFF_MEMCPY_WORDS]
  have hb3_gp : b3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b3, blk_H3.res, RegFile.get, E.eval, hm1_gp]
  have hb3_a0 : b3.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by
    simp [b3, blk_H3.res, RegFile.get, E.eval, BinOp.eval, hm1_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb3_a1 : b3.getReg a1 = 0#64 := by simp [b3, blk_H3.res, RegFile.get, E.eval]
  have hb3_a2 : b3.getReg a2 = 4#64 := by simp [b3, blk_H3.res, RegFile.get, E.eval]
  have hb3_ra : b3.getReg ra = pcOf 211 := by simp [b3, blk_H3.res, RegFile.get, E.eval, pcOf]
  have hb3_mem : ∀ wa, b3.getMem wa = m1.getMem wa := fun _ => rfl
  obtain ⟨m2, hm2, hm2_pc, hm2_reg, hm2_cp, hm2_fr⟩ :=
    procMemcpyWords_spec codeAt_verify_memcpyWords 4 b3 hb3_pc hb3_a2
      (by rw [hb3_a0]; decide) (by rw [hb3_a1]; decide)
      (by rw [hb3_a0]; decide) (by rw [hb3_a1]; decide)
      (Or.inr (by rw [hb3_a0, hb3_a1]; decide)) (by rw [hb3_ra]; decide)
  have hm2_pc' : m2.pc = pcOf 211 := by rw [hm2_pc, hb3_ra]
  have hm2_gp : m2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    rw [hm2_reg gp (by decide) (by decide) (by decide) (by decide), hb3_gp]
  have hm2_in : InputMem m2 msg pk (encodeSig p) :=
    inputMem_of_mem_lt hm1_in (fun wa _ hlt => by
      rw [hm2_fr wa (Or.inl (by rw [hb3_a0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb3_mem])
  -- 5. (no padding) m3 := m2
  set m3 := m2 with hm3_def
  have hm3_pc' : m3.pc = pcOf 211 := hm2_pc'
  have hm3_gp : m3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := hm2_gp
  have hm3_byte : ∀ a, m3.getByte a = m2.getByte a := fun _ => rfl
  have hm3_in : InputMem m3 msg pk (encodeSig p) := hm2_in
  have hpreH : Steps verifyImage s 228 228 m3 :=
    Steps.of_eq (Steps.trans hH1 (Steps.trans hz1 (Steps.trans st201 (Steps.trans st202
      (Steps.trans hH2b (Steps.trans hm1 (Steps.trans hH3 hm2)))))))
      (by omega) (by omega)
  -- bytes of `m2` below `HASH_IN + 32` agree with `m1`
  have hm2_lo : ∀ a : Word, a.toNat < ADDR_HASH_IN + 32 → m2.getByte a = m1.getByte a := fun a ha =>
    getByte_eq_of_getMem_lt (B := ADDR_HASH_IN + 32) ha (fun wa _ hlt => by
      rw [hm2_fr wa (Or.inl (by rw [hb3_a0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb3_mem])
  -- 6. hashScratch 0 64 0x180 at idx 215..219 (qHmsg)
  have hcodeH : CodeAt verifyImage (pcOf 211) (hashScratch 0#12 64#12 0x180#12) := by
    have h := codeAt_of_stage hst (off := 14) (len := 5) (by decide)
    have hpc215 : pcOf (IDX_HMSG + 14) = pcOf 211 := rfl
    rw [hpc215] at h
    have hdrop : (stageHmsg.drop 14).take 5 = hashScratch 0#12 64#12 0x180#12 := by
      simp [stageHmsg, hashScratch]
    rwa [hdrop] at h
  have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  have hblk : (qHmsg p.powCtr msg p.r).blocks = 1 := blocks_qHmsg ..
  have hspec_eq :
      (hashHmsg p.powCtr msg p.r >>= fun d =>
        if !powGood d then pure (.failure, 1)
        else (fun r => (r.1, 1 + r.2)) <$> cont d) =
      ((HashSpec.query (qHmsg p.powCtr msg p.r) : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
        (fun r => (r.1, (qHmsg p.powCtr msg p.r).blocks + r.2)) <$>
          (if !powGood ans then pure (.failure, 0) else cont ans)) := by
    simp only [hashHmsg]
    refine bind_congr fun ans => ?_
    rw [hblk]
    cases powGood ans <;> simp
  refine ((ExecMatches.of_steps (by omega : 228 ≤ fuel) hpreH
    (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * (qHmsg p.powCtr msg p.r).blocks + (988 + maxRestCyc))
    ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hOQ, hblk]; omega)
  have hq : hashInput (((((m3.setReg a0 (m3.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (m3.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 211 + 16#64)) =
      qHmsg p.powCtr msg p.r := by
    have hto : ∀ i, i < 64 → (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i).toNat = ADDR_HASH_IN + i := by
      intro i hi
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    -- bytes of the zeroed/tagged header outside the RC and msg copies
    have hhdr : ∀ i, i < 64 → (i < 8 ∨ (28 ≤ i ∧ i < 32)) →
        m3.getByte (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i) =
          s203.getByte (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i) := by
      intro i hi hr
      rw [hm3_byte, hm2_lo _ (by rw [hto i hi]; omega),
        hm1_fr _ (by rw [hb2_a0, hto i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hb2_byte]
    apply hashInput_qHmsg hpr.1 hpr.2
    · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hm3_gp]; decide
    · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_eq (by decide)]; decide
    · simp only [getByte_setPC, getByte_setReg]
      have h0 := hhdr 0 (by decide) (Or.inl (by decide))
      rw [BitVec.add_zero] at h0
      rw [h0]
      simp only [s203, getByte_setPC, getByte_setByte_eq]; rfl
    · intro i h1 h8
      simp only [getByte_setPC, getByte_setReg]
      rw [hhdr i (by omega) (Or.inl h8)]
      simp only [s203, getByte_setPC]
      rw [getByte_setByte_ne _ (by intro heq; have ht := congrArg BitVec.toNat heq; rw [hto i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; omega) _,
        getByte_setReg]
      exact hz1_bytes i (by omega)
    · intro i hi
      simp only [getByte_setPC, getByte_setReg]
      have hto8 : (BitVec.ofNat 64 ADDR_HASH_IN + 8#64 + BitVec.ofNat 64 i).toNat = ADDR_HASH_IN + 8 + i := by
        have h8 : (BitVec.ofNat 64 ADDR_HASH_IN + 8#64).toNat = ADDR_HASH_IN + 8 := by decide
        rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm3_byte, hm2_lo _ (by rw [hto8]; omega)]
      have hcp := hm1_cp i hi
      rw [hb2_a0, hb2_a1, show BitVec.ofNat 64 (ADDR_HASH_IN + 8) = BitVec.ofNat 64 ADDR_HASH_IN + 8#64 by decide] at hcp
      rw [hcp, hb2_byte]; exact bytesAt_sig_rc hs203_in.2.2 i hi
    · intro i h28 h32
      simp only [getByte_setPC, getByte_setReg]
      rw [hhdr i (by omega) (Or.inr ⟨h28, h32⟩)]
      simp only [s203, getByte_setPC]
      rw [getByte_setByte_ne _ (by intro heq; have ht := congrArg BitVec.toNat heq; rw [hto i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; omega) _,
        getByte_setReg]
      exact hz1_bytes i (by omega)
    · intro i hi
      simp only [getByte_setPC, getByte_setReg]
      rw [hm3_byte]
      have hj : i / 8 < 4 := by omega
      have h8i : 8 * (i / 8) < 32 := by omega
      have hcp := hm2_cp (i / 8) hj
      rw [hb3_a0, hb3_a1] at hcp
      have hsplit : BitVec.ofNat 64 ADDR_HASH_IN + 32#64 + BitVec.ofNat 64 i =
          (BitVec.ofNat 64 (ADDR_HASH_IN + 32) + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 (i % 8) := by
        rw [show BitVec.ofNat 64 ADDR_HASH_IN + 32#64 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) by decide, add_word_const]
        exact congrArg (BitVec.ofNat 64 (ADDR_HASH_IN + 32) + ·) (congrArg (BitVec.ofNat 64) (by omega))
      have hal : (BitVec.ofNat 64 (ADDR_HASH_IN + 32) + BitVec.ofNat 64 (8 * (i / 8))).toNat % 8 = 0 := by
        rw [BitVec.toNat_add, show (BitVec.ofNat 64 (ADDR_HASH_IN + 32)).toNat = 0x2020 by decide,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (i / 8) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x2020 + 8 * (i / 8) < 2 ^ 64)]; omega
      have hsplitM : BitVec.ofNat 64 ADDR_MESSAGE + BitVec.ofNat 64 i =
          (0#64 + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 (i % 8) := by
        have : ADDR_MESSAGE = 0 := rfl; rw [this, BitVec.zero_add, BitVec.zero_add, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have halM : ((0#64 : Word) + BitVec.ofNat 64 (8 * (i / 8))).toNat % 8 = 0 := by
        rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (i / 8) < 2 ^ 64)]; omega
      have hbyte_eq : m2.getByte (BitVec.ofNat 64 ADDR_HASH_IN + 32#64 + BitVec.ofNat 64 i) =
          b3.getByte (BitVec.ofNat 64 ADDR_MESSAGE + BitVec.ofNat 64 i) := by
        rw [hsplit, hsplitM]; unfold MachineState.getByte
        obtain ⟨ha1, ha2⟩ := aligned_add _ (BitVec.ofNat 64 (i % 8)) hal
        obtain ⟨hb1, hb2⟩ := aligned_add _ (BitVec.ofNat 64 (i % 8)) halM
        rw [ha1, ha2, hb1, hb2, alignToDword_of_lt8 (Nat.mod_lt i (by omega)), BitVec.add_zero, BitVec.add_zero, hcp]
      rw [hbyte_eq]; exact hm1_in.1 i hi
  refine ExecMatches.of_hashScratch (by omega) hcodeH hm3_pc'
    (by rw [hm3_gp]; decide) (by decide) (by rw [hm3_gp]; decide)
    (by rw [hm3_gp]; decide) (by rw [hm3_gp]; decide) hq ?_
  intro ans
  set sH4 := ((((m3.setReg a0 (m3.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (m3.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 211 + 16#64)
  set s220 := writeHash sH4 ans
  have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
    simp only [sH4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hm3_gp]; decide
  have hs220_pc : s220.pc = pcOf 216 := by
    simp only [s220, pc_writeHash, sH4, pc_setPC']; decide
  have hs220_gp : s220.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    simp only [s220, getReg_writeHash, sH4, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hm3_gp]
  have hs220_out : Words32At s220 (BitVec.ofNat 64 ADDR_HASH_OUT) ans := by
    have h := words32At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide); rwa [hsH4_a2] at h
  have hs220_in : InputMem s220 msg pk (encodeSig p) :=
    inputMem_of_mem_lt hm3_in (fun wa _ hlt => by
      simp only [s220]
      rw [getMem_writeHash_hashOut_frame hsH4_a2 (Or.inl (by have : ADDR_HASH_OUT = 0x2180 := rfl; omega))]
      simp only [sH4, getMem_setPC, getMem_setReg])
  -- 7. insn 216: callBack 216 OFF_PORS_CHECK + procPorsCheck_spec (≤ 980 cycles)
  let sP0 := (s220.setReg ra (pcOf 217)).setPC (pcOf OFF_PORS_CHECK)
  have st216 : Steps verifyImage s220 1 1 sP0 :=
    (step_jal (fetch_stage_at hst (off := 19) (by rfl) (decode_jal _ _ (by decide)) hs220_pc)).of_state_eq
      (by simp only [sP0, hs220_pc, show pcOf 216 + 4#64 = pcOf 217 by decide,
            show pcOf 216 + signExtend21 (back21 216 OFF_PORS_CHECK) = pcOf OFF_PORS_CHECK by decide])
  obtain ⟨kP, sP, hkP, hsP, hsP_pc, hsP_a0, hsP_idxs, hsP_reg, hsP_mem⟩ :=
    procPorsCheck_spec codeAt_verify_porsCheck sP0 ans rfl
      (by simp only [sP0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs220_gp])
      (by simp only [sP0, getReg_setPC]; rw [getReg_setReg_eq (by decide)]; decide)
      ⟨by simp only [sP0, getMem_setPC, getMem_setReg]; exact hs220_out.1,
       by simp only [sP0, getMem_setPC, getMem_setReg]; exact hs220_out.2.1,
       by simp only [sP0, getMem_setPC, getMem_setReg]; exact hs220_out.2.2.1,
       by simp only [sP0, getMem_setPC, getMem_setReg]; exact hs220_out.2.2.2⟩
  have hsP_pc' : sP.pc = pcOf 217 := by
    rw [hsP_pc]; simp only [sP0, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  have hsP_gp : sP.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    rw [hsP_reg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [sP0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs220_gp]
  have hsP_in : InputMem sP msg pk (encodeSig p) :=
    inputMem_of_mem_lt hs220_in (fun wa hwa hlt => by
      rw [hsP_mem wa hwa (Or.inl (by have : ADDR_PORS_IDXS = 0x2420 := rfl; omega))]
      simp only [sP0, getMem_setPC, getMem_setReg])
  -- 8. insn 217: bne a0 zero 8 (if powGood -> 219, else -> 218 -> haltFail)
  by_cases hpow : powGood ans = true
  · simp only [hpow, Bool.not_true, Bool.false_eq_true, ite_false]
    have hsP_a0' : sP.getReg a0 = 1#64 := by rw [hsP_a0, hpow]; rfl
    let s219 := sP.setPC (pcOf 219)
    have st217 : Steps verifyImage sP 1 1 s219 :=
      (step_bne_taken (fetch_stage_at hst (off := 20) (by rfl) (decode_bne _ _ _ (by decide)) hsP_pc')
        (by rw [hsP_a0', getReg_zero]; decide)).of_state_eq
        (by rw [hsP_pc', show pcOf 217 + signExtend13 8#13 = pcOf 219 by decide])
    have hs219_gp : s219.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [getReg_setPC, hsP_gp]
    -- 9. blk_H5 (219..221, 3 insns): extract s0 := hmsgPos ans (low 44 bits of HASH_OUT[0])
    have hH5 : Steps verifyImage s219 3 3 (blk_H5.res.toState s219) :=
      symRun_sound blk_H5 (codeAt_of_stage hst (off := 22) (len := 3) (by decide)) s219 rfl
        (by simp [blk_H5.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs219_gp]; decide)
    set s222 := blk_H5.res.toState s219
    have hs222_pc : s222.pc = pcOf IDX_FORS := by simp [s222, blk_H5.res, E.eval, pcOf, IDX_FORS]
    have hs222_gp : s222.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
      simp [s222, blk_H5.res, RegFile.get, E.eval, hs219_gp]
    have hs222_s0 : s222.getReg s0 = (hmsgPos ans).zeroExtend 64 := by
      have hld0 : s219.getMem (BitVec.ofNat 64 SCRATCH_BASE + 384#64) = ans.extractLsb' 0 64 := by
        rw [getMem_setPC, hsP_mem _ (by decide) (Or.inl (by decide))]
        simp only [sP0, getMem_setPC, getMem_setReg]
        simpa [show BitVec.ofNat 64 SCRATCH_BASE + 384#64 = BitVec.ofNat 64 ADDR_HASH_OUT by decide] using hs220_out.1
      simp only [s222, blk_H5.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs219_gp, hld0]
      exact hmsgPos_shift_extract ans
    have hs222_mem : ∀ wa, s222.getMem wa = sP.getMem wa := fun _ => by
      simp only [s222, blk_H5.res, Result.toState_getMem, memEval, s219, getMem_setPC]
    have hs222_idxs : PorsIdxsAt s222 (porsSorted (hmsgForsIdx ans)) :=
      ⟨(hsP_idxs hpow).1, fun m => by rw [hs222_mem]; exact (hsP_idxs hpow).2 m⟩
    have hs222_in : InputMem s222 msg pk (encodeSig p) :=
      inputMem_of_mem_lt hsP_in (fun wa _ _ => hs222_mem wa)
    have hpost : Steps verifyImage s220 (kP + 5) (kP + 5) s222 :=
      Steps.of_eq (Steps.trans st216 (Steps.trans hsP (Steps.trans st217 hH5))) (by omega) (by omega)
    exact (ExecMatches.of_steps (by omega : kP + 5 ≤ fuel - 228 - 5) hpost
      (hcont ans s222 (fuel - 228 - 5 - (kP + 5)) hpow (by omega) hs222_pc hs222_gp hs222_s0 hs222_idxs hs222_in)).mono_cycles (by omega)
  · have hpowF : powGood ans = false := Bool.eq_false_iff.mpr hpow
    simp only [hpowF, Bool.not_false, ite_true]
    have hsP_a0' : sP.getReg a0 = 0#64 := by rw [hsP_a0, hpowF]; rfl
    have hpc218 : pcOf 217 + 4#64 = pcOf 218 := by decide
    have hpcF : pcOf 218 + signExtend21 (back21 218 OFF_HALT_FAIL) = pcOf OFF_HALT_FAIL := by decide
    have st217 : Steps verifyImage sP 1 1 (sP.setPC (pcOf 218)) :=
      (step_bne_not_taken (fetch_stage_at hst (off := 20) (by rfl) (decode_bne _ _ _ (by decide)) hsP_pc')
        (by rw [hsP_a0', getReg_zero])).of_state_eq (by rw [hsP_pc', hpc218])
    have st218 : Steps verifyImage (sP.setPC (pcOf 218)) 1 1 (sP.setPC (pcOf OFF_HALT_FAIL)) :=
      (step_jal (fetch_stage_at hst (off := 21) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq
        (by rw [setReg_zero, pc_setPC', setPC_setPC, hpcF])
    have hpost : Steps verifyImage s220 (kP + 3) (kP + 3) (sP.setPC (pcOf OFF_HALT_FAIL)) :=
      Steps.of_eq (Steps.trans st216 (Steps.trans hsP (Steps.trans st217 st218))) (by omega) (by omega)
    exact (ExecMatches.of_steps (by omega : kP + 3 ≤ fuel - 228 - 5) hpost
      (ExecMatches.of_haltFail (by omega) codeAt_verify_haltFail rfl)).mono_cycles (by omega)


/-! ### 5. Stage 2 (`stageFors`, `idx 222..346`, `≤ 46,000` cycles) -/

/-- Stage 2 (`stageFors`, `idx 222..346`, `≤ 46,000` cycles): PORS+FP 9 leaves + 17-level
Octopus climb + trailing zero-pad check, wrapping `exec_stageFors_core` with `InputMem`. -/
theorem exec_stageFors {fuel maxRestCyc : Nat} {s : MachineState}
    {msg : Message} {pk : PublicKey} {p : ParsedSig} {d : BitVec 256}
    (hgood : porsIdxGood (hmsgForsIdx d) = true)
    (hfuel : 46000 ≤ fuel)
    (hpc : s.pc = pcOf IDX_FORS)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs0 : s.getReg s0 = (hmsgPos d).zeroExtend 64)
    (hidxs : PorsIdxsAt s (porsSorted (hmsgForsIdx d)))
    (hin : InputMem s msg pk (encodeSig p))
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (forsRoot : Bytes 16) (s' : MachineState) (fuel' : Nat),
      fuel - 46000 ≤ fuel' →
      s'.pc = pcOf IDX_HT →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s0 = (hmsgPos d).zeroExtend 64 →
      s'.getReg s2 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) →
      Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) forsRoot →
      InputMem s' msg pk (encodeSig p) →
      ExecMatches verifyImage fuel' s' (cont forsRoot) maxRestCyc) :
    ExecMatches verifyImage fuel s
      (forsVerify (hmsgPos d) (hmsgForsIdx d) p.fors >>= fun (rootOpt, forsComp) =>
        match rootOpt with
        | none => pure (.failure, forsComp)
        | some forsRoot => (fun r => (r.1, forsComp + r.2)) <$> cont forsRoot)
      (46000 + maxRestCyc) :=
  exec_stageFors_core hgood hfuel hpc hgp hs0 hidxs
    (bytesAt_sig_fors_skVal hin.2.2) (bytesAt_sig_fors_auth hin.2.2) cont
    (fun forsRoot s' fuel' hf' hpc' hgp' hs0' hs2' hcur' hmem' =>
      hcont forsRoot s' fuel' hf' hpc' hgp' hs0' hs2' hcur' (inputMem_of_mem_lt hin hmem'))

/-! ### 6. Stage 3 (`stageHt`, `idx 307..397`, `≤ 475,001` cycles) -/

private theorem and_mask_pow2_eq_mod {n k : Nat} :
    (BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 (n % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hmask : (2 ^ k - 1).testBit i = decide (i < k) := by
    rw [Nat.testBit_two_pow_sub_one]
  rw [hmask, Nat.testBit_mod_two_pow]
  cases decide (i < k) <;> simp

private theorem ushiftRight_eq_div_pow2 {n k : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> k) = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hle : n / 2 ^ k ≤ n := Nat.div_le_self n (2 ^ k)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

private def htHdrBase (l : Fin 5) (treeIdx : Nat) : Word :=
  (BitVec.ofNat 64 treeIdx <<< 16) ||| (BitVec.ofNat 64 l.val <<< 8)

private theorem htHdrBase_or_tag (tag : Byte) (l : Fin 5) {treeIdx : Nat} (ht : treeIdx < 2 ^ 48) :
    (htHdrBase l treeIdx ||| tag.zeroExtend 64) =
      addrHdrW0 tag (layerByte l) (addr48 treeIdx) := by
  have hl : l.val < 2 ^ 8 := Nat.lt_trans l.isLt (by decide)
  rw [addrHdrW0_eq_or]
  have hlayer : (layerByte l).zeroExtend 64 = BitVec.ofNat 64 l.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [layerByte, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega : l.val < 2 ^ 64)]
  have htree : (addr48 treeIdx).zeroExtend 64 = BitVec.ofNat 64 treeIdx := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr48, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega : treeIdx < 2 ^ 64)]
  rw [hlayer, htree, htHdrBase]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or]; cases (BitVec.ofNat 64 treeIdx <<< 16).getLsbD i <;>
    cases (BitVec.ofNat 64 l.val <<< 8).getLsbD i <;> cases (tag.zeroExtend 64).getLsbD i <;> rfl

private theorem addrHdrW1_leafOnly {leafIdx : Nat} (hl : leafIdx < 2 ^ 16) :
    BitVec.ofNat 64 leafIdx = addrHdrW1 (addr16 leafIdx) 0#16 0#16 0#16 := by
  rw [addrHdrW1_eq_or]
  have hz : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
  have h1 : ((0#64 : Word) <<< 16) = 0#64 := rfl
  have h2 : ((0#64 : Word) <<< 32) = 0#64 := rfl
  have h3 : ((0#64 : Word) <<< 48) = 0#64 := rfl
  rw [hz, h1, h2, h3, BitVec.or_zero, BitVec.or_zero, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega : leafIdx < 2 ^ 64)]

private theorem addrHdrW1_wotsChain {leafIdx cIdx d : Nat}
    (hl : leafIdx < 2 ^ 16) (hc : cIdx < 2 ^ 16) (hd : d < 2 ^ 16) :
    ((BitVec.ofNat 64 leafIdx ||| (BitVec.ofNat 64 cIdx <<< 16)) ||| (BitVec.ofNat 64 d <<< 32)) =
      addrHdrW1 (addr16 leafIdx) (addr16 cIdx) (addr16 d) 0#16 := by
  rw [addrHdrW1_eq_or]
  have hz : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
  have h3 : ((0#64 : Word) <<< 48) = 0#64 := rfl
  rw [hz, h3, BitVec.or_zero]
  have ha : (addr16 leafIdx).zeroExtend 64 = BitVec.ofNat 64 leafIdx := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega : leafIdx < 2 ^ 64)]
  have hb : (addr16 cIdx).zeroExtend 64 = BitVec.ofNat 64 cIdx := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega : cIdx < 2 ^ 64)]
  have hc' : (addr16 d).zeroExtend 64 = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
  rw [ha, hb, hc']

private theorem wotsDigit_zext64 (d : BitVec 6) :
    (d.zeroExtend 8).zeroExtend 64 = BitVec.ofNat 64 d.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hd := d.isLt
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 8), Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64)]

private theorem wotsSteps_sub (d : BitVec 6) :
    (63#64 : Word) - BitVec.ofNat 64 d.toNat = BitVec.ofNat 64 (63 - d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hd := d.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 63 % 2 ^ 64 = 63 by decide, Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64)]
  have h1 : 2 ^ 64 - d.toNat + 63 = (63 - d.toNat) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Exact remaining WOTS+C chain steps starting from chain index `idx` for `rem` chains. -/
private def wotsRemSteps (dig : BitVec 256) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, idx =>
      (if h : idx < 20 then WOTS_MAX_STEP - (wotsDigit dig ⟨idx, h⟩).toNat else 0) +
        wotsRemSteps dig rem (idx + 1)

private theorem foldl_add_init {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f a), ih (f a), Nat.add_assoc]

private theorem wotsRemSteps_eq_foldl (dig : BitVec 256) :
    ∀ (rem idx : Nat), idx + rem = 20 →
      wotsRemSteps dig rem idx =
        ((List.finRange 20).drop idx).foldl (fun acc i => acc + (WOTS_MAX_STEP - (wotsDigit dig i).toNat)) 0
  | 0, idx, h => by
      have h20 : idx = 20 := by omega
      subst h20; rw [List.drop_of_length_le (by simp)]; simp [wotsRemSteps]
  | rem + 1, idx, h => by
      have hlt : idx < 20 := by omega
      have hdrop : (List.finRange 20).drop idx = ⟨idx, hlt⟩ :: (List.finRange 20).drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      rw [wotsRemSteps, dif_pos hlt, hdrop, List.foldl_cons, Nat.zero_add,
        foldl_add_init (fun i => WOTS_MAX_STEP - (wotsDigit dig i).toNat),
        wotsRemSteps_eq_foldl dig rem (idx + 1) (by omega)]

private theorem wotsRemSteps_20 (dig : BitVec 256) (hgood : wotsDigestGood dig = true) :
    wotsRemSteps dig 20 0 = WOTS_VERIFY_CHAIN_STEPS := by
  rw [wotsRemSteps_eq_foldl dig 20 0 rfl, List.drop_zero]
  exact wotsVerify_sum_steps dig hgood

/-- Inner 20-chain WOTS+C verification loop (`idx 346..368`). -/
private theorem exec_wotsChains_loop {msg : Message} {pk : PublicKey} {p : ParsedSig}
    (l : Fin 5) (hp : Nat) (treeIdx leafIdx : Nat) (dig : BitVec 256)
    (lsig : LayerSig hp) (sigBase : Word)
    (htree : treeIdx < 2 ^ 48) (hleaf : leafIdx < 2 ^ 16)
    (hsig_rng : sigBase.toNat + layerSigBytes hp ≤ ADDR_HASH_IN)
    (cont : (Fin 20 → Bytes 16) → OracleComp HashSpec (Exit × Nat)) (maxRestCyc : Nat) :
    ∀ (m cIdx : Nat) (acc : Fin 20 → Bytes 16) (fuel : Nat) (s : MachineState),
      cIdx + (m + 1) = 20 →
      160 * (m + 1) + 15 * wotsRemSteps dig (m + 1) cIdx ≤ fuel →
      s.pc = pcOf 386 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s0 = BitVec.ofNat 64 treeIdx →
      s.getReg s1 = BitVec.ofNat 64 l.val →
      s.getReg s2 = sigBase + BitVec.ofNat 64 (3 + 16 * cIdx) →
      s.getReg s3 = BitVec.ofNat 64 hp →
      s.getReg s4 = BitVec.ofNat 64 leafIdx →
      s.getReg s6 = BitVec.ofNat 64 cIdx →
      s.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) →
      s.getReg s8 = htHdrBase l treeIdx →
      s.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx) →
      (∀ i : Fin 20, s.getByte (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val)) = (wotsDigit dig i).zeroExtend 8) →
      (∀ k : Fin 20, k.val < cIdx → Words16At s (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val)) (acc k)) →
      BytesAt s sigBase (encodeLayerSig lsig) →
      InputMem s msg pk (encodeSig p) →
      (∀ (pks : Fin 20 → Bytes 16) (s' : MachineState) (fuel' : Nat),
        fuel - (160 * (m + 1) + 15 * wotsRemSteps dig (m + 1) cIdx) ≤ fuel' →
        s'.pc = pcOf 409 →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s0 = BitVec.ofNat 64 treeIdx →
        s'.getReg s1 = BitVec.ofNat 64 l.val →
        s'.getReg s2 = sigBase + 323#64 →
        s'.getReg s3 = BitVec.ofNat 64 hp →
        s'.getReg s4 = BitVec.ofNat 64 leafIdx →
        s'.getReg s8 = htHdrBase l treeIdx →
        (∀ k : Fin 20, Words16At s' (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val)) (pks k)) →
        BytesAt s' sigBase (encodeLayerSig lsig) →
        InputMem s' msg pk (encodeSig p) →
        ExecMatches verifyImage fuel' s' (cont pks) maxRestCyc) →
      ExecMatches verifyImage fuel s
        (wotsVerifyChains l treeIdx leafIdx dig lsig.wotsSig (m + 1) cIdx acc >>= fun pks =>
          (fun r => (r.1, wotsRemSteps dig (m + 1) cIdx + r.2)) <$> cont pks)
        (156 * (m + 1) + 142 * wotsRemSteps dig (m + 1) cIdx + maxRestCyc) := by
  have hst := codeAt_verify_stageHt
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  have hCN : ADDR_CUR_NODE = 0x21A0 := rfl
  have hWP : ADDR_WOTS_PK = 0x2280 := rfl
  have hWD : ADDR_WOTS_DIGITS = 0x2400 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsig_len : layerSigBytes hp = 323 + 16 * hp := by
    unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega
  intro m
  induction m with
  | zero =>
      intro cIdx acc fuel s hsum hfuel hpc hgp hs0 hs1 hs2 hs3 hs4 hs6 hs7 hs8 hs9 hdigs hacc hlay hin hcont
      have hc19 : cIdx = 19 := by omega
      subst hc19
      let c19 : Fin 20 := ⟨19, by omega⟩
      let d19 : Nat := (wotsDigit dig c19).toNat
      have hd19_lt : d19 < 64 := (wotsDigit dig c19).isLt
      let st19 : Nat := WOTS_MAX_STEP - d19
      have hrem1 : wotsRemSteps dig 1 19 = st19 := by simp [wotsRemSteps, c19, d19, st19]
      -- 1. blk_W1 (346..349, 4 insns) + procMemcpyBytes(16)
      have hW1 : Steps verifyImage s 4 4 (blk_W1.res.toState s) :=
        symRun_sound blk_W1 (codeAt_of_stage hst (off := 39) (len := 4) (by decide)) s hpc
          (by simp [blk_W1.res, Result.obligs, Oblig.all])
      set b1 := blk_W1.res.toState s
      have hb1_pc : b1.pc = pcOf OFF_MEMCPY_BYTES := by simp [b1, blk_W1.res, E.eval, pcOf, OFF_MEMCPY_BYTES]
      have hb1_gp : b1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b1, blk_W1.res, RegFile.get, E.eval, hgp]
      have hb1_a0 : b1.getReg a0 = BitVec.ofNat 64 ADDR_CUR_NODE := by
        simp [b1, blk_W1.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_CUR_NODE, SCRATCH_BASE, OFF_CUR_NODE]
      have hb1_a1 : b1.getReg a1 = sigBase + BitVec.ofNat 64 (3 + 16 * 19) := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs2]
      have hb1_a2 : b1.getReg a2 = 16#64 := by simp [b1, blk_W1.res, RegFile.get, E.eval]
      have hb1_ra : b1.getReg ra = pcOf 390 := by simp [b1, blk_W1.res, RegFile.get, E.eval, pcOf]
      have hb1_mem : ∀ wa, b1.getMem wa = s.getMem wa := fun _ => rfl
      have hb1_byte : ∀ a, b1.getByte a = s.getByte a := fun _ => rfl
      have hs2_to : (sigBase + BitVec.ofNat 64 (3 + 16 * 19)).toNat = sigBase.toNat + 307 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      obtain ⟨m1, hm1, hm1_pc, hm1_reg, hm1_cp, hm1_fr⟩ :=
        procMemcpyBytes_spec codeAt_verify_memcpyBytes 16 b1 hb1_pc hb1_a2
          (by rw [hb1_a0]; decide)
          (by rw [hb1_a1, hs2_to]; omega)
          (Or.inr (by rw [hb1_a0, hb1_a1, hs2_to, show (BitVec.ofNat 64 ADDR_CUR_NODE).toNat = 0x21A0 by decide]; omega))
          (by rw [hb1_ra]; decide)
      have hm1_pc' : m1.pc = pcOf 390 := by rw [hm1_pc, hb1_ra]
      have hm1_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → m1.getReg r = b1.getReg r := hm1_reg
      have hm1_cur : Words16At m1 (BitVec.ofNat 64 ADDR_CUR_NODE) (lsig.wotsSig c19) := by
        apply words16At_of_bytesAt (by decide) (by decide)
        intro i hi; have hcp := hm1_cp i hi; rw [hb1_a0, hb1_a1] at hcp; rw [hcp, hb1_byte]
        exact bytesAt_layer_wotsSig hlay c19 i hi
      -- 2. insns 350..351: addi s2 s2 16; lbu t0 s9 0
      let s351 := (m1.setReg s2 (sigBase + 323#64)).setPC (pcOf 391)
      have st350 : Steps verifyImage m1 1 1 s351 :=
        (step_addi (fetch_stage_at hst (off := 43) (by rfl) (decode_addi ..) hm1_pc')).of_state_eq
          (by rw [hm1_keep s2 (by decide) (by decide) (by decide) (by decide)]
              have hb1_s2 : b1.getReg s2 = sigBase + BitVec.ofNat 64 (3 + 16 * 19) := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs2]
              rw [hb1_s2, signExtend12_val (by omega), add_word_const, hm1_pc']; rfl)
      have hm1_s9 : m1.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + 19) := by
        rw [hm1_keep s9 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs9]
      have hm1_dig19 : m1.getByte (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + 19)) = (wotsDigit dig c19).zeroExtend 8 := by
        rw [hm1_fr _ (Or.inr (by rw [hb1_a0]; decide)), hb1_byte]; exact hdigs c19
      let s352 := ((m1.setReg s2 (sigBase + 323#64)).setReg t0 (BitVec.ofNat 64 d19)).setPC (pcOf 392)
      have st351 : Steps verifyImage s351 1 1 s352 :=
        (Asm.step_lbu (fetch_stage_at hst (off := 44) (by rfl) (decode_lbu ..) rfl)
          (by simp only [s351, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_s9]; decide)).of_state_eq
          (by simp only [s351, s352, getReg_setPC]
              rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_s9, signExtend12_zero, BitVec.add_zero,
                getByte_setPC, getByte_setReg, hm1_dig19, wotsDigit_zext64,
                pc_setPC', setReg_setPC, setPC_setPC]; rfl)
      -- 3. blk_W2 (352..360, 9 insns) + exec_procWotsChain
      have hW2 : Steps verifyImage s352 9 9 (blk_W2.res.toState s352) :=
        symRun_sound blk_W2 (codeAt_of_stage hst (off := 45) (len := 9) (by decide)) s352 rfl
          (by simp [blk_W2.res, Result.obligs, Oblig.all])
      set b2 := blk_W2.res.toState s352
      have hs352_gp : s352.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep gp (by decide) (by decide) (by decide) (by decide), hb1_gp]
      have hs352_s0 : s352.getReg s0 = BitVec.ofNat 64 treeIdx := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s0 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs0]
      have hs352_s1 : s352.getReg s1 = BitVec.ofNat 64 l.val := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s1 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs1]
      have hs352_s2 : s352.getReg s2 = sigBase + 323#64 := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hs352_s3 : s352.getReg s3 = BitVec.ofNat 64 hp := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s3 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs3]
      have hs352_s4 : s352.getReg s4 = BitVec.ofNat 64 leafIdx := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s4 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs4]
      have hs352_s6 : s352.getReg s6 = 19#64 := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s6 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs6]
      have hs352_s7 : s352.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * 19) := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s7 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs7]
      have hs352_s8 : s352.getReg s8 = htHdrBase l treeIdx := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s8 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs8]
      have hs352_t0 : s352.getReg t0 = BitVec.ofNat 64 d19 := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
      have hb2_pc : b2.pc = pcOf OFF_WOTS_CHAIN := by simp [b2, blk_W2.res, E.eval, pcOf, OFF_WOTS_CHAIN]
      have hb2_gp : b2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_gp]
      have hb2_a0 : b2.getReg a0 = BitVec.ofNat 64 st19 := by
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs352_t0]
        exact wotsSteps_sub (wotsDigit dig c19)
      have hb2_a1 : b2.getReg a1 = addrHdrW0 TAG_CHAIN (layerByte l) (addr48 treeIdx) := by
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs352_s8]
        exact htHdrBase_or_tag TAG_CHAIN l htree
      have hb2_a2 : b2.getReg a2 = addrHdrW1 (addr16 leafIdx) (addr16 19) (addr16 d19) 0#16 := by
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs352_s4, hs352_s6, hs352_t0]
        exact addrHdrW1_wotsChain hleaf (by decide) (by omega)
      have hb2_ra : b2.getReg ra = pcOf 401 := by simp [b2, blk_W2.res, RegFile.get, E.eval, pcOf]
      have hb2_mem : ∀ wa, b2.getMem wa = m1.getMem wa := fun wa => by
        simp only [b2, blk_W2.res, Result.toState_getMem, memEval, s352, getMem_setPC, getMem_setReg]
      have hpreC : Steps verifyImage s 129 129 b2 :=
        Steps.of_eq (Steps.trans hW1 (Steps.trans hm1 (Steps.trans st350 (Steps.trans st351 hW2)))) (by omega) (by omega)
      have hspec_eq :
          (wotsVerifyChains l treeIdx leafIdx dig lsig.wotsSig 1 19 acc >>= fun pks =>
            (fun r => (r.1, wotsRemSteps dig 1 19 + r.2)) <$> cont pks) =
          (wotsChain l treeIdx leafIdx 19 d19 st19 (lsig.wotsSig c19) >>= fun ep =>
            (fun r => (r.1, st19 + r.2)) <$> cont (fun k => if k.val == 19 then ep else acc k)) := by
        conv_lhs => rw [wotsVerifyChains]
        simp only [wotsVerifyOneChain, show (19 : Nat) < 20 by omega, dite_true,
          hrem1, c19, d19, st19, bind_assoc, wotsVerifyChains, pure_bind]
      refine ((ExecMatches.of_steps (by omega : 129 ≤ fuel) hpreC
        (maxCyc := 19 + 142 * st19 + (8 + maxRestCyc)) ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hrem1]; omega)
      refine exec_procWotsChain codeAt_verify_wotsChain l treeIdx leafIdx 19 d19 st19 (lsig.wotsSig c19)
        hleaf (by decide) (by unfold st19 WOTS_MAX_STEP; omega) (fuel - 129) (8 + maxRestCyc) b2
        (by rw [hrem1] at hfuel; omega) hb2_pc hb2_gp hb2_a0 hb2_a1 hb2_a2
        ⟨by rw [hb2_mem]; exact hm1_cur.1, by rw [hb2_mem]; exact hm1_cur.2⟩
        (by rw [hb2_ra]; decide) _ ?_
      intro cS ep fuel' hf' hpost
      have hcS_pc : cS.pc = pcOf 401 := by rw [hpost.1, hb2_ra]
      have hcS_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → cS.getReg r = b2.getReg r := hpost.2.1
      have hcS_gp : cS.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hcS_keep gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_gp]
      have hcS_s0 : cS.getReg s0 = BitVec.ofNat 64 treeIdx := by rw [hcS_keep s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s0]
      have hcS_s1 : cS.getReg s1 = BitVec.ofNat 64 l.val := by rw [hcS_keep s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s1]
      have hcS_s2 : cS.getReg s2 = sigBase + 323#64 := by rw [hcS_keep s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s2]
      have hcS_s3 : cS.getReg s3 = BitVec.ofNat 64 hp := by rw [hcS_keep s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s3]
      have hcS_s4 : cS.getReg s4 = BitVec.ofNat 64 leafIdx := by rw [hcS_keep s4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s4]
      have hcS_s6 : cS.getReg s6 = 19#64 := by rw [hcS_keep s6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s6]
      have hcS_s7 : cS.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * 19) := by rw [hcS_keep s7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s7]
      have hcS_s8 : cS.getReg s8 = htHdrBase l treeIdx := by rw [hcS_keep s8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s8]
      -- 4. blk_W3 (361..367, 7 insns) + 368: bltu s6 t0 (not taken -> pcOf 409)
      have hW3 : Steps verifyImage cS 7 7 (blk_W3.res.toState cS) :=
        symRun_sound blk_W3 (codeAt_of_stage hst (off := 54) (len := 7) (by decide)) cS hcS_pc
          (by simp [blk_W3.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hcS_gp, hcS_s7]; decide)
      set b3 := blk_W3.res.toState cS
      have hb3_pc : b3.pc = pcOf 408 := by simp [b3, blk_W3.res, E.eval, pcOf]
      have hb3_s6 : b3.getReg s6 = 20#64 := by simp [b3, blk_W3.res, RegFile.get, E.eval, BinOp.eval, hcS_s6]
      have hb3_t0 : b3.getReg t0 = 20#64 := by simp [b3, blk_W3.res, RegFile.get, E.eval]
      have st368 : Steps verifyImage b3 1 1 (b3.setPC (pcOf 409)) :=
        (step_bltu_not_taken (fetch_stage_at hst (off := 61) (by rfl) (decode_bltu _ _ _ (by decide)) hb3_pc)
          (by rw [hb3_s6, hb3_t0]; decide)).of_state_eq
          (by rw [hb3_pc, show pcOf 408 + 4#64 = pcOf 409 by decide])
      have htail8 : Steps verifyImage cS 8 8 (b3.setPC (pcOf 409)) :=
        Steps.of_eq (Steps.trans hW3 st368) (by omega) (by omega)
      have hf_cont : fuel - (160 * (0 + 1) + 15 * wotsRemSteps dig (0 + 1) 19) ≤ fuel' - 8 := by
        rw [hrem1]; simp only [Nat.sub_sub] at hf'; exact fuel_sub_le hf' (by omega)
      have hb3_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
          (wa.toNat < ADDR_HASH_IN ∨ (ADDR_CUR_NODE + 16 ≤ wa.toNat ∧ wa.toNat < ADDR_WOTS_PK + 16 * 19)) →
          b3.getMem wa = s.getMem wa := by
        intro wa hwa hrng hout
        rw [getMem_toState_frame_lt (by
          simp only [blk_W3.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl) <;>
            (simp only [Addr.eval, E.eval, hcS_s7, BitVec.add_zero]; intro heq; subst heq
             have h1 : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * 19)).toNat = ADDR_WOTS_PK + 16 * 19 := by decide
             have h2 : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * 19) + 8#64).toNat = ADDR_WOTS_PK + 16 * 19 + 8 := by decide
             first | (rw [h1] at hout; omega) | (rw [h2] at hout; omega)))]
        rw [hpost.2.2.2 wa (by rcases hout with h1 | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1), hb2_mem]
        apply getMem_eq_of_getByte_eq hwa hrng
        intro k hk
        have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm1_fr _ (by rw [hb1_a0, hto, show (BitVec.ofNat 64 ADDR_CUR_NODE).toNat = ADDR_CUR_NODE by decide]; omega), hb1_byte]
      refine ExecMatches.of_steps (by rw [hrem1] at hfuel; omega : 8 ≤ fuel') htail8
        (hcont (fun k => if k.val == 19 then ep else acc k) (b3.setPC (pcOf 409)) (fuel' - 8) hf_cont rfl
          (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_gp])
          (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s0])
          (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s1])
          (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s2])
          (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s3])
          (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s4])
          (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s8]) ?_ ?_ ?_)
      · intro k
        by_cases hk19 : k.val = 19
        · simp only [hk19, beq_self_eq_true, ite_true]
          have hC0 : cS.getMem (BitVec.ofNat 64 SCRATCH_BASE + 416#64) = ep.extractLsb' 0 64 := by
            simpa [show BitVec.ofNat 64 SCRATCH_BASE + 416#64 = BitVec.ofNat 64 ADDR_CUR_NODE by decide] using hpost.2.2.1.1
          have hC1 : cS.getMem (BitVec.ofNat 64 SCRATCH_BASE + 424#64) = ep.extractLsb' 64 64 := by
            simpa [show BitVec.ofNat 64 SCRATCH_BASE + 424#64 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 by decide] using hpost.2.2.1.2
          constructor
          · rw [getMem_setPC]; simp [b3, blk_W3.res, memEval, Addr.eval, E.eval, BinOp.eval, hcS_gp, hcS_s7, ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]
            simpa [SCRATCH_BASE] using hC0
          · rw [getMem_setPC]; simp [b3, blk_W3.res, memEval, Addr.eval, E.eval, BinOp.eval, hcS_gp, hcS_s7, ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]
            simpa [SCRATCH_BASE] using hC1
        · have hklt : k.val < 19 := by have := k.isLt; omega
          simp only [beq_false_of_ne hk19, Bool.false_eq_true, ite_false]
          have hkto : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val)).toNat = ADDR_WOTS_PK + 16 * k.val := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hk8to : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val) + 8#64).toNat = ADDR_WOTS_PK + 16 * k.val + 8 := by
            rw [BitVec.toNat_add, hkto, BitVec.toNat_ofNat, show 8 % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt (by omega)]
          constructor
          · rw [getMem_setPC, hb3_mem_out _ (by rw [hkto]; omega) (by rw [hkto]; omega) (Or.inr ⟨by rw [hkto]; omega, by rw [hkto]; omega⟩)]
            exact (hacc k hklt).1
          · rw [getMem_setPC, hb3_mem_out _ (by rw [hk8to]; omega) (by rw [hk8to]; omega) (Or.inr ⟨by rw [hk8to]; omega, by rw [hk8to]; omega⟩)]
            exact (hacc k hklt).2
      · intro i hi
        have hlt : (sigBase + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_setPC, getByte_eq_of_getMem_lt (s1 := b3) (s2 := s) hlt (fun wa hwa hltw => hb3_mem_out wa hwa (by omega) (Or.inl hltw))]
        exact hlay i hi
      · exact inputMem_of_mem_lt hin (fun wa hwa hlt => by rw [getMem_setPC]; exact hb3_mem_out wa hwa (by omega) (Or.inl hlt))
  | succ m' ih =>
      intro cIdx acc fuel s hsum hfuel hpc hgp hs0 hs1 hs2 hs3 hs4 hs6 hs7 hs8 hs9 hdigs hacc hlay hin hcont
      have hc_lt19 : cIdx < 19 := by omega
      have hc_lt20 : cIdx < 20 := by omega
      let cCur : Fin 20 := ⟨cIdx, hc_lt20⟩
      let dCur : Nat := (wotsDigit dig cCur).toNat
      have hdCur_lt : dCur < 64 := (wotsDigit dig cCur).isLt
      let stCur : Nat := WOTS_MAX_STEP - dCur
      have hremS : wotsRemSteps dig (m' + 1 + 1) cIdx = stCur + wotsRemSteps dig (m' + 1) (cIdx + 1) := by
        simp [wotsRemSteps, hc_lt20, cCur, dCur, stCur]
      -- 1. blk_W1 (346..349, 4 insns) + procMemcpyBytes(16)
      have hW1 : Steps verifyImage s 4 4 (blk_W1.res.toState s) :=
        symRun_sound blk_W1 (codeAt_of_stage hst (off := 39) (len := 4) (by decide)) s hpc
          (by simp [blk_W1.res, Result.obligs, Oblig.all])
      set b1 := blk_W1.res.toState s
      have hb1_pc : b1.pc = pcOf OFF_MEMCPY_BYTES := by simp [b1, blk_W1.res, E.eval, pcOf, OFF_MEMCPY_BYTES]
      have hb1_gp : b1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b1, blk_W1.res, RegFile.get, E.eval, hgp]
      have hb1_a0 : b1.getReg a0 = BitVec.ofNat 64 ADDR_CUR_NODE := by
        simp [b1, blk_W1.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_CUR_NODE, SCRATCH_BASE, OFF_CUR_NODE]
      have hb1_a1 : b1.getReg a1 = sigBase + BitVec.ofNat 64 (3 + 16 * cIdx) := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs2]
      have hb1_a2 : b1.getReg a2 = 16#64 := by simp [b1, blk_W1.res, RegFile.get, E.eval]
      have hb1_ra : b1.getReg ra = pcOf 390 := by simp [b1, blk_W1.res, RegFile.get, E.eval, pcOf]
      have hb1_byte : ∀ a, b1.getByte a = s.getByte a := fun _ => rfl
      have hs2_to : (sigBase + BitVec.ofNat 64 (3 + 16 * cIdx)).toNat = sigBase.toNat + (3 + 16 * cIdx) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      obtain ⟨m1, hm1, hm1_pc, hm1_reg, hm1_cp, hm1_fr⟩ :=
        procMemcpyBytes_spec codeAt_verify_memcpyBytes 16 b1 hb1_pc hb1_a2
          (by rw [hb1_a0]; decide)
          (by rw [hb1_a1, hs2_to]; omega)
          (Or.inr (by rw [hb1_a0, hb1_a1, hs2_to, show (BitVec.ofNat 64 ADDR_CUR_NODE).toNat = 0x21A0 by decide]; omega))
          (by rw [hb1_ra]; decide)
      have hm1_pc' : m1.pc = pcOf 390 := by rw [hm1_pc, hb1_ra]
      have hm1_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → m1.getReg r = b1.getReg r := hm1_reg
      have hm1_cur : Words16At m1 (BitVec.ofNat 64 ADDR_CUR_NODE) (lsig.wotsSig cCur) := by
        apply words16At_of_bytesAt (by decide) (by decide)
        intro i hi; have hcp := hm1_cp i hi; rw [hb1_a0, hb1_a1] at hcp; rw [hcp, hb1_byte]
        exact bytesAt_layer_wotsSig hlay cCur i hi
      -- 2. insns 350..351: addi s2 s2 16; lbu t0 s9 0
      let s351 := (m1.setReg s2 (sigBase + BitVec.ofNat 64 (3 + 16 * (cIdx + 1)))).setPC (pcOf 391)
      have st350 : Steps verifyImage m1 1 1 s351 :=
        (step_addi (fetch_stage_at hst (off := 43) (by rfl) (decode_addi ..) hm1_pc')).of_state_eq
          (by rw [hm1_keep s2 (by decide) (by decide) (by decide) (by decide)]
              have hb1_s2 : b1.getReg s2 = sigBase + BitVec.ofNat 64 (3 + 16 * cIdx) := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs2]
              rw [hb1_s2, signExtend12_val (by omega), add_word_const, hm1_pc',
                show BitVec.ofNat 64 (3 + 16 * cIdx + 16) = BitVec.ofNat 64 (3 + 16 * (cIdx + 1)) from
                  congrArg (BitVec.ofNat 64) (by omega),
                show pcOf 390 + 4#64 = pcOf 391 by decide])
      have hm1_s9 : m1.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx) := by
        rw [hm1_keep s9 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs9]
      have hm1_digC : m1.getByte (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx)) = (wotsDigit dig cCur).zeroExtend 8 := by
        rw [hm1_fr _ (Or.inr (by rw [hb1_a0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)), hb1_byte]
        exact hdigs cCur
      let s352 := ((m1.setReg s2 (sigBase + BitVec.ofNat 64 (3 + 16 * (cIdx + 1)))).setReg t0 (BitVec.ofNat 64 dCur)).setPC (pcOf 392)
      have st351 : Steps verifyImage s351 1 1 s352 :=
        (Asm.step_lbu (fetch_stage_at hst (off := 44) (by rfl) (decode_lbu ..) rfl)
          (by simp only [s351, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_s9, signExtend12_zero, BitVec.add_zero,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).of_state_eq
          (by simp only [s351, s352, getReg_setPC]
              rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_s9, signExtend12_zero, BitVec.add_zero,
                getByte_setPC, getByte_setReg, hm1_digC, wotsDigit_zext64,
                pc_setPC', setReg_setPC, setPC_setPC]; rfl)
      -- 3. blk_W2 (352..360, 9 insns) + exec_procWotsChain
      have hW2 : Steps verifyImage s352 9 9 (blk_W2.res.toState s352) :=
        symRun_sound blk_W2 (codeAt_of_stage hst (off := 45) (len := 9) (by decide)) s352 rfl
          (by simp [blk_W2.res, Result.obligs, Oblig.all])
      set b2 := blk_W2.res.toState s352
      have hs352_gp : s352.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep gp (by decide) (by decide) (by decide) (by decide), hb1_gp]
      have hs352_s0 : s352.getReg s0 = BitVec.ofNat 64 treeIdx := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s0 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs0]
      have hs352_s1 : s352.getReg s1 = BitVec.ofNat 64 l.val := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s1 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs1]
      have hs352_s2 : s352.getReg s2 = sigBase + BitVec.ofNat 64 (3 + 16 * (cIdx + 1)) := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hs352_s3 : s352.getReg s3 = BitVec.ofNat 64 hp := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s3 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs3]
      have hs352_s4 : s352.getReg s4 = BitVec.ofNat 64 leafIdx := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s4 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs4]
      have hs352_s6 : s352.getReg s6 = BitVec.ofNat 64 cIdx := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s6 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs6]
      have hs352_s7 : s352.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s7 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs7]
      have hs352_s8 : s352.getReg s8 = htHdrBase l treeIdx := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hm1_keep s8 (by decide) (by decide) (by decide) (by decide)]; simp [b1, blk_W1.res, RegFile.get, E.eval, hs8]
      have hs352_s9 : s352.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx) := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hm1_s9]
      have hs352_t0 : s352.getReg t0 = BitVec.ofNat 64 dCur := by
        simp only [s352, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
      have hb2_pc : b2.pc = pcOf OFF_WOTS_CHAIN := by simp [b2, blk_W2.res, E.eval, pcOf, OFF_WOTS_CHAIN]
      have hb2_gp : b2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_gp]
      have hb2_a0 : b2.getReg a0 = BitVec.ofNat 64 stCur := by
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs352_t0]
        exact wotsSteps_sub (wotsDigit dig cCur)
      have hb2_a1 : b2.getReg a1 = addrHdrW0 TAG_CHAIN (layerByte l) (addr48 treeIdx) := by
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs352_s8]
        exact htHdrBase_or_tag TAG_CHAIN l htree
      have hb2_a2 : b2.getReg a2 = addrHdrW1 (addr16 leafIdx) (addr16 cIdx) (addr16 dCur) 0#16 := by
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs352_s4, hs352_s6, hs352_t0]
        exact addrHdrW1_wotsChain hleaf (by omega) (by omega)
      have hb2_ra : b2.getReg ra = pcOf 401 := by simp [b2, blk_W2.res, RegFile.get, E.eval, pcOf]
      have hb2_s9 : b2.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + (cIdx + 1)) := by
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs352_s9]
        rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      have hb2_mem : ∀ wa, b2.getMem wa = m1.getMem wa := fun wa => by
        simp only [b2, blk_W2.res, Result.toState_getMem, memEval, s352, getMem_setPC, getMem_setReg]
      have hpreC : Steps verifyImage s 129 129 b2 :=
        Steps.of_eq (Steps.trans hW1 (Steps.trans hm1 (Steps.trans st350 (Steps.trans st351 hW2)))) (by omega) (by omega)
      have hspec_eq :
          (wotsVerifyChains l treeIdx leafIdx dig lsig.wotsSig (m' + 1 + 1) cIdx acc >>= fun pks =>
            (fun r => (r.1, wotsRemSteps dig (m' + 1 + 1) cIdx + r.2)) <$> cont pks) =
          (wotsChain l treeIdx leafIdx cIdx dCur stCur (lsig.wotsSig cCur) >>= fun ep =>
            (fun r => (r.1, stCur + r.2)) <$>
              (wotsVerifyChains l treeIdx leafIdx dig lsig.wotsSig (m' + 1) (cIdx + 1)
                (fun k => if k.val == cIdx then ep else acc k) >>= fun pks =>
                (fun r => (r.1, wotsRemSteps dig (m' + 1) (cIdx + 1) + r.2)) <$> cont pks)) := by
        conv_lhs => rw [wotsVerifyChains]
        simp only [wotsVerifyOneChain, hc_lt20, dite_true, hremS, cCur, dCur, stCur,
          bind_assoc, map_bind, Functor.map_map]
        refine bind_congr fun ep => bind_congr fun pks => ?_
        congr 1; funext r; ext <;> [rfl; omega]
      refine ((ExecMatches.of_steps (by omega : 129 ≤ fuel) hpreC
        (maxCyc := 19 + 142 * stCur + (8 + (156 * (m' + 1) + 142 * wotsRemSteps dig (m' + 1) (cIdx + 1) + maxRestCyc)))
        ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hremS]; omega)
      refine exec_procWotsChain codeAt_verify_wotsChain l treeIdx leafIdx cIdx dCur stCur (lsig.wotsSig cCur)
        hleaf (by omega) (by unfold stCur WOTS_MAX_STEP; omega)
        (fuel - 129) (8 + (156 * (m' + 1) + 142 * wotsRemSteps dig (m' + 1) (cIdx + 1) + maxRestCyc)) b2
        (by rw [hremS] at hfuel; omega) hb2_pc hb2_gp hb2_a0 hb2_a1 hb2_a2
        ⟨by rw [hb2_mem]; exact hm1_cur.1, by rw [hb2_mem]; exact hm1_cur.2⟩
        (by rw [hb2_ra]; decide) _ ?_
      intro cS ep fuel' hf' hpost
      have hcS_pc : cS.pc = pcOf 401 := by rw [hpost.1, hb2_ra]
      have hcS_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → cS.getReg r = b2.getReg r := hpost.2.1
      have hcS_gp : cS.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hcS_keep gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_gp]
      have hcS_s0 : cS.getReg s0 = BitVec.ofNat 64 treeIdx := by rw [hcS_keep s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s0]
      have hcS_s1 : cS.getReg s1 = BitVec.ofNat 64 l.val := by rw [hcS_keep s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s1]
      have hcS_s2 : cS.getReg s2 = sigBase + BitVec.ofNat 64 (3 + 16 * (cIdx + 1)) := by rw [hcS_keep s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s2]
      have hcS_s3 : cS.getReg s3 = BitVec.ofNat 64 hp := by rw [hcS_keep s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s3]
      have hcS_s4 : cS.getReg s4 = BitVec.ofNat 64 leafIdx := by rw [hcS_keep s4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s4]
      have hcS_s6 : cS.getReg s6 = BitVec.ofNat 64 cIdx := by rw [hcS_keep s6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s6]
      have hcS_s7 : cS.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) := by rw [hcS_keep s7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s7]
      have hcS_s8 : cS.getReg s8 = htHdrBase l treeIdx := by rw [hcS_keep s8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, blk_W2.res, RegFile.get, E.eval, hs352_s8]
      have hcS_s9 : cS.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + (cIdx + 1)) := by rw [hcS_keep s9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s9]
      -- 4. blk_W3 (361..367, 7 insns) + 368: bltu s6 t0 (taken -> pcOf 386)
      have hW3 : Steps verifyImage cS 7 7 (blk_W3.res.toState cS) :=
        symRun_sound blk_W3 (codeAt_of_stage hst (off := 54) (len := 7) (by decide)) cS hcS_pc (by
          simp only [blk_W3.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hcS_gp, hcS_s7,
            SCRATCH_BASE, ADDR_WOTS_PK, OFF_WOTS_PK, BitVec.add_zero]
          repeat' constructor
          all_goals first
            | decide
            | (apply accessValid8_of_toNat <;>
                (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show 8 % 2 ^ 64 = 8 by decide, MEMORY_BYTES]
                 try rw [Nat.mod_eq_of_lt (by omega)]
                 try rw [Nat.mod_eq_of_lt (by omega)]
                 omega))
            | (intro heq; have ht := congrArg BitVec.toNat heq
               simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
               try rw [Nat.mod_eq_of_lt (by omega)] at ht
               try rw [Nat.mod_eq_of_lt (by omega)] at ht
               omega))
      set b3 := blk_W3.res.toState cS
      have hb3_pc : b3.pc = pcOf 408 := by simp [b3, blk_W3.res, E.eval, pcOf]
      have hb3_s6 : b3.getReg s6 = BitVec.ofNat 64 (cIdx + 1) := by
        simp only [b3, blk_W3.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hcS_s6]; rw [← BitVec.ofNat_add]
      have hb3_t0 : b3.getReg t0 = 20#64 := by simp [b3, blk_W3.res, RegFile.get, E.eval]
      have hpcBack : pcOf 408 + signExtend13 (back13 408 386) = pcOf 386 := by decide
      have st368 : Steps verifyImage b3 1 1 (b3.setPC (pcOf 386)) :=
        (step_bltu_taken (fetch_stage_at hst (off := 61) (by rfl) (decode_bltu _ _ _ (by decide)) hb3_pc)
          (by rw [hb3_s6, hb3_t0]; simp only [BitVec.ult, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)]; exact decide_eq_true (by omega))).of_state_eq
          (by rw [hb3_pc, hpcBack])
      have htail8 : Steps verifyImage cS 8 8 (b3.setPC (pcOf 386)) :=
        Steps.of_eq (Steps.trans hW3 st368) (by omega) (by omega)
      have hb3_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
          (wa.toNat < ADDR_HASH_IN ∨
           (ADDR_CUR_NODE + 16 ≤ wa.toNat ∧ wa.toNat < ADDR_WOTS_PK + 16 * cIdx) ∨
           ADDR_WOTS_PK + 16 * cIdx + 16 ≤ wa.toNat) →
          b3.getMem wa = s.getMem wa := by
        intro wa hwa hrng hout
        rw [getMem_toState_frame_lt (by
          simp only [blk_W3.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl) <;>
            (simp only [Addr.eval, E.eval, hcS_s7, BitVec.add_zero]; intro heq; subst heq
             simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hout
             repeat rw [Nat.mod_eq_of_lt (by omega)] at hout
             omega))]
        rw [hpost.2.2.2 wa (by rcases hout with h1 | ⟨h1, _⟩ | h1; exact Or.inl h1; exact Or.inr h1; exact Or.inr (by omega)), hb2_mem]
        apply getMem_eq_of_getByte_eq hwa hrng
        intro k hk
        have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm1_fr _ (by rw [hb1_a0, hto, show (BitVec.ofNat 64 ADDR_CUR_NODE).toNat = ADDR_CUR_NODE by decide]; omega), hb1_byte]
      refine ExecMatches.of_steps (by omega : 8 ≤ fuel') htail8 ?_
      refine ih (cIdx + 1) (fun k => if k.val == cIdx then ep else acc k) (fuel' - 8) (b3.setPC (pcOf 386))
        (by omega) (by rw [hremS] at hfuel; simp only [Nat.sub_sub] at hf'; omega) rfl
        (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_gp])
        (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s0])
        (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s1])
        (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s2])
        (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s3])
        (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s4])
        (by rw [getReg_setPC, hb3_s6])
        (by rw [getReg_setPC]; simp only [b3, blk_W3.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hcS_s7]
            rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s8])
        (by rw [getReg_setPC]; simp [b3, blk_W3.res, RegFile.get, E.eval, hcS_s9]) ?_ ?_ ?_ ?_ ?_
      · -- WOTS_DIGITS preserved (at 0x2400 >= ADDR_WOTS_PK + 320 = 0x23C0)
        intro i
        have hi := i.isLt
        have hto : (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val)).toNat = ADDR_WOTS_DIGITS + i.val := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [getByte_setPC]; unfold MachineState.getByte
        have hal8 : (alignToDword (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val))).toNat % 8 = 0 := by rw [alignToDword_toNat]; omega
        have hge : ADDR_WOTS_PK + 16 * cIdx + 16 ≤ (alignToDword (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val))).toNat := by
          rw [alignToDword_toNat, hto]; omega
        have hrng : (alignToDword (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val))).toNat + 8 ≤ MEMORY_BYTES := by
          rw [alignToDword_toNat, hto]; omega
        rw [hb3_mem_out _ hal8 hrng (Or.inr (Or.inr hge))]
        exact hdigs i
      · -- WOTS_PK[0..cIdx]
        intro k hk
        by_cases hkc : k.val = cIdx
        · simp only [hkc, beq_self_eq_true, ite_true]
          have hC0 : cS.getMem (BitVec.ofNat 64 SCRATCH_BASE + 416#64) = ep.extractLsb' 0 64 := by
            simpa [show BitVec.ofNat 64 SCRATCH_BASE + 416#64 = BitVec.ofNat 64 ADDR_CUR_NODE by decide] using hpost.2.2.1.1
          have hC1 : cS.getMem (BitVec.ofNat 64 SCRATCH_BASE + 424#64) = ep.extractLsb' 64 64 := by
            simpa [show BitVec.ofNat 64 SCRATCH_BASE + 424#64 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 by decide] using hpost.2.2.1.2
          have hne8 : BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) + 8#64 := by
            intro heq; have ht := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
            repeat rw [Nat.mod_eq_of_lt (by omega)] at ht
            omega
          constructor
          · rw [getMem_setPC]
            simp only [b3, blk_W3.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hcS_gp, hcS_s7, BitVec.add_zero]
            rw [if_neg hne8, ite_true]; simpa [SCRATCH_BASE] using hC0
          · rw [getMem_setPC]
            simp only [b3, blk_W3.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hcS_gp, hcS_s7, BitVec.add_zero]
            rw [ite_true]; simpa [SCRATCH_BASE] using hC1
        · have hklt : k.val < cIdx := by omega
          simp only [beq_false_of_ne hkc, Bool.false_eq_true, ite_false]
          have hkto : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val)).toNat = ADDR_WOTS_PK + 16 * k.val := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hk8to : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val) + 8#64).toNat = ADDR_WOTS_PK + 16 * k.val + 8 := by
            rw [BitVec.toNat_add, hkto, BitVec.toNat_ofNat, show 8 % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt (by omega)]
          constructor
          · rw [getMem_setPC, hb3_mem_out _ (by rw [hkto]; omega) (by rw [hkto]; omega) (Or.inr (Or.inl ⟨by rw [hkto]; omega, by rw [hkto]; omega⟩))]
            exact (hacc k hklt).1
          · rw [getMem_setPC, hb3_mem_out _ (by rw [hk8to]; omega) (by rw [hk8to]; omega) (Or.inr (Or.inl ⟨by rw [hk8to]; omega, by rw [hk8to]; omega⟩))]
            exact (hacc k hklt).2
      · -- BytesAt sigBase preserved
        intro i hi
        have hlt : (sigBase + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_setPC, getByte_eq_of_getMem_lt (s1 := b3) (s2 := s) hlt (fun wa hwa hltw => hb3_mem_out wa hwa (by omega) (Or.inl hltw))]
        exact hlay i hi
      · exact inputMem_of_mem_lt hin (fun wa hwa hlt => by rw [getMem_setPC]; exact hb3_mem_out wa hwa (by omega) (Or.inl hlt))
      · intro pks s' fuel'' hf'' hpc' hgp' hs0' hs1' hs2' hs3' hs4' hs8' hpks' hlay' hin'
        exact hcont pks s' fuel''
          (by rw [hremS]; simp only [Nat.sub_sub] at hf' hf''; exact fuel_sub_le_trans hf' (by simpa [Nat.sub_sub] using hf'') (by omega))
          hpc' hgp' hs0' hs1' hs2' hs3' hs4' hs8' hpks' hlay' hin'

private theorem fuel_sub_le_trans1 {f f' f'' a b c : Nat}
    (h1 : f - a ≤ f') (h2 : f' - b ≤ f'') (hle : a + b ≤ c) :
    f - c ≤ f'' := by omega

private theorem htLayer_fuel_arith {cHp kU hp : Nat} (hcHp : cHp ≤ 6) (hkU : kU ≤ 154) (hhp : hp ≤ 9) :
    ((cHp + 83 + 5 + (kU + 5) + (160 * 20 + 15 * 600)) + (324 + 5 + 9 + (9 + 125 * hp))) + 5 ≤ 15000 := by omega

private theorem add_323_shl4_eq_layerSigBytes (sigBase : Word) (hp : Nat) (hhp : hp ≤ 9) :
    (sigBase + 323#64) + (BitVec.ofNat 64 hp <<< 4) = sigBase + BitVec.ofNat 64 (layerSigBytes hp) := by
  have hsh : (BitVec.ofNat 64 hp <<< 4) = BitVec.ofNat 64 (16 * hp) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hlen : layerSigBytes hp = 323 + 16 * hp := by
    unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega
  rw [hsh, BitVec.add_assoc, ← BitVec.ofNat_add, hlen]

private theorem layerPos_lt (pos : BitVec 44) (l : Fin 5) :
    layerPos pos l < 2 ^ 44 := by
  have hpos := pos.isLt
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpos

private theorem layerHeight_lt4 {l : Fin 5} (hl : l.val < 4) : layerHeight l = 9 := by
  rcases l with ⟨v, hv⟩; interval_cases v <;> simp_all [layerHeight]

private theorem layerHeight_ge4 {l : Fin 5} (hl : ¬ l.val < 4) : layerHeight l = 8 := by
  rcases l with ⟨v, hv⟩; interval_cases v <;> simp_all [layerHeight]

/-- One hypertree layer (`idx 348..437`), parametric in `l : Fin 5`, `hp = layerHeight l`,
matching `htLayerVerify` with early reject (`1` compression, `≤ 450` cyc) or full layer
verification (`607 + hp` compressions, `≤ 95,000` cyc). -/
private theorem exec_htLayer {msg : Message} {pk : PublicKey} {p : ParsedSig}
    (pos : BitVec 44) (l : Fin 5) (hp : Nat) (hhp : hp = layerHeight l)
    (msgRoot : Bytes 16) (lsig : LayerSig hp) (sigBase : Word)
    (hsig_rng : sigBase.toNat + layerSigBytes hp ≤ ADDR_HASH_IN)
    (fuel maxRestCyc : Nat) (s : MachineState)
    (hfuel : 15000 ≤ fuel)
    (hpc : s.pc = pcOf 348)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs0 : s.getReg s0 = BitVec.ofNat 64 (layerPos pos l))
    (hs1 : s.getReg s1 = BitVec.ofNat 64 l.val)
    (hs2 : s.getReg s2 = sigBase)
    (hcur : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) msgRoot)
    (hlay : BytesAt s sigBase (encodeLayerSig lsig))
    (hin : InputMem s msg pk (encodeSig p))
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (nextRoot : Bytes 16) (s' : MachineState) (fuel' : Nat),
      fuel - 15000 ≤ fuel' →
      s'.pc = (if l.val < 4 then pcOf 348 else pcOf IDX_PK) →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) →
      s'.getReg s1 = BitVec.ofNat 64 (l.val + 1) →
      s'.getReg s2 = sigBase + BitVec.ofNat 64 (layerSigBytes hp) →
      Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) nextRoot →
      InputMem s' msg pk (encodeSig p) →
      ExecMatches verifyImage fuel' s' (cont nextRoot) maxRestCyc) :
    ExecMatches verifyImage fuel s
      (htLayerVerify l hp (layerTreeIdx pos l) (layerLeafIdx pos l) msgRoot lsig >>= fun (r, c) =>
        match r with
        | none => pure (.failure, c)
        | some nextRoot => (fun x => (x.1, c + x.2)) <$> cont nextRoot)
      (95000 + maxRestCyc) := by
  have hst := codeAt_verify_stageHt
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  have hHO : ADDR_HASH_OUT = 0x2180 := rfl
  have hCN : ADDR_CUR_NODE = 0x21A0 := rfl
  have hWP : ADDR_WOTS_PK = 0x2280 := rfl
  have hWD : ADDR_WOTS_DIGITS = 0x2400 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlp_lt : layerPos pos l < 2 ^ 44 := layerPos_lt pos l
  have htree_lt : layerTreeIdx pos l < 2 ^ 48 := by
    have ht := layerTreeIdx_lt pos l
    have htb : layerTreeBits l ≤ 35 := by fin_cases l <;> decide
    exact Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) (by omega))
  have hleaf_lt : layerLeafIdx pos l < 2 ^ 16 := by
    have hl := layerLeafIdx_lt pos l
    have hhl : layerHeight l ≤ 9 := by fin_cases l <;> decide
    exact Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by omega) (by omega))
  have hhp_le9 : hp ≤ 9 := by rw [hhp]; fin_cases l <;> decide
  have hsig_len : layerSigBytes hp = 323 + 16 * hp := by
    unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega
  -- 1. idx 308..316: dispatch hp = 9 vs 8, split leafIdx & treeIdx -> pcOf 357
  have hstepHp : ∃ (cHp : Nat) (s317 : MachineState), cHp ≤ 6 ∧ Steps verifyImage s cHp cHp s317 ∧
      s317.pc = pcOf 357 ∧
      s317.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      s317.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) ∧
      s317.getReg s1 = BitVec.ofNat 64 l.val ∧
      s317.getReg s2 = sigBase ∧
      s317.getReg s3 = BitVec.ofNat 64 hp ∧
      s317.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) ∧
      (∀ wa, s317.getMem wa = s.getMem wa) := by
    let s309 := (s.setReg t0 4#64).setPC (pcOf 349)
    have st308 : Steps verifyImage s 1 1 s309 :=
      (step_addi (fetch_stage_at hst (off := 1) (by rfl) (decode_addi ..) hpc)).of_state_eq
        (by rw [getReg_zero, signExtend12_val (by omega), BitVec.zero_add, hpc]; rfl)
    by_cases hl4 : l.val < 4
    · have hhp9 : hp = 9 := by rw [hhp, layerHeight_lt4 hl4]
      let s310 := s309.setPC (pcOf 350)
      have st309 : Steps verifyImage s309 1 1 s310 :=
        (step_bgeu_not_taken (fetch_stage_at hst (off := 2) (by rfl) (decode_bgeu _ _ _ (by decide)) rfl)
          (by simp only [s309, getReg_setPC]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs1,
                BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true hl4)).of_state_eq
          (by simp only [s309, s310, pc_setPC', setPC_setPC]; rfl)
      have hB : Steps verifyImage s310 4 4 (blk_T_hp9.res.toState s310) :=
        symRun_sound blk_T_hp9 (codeAt_of_stage hst (off := 3) (len := 4) (by decide)) s310 rfl
          (by simp [blk_T_hp9.res, Result.obligs, Oblig.all])
      set b := blk_T_hp9.res.toState s310
      have hs310_gp : s310.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp only [s310, s309, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hgp]
      have hs310_s0 : s310.getReg s0 = BitVec.ofNat 64 (layerPos pos l) := by simp only [s310, s309, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs0]
      have hs310_s1 : s310.getReg s1 = BitVec.ofNat 64 l.val := by simp only [s310, s309, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs1]
      have hs310_s2 : s310.getReg s2 = sigBase := by simp only [s310, s309, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs2]
      refine ⟨6, b, by omega, Steps.of_eq (Steps.trans st308 (Steps.trans st309 hB)) (by omega) (by omega),
        by simp [b, blk_T_hp9.res, E.eval, pcOf],
        by simp [b, blk_T_hp9.res, RegFile.get, E.eval, hs310_gp],
        ?_,
        by simp [b, blk_T_hp9.res, RegFile.get, E.eval, hs310_s1],
        by simp [b, blk_T_hp9.res, RegFile.get, E.eval, hs310_s2],
        by rw [hhp9]; simp [b, blk_T_hp9.res, RegFile.get, E.eval],
        ?_,
        fun wa => by simp [b, blk_T_hp9.res, Result.toState_getMem, memEval, s310, s309]⟩
      · simp only [b, blk_T_hp9.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs310_s0]
        rw [show (9#64 : Word).toNat % 64 = 9 by decide, ushiftRight_eq_div_pow2 (by omega : layerPos pos l < 2 ^ 64)]
        simp only [layerTreeIdx, layerHeight_lt4 hl4]
      · simp only [b, blk_T_hp9.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs310_s0]
        rw [show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) by decide, and_mask_pow2_eq_mod]
        simp only [layerLeafIdx, layerHeight_lt4 hl4]
    · have hhp8 : hp = 8 := by rw [hhp, layerHeight_ge4 hl4]
      let s314 := s309.setPC (pcOf 354)
      have st309 : Steps verifyImage s309 1 1 s314 :=
        (step_bgeu_taken (fetch_stage_at hst (off := 2) (by rfl) (decode_bgeu _ _ _ (by decide)) rfl)
          (by simp only [s309, getReg_setPC]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs1,
                BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false hl4)).of_state_eq
          (by simp only [s309, s314, pc_setPC', setPC_setPC, show pcOf 349 + signExtend13 (fwd13 349 354) = pcOf 354 by decide])
      have hB : Steps verifyImage s314 3 3 (blk_T_hp8.res.toState s314) :=
        symRun_sound blk_T_hp8 (codeAt_of_stage hst (off := 7) (len := 3) (by decide)) s314 rfl
          (by simp [blk_T_hp8.res, Result.obligs, Oblig.all])
      set b := blk_T_hp8.res.toState s314
      have hs314_gp : s314.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp only [s314, s309, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hgp]
      have hs314_s0 : s314.getReg s0 = BitVec.ofNat 64 (layerPos pos l) := by simp only [s314, s309, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs0]
      have hs314_s1 : s314.getReg s1 = BitVec.ofNat 64 l.val := by simp only [s314, s309, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs1]
      have hs314_s2 : s314.getReg s2 = sigBase := by simp only [s314, s309, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs2]
      refine ⟨5, b, by omega, Steps.of_eq (Steps.trans st308 (Steps.trans st309 hB)) (by omega) (by omega),
        by simp [b, blk_T_hp8.res, E.eval, pcOf],
        by simp [b, blk_T_hp8.res, RegFile.get, E.eval, hs314_gp],
        ?_,
        by simp [b, blk_T_hp8.res, RegFile.get, E.eval, hs314_s1],
        by simp [b, blk_T_hp8.res, RegFile.get, E.eval, hs314_s2],
        by rw [hhp8]; simp [b, blk_T_hp8.res, RegFile.get, E.eval],
        ?_,
        fun wa => by simp [b, blk_T_hp8.res, Result.toState_getMem, memEval, s314, s309]⟩
      · simp only [b, blk_T_hp8.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs314_s0]
        rw [show (8#64 : Word).toNat % 64 = 8 by decide, ushiftRight_eq_div_pow2 (by omega : layerPos pos l < 2 ^ 64)]
        simp only [layerTreeIdx, layerHeight_ge4 hl4]
      · simp only [b, blk_T_hp8.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs314_s0]
        rw [show (255#64 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide, and_mask_pow2_eq_mod]
        simp only [layerLeafIdx, layerHeight_ge4 hl4]
  obtain ⟨cHp, s317, hcHp, hs317, hs317_pc, hs317_gp, hs317_s0, hs317_s1, hs317_s2, hs317_s3, hs317_s4, hs317_mem⟩ := hstepHp
  -- 2. blk_T1 (317..322, 6 insns) + procZeroWords(8) (42 cyc)
  have hT1 : Steps verifyImage s317 6 6 (blk_T1.res.toState s317) :=
    symRun_sound blk_T1 (codeAt_of_stage hst (off := 10) (len := 6) (by decide)) s317 hs317_pc
      (by simp [blk_T1.res, Result.obligs, Oblig.all])
  set b1 := blk_T1.res.toState s317
  have hb1_pc : b1.pc = pcOf OFF_ZERO_WORDS := by simp [b1, blk_T1.res, E.eval, pcOf, OFF_ZERO_WORDS]
  have hb1_gp : b1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs317_gp]
  have hb1_s0 : b1.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs317_s0]
  have hb1_s1 : b1.getReg s1 = BitVec.ofNat 64 l.val := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs317_s1]
  have hb1_s2 : b1.getReg s2 = sigBase := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs317_s2]
  have hb1_s3 : b1.getReg s3 = BitVec.ofNat 64 hp := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs317_s3]
  have hb1_s4 : b1.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs317_s4]
  have hb1_s8 : b1.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by
    simp only [b1, blk_T1.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs317_s0, hs317_s1, htHdrBase]; rfl
  have hb1_a0 : b1.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN := by
    simp [b1, blk_T1.res, RegFile.get, E.eval, hs317_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb1_a1 : b1.getReg a1 = 8#64 := by simp [b1, blk_T1.res, RegFile.get, E.eval]
  have hb1_ra : b1.getReg ra = pcOf 363 := by simp [b1, blk_T1.res, RegFile.get, E.eval, pcOf]
  have hb1_mem : ∀ wa, b1.getMem wa = s.getMem wa := fun wa => hs317_mem wa
  obtain ⟨z1, hz1, hz1_pc, hz1_reg, hz1_zr, hz1_fr⟩ :=
    procZeroWords_spec codeAt_verify_zeroWords 8 b1 hb1_pc hb1_a1
      (by rw [hb1_a0]; decide) (by rw [hb1_a0]; decide) (by rw [hb1_ra]; decide)
  have hz1_pc' : z1.pc = pcOf 363 := by rw [hz1_pc, hb1_ra]
  have hz1_gp : z1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hz1_reg gp (by decide) (by decide), hb1_gp]
  have hz1_s0 : z1.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by rw [hz1_reg s0 (by decide) (by decide), hb1_s0]
  have hz1_s1 : z1.getReg s1 = BitVec.ofNat 64 l.val := by rw [hz1_reg s1 (by decide) (by decide), hb1_s1]
  have hz1_s2 : z1.getReg s2 = sigBase := by rw [hz1_reg s2 (by decide) (by decide), hb1_s2]
  have hz1_s3 : z1.getReg s3 = BitVec.ofNat 64 hp := by rw [hz1_reg s3 (by decide) (by decide), hb1_s3]
  have hz1_s4 : z1.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by rw [hz1_reg s4 (by decide) (by decide), hb1_s4]
  have hz1_s8 : z1.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by rw [hz1_reg s8 (by decide) (by decide), hb1_s8]
  have hz1_cur : Words16At z1 (BitVec.ofNat 64 ADDR_CUR_NODE) msgRoot := ⟨
    by rw [hz1_fr _ (Or.inr (by rw [hb1_a0]; decide)), hb1_mem]; exact hcur.1,
    by rw [hz1_fr _ (Or.inr (by rw [hb1_a0]; decide)), hb1_mem]; exact hcur.2⟩
  -- 3. blk_T2 (323..333, 11 insns) + procMemcpyBytes(3) (23 cyc) + 334: addi s2 s2 3
  have hT2 : Steps verifyImage z1 11 11 (blk_T2.res.toState z1) :=
    symRun_sound blk_T2 (codeAt_of_stage hst (off := 16) (len := 11) (by decide)) z1 hz1_pc'
      (by simp [blk_T2.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hz1_gp]; decide)
  set b2 := blk_T2.res.toState z1
  have hb2_pc : b2.pc = pcOf OFF_MEMCPY_BYTES := by simp [b2, blk_T2.res, E.eval, pcOf, OFF_MEMCPY_BYTES]
  have hb2_gp : b2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_gp]
  have hb2_s0 : b2.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s0]
  have hb2_s1 : b2.getReg s1 = BitVec.ofNat 64 l.val := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s1]
  have hb2_s2 : b2.getReg s2 = sigBase := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s2]
  have hb2_s3 : b2.getReg s3 = BitVec.ofNat 64 hp := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s3]
  have hb2_s4 : b2.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s4]
  have hb2_s8 : b2.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s8]
  have hb2_a0 : b2.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by
    simp [b2, blk_T2.res, RegFile.get, E.eval, BinOp.eval, hz1_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb2_a1 : b2.getReg a1 = sigBase := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s2]
  have hb2_a2 : b2.getReg a2 = 3#64 := by simp [b2, blk_T2.res, RegFile.get, E.eval]
  have hb2_ra : b2.getReg ra = pcOf 374 := by simp [b2, blk_T2.res, RegFile.get, E.eval, pcOf]
  have hb2_w0 : b2.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_DIGESTC (layerByte l) (addr48 (layerTreeIdx pos l)) := by
    simp only [b2, blk_T2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hz1_gp, hz1_s8, BitVec.add_zero]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact htHdrBase_or_tag TAG_DIGESTC l htree_lt
  have hb2_w1 : b2.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 (layerLeafIdx pos l)) 0#16 0#16 0#16 := by
    simp only [b2, blk_T2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hz1_gp, hz1_s4, BitVec.add_zero]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact addrHdrW1_leafOnly hleaf_lt
  have hb2_m0 : b2.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) = msgRoot.extractLsb' 0 64 := by
    simp only [b2, blk_T2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hz1_gp, BitVec.add_zero]
    rw [if_neg (by decide), if_pos (by decide)]
    simpa [show BitVec.ofNat 64 SCRATCH_BASE + 416#64 = BitVec.ofNat 64 ADDR_CUR_NODE by decide] using hz1_cur.1
  have hb2_m1 : b2.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 24)) = msgRoot.extractLsb' 64 64 := by
    simp only [b2, blk_T2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hz1_gp, BitVec.add_zero]
    rw [if_pos (by decide)]
    simpa [show BitVec.ofNat 64 SCRATCH_BASE + 424#64 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 by decide] using hz1_cur.2
  have hb2_mem_out : ∀ wa : Word, (wa.toNat < ADDR_HASH_IN ∨ ADDR_HASH_IN + 32 ≤ wa.toNat) → b2.getMem wa = z1.getMem wa := by
    intro wa hout
    exact getMem_toState_frame_lt (by
      simp only [blk_T2.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) <;>
        (simp only [Addr.eval, E.eval, hz1_gp, BitVec.add_zero]; intro heq; subst heq; revert hout; decide))
  have hb2_lt : ∀ wa : Word, wa.toNat < ADDR_HASH_IN → b2.getMem wa = s.getMem wa := fun wa hlt => by
    rw [hb2_mem_out wa (Or.inl hlt), hz1_fr wa (Or.inl (by rw [hb1_a0]; rw [show (BitVec.ofNat 64 ADDR_HASH_IN).toNat = ADDR_HASH_IN by decide]; exact hlt)), hb1_mem]
  have hb2_lay : BytesAt b2 sigBase (encodeLayerSig lsig) := fun i hi => by
    have hlt : (sigBase + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [getByte_eq_of_getMem_lt (s1 := b2) (s2 := s) hlt (fun wa _ hw => hb2_lt wa hw)]; exact hlay i hi
  obtain ⟨m1, hm1, hm1_pc, hm1_reg, hm1_cp, hm1_fr⟩ :=
    procMemcpyBytes_spec codeAt_verify_memcpyBytes 3 b2 hb2_pc hb2_a2
      (by rw [hb2_a0]; decide) (by rw [hb2_a1]; omega)
      (Or.inr (by rw [hb2_a0, hb2_a1, show (BitVec.ofNat 64 (ADDR_HASH_IN + 32)).toNat = ADDR_HASH_IN + 32 by decide]; omega))
      (by rw [hb2_ra]; decide)
  have hm1_pc' : m1.pc = pcOf 374 := by rw [hm1_pc, hb2_ra]
  have hm1_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → m1.getReg r = b2.getReg r := hm1_reg
  let s335 := (m1.setReg s2 (sigBase + 3#64)).setPC (pcOf 375)
  have st334 : Steps verifyImage m1 1 1 s335 :=
    (step_addi (fetch_stage_at hst (off := 27) (by rfl) (decode_addi ..) hm1_pc')).of_state_eq
      (by rw [hm1_keep s2 (by decide) (by decide) (by decide) (by decide), hb2_s2, signExtend12_val (by omega), hm1_pc']; rfl)
  have hpreD : Steps verifyImage s (cHp + 83) (cHp + 83) s335 :=
    Steps.of_eq (Steps.trans hs317 (Steps.trans hT1 (Steps.trans hz1 (Steps.trans hT2 (Steps.trans hm1 st334)))))
      (by omega) (by omega)
  have hs335_gp : s335.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    simp only [s335, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_keep gp (by decide) (by decide) (by decide) (by decide), hb2_gp]
  have hs335_s0 : s335.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by
    simp only [s335, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_keep s0 (by decide) (by decide) (by decide) (by decide), hb2_s0]
  have hs335_s1 : s335.getReg s1 = BitVec.ofNat 64 l.val := by
    simp only [s335, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_keep s1 (by decide) (by decide) (by decide) (by decide), hb2_s1]
  have hs335_s2 : s335.getReg s2 = sigBase + 3#64 := by
    simp only [s335, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  have hs335_s3 : s335.getReg s3 = BitVec.ofNat 64 hp := by
    simp only [s335, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_keep s3 (by decide) (by decide) (by decide) (by decide), hb2_s3]
  have hs335_s4 : s335.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by
    simp only [s335, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_keep s4 (by decide) (by decide) (by decide) (by decide), hb2_s4]
  have hs335_s8 : s335.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by
    simp only [s335, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hm1_keep s8 (by decide) (by decide) (by decide) (by decide), hb2_s8]
  have hm1_mem_lt32 : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
      wa.toNat < ADDR_HASH_IN + 32 → m1.getMem wa = b2.getMem wa := by
    intro wa hwa hrng hlt
    apply getMem_eq_of_getByte_eq hwa hrng; intro k hk
    have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hm1_fr _ (Or.inl (by rw [hb2_a0, hto, show (BitVec.ofNat 64 (ADDR_HASH_IN + 32)).toNat = ADDR_HASH_IN + 32 by decide]; omega))
  -- 4. hashScratch 0 64 0x180 at idx 335..339 (qDigestC, 1 block)
  have hcodeD : CodeAt verifyImage (pcOf 375) (hashScratch 0#12 64#12 0x180#12) := by
    have h := codeAt_of_stage hst (off := 28) (len := 5) (by decide)
    have hpc335 : pcOf (IDX_HT + 28) = pcOf 375 := rfl
    rw [hpc335] at h
    have hdrop : (stageHt.drop 28).take 5 = hashScratch 0#12 64#12 0x180#12 := by simp [stageHt, hashScratch]
    rwa [hdrop] at h
  let qD := qDigestC (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) msgRoot lsig.wotsCtr
  have hqD_blk : qD.blocks = 1 := blocks_qDigestC ..
  have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  have hspec_eq :
      (htLayerVerify l hp (layerTreeIdx pos l) (layerLeafIdx pos l) msgRoot lsig >>= fun (r, c) =>
        match r with
        | none => pure (.failure, c)
        | some nextRoot => (fun x => (x.1, c + x.2)) <$> cont nextRoot) =
      ((HashSpec.query qD : OracleComp HashSpec (BitVec 256)) >>= fun dig =>
        (fun x => (x.1, qD.blocks + x.2)) <$>
          (if !wotsDigestGood dig then pure (.failure, 0)
           else
             wotsVerifyChains l (layerTreeIdx pos l) (layerLeafIdx pos l) dig lsig.wotsSig 20 0 (fun _ => 0#128) >>= fun pks =>
               (fun x => (x.1, WOTS_VERIFY_CHAIN_STEPS + x.2)) <$>
                 (HashSpec.query (qWotsPk (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) pks) >>= fun ansW =>
                   (fun x => (x.1, (qWotsPk (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) pks).blocks + x.2)) <$>
                     (xmssClimb l (layerTreeIdx pos l) hp (layerLeafIdx pos l) (trunc128 ansW) lsig.xmssAuth >>= fun nextRoot =>
                       (fun x => (x.1, hp + x.2)) <$> cont nextRoot)))) := by
    simp only [htLayerVerify, wotsVerify, hashDigestC, hashWotsPk, qD, hqD_blk, blocks_qWotsPk,
      WOTS_ELL, WOTS_VERIFY_COMPRESSIONS, WOTS_PK_COMPRESSIONS, WOTS_VERIFY_CHAIN_STEPS,
      bind_assoc, map_bind, bind_map_left, Functor.map_map]
    refine bind_congr fun dig => ?_
    cases wotsDigestGood dig with
    | false => simp
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc, pure_bind, map_bind, Functor.map_map]
        refine bind_congr fun pks => bind_congr fun ansW => bind_congr fun nextRoot => ?_
        congr 1; funext x; ext <;> [rfl; omega]
  have hqD : hashInput (((((s335.setReg a0 (s335.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s335.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 375 + 16#64)) = qD := by
    apply hashInput_qDigestC
    · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs335_gp]; decide
    · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_eq (by decide)]; decide
    · simp only [getMem_setPC, getMem_setReg, s335]
      rw [hm1_mem_lt32 _ (by decide) (by decide) (by decide), hb2_w0]
    · simp only [getMem_setPC, getMem_setReg, s335]
      rw [hm1_mem_lt32 _ (by decide) (by decide) (by decide), hb2_w1]
    · constructor
      · simp only [getMem_setPC, getMem_setReg, s335]; rw [hm1_mem_lt32 _ (by decide) (by decide) (by decide), hb2_m0]
      · simp only [getMem_setPC, getMem_setReg, s335]
        rw [show BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 = BitVec.ofNat 64 (ADDR_HASH_IN + 24) by decide,
          hm1_mem_lt32 _ (by decide) (by decide) (by decide), hb2_m1]
    · intro i hi
      simp only [getByte_setPC, getByte_setReg, s335]
      have ha : BitVec.ofNat 64 ADDR_HASH_IN + 32#64 + BitVec.ofNat 64 i =
          BitVec.ofNat 64 (ADDR_HASH_IN + 32) + BitVec.ofNat 64 i := by
        rw [show BitVec.ofNat 64 ADDR_HASH_IN + 32#64 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) by decide]
      rw [ha, ← hb2_a0, hm1_cp i hi, hb2_a1]
      exact bytesAt_layer_wotsCtr hb2_lay i hi
    · intro i hi35 hi64
      simp only [getByte_setPC, getByte_setReg, s335]
      have hto : (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i).toNat = ADDR_HASH_IN + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1_fr _ (Or.inr (by rw [hb2_a0, hto, show (BitVec.ofNat 64 (ADDR_HASH_IN + 32)).toNat = ADDR_HASH_IN + 32 by decide]; omega))]
      unfold MachineState.getByte
      have hal : (alignToDword (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i)).toNat = ADDR_HASH_IN + 8 * (i / 8) := by
        rw [alignToDword_toNat, hto]; omega
      rw [hb2_mem_out _ (Or.inr (by rw [hal]; omega))]
      have hwa_eq : alignToDword (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i) =
          b1.getReg a0 + BitVec.ofNat 64 (8 * (i / 8)) := by
        apply BitVec.eq_of_toNat_eq
        rw [hal, hb1_a0, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hwa_eq, hz1_zr (i / 8) (by omega)]; unfold extractByte; simp
  refine ((ExecMatches.of_steps (by omega : cHp + 83 ≤ fuel) hpreD
    (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * qD.blocks + (159 + (156 * 20 + 142 * WOTS_VERIFY_CHAIN_STEPS + (324 + (4 + ORACLE_QUERY_RISCV_CYCLES * 6 + (9 + (9 + 254 * hp + (5 + maxRestCyc))))))))
    ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hOQ, hqD_blk, show WOTS_VERIFY_CHAIN_STEPS = 600 by rfl]; omega)
  refine ExecMatches.of_hashScratch (by omega : 5 ≤ fuel - (cHp + 83)) hcodeD rfl
    (by rw [hs335_gp]; decide) (by decide) (by rw [hs335_gp]; decide)
    (by rw [hs335_gp]; decide) (by rw [hs335_gp]; decide) hqD ?_
  intro dig
  set sD4 := ((((s335.setReg a0 (s335.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s335.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 375 + 16#64)
  set wD := writeHash sD4 dig
  have hsD4_a2 : sD4.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
    simp only [sD4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs335_gp]; decide
  have hwD_pc : wD.pc = pcOf 380 := by simp only [wD, pc_writeHash, sD4, pc_setPC']; decide
  have hwD_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → wD.getReg r = s335.getReg r := by
    intro r h0 h1 h2 ht0; simp only [wD, getReg_writeHash, sD4, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0), getReg_setReg_ne _ _ _ _ (Ne.symm h2),
      getReg_setReg_ne _ _ _ _ (Ne.symm h1), getReg_setReg_ne _ _ _ _ (Ne.symm h0)]
  have hwD_gp : wD.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hwD_keep gp (by decide) (by decide) (by decide) (by decide), hs335_gp]
  have hwD_s0 : wD.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by rw [hwD_keep s0 (by decide) (by decide) (by decide) (by decide), hs335_s0]
  have hwD_s1 : wD.getReg s1 = BitVec.ofNat 64 l.val := by rw [hwD_keep s1 (by decide) (by decide) (by decide) (by decide), hs335_s1]
  have hwD_s2 : wD.getReg s2 = sigBase + 3#64 := by rw [hwD_keep s2 (by decide) (by decide) (by decide) (by decide), hs335_s2]
  have hwD_s3 : wD.getReg s3 = BitVec.ofNat 64 hp := by rw [hwD_keep s3 (by decide) (by decide) (by decide) (by decide), hs335_s3]
  have hwD_s4 : wD.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by rw [hwD_keep s4 (by decide) (by decide) (by decide) (by decide), hs335_s4]
  have hwD_s8 : wD.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by rw [hwD_keep s8 (by decide) (by decide) (by decide) (by decide), hs335_s8]
  have hwD_dig : Words32At wD (BitVec.ofNat 64 ADDR_HASH_OUT) dig := by
    have h := words32At_of_writeHash sD4 dig (by rw [hsD4_a2]; decide); rwa [hsD4_a2] at h
  have hwD_mem_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → wD.getMem wa = s.getMem wa := by
    intro wa hwa hlt
    simp only [wD]
    rw [getMem_writeHash_hashOut_frame hsD4_a2 (Or.inl (by omega))]
    simp only [sD4, getMem_setPC, getMem_setReg, s335]
    rw [hm1_mem_lt32 wa hwa (by omega) (by omega), hb2_lt wa hlt]
  -- 5. idx 340: callBack OFF_DIGEST_UNPACK + procWotsDigestUnpack_spec
  let sU0 := (wD.setReg ra (pcOf 381)).setPC (pcOf OFF_DIGEST_UNPACK)
  have st340 : Steps verifyImage wD 1 1 sU0 :=
    (step_jal (fetch_stage_at hst (off := 33) (by rfl) (decode_jal _ _ (by decide)) hwD_pc)).of_state_eq
      (by simp only [sU0, hwD_pc, show pcOf 380 + 4#64 = pcOf 381 by decide,
            show pcOf 380 + signExtend21 (back21 380 OFF_DIGEST_UNPACK) = pcOf OFF_DIGEST_UNPACK by decide])
  obtain ⟨kU, sU, hkU, hsU, hsU_pc, hsU_a0, hsU_reg, hsU_digs, hsU_mem⟩ :=
    procWotsDigestUnpack_spec codeAt_verify_digestUnpack sU0 dig rfl
      (by simp only [sU0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hwD_gp])
      ⟨by simp only [sU0, getMem_setPC, getMem_setReg]; exact hwD_dig.1,
       by simp only [sU0, getMem_setPC, getMem_setReg]; exact hwD_dig.2.1,
       by simp only [sU0, getMem_setPC, getMem_setReg]; exact hwD_dig.2.2.1,
       by simp only [sU0, getMem_setPC, getMem_setReg]; exact hwD_dig.2.2.2⟩
      (by simp only [sU0, getReg_setPC]; rw [getReg_setReg_eq (by decide)]; decide)
  have hsU_pc' : sU.pc = pcOf 381 := by rw [hsU_pc]; simp only [sU0, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  cases hgood : wotsDigestGood dig with
  | false =>
      simp only [Bool.not_false, ite_true]
      have hsU_a0' : sU.getReg a0 = 0#64 := by rw [hsU_a0, hgood]; rfl
      let s342 := sU.setPC (pcOf 382)
      have st341 : Steps verifyImage sU 1 1 s342 :=
        (step_bne_not_taken (fetch_stage_at hst (off := 34) (by rfl) (decode_bne _ _ _ (by decide)) hsU_pc')
          (by rw [hsU_a0', getReg_zero])).of_state_eq
          (by simp only [s342, hsU_pc', show pcOf 381 + 4#64 = pcOf 382 by decide])
      let sHF := s342.setPC (pcOf OFF_HALT_FAIL)
      have st342 : Steps verifyImage s342 1 1 sHF :=
        (step_jal (fetch_stage_at hst (off := 35) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq
          (by simp only [sHF, s342, setReg_zero, pc_setPC', setPC_setPC,
                show pcOf 382 + signExtend21 (back21 382 OFF_HALT_FAIL) = pcOf OFF_HALT_FAIL by decide])
      have hrej : Steps verifyImage wD (kU + 3) (kU + 3) sHF :=
        Steps.of_eq (Steps.trans st340 (Steps.trans hsU (Steps.trans st341 st342))) (by omega) (by omega)
      refine (ExecMatches.of_steps (by omega : kU + 3 ≤ fuel - (cHp + 83) - 5) hrej
        (ExecMatches.of_haltFail (by omega) codeAt_verify_haltFail rfl)).mono_cycles (by omega)
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hsU_a0' : sU.getReg a0 = 1#64 := by rw [hsU_a0, hgood]; rfl
      let s343 := sU.setPC (pcOf 383)
      have st341 : Steps verifyImage sU 1 1 s343 :=
        (step_bne_taken (fetch_stage_at hst (off := 34) (by rfl) (decode_bne _ _ _ (by decide)) hsU_pc')
          (by rw [hsU_a0', getReg_zero]; decide)).of_state_eq
          (by simp only [s343, hsU_pc', show pcOf 381 + signExtend13 8#13 = pcOf 383 by decide])
      have hT3 : Steps verifyImage s343 3 3 (blk_T3.res.toState s343) :=
        symRun_sound blk_T3 (codeAt_of_stage hst (off := 36) (len := 3) (by decide)) s343 rfl
          (by simp [blk_T3.res, Result.obligs, Oblig.all])
      set b3 := blk_T3.res.toState s343
      have hpreW : Steps verifyImage wD (kU + 5) (kU + 5) b3 :=
        Steps.of_eq (Steps.trans st340 (Steps.trans hsU (Steps.trans st341 hT3))) (by omega) (by omega)
      have hsU_gp : sU.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hsU_reg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp only [sU0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hwD_gp]
      have hsU_s0 : sU.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by rw [hsU_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp only [sU0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hwD_s0]
      have hsU_s1 : sU.getReg s1 = BitVec.ofNat 64 l.val := by rw [hsU_reg s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp only [sU0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hwD_s1]
      have hsU_s2 : sU.getReg s2 = sigBase + 3#64 := by rw [hsU_reg s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp only [sU0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hwD_s2]
      have hsU_s3 : sU.getReg s3 = BitVec.ofNat 64 hp := by rw [hsU_reg s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp only [sU0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hwD_s3]
      have hsU_s4 : sU.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by rw [hsU_reg s4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp only [sU0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hwD_s4]
      have hsU_s8 : sU.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by rw [hsU_reg s8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp only [sU0, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hwD_s8]
      have hb3_mem_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → b3.getMem wa = s.getMem wa := by
        intro wa hwa hlt
        simp only [b3, blk_T3.res, Result.toState_getMem, memEval, s343, getMem_setPC]
        rw [hsU_mem wa hwa (Or.inl (by omega))]
        simp only [sU0, getMem_setPC, getMem_setReg]; exact hwD_mem_lt wa hwa hlt
      have hb3_lay : BytesAt b3 sigBase (encodeLayerSig lsig) := fun i hi => by
        have hlt : (sigBase + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_eq_of_getMem_lt (s1 := b3) (s2 := s) hlt (fun wa hwa hw => hb3_mem_lt wa hwa hw)]; exact hlay i hi
      -- 6. exec_wotsChains_loop (m = 19, cIdx = 0, wotsRemSteps = 600)
      have hrem20 : wotsRemSteps dig 20 0 = WOTS_VERIFY_CHAIN_STEPS := wotsRemSteps_20 dig hgood
      have hWVC : WOTS_VERIFY_CHAIN_STEPS = 600 := rfl
      refine (ExecMatches.of_steps (by omega : kU + 5 ≤ fuel - (cHp + 83) - 5) hpreW (maxCyc := 156 * 20 + 142 * WOTS_VERIFY_CHAIN_STEPS + (324 + (4 + ORACLE_QUERY_RISCV_CYCLES * 6 + (9 + (9 + 254 * hp + (5 + maxRestCyc)))))) ?_).mono_cycles (by omega)
      rw [← hrem20]
      refine exec_wotsChains_loop (msg := msg) (pk := pk) (p := p)
        l hp (layerTreeIdx pos l) (layerLeafIdx pos l) dig lsig sigBase htree_lt hleaf_lt hsig_rng
        (fun pks =>
          HashSpec.query (qWotsPk (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) pks) >>= fun ansW =>
            (fun x => (x.1, (qWotsPk (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) pks).blocks + x.2)) <$>
              (xmssClimb l (layerTreeIdx pos l) hp (layerLeafIdx pos l) (trunc128 ansW) lsig.xmssAuth >>= fun nextRoot =>
                (fun x => (x.1, hp + x.2)) <$> cont nextRoot))
        (324 + (4 + ORACLE_QUERY_RISCV_CYCLES * 6 + (9 + (9 + 254 * hp + (5 + maxRestCyc)))))
        19 0 (fun _ => 0#128) (fuel - (cHp + 83) - 5 - (kU + 5)) b3
        (by decide) (by rw [hrem20, hWVC]; omega)
        (by simp [b3, blk_T3.res, E.eval, pcOf])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval, s343, hsU_gp])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval, s343, hsU_s0])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval, s343, hsU_s1])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval, s343, hsU_s2])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval, s343, hsU_s3])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval, s343, hsU_s4])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval, BinOp.eval, s343, hsU_gp, ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval, s343, hsU_s8])
        (by simp [b3, blk_T3.res, RegFile.get, E.eval, BinOp.eval, s343, hsU_gp, ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS])
        (fun i => by simp only [b3, blk_T3.res, MachineState.getByte, Result.toState_getMem, memEval, s343, getMem_setPC]; exact hsU_digs hgood i)
        (fun k hk => by omega)
        hb3_lay
        (inputMem_of_mem_lt hin hb3_mem_lt) ?_
      intro pks s369 fuel1 hf1 hs369_pc hs369_gp hs369_s0 hs369_s1 hs369_s2 hs369_s3 hs369_s4 hs369_s8 hpks hlay1 hin1
      -- 7. blk_T4 (369..375, 7 insns) + procMemcpyWords(40) (282) + blk_T5 (376..378, 3) + procZeroWords(6) (32) = 324 insns
      have hT4 : Steps verifyImage s369 7 7 (blk_T4.res.toState s369) :=
        symRun_sound blk_T4 (codeAt_of_stage hst (off := 62) (len := 7) (by decide)) s369 hs369_pc
          (by simp [blk_T4.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs369_gp]; decide)
      set b4 := blk_T4.res.toState s369
      have hb4_pc : b4.pc = pcOf OFF_MEMCPY_WORDS := by simp [b4, blk_T4.res, E.eval, pcOf, OFF_MEMCPY_WORDS]
      have hb4_gp : b4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b4, blk_T4.res, RegFile.get, E.eval, hs369_gp]
      have hb4_s0 : b4.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by simp [b4, blk_T4.res, RegFile.get, E.eval, hs369_s0]
      have hb4_s1 : b4.getReg s1 = BitVec.ofNat 64 l.val := by simp [b4, blk_T4.res, RegFile.get, E.eval, hs369_s1]
      have hb4_s2 : b4.getReg s2 = sigBase + 323#64 := by simp [b4, blk_T4.res, RegFile.get, E.eval, hs369_s2]
      have hb4_s3 : b4.getReg s3 = BitVec.ofNat 64 hp := by simp [b4, blk_T4.res, RegFile.get, E.eval, hs369_s3]
      have hb4_s4 : b4.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by simp [b4, blk_T4.res, RegFile.get, E.eval, hs369_s4]
      have hb4_s8 : b4.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by simp [b4, blk_T4.res, RegFile.get, E.eval, hs369_s8]
      have hb4_a0 : b4.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by
        simp [b4, blk_T4.res, RegFile.get, E.eval, BinOp.eval, hs369_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
      have hb4_a1 : b4.getReg a1 = BitVec.ofNat 64 ADDR_WOTS_PK := by
        simp [b4, blk_T4.res, RegFile.get, E.eval, BinOp.eval, hs369_gp, ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]
      have hb4_a2 : b4.getReg a2 = 40#64 := by simp [b4, blk_T4.res, RegFile.get, E.eval]
      have hb4_ra : b4.getReg ra = pcOf 416 := by simp [b4, blk_T4.res, RegFile.get, E.eval, pcOf]
      have hb4_w0 : b4.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_WOTSPK (layerByte l) (addr48 (layerTreeIdx pos l)) := by
        simp only [b4, blk_T4.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hs369_gp, hs369_s8, BitVec.add_zero]
        rw [if_neg (by decide), if_pos (by decide)]; exact htHdrBase_or_tag TAG_WOTSPK l htree_lt
      have hb4_w1 : b4.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 (layerLeafIdx pos l)) 0#16 0#16 0#16 := by
        simp only [b4, blk_T4.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hs369_gp, hs369_s4, BitVec.add_zero]
        rw [if_pos (by decide)]; exact addrHdrW1_leafOnly hleaf_lt
      have hb4_mem_out : ∀ wa : Word, (wa.toNat < ADDR_HASH_IN ∨ ADDR_HASH_IN + 16 ≤ wa.toNat) → b4.getMem wa = s369.getMem wa := by
        intro wa hout
        exact getMem_toState_frame_lt (by
          simp only [blk_T4.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl) <;>
            (simp only [Addr.eval, E.eval, hs369_gp, BitVec.add_zero]; intro heq; subst heq; revert hout; decide))
      obtain ⟨mw, hmw, hmw_pc, hmw_reg, hmw_cp, hmw_fr⟩ :=
        procMemcpyWords_spec codeAt_verify_memcpyWords 40 b4 hb4_pc hb4_a2
          (by rw [hb4_a0]; decide) (by rw [hb4_a1]; decide)
          (by rw [hb4_a0]; decide) (by rw [hb4_a1]; decide)
          (Or.inl (by rw [hb4_a0, hb4_a1]; decide)) (by rw [hb4_ra]; decide)
      have hmw_pc' : mw.pc = pcOf 416 := by rw [hmw_pc, hb4_ra]
      have hmw_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → mw.getReg r = b4.getReg r := hmw_reg
      have hT5 : Steps verifyImage mw 3 3 (blk_T5.res.toState mw) :=
        symRun_sound blk_T5 (codeAt_of_stage hst (off := 69) (len := 3) (by decide)) mw hmw_pc'
          (by simp [blk_T5.res, Result.obligs, Oblig.all])
      set b5 := blk_T5.res.toState mw
      have hb5_pc : b5.pc = pcOf OFF_ZERO_WORDS := by simp [b5, blk_T5.res, E.eval, pcOf, OFF_ZERO_WORDS]
      have hb5_gp : b5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b5, blk_T5.res, RegFile.get, E.eval, hmw_keep gp (by decide) (by decide) (by decide) (by decide), hb4_gp]
      have hb5_a0 : b5.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 336) := by
        simp [b5, blk_T5.res, RegFile.get, E.eval, BinOp.eval, hmw_keep gp (by decide) (by decide) (by decide) (by decide), hb4_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
      have hb5_a1 : b5.getReg a1 = 6#64 := by simp [b5, blk_T5.res, RegFile.get, E.eval]
      have hb5_ra : b5.getReg ra = pcOf 419 := by simp [b5, blk_T5.res, RegFile.get, E.eval, pcOf]
      have hb5_mem : ∀ wa, b5.getMem wa = mw.getMem wa := fun _ => rfl
      obtain ⟨z2, hz2, hz2_pc, hz2_reg, hz2_zr, hz2_fr⟩ :=
        procZeroWords_spec codeAt_verify_zeroWords 6 b5 hb5_pc hb5_a1
          (by rw [hb5_a0]; decide) (by rw [hb5_a0]; decide) (by rw [hb5_ra]; decide)
      have hz2_pc' : z2.pc = pcOf 419 := by rw [hz2_pc, hb5_ra]
      have hz2_gp : z2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hz2_reg gp (by decide) (by decide), hb5_gp]
      have hz2_s0 : z2.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by
        rw [hz2_reg s0 (by decide) (by decide)]; simp [b5, blk_T5.res, RegFile.get, E.eval, hmw_keep s0 (by decide) (by decide) (by decide) (by decide), hb4_s0]
      have hz2_s1 : z2.getReg s1 = BitVec.ofNat 64 l.val := by
        rw [hz2_reg s1 (by decide) (by decide)]; simp [b5, blk_T5.res, RegFile.get, E.eval, hmw_keep s1 (by decide) (by decide) (by decide) (by decide), hb4_s1]
      have hz2_s2 : z2.getReg s2 = sigBase + 323#64 := by
        rw [hz2_reg s2 (by decide) (by decide)]; simp [b5, blk_T5.res, RegFile.get, E.eval, hmw_keep s2 (by decide) (by decide) (by decide) (by decide), hb4_s2]
      have hz2_s3 : z2.getReg s3 = BitVec.ofNat 64 hp := by
        rw [hz2_reg s3 (by decide) (by decide)]; simp [b5, blk_T5.res, RegFile.get, E.eval, hmw_keep s3 (by decide) (by decide) (by decide) (by decide), hb4_s3]
      have hz2_s4 : z2.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by
        rw [hz2_reg s4 (by decide) (by decide)]; simp [b5, blk_T5.res, RegFile.get, E.eval, hmw_keep s4 (by decide) (by decide) (by decide) (by decide), hb4_s4]
      have hz2_s8 : z2.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by
        rw [hz2_reg s8 (by decide) (by decide)]; simp [b5, blk_T5.res, RegFile.get, E.eval, hmw_keep s8 (by decide) (by decide) (by decide) (by decide), hb4_s8]
      have hpreWpk : Steps verifyImage s369 324 324 z2 :=
        Steps.of_eq (Steps.trans hT4 (Steps.trans hmw (Steps.trans hT5 hz2))) (by omega) (by omega)
      have hz2_mem_lt : ∀ wa : Word, wa.toNat < ADDR_HASH_IN → z2.getMem wa = s369.getMem wa := fun wa hlt => by
        rw [hz2_fr wa (Or.inl (by rw [hb5_a0]; exact Nat.lt_trans hlt (by decide))),
          hb5_mem, hmw_fr wa (Or.inl (by rw [hb4_a0]; exact Nat.lt_trans hlt (by decide))),
          hb4_mem_out wa (Or.inl hlt)]
      -- hashScratch 0 384 0x180 at idx 379..383 (qWotsPk, 6 blocks)
      have hcodeWpk : CodeAt verifyImage (pcOf 419) (hashScratch 0#12 384#12 0x180#12) := by
        have h := codeAt_of_stage hst (off := 72) (len := 5) (by decide)
        have hpc379 : pcOf (IDX_HT + 72) = pcOf 419 := rfl
        rw [hpc379] at h
        have hdrop : (stageHt.drop 72).take 5 = hashScratch 0#12 384#12 0x180#12 := by simp [stageHt, hashScratch]
        rwa [hdrop] at h
      let qW := qWotsPk (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) pks
      have hqW_blk : qW.blocks = 6 := blocks_qWotsPk ..
      have hqW : hashInput (((((z2.setReg a0 (z2.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 384#12)).setReg a2 (z2.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 419 + 16#64)) = qW := by
        apply hashInput_qWotsPk
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hz2_gp]; decide
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide)]; decide
        · simp only [getMem_setPC, getMem_setReg]
          rw [hz2_fr _ (Or.inl (by rw [hb5_a0]; decide)), hb5_mem,
            hmw_fr _ (Or.inl (by rw [hb4_a0]; decide)), hb4_w0]
        · simp only [getMem_setPC, getMem_setReg]
          rw [hz2_fr _ (Or.inl (by rw [hb5_a0]; decide)), hb5_mem,
            hmw_fr _ (Or.inl (by rw [hb4_a0]; decide)), hb4_w1]
        · intro c
          have hc := c.isLt
          constructor
          · simp only [getMem_setPC, getMem_setReg]
            have ha0 : BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * c.val) = b4.getReg a0 + BitVec.ofNat 64 (8 * (2 * c.val)) := by
              rw [hb4_a0, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
            have hs0' : b4.getReg a1 + BitVec.ofNat 64 (8 * (2 * c.val)) = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * c.val) := by
              rw [hb4_a1, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
            rw [hz2_fr _ (Or.inl (by rw [hb5_a0, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)),
              hb5_mem, ha0, hmw_cp (2 * c.val) (by omega), hs0',
              hb4_mem_out _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
            exact (hpks c).1
          · simp only [getMem_setPC, getMem_setReg]
            have ha1 : BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * c.val) + 8#64 = b4.getReg a0 + BitVec.ofNat 64 (8 * (2 * c.val + 1)) := by
              rw [hb4_a0, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
            have hs1' : b4.getReg a1 + BitVec.ofNat 64 (8 * (2 * c.val + 1)) = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * c.val) + 8#64 := by
              rw [hb4_a1, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
            rw [hz2_fr _ (Or.inl (by rw [hb5_a0, BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (8#64 : Word).toNat = 8 by decide,
                  show (BitVec.ofNat 64 (ADDR_HASH_IN + 336)).toNat = ADDR_HASH_IN + 336 by decide,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)),
              hb5_mem, ha1, hmw_cp (2 * c.val + 1) (by omega), hs1',
              hb4_mem_out _ (Or.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (8#64 : Word).toNat = 8 by decide,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
            exact (hpks c).2
        · intro k hk
          simp only [getMem_setPC, getMem_setReg]
          have ha : BitVec.ofNat 64 (ADDR_HASH_IN + 336 + 8 * k) = b5.getReg a0 + BitVec.ofNat 64 (8 * k) := by
            rw [hb5_a0, ← BitVec.ofNat_add]
          rw [ha]; exact hz2_zr k hk
      have hf1_lb : 1800 ≤ fuel1 := by
        rw [hrem20, hWVC] at hf1; simp only [Nat.sub_sub] at hf1; omega
      refine ExecMatches.of_steps (by omega : 324 ≤ fuel1) hpreWpk ?_
      refine (ExecMatches.of_hashScratch (by omega : 5 ≤ fuel1 - 324) hcodeWpk hz2_pc'
        (by rw [hz2_gp]; decide) (by decide) (by rw [hz2_gp]; decide)
        (by rw [hz2_gp]; decide) (by rw [hz2_gp]; decide) hqW ?_).mono_cycles (by rw [hqW_blk])
      intro ansW
      set sW4 := ((((z2.setReg a0 (z2.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 384#12)).setReg a2 (z2.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 419 + 16#64)
      set wW := writeHash sW4 ansW
      have hsW4_a2 : sW4.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
        simp only [sW4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hz2_gp]; decide
      have hwW_pc : wW.pc = pcOf 424 := by simp only [wW, pc_writeHash, sW4, pc_setPC']; decide
      have hwW_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → wW.getReg r = z2.getReg r := by
        intro r h0 h1 h2 ht0; simp only [wW, getReg_writeHash, sW4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0), getReg_setReg_ne _ _ _ _ (Ne.symm h2),
          getReg_setReg_ne _ _ _ _ (Ne.symm h1), getReg_setReg_ne _ _ _ _ (Ne.symm h0)]
      have hwW_gp : wW.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hwW_keep gp (by decide) (by decide) (by decide) (by decide), hz2_gp]
      have hwW_s0 : wW.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by rw [hwW_keep s0 (by decide) (by decide) (by decide) (by decide), hz2_s0]
      have hwW_s1 : wW.getReg s1 = BitVec.ofNat 64 l.val := by rw [hwW_keep s1 (by decide) (by decide) (by decide) (by decide), hz2_s1]
      have hwW_s2 : wW.getReg s2 = sigBase + 323#64 := by rw [hwW_keep s2 (by decide) (by decide) (by decide) (by decide), hz2_s2]
      have hwW_s3 : wW.getReg s3 = BitVec.ofNat 64 hp := by rw [hwW_keep s3 (by decide) (by decide) (by decide) (by decide), hz2_s3]
      have hwW_s4 : wW.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by rw [hwW_keep s4 (by decide) (by decide) (by decide) (by decide), hz2_s4]
      have hwW_s8 : wW.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by rw [hwW_keep s8 (by decide) (by decide) (by decide) (by decide), hz2_s8]
      have hwW_out : Words32At wW (BitVec.ofNat 64 ADDR_HASH_OUT) ansW := by
        have h := words32At_of_writeHash sW4 ansW (by rw [hsW4_a2]; decide); rwa [hsW4_a2] at h
      have hwW_mem_lt : ∀ wa : Word, wa.toNat < ADDR_HASH_IN → wW.getMem wa = s369.getMem wa := fun wa hlt => by
        simp only [wW]
        rw [getMem_writeHash_hashOut_frame hsW4_a2 (Or.inl (by omega))]
        simp only [sW4, getMem_setPC, getMem_setReg]; exact hz2_mem_lt wa hlt
      -- 8. blk_T6 (384..392, 9 insns) + exec_procXmssClimb
      have hT6 : Steps verifyImage wW 9 9 (blk_T6.res.toState wW) :=
        symRun_sound blk_T6 (codeAt_of_stage hst (off := 77) (len := 9) (by decide)) wW hwW_pc
          (by simp [blk_T6.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hwW_gp]; decide)
      set b6 := blk_T6.res.toState wW
      have hb6_pc : b6.pc = pcOf OFF_XMSS_CLIMB := by simp [b6, blk_T6.res, E.eval, pcOf, OFF_XMSS_CLIMB]
      have hb6_gp : b6.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b6, blk_T6.res, RegFile.get, E.eval, hwW_gp]
      have hb6_s0 : b6.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by simp [b6, blk_T6.res, RegFile.get, E.eval, hwW_s0]
      have hb6_s1 : b6.getReg s1 = BitVec.ofNat 64 l.val := by simp [b6, blk_T6.res, RegFile.get, E.eval, hwW_s1]
      have hb6_s2 : b6.getReg s2 = sigBase + 323#64 := by simp [b6, blk_T6.res, RegFile.get, E.eval, hwW_s2]
      have hb6_s3 : b6.getReg s3 = BitVec.ofNat 64 hp := by simp [b6, blk_T6.res, RegFile.get, E.eval, hwW_s3]
      have hb6_a0 : b6.getReg a0 = BitVec.ofNat 64 hp := by simp [b6, blk_T6.res, RegFile.get, E.eval, hwW_s3]
      have hb6_a1 : b6.getReg a1 = addrHdrW0 TAG_XMSS_NODE (layerByte l) (addr48 (layerTreeIdx pos l)) := by
        simp only [b6, blk_T6.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hwW_s8]
        exact htHdrBase_or_tag TAG_XMSS_NODE l htree_lt
      have hb6_a2 : b6.getReg a2 = BitVec.ofNat 64 (layerLeafIdx pos l) := by simp [b6, blk_T6.res, RegFile.get, E.eval, hwW_s4]
      have hb6_a3 : b6.getReg a3 = sigBase + 323#64 := by simp [b6, blk_T6.res, RegFile.get, E.eval, hwW_s2]
      have hb6_ra : b6.getReg ra = pcOf 433 := by simp [b6, blk_T6.res, RegFile.get, E.eval, pcOf]
      have hb6_cur : Words16At b6 (BitVec.ofNat 64 ADDR_CUR_NODE) (trunc128 ansW) := by
        have ht0 : (trunc128 ansW).extractLsb' 0 64 = ansW.extractLsb' 0 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [trunc128, hi]
        have ht1 : (trunc128 ansW).extractLsb' 64 64 = ansW.extractLsb' 64 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [trunc128, hi]
        constructor
        · rw [ht0]; simp only [b6, blk_T6.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hwW_gp]
          rw [if_neg (by decide), if_pos (by decide)]
          simpa [show BitVec.ofNat 64 SCRATCH_BASE + 384#64 = BitVec.ofNat 64 ADDR_HASH_OUT by decide] using hwW_out.1
        · rw [ht1]; simp only [b6, blk_T6.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hwW_gp]
          rw [if_pos (by decide)]
          simpa [show BitVec.ofNat 64 SCRATCH_BASE + 392#64 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 by decide] using hwW_out.2.1
      have hb6_mem_lt : ∀ wa : Word, wa.toNat < ADDR_HASH_IN → b6.getMem wa = s369.getMem wa := fun wa hlt => by
        rw [getMem_toState_frame_lt (by
          simp only [blk_T6.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl) <;>
            (simp only [Addr.eval, E.eval, hwW_gp]; intro heq; subst heq; revert hlt; decide))]
        exact hwW_mem_lt wa hlt
      have hb6_lay : BytesAt b6 sigBase (encodeLayerSig lsig) := fun i hi => by
        have hlt : (sigBase + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_eq_of_getMem_lt (s1 := b6) (s2 := s369) hlt (fun wa _ hw => hb6_mem_lt wa hw)]; exact hlay1 i hi
      refine ExecMatches.of_steps (by omega : 9 ≤ fuel1 - 324 - 5) hT6 ?_
      refine exec_procXmssClimb codeAt_verify_xmssClimb l (layerTreeIdx pos l) hp (layerLeafIdx pos l)
        (trunc128 ansW) lsig.xmssAuth (sigBase + 323#64) (by omega) hleaf_lt
        (by rw [BitVec.toNat_add, show (323#64 : Word).toNat = 323 by decide, Nat.mod_eq_of_lt (by omega)]; omega)
        (fuel1 - 324 - 5 - 9) (5 + maxRestCyc) b6 (by omega)
        hb6_pc hb6_gp hb6_a0 hb6_a1 hb6_a2 hb6_a3 hb6_cur
        (fun j => bytesAt_layer_xmssAuth hb6_lay j) (by rw [hb6_ra]; decide) _ ?_
      intro cX nextRoot fuel2 hf2 hpostX
      have hcX_pc : cX.pc = pcOf 433 := by rw [hpostX.1, hb6_ra]
      have hcX_keep := hpostX.2.1
      have hcX_gp : cX.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hcX_keep gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_gp]
      have hcX_s0 : cX.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by rw [hcX_keep s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s0]
      have hcX_s1 : cX.getReg s1 = BitVec.ofNat 64 l.val := by rw [hcX_keep s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s1]
      have hcX_s2 : cX.getReg s2 = sigBase + 323#64 := by rw [hcX_keep s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s2]
      have hcX_s3 : cX.getReg s3 = BitVec.ofNat 64 hp := by rw [hcX_keep s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s3]
      -- 9. blk_T7 (393..396, 4 insns) + 397: bltu s1 t0 (back13 437 348)
      have hT7 : Steps verifyImage cX 4 4 (blk_T7.res.toState cX) :=
        symRun_sound blk_T7 (codeAt_of_stage hst (off := 86) (len := 4) (by decide)) cX hcX_pc
          (by simp [blk_T7.res, Result.obligs, Oblig.all])
      set b7 := blk_T7.res.toState cX
      have hb7_pc : b7.pc = pcOf 437 := by simp [b7, blk_T7.res, E.eval, pcOf]
      have hb7_gp : b7.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b7, blk_T7.res, RegFile.get, E.eval, hcX_gp]
      have hb7_s0 : b7.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by simp [b7, blk_T7.res, RegFile.get, E.eval, hcX_s0]
      have hb7_s1 : b7.getReg s1 = BitVec.ofNat 64 (l.val + 1) := by
        simp only [b7, blk_T7.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hcX_s1]; rw [← BitVec.ofNat_add]
      have hb7_s2 : b7.getReg s2 = sigBase + BitVec.ofNat 64 (layerSigBytes hp) := by
        simp only [b7, blk_T7.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hcX_s2, hcX_s3]
        exact add_323_shl4_eq_layerSigBytes sigBase hp hhp_le9
      have hb7_t0 : b7.getReg t0 = 5#64 := by simp [b7, blk_T7.res, RegFile.get, E.eval]
      have hb7_mem : ∀ wa, b7.getMem wa = cX.getMem wa := fun _ => rfl
      have st397 : Steps verifyImage b7 1 1 (b7.setPC (if l.val < 4 then pcOf 348 else pcOf IDX_PK)) := by
        by_cases hl4 : l.val < 4
        · simp only [hl4, ite_true]
          exact (step_bltu_taken (fetch_stage_at hst (off := 90) (by rfl) (decode_bltu _ _ _ (by decide)) hb7_pc)
            (by rw [hb7_s1, hb7_t0, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true (by omega))).of_state_eq
            (by rw [hb7_pc, show pcOf 437 + signExtend13 (back13 437 348) = pcOf 348 by decide])
        · simp only [hl4, ite_false]
          have hl4' : l.val = 4 := by have := l.isLt; omega
          exact (step_bltu_not_taken (fetch_stage_at hst (off := 90) (by rfl) (decode_bltu _ _ _ (by decide)) hb7_pc)
            (by rw [hb7_s1, hb7_t0, hl4']; decide)).of_state_eq
            (by rw [hb7_pc, show pcOf 437 + 4#64 = pcOf IDX_PK by decide])
      have htail5 : Steps verifyImage cX 5 5 (b7.setPC (if l.val < 4 then pcOf 348 else pcOf IDX_PK)) :=
        Steps.of_eq (Steps.trans hT7 st397) (by omega) (by omega)
      have hf2_le : fuel - 15000 ≤ fuel2 - 5 := by
        rw [hrem20, hWVC] at hf1
        simp only [Nat.sub_sub] at hf1 hf2
        exact fuel_sub_le (fuel_sub_le_trans1 hf1 hf2 (Nat.le_refl _)) (htLayer_fuel_arith hcHp hkU hhp_le9)
      have hf2_ge5 : 5 ≤ fuel2 := by
        have h2 : fuel1 - (324 + 5 + 9 + (9 + 125 * hp)) ≤ fuel2 := by simpa only [Nat.sub_sub] using hf2
        omega
      refine ExecMatches.of_steps hf2_ge5 htail5
        (hcont nextRoot _ (fuel2 - 5) hf2_le rfl
          (by rw [getReg_setPC, hb7_gp]) (by rw [getReg_setPC, hb7_s0])
          (by rw [getReg_setPC, hb7_s1]) (by rw [getReg_setPC, hb7_s2])
          ⟨by rw [getMem_setPC, hb7_mem]; exact hpostX.2.2.1.1,
           by rw [getMem_setPC, hb7_mem]; exact hpostX.2.2.1.2⟩
          (inputMem_of_mem_lt hin1 (fun wa hwa hlt => by
            rw [getMem_setPC, hb7_mem, hpostX.2.2.2 wa hwa (by omega) (Or.inl hlt), hb6_mem_lt wa hlt])))

private theorem layerPos_zero (pos : BitVec 44) :
    pos.zeroExtend 64 = BitVec.ofNat 64 (layerPos pos (0 : Fin 5)) := by
  apply BitVec.eq_of_toNat_eq
  have hpos := pos.isLt
  simp only [layerPos, layerPosShift, Nat.pow_zero, Nat.div_one,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : pos.toNat < 2 ^ 64)]

private theorem layerTreeIdx_0 (pos : BitVec 44) : layerTreeIdx pos (0 : Fin 5) = layerPos pos (1 : Fin 5) := by
  simp only [layerTreeIdx, layerPos, layerPosShift, layerHeight, Nat.div_div_eq_div_mul]; rfl
private theorem layerTreeIdx_1 (pos : BitVec 44) : layerTreeIdx pos (1 : Fin 5) = layerPos pos (2 : Fin 5) := by
  simp only [layerTreeIdx, layerPos, layerPosShift, layerHeight, Nat.div_div_eq_div_mul]; rfl
private theorem layerTreeIdx_2 (pos : BitVec 44) : layerTreeIdx pos (2 : Fin 5) = layerPos pos (3 : Fin 5) := by
  simp only [layerTreeIdx, layerPos, layerPosShift, layerHeight, Nat.div_div_eq_div_mul]; rfl
private theorem layerTreeIdx_3 (pos : BitVec 44) : layerTreeIdx pos (3 : Fin 5) = layerPos pos (4 : Fin 5) := by
  simp only [layerTreeIdx, layerPos, layerPosShift, layerHeight, Nat.div_div_eq_div_mul]; rfl

private theorem ht_fuel_5 {f f1 f2 f3 f4 f5 : Nat}
    (h1 : f - 1 - 15000 ≤ f1) (h2 : f1 - 15000 ≤ f2) (h3 : f2 - 15000 ≤ f3)
    (h4 : f3 - 15000 ≤ f4) (h5 : f4 - 15000 ≤ f5) :
    f - 75001 ≤ f5 := by
  have h1' : f - 15001 ≤ f1 := by rw [Nat.sub_sub] at h1; exact h1
  have h12 : f - 30001 ≤ f2 := by
    have := Nat.le_trans (Nat.sub_le_sub_right h1' 15000) h2
    rwa [Nat.sub_sub] at this
  have h13 : f - 45001 ≤ f3 := by
    have := Nat.le_trans (Nat.sub_le_sub_right h12 15000) h3
    rwa [Nat.sub_sub] at this
  have h14 : f - 60001 ≤ f4 := by
    have := Nat.le_trans (Nat.sub_le_sub_right h13 15000) h4
    rwa [Nat.sub_sub] at this
  have h15 := Nat.le_trans (Nat.sub_le_sub_right h14 15000) h5
  rwa [Nat.sub_sub] at h15

/-- Stage 3 (`stageHt`, `idx 347..437`, `≤ 475,001` cycles): 5-layer hypertree `(9,9,9,9,8)`. -/
theorem exec_stageHt {fuel maxRestCyc : Nat} {s : MachineState}
    {msg : Message} {pk : PublicKey} {p : ParsedSig} {pos : BitVec 44} {forsRoot : Bytes 16}
    (hfuel : 75001 ≤ fuel)
    (hpc : s.pc = pcOf IDX_HT)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs0 : s.getReg s0 = pos.zeroExtend 64)
    (hs2 : s.getReg s2 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0))
    (hcur : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) forsRoot)
    (hin : InputMem s msg pk (encodeSig p))
    (cont : PublicKey → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (candPk : PublicKey) (s' : MachineState) (fuel' : Nat),
      fuel - 75001 ≤ fuel' →
      s'.pc = pcOf IDX_PK →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) candPk →
      InputMem s' msg pk (encodeSig p) →
      ExecMatches verifyImage fuel' s' (cont candPk) maxRestCyc) :
    ExecMatches verifyImage fuel s
      (htVerify pos forsRoot p.ht >>= fun (pkOpt, htComp) =>
        match pkOpt with
        | none => pure (.failure, htComp)
        | some candPk => (fun x => (x.1, htComp + x.2)) <$> cont candPk)
      (475001 + maxRestCyc) := by
  have hst := codeAt_verify_stageHt
  have hT0 : Steps verifyImage s 1 1 (blk_T0.res.toState s) :=
    symRun_sound blk_T0 (codeAt_of_stage hst (off := 0) (len := 1) (by decide)) s hpc
      (by simp [blk_T0.res, Result.obligs, Oblig.all])
  set b0 := blk_T0.res.toState s
  have hb0_pc : b0.pc = pcOf 348 := by simp [b0, blk_T0.res, E.eval, pcOf]
  have hb0_gp : b0.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b0, blk_T0.res, RegFile.get, E.eval, hgp]
  have hb0_s0 : b0.getReg s0 = BitVec.ofNat 64 (layerPos pos (0 : Fin 5)) := by
    simp [b0, blk_T0.res, RegFile.get, E.eval, hs0, layerPos_zero]
  have hb0_s1 : b0.getReg s1 = 0#64 := by simp [b0, blk_T0.res, RegFile.get, E.eval]
  have hb0_s2 : b0.getReg s2 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) := by
    simp [b0, blk_T0.res, RegFile.get, E.eval, hs2]
  have hb0_mem : ∀ wa, b0.getMem wa = s.getMem wa := fun _ => rfl
  have hb0_in : InputMem b0 msg pk (encodeSig p) := inputMem_of_mem_lt hin (fun wa _ _ => hb0_mem wa)
  have hht_eq :
      (htVerify pos forsRoot p.ht >>= fun (pkOpt, htComp) =>
        match pkOpt with
        | none => pure (.failure, htComp)
        | some candPk => (fun x => (x.1, htComp + x.2)) <$> cont candPk) =
      (htLayerVerify 0 9 (layerTreeIdx pos 0) (layerLeafIdx pos 0) forsRoot p.ht.l0 >>= fun (r0, c0) =>
        match r0 with
        | none => pure (.failure, c0)
        | some root0 => (fun x => (x.1, c0 + x.2)) <$>
          (htLayerVerify 1 9 (layerTreeIdx pos 1) (layerLeafIdx pos 1) root0 p.ht.l1 >>= fun (r1, c1) =>
            match r1 with
            | none => pure (.failure, c1)
            | some root1 => (fun x => (x.1, c1 + x.2)) <$>
              (htLayerVerify 2 9 (layerTreeIdx pos 2) (layerLeafIdx pos 2) root1 p.ht.l2 >>= fun (r2, c2) =>
                match r2 with
                | none => pure (.failure, c2)
                | some root2 => (fun x => (x.1, c2 + x.2)) <$>
                  (htLayerVerify 3 9 (layerTreeIdx pos 3) (layerLeafIdx pos 3) root2 p.ht.l3 >>= fun (r3, c3) =>
                    match r3 with
                    | none => pure (.failure, c3)
                    | some root3 => (fun x => (x.1, c3 + x.2)) <$>
                      (htLayerVerify 4 8 (layerTreeIdx pos 4) (layerLeafIdx pos 4) root3 p.ht.l4 >>= fun (r4, c4) =>
                        match r4 with
                        | none => pure (.failure, c4)
                        | some candPk => (fun x => (x.1, c4 + x.2)) <$> cont candPk))))) := by
    unfold htVerify
    simp only [bind_assoc]
    refine bind_congr fun ⟨r0, c0⟩ => ?_
    cases r0 with
    | none => simp
    | some root0 =>
        simp only [bind_assoc, map_bind]
        refine bind_congr fun ⟨r1, c1⟩ => ?_
        cases r1 with
        | none => simp
        | some root1 =>
            simp only [bind_assoc, map_bind, Functor.map_map]
            refine bind_congr fun ⟨r2, c2⟩ => ?_
            cases r2 with
            | none => simp [Nat.add_assoc]
            | some root2 =>
                simp only [bind_assoc, map_bind, Functor.map_map]
                refine bind_congr fun ⟨r3, c3⟩ => ?_
                cases r3 with
                | none => simp [Nat.add_assoc]
                | some root3 =>
                    simp only [bind_assoc, map_bind, Functor.map_map]
                    refine bind_congr fun ⟨r4, c4⟩ => ?_
                    cases r4 with
                    | none => simp [Nat.add_assoc]
                    | some candPk =>
                        simp only [pure_bind, Functor.map_map]
                        congr 1; funext x; ext <;> [rfl; omega]
  refine ((ExecMatches.of_steps (by omega : 1 ≤ fuel) hT0
    (maxCyc := 95000 + (95000 + (95000 + (95000 + (95000 + maxRestCyc))))) ?_).of_spec_eq hht_eq.symm).mono_cycles (by omega)
  -- Layer 0 (hp = 9)
  refine exec_htLayer pos (0 : Fin 5) 9 rfl forsRoot p.ht.l0 (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0))
    (by decide) (fuel - 1) (95000 + (95000 + (95000 + (95000 + maxRestCyc)))) b0 (by omega)
    hb0_pc hb0_gp hb0_s0 hb0_s1 hb0_s2 ⟨by rw [hb0_mem]; exact hcur.1, by rw [hb0_mem]; exact hcur.2⟩
    (bytesAt_sig_htLayers hb0_in.2.2).1 hb0_in _ ?_
  intro r0 s1 f1 hf1 hpc1 hgp1 hs0_1 hs1_1 hs2_1 hcur1 hin1
  -- Layer 1 (hp = 9)
  refine exec_htLayer pos (1 : Fin 5) 9 rfl r0 p.ht.l1 (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L1))
    (by decide) f1 (95000 + (95000 + (95000 + maxRestCyc))) s1 (by omega)
    (by simpa using hpc1) hgp1 (by rw [hs0_1, layerTreeIdx_0]) hs1_1
    (by rw [hs2_1]; decide) hcur1 (bytesAt_sig_htLayers hin1.2.2).2.1 hin1 _ ?_
  intro r1 s2 f2 hf2 hpc2 hgp2 hs0_2 hs1_2 hs2_2 hcur2 hin2
  -- Layer 2 (hp = 9)
  refine exec_htLayer pos (2 : Fin 5) 9 rfl r1 p.ht.l2 (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L2))
    (by decide) f2 (95000 + (95000 + maxRestCyc)) s2 (by omega)
    (by simpa using hpc2) hgp2 (by rw [hs0_2, layerTreeIdx_1]) hs1_2
    (by rw [hs2_2]; decide) hcur2 (bytesAt_sig_htLayers hin2.2.2).2.2.1 hin2 _ ?_
  intro r2 s3 f3 hf3 hpc3 hgp3 hs0_3 hs1_3 hs2_3 hcur3 hin3
  -- Layer 3 (hp = 9)
  refine exec_htLayer pos (3 : Fin 5) 9 rfl r2 p.ht.l3 (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L3))
    (by decide) f3 (95000 + maxRestCyc) s3 (by omega)
    (by simpa using hpc3) hgp3 (by rw [hs0_3, layerTreeIdx_2]) hs1_3
    (by rw [hs2_3]; decide) hcur3 (bytesAt_sig_htLayers hin3.2.2).2.2.2.1 hin3 _ ?_
  intro r3 s4 f4 hf4 hpc4 hgp4 hs0_4 hs1_4 hs2_4 hcur4 hin4
  -- Layer 4 (hp = 8)
  refine exec_htLayer pos (4 : Fin 5) 8 rfl r3 p.ht.l4 (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L4))
    (by decide) f4 maxRestCyc s4 (by omega)
    (by simpa using hpc4) hgp4 (by rw [hs0_4, layerTreeIdx_3]) hs1_4
    (by rw [hs2_4]; decide) hcur4 (bytesAt_sig_htLayers hin4.2.2).2.2.2.2 hin4 _ ?_
  intro candPk s5 f5 hf5 hpc5 hgp5 _ _ _ hcur5 hin5
  exact hcont candPk s5 f5 (ht_fuel_5 hf1 hf2 hf3 hf4 hf5) (by simpa using hpc5) hgp5 hcur5 hin5

/-! ### 7. Full `verifyImage` refinement and universal cycle ceiling -/

/-- Tight universal cycle ceiling proved for `verifyImage` (`522,362 ≤ 797,400 = VERIFY_MAX_CYCLES`). -/
def VERIFY_CYCLE_CEIL : Nat := 522362

theorem verify_cycle_ceil_le : VERIFY_CYCLE_CEIL ≤ VERIFY_MAX_CYCLES := by decide

theorem verify_cycle_ceil_lt_limit : VERIFY_CYCLE_CEIL < CYCLE_LIMIT := by decide

/-- Exit+compression projection of `verifyTrace`, matching `ExecMatches` directly. -/
def verifyExitTrace (msg : Message) (pk : PublicKey) (sig : Bytes SIG_BYTES) :
    OracleComp HashSpec (Exit × Nat) := do
  let p := decodeSig sig
  let d ← hashHmsg p.powCtr msg p.r
  if !powGood d then
    pure (.failure, 1)
  else do
    let (forsRootOpt, forsComp) ← forsVerify (hmsgPos d) (hmsgForsIdx d) p.fors
    match forsRootOpt with
    | none => pure (.failure, 1 + forsComp)
    | some forsRoot => do
        let (htPkOpt, htComp) ← htVerify (hmsgPos d) forsRoot p.ht
        match htPkOpt with
        | none => pure (.failure, 1 + forsComp + htComp)
        | some candPk =>
            pure (if candPk == pk then .success else .failure, 1 + forsComp + htComp)

theorem verifyTrace_of_exitTrace (msg : Message) (pk : PublicKey) (sig : Bytes SIG_BYTES) :
    (fun r : Exit × Nat => (⟨if r.1 = .success then some () else none, r.2⟩ : TraceResult Unit)) <$>
      verifyExitTrace msg pk sig = verifyTrace msg pk sig := by
  unfold verifyExitTrace verifyTrace
  simp only [map_bind]
  refine bind_congr fun d => ?_
  cases powGood d with
  | false => simp
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, map_bind]
      refine bind_congr fun ⟨forsRootOpt, forsComp⟩ => ?_
      cases forsRootOpt with
      | none => simp
      | some forsRoot =>
          simp only [map_bind]
          refine bind_congr fun ⟨htPkOpt, htComp⟩ => ?_
          cases htPkOpt with
          | none => simp
          | some candPk =>
              cases candPk == pk <;> simp

/-- End-to-end execution refinement for `verifyImage` from any properly loaded initial state. -/
theorem exec_verifyImage {msg : Message} {pk : PublicKey} {sig : Bytes SIG_BYTES}
    {s0 : MachineState} (hpc0 : s0.pc = pcOf 0) (hin0 : InputMem s0 msg pk sig) :
    ExecMatches verifyImage CYCLE_LIMIT s0 (verifyExitTrace msg pk sig) VERIFY_CYCLE_CEIL := by
  set p := decodeSig sig
  have hinP : InputMem s0 msg pk (encodeSig p) := by rwa [encodeSig_decodeSig]
  have hEnt : Steps verifyImage s0 1 1 (blk_entry.res.toState s0) :=
    symRun_sound blk_entry codeAt_verify_entry s0 hpc0
      (by simp [blk_entry.res, Result.obligs, Oblig.all])
  set s1 := blk_entry.res.toState s0
  have hs1_pc : s1.pc = pcOf IDX_HMSG := by simp [s1, blk_entry.res, E.eval, pcOf, IDX_HMSG]
  have hs1_in : InputMem s1 msg pk (encodeSig p) :=
    inputMem_of_mem_lt hinP (fun _ _ _ => rfl)
  have hspec_eq :
      verifyExitTrace msg pk sig =
      (hashHmsg p.powCtr msg p.r >>= fun d =>
        if !powGood d then pure (.failure, 1)
        else (fun r => (r.1, 1 + r.2)) <$>
          (forsVerify (hmsgPos d) (hmsgForsIdx d) p.fors >>= fun (forsRootOpt, forsComp) =>
            match forsRootOpt with
            | none => pure (.failure, forsComp)
            | some forsRoot => (fun r => (r.1, forsComp + r.2)) <$>
              (htVerify (hmsgPos d) forsRoot p.ht >>= fun (pkOpt, htComp) =>
                match pkOpt with
                | none => pure (.failure, htComp)
                | some candPk =>
                    (fun r => (r.1, htComp + r.2)) <$>
                      pure (if candPk == pk then .success else .failure, 0)))) := by
    unfold verifyExitTrace
    refine bind_congr fun d => ?_
    cases powGood d with
    | false => simp
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, map_bind, Functor.map_map]
        refine bind_congr fun ⟨forsRootOpt, forsComp⟩ => ?_
        cases forsRootOpt with
        | none => simp
        | some forsRoot =>
            simp only [map_bind, Functor.map_map]
            refine bind_congr fun ⟨pkOpt, htComp⟩ => ?_
            cases pkOpt with
            | none => simp [Nat.add_assoc]
            | some candPk => simp [Nat.add_assoc]
  have hCL : CYCLE_LIMIT = 2 ^ 36 := rfl
  refine ((ExecMatches.of_steps (by rw [hCL]; omega : 1 ≤ CYCLE_LIMIT) hEnt
    (maxCyc := 1350 + (46000 + (475001 + 10))) ?_).of_spec_eq hspec_eq.symm).mono_cycles (by decide)
  refine exec_stageHmsg (by rw [hCL]; omega) hs1_pc hs1_in (decodeSig_inRange sig) _ ?_
  intro d s2 f2 hpow hf2 hpc2 hgp2 hs0_2 hidxs2 hin2
  have hgood2 : porsIdxGood (hmsgForsIdx d) = true := ((Bool.and_eq_true ..).mp hpow).2
  refine exec_stageFors hgood2 (by rw [hCL] at hf2; omega) hpc2 hgp2 hs0_2 hidxs2 hin2 _ ?_
  intro forsRoot s3 f3 hf3 hpc3 hgp3 hs0_3 hs2_3 hcur3 hin3
  refine exec_stageHt (by rw [hCL] at hf2; omega) hpc3 hgp3 hs0_3 hs2_3 hcur3 hin3 _ ?_
  intro candPk s4 f4 hf4 hpc4 hgp4 hcur4 hin4
  exact exec_stagePkCheck (by rw [hCL] at hf2; omega) hpc4 hgp4 hcur4 hin4.2.1

/-- Machine-to-spec refinement `RefinesVerify` for any submission mounting `verifyImage` under
`W2_SIZES` and `W2_LAYOUT`. -/
theorem refinesVerify_of_verifyImage (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    RefinesVerify submission hs := by
  intro msg pk sig
  have ⟨hpc0, hin0⟩ := initialState_verify_ok submission hs hl hi msg pk sig
  have hex := exec_verifyImage hpc0 hin0
  have hrun :
      projectRun <$> submission.run .verify
        (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig) =
      (fun r : Exit × Nat => (⟨if r.1 = .success then some () else none, r.2⟩ : TraceResult Unit)) <$>
        ((fun e => (e.exit, e.compressions)) <$>
          Riscv.execute verifyImage CYCLE_LIMIT
            (initialState submission .verify
              (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig))) := by
    unfold Submission.run
    rw [hi, map_bind, Functor.map_map]
    have hcomp :
        (fun e : Riscv.Execution =>
          (⟨if e.exit = .success then some () else none, e.compressions⟩ : TraceResult Unit)) <$>
          Riscv.execute verifyImage CYCLE_LIMIT
            (initialState submission .verify
              (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig)) =
        Riscv.execute verifyImage CYCLE_LIMIT
            (initialState submission .verify
              (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig)) >>=
          fun e => pure ⟨if e.exit = .success then some () else none, e.compressions⟩ := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [hcomp]
    refine bind_congr fun e => ?_
    simp only [projectRun, readOutput, map_pure]; rfl
  rw [hrun, hex.1]
  exact verifyTrace_of_exitTrace msg pk sig

/-- Universal cycle bound `≤ VERIFY_CYCLE_CEIL` (`508,712`) for any submission mounting
`verifyImage` under `W2_SIZES` and `W2_LAYOUT`. -/
theorem verifyCycles_of_verifyImage (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    submission.VerificationCycles VERIFY_CYCLE_CEIL := by
  intro H ⟨msg, pk, sig⟩
  let sig' : Bytes Spec.W2_SIZES.signature :=
    cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs) sig
  have hcast : cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig' = sig := by
    dsimp [sig']; rw [cast_cast, cast_eq]
  have ⟨hpc0, hin0⟩ := initialState_verify_ok submission hs hl hi msg pk sig'
  have hex := exec_verifyImage hpc0 hin0
  have hcyc :
      (evalWithAnswerFn H (submission.run .verify (msg, pk, sig))).cycles =
      (evalWithAnswerFn H (Riscv.execute verifyImage CYCLE_LIMIT
        (initialState submission .verify
          (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig')))).cycles := by
    rw [hcast]
    simp only [Submission.run, hi, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [hcyc]
  exact hex.2 H

end ShrincsGolfCandidate.W2.Ref
