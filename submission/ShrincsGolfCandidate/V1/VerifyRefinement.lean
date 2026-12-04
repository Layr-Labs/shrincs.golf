import ShrincsGolfCandidate.V1.Images
import ShrincsGolfCandidate.V1.VerifyClimb

namespace ShrincsGolfCandidate.V1.VerifyRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec VerifyClimb

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block messageRequest := pathRun {} image 0 24 0x1000 SymState.init

theorem messageRequest_steps (s : MachineState) (pc : s.pc = 0x1000) :
    Steps image s 23 23 (messageRequest.res.toState s) :=
  path_steps messageRequest trivial (pc ▸ SymState.init_toState s)

theorem messageRequest_arguments (s : MachineState) :
    let t := messageRequest.res.toState s
    t.getReg .x5 = 0 ∧ t.getReg .x10 = 0x2000 ∧
      t.getReg .x11 = 64 ∧ t.getReg .x12 = 0x2220 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem messageRequest_words (s : MachineState) :
    let t := messageRequest.res.toState s
    t.getMem 0x2000 = 3 ∧ t.getMem 0x2008 = 0 ∧
    t.getMem 0x2010 = s.getMem 0x80 ∧ t.getMem 0x2018 = s.getMem 0x88 ∧
    t.getMem 0x2020 = s.getMem 0x30 ∧ t.getMem 0x2028 = s.getMem 0x38 ∧
    t.getMem 0x2030 = s.getMem 0x40 ∧ t.getMem 0x2038 = s.getMem 0x48 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

shrincs_block powCheck := symRunAux {} (Images.verifyCode.drop 24) 0x1060 2 hashBases
shrincs_block messageAnswer := pathRun {} image 0x1084 12 0x1068 hashBases

private theorem powCheck_steps (s : MachineState) (pc : s.pc = 0x1060)
    (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200) :
    Steps image s 2 2 (powCheck.res.toState s) := by
  have code : CodeAt image 0x1060 (Images.verifyCode.drop 24) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
  have run := (symRunAux_sound {} image s _ _ _ _ _ powCheck code
    ((Oblig.all_iff s _).mp (show powCheck.res.obligs s from trivial))).1
  rw [hashBases_entry s 0x1060 pc src dst] at run
  exact run

private theorem powField_lhu_eq (d : BitVec 256) :
    (LoadKind.fromWord .hu (d.extractLsb' 192 64) 0 == 0#64) = decide (Spec.powField d = 0#16) := by
  have h1 : LoadKind.fromWord .hu (d.extractLsb' 192 64) 0 = (Spec.powField d).zeroExtend 64 := by
    change (extractHalfword (d.extractLsb' 192 64) 0).zeroExtend 64 = _
    apply congrArg (fun v : BitVec 16 => v.zeroExtend 64)
    apply BitVec.eq_of_toNat_eq
    simp [extractHalfword, Spec.powField, BitVec.truncate, BitVec.extractLsb'_toNat,
      BitVec.toNat_setWidth, Nat.mod_mod_of_dvd]
  rw [h1]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth]

theorem messageAnswer_tree (s : MachineState) :
    (messageAnswer.res.toState s).getReg .x18 =
      BitVec.ofNat 64 ((s.getMem 0x2220).extractLsb' 0 40).toNat := by
  change s.getMem 0x2220 <<< 24 >>> 24 = _
  generalize s.getMem 0x2220 = word
  have extend (x : BitVec 40) : BitVec.ofNat 64 x.toNat = x.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [extend]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.add_sub_cancel_left, Nat.zero_add]
  by_cases low : j < 40
  · have fit : 24 + j < 64 := by omega
    have above : ¬ 24 + j < 24 := by omega
    simp [fit, above, hj, low]
  · have outside : ¬ 24 + j < 64 := by omega
    simp [outside, low]

/-- Memory alignment for the sixteen-bit digest slices is resolved by
    specializing the nine possible FORS indices of the outer loop. -/
private def forsEntry (k : Nat) : SymState :=
  pin (pin hashBases .x19 (BitVec.ofNat 64 k)) .x20 (BitVec.ofNat 64 (0x90 + 272 * k))

shrincs_block forsLeaf0 := pathRun {} image 0 32 0x1084 (forsEntry 0)
shrincs_block forsLeaf1 := pathRun {} image 0 32 0x1084 (forsEntry 1)
shrincs_block forsLeaf2 := pathRun {} image 0 32 0x1084 (forsEntry 2)
shrincs_block forsLeaf3 := pathRun {} image 0 32 0x1084 (forsEntry 3)
shrincs_block forsLeaf4 := pathRun {} image 0 32 0x1084 (forsEntry 4)
shrincs_block forsLeaf5 := pathRun {} image 0 32 0x1084 (forsEntry 5)
shrincs_block forsLeaf6 := pathRun {} image 0 32 0x1084 (forsEntry 6)
shrincs_block forsLeaf7 := pathRun {} image 0 32 0x1084 (forsEntry 7)


private abbrev loaded (msg : Message) (pk : PublicKey) (sig : Bytes 4602) : MachineState :=
  initialState Images.submission .verify (msg, pk, sig)

private def withMessage (msg : Message) : MachineState :=
  initialMachine.writeBytesAsWords 0x30 (bytes msg)

private def withPublicKey (msg : Message) (pk : PublicKey) : MachineState :=
  (withMessage msg).writeBytesAsWords 0x20 (bytes pk)

theorem loaded_pc (msg : Message) (pk : PublicKey) (sig : Bytes 4602) :
    (loaded msg pk sig).pc = 0x1000 :=
  initialState_pc Images.submission .verify (msg, pk, sig)

private theorem loaded_memory (msg : Message) (pk : PublicKey) (sig : Bytes 4602) (addr : Word) :
    (loaded msg pk sig).getMem addr =
      ((withPublicKey msg pk).writeBytesAsWords 0x80 (bytes sig)).getMem addr := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change (MachineState.writeBytesAsWords
    (MachineState.writeBytesAsWords
      ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes msg))
      _ (bytes pk)) _ (bytes sig)).getMem addr = _
  rw [MachineState.writeBytesAsWords_nil]
  rfl

theorem signature_word (msg : Message) (pk : PublicKey) (sig : Bytes 4602) (off : Nat)
    (align : off % 8 = 0) (inside : off < 4602) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 (0x80 + off)) = sig.extractLsb' (8 * off) 64 := by
  rw [loaded_memory]
  exact written_value 4602 sig 0x80 off _ (by decide) align inside

theorem message_word (msg : Message) (pk : PublicKey) (sig : Bytes 4602) (i : Fin 4) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 (0x30 + 8 * i.val)) =
      msg.extractLsb' (64 * i.val) 64 := by
  have hi := i.isLt
  have hsig : 0x80 + 8 * (bytes sig).length < 2 ^ 64 := by
    rw [bytes_length]
    decide
  have hpk : 0x20 + 8 * (bytes pk).length < 2 ^ 64 := by
    rw [bytes_length]
    decide
  rw [loaded_memory]
  refine (written_frame _ _ 0x80 (0x30 + 8 * i.val) hsig (by omega) (Or.inl (by omega))).trans ?_
  refine (written_frame _ _ 0x20 (0x30 + 8 * i.val) hpk (by omega)
    (Or.inr (by rw [bytes_length]; omega))).trans ?_
  rw [show 64 * i.val = 8 * (8 * i.val) by omega]
  exact written_value 32 msg 0x30 (8 * i.val) initialMachine (by decide) (by omega) (by omega)

theorem publicKey_word (msg : Message) (pk : PublicKey) (sig : Bytes 4602) (i : Fin 2) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 (0x20 + 8 * i.val)) =
      pk.extractLsb' (64 * i.val) 64 := by
  have hi := i.isLt
  have hsig : 0x80 + 8 * (bytes sig).length < 2 ^ 64 := by
    rw [bytes_length]
    decide
  rw [loaded_memory]
  refine (written_frame _ _ 0x80 (0x20 + 8 * i.val) hsig (by omega) (Or.inl (by omega))).trans ?_
  rw [show 64 * i.val = 8 * (8 * i.val) by omega]
  exact written_value 16 pk 0x20 (8 * i.val) (withMessage msg) (by decide) (by omega) (by omega)

theorem messageRequest_query (msg : Message) (pk : PublicKey) (sig : Bytes 4602) :
    hashInput (messageRequest.res.toState (loaded msg pk sig)) =
      reqHMsg (decodeSig sig).rand msg := by
  obtain ⟨_, src, len, _⟩ := messageRequest_arguments (loaded msg pk sig)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := messageRequest_words (loaded msg pk sig)
  rw [hashInput_block1 _ src len, w0, w1, w2, w3, w4, w5, w6, w7]
  have hr0 := signature_word msg pk sig 0 (by decide) (by decide)
  have hr1 := signature_word msg pk sig 8 (by decide) (by decide)
  have hm0 := message_word msg pk sig ⟨0, by decide⟩
  have hm1 := message_word msg pk sig ⟨1, by decide⟩
  have hm2 := message_word msg pk sig ⟨2, by decide⟩
  have hm3 := message_word msg pk sig ⟨3, by decide⟩
  change (loaded msg pk sig).getMem 0x80 = sig.extractLsb' 0 64 at hr0
  change (loaded msg pk sig).getMem 0x88 = sig.extractLsb' 64 64 at hr1
  change (loaded msg pk sig).getMem 0x30 = msg.extractLsb' 0 64 at hm0
  change (loaded msg pk sig).getMem 0x38 = msg.extractLsb' 64 64 at hm1
  change (loaded msg pk sig).getMem 0x40 = msg.extractLsb' 128 64 at hm2
  change (loaded msg pk sig).getMem 0x48 = msg.extractLsb' 192 64 at hm3
  rw [hr0, hr1, hm0, hm1, hm2, hm3]
  rfl

theorem messageRequest_trace (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Bytes 4602) :
    let t := messageRequest.res.toState (loaded msg pk sig)
    let digest := answer 0 (reqHMsg (decodeSig sig).rand msg)
    Trace image answer 0 (loaded msg pk sig) 24 153 1 1 (writeHash t digest) := by
  let s := loaded msg pk sig
  let t := messageRequest.res.toState s
  obtain ⟨service, src, len, dst⟩ := messageRequest_arguments s
  have step := Trace.oneHash (answer := answer) (i := 0)
    (path_ecall messageRequest (s := s) trivial rfl) service
    (hashArguments_digest t src len dst) (messageRequest_query msg pk sig) (by change 0 < 6; decide)
  exact Trace.ordinary (messageRequest_steps s (loaded_pc msg pk sig)) step


/-- When the 16-bit PoW field in `H_MSG` is nonzero, verification branches directly to `reject`. -/
theorem message_pow_reject (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Bytes 4602)
    (hpow : Spec.powField (answer 0 (reqHMsg (decodeSig sig).rand msg)) ≠ 0#16) :
    let s := loaded msg pk sig
    ∃ t, Trace image answer 0 s 26 155 1 1 t ∧ t.pc = 0x14e0 := by
  let s := loaded msg pk sig
  let call := messageRequest.res.toState s
  let digest := answer 0 (reqHMsg (decodeSig sig).rand msg)
  let after := writeHash call digest
  let checked := powCheck.res.toState after
  have prefixTrace := messageRequest_trace answer msg pk sig
  have checkSteps : Steps image after 2 2 checked :=
    powCheck_steps after rfl rfl rfl
  have h2238 : after.getMem 0x2238 = digest.extractLsb' 192 64 := by
    rw [writeHash_words call digest 0x2220 rfl]; rfl
  have hpc : checked.pc = 0x14e0 := by
    change (if LoadKind.fromWord .hu (after.getMem 0x2238) 0 != 0#64 then (0x14e0 : Word) else 0x1068) = _
    rw [h2238]
    simp only [bne, powField_lhu_eq digest, hpow, decide_false, Bool.not_false, ↓reduceIte]
  exact ⟨checked, prefixTrace.trans (Trace.ordinary checkSteps (.empty _ _)), hpc⟩

/-- The state after loading the digest, checking PoW = 0, and setting up the first FORS tree. -/
theorem message_to_fors (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Bytes 4602)
    (hpow : Spec.powField (answer 0 (reqHMsg (decodeSig sig).rand msg)) = 0#16) :
    let s := loaded msg pk sig
    let digest := answer 0 (reqHMsg (decodeSig sig).rand msg)
    ∃ t, Trace image answer 0 s 33 162 1 1 t ∧
      t.pc = 0x1084 ∧ t.getReg .x5 = 0 ∧ t.getReg .x8 = 0x2000 ∧
      t.getReg .x9 = 0x2200 ∧ t.getReg .x18 = (parseDigest digest).1 ∧
      t.getReg .x19 = 0 ∧ t.getReg .x20 = 0x90 ∧ t.getReg .x21 = 0x2260 ∧
      (∀ j : Fin 4, t.getMem (BitVec.ofNat 64 (0x2220 + 8 * j.val)) =
        digest.extractLsb' (64 * j.val) 64) ∧
      (∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a) := by
  let s := loaded msg pk sig
  let call := messageRequest.res.toState s
  let digest := answer 0 (reqHMsg (decodeSig sig).rand msg)
  let after := writeHash call digest
  let checked := powCheck.res.toState after
  let t := messageAnswer.res.toState checked
  have prefixTrace := messageRequest_trace answer msg pk sig
  have checkSteps : Steps image after 2 2 checked :=
    powCheck_steps after rfl rfl rfl
  have h2238 : after.getMem 0x2238 = digest.extractLsb' 192 64 := by
    rw [writeHash_words call digest 0x2220 rfl]; rfl
  have hpc : checked.pc = 0x1068 := by
    change (if LoadKind.fromWord .hu (after.getMem 0x2238) 0 != 0#64 then (0x14e0 : Word) else 0x1068) = _
    rw [h2238]
    simp only [bne, powField_lhu_eq digest, hpow, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have suffixSteps : Steps image checked 7 7 t :=
    path_steps messageAnswer trivial (hashBases_entry checked 0x1068 hpc rfl rfl)
  have digestWords (j : Fin 4) :
      checked.getMem (BitVec.ofNat 64 (0x2220 + 8 * j.val)) =
        digest.extractLsb' (64 * j.val) 64 := by
    change after.getMem (BitVec.ofNat 64 (0x2220 + 8 * j.val)) = _
    rw [writeHash_words call digest 0x2220 rfl]
    fin_cases j <;> rfl
  refine ⟨t, prefixTrace.trans (Trace.ordinary checkSteps (Trace.ordinary suffixSteps (.empty _ _))),
    rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, digestWords, ?_⟩
  · have word0 : checked.getMem 0x2220 = digest.extractLsb' 0 64 := digestWords ⟨0, by decide⟩
    rw [show t.getReg .x18 = _ from messageAnswer_tree checked, word0,
      extract_extract _ _ _ _ _ (by decide)]
    rfl
  · intro a ha
    change after.getMem a = s.getMem a
    have ne (b : Word) (hb : 0x2000 ≤ b.toNat) : a ≠ b := by
      intro h
      rw [h] at ha
      omega
    rw [writeHash_words call digest 0x2220 rfl, if_neg (ne _ (by decide)),
      if_neg (ne _ (by decide)), if_neg (ne _ (by decide)), if_neg (ne _ (by decide))]
    apply Result.toState_getMem_frame
    intro entry hm
    simp only [messageRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h <;> subst entry <;> exact ne _ (by simp [Addr.eval])

private def forsLeafResult (k : Fin 8) : Result :=
  ![forsLeaf0.res, forsLeaf1.res, forsLeaf2.res, forsLeaf3.res, forsLeaf4.res,
    forsLeaf5.res, forsLeaf6.res, forsLeaf7.res] k

private theorem forsLeaf_run (k : Fin 8) :
    pathRun {} image 0 32 0x1084 (forsEntry k.val) = some (forsLeafResult k) := by
  fin_cases k
  · exact forsLeaf0
  · exact forsLeaf1
  · exact forsLeaf2
  · exact forsLeaf3
  · exact forsLeaf4
  · exact forsLeaf5
  · exact forsLeaf6
  · exact forsLeaf7

private theorem forsLeaf_no_obligations (s : MachineState) (k : Fin 8) :
    (forsLeafResult k).obligs s := by
  fin_cases k <;> exact trivial

private def forsIndex (s : MachineState) (k : Fin 8) : BitVec 16 :=
  (s.getMem (BitVec.ofNat 64 (0x2228 + 8 * (k.val / 4)))).extractLsb' (16 * (k.val % 4)) 16

private theorem forsIndex_digest (s : MachineState) (k : Fin 8) (digest : BitVec 256)
    (words : ∀ j : Fin 4, s.getMem (BitVec.ofNat 64 (0x2220 + 8 * j.val)) =
      digest.extractLsb' (64 * j.val) 64) :
    (forsIndex s k).toNat = (parseDigest digest).2 k := by
  have hk := k.isLt
  have word := words ⟨1 + k.val / 4, by omega⟩
  dsimp only at word
  rw [show 0x2220 + 8 * (1 + k.val / 4) = 0x2228 + 8 * (k.val / 4) by omega] at word
  simp only [forsIndex, parseDigest, word]
  rw [extract_extract _ _ _ _ _ (by omega)]
  rw [show 64 * (1 + k.val / 4) + 16 * (k.val % 4) = 64 + 16 * k.val by omega]

private theorem forsLeaf_header (k : Fin 8) (idx : BitVec 16) :
    (20#64 ||| (BitVec.ofNat 64 k.val <<< 8) ||| (idx.zeroExtend 64 <<< 16)) =
      w0ForsLeaf k.val idx.toNat := by
  have hk : k.val < 256 := by have := k.isLt; omega
  have hi : idx.toNat < 65536 := idx.isLt
  have ext : BitVec.ofNat 64 idx.toNat = idx.zeroExtend 64 := by
    simp only [BitVec.ofNat_toNat, BitVec.zeroExtend]
  change BitVec.ofNat 64 20 ||| (BitVec.ofNat 64 k.val <<< 8) ||| (idx.zeroExtend 64 <<< 16) =
    BitVec.ofNat 64 (20 + 256 * (k.val % 256) + 65536 * (idx.toNat % 65536))
  rw [← ext, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hi,
    word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  congr 1
  omega


private theorem forsLeaf_words (s : MachineState) (k : Fin 8) :
    let t := (forsLeafResult k).toState s
    t.getMem 0x2000 = w0ForsLeaf k.val (forsIndex s k).toNat ∧
    t.getMem 0x2008 = s.getReg .x18 ∧
    (t.getMem 0x2010, t.getMem 0x2018) =
      nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val)) ∧
    t.getMem 0x2020 = 0 ∧ t.getMem 0x2028 = 0 ∧ t.getMem 0x2030 = 0 ∧ t.getMem 0x2038 = 0 := by
  have header : ((forsLeafResult k).toState s).getMem 0x2000 =
      20#64 ||| (BitVec.ofNat 64 k.val <<< 8) ||| ((forsIndex s k).zeroExtend 64 <<< 16) := by
    fin_cases k <;> rfl
  have h := header.trans (forsLeaf_header k (forsIndex s k))
  fin_cases k <;> exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem forsLeaf_query (s : MachineState) (k : Fin 8) :
    hashInput ((forsLeafResult k).toState s) =
      reqForsLeaf k.val (forsIndex s k).toNat (s.getReg .x18)
        (nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val))) := by
  let t := (forsLeafResult k).toState s
  have hargs : t.getReg .x10 = 0x2000 ∧ t.getReg .x11 = 64 := by
    fin_cases k <;> exact ⟨rfl, rfl⟩
  obtain ⟨a, b, c, d, e, f, g⟩ := forsLeaf_words s k
  have lo : t.getMem 0x2010 = (nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val))).1 :=
    congrArg Prod.fst c
  have hi : t.getMem 0x2018 = (nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val))).2 :=
    congrArg Prod.snd c
  rw [hashInput_block1 t hargs.1 hargs.2, a, b, d, e, f, g, lo, hi]
  rfl


shrincs_block forsLeafAnswer := pathRun {} image 0x10f8 7 0x10e0 hashBases

structure ForsLeafHead (s : MachineState) (k : Fin 8) : Prop where
  pc : s.pc = 0x1084
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  number : s.getReg .x19 = BitVec.ofNat 64 k.val
  signature : s.getReg .x20 = BitVec.ofNat 64 (0x90 + 272 * k.val)

theorem forsLeaf_trace (answer : Tape) (i : Nat) (s : MachineState) (k : Fin 8)
    (state : ForsLeafHead s k) :
    let q := reqForsLeaf k.val (forsIndex s k).toNat (s.getReg .x18)
      (nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val)))
    ∃ t, Trace image answer i s 29 158 1 1 t ∧
      t.pc = 0x10f8 ∧ t.getReg .x5 = 0 ∧ t.getReg .x8 = 0x2000 ∧
      t.getReg .x9 = 0x2200 ∧ t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x19 = BitVec.ofNat 64 k.val ∧
      t.getReg .x20 = BitVec.ofNat 64 (0xa0 + 272 * k.val) ∧
      t.getReg .x22 = (forsIndex s k).zeroExtend 64 ∧ t.getReg .x23 = 1 ∧
      (t.getReg .x14, t.getReg .x15) = loNode (answer i q) ∧
      t.getMem 0x2008 = s.getReg .x18 ∧ t.getMem 0x2030 = 0 ∧ t.getMem 0x2038 = 0 ∧
      t.getReg .x21 = s.getReg .x21 ∧
      (∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a) := by
  let q := reqForsLeaf k.val (forsIndex s k).toNat (s.getReg .x18)
    (nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val)))
  let call := (forsLeafResult k).toState s
  let after := writeHash call (answer i q)
  let t := forsLeafAnswer.res.toState after
  have entry := pin_entry (pin_entry
    (hashBases_entry s 0x1084 state.pc state.source state.dest)
    state.number) state.signature
  have run := forsLeaf_run k
  have obl := forsLeaf_no_obligations s k
  have setupSteps : Steps image s 22 22 call := by
    have path := path_steps run obl entry
    exact path.of_eq (by fin_cases k <;> rfl) (by fin_cases k <;> rfl)
  have hecall : (forsLeafResult k).stop = .ecall := by fin_cases k <;> rfl
  have svc : call.getReg .x5 = 0 := by fin_cases k <;> exact state.service
  have valid : hashArgumentsValid call = true := by
    apply hashArguments_fixed <;> fin_cases k <;> rfl
  have hcall := Trace.oneHash (answer := answer) (i := i)
    (path_ecall run obl hecall) svc valid (forsLeaf_query s k) (by change 0 < 6; decide)
  have hpc : after.pc = 0x10e0 := by fin_cases k <;> rfl
  have hb : after.getReg .x8 = 0x2000 ∧ after.getReg .x9 = 0x2200 := by
    fin_cases k <;> exact ⟨rfl, rfl⟩
  have finisher : Steps image after 6 6 t :=
    path_steps forsLeafAnswer trivial (hashBases_entry after 0x10e0 hpc hb.1 hb.2)
  refine ⟨t, Trace.ordinary setupSteps (hcall.trans (Trace.ordinary finisher (.empty _ _))),
    rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · exact svc
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl
  · have dst : call.getReg .x12 = 0x2200 := by fin_cases k <;> rfl
    change (after.getMem 0x2200, after.getMem 0x2208) = _
    rw [writeHash_words call (answer i q) 0x2200 dst, writeHash_words call (answer i q) 0x2200 dst]
    rfl
  · fin_cases k <;> rfl


  · fin_cases k <;> rfl
  · intro a ha
    have ne (x : Word) (lo : 0x2000 ≤ x.toNat) (hi : x.toNat < 0x2220) : a ≠ x := by
      intro h
      rw [h] at ha
      omega
    have dest : call.getReg .x12 = 0x2200 := by fin_cases k <;> rfl
    rw [result_frame_outside_constants forsLeafAnswer.res after 0x2000 0x2220 a ha (by decide)]
    change after.getMem a = _
    rw [writeHash_words call (answer i q) 0x2200 dest,
      if_neg (ne _ (by decide) (by decide)), if_neg (ne _ (by decide) (by decide)),
      if_neg (ne _ (by decide) (by decide)), if_neg (ne _ (by decide) (by decide))]
    exact result_frame_outside_constants _ s 0x2000 0x2220 a ha (by fin_cases k <;> decide)


set_option maxHeartbeats 600000 in
shrincs_block sumDigits := pathRun {} image 0x12b0 93 0x1260 hashBases
shrincs_block reject := pathRun {} image 0 3 0x14e0 SymState.init

theorem sumDigits_steps (s : MachineState) (pc : s.pc = 0x1260)
    (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200) :
    Steps image s 92 92 (sumDigits.res.toState s) :=
  path_steps sumDigits trivial (hashBases_entry s 0x1260 pc src dst)

private theorem shiftRight_add (word : Word) (a b : Nat) :
    word >>> a >>> b = word >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

private theorem word_of_toNat (w : Word) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt w.isLt)

theorem sumDigits_value (s : MachineState) :
    let lo := s.getMem 0x2200
    let hi := s.getMem 0x2208
    (sumDigits.res.toState s).getReg .x23 = BitVec.ofNat 64 (digitSum lo hi) := by
  dsimp only
  simp only [Result.toState_getReg, sumDigits.res, RegFile.get, E.eval, BinOp.eval]
  generalize s.getMem 0x2200 = lo
  generalize s.getMem 0x2208 = hi
  simp only [digitSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    extractDigit]
  norm_num1
  simp only [if_true, if_false, ← ofNat64_add, word_of_toNat, BitVec.ushiftRight_zero, shiftRight_add,
    show (6#64).toNat % 64 = 6 by decide,
    show (4#64).toNat % 64 = 4 by decide,
    show (60#64).toNat % 64 = 60 by decide,
    show (62#64).toNat % 64 = 62 by decide, Nat.reduceAdd, BitVec.add_zero]
  rw [BitVec.or_comm ((hi >>> 60 &&& 3#64) <<< 4) (lo >>> 60)]
  let _ : Std.Associative (fun a b : Word => a + b) := ⟨BitVec.add_assoc⟩
  let _ : Std.Commutative (fun a b : Word => a + b) := ⟨BitVec.add_comm⟩
  ac_rfl

private def rootAt (s : MachineState) (k : Fin 8) : Node :=
  nodeAt s (BitVec.ofNat 64 (0x2260 + 16 * k.val))

set_option maxHeartbeats 600000 in
shrincs_block forsCompress := pathRun {} image 0 114 0x1190 hashBases
shrincs_block forsCompressAnswer := pathRun {} image 0x11f8 4 0x11ec hashBases

theorem forsCompress_query (s : MachineState) :
    hashInput (forsCompress.res.toState s) =
      reqForsCompress (s.getReg .x18) (rootAt s) := by
  unfold reqForsCompress
  apply hashInput_block3 _ _ _ _ rfl rfl
  intro i
  fin_cases i <;> rfl

theorem forsCompress_trace (answer : Tape) (i : Nat) (s : MachineState)
    (pc : s.pc = 0x1190) (service : s.getReg .x5 = 0)
    (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200) :
    let q := reqForsCompress (s.getReg .x18) (rootAt s)
    ∃ t, Trace image answer i s 116 505 3 1 t ∧
      t.pc = 0x11f8 ∧ t.getReg .x19 = 0 ∧ t.getReg .x18 = s.getReg .x18 ∧
      (t.getReg .x14, t.getReg .x15) = loNode (answer i q) ∧ t.getReg .x5 = 0 ∧
      t.getReg .x8 = 0x2000 ∧ t.getReg .x9 = 0x2200 ∧ t.getReg .x20 = s.getReg .x20 ∧
      (∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a) := by
  let q := reqForsCompress (s.getReg .x18) (rootAt s)
  let call := forsCompress.res.toState s
  let after := writeHash call (answer i q)
  let t := forsCompressAnswer.res.toState after
  have setupSteps : Steps image s 112 112 call :=
    path_steps forsCompress trivial (hashBases_entry s 0x1190 pc src dst)
  have valid : hashArgumentsValid call = true := by
    unfold hashArgumentsValid
    rw [show call.getReg .x10 = 0x2000 from rfl, show call.getReg .x11 = 192 from rfl,
      show call.getReg .x12 = 0x2200 from rfl]
    decide
  have hit := Trace.oneHash (answer := answer) (i := i)
    (path_ecall forsCompress (s := s) trivial rfl) (show call.getReg .x5 = 0 from service)
    valid (forsCompress_query s) (by change 2 < 6; decide)
  have tail : Steps image after 3 3 t :=
    path_steps forsCompressAnswer trivial (hashBases_entry after 0x11ec rfl rfl rfl)
  refine ⟨t, Trace.ordinary setupSteps (hit.trans (Trace.ordinary tail (.empty _ _))),
    rfl, rfl, rfl, ?_, service, rfl, rfl, rfl, ?_⟩
  · change (after.getMem 0x2200, after.getMem 0x2208) = _
    rw [writeHash_words call (answer i q) 0x2200 rfl, writeHash_words call (answer i q) 0x2200 rfl]
    rfl
  · intro a ha
    have ne (w : Word) (hw : 0x2000 ≤ w.toNat) : a ≠ w := by
      intro h
      rw [h] at ha
      omega
    change after.getMem a = _
    rw [writeHash_words call (answer i q) 0x2200 rfl,
      if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
      if_neg (ne _ (by decide)), if_neg (ne _ (by decide))]
    exact result_frame_outside_constants forsCompress.res s 0x2000 0x2220 a (Or.inl ha) (by decide)

shrincs_block compareRoot := pathRun {} image 0 7 0x14c4 SymState.init

private theorem compareRoot_test (a b c d : Word) :
    ((c ^^^ a) ||| (d ^^^ b)) = 0 ↔ (a, b) = (c, d) := by
  change ((c ^^^ a) ||| (d ^^^ b)) = 0#64 ↔ _
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

shrincs_block keepForsRoot := symRunAux {} (Images.verifyCode.drop 94) 0x1178 6 SymState.init

structure ForsCursor (s : MachineState) (tree : Word) (k : Nat) : Prop where
  pc : s.pc = if k < 8 then 0x1084 else 0x1190
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  address : s.getReg .x18 = tree
  index : s.getReg .x19 = BitVec.ofNat 64 k
  signature : s.getReg .x20 = BitVec.ofNat 64 (0x90 + 272 * k)
  roots : s.getReg .x21 = BitVec.ofNat 64 (0x2260 + 16 * k)

private theorem storeForsRoot (s : MachineState) (k : Fin 8)
    (pc : s.pc = 0x1178) (rootPtr : s.getReg .x21 = BitVec.ofNat 64 (0x2260 + 16 * k.val)) :
    Steps image s 6 6 (keepForsRoot.res.toState s) := by
  have hk := k.isLt
  have code : CodeAt image 0x1178 (Images.verifyCode.drop 94) :=
    ⟨by decide, by decide, by decide,
      by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
  have obl : keepForsRoot.res.obligs s := by
    simp only [Result.obligs, keepForsRoot.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, rootPtr,
      BitVec.add_zero, ofNat64_add, accessValid, rangeValid, Bool.and_eq_true_iff,
      decide_eq_true_eq, MEMORY_BYTES, BitVec.toNat_ofNat]
    omega
  have run := (symRunAux_sound {} image s _ _ _ _ _ keepForsRoot code ((Oblig.all_iff s _).mp obl)).1
  rw [← pc, SymState.init_toState] at run
  exact run

private theorem nextForsPc (k : Fin 8) :
    (if BitVec.ult (BitVec.ofNat 64 k.val + 1#64) 8#64 then (0x1084 : Word) else 0x1190) =
      if k.val + 1 < 8 then 0x1084 else 0x1190 := by
  fin_cases k <;> rfl

private def forsRootOn (answer : Tape) (i : Nat) (s : MachineState) (tree : Word)
    (k : Fin 8) : Node :=
  let index := (forsIndex s k).toNat
  let leaf := loNode (answer i (reqForsLeaf k.val index tree
    (nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val)))))
  climbOn .fors answer (i + 1) k.val index tree leaf
    (fun j => nodeAt s (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * j))) 16

private theorem forsTree_steps (answer : Tape) (i : Nat) (s : MachineState) (tree : Word) (k : Fin 8)
    (cursor : ForsCursor s tree k.val) :
    ∃ n t, n ≤ 483 ∧ Trace image answer i s n (n + 129 * 17) 17 17 t ∧
      ForsCursor t tree (k.val + 1) ∧
      (∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat →
        t.getMem a = (if a = BitVec.ofNat 64 (0x2260 + 16 * k.val) + 8
          then (forsRootOn answer i s tree k).2
          else if a = BitVec.ofNat 64 (0x2260 + 16 * k.val)
          then (forsRootOn answer i s tree k).1
          else s.getMem a)) := by
  have hk := k.isLt
  let idx := (forsIndex s k).toNat
  let q := reqForsLeaf k.val idx tree (nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val)))
  have head : ForsLeafHead s k := ⟨cursor.pc.trans (if_pos hk), cursor.service,
    cursor.source, cursor.dest, cursor.index, cursor.signature⟩
  obtain ⟨u, prefixTrace, pc, svc, src, dst, treeReg, domainReg, ptr, idxReg,
    level, node, word1, word6, word7, roots, same⟩ := forsLeaf_trace answer i s k head
  rw [cursor.address] at treeReg node word1
  have idxCast : (forsIndex s k).zeroExtend 64 = BitVec.ofNat 64 idx := by
    simp only [idx, BitVec.ofNat_toNat, BitVec.zeroExtend]
  have entry : Head .fors u k.val 1 idx (0xa0 + 272 * k.val) tree (loNode (answer i q)) :=
    ⟨pc, svc, src, dst, domainReg, level, idxReg.trans idxCast, ptr, treeReg,
      congrArg Prod.fst node, congrArg Prod.snd node, word1, word6, word7⟩
  obtain ⟨n, v, cost, climb, finish, frame⟩ := climb_loop .fors answer (i + 1) u
    k.val idx (0xa0 + 272 * k.val) tree (loNode (answer i q)) 16 entry
    (by omega) (forsIndex s k).isLt (by omega) (by decide) (by omega)
  let t := keepForsRoot.res.toState v
  have p := storeForsRoot v k (finish.pc.trans (if_neg (by decide)))
    ((frame_forsRoots frame).trans (roots.trans cursor.roots))
  have all := prefixTrace.trans (climb.trans (Trace.ordinary p
    (Trace.empty (image := image) (answer := answer) (i + 1 + 16) t)))
  refine ⟨6 + n + 29, t, by omega, ?_, ?_, ?_⟩
  · convert all using 1
    omega
  · refine ⟨?_, finish.svc, finish.src, finish.dst, finish.treeReg, ?_, ?_, ?_⟩
    · change (if BitVec.ult (v.getReg .x19 + 1#64) 8#64 then (0x1084 : Word) else 0x1190) = _
      rw [finish.domainReg, nextForsPc]
    · change v.getReg .x19 + 1#64 = _
      rw [finish.domainReg, ofNat64_add]
    · change v.getReg .x20 = _
      rw [finish.ptrReg]
      congr 1
      omega
    · change v.getReg .x21 + 16#64 = _
      rw [frame_forsRoots frame, roots, cursor.roots, ofNat64_add]
      congr 1
  · intro a ha
    have hpos : v.getReg .x21 = BitVec.ofNat 64 (0x2260 + 16 * k.val) :=
      (frame_forsRoots frame).trans (roots.trans cursor.roots)
    have rootEq :
        climbOn .fors answer (i + 1) k.val idx tree (loNode (answer i q))
          (fun j => nodeAt u (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * j))) 16 =
          forsRootOn answer i s tree k := by
      have extend (x : Nat) (hx : x ≤ 16) :
          climbOn .fors answer (i + 1) k.val idx tree (loNode (answer i q))
            (fun j => nodeAt u (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * j))) x =
          climbOn .fors answer (i + 1) k.val idx tree (loNode (answer i q))
            (fun j => nodeAt s (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * j))) x := by
        induction x with
        | zero => rfl
        | succ x ih =>
            simp only [climbOn, ih (by omega)]
            have aux (δ : Nat) (hb : δ ≤ 8) :
                (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * x + δ)).toNat < 0x2000 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              omega
            have lo := same _ (Or.inl (aux 0 (by decide)))
            have hi := same _ (Or.inl (aux 8 (by decide)))
            have word : nodeAt u (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * x)) =
                nodeAt s (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * x)) :=
              Prod.ext lo (by
                change u.getMem (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * x) + BitVec.ofNat 64 8) =
                  s.getMem (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * x) + BitVec.ofNat 64 8)
                rw [ofNat64_add]
                exact hi)
            rw [word]
      exact extend 16 (by decide)
    have hLo := finish.nodeLo.trans (congrArg Prod.fst rootEq)
    have hHi := finish.nodeHi.trans (congrArg Prod.snd rootEq)
    have effect : t.getMem a = (if a = v.getReg .x21 + 8#64 then v.getReg .x15
      else if a = v.getReg .x21 then v.getReg .x14 else v.getMem a) := by
      simp only [t, keepForsRoot.res, Result.toState_getMem, memEval_cons, memEval_nil, Addr.eval,
        E.eval, BitVec.add_zero]
    rw [effect, hpos, hLo, hHi, (frame.2 a ha).trans (same a ha)]
    rfl


shrincs_block checkDigits := symRunAux {} (Images.verifyCode.drop 172) 0x12b0 2 hashBases

private theorem checkDigits_steps (s : MachineState) (pc : s.pc = 0x12b0)
    (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200) :
    Steps image s 2 2 (checkDigits.res.toState s) := by
  have code : CodeAt image 0x12b0 (Images.verifyCode.drop 172) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
  have step := (symRunAux_sound {} image s _ _ _ _ _ checkDigits code
    ((Oblig.all_iff s _).mp (show checkDigits.res.obligs s from trivial))).1
  rw [hashBases_entry s 0x12b0 pc src dst] at step
  exact step

theorem digit_gate (s : MachineState) (pc : s.pc = 0x1260)
    (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200) :
    let t := checkDigits.res.toState (sumDigits.res.toState s)
    Steps image s 94 94 t ∧
      t.pc = if digitSum (s.getMem 0x2200) (s.getMem 0x2208) = TARGET_SUM then
        0x12b8 else 0x14e0 := by
  let mid := sumDigits.res.toState s
  let d := digitSum (s.getMem 0x2200) (s.getMem 0x2208)
  have computed : mid.getReg .x23 = BitVec.ofNat 64 d := sumDigits_value s
  have bound : d ≤ 1326 := by
    calc d = ∑ c : Fin 22, extractDigit (s.getMem 0x2200) (s.getMem 0x2208) c := rfl
        _ ≤ ∑ c : Fin 22, digitMax c := Finset.sum_le_sum (fun c _ => extractDigit_le_max _ _ c)
        _ = 1326 := sum_digitMax
  have eq : ((BitVec.ofNat 64 d) == 663#64) = decide (d = TARGET_SUM) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  refine ⟨(sumDigits_steps s pc src dst).trans (checkDigits_steps mid rfl rfl rfl), ?_⟩
  change (if mid.getReg .x23 != 663#64 then (0x14e0 : Word) else 0x12b8) =
    if d = TARGET_SUM then 0x12b8 else 0x14e0
  rw [computed]
  simp only [bne, eq]
  by_cases same : d = TARGET_SUM <;> simp [same]

private def grindEntry (l : Nat) : SymState := pin hashBases .x19 (BitVec.ofNat 64 l)
shrincs_block grind0 := pathRun {} image 0 26 0x11f8 (grindEntry 0)
shrincs_block grind1 := pathRun {} image 0 26 0x11f8 (grindEntry 1)
shrincs_block grind2 := pathRun {} image 0 26 0x11f8 (grindEntry 2)
shrincs_block grind3 := pathRun {} image 0 26 0x11f8 (grindEntry 3)
shrincs_block grind4 := pathRun {} image 0 26 0x11f8 (grindEntry 4)

private def grindResult (l : Fin 5) : Result :=
  ![grind0.res, grind1.res, grind2.res, grind3.res, grind4.res] l

private theorem grind_run (l : Fin 5) :
    pathRun {} image 0 26 0x11f8 (grindEntry l.val) = some (grindResult l) := by
  fin_cases l
  · exact grind0
  · exact grind1
  · exact grind2
  · exact grind3
  · exact grind4

private def grindCtr (s : MachineState) (l : Fin 5) : BitVec 16 :=
  (s.getMem (BitVec.ofNat 64 (0x1270 + 8 * (l.val / 4)))).extractLsb' (16 * (l.val % 4)) 16

private theorem grind_header (l : Fin 5) (leaf : Word) (ctr : BitVec 16)
    (bound : leaf.toNat < 256) :
    12#64 ||| (BitVec.ofNat 64 l.val <<< 8) ||| (leaf <<< 16) ||| (ctr.zeroExtend 64 <<< 32) =
      w0Hdr 0 3 l.val leaf.toNat 0 ctr.toNat := by
  have hl : l.val < 256 := by have := l.isLt; omega
  have hc : ctr.toNat < 65536 := ctr.isLt
  have ext : BitVec.ofNat 64 ctr.toNat = ctr.zeroExtend 64 := by
    simp only [BitVec.ofNat_toNat, BitVec.zeroExtend]
  change BitVec.ofNat 64 12 ||| (BitVec.ofNat 64 l.val <<< 8) ||| (leaf <<< 16) |||
      (ctr.zeroExtend 64 <<< 32) =
    BitVec.ofNat 64 (12 + 256 * (l.val % 256) + 65536 * (leaf.toNat % 256) +
      4294967296 * (ctr.toNat % 65536))
  calc
    _ = BitVec.ofNat 64 12 ||| (BitVec.ofNat 64 l.val <<< 8) |||
        (BitVec.ofNat 64 leaf.toNat <<< 16) ||| (BitVec.ofNat 64 ctr.toNat <<< 32) :=
      (congrArg (fun w : Word =>
        BitVec.ofNat 64 12 ||| (BitVec.ofNat 64 l.val <<< 8) ||| (w <<< 16) ||| (ctr.zeroExtend 64 <<< 32))
        (word_of_toNat leaf).symm).trans
      (congrArg (fun w : Word =>
        BitVec.ofNat 64 12 ||| (BitVec.ofNat 64 l.val <<< 8) ||| (BitVec.ofNat 64 leaf.toNat <<< 16) |||
          (w <<< 32)) ext.symm)
    _ = _ := by
      rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt hc,
        word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
        word_or_shift _ _ _ (by omega) (by omega)]
      congr 1
      omega

private theorem grind_query (s : MachineState) (l : Fin 5) :
    let leaf := s.getReg .x18 &&& 255#64
    let tree := s.getReg .x18 >>> 8
    let child := (s.getReg .x14, s.getReg .x15)
    hashInput ((grindResult l).toState s) =
      reqWotsGrind l.val leaf.toNat (grindCtr s l).toNat tree child := by
  let t := (grindResult l).toState s
  let leaf := s.getReg .x18 &&& 255#64
  let ctr := grindCtr s l
  have bound : leaf.toNat < 256 := by
    change ((s.getReg .x18) &&& 255#64).toNat < 2 ^ 8
    rw [BitVec.toNat_and]
    exact Nat.and_lt_two_pow _ (by decide)
  have w0 : t.getMem 0x2000 = 12#64 ||| (BitVec.ofNat 64 l.val <<< 8) |||
      (leaf <<< 16) ||| (ctr.zeroExtend 64 <<< 32) := by fin_cases l <;> rfl
  have w1 : t.getMem 0x2008 = s.getReg .x18 >>> 8 := by fin_cases l <;> rfl
  have w2 : t.getMem 0x2010 = s.getReg .x14 := by fin_cases l <;> rfl
  have w3 : t.getMem 0x2018 = s.getReg .x15 := by fin_cases l <;> rfl
  have w4 : t.getMem 0x2020 = 0 := by fin_cases l <;> rfl
  have w5 : t.getMem 0x2028 = 0 := by fin_cases l <;> rfl
  have w6 : t.getMem 0x2030 = 0 := by fin_cases l <;> rfl
  have w7 : t.getMem 0x2038 = 0 := by fin_cases l <;> rfl
  have src : t.getReg .x10 = 0x2000 := by fin_cases l <;> rfl
  have len : t.getReg .x11 = 64 := by fin_cases l <;> rfl
  exact (hashInput_block1 t src len).trans
    (qBlock1_congr (w0.trans (grind_header l leaf ctr bound)) w1 w2 w3 w4 w5 w6 w7)

theorem grind_trace (answer : Tape) (i : Nat) (s : MachineState) (l : Fin 5)
    (pc : s.pc = 0x11f8) (svc : s.getReg .x5 = 0)
    (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200)
    (layer : s.getReg .x19 = BitVec.ofNat 64 l.val) :
    let leaf := s.getReg .x18 &&& 255#64
    let tree := s.getReg .x18 >>> 8
    let child := (s.getReg .x14, s.getReg .x15)
    let q := reqWotsGrind l.val leaf.toNat (grindCtr s l).toNat tree child
    ∃ t, Trace image answer i s 26 155 1 1 t ∧ t.pc = 0x1260 ∧
      t.getReg .x5 = 0 ∧ t.getReg .x8 = 0x2000 ∧ t.getReg .x9 = 0x2200 ∧
      t.getReg .x18 = tree ∧ t.getReg .x21 = leaf ∧
      (t.getMem 0x2200, t.getMem 0x2208) = loNode (answer i q) ∧
      t.getReg .x19 = BitVec.ofNat 64 l.val ∧ t.getReg .x20 = s.getReg .x20 ∧
      (∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a) := by
  let call := (grindResult l).toState s
  let leaf := s.getReg .x18 &&& 255#64
  let tree := s.getReg .x18 >>> 8
  let child := (s.getReg .x14, s.getReg .x15)
  let q := reqWotsGrind l.val leaf.toNat (grindCtr s l).toNat tree child
  let t := writeHash call (answer i q)
  have entry := pin_entry (hashBases_entry s 0x11f8 pc src dst) layer
  have h := grind_run l
  have obl : (grindResult l).obligs s := by fin_cases l <;> trivial
  have step : Steps image s 25 25 call :=
    (path_steps h obl entry).of_eq (by fin_cases l <;> rfl) (by fin_cases l <;> rfl)
  have hs : call.getReg .x5 = 0 := by fin_cases l <;> exact svc
  have arg0 : call.getReg .x10 = 0x2000 := by fin_cases l <;> rfl
  have arg1 : call.getReg .x11 = 64 := by fin_cases l <;> rfl
  have arg2 : call.getReg .x12 = 0x2200 := by fin_cases l <;> rfl
  have hash := Trace.oneHash (answer := answer) (i := i)
    (path_ecall h obl (by fin_cases l <;> rfl)) hs (hashArguments_fixed call arg0 arg1 arg2)
    (grind_query s l) (by change 0 < 6; decide)
  refine ⟨t, Trace.ordinary step hash, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · rw [writeHash_words call (answer i q) 0x2200 arg2, writeHash_words call (answer i q) 0x2200 arg2]
    rfl
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · intro a ha
    have ne (w : Word) (hw : 0x2000 ≤ w.toNat) : a ≠ w := by
      intro h
      rw [h] at ha
      omega
    rw [writeHash_words call (answer i q) 0x2200 arg2,
      if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
      if_neg (ne _ (by decide)), if_neg (ne _ (by decide))]
    exact result_frame_outside_constants (grindResult l) s 0x2000 0x2220 a (Or.inl ha)
      (by fin_cases l <;> decide)


private def ForsInputFrame (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x2260) →
    t.getMem a = s.getMem a

private theorem sigNodeFrame {s t : MachineState} (frame : ForsInputFrame s t) (ptr : Nat)
    (bound : ptr + 16 ≤ 0x2000) :
    nodeAt t (BitVec.ofNat 64 ptr) = nodeAt s (BitVec.ofNat 64 ptr) := by
  have lo : (BitVec.ofNat 64 ptr).toNat = ptr := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 ptr + 8).toNat = ptr + 8 := by
    change (BitVec.ofNat 64 ptr + BitVec.ofNat 64 8).toNat = _
    rw [ofNat64_add]
    exact Nat.mod_eq_of_lt (by omega)
  exact Prod.ext (frame _ (Or.inl (by rw [lo]; omega))) (frame _ (Or.inl (by rw [hi]; omega)))

private theorem forsRootOn_frame (answer : Tape) (i : Nat) (s t : MachineState)
    (tree : Word) (k : Fin 8) (frame : ForsInputFrame s t) :
    forsRootOn answer i t tree k = forsRootOn answer i s tree k := by
  have hk := k.isLt
  have dig : forsIndex t k = forsIndex s k := by
    unfold forsIndex
    have read := frame (BitVec.ofNat 64 (0x2228 + 8 * (k.val / 4))) (Or.inr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega))
    rw [read]
  unfold forsRootOn
  simp only [dig, sigNodeFrame frame (0x90 + 272 * k.val) (by omega)]
  let idx := (forsIndex s k).toNat
  let leaf := loNode (answer i (reqForsLeaf k.val idx tree
    (nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val)))))
  change climbOn .fors answer (i + 1) k.val idx tree leaf
    (fun j => nodeAt t (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * j))) 16 =
    climbOn .fors answer (i + 1) k.val idx tree leaf
    (fun j => nodeAt s (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * j))) 16
  have agrees (n : Nat) (hn : n ≤ 16) :
      climbOn .fors answer (i + 1) k.val idx tree leaf
        (fun j => nodeAt t (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * j))) n =
      climbOn .fors answer (i + 1) k.val idx tree leaf
        (fun j => nodeAt s (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * j))) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [climbOn, ih (by omega)]
        rw [sigNodeFrame frame _ (by omega)]
  exact agrees 16 (by decide)

private def rootWord (k : Fin 8) (b : Bool) : Word :=
  if b then BitVec.ofNat 64 (0x2260 + 16 * k.val) + 8
  else BitVec.ofNat 64 (0x2260 + 16 * k.val)

private theorem rootWord_toNat (k : Fin 8) (b : Bool) :
    (rootWord k b).toNat = 0x2260 + 16 * k.val + (if b then 8 else 0) := by
  have hk := k.isLt
  cases b
  · exact Nat.mod_eq_of_lt (by omega)
  · change (BitVec.ofNat 64 (0x2260 + 16 * k.val) + BitVec.ofNat 64 8).toNat = _
    rw [ofNat64_add]
    exact Nat.mod_eq_of_lt (by omega)

private theorem different_root_words (j k : Fin 8) (b c : Bool)
    (different : j.val ≠ k.val ∨ b ≠ c) :
    rootWord j b ≠ rootWord k c := by
  intro eq
  have values := congrArg BitVec.toNat eq
  rw [rootWord_toNat, rootWord_toNat] at values
  cases b <;> cases c <;> simp at values different <;> omega

private theorem fors_loop (answer : Tape) (i : Nat) (s : MachineState) (tree : Word)
    (p : Nat) (hp : p ≤ 8) (entry : ForsCursor s tree 0) :
    ∃ k t, k ≤ 483 * p ∧ Trace image answer i s k (k + 129 * (17 * p)) (17 * p) (17 * p) t ∧
      ForsCursor t tree p ∧ ForsInputFrame s t ∧
      (∀ j : Fin 8, j.val < p → rootAt t j = forsRootOn answer (i + 17 * j.val) s tree j) := by
  induction p with
  | zero =>
      exact ⟨0, s, by decide, .empty _ _, entry, fun _ _ => rfl,
        fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ p ih =>
      let ix : Fin 8 := ⟨p, by omega⟩
      obtain ⟨k, mid, steps, path, cursor, original, table⟩ := ih (by omega)
      obtain ⟨k', t, stepBound, next, advanced, stored⟩ :=
        forsTree_steps answer (i + 17 * p) mid tree ix cursor
      have total := path.trans next
      have value := forsRootOn_frame answer (i + 17 * p) s mid tree ix original
      have effect (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat) :
          t.getMem a =
            if a = rootWord ix true then (forsRootOn answer (i + 17 * p) s tree ix).2
            else if a = rootWord ix false then (forsRootOn answer (i + 17 * p) s tree ix).1
            else mid.getMem a := by
        simpa only [rootWord, if_true, if_false, Bool.false_eq_true, value] using stored a ha
      refine ⟨k' + k, t, by omega, ?_, advanced, ?_, ?_⟩
      · convert total using 1 <;> omega
      · intro a ha
        have before (b : Bool) : a ≠ rootWord ix b := by
          intro h
          rw [h, rootWord_toNat] at ha
          cases b <;> simp at ha <;> omega
        have rwMem := effect a (ha.elim Or.inl (fun h => Or.inr h.1))
        rw [if_neg (before true), if_neg (before false)] at rwMem
        exact rwMem.trans (original a ha)
      · intro j hj
        have readable (b : Bool) : 0x2220 ≤ (rootWord j b).toNat := by rw [rootWord_toNat]; omega
        have low := effect (rootWord j false) (Or.inr (readable false))
        have high := effect (rootWord j true) (Or.inr (readable true))
        by_cases hit : j.val = p
        · have e : j = ix := Fin.ext hit
          subst j
          rw [if_neg (different_root_words _ _ _ _ (Or.inr (by decide))), if_pos rfl] at low
          rw [if_pos rfl] at high
          exact Prod.ext low high
        · have ne (b c : Bool) : rootWord j b ≠ rootWord ix c := different_root_words j ix b c (Or.inl hit)
          rw [if_neg (ne false true), if_neg (ne false false)] at low
          rw [if_neg (ne true true), if_neg (ne true false)] at high
          exact (Prod.ext low high).trans (table j (by omega))


private def SignatureMemory (s : MachineState) {n : Nat} (sig : Bytes n) : Prop :=
  ∀ offset, offset % 8 = 0 → offset < n →
    s.getMem (BitVec.ofNat 64 (0x80 + offset)) = sig.extractLsb' (8 * offset) 64

private theorem signature_preserved {n : Nat} {s t : MachineState} {sig : Bytes n}
    (size : 0x80 + n ≤ 0x2000) (frame : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a)
    (h : SignatureMemory s sig) : SignatureMemory t sig := by
  intro off align inside
  refine (frame _ ?_).trans (h off align inside)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem signature_node {n : Nat} {s : MachineState} {sig : Bytes n}
    (h : SignatureMemory s sig) (off : Nat) (align : off % 8 = 0) (inside : off + 8 < n) :
    nodeAt s (BitVec.ofNat 64 (0x80 + off)) =
      (sig.extractLsb' (8 * off) 64, sig.extractLsb' (8 * (off + 8)) 64) := by
  apply Prod.ext
  · exact h off align (by omega)
  · change s.getMem (BitVec.ofNat 64 (0x80 + off) + BitVec.ofNat 64 8) = _
    rw [ofNat64_add, Nat.add_assoc]
    exact h (off + 8) (by omega) inside

private theorem signature_ctr_value (s : MachineState) (sig : Bytes 4602)
    (mem : SignatureMemory s sig) (l : Fin 5) : grindCtr s l = ctrOfBytes sig l := by
  have hl := l.isLt
  have word := mem (4592 + 8 * (l.val / 4)) (by omega) (by omega)
  change _ = sig.extractLsb' (8 * (4592 + 2 * l.val)) 16
  rw [show 0x80 + (4592 + 8 * (l.val / 4)) = 0x1270 + 8 * (l.val / 4) by omega] at word
  rw [grindCtr, word, extract_extract _ _ _ _ _ (by omega)]
  rw [show 8 * (4592 + 8 * (l.val / 4)) + 16 * (l.val % 4) = 8 * (4592 + 2 * l.val) by omega]

private def specForsRoots (h : Hash) (dig : BitVec 256) (sig : Sig) (k : Fin 8) : Node :=
  let tree := (parseDigest dig).1
  let idx := (parseDigest dig).2 k
  let f := sig.fors k
  let leaf := loNode (h (reqForsLeaf k.val idx tree f.skLeaf))
  merkleClimbF (forsCombineF h tree k) idx leaf 16 f.auth

private def specForsRoot (h : Hash) (dig : BitVec 256) (s : Sig) : Node :=
  loNode (h (reqForsCompress (parseDigest dig).1 (specForsRoots h dig s)))

private theorem forsRootOn_const (h : Hash) (i : Nat) (s : MachineState)
    (dig : BitVec 256) (sig : Bytes 4602) (k : Fin 8)
    (mem : SignatureMemory s sig)
    (words : ∀ j : Fin 4, s.getMem (BitVec.ofNat 64 (0x2220 + 8 * j.val)) =
      dig.extractLsb' (64 * j.val) 64) :
    forsRootOn (fun _ => h) i s (parseDigest dig).1 k = specForsRoots h dig (decodeSig sig) k := by
  have hk := k.isLt
  have secret := signature_node mem (16 + 272 * k.val) (by omega) (by omega)
  have leafAddress : 0x80 + (16 + 272 * k.val) = 0x90 + 272 * k.val := by omega
  rw [leafAddress] at secret
  have sibling (j : Fin 16) :
      nodeAt s (BitVec.ofNat 64 (0xa0 + 272 * k.val + 16 * j.val)) = ((decodeSig sig).fors k).auth j := by
    have hj := j.isLt
    have p := signature_node mem (16 + 272 * k.val + 16 + 16 * j.val) (by omega) (by omega)
    rw [show 0x80 + (16 + 272 * k.val + 16 + 16 * j.val) = 0xa0 + 272 * k.val + 16 * j.val by omega] at p
    exact p
  change nodeAt s (BitVec.ofNat 64 (0x90 + 272 * k.val)) = ((decodeSig sig).fors k).skLeaf at secret
  unfold forsRootOn
  dsimp only
  rw [forsIndex_digest s k dig words, secret, climbOn_const]
  unfold specForsRoots
  apply congrArg (fun auth : Fin 16 → Node => merkleClimbF (forsCombineF h (parseDigest dig).1 k)
    ((parseDigest dig).2 k) _ 16 auth)
  exact funext sibling


structure LayerCursor (s : MachineState) (l : Nat) (tree : Word) (root : Node) : Prop where
  pc : s.pc = if l < 5 then 0x11f8 else 0x14c4
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  layer : s.getReg .x19 = BitVec.ofNat 64 l
  treeReg : s.getReg .x18 = tree
  signature : s.getReg .x20 = BitVec.ofNat 64 (0x910 + 480 * l)
  rootLo : s.getReg .x14 = root.1
  rootHi : s.getReg .x15 = root.2

private theorem verifyFORS (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Bytes 4602)
    (hpow : Spec.powField (answer 0 (reqHMsg (decodeSig sig).rand msg)) = 0#16) :
    let s := loaded msg pk sig
    let digest := answer 0 (reqHMsg (decodeSig sig).rand msg)
    ∃ k t root, k ≤ 4504 ∧ Trace image answer 0 s k (k + (130 * 140 - 138)) 140 138 t ∧
      LayerCursor t 0 (parseDigest digest).1 root ∧
      (∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a) ∧
      (∀ h : Hash, answer = (fun _ => h) → root = specForsRoot h digest (decodeSig sig)) := by
  let s := loaded msg pk sig
  let dig := answer 0 (reqHMsg (decodeSig sig).rand msg)
  let tree := (parseDigest dig).1
  obtain ⟨u, start, pc, svc, src, dst, treeReg, layer, ptr, rootPtr, words, same⟩ :=
    message_to_fors answer msg pk sig hpow
  have entry : ForsCursor u tree 0 := ⟨pc, svc, src, dst, treeReg, layer, ptr, rootPtr⟩
  obtain ⟨k, mid, stepBound, path, cursor, original, table⟩ :=
    fors_loop answer 1 u tree 8 (by decide) entry
  obtain ⟨t, endTrace, last, layerReg, address, node, service, source, dest, sigPtr, mem⟩ :=
    forsCompress_trace answer 137 mid cursor.pc cursor.service cursor.source cursor.dest
  have all := (start.trans path).trans endTrace
  let root := (t.getReg .x14, t.getReg .x15)
  refine ⟨116 + (k + 33), t, root, by omega, ?_,
    ⟨last, service, source, dest, layerReg, address.trans cursor.address,
      sigPtr.trans cursor.signature, rfl, rfl⟩, ?_, ?_⟩
  · convert all using 1
    omega
  · intro a ha
    exact (mem a ha).trans ((original a (Or.inl ha)).trans (same a ha))
  · intro h ha
    have sigLoaded : SignatureMemory s sig := signature_word msg pk sig
    have view : SignatureMemory u sig := signature_preserved (by decide) same sigLoaded
    have tableEq : rootAt mid = specForsRoots h dig (decodeSig sig) := by
      funext j
      rw [table j j.isLt, ha]
      exact forsRootOn_const h (1 + 17 * j.val) u dig sig j view words
    change root = specForsRoot h dig (decodeSig sig)
    calc
      root = loNode (answer 137 (reqForsCompress (mid.getReg .x18) (rootAt mid))) := node
      _ = loNode (answer 137 (reqForsCompress tree (specForsRoots h dig (decodeSig sig)))) :=
        congrArg (fun q : Query => loNode (answer 137 q)) (by rw [cursor.address, tableEq])
      _ = specForsRoot h dig (decodeSig sig) :=
        congrArg (fun a : Tape => loNode (a 137 (reqForsCompress tree (specForsRoots h dig (decodeSig sig))))) ha


shrincs_block beginWots := pathRun {} image 0x12d8 9 0x12b8 hashBases
shrincs_block advanceLayer := symRunAux {} (Images.verifyCode.drop 302) 0x14b8 3 SymState.init

private theorem nextLayerPc (l : Fin 5) :
    (if BitVec.ult (BitVec.ofNat 64 l.val + 1#64) 5#64 then (0x11f8 : Word) else 0x14c4) =
    if l.val + 1 < 5 then 0x11f8 else 0x14c4 := by
  fin_cases l <;> rfl

private theorem advanceLayer_steps (s : MachineState) (pc : s.pc = 0x14b8) :
    Steps image s 3 3 (advanceLayer.res.toState s) := by
  have code : CodeAt image 0x14b8 (Images.verifyCode.drop 302) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
  have step := (symRunAux_sound {} image s _ _ _ _ _ advanceLayer code
    ((Oblig.all_iff s _).mp (show advanceLayer.res.obligs s from trivial))).1
  rw [← pc, SymState.init_toState] at step
  exact step

private theorem layer_leaf_bound (tree : Word) : (tree &&& 255#64).toNat < 256 := by
  change (tree &&& 255#64).toNat < 2 ^ 8
  rw [BitVec.toNat_and]
  exact Nat.and_lt_two_pow _ (by decide)

private def layerTopF (h : Hash) (sig : Sig) (l : Fin 5) (tree : Word)
    (digest : Node) : Node :=
  let leaf := (tree &&& 255#64).toNat
  let addr := tree >>> 8
  let ls := sig.layers l
  let ends : Fin 22 → Node := fun c =>
    let step := extractDigit digest.1 digest.2 c
    wotsChainF h l.val leaf c.val addr (ls.wots c) step (digitMax c - step)
  let leafPk := loNode (h (reqWotsCompress l.val leaf addr ends))
  merkleClimbF (xmssCombineF h l.val addr) leaf leafPk 8 ls.auth

private theorem verifyLayerStepF_digest (h : Hash) (sig : Sig) (l : Fin 5)
    (tree : Word) (root digest : Node)
    (hd : digest = loNode (h (reqWotsGrind l.val (tree &&& 255#64).toNat
      (sig.layers l).ctr.toNat (tree >>> 8) root))) :
    verifyLayerStepF h sig l tree root =
      if digitSum digest.1 digest.2 = TARGET_SUM then some (tree >>> 8, layerTopF h sig l tree digest)
      else none := by
  subst digest
  rfl

private theorem verifyLayerTrace (answer : Tape) (i : Nat) (s : MachineState) (l : Fin 5)
    (tree : Word) (root : Node) (head : LayerCursor s l.val tree root) :
    ∃ (k c b q : Nat) (t : MachineState) (outcome : Option (Word × Node)), k ≤ 12000 ∧ c ≤ 100000 ∧
      Trace image answer i s k c b q t ∧
      (match outcome with
      | none => t.pc = 0x14e0 ∧ b = 1 ∧ q = 1
      | some (newTree, newRoot) =>
          LayerCursor t (l.val + 1) newTree newRoot ∧ b = 678 ∧ q = 673) ∧
      (∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a) ∧
      (∀ (h : Hash) (sig : Bytes 4602), answer = (fun _ => h) → SignatureMemory s sig →
        outcome = verifyLayerStepF h (decodeSig sig) l tree root) := by
  have hl := l.isLt
  have layerBound : l.val < 256 := by omega
  let leaf := (tree &&& 255#64).toNat
  let newTree := tree >>> 8
  let p := 0x910 + 480 * l.val
  have leafBound : leaf < 256 := layer_leaf_bound tree
  obtain ⟨after, hashed, pc, svc, src, dst, addr, leafReg, mem, layer, ptr, before⟩ :=
    grind_trace answer i s l (head.pc.trans (if_pos hl)) head.service head.source head.dest head.layer
  rw [head.treeReg, head.rootLo, head.rootHi] at mem
  rw [head.treeReg] at addr leafReg
  let digest := loNode (answer i (reqWotsGrind l.val leaf (grindCtr s l).toNat newTree root))
  have digestLo : after.getMem 0x2200 = digest.1 := congrArg Prod.fst mem
  have digestHi : after.getMem 0x2208 = digest.2 := congrArg Prod.snd mem
  obtain ⟨gate, branch⟩ := digit_gate after pc src dst
  let gated := checkDigits.res.toState (sumDigits.res.toState after)
  have sense : gated.pc = if digitSum digest.1 digest.2 = TARGET_SUM then 0x12b8 else 0x14e0 := by
    simpa only [digestLo, digestHi] using branch
  by_cases accept : digitSum digest.1 digest.2 = TARGET_SUM
  · let begin := beginWots.res.toState gated
    have prep : Steps image gated 8 8 begin :=
      path_steps beginWots trivial (hashBases_entry gated 0x12b8 (sense.trans (if_pos accept)) rfl rfl)
    have first : Wots.DigitCursor begin l.val leaf p newTree digest 0 :=
      ⟨rfl, svc, rfl, rfl, addr, layer, leafReg.trans (word_of_toNat _).symm,
        rfl, ptr.trans head.signature, digestLo, digestHi, rfl, addr, rfl, rfl, rfl, rfl⟩
    obtain ⟨k, mid, stepBound, digits, endWots, sigMem, ends⟩ :=
      Wots.digit_loop answer (i + 1) begin l.val leaf p 22 newTree digest first
        layerBound leafBound (by dsimp [p]; omega) (by decide) (by dsimp [p]; omega)
    rw [Wots.roundsBefore_full digest accept] at stepBound digits
    obtain ⟨xmss, comp, xmssPc, xs, xa, xb, xTree, xLayer, xPtr, xLeaf, xLvl, xNode,
      w1, w6, w7, xMem⟩ :=
      RvCommon.VerifyCopy.compressTrace answer (i + 664) mid l.val leaf endWots.pc
        endWots.service endWots.source endWots.dest endWots.layerReg endWots.leafReg layerBound leafBound
    let leafPk := (xmss.getReg .x14, xmss.getReg .x15)
    have climbHead : Head .xmss xmss l.val 1 leaf (p + 352) newTree leafPk :=
      ⟨xmssPc, xs, xa, xb, xLayer, xLvl, xLeaf, xPtr.trans endWots.ptrReg,
        xTree.trans endWots.address, rfl, rfl, w1.trans endWots.address, w6, w7⟩
    obtain ⟨k', v, hc, climbed, veryEnd, frame⟩ :=
      climb_loop .xmss answer (i + 665) xmss l.val leaf (p + 352) newTree leafPk 8 climbHead
        layerBound leafBound (by dsimp [p]; omega) (by decide) (by dsimp [p]; omega)
    let t := advanceLayer.res.toState v
    let top := (t.getReg .x14, t.getReg .x15)
    have finish := advanceLayer_steps v (veryEnd.pc.trans (if_neg (by decide)))
    have all := hashed.trans (Trace.ordinary gate (Trace.ordinary prep
      ((digits.trans comp).trans (climbed.trans (Trace.ordinary finish
        (Trace.empty (image := image) (answer := answer) (i + 673) t))))))
    refine ⟨_, _, 678, 673, t, some (newTree, top), ?_, ?_, all,
      ⟨⟨?_, veryEnd.svc, veryEnd.src, veryEnd.dst, ?_, veryEnd.treeReg, ?_, rfl, rfl⟩, rfl, rfl⟩, ?_, ?_⟩
    · omega
    · omega
    · change (if BitVec.ult (v.getReg .x19 + 1#64) 5#64 then (0x11f8 : Word) else 0x14c4) = _
      rw [veryEnd.domainReg, nextLayerPc]
    · change v.getReg .x19 + 1#64 = _
      rw [veryEnd.domainReg, ofNat64_add]
    · change v.getReg .x20 = _
      rw [veryEnd.ptrReg]
      congr 1
    · intro a ha
      change v.getMem a = _
      have prepMem := result_frame_outside_constants beginWots.res gated 0x2000 0x2220 a
        (Or.inl ha) (by decide)
      exact (frame.2 a (Or.inl ha)).trans ((xMem a ha).trans
        ((sigMem a ha).trans (prepMem.trans (before a ha))))
    · intro h sig answers sigMemory
      have digest_eq : digest =
          loNode (h (reqWotsGrind l.val leaf ((decodeSig sig).layers l).ctr.toNat newTree root)) := by
        change loNode (answer i (reqWotsGrind l.val leaf (grindCtr s l).toNat newTree root)) = _
        rw [answers, signature_ctr_value s sig sigMemory l]
        rfl
      have beginMem (a : Word) (ha : a.toNat < 0x2000) : begin.getMem a = s.getMem a :=
        (result_frame_outside_constants beginWots.res gated 0x2000 0x2220 a
          (Or.inl ha) (by decide)).trans (before a ha)
      have beginSig := signature_preserved (by decide) beginMem sigMemory
      have xmssSig := signature_preserved (by decide)
        (fun a ha => (xMem a ha).trans ((sigMem a ha).trans (beginMem a ha))) sigMemory
      let specEnds : Fin 22 → Node := fun j =>
        let start := extractDigit digest.1 digest.2 j
        wotsChainF h l.val leaf j.val newTree (((decodeSig sig).layers l).wots j) start
          (digitMax j - start)
      have tab : RvCommon.KeygenCopy.endpointAt mid = specEnds := by
        funext j
        have hj := j.isLt
        change Wots.endNode mid j = _
        rw [ends j hj]
        unfold Wots.endOn specEnds
        rw [answers, Wots.chainOn_const]
        have w := signature_node beginSig (2464 + 480 * l.val + 16 * j.val) (by omega) (by omega)
        rw [show 0x80 + (2464 + 480 * l.val + 16 * j.val) = p + 16 * j.val by dsimp [p]; omega] at w
        have actual : nodeAt begin (BitVec.ofNat 64 (p + 16 * j.val)) =
            ((decodeSig sig).layers l).wots j := w
        rw [actual]
        rfl
      have leaf_eq : leafPk = loNode (h (reqWotsCompress l.val leaf newTree specEnds)) := by
        rw [show leafPk = _ from xNode, answers, endWots.address, tab]
      have pathNode : top = climbOn .xmss answer (i + 665) l.val leaf newTree leafPk
          (fun j => nodeAt xmss (BitVec.ofNat 64 (p + 352 + 16 * j))) 8 :=
        Prod.ext veryEnd.nodeLo veryEnd.nodeHi
      have auth (j : Fin 8) :
          nodeAt xmss (BitVec.ofNat 64 (p + 352 + 16 * j.val)) = ((decodeSig sig).layers l).auth j := by
        have hj := j.isLt
        have w := signature_node xmssSig (2464 + 480 * l.val + 352 + 16 * j.val) (by omega) (by omega)
        rw [show 0x80 + (2464 + 480 * l.val + 352 + 16 * j.val) =
            p + 352 + 16 * j.val by dsimp [p]; omega] at w
        exact w
      have root_eq : top = merkleClimbF (xmssCombineF h l.val newTree) leaf
          (loNode (h (reqWotsCompress l.val leaf newTree specEnds))) 8 ((decodeSig sig).layers l).auth := by
        rw [pathNode, answers, climbOn_const, leaf_eq]
        exact congrArg (fun siblings : Fin 8 → Node =>
          merkleClimbF (xmssCombineF h l.val newTree) leaf
            (loNode (h (reqWotsCompress l.val leaf newTree specEnds))) 8 siblings) (funext auth)
      exact (congrArg (fun r : Node => some (newTree, r)) root_eq).trans
        ((verifyLayerStepF_digest h (decodeSig sig) l tree root digest digest_eq).trans (if_pos accept)).symm
  · have all := hashed.trans (Trace.ordinary gate
      (Trace.empty (image := image) (answer := answer) (i + 1) gated))
    refine ⟨120, 249, 1, 1, gated, none, by decide, by decide, all, ⟨sense.trans (if_neg accept), rfl, rfl⟩,
      before, ?_⟩
    intro h sig answers sigMemory
    have digest_eq : digest =
        loNode (h (reqWotsGrind l.val leaf ((decodeSig sig).layers l).ctr.toNat newTree root)) := by
      change loNode (answer i (reqWotsGrind l.val leaf (grindCtr s l).toNat newTree root)) = _
      rw [answers, signature_ctr_value s sig sigMemory l]
      rfl
    exact ((verifyLayerStepF_digest h (decodeSig sig) l tree root digest digest_eq).trans
      (if_neg accept)).symm


private def layerResult (tail : Word → Node → Option Node × Nat) :
    Option (Word × Node) → Option Node × Nat
  | none => (none, 1)
  | some (t, r) =>
    let next := tail t r
    (next.1, 673 + next.2)

private def layerOutcome (h : Hash) (sig : Sig) :
    Nat → Nat → Word → Node → Option Node × Nat
  | 0, _, _, node => (some node, 0)
  | left + 1, l, tree, node =>
    if valid : l < 5 then
      layerResult (layerOutcome h sig left (l + 1)) (verifyLayerStepF h sig ⟨l, valid⟩ tree node)
    else (none, 0)

private theorem layerOutcome_none (h : Hash) (sig : Sig) (left : Nat) (l : Fin 5)
    (tree : Word) (root : Node) (stop : verifyLayerStepF h sig l tree root = none) :
    layerOutcome h sig (left + 1) l.val tree root = (none, 1) := by
  change (if p : l.val < 5 then layerResult (layerOutcome h sig left (l.val + 1))
    (verifyLayerStepF h sig ⟨l.val, p⟩ tree root) else (none, 0)) = _
  exact (dif_pos l.isLt).trans (congrArg (layerResult (layerOutcome h sig left (l.val + 1))) stop)

private theorem layerOutcome_some (h : Hash) (sig : Sig) (left : Nat) (l : Fin 5)
    (tree : Word) (root : Node) (nextTree : Word) (nextRoot : Node)
    (step : verifyLayerStepF h sig l tree root = some (nextTree, nextRoot)) :
    layerOutcome h sig (left + 1) l.val tree root =
      let tail := layerOutcome h sig left (l.val + 1) nextTree nextRoot
      (tail.1, 673 + tail.2) := by
  change (if p : l.val < 5 then layerResult (layerOutcome h sig left (l.val + 1))
    (verifyLayerStepF h sig ⟨l.val, p⟩ tree root) else (none, 0)) = _
  exact (dif_pos l.isLt).trans (congrArg (layerResult (layerOutcome h sig left (l.val + 1))) step)

private theorem layerOutcome_spec (h : Hash) (sig : Sig) (tree : Word) (root : Node) :
    layerOutcome h sig 5 0 tree root =
      (verifyAllLayersF h sig tree root, verifyLayersCallsF h sig tree root) := by
  cases h0 : verifyLayerStepF h sig 0 tree root with
  | none =>
    rw [show layerOutcome h sig 5 0 tree root = (none, 1) from
        layerOutcome_none h sig 4 (0 : Fin 5) tree root h0]
    simp only [verifyAllLayersF, verifyLayersCallsF, h0]
  | some pair0 =>
    obtain ⟨tree1, root1⟩ := pair0
    rw [show layerOutcome h sig 5 0 tree root =
        (let tail := layerOutcome h sig 4 1 tree1 root1; (tail.1, 673 + tail.2)) from
        layerOutcome_some h sig 4 (0 : Fin 5) tree root tree1 root1 h0]
    cases h1 : verifyLayerStepF h sig 1 tree1 root1 with
    | none =>
      rw [show layerOutcome h sig 4 1 tree1 root1 = (none, 1) from
          layerOutcome_none h sig 3 (1 : Fin 5) tree1 root1 h1]
      simp only [verifyAllLayersF, verifyLayersCallsF, h0, h1]
    | some pair1 =>
      obtain ⟨tree2, root2⟩ := pair1
      rw [show layerOutcome h sig 4 1 tree1 root1 =
          (let tail := layerOutcome h sig 3 2 tree2 root2; (tail.1, 673 + tail.2)) from
          layerOutcome_some h sig 3 (1 : Fin 5) tree1 root1 tree2 root2 h1]
      cases h2 : verifyLayerStepF h sig 2 tree2 root2 with
      | none =>
        rw [show layerOutcome h sig 3 2 tree2 root2 = (none, 1) from
            layerOutcome_none h sig 2 (2 : Fin 5) tree2 root2 h2]
        simp only [verifyAllLayersF, verifyLayersCallsF, h0, h1, h2]
      | some pair2 =>
        obtain ⟨tree3, root3⟩ := pair2
        rw [show layerOutcome h sig 3 2 tree2 root2 =
            (let tail := layerOutcome h sig 2 3 tree3 root3; (tail.1, 673 + tail.2)) from
            layerOutcome_some h sig 2 (2 : Fin 5) tree2 root2 tree3 root3 h2]
        cases h3 : verifyLayerStepF h sig 3 tree3 root3 with
        | none =>
          rw [show layerOutcome h sig 2 3 tree3 root3 = (none, 1) from
              layerOutcome_none h sig 1 (3 : Fin 5) tree3 root3 h3]
          simp only [verifyAllLayersF, verifyLayersCallsF, h0, h1, h2, h3]
        | some pair3 =>
          obtain ⟨tree4, root4⟩ := pair3
          rw [show layerOutcome h sig 2 3 tree3 root3 =
              (let tail := layerOutcome h sig 1 4 tree4 root4; (tail.1, 673 + tail.2)) from
              layerOutcome_some h sig 1 (3 : Fin 5) tree3 root3 tree4 root4 h3]
          cases h4 : verifyLayerStepF h sig 4 tree4 root4 with
          | none =>
            rw [show layerOutcome h sig 1 4 tree4 root4 = (none, 1) from
                layerOutcome_none h sig 0 (4 : Fin 5) tree4 root4 h4]
            simp only [verifyAllLayersF, verifyLayersCallsF, h0, h1, h2, h3, h4]
          | some pair4 =>
            obtain ⟨tree5, root5⟩ := pair4
            rw [show layerOutcome h sig 1 4 tree4 root4 =
                (let tail := layerOutcome h sig 0 5 tree5 root5; (tail.1, 673 + tail.2)) from
                layerOutcome_some h sig 0 (4 : Fin 5) tree4 root4 tree5 root5 h4]
            simp only [layerOutcome, verifyAllLayersF, verifyLayersCallsF, h0, h1, h2, h3, h4, Nat.add_zero]

private theorem raw_pk (msg : Message) (pk : PublicKey) (sig : Bytes 4602) :
    nodeAt (loaded msg pk sig) 0x20 = unpackNode pk := by
  exact Prod.ext (publicKey_word msg pk sig ⟨0, by decide⟩)
    (publicKey_word msg pk sig ⟨1, by decide⟩)

private theorem publicKey_preserved {s t : MachineState} {pk : PublicKey}
    (mem : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a)
    (h : nodeAt s 0x20 = unpackNode pk) : nodeAt t 0x20 = unpackNode pk :=
  (Prod.ext (mem _ (by decide)) (mem _ (by decide))).trans h

private theorem compareRoot_exitCode (s : MachineState) (pk : PublicKey) (root : Node)
    (regs : (s.getReg .x14, s.getReg .x15) = root)
    (mem : nodeAt s 0x20 = unpackNode pk) :
    ((compareRoot.res.toState s).getReg .x10 = 0) ↔ root = unpackNode pk := by
  change ((s.getMem 0x20 ^^^ s.getReg .x14) ||| (s.getMem 0x28 ^^^ s.getReg .x15)) = 0 ↔ _
  rw [compareRoot_test, regs]
  exact Iff.of_eq (congrArg (fun p => root = p) mem)

private theorem verifyLayersTrace (answer : Tape) (i l left : Nat) (count : l + left = 5)
    (s : MachineState) (tree : Word) (root : Node) (head : LayerCursor s l tree root) :
    ∃ k c b q t, k ≤ 12000 * left + 6 ∧ c ≤ 100000 * left + 6 ∧ b ≤ 678 * left ∧
      Trace image answer i s k c b q t ∧
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧
      (∀ (h : Hash) (sig : Bytes 4602) (pk : PublicKey), answer = (fun _ => h) →
        SignatureMemory s sig → nodeAt s 0x20 = unpackNode pk →
        q = (layerOutcome h (decodeSig sig) left l tree root).2 ∧
        (t.getReg .x10 = 0 ↔ (layerOutcome h (decodeSig sig) left l tree root).1 = some (unpackNode pk))) := by
  induction left generalizing i l s tree root with
  | zero =>
      have pc : s.pc = 0x14c4 := head.pc.trans (if_neg (by omega))
      let t := compareRoot.res.toState s
      have step : Steps image s 6 6 t :=
        path_steps compareRoot trivial (pc ▸ SymState.init_toState s)
      refine ⟨6, 6, 0, 0, t, by decide, by decide, by decide,
        Trace.ordinary step (.empty _ _), path_ecall compareRoot trivial rfl, rfl, ?_⟩
      intro h sig pk _ _ mem
      exact ⟨rfl, (compareRoot_exitCode s pk root (Prod.ext head.rootLo head.rootHi) mem).trans
        ⟨fun h => congrArg some h, Option.some.inj⟩⟩
  | succ left ih =>
      let ix : Fin 5 := ⟨l, by omega⟩
      obtain ⟨k, c, b, q, mid, outcome, hk, hc, path, next, mem, correct⟩ :=
        verifyLayerTrace answer i s ix tree root head
      cases outcome with
      | none =>
          obtain ⟨pc, rfl, rfl⟩ := next
          let t := reject.res.toState mid
          have step : Steps image mid 2 2 t :=
            path_steps reject trivial (pc ▸ SymState.init_toState mid)
          have all := path.trans (Trace.ordinary step (Trace.empty (image := image) (answer := answer) (i + 1) t))
          refine ⟨_, _, _, _, t, by omega, by omega, by omega, all, path_ecall reject trivial rfl, rfl, ?_⟩
          intro h sig pk ha hsig _
          have eq := correct h sig ha hsig
          have outcome := layerOutcome_none h (decodeSig sig) left ix tree root eq.symm
          refine ⟨(congrArg Prod.snd outcome).symm, ?_⟩
          constructor
          · intro h
            exact False.elim ((by decide : (1#64) ≠ 0) h)
          · intro h
            have bad : (none : Option Node) = some (unpackNode pk) := (congrArg Prod.fst outcome).symm.trans h
            cases bad
      | some state =>
          obtain ⟨newTree, newRoot⟩ := state
          obtain ⟨advanced, rfl, rfl⟩ := next
          obtain ⟨k', c', b', q', t, hk', hc', hb', suffix, ecall, halt, tail⟩ :=
            ih (i + 673) (l + 1) (by omega) mid newTree newRoot advanced
          refine ⟨_, _, _, _, t, by omega, by omega, by omega, path.trans suffix, ecall, halt, ?_⟩
          intro h sig pk ha hsig hpk
          obtain ⟨ct, accepted⟩ := tail h sig pk ha (signature_preserved (by decide) mem hsig)
            (publicKey_preserved mem hpk)
          have eq := correct h sig ha hsig
          have outcome := layerOutcome_some h (decodeSig sig) left ix tree root newTree newRoot eq.symm
          refine ⟨(congrArg (673 + ·) ct).trans (congrArg Prod.snd outcome).symm, ?_⟩
          exact accepted.trans (Iff.of_eq
            (congrArg (fun p : Option Node × Nat => p.1 = some (unpackNode pk)) outcome).symm)

private theorem spec_calls_with_fors (h : Hash) (msg : Message) (sig : Sig)
    (hpow : Spec.powField (h (reqHMsg sig.rand msg)) = 0#16) :
    let dig := h (reqHMsg sig.rand msg)
    138 + verifyLayersCallsF h sig (parseDigest dig).1 (specForsRoot h dig sig) =
      verifyCallsF h msg sig := by
  unfold verifyCallsF
  dsimp only
  rw [if_neg (not_not.mpr hpow)]

private theorem verifies_root (result : Option Node) (target : Node) :
    result = some target ↔
      (match result with | some r => decide (r = target) | none => false) = true := by
  cases result <;> simp

section

attribute [local irreducible] verifyAllLayersF verifyLayersCallsF verifyLayerStepF layerOutcome

private theorem spec_accept_with_fors (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig)
    (hpow : Spec.powField (h (reqHMsg sig.rand msg)) = 0#16) :
    let dig := h (reqHMsg sig.rand msg)
    verifyAllLayersF h sig (parseDigest dig).1 (specForsRoot h dig sig) = some (unpackNode pk) ↔
      v1VerifyStructF h msg pk sig = true := by
  let dig := h (reqHMsg sig.rand msg)
  let result := verifyAllLayersF h sig (parseDigest dig).1 (specForsRoot h dig sig)
  unfold v1VerifyStructF
  dsimp only
  rw [if_neg (not_not.mpr hpow)]
  change result = some (unpackNode pk) ↔
    (match result with | some r => decide (r = unpackNode pk) | none => false) = true
  exact verifies_root result (unpackNode pk)

private theorem finish_spec (answer : Tape) (h : Hash) (msg : Message) (pk : PublicKey)
    (structured : Sig) (root : Node) (exitCode : Word) (q : Nat)
    (ha : answer = (fun _ => h))
    (hpow : Spec.powField (h (reqHMsg structured.rand msg)) = 0#16)
    (rootEq : root = specForsRoot h (answer 0 (reqHMsg structured.rand msg)) structured)
    (calls : q = (layerOutcome h structured 5 0 (parseDigest (answer 0 (reqHMsg structured.rand msg))).1 root).2)
    (code : exitCode = 0 ↔
       (layerOutcome h structured 5 0 (parseDigest (answer 0 (reqHMsg structured.rand msg))).1 root).1 =
         some (unpackNode pk)) :
    138 + q = verifyCallsF h msg structured ∧
      (exitCode = 0 ↔ v1VerifyStructF h msg pk structured = true) := by
  let digest := h (reqHMsg structured.rand msg)
  let taddr := (parseDigest digest).1
  let child := specForsRoot h digest structured
  have dEq : answer 0 (reqHMsg structured.rand msg) = digest :=
    congrArg (fun a : Tape => a 0 (reqHMsg structured.rand msg)) ha
  have tEq : (parseDigest (answer 0 (reqHMsg structured.rand msg))).1 = taddr :=
    congrArg (fun d : BitVec 256 => (parseDigest d).1) dEq
  have rEq : root = child := rootEq.trans (congrArg (fun d => specForsRoot h d structured) dEq)
  have outEq : layerOutcome h structured 5 0
      (parseDigest (answer 0 (reqHMsg structured.rand msg))).1 root =
      (verifyAllLayersF h structured taddr child, verifyLayersCallsF h structured taddr child) :=
    (congrArg (fun t => layerOutcome h structured 5 0 t root) tEq).trans
      ((congrArg (layerOutcome h structured 5 0 taddr) rEq).trans
        (layerOutcome_spec h structured taddr child))
  have accepted : exitCode = 0 ↔ verifyAllLayersF h structured taddr child = some (unpackNode pk) :=
    code.trans (Iff.of_eq (congrArg (fun x : Option Node × Nat => x.1 = some (unpackNode pk)) outEq))
  have evaluated : q = verifyLayersCallsF h structured taddr child :=
    calls.trans (congrArg Prod.snd outEq)
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun n : Nat => 138 + n) evaluated).trans
      (spec_calls_with_fors h msg structured hpow)
  · exact accepted.trans (spec_accept_with_fors h msg pk structured hpow)

end

private theorem verify_trace (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Bytes 4602) :
    ∃ k c b q t, k < 65000 ∧ c < 650000 ∧ b ≤ 3530 ∧
      Trace image answer 0 (loaded msg pk sig) k c b q t ∧
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧
      (∀ h : Hash, answer = (fun _ => h) →
        q = verifyCallsF h msg (decodeSig sig) ∧
        (t.getReg .x10 = 0 ↔ v1VerifyStructF h msg pk (decodeSig sig) = true)) := by
  let digest := answer 0 (reqHMsg (decodeSig sig).rand msg)
  by_cases hpow : Spec.powField digest = 0#16
  · obtain ⟨k, mid, root, hk, fors, head, preserved, rootSpec⟩ := verifyFORS answer msg pk sig hpow
    obtain ⟨k', c', b', q', t, steps, cycles, blocks, layers, ecall, halt, spec⟩ :=
      verifyLayersTrace answer 138 0 5 (by decide) mid _ root head
    refine ⟨_, _, _, _, t, by omega, by omega, by omega, fors.trans layers, ecall, halt, ?_⟩
    intro h ha
    have hdig : digest = h (reqHMsg (decodeSig sig).rand msg) := congrArg (fun a : Tape => a 0 _) ha
    have hpow' : Spec.powField (h (reqHMsg (decodeSig sig).rand msg)) = 0#16 := hdig ▸ hpow
    have sigMemory : SignatureMemory mid sig :=
      signature_preserved (by decide) preserved (signature_word msg pk sig)
    obtain ⟨calls, code⟩ := spec h sig pk ha sigMemory (publicKey_preserved preserved (raw_pk msg pk sig))
    exact finish_spec answer h msg pk (decodeSig sig) root (t.getReg .x10) q' ha hpow' (rootSpec h ha) calls code
  · obtain ⟨u, path, hpc⟩ := message_pow_reject answer msg pk sig hpow
    have rej := path_steps reject trivial (hpc ▸ SymState.init_toState u)
    have ecall := path_ecall reject (s := u) trivial rfl
    refine ⟨28, 157, 1, 1, reject.res.toState u, by decide, by decide, by decide,
      path.trans (Trace.ordinary rej (.empty _ _)), ecall, rfl, ?_⟩
    intro h ha
    have hdig : digest = h (reqHMsg (decodeSig sig).rand msg) := congrArg (fun a : Tape => a 0 _) ha
    have hpow' : Spec.powField (h (reqHMsg (decodeSig sig).rand msg)) ≠ 0#16 := hdig ▸ hpow
    constructor
    · unfold verifyCallsF; dsimp only; rw [if_pos hpow']
    · unfold v1VerifyStructF; dsimp only; rw [if_pos hpow']
      exact ⟨fun h1 => by cases h1, fun h1 => by cases h1⟩

private theorem verify_summary (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 4602) :
    let p := Images.submission.run .verify (msg, pk, sig)
    (evalWithAnswerFn h p).output =
      (if v1VerifyStructF h msg pk (decodeSig sig) then some () else none) ∧
    Spec.hashCalls h p = verifyCallsF h msg (decodeSig sig) ∧
    (evalWithAnswerFn h p).cycles ≤ 650000 ∧ (evalWithAnswerFn h p).compressions ≤ 3530 := by
  obtain ⟨k, c, b, q, t, hk, hc, hb, path, ecall, halt, spec⟩ := verify_trace (fun _ => h) msg pk sig
  obtain ⟨count, valid⟩ := spec h rfl
  let fuel := CYCLE_LIMIT - k - 1
  have split : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have ev := path.evaluate (fuel + 1)
  rw [split, execute_halt fuel ecall halt] at ev
  dsimp only
  unfold Submission.run
  simp only [evalWithAnswerFn_bind, Spec.hashCalls_bind]
  change evalWithAnswerFn h (execute (Images.submission.image .verify) CYCLE_LIMIT
    (initialState Images.submission .verify (msg, pk, sig))) = _ ∧
    Spec.hashCalls h (execute (Images.submission.image .verify) CYCLE_LIMIT
      (initialState Images.submission .verify (msg, pk, sig))) = _ at ev
  rw [ev.1, ev.2]
  refine ⟨?_, ?_, by change c + 1 ≤ 650000; omega, by change b + 0 ≤ 3530; omega⟩
  · change (if (if t.getReg .x10 = 0 then Exit.success else Exit.failure) = Exit.success
      then some () else none) = _
    by_cases htrue : v1VerifyStructF h msg pk (decodeSig sig) = true
    · rw [if_pos (valid.mpr htrue), if_pos rfl, if_pos htrue]
    · rw [if_neg (fun x => htrue (valid.mp x)), if_neg (by decide : Exit.failure ≠ Exit.success),
        if_neg htrue]
  · simp only [Spec.hashCalls_pure, Nat.add_zero, count]

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 4602) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if Spec.v1VerifyStructF h msg pk (Spec.decodeSig sig) then some () else none :=
  (verify_summary h msg pk sig).1

theorem verify_cycles (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).cycles ≤ 650000 := by
  rcases input with ⟨msg, pk, sig⟩
  exact (verify_summary h msg pk sig).2.2.1

theorem verify_compressions (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 3530 := by
  rcases input with ⟨msg, pk, sig⟩
  exact (verify_summary h msg pk sig).2.2.2

theorem verify_calls (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 4602) :
    Spec.verifyCallsF h msg (Spec.decodeSig sig) ≤
      Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  (verify_summary h msg pk sig).2.1.ge


theorem verify_queries_bounded (input : Input Images.submission.sizes .verify) :
    Spec.AllQueriesBounded (Images.submission.run .verify input) := by
  rcases input with ⟨msg, pk, sig⟩
  unfold Submission.run
  apply Spec.allQueriesBounded_bind _ (fun _ => Spec.allQueriesBounded_pure _)
  apply allQueriesBounded_of_tapes _ 0
  intro answer
  obtain ⟨k, c, b, q, t, hk, _, _, path, ecall, halt, _⟩ := verify_trace answer msg pk sig
  let fuel := CYCLE_LIMIT - k - 1
  have split : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  rw [← split]
  apply path.boundedOn
  rw [execute_halt fuel ecall halt]
  rfl

end ShrincsGolfCandidate.V1.VerifyRefinement

