import ShrincsGolfCandidate.V3.VerifyUnrank
import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.VerifyWire
import ShrincsGolfCandidate.V3.RetryTrace
import ShrincsGolfCandidate.V3.RetryMachine
import ShrincsGolfCandidate.V3.WireFields

namespace ShrincsGolfCandidate.V3.VerifyInput

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Spec BgsCode VerifyUnrank

set_option maxRecDepth 24000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

abbrev loaded (msg : Message) (pk : PublicKey) (sig : Bytes 2942) : MachineState :=
  initialState Images.expandedSubmission .verify (msg, pk, sig)

private def withMessage (msg : Message) : MachineState :=
  initialMachine.writeBytesAsWords 0x30 (bytes msg)

private def withPublicKey (msg : Message) (pk : PublicKey) : MachineState :=
  (withMessage msg).writeBytesAsWords 0x20 (bytes pk)

theorem loaded_pc (msg : Message) (pk : PublicKey) (sig : Bytes 2942) :
    (loaded msg pk sig).pc = 0x1000 :=
  initialState_pc Images.expandedSubmission .verify (msg, pk, sig)

private theorem loaded_memory (msg : Message) (pk : PublicKey) (sig : Bytes 2942) (addr : Word) :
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

private theorem loaded_word1 (msg : Message) (pk : PublicKey) (sig : Bytes 2942) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 0x2008) = 0 := by
  have hsig : 0x80 + 8 * (bytes sig).length < 2 ^ 64 := by
    rw [bytes_length]
    decide
  have hpk : 0x20 + 8 * (bytes pk).length < 2 ^ 64 := by
    rw [bytes_length]
    decide
  have hmsg : 0x30 + 8 * (bytes msg).length < 2 ^ 64 := by
    rw [bytes_length]
    decide
  rw [loaded_memory]
  refine (written_frame _ _ 0x80 0x2008 hsig (by decide) (Or.inr (by rw [bytes_length]; decide))).trans ?_
  refine (written_frame _ _ 0x20 0x2008 hpk (by decide) (Or.inr (by rw [bytes_length]; decide))).trans ?_
  refine (written_frame _ _ 0x30 0x2008 hmsg (by decide) (Or.inr (by rw [bytes_length]; decide))).trans ?_
  rfl

theorem signature_word (msg : Message) (pk : PublicKey) (sig : Bytes 2942) (off : Nat)
    (align : off % 8 = 0) (inside : off < 2942) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 (0x80 + off)) = sig.extractLsb' (8 * off) 64 := by
  rw [loaded_memory]
  exact written_value 2942 sig 0x80 off _ (by decide) align inside

theorem message_word (msg : Message) (pk : PublicKey) (sig : Bytes 2942) (i : Fin 4) :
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

theorem publicKey_word (msg : Message) (pk : PublicKey) (sig : Bytes 2942) (i : Fin 2) :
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

private theorem not_decide_branch (p : Prop) [Decidable p] (yes no : Word) :
    (if !decide p then no else yes) = (if p then yes else no) := by
  by_cases h : p <;> simp [h]

shrincs_block messageRequest := pathRun {} Images.coreVerifyImage 0 180 0x1000 SymState.init
shrincs_block reject := pathRun {} image 0 3 0x1af4 SymState.init

theorem message_input_frame (s : MachineState) (a : Word) (ha : a.toNat < 0x2000) :
    (messageRequest.res.toState s).getMem a = s.getMem a :=
  result_frame_outside_constants messageRequest.res s 0x2000 0x2430 a (Or.inl ha) (by decide)

theorem halt_reject (s : MachineState) (pc : s.pc = 0x1af4) :
    let t := reject.res.toState s
    Steps image s 2 2 t ∧ fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 1 :=
  ⟨path_steps reject trivial (init_entry s pc), path_ecall reject trivial rfl, rfl, rfl⟩

/-- A field of a 64-bit word, zero-extended back to one word. -/
def sliceWord (w : Word) (start width : Nat) : Word := (w.extractLsb' start width).zeroExtend 64

theorem sliceWord_ofNat (w : Word) (k n : Nat) :
    sliceWord w k n = BitVec.ofNat 64 (w.extractLsb' k n).toNat := by
  exact (BitVec.ofNat_toNat 64 _).symm

theorem sliceWord_mask (w : Word) (k n : Nat) (hn : n ≤ 64) :
    (w >>> k) &&& BitVec.ofNat 64 (2 ^ n - 1) = sliceWord w k n := by
  apply BitVec.eq_of_toNat_eq
  have mask : 2 ^ n - 1 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) hn)
  rw [sliceWord_ofNat, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt mask, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) hn))]

theorem sliceWord_shift (w : Word) (k : Nat) (hk : k ≤ 64) :
    w >>> k = sliceWord w k (64 - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [sliceWord_ofNat, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  have b : w.toNat >>> k < 2 ^ (64 - k) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show 64 - k + k = 64 by omega]
    exact w.isLt
  rw [Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt (lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))]

private theorem lowBits (w : Word) (k : Nat) (hk : k ≤ 64) :
    ((w <<< k) >>> k).toNat = w.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  simp

private theorem andSlice (w : Word) (n : Nat) (hn : n ≤ 64) :
    w &&& BitVec.ofNat 64 (2 ^ n - 1) = sliceWord w 0 n := by
  simpa only [BitVec.ushiftRight_zero] using sliceWord_mask w 0 n hn

private theorem lowBits_slice (w : Word) (k : Nat) (hk : k ≤ 64) :
    (w <<< k) >>> k = sliceWord w 0 (64 - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [lowBits _ _ hk, sliceWord_ofNat, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  change w.toNat % 2 ^ (64 - k) = (w.toNat % 2 ^ (64 - k)) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))]

private theorem appendWords {hi lo : Nat} (a : BitVec hi) (b : BitVec lo) (fit : lo + hi ≤ 64) :
    b.zeroExtend 64 ||| (a.zeroExtend 64 <<< lo) = BitVec.ofNat 64 (a ++ b).toNat := by
  have ha : a.zeroExtend 64 = BitVec.ofNat 64 a.toNat := (BitVec.ofNat_toNat 64 _).symm
  have hb : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := (BitVec.ofNat_toNat 64 _).symm
  rw [ha, hb, word_or_shift _ _ _ b.isLt]
  · simp only [BitVec.toNat_append, Nat.shiftLeft_eq]
    rw [Nat.mul_comm a.toNat, ← Nat.two_pow_add_eq_or_of_lt b.isLt, Nat.add_comm]
  · have h := (a ++ b).isLt
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm a.toNat, ← Nat.two_pow_add_eq_or_of_lt b.isLt, Nat.add_comm] at h
    rw [Nat.mul_comm (2 ^ lo) a.toNat] at h
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega : hi + lo ≤ 64))

private theorem tail0 (msg : Message) (pk : PublicKey) (sig : Bytes 2942) :
    (loaded msg pk sig).getMem 0xbe0 = sig.extractLsb' (8 * 2912) 64 :=
  signature_word msg pk sig 2912 (by decide) (by decide)

private theorem tail1 (msg : Message) (pk : PublicKey) (sig : Bytes 2942) :
    (loaded msg pk sig).getMem 0xbe8 = sig.extractLsb' (8 * 2920) 64 :=
  signature_word msg pk sig 2920 (by decide) (by decide)

private theorem tail2 (msg : Message) (pk : PublicKey) (sig : Bytes 2942) :
    (loaded msg pk sig).getMem 0xbf0 = sig.extractLsb' (8 * 2928) 64 :=
  signature_word msg pk sig 2928 (by decide) (by decide)

private theorem tail3 (msg : Message) (pk : PublicKey) (sig : Bytes 2942) :
    (loaded msg pk sig).getMem 0xbf8 = sig.extractLsb' (8 * 2936) 64 :=
  signature_word msg pk sig 2936 (by decide) (by decide)


private theorem counter_actual (msg : Message) (pk : PublicKey) (w : Short) (i : Fin 5) :
    let s := loaded msg pk w
    VerifyWire.counterWord (s.getMem 0xbe0) (s.getMem 0xbe8) (s.getMem 0xbf0) (s.getMem 0xbf8) i =
      BitVec.ofNat 64 (counterAt (decodeSig w) i) := by
  dsimp only
  rw [tail0, tail1, tail2, tail3, VerifyWire.counter_value, VerifyWire.fields_wire]
  change BitVec.ofNat 64 (groupSize i * groupIndex w i) = _
  rw [decodeSig, restore_counter, Nat.zero_mod, Nat.add_zero]

def fullCtr (s : MachineState) : Word :=
  VerifyWire.counterWord (s.getMem 0xbe0) (s.getMem 0xbe8) (s.getMem 0xbf0) (s.getMem 0xbf8) 0

private def CountersMatch (s : MachineState) (p : Sig) :=
  ∀ i, VerifyWire.counterWord (s.getMem 0xbe0) (s.getMem 0xbe8) (s.getMem 0xbf0) (s.getMem 0xbf8) i =
    BitVec.ofNat 64 (counterAt p i)

private theorem first_of_match (s : MachineState) (p : Sig) (h : CountersMatch s p) :
    fullCtr s = BitVec.ofNat 64 p.ctrFts.toNat := h 0

theorem fullCtr_value (msg : Message) (pk : PublicKey) (sig : Short) :
    fullCtr (loaded msg pk sig) = BitVec.ofNat 64 (decodeSig sig).ctrFts.toNat :=
  first_of_match (loaded msg pk sig) (decodeSig sig) (counter_actual msg pk sig)

theorem decoded_rand (sig : Short) : (decodeSig sig).rand =
    (sig.extractLsb' 0 64, sig.extractLsb' 64 64) :=
  Prod.ext (CounterWire.unpack_low sig _ 0 64 (by decide)) (CounterWire.unpack_low sig _ 64 64 (by decide))

theorem hmsgHeader (ctr : BitVec 25) :
    (BitVec.ofNat 64 ctr.toNat <<< 8) ||| 3 = w0HMsg ctr.toNat := by
  have b : ctr.toNat < 2 ^ 25 := ctr.isLt
  rw [BitVec.or_comm]
  change BitVec.ofNat 64 3 ||| (BitVec.ofNat 64 ctr.toNat <<< 8) = _
  rw [word_or_shift _ _ _ (by decide) (lt_trans (show 3 + ctr.toNat * 2 ^ 8 < 2 ^ 34 by omega) (by decide))]
  unfold w0HMsg
  rw [Nat.mod_eq_of_lt b, Nat.mul_comm ctr.toNat]

private theorem message_words (s : MachineState) :
    hashInput (messageRequest.res.toState s) =
      qBlock1 ((fullCtr s <<< 8) ||| 3) (s.getMem 0x2008) (s.getMem 0x80) (s.getMem 0x88)
        (s.getMem 0x30) (s.getMem 0x38) (s.getMem 0x40) (s.getMem 0x48) := by
  rw [hashInput_block1 _ rfl rfl]
  rfl

theorem message_packet (msg : Message) (pk : PublicKey) (sig : Bytes 2942) :
    hashInput (messageRequest.res.toState (loaded msg pk sig)) =
      reqHMsg (decodeSig sig).ctrFts.toNat (decodeSig sig).rand msg := by
  let s := loaded msg pk sig
  have sr0 : s.getMem 0x80 = sig.extractLsb' 0 64 := signature_word msg pk sig 0 (by decide) (by decide)
  have sr1 : s.getMem 0x88 = sig.extractLsb' 64 64 := signature_word msg pk sig 8 (by decide) (by decide)
  have wm0 : s.getMem 0x30 = msg.extractLsb' 0 64 := message_word msg pk sig 0
  have wm1 : s.getMem 0x38 = msg.extractLsb' 64 64 := message_word msg pk sig 1
  have wm2 : s.getMem 0x40 = msg.extractLsb' 128 64 := message_word msg pk sig 2
  have wm3 : s.getMem 0x48 = msg.extractLsb' 192 64 := message_word msg pk sig 3
  rw [decoded_rand]
  refine (message_words s).trans (qBlock1_congr ?_ (loaded_word1 msg pk sig) sr0 sr1 wm0 wm1 wm2 wm3)
  exact (congrArg (fun w : Word => (w <<< (8 : Nat)) ||| 3) (fullCtr_value msg pk sig)).trans (hmsgHeader _)

/-- The WOTS top-bit masks retain exactly the fields of the signature tail. -/
def signatureWotsMask {n : Nat} (sig : Bytes n) (l : Fin 4) : Word :=
  if l.val = 0 then sliceWord (sig.extractLsb' (8 * 2912) 64) 0 21
  else if l.val = 1 then sliceWord (sig.extractLsb' (8 * 2920) 64) 0 22
  else if l.val = 2 then sliceWord (sig.extractLsb' (8 * 2912) 64) 21 20
  else sliceWord (sig.extractLsb' (8 * 2920) 64) 22 22

def signatureFtsMask {n : Nat} (sig : Bytes n) : Word := sliceWord (sig.extractLsb' (8 * 2936) 64) 0 55

def shortFtsMask (w : Short) : Word := (w.extractLsb' 23481 55).setWidth 64

theorem message_masks (msg : Message) (pk : PublicKey) (sig : Bytes 2942) :
    let t := messageRequest.res.toState (loaded msg pk sig)
    t.getMem 0x2408 = shortFtsMask sig ∧
    ∀ l : Fin 4, t.getMem (BitVec.ofNat 64 (0x2410 + 8 * l.val)) = signatureWotsMask sig l := by
  intro t
  refine ⟨?_, ?_⟩
  · change ((loaded msg pk sig).getMem 0xbf0 >>> (57 : Nat)) |||
          ((loaded msg pk sig).getMem 0xbf8 <<< (7 : Nat)) = shortFtsMask sig
    rw [tail2, tail3]
    exact VerifyWire.forest_value sig
  · intro l
    fin_cases l
    · change (loaded msg pk sig).getMem 0xbe0 &&& BitVec.ofNat 64 (2 ^ 21 - 1) = _
      rw [tail0, andSlice _ 21 (by decide)]
      rfl
    · change (loaded msg pk sig).getMem 0xbe8 &&& BitVec.ofNat 64 (2 ^ 22 - 1) = _
      rw [tail1, andSlice _ 22 (by decide)]
      rfl
    · change ((loaded msg pk sig).getMem 0xbe0 >>> (21 : Nat)) &&& BitVec.ofNat 64 (2 ^ 20 - 1) = _
      rw [tail0, sliceWord_mask _ 21 20 (by decide)]
      rfl
    · change ((loaded msg pk sig).getMem 0xbe8 >>> (22 : Nat)) &&& BitVec.ofNat 64 (2 ^ 22 - 1) = _
      rw [tail1, sliceWord_mask _ 22 22 (by decide)]
      rfl


private theorem fields_of_match (s : MachineState) (p : Sig) (h : CountersMatch s p) (l : Fin 4) :
    (messageRequest.res.toState s).getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) =
      BitVec.ofNat 64 (p.ht l).ctr.toNat := by
  fin_cases l
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4

theorem message_counters (msg : Message) (pk : PublicKey) (sig : Short) (l : Fin 4) :
    let s := loaded msg pk sig
    (messageRequest.res.toState s).getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) =
      BitVec.ofNat 64 ((decodeSig sig).ht l).ctr.toNat :=
  fields_of_match (loaded msg pk sig) (decodeSig sig) (counter_actual msg pk sig) l

shrincs_block checkWord0 := symRunAux {} (Images.verifyCode.drop 63) 0x10fc 6 (pin SymState.init .x3 0x2200)
shrincs_block checkIndex := symRunAux {} (Images.verifyCode.drop 69) 0x1114 4 SymState.init
shrincs_block checkWord2 := symRunAux {} (Images.verifyCode.drop 73) 0x1124 10 (pin SymState.init .x3 0x2200)
shrincs_block checkWord3 := symRunAux {} (Images.verifyCode.drop 83) 0x114c 10 (pin SymState.init .x3 0x2200)

private theorem extractMasked (w : Word) (k n : Nat) (hn : n ≤ 64) :
    ((w >>> k) &&& BitVec.ofNat 64 (2 ^ n - 1)).toNat = (w.toNat / 2 ^ k) % 2 ^ n := by
  have mask : 2 ^ n - 1 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) hn)
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private theorem hmsgAccept_iff (digest : BitVec 256) :
    hmsgAccept digest = true ↔
      (((digest.extractLsb' 0 64).toNat % 2 ^ 32 < BGS_DELTA ∧
        ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 384) ∧
        (digest.extractLsb' 128 64).toNat % 2 ^ 52 < BGS_N6_4) ∧
      (digest.extractLsb' 192 64).toNat % 2 ^ 51 < BGS_N6_3_N5 := by
  dsimp only [hmsgAccept]
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]

structure DigestWords (s : MachineState) (digest : BitVec 256) : Prop where
  word0 : s.getReg .x5 = digest.extractLsb' 0 64
  word1 : s.getReg .x6 = digest.extractLsb' 64 64
  word2 : (s.getReg .x28).toNat = (digest.extractLsb' 128 64).toNat % 2 ^ 52
  word3 : (s.getReg .x29).toNat = (digest.extractLsb' 192 64).toNat % 2 ^ 51
  idx3 : (s.getReg .x12).toNat = ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512

/-- The four acceptance branches leave the digest words and partial-tree index ready for decoding. -/
theorem hmsg_checks (s : MachineState) (digest : BitVec 256)
    (pc : s.pc = 0x10f8) (target : s.getReg .x12 = 0x2220) (gp : s.getReg .x3 = 0x2200) :
    ∃ k t, k ≤ 32 ∧ Steps image (writeHash s digest) k k t ∧
      t.pc = (if hmsgAccept digest then 0x1174 else 0x1070) ∧
      (∀ a : Word, t.getMem a = (writeHash s digest).getMem a) ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x16 = s.getReg .x16 ∧
      (hmsgAccept digest = true → DigestWords t digest) := by
  let after := writeHash s digest
  let t0 := checkWord0.res.toState after
  have apc : after.pc = 0x10fc := by change s.pc + 4 = _; rw [pc]; rfl
  have b0 : Steps image after 6 6 t0 := block_steps checkWord0
    (codeAt_drop image 0x10fc 63 rfl (by decide)) trivial (pin_entry (init_entry after apc) ((writeHash_reg s digest .x3).trans gp))
  have ws (a : Word) := writeHash_words s digest 0x2220 target a
  have w0 : after.getMem 0x2220 = digest.extractLsb' 0 64 := by rw [ws]; rfl
  have w1 : after.getMem 0x2228 = digest.extractLsb' 64 64 := by rw [ws]; rfl
  have w2 : after.getMem 0x2230 = digest.extractLsb' 128 64 := by rw [ws]; rfl
  have w3 : after.getMem 0x2238 = digest.extractLsb' 192 64 := by rw [ws]; rfl
  have a0 : t0.pc = (if (digest.extractLsb' 0 64).toNat % 2 ^ 32 < BGS_DELTA then 0x1114 else 0x1070) := by
    change (if !decide (((after.getMem 0x2220 <<< (32 : Nat)) >>> (32 : Nat)).toNat < BGS_DELTA)
      then (0x1070 : Word) else 0x1114) = _
    rw [w0, lowBits _ 32 (by decide)]
    exact not_decide_branch _ _ _
  by_cases accept0 : (digest.extractLsb' 0 64).toNat % 2 ^ 32 < BGS_DELTA
  · let t1 := checkIndex.res.toState t0
    have path1 : Steps image t0 4 4 t1 := block_steps checkIndex
      (codeAt_drop image 0x1114 69 rfl (by decide)) trivial (init_entry t0 (a0.trans (if_pos accept0)))
    have i3 : (t1.getReg .x12).toNat = ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 := by
      change ((after.getMem 0x2220 >>> (32 : Nat)) &&& BitVec.ofNat 64 (2 ^ 9 - 1)).toNat = _
      rw [w0, extractMasked _ 32 9 (by decide)]
      rfl
    have a1 : t1.pc = (if ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 384 then 0x1124 else 0x1070) := by
      change (if !decide ((t1.getReg .x12).toNat < 384) then (0x1070 : Word) else 0x1124) = _
      rw [i3]
      exact not_decide_branch _ _ _
    by_cases accept1 : ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 384
    · let t2 := checkWord2.res.toState t1
      have path2 : Steps image t1 10 10 t2 := block_steps checkWord2
        (codeAt_drop image 0x1124 73 rfl (by decide)) trivial
        (pin_entry (init_entry t1 (a1.trans (if_pos accept1))) rfl)
      have rem2 : (t2.getReg .x28).toNat = (digest.extractLsb' 128 64).toNat % 2 ^ 52 := by
        change ((after.getMem 0x2230 <<< (12 : Nat)) >>> (12 : Nat)).toNat = _
        rw [w2, lowBits _ 12 (by decide)]
      have a2 : t2.pc = (if (digest.extractLsb' 128 64).toNat % 2 ^ 52 < BGS_N6_4 then 0x114c else 0x1070) := by
        change (if !decide ((t2.getReg .x28).toNat < BGS_N6_4) then (0x1070 : Word) else 0x114c) = _
        rw [rem2]
        exact not_decide_branch _ _ _
      by_cases accept2 : (digest.extractLsb' 128 64).toNat % 2 ^ 52 < BGS_N6_4
      · let t3 := checkWord3.res.toState t2
        have path3 : Steps image t2 10 10 t3 := block_steps checkWord3
          (codeAt_drop image 0x114c 83 rfl (by decide)) trivial
          (pin_entry (init_entry t2 (a2.trans (if_pos accept2))) rfl)
        have rem3 : (t3.getReg .x29).toNat = (digest.extractLsb' 192 64).toNat % 2 ^ 51 := by
          change ((after.getMem 0x2238 <<< (13 : Nat)) >>> (13 : Nat)).toNat = _
          rw [w3, lowBits _ 13 (by decide)]
        refine ⟨30, t3, by decide, ((b0.trans path1).trans path2).trans path3, ?_, fun _ => rfl,
          rfl, gp.symm, rfl, fun _ => ⟨w0, w1, rem2, rem3, i3⟩⟩
        change (if !decide ((t3.getReg .x29).toNat < BGS_N6_3_N5) then (0x1070 : Word) else 0x1174) = _
        rw [rem3, not_decide_branch]
        by_cases accept3 : (digest.extractLsb' 192 64).toNat % 2 ^ 51 < BGS_N6_3_N5
        · rw [if_pos accept3, if_pos ((hmsgAccept_iff digest).mpr ⟨⟨⟨accept0, accept1⟩, accept2⟩, accept3⟩)]
        · rw [if_neg accept3, if_neg (fun eq => accept3 ((hmsgAccept_iff digest).mp eq).2)]
      · have failed : ¬ hmsgAccept digest = true := fun eq => accept2 ((hmsgAccept_iff digest).mp eq).1.2
        refine ⟨20, t2, by decide, (b0.trans path1).trans path2, ?_, fun _ => rfl, rfl, gp.symm, rfl, fun eq => (failed eq).elim⟩
        rw [a2, if_neg accept2, if_neg failed]
    · have failed : ¬ hmsgAccept digest = true := fun eq => accept1 ((hmsgAccept_iff digest).mp eq).1.1.2
      refine ⟨10, t1, by decide, b0.trans path1, ?_, fun _ => rfl, rfl, gp.symm, rfl, fun eq => (failed eq).elim⟩
      rw [a1, if_neg accept1, if_neg failed]
  · have failed : ¬ hmsgAccept digest = true := fun eq => accept0 ((hmsgAccept_iff digest).mp eq).1.1.1
    refine ⟨6, t0, by decide, b0, ?_, fun _ => rfl, rfl, gp.symm, rfl, fun eq => (failed eq).elim⟩
    rw [a0, if_neg accept0, if_neg failed]

shrincs_block unpackDigest := pathRun {} image 0x120c 130 0x1174 (pin SymState.init .x3 0x2200)

structure DigestDecoded (s : MachineState) (digest : BitVec 256) : Prop where
  pc : s.pc = 0x120c
  tree : s.getReg .x8 = BitVec.ofNat 64 (decodeHMsg digest).treeIdx.val
  owner : s.getReg .x9 = BitVec.ofNat 64 (decodeHMsg digest).uIdx.val
  childLo : s.getReg .x18 = 0
  childHi : s.getReg .x19 = 0
  childTop : s.getMem 0x24d0 = 0
  roundReg : s.getReg .x20 = 7
  leaf : ∀ i : Fin 8, s.getMem (BitVec.ofNat 64 (0x2260 + 8 * i.val)) =
    BitVec.ofNat 64 ((decodeHMsg digest).leafAt i)
  codeword : ∀ i : Fin 8, s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * i.val)) =
    BitVec.ofNat 64 (codewordAt (decodeHMsg digest) i)

private theorem naturalWord (w : Word) : w = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  exact (Nat.mod_eq_of_lt w.isLt).symm

private theorem divN6 (w : Word) : (rv64_divu w 7640).toNat = w.toNat / BGS_N6 :=
  wordDiv_toNat w BGS_N6 (by decide) (by decide)

private theorem remN6 (w : Word) : (rv64_remu w 7640).toNat = w.toNat % BGS_N6 :=
  wordRem_toNat w BGS_N6 (by decide) (by decide)

private theorem digestTree (s : MachineState) (d : BitVec 256) (words : DigestWords s d)
    (accept : hmsgAccept d = true) :
    (unpackDigest.res.toState s).getReg .x8 = BitVec.ofNat 64 (decodeHMsg d).treeIdx.val := by
  let w0 := d.extractLsb' 0 64
  let w1 := d.extractLsb' 64 64
  let idx0 := w1.toNat % 512
  let idx1 := (w0.toNat / 2 ^ 50) % 1024
  let idx2 := (w0.toNat / 2 ^ 41) % 512
  let idx3 := (w0.toNat / 2 ^ 32) % 512
  have h0 : idx0 < 512 := Nat.mod_lt _ (by decide)
  have h1 : idx1 < 1024 := Nat.mod_lt _ (by decide)
  have h2 : idx2 < 512 := Nat.mod_lt _ (by decide)
  have h3 : idx3 < 384 := ((hmsgAccept_iff _).mp accept).1.1.2
  have v0 : s.getReg .x6 &&& 511 = BitVec.ofNat 64 idx0 := by
    rw [words.word1, naturalWord (w1 &&& 511)]
    congr 1
    change (w1 &&& BitVec.ofNat 64 (2 ^ 9 - 1)).toNat = w1.toNat % 2 ^ 9
    simpa only [BitVec.ushiftRight_zero, pow_zero, Nat.div_one] using extractMasked w1 0 9 (by decide)
  have v1 : (s.getReg .x5 >>> (50 : Nat)) &&& 1023 = BitVec.ofNat 64 idx1 := by
    rw [words.word0, naturalWord ((w0 >>> (50 : Nat)) &&& 1023)]
    congr 1
    exact extractMasked w0 50 10 (by decide)
  have v2 : (s.getReg .x5 >>> (41 : Nat)) &&& 511 = BitVec.ofNat 64 idx2 := by
    rw [words.word0, naturalWord ((w0 >>> (41 : Nat)) &&& 511)]
    congr 1
    exact extractMasked w0 41 9 (by decide)
  have v3 : s.getReg .x12 = BitVec.ofNat 64 idx3 := (naturalWord _).trans (congrArg (BitVec.ofNat 64) words.idx3)
  change (s.getReg .x6 &&& 511) ||| (((s.getReg .x5 >>> (50 : Nat)) &&& 1023) <<< (9 : Nat)) |||
    (((s.getReg .x5 >>> (41 : Nat)) &&& 511) <<< (19 : Nat)) ||| (s.getReg .x12 <<< (28 : Nat)) = _
  rw [v0, v1, v2, v3, word_or_shift _ _ _ h0 (lt_trans (show idx0 + idx1 * 2 ^ 9 < 2 ^ 19 by omega) (by decide)),
    word_or_shift _ _ _ (by omega) (lt_trans (show idx0 + idx1 * 2 ^ 9 + idx2 * 2 ^ 19 < 2 ^ 28 by omega) (by decide)),
    word_or_shift _ _ _ (by omega)
      (lt_trans (show idx0 + idx1 * 2 ^ 9 + idx2 * 2 ^ 19 + idx3 * 2 ^ 28 < 2 ^ 37 by omega) (by decide))]
  change BitVec.ofNat 64 _ = BitVec.ofNat 64 (idx0 + 2 ^ 9 * idx1 + 2 ^ 19 * idx2 + 2 ^ 28 * (if idx3 < 384 then idx3 else 0))
  rw [if_pos h3, Nat.mul_comm (2 ^ 9), Nat.mul_comm (2 ^ 19), Nat.mul_comm (2 ^ 28)]

theorem hmsg_decode (s : MachineState) (digest : BitVec 256) (pc : s.pc = 0x1174)
    (words : DigestWords s digest) (accept : hmsgAccept digest = true) (gp : s.getReg .x3 = 0x2200) :
    let t := unpackDigest.res.toState s
    Steps image s 104 146 t ∧ DigestDecoded t digest ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 ∧
      ∀ a : Word, a.toNat < 0x2260 ∨ (0x22e0 ≤ a.toNat ∧ a ≠ 0x24d0) → t.getMem a = s.getMem a := by
  intro t
  refine ⟨path_steps unpackDigest trivial (pin_entry (init_entry s pc) gp),
    ⟨rfl, digestTree s digest words accept, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl, gp.symm, ?_⟩
  · change s.getReg .x5 >>> (60 : Nat) = _
    rw [words.word0]
    apply BitVec.eq_of_toNat_eq
    have hb : (digest.extractLsb' 0 64).toNat / 2 ^ 60 < 16 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact (digest.extractLsb' 0 64).isLt
    change ((digest.extractLsb' 0 64) >>> (60 : Nat)).toNat =
      (BitVec.ofNat 64 (((digest.extractLsb' 0 64).toNat / 2 ^ 60) % 16)).toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hb,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hb (by decide))]
  · intro j
    fin_cases j
    · change ((s.getReg .x6 >>> (9 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 9 6 (by decide), words.word1]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change ((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change ((((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change ((((((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((((((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 5 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 5 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 32) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 32)) (by decide : 32 < 2 ^ 64))]
      rfl
  · intro j
    fin_cases j
    · change rv64_remu (s.getReg .x28) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, words.word2]
      let x := (digest.extractLsb' 128 64).toNat % 2 ^ 52
      change x % BGS_N6 = (x / 1 % BGS_N6) % 2 ^ 64
      rw [Nat.div_one, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
    · change rv64_remu (rv64_divu (s.getReg .x28) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, words.word2]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (rv64_divu (rv64_divu (s.getReg .x28) 7640) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, divN6, words.word2]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (rv64_divu (rv64_divu (rv64_divu (s.getReg .x28) 7640) 7640) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, divN6, divN6, words.word2]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (s.getReg .x29) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, words.word3]
      let x := (digest.extractLsb' 192 64).toNat % 2 ^ 51
      change x % BGS_N6 = (x / 1 % BGS_N6) % 2 ^ 64
      rw [Nat.div_one, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
    · change rv64_remu (rv64_divu (s.getReg .x29) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, words.word3]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (rv64_divu (rv64_divu (s.getReg .x29) 7640) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, divN6, words.word3]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change (rv64_divu (rv64_divu (rv64_divu (s.getReg .x29) 7640) 7640) 7640) = _
      apply BitVec.eq_of_toNat_eq
      rw [divN6, divN6, divN6, words.word3, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      have rem := ((hmsgAccept_iff _).mp accept).2
      have small : (digest.extractLsb' 192 64).toNat % 2 ^ 51 / (BGS_N6 ^ 3) < BGS_N5 :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm BGS_N5]; exact rem)
      change (digest.extractLsb' 192 64).toNat % 2 ^ 51 / (BGS_N6 ^ 3) =
        (((digest.extractLsb' 192 64).toNat % 2 ^ 51 / (BGS_N6 ^ 3)) % BGS_N5) % 2 ^ 64
      rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (lt_trans small (by decide))]
  · intro a ha
    rcases ha with h | ⟨h, ne⟩
    · exact result_frame_outside_constants unpackDigest.res s 0x2260 0x24d8 a (Or.inl h) (by decide)
    · apply Result.toState_getMem_frame
      intro p hp he
      have writes : unpackDigest.res.st.mem.all (fun p =>
          p.1.base.isNone && (decide (p.1.off.toNat < 0x22e0) || (p.1.off == (0x24d0 : Word)))) = true := by decide
      obtain ⟨base, loc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp writes p hp)
      have hn : p.1.base = none := by simpa using base
      have ea : a = p.1.off := by simpa only [Addr.eval, hn] using he
      rcases Bool.or_eq_true_iff.mp loc with bound | top
      · have hb := of_decide_eq_true bound
        rw [← ea] at hb
        omega
      · exact ne (ea.trans (beq_iff_eq.mp top))

end ShrincsGolfCandidate.V3.VerifyInput
