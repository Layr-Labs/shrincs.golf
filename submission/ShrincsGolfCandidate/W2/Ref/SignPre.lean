import ShrincsGolfCandidate.W2.Ref.SignFors

/-!
# Wave 2 Sign Main Prologue & FORS Refinement (`SignPre`, `idx 0..150`)

Proves exact RV64IM refinement and worst-case step/cycle bounds on `W2.Prog.Sign.signImage`
from `initialState sub .sign (sk, msg)` through:
1. `exec_signHaltOk` (`idx 191..193`) and `exec_signHaltFail` (`idx 194..196`).
2. `exec_signR` (`idx 0..42`): computes `r ← hashR sk msg`, stores `r` at `0x3300..0x3310`
   and copies `r[0..17)` into `signature[0..17)` (`0x80..0x90`).
3. `exec_powGrindLoop` & `exec_powGrind` (`idx 43..75`): exact `powGrind msg r` (`T_POW`
   trials), jumping to `pcAt IDX_haltFail` on `none` or `pcAt IDX_powOk` on `some (powCtr, d)`.
4. `exec_forsLoop` (`idx 97..125`): 8-tree FORS signing loop via `SignFors.exec_forsTree`,
   storing the 8 roots in `FORS_ROOTS` (`0x2200..0x227F`) and writing each 240-byte
   `encodeForsTreeSig` into `signature[21 + 240*t .. 21 + 240*(t+1))`.
5. `exec_signPre` (`idx 0..150`): full prologue + `hashR` + `powGrind` + `forsSign`, either
   halting `.failure` with `R_COMPRESSIONS + powTrials` compressions on `powGrind = none`,
   or landing cleanly at `pcAt IDX_htLoop` (`151`) with `SigPrefixLoaded r powCtr forsSig s'`,
   `SIGN_CUR_ROOT = forsRoot`, `s9 = 0`, `s7 = pos.zeroExtend 64`, `s4 = 5`,
   `s8 = 0x80 + OFF_HT_L0`, `SkLoaded sk s'`, `sp = MEMORY_BYTES`, `gp = 0x2000`, `s11 = 0x3000`.
-/

namespace ShrincsGolfCandidate.W2.Ref.SignPre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks
open ShrincsGolfCandidate.W2.Ref.SignBlocks
open ShrincsGolfCandidate.W2.Ref.SignFors

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! ### 1. Shared execution, word/byte, bit-extraction, initial-state, and halt helpers -/

private theorem charge_charge (e : Execution) (c1 n1 c2 n2 : Nat) :
    (e.charge c1 n1).charge c2 n2 = e.charge (c1 + c2) (n1 + n2) := by
  cases e; simp only [Execution.charge]; congr 1 <;> omega

private theorem charge_eq {e : Execution} {c1 c2 n1 n2 : Nat} (hc : c1 = c2) (hn : n1 = n2) :
    e.charge c1 n1 = e.charge c2 n2 := by
  rw [hc, hn]

private theorem hashArgsValid_of_regs {s : MachineState} {src len dst : Word}
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = len) (h12 : s.getReg .x12 = dst)
    (h : (src.toNat % 8 == 0 && decide (0 < len.toNat) && len.toNat % 64 == 0 &&
          decide (src.toNat + len.toNat ≤ MEMORY_BYTES) &&
          dst.toNat % 8 == 0 && decide (dst.toNat + 32 ≤ MEMORY_BYTES)) = true) :
    hashArgumentsValid s = true := by
  unfold hashArgumentsValid rangeValid
  rw [h10, h11, h12]
  simpa [Bool.and_assoc] using h

private theorem getReg_setReg_ne' {s : MachineState} {r r' : Reg} {v : Word} (h : r' ≠ r) :
    (s.setReg r v).getReg r' = s.getReg r' :=
  MachineState.getReg_setReg_ne s r r' v (Ne.symm h)

private theorem readWords_eq_of_getElem (s : MachineState) :
    ∀ (ws : List Word) (base : Word),
      (∀ i (hi : i < ws.length), s.getMem (base + BitVec.ofNat 64 (8 * i)) = ws[i]) →
      s.readWords base ws.length = ws
  | [], _, _ => rfl
  | w :: rest, base, h => by
    rw [List.length_cons, MachineState.readWords_succ]
    congr 1
    · simpa using h 0 (Nat.zero_lt_succ _)
    · apply readWords_eq_of_getElem s rest (base + 8#64)
      intro i hi
      have haddr : (base + 8#64) + BitVec.ofNat 64 (8 * i) = base + BitVec.ofNat 64 (8 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
      rw [haddr]
      exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem getByte_aligned_word (s : MachineState) (wa : Word) (hal : wa.toNat % 8 = 0)
    (pos : Nat) (hpos : pos < 8) (hrng : wa.toNat + 8 ≤ MEMORY_BYTES) :
    s.getByte (wa + BitVec.ofNat 64 pos) = extractByte (s.getMem wa) pos := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  unfold MachineState.getByte
  have hsum : (wa + BitVec.ofNat 64 pos).toNat = wa.toNat + pos := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hal' : alignToDword (wa + BitVec.ofNat 64 pos) = wa := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hsum]; omega
  have hbo : byteOffset (wa + BitVec.ofNat 64 pos) = pos := by
    rw [byteOffset_eq, hsum]; omega
  rw [hal', hbo]

private theorem getMem_eq_of_getByte_eq {s1 s2 : MachineState} {wa : Word}
    (hal : wa.toNat % 8 = 0) (hrng : wa.toNat + 8 ≤ MEMORY_BYTES)
    (hb : ∀ k < 8, s1.getByte (wa + BitVec.ofNat 64 k) = s2.getByte (wa + BitVec.ofNat 64 k)) :
    s1.getMem wa = s2.getMem wa := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbi := hb (i / 8) (by omega)
  rw [getByte_aligned_word s1 wa hal (i / 8) (by omega) hrng,
    getByte_aligned_word s2 wa hal (i / 8) (by omega) hrng] at hbi
  have hbit := congrArg (fun b : Byte => b.getLsbD (i % 8)) hbi
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, Nat.mod_lt _ (by omega : 0 < 8), decide_true, Bool.true_and] at hbit
  have hidx : i / 8 * 8 + i % 8 = i := by omega
  rwa [hidx] at hbit

private theorem getByte_eq_of_getMem_eq {s1 s2 : MachineState} {a : Word}
    (hm : s1.getMem (alignToDword a) = s2.getMem (alignToDword a)) :
    s1.getByte a = s2.getByte a := by
  unfold MachineState.getByte; rw [hm]

private theorem memEval_frame {s : MachineState} {m : List (Addr × E)} {a : Word}
    (h : ∀ p ∈ m, a ≠ p.1.eval s) :
    memEval s m a = s.getMem a := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    simp only [memEval]
    rw [if_neg (h hd (List.mem_cons_self ..))]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem toState_getMem_frame {r : Result} {s : MachineState} {a : Word}
    (h : ∀ p ∈ r.st.mem, a ≠ p.1.eval s) :
    (r.toState s).getMem a = s.getMem a :=
  memEval_frame h

private theorem toNat_add_ofNat_lt {a : Word} {k B : Nat}
    (ha : a.toNat + k ≤ B) (hB : B < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Exact signature prefix `[0x80 .. 0x7F5)` (`1,909 B`): `r[17] || powCtr[4] || encodeForsSig[1888]`. -/
def SigPrefixLoaded (r : Bytes 17) (powCtr : Bytes 4) (fors : ForsSig) (s : MachineState) : Prop :=
  (∀ i < 17, s.getByte (0x80#64 + BitVec.ofNat 64 i) = r.extractLsb' (8 * i) 8) ∧
  (∀ i < 4, s.getByte (0x91#64 + BitVec.ofNat 64 i) = powCtr.extractLsb' (8 * i) 8) ∧
  (∀ i < FORS_BYTES,
    s.getByte (0x95#64 + BitVec.ofNat 64 i) = (encodeForsSig fors).extractLsb' (8 * i) 8)

theorem sigPrefixLoaded_of_mem_lt {r : Bytes 17} {powCtr : Bytes 4} {fors : ForsSig}
    {s1 s2 : MachineState} (h : SigPrefixLoaded r powCtr fors s1)
    (hm : ∀ a : Word, a.toNat < 0x2000 → s2.getMem a = s1.getMem a) :
    SigPrefixLoaded r powCtr fors s2 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [getByte_eq_of_getMem_eq (hm _ (by
      rw [alignToDword_toNat, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x80#64 : Word).toNat = 0x80 by decide]; omega) (by decide)]
      rw [show (0x80#64 : Word).toNat = 0x80 by decide]; omega))]
    exact h.1 i hi
  · rw [getByte_eq_of_getMem_eq (hm _ (by
      rw [alignToDword_toNat, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x91#64 : Word).toNat = 0x91 by decide]; omega) (by decide)]
      rw [show (0x91#64 : Word).toNat = 0x91 by decide]; omega))]
    exact h.2.1 i hi
  · have hi' : i < 1888 := by have := fors_bytes_eq; omega
    rw [getByte_eq_of_getMem_eq (hm _ (by
      rw [alignToDword_toNat, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x95#64 : Word).toNat = 0x95 by decide]; omega) (by decide)]
      rw [show (0x95#64 : Word).toNat = 0x95 by decide]; omega))]
    exact h.2.2 i hi

/-- Any initial state for `.sign` starts at `pcAt 0`, `sp = MEMORY_BYTES`, with `sk` and `msg` loaded. -/
theorem initialState_sign_loaded (sub : Submission) (hl : sub.layout = W2_LAYOUT)
    (himg : sub.image .sign = signImage) (sk : SecretKey) (msg : Message) :
    let st0 := initialState sub .sign (sk, msg)
    st0.pc = pcAt 0 ∧
    st0.getReg sp = BitVec.ofNat 64 MEMORY_BYTES ∧
    SkLoaded sk st0 ∧
    MsgLoaded msg st0 := by
  dsimp only
  set st0 := initialState sub .sign (sk, msg)
  have hst0_eq : st0 =
      (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 0x20) (ShrincsGolf.bytes sk)).writeBytesAsWords
        (BitVec.ofNat 64 0x00) (ShrincsGolf.bytes msg)).setReg .x2 (BitVec.ofNat 64 MEMORY_BYTES)) := by
    unfold st0 initialState inputBuffers
    rw [himg, hl]
    simp only [W2_LAYOUT, ADDR_SECRETKEY, ADDR_MESSAGE, List.foldl,
      dataBase_of_data_nil signImage rfl]
    have hnil : signImage.data = [] := rfl
    rw [hnil]
    simp only [MachineState.writeBytesAsWords]
  have hpc : st0.pc = pcAt 0 := by
    rw [hst0_eq]; simp [pc_setReg, pc_writeBytesAsWords, Riscv.initialMachine, pcAt, PC_BASE]
  have hsp : st0.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := by
    rw [hst0_eq]; rfl
  have hmsg_b : ∀ j < 32, st0.getByte (BitVec.ofNat 64 j) = msg.extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hst0_eq, getByte_setReg]
    have hlen : j < (ShrincsGolf.bytes msg).length := by simp [ShrincsGolf.bytes, hj]
    have ha : BitVec.ofNat 64 j = BitVec.ofNat 64 0x00 + BitVec.ofNat 64 j := by
      rw [show BitVec.ofNat 64 0x00 = 0#64 by rfl, BitVec.zero_add]
    rw [ha, getByte_writeBytesAsWords_in _ _ _ (by decide) (by simp [ShrincsGolf.bytes]) hlen]
    simp [ShrincsGolf.bytes]
  have hsk_b : ∀ j < 32, st0.getByte (BitVec.ofNat 64 (0x20 + j)) = sk.extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hst0_eq, getByte_setReg]
    have hout : (BitVec.ofNat 64 (0x20 + j)).toNat < (BitVec.ofNat 64 0x00).toNat ∨
        (BitVec.ofNat 64 0x00).toNat + ((ShrincsGolf.bytes msg).length + 7) / 8 * 8 ≤
          (BitVec.ofNat 64 (0x20 + j)).toNat :=
      Or.inr (by
        simp only [ShrincsGolf.bytes, List.length_map, List.length_range, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 0x20 + j < 2 ^ 64), show 0 % 2 ^ 64 = 0 by decide]
        omega)
    rw [getByte_writeBytesAsWords_out _ _ _ (by decide) (by simp [ShrincsGolf.bytes]) _ hout]
    have hlen : j < (ShrincsGolf.bytes sk).length := by simp [ShrincsGolf.bytes, hj]
    have ha : BitVec.ofNat 64 (0x20 + j) = BitVec.ofNat 64 0x20 + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [ha, getByte_writeBytesAsWords_in _ _ _ (by decide) (by simp [ShrincsGolf.bytes]) hlen]
    simp [ShrincsGolf.bytes]
  have hword_of : ∀ (base : Nat) (v : BitVec 256), base % 8 = 0 → base + 32 ≤ MEMORY_BYTES →
      (∀ j < 32, st0.getByte (BitVec.ofNat 64 (base + j)) = v.extractLsb' (8 * j) 8) →
      ∀ m < 4, st0.getMem (BitVec.ofNat 64 (base + 8 * m)) = v.extractLsb' (64 * m) 64 := by
    intro base v hbal hbrng hbytes m hm
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
    have hlt64 : base + 8 * m < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 (base + 8 * m)).toNat = base + 8 * m := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hbit := getByte_aligned_word st0 (BitVec.ofNat 64 (base + 8 * m))
      (by rw [hto]; omega) (i / 8) (by omega) (by rw [hto]; omega)
    have haddr : BitVec.ofNat 64 (base + 8 * m) + BitVec.ofNat 64 (i / 8) =
        BitVec.ofNat 64 (base + (8 * m + i / 8)) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [haddr, hbytes (8 * m + i / 8) (by omega)] at hbit
    have hgb := congrArg (fun b : Byte => b.getLsbD (i % 8)) hbit
    simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
      Nat.mod_lt _ (by omega : 0 < 8), decide_true, Bool.true_and] at hgb
    have hidx1 : i / 8 * 8 + i % 8 = i := by omega
    have hidx2 : 8 * (8 * m + i / 8) + i % 8 = 64 * m + i := by omega
    rw [hidx1, hidx2] at hgb
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    exact hgb.symm
  have hsk := hword_of 0x20 sk (by decide) (by decide) hsk_b
  have hmsg := hword_of 0x00 msg (by decide) (by decide) (by simpa using hmsg_b)
  exact ⟨hpc, hsp, ⟨hsk 0 (by omega), hsk 1 (by omega), hsk 2 (by omega), hsk 3 (by omega)⟩,
    ⟨hmsg 0 (by omega), hmsg 1 (by omega), hmsg 2 (by omega), hmsg 3 (by omega)⟩⟩

/-! ### 1b. Bit-extraction and word-to-byte helpers -/

private theorem powVal_shift_eq (d : BitVec 256) :
    (((d.extractLsb' 0 64) <<< 40) >>> 40) = (powVal d).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [powVal, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    Nat.zero_add, hi, decide_true, Bool.true_and]
  by_cases h24 : i < 24
  · have hlt : 40 + i < 64 := by omega
    have hsub : 40 + i - 40 = i := by omega
    simp [hi, h24, hlt, hsub]
  · have hge64 : ¬ (40 + i < 64) := by omega
    simp [h24, hge64]

private theorem hmsgPos_shift_eq (d : BitVec 256) :
    (((d.extractLsb' 64 64) <<< 20) >>> 20) = (hmsgPos d).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hmsgPos, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and]
  by_cases h43 : i < 44
  · have hlt : 20 + i < 64 := by omega
    have hsub : 20 + i - 20 = i := by omega
    simp [hi, h43, hlt, hsub]
  · have hge64 : ¬ (20 + i < 64) := by omega
    simp [h43, hge64]

private theorem hmsgForsIdx_shift_lo (d : BitVec 256) (t : Fin 8) (ht : t.val < 4) :
    ((((d.extractLsb' 128 64) >>> (14 * t.val)) <<< 50) >>> 50) = (hmsgForsIdx d t).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hmsgForsIdx, ht, ite_true, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and]
  by_cases h14 : i < 14
  · have hlt50 : 50 + i < 64 := by omega
    have hge50 : 50 ≤ 50 + i := by omega
    have hsub50 : 50 + i - 50 = i := by omega
    have hlt64 : 14 * t.val + i < 64 := by omega
    have hadd : 128 + (14 * t.val + i) = 128 + 14 * t.val + i := by omega
    simp [h14, hlt50, hsub50, hlt64, hadd]
  · have hge64 : ¬ (50 + i < 64) := by omega
    simp [h14, hge64]

private theorem hmsgForsIdx_shift_hi (d : BitVec 256) (t : Fin 8) (ht : ¬ t.val < 4) :
    ((((d.extractLsb' 192 64) >>> (14 * (t.val - 4))) <<< 50) >>> 50) = (hmsgForsIdx d t).zeroExtend 64 := by
  have ht8 := t.isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hmsgForsIdx, ht, ite_false, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and]
  by_cases h14 : i < 14
  · have hlt50 : 50 + i < 64 := by omega
    have hge50 : 50 ≤ 50 + i := by omega
    have hsub50 : 50 + i - 50 = i := by omega
    have hlt64 : 14 * (t.val - 4) + i < 64 := by omega
    have hadd : 192 + (14 * (t.val - 4) + i) = 192 + 14 * (t.val - 4) + i := by omega
    simp [h14, hlt50, hsub50, hlt64, hadd]
  · have hge64 : ¬ (50 + i < 64) := by omega
    simp [h14, hge64]

private theorem extractByte_of_word (w : Word) (k : Nat) (_hk : k < 8) :
    extractByte w k = w.extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have h1 : k * 8 + i = 8 * k + i := by omega
  rw [h1]

private theorem getByte_r_from_words (s : MachineState) (r : Bytes 17)
    (hw0 : s.getMem 0x3300#64 = r.extractLsb' 0 64)
    (hw1 : s.getMem 0x3308#64 = r.extractLsb' 64 64)
    (hw2 : s.getMem 0x3310#64 = (r.extractLsb' 128 8).zeroExtend 64) :
    ∀ i < 17, s.getByte (0x3300#64 + BitVec.ofNat 64 i) = r.extractLsb' (8 * i) 8 := by
  intro i hi
  by_cases h8 : i < 8
  · rw [getByte_aligned_word s 0x3300#64 (by decide) i h8 (by decide), hw0, extractByte_of_word _ i h8]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [hb, show 8 * i + b < 64 by omega]
  · by_cases h16 : i < 16
    · have ha : 0x3300#64 + BitVec.ofNat 64 i = 0x3308#64 + BitVec.ofNat 64 (i - 8) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show 0x3300 % 2 ^ 64 = 0x3300 by decide, show 0x3308 % 2 ^ 64 = 0x3308 by decide,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i - 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x3300 + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x3308 + (i - 8) < 2 ^ 64)]
        omega
      rw [ha, getByte_aligned_word s 0x3308#64 (by decide) (i - 8) (by omega) (by decide), hw1,
        extractByte_of_word _ (i - 8) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        show 8 * (i - 8) + b < 64 by omega]
      congr 1; omega
    · have hi16 : i = 16 := by omega
      subst hi16
      have ha : (0x3300#64 : Word) + BitVec.ofNat 64 16 = 0x3310#64 + BitVec.ofNat 64 0 := by decide
      rw [ha, getByte_aligned_word s 0x3310#64 (by decide) 0 (by omega) (by decide), hw2,
        extractByte_of_word _ 0 (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [hb, show b < 64 by omega]

private theorem getByte_powCtr_from_word (s : MachineState) (ctr : Bytes 4)
    (hw : s.getMem 0x3350#64 = ctr.zeroExtend 64) :
    ∀ i < 4, s.getByte (0x3350#64 + BitVec.ofNat 64 i) = ctr.extractLsb' (8 * i) 8 := by
  intro i hi
  rw [getByte_aligned_word s 0x3350#64 (by decide) i (by omega) (by decide), hw,
    extractByte_of_word _ i (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp [hb, show 8 * i + b < 32 by omega, show 8 * i + b < 64 by omega]

private theorem getByte_forsHarvest_from_words (h : Nat) (hh : h ≤ 13) (s : MachineState)
    (auth : Fin (h + 1) → Bytes 16)
    (skVal : Bytes 16) (hH : ForsHarvestLoaded h auth skVal s) :
    ∀ i < 16 * (h + 2), s.getByte (0x3200#64 + BitVec.ofNat 64 i) =
      (encodeForsTreeSig ⟨skVal, padAuth auth⟩).extractLsb' (8 * i) 8 := by
  intro i hi
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  let wIdx := i / 8
  let bOff := i % 8
  have hwIdx_eq : wIdx = i / 8 := rfl
  have hbOff_eq : bOff = i % 8 := rfl
  have hwIdx : wIdx < 30 := by omega
  have hbOff : bOff < 8 := by omega
  have hwTo : (BitVec.ofNat 64 (0x3200 + 8 * wIdx)).toNat = 0x3200 + 8 * wIdx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha : (0x3200#64 : Word) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 (0x3200 + 8 * wIdx) + BitVec.ofNat 64 bOff := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      show 0x3200 % 2 ^ 64 = 0x3200 by decide,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0x3200 + 8 * wIdx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bOff < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0x3200 + i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0x3200 + 8 * wIdx + bOff < 2 ^ 64)]
    omega
  rw [ha, getByte_aligned_word s (BitVec.ofNat 64 (0x3200 + 8 * wIdx))
    (by rw [hwTo]; omega) bOff hbOff (by rw [hwTo]; omega),
    extractByte_of_word _ bOff hbOff]
  by_cases h16 : i < 16
  · have hEnc : (encodeForsTreeSig ⟨skVal, padAuth auth⟩).extractLsb' (8 * i) 8 = skVal.extractLsb' (8 * i) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [encodeForsTreeSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
        hb, decide_true, Bool.true_and, show 8 * i + b < 128 by omega, ite_true]
    rw [hEnc]
    by_cases h8 : i < 8
    · have hw0 : wIdx = 0 := by omega
      have hwa : BitVec.ofNat 64 (0x3200 + 8 * wIdx) = 0x3200#64 := by rw [hw0]
      rw [hwa, hH.1]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [lo64, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        show 8 * bOff + b < 64 by omega, Nat.zero_add]
      congr 1; omega
    · have hw1 : wIdx = 1 := by omega
      have hwa : BitVec.ofNat 64 (0x3200 + 8 * wIdx) = 0x3208#64 := by rw [hw1]
      rw [hwa, hH.2.1]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [hi64, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        show 8 * bOff + b < 64 by omega]
      congr 1; omega
  · let jNat := (i - 16) / 16
    have hjNat_eq : jNat = (i - 16) / 16 := rfl
    have hj_lt : jNat < 14 := by omega
    have hjh : jNat < h + 1 := by omega
    let j : Fin 14 := ⟨jNat, hj_lt⟩
    let off16 := (i - 16) % 16
    have hoff_eq : off16 = (i - 16) % 16 := rfl
    have hjval : j.val = jNat := rfl
    have hEnc : (encodeForsTreeSig ⟨skVal, padAuth auth⟩).extractLsb' (8 * i) 8 =
        (auth ⟨jNat, hjh⟩).extractLsb' (8 * off16) 8 := by
      rw [← padAuth_of_lt auth j hjh]
      have hsub : (encodeForsTreeSig ⟨skVal, padAuth auth⟩).extractLsb' (128 + 128 * j.val) 128 = padAuth auth j := by
        have h1 : (encodeForsTreeSig ⟨skVal, padAuth auth⟩).extractLsb' 128 (8 * (14 * 16)) = leCatVec (padAuth auth) := by
          simp only [encodeForsTreeSig, BitVec.extractLsb'_cast]
          exact extractLsb'_leCat_right _ _
        have h2 : (leCatVec (padAuth auth)).extractLsb' (j.val * (8 * 16)) (8 * 16) = padAuth auth j :=
          extractLsb'_leCatVec (padAuth auth) j
        rw [← h2, ← h1]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
          show j.val * (8 * 16) + b < 8 * (14 * 16) by omega]
        have : 128 + 128 * j.val + b = 128 + (j.val * (8 * 16) + b) := by omega
        rw [this]
      rw [← hsub]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        show 8 * off16 + b < 128 by omega]
      have : 8 * i + b = 128 + 128 * j.val + (8 * off16 + b) := by omega
      rw [this]
    rw [hEnc]
    by_cases hlo : off16 < 8
    · have hwa : BitVec.ofNat 64 (0x3200 + 8 * wIdx) = 0x3210#64 + BitVec.ofNat 64 (16 * jNat) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show 0x3210 % 2 ^ 64 = 0x3210 by decide,
          Nat.mod_eq_of_lt (by omega : 0x3200 + 8 * wIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * jNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x3210 + 16 * jNat < 2 ^ 64)]
        omega
      have hA : s.getMem (0x3210#64 + BitVec.ofNat 64 (16 * jNat)) = lo64 (auth ⟨jNat, hjh⟩) :=
        (hH.2.2 ⟨jNat, hjh⟩).1
      rw [hwa, hA]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [lo64, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        show 8 * bOff + b < 64 by omega, Nat.zero_add]
      have : 8 * bOff + b = 8 * off16 + b := by omega
      rw [this]
    · have hwa : BitVec.ofNat 64 (0x3200 + 8 * wIdx) = 0x3218#64 + BitVec.ofNat 64 (16 * jNat) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show 0x3218 % 2 ^ 64 = 0x3218 by decide,
          Nat.mod_eq_of_lt (by omega : 0x3200 + 8 * wIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * jNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x3218 + 16 * jNat < 2 ^ 64)]
        omega
      have hA : s.getMem (0x3218#64 + BitVec.ofNat 64 (16 * jNat)) = hi64 (auth ⟨jNat, hjh⟩) :=
        (hH.2.2 ⟨jNat, hjh⟩).2
      rw [hwa, hA]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [hi64, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        show 8 * bOff + b < 64 by omega]
      have : 64 + (8 * bOff + b) = 8 * off16 + b := by omega
      rw [this]

/-! ### 1c. Halt wrappers (`exec_signHaltOk`, `exec_signHaltFail`) -/

def S_HALT_OK : Nat := blkSignHaltOk.res.steps + 1
def C_HALT_OK : Nat := blkSignHaltOk.res.cycles + 1
def S_HALT_FAIL : Nat := blkSignHaltFail.res.steps + 1
def C_HALT_FAIL : Nat := blkSignHaltFail.res.cycles + 1

theorem exec_signHaltOk {α : Type} (s : MachineState) (fuel : Nat) (k : Execution → α)
    (hpc : s.pc = pcAt IDX_htDone)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    k <$> Riscv.execute signImage (fuel + S_HALT_OK) s =
      pure (k { exit := .success, state := blkSignHaltOk.res.toState s,
                cycles := C_HALT_OK, compressions := 0 }) := by
  have hblk := (pathRun_sound cfgNA signImage (pcAt 193) s 10 (pcAt IDX_htDone)
    stGpS11 blkSignHaltOk.res blkSignHaltOk (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_htDone) hpc hgp hs11] at hblk
  set st1 := blkSignHaltOk.res.toState s
  have hf : fetch signImage st1 = some (.base .ECALL) := fetch_sign (i := 193) rfl rfl
  have ht0 : st1.getReg t0 = 1#64 := rfl
  have ha0 : st1.getReg a0 = 0#64 := rfl
  have hfuel : fuel + S_HALT_OK = (fuel + 1) + blkSignHaltOk.res.steps := by
    unfold S_HALT_OK; omega
  rw [hfuel, map_execute_steps hblk, execute_halt fuel hf ht0, ha0]
  simp only [ite_true, map_pure, Execution.charge, Nat.add_zero]
  rfl

theorem blkSignHaltOk_getMem (s : MachineState) (a : Word) :
    (blkSignHaltOk.res.toState s).getMem a = s.getMem a := rfl

theorem exec_signHaltFail {α : Type} (s : MachineState) (fuel : Nat) (k : Execution → α)
    (hpc : s.pc = pcAt IDX_haltFail)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    k <$> Riscv.execute signImage (fuel + S_HALT_FAIL) s =
      pure (k { exit := .failure, state := blkSignHaltFail.res.toState s,
                cycles := C_HALT_FAIL, compressions := 0 }) := by
  have hblk := (pathRun_sound cfgNA signImage (pcAt 196) s 10 (pcAt IDX_haltFail)
    stGpS11 blkSignHaltFail.res blkSignHaltFail (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_haltFail) hpc hgp hs11] at hblk
  set st1 := blkSignHaltFail.res.toState s
  have hf : fetch signImage st1 = some (.base .ECALL) := fetch_sign (i := 196) rfl rfl
  have ht0 : st1.getReg t0 = 1#64 := rfl
  have ha0 : st1.getReg a0 ≠ 0#64 := by
    have h1 : st1.getReg a0 = 1#64 := rfl
    rw [h1]; decide
  have hfuel : fuel + S_HALT_FAIL = (fuel + 1) + blkSignHaltFail.res.steps := by
    unfold S_HALT_FAIL; omega
  rw [hfuel, map_execute_steps hblk, execute_halt fuel hf ht0, if_neg ha0]
  simp only [map_pure, Execution.charge, Nat.add_zero]
  rfl

/-! ### 2. `exec_signR` (`idx 0..42`): `r ← hashR sk msg` + store to `0x3300` & `0x80` -/

def S_SIGN_R : Nat := blkSignEntry.res.steps + 1 + blkSignPostR.res.steps + (7 * 17 + 2)
def C_SIGN_R : Nat := blkSignEntry.res.cycles + 2 * ORACLE_QUERY_RISCV_CYCLES + blkSignPostR.res.cycles + (7 * 17 + 2)

theorem exec_signR {α : Type} (sk : SecretKey) (msg : Message)
    (s : MachineState) (fuel : Nat) (k : Execution → α)
    (cont : Bytes 17 → OracleComp HashSpec α)
    (hpc : s.pc = pcAt 0)
    (hsp : s.getReg sp = BitVec.ofNat 64 MEMORY_BYTES)
    (hsk : SkLoaded sk s)
    (hmsg : MsgLoaded msg s)
    (hcont : ∀ (r : Bytes 17) (s' : MachineState),
      s'.pc = pcAt 43 →
      s'.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      SkLoaded sk s' →
      MsgLoaded msg s' →
      s'.getMem 0x3300#64 = r.extractLsb' 0 64 →
      s'.getMem 0x3308#64 = r.extractLsb' 64 64 →
      s'.getMem 0x3310#64 = (r.extractLsb' 128 8).zeroExtend 64 →
      (∀ i < 17, s'.getByte (0x80#64 + BitVec.ofNat 64 i) = r.extractLsb' (8 * i) 8) →
      (fun exec => k (exec.charge C_SIGN_R R_COMPRESSIONS)) <$>
        Riscv.execute signImage fuel s' = cont r) :
    k <$> Riscv.execute signImage (fuel + S_SIGN_R) s = (hashR sk msg >>= cont) := by
  have hblkE := (pathRun_sound cfgNA signImage (pcAt 31) s 40 (pcAt 0) stEntry
    blkSignEntry.res blkSignEntry (by intro _ h; cases h)).1
  have hstE : stEntry.toState s (pcAt 0) = s := by
    apply MachineState.ext' <;> try rfl
    · funext r; cases r <;> first | exact hsp.symm | rfl
    · exact hpc.symm
  rw [hstE] at hblkE
  set st1 := blkSignEntry.res.toState s
  have hf_ec : fetch signImage st1 = some (.base .ECALL) := fetch_sign (i := 31) rfl rfl
  have h1_t0 : st1.getReg .x5 = 0 := rfl
  have h1_hv : hashArgumentsValid st1 = true :=
    hashArgsValid_of_regs (src := 0x2000#64) (len := 128#64) (dst := 0x2180#64) rfl rfl rfl (by decide)
  have h1_gp : st1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := rfl
  have h1_s11 : st1.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := rfl
  have h1_sp : st1.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := rfl
  have h1_in : hashInput st1 = qR sk msg := by
    rw [hashInput_eq_words st1 1 rfl (by decide) (by rw [show st1.getReg .x10 = 0x2000#64 from rfl]; decide)]
    let ws : List Word :=
      [ 1#64, sk.extractLsb' 0 64, sk.extractLsb' 64 64, sk.extractLsb' 128 64, sk.extractLsb' 192 64,
        msg.extractLsb' 0 64, msg.extractLsb' 64 64, msg.extractLsb' 128 64, msg.extractLsb' 192 64,
        0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64 ]
    have hrw : st1.readWords (st1.getReg .x10) (8 * (1 + 1)) = ws := by
      have ha10 : st1.getReg .x10 = 0x2000#64 := rfl
      rw [ha10]
      change st1.readWords 0x2000#64 ws.length = ws
      refine readWords_eq_of_getElem st1 ws 0x2000#64 ?_
      intro i hi
      change i < 16 at hi
      interval_cases i <;>
        (dsimp only [ws, List.getElem_cons_zero, List.getElem_cons_succ, st1, Result.toState_getMem,
           blkSignEntry.res, memEval, Addr.eval, E.eval, BinOp.eval]
         try simp only [hsk.1, hsk.2.1, hsk.2.2.1, hsk.2.2.2, hmsg.1, hmsg.2.1, hmsg.2.2.1, hmsg.2.2.2]
         rfl)
    rw [hrw]
    exact queryOfWords_qR sk msg
  have h1_mem_lt : ∀ a : Word, a.toNat < 0x2000 → st1.getMem a = s.getMem a := fun a ha =>
    toState_getMem_frame (by
      simp only [blkSignEntry.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))
  have hfuel1 : fuel + S_SIGN_R = ((fuel + (7 * 17 + 2) + blkSignPostR.res.steps) + 1) + blkSignEntry.res.steps := by
    unfold S_SIGN_R; omega
  rw [hfuel1, map_execute_steps hblkE, map_execute_hash _ hf_ec h1_t0 h1_hv, h1_in]
  unfold hashR
  rw [bind_map_left]
  refine bind_congr fun ans => ?_
  set r := truncR ans
  set st2 := writeHash st1 ans
  have h2_pc : st2.pc = pcAt 32 := by
    rw [SignFors.pc_writeHash]; change pcAt 31 + 4#64 = pcAt 32; decide
  have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (SignFors.getReg_writeHash st1 ans gp).trans h1_gp
  have h2_s11 : st2.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (SignFors.getReg_writeHash st1 ans s11).trans h1_s11
  have h2_sp : st2.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := (SignFors.getReg_writeHash st1 ans sp).trans h1_sp
  have h2_out := SignFors.getMem_writeHash_2180 st1 ans rfl
  have h2_mem_lt : ∀ a : Word, a.toNat < 0x2000 → st2.getMem a = s.getMem a := fun a ha =>
    (SignFors.getMem_writeHash_2180_frame st1 ans a rfl (Or.inl (by omega))).trans (h1_mem_lt a ha)
  have hblkP := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) st2 20 (pcAt 32)
    stGpS11 blkSignPostR.res blkSignPostR (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st2 (pcAt 32) h2_pc h2_gp h2_s11] at hblkP
  set st3 := blkSignPostR.res.toState st2
  have h3_pc : st3.pc = pcAt IDX_procMemcpyBytes := rfl
  have h3_a0 : st3.getReg a0 = 0x80#64 := rfl
  have h3_a1 : st3.getReg a1 = 0x3300#64 := rfl
  have h3_a2 : st3.getReg a2 = 17#64 := rfl
  have h3_ra : st3.getReg ra = pcAt 43 := rfl
  have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := rfl
  have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := rfl
  have h3_sp : st3.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := h2_sp
  have h3_r0 : st3.getMem 0x3300#64 = r.extractLsb' 0 64 := by
    have hrw : st3.getMem 0x3300#64 = st2.getMem 0x2180#64 := rfl
    rw [hrw, h2_out.1]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [r, truncR, hb]
  have h3_r1 : st3.getMem 0x3308#64 = r.extractLsb' 64 64 := by
    have hrw : st3.getMem 0x3308#64 = st2.getMem 0x2188#64 := rfl
    rw [hrw, h2_out.2.1]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [r, truncR, hb]
  have h3_r2 : st3.getMem 0x3310#64 = (r.extractLsb' 128 8).zeroExtend 64 := by
    have hrw : st3.getMem 0x3310#64 = (st2.getMem 0x2190#64) &&& 0xFF#64 := rfl
    rw [hrw, h2_out.2.2.1]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [r, truncR, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
    by_cases h8 : b < 8
    · have hff : (0xFF#64 : Word).getLsbD b = true := by
        simp only [BitVec.getLsbD, show (0xFF#64 : Word).toNat = 2 ^ 8 - 1 by decide,
          Nat.testBit_two_pow_sub_one, decide_eq_true h8]
      simp [h8, hff, show 128 + b < 136 by omega]
    · have hff : (0xFF#64 : Word).getLsbD b = false := by
        simp only [BitVec.getLsbD, show (0xFF#64 : Word).toNat = 2 ^ 8 - 1 by decide,
          Nat.testBit_two_pow_sub_one, decide_eq_false h8]
      simp [h8, hff]
  have h3_mem_lt : ∀ a : Word, a.toNat < 0x2000 → st3.getMem a = s.getMem a := fun a ha => by
    rw [toState_getMem_frame (by
      simp only [blkSignPostR.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl) <;> (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))]
    exact h2_mem_lt a ha
  obtain ⟨st4, hm4, h4_pc, h4_reg, h4_cp, h4_fr⟩ :=
    procMemcpyBytes_spec codeAt_sign_memcpyBytes 17 st3 h3_pc h3_a2
      (by rw [h3_a0]; decide) (by rw [h3_a1]; decide)
      (Or.inl (by rw [h3_a0, h3_a1]; decide)) (by rw [h3_ra]; decide)
  have h4_mem_out : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ MEMORY_BYTES →
      (a.toNat + 8 ≤ 0x80 ∨ 0x91 ≤ a.toNat) → st4.getMem a = st3.getMem a := by
    intro a hal hrng hout
    apply getMem_eq_of_getByte_eq hal hrng; intro k hk
    have hto : (a + BitVec.ofNat 64 k).toNat = a.toNat + k :=
      toNat_add_ofNat_lt (B := MEMORY_BYTES) (by omega) (by decide)
    exact h4_fr _ (by rw [h3_a0, hto, show (0x80#64 : Word).toNat = 0x80 by decide]; omega)
  have h4_sk : SkLoaded sk st4 := ⟨
    (h4_mem_out 0x20#64 (by decide) (by decide) (by decide)).trans ((h3_mem_lt 0x20#64 (by decide)).trans hsk.1),
    (h4_mem_out 0x28#64 (by decide) (by decide) (by decide)).trans ((h3_mem_lt 0x28#64 (by decide)).trans hsk.2.1),
    (h4_mem_out 0x30#64 (by decide) (by decide) (by decide)).trans ((h3_mem_lt 0x30#64 (by decide)).trans hsk.2.2.1),
    (h4_mem_out 0x38#64 (by decide) (by decide) (by decide)).trans ((h3_mem_lt 0x38#64 (by decide)).trans hsk.2.2.2)⟩
  have h4_msg : MsgLoaded msg st4 := ⟨
    (h4_mem_out 0x00#64 (by decide) (by decide) (by decide)).trans ((h3_mem_lt 0x00#64 (by decide)).trans hmsg.1),
    (h4_mem_out 0x08#64 (by decide) (by decide) (by decide)).trans ((h3_mem_lt 0x08#64 (by decide)).trans hmsg.2.1),
    (h4_mem_out 0x10#64 (by decide) (by decide) (by decide)).trans ((h3_mem_lt 0x10#64 (by decide)).trans hmsg.2.2.1),
    (h4_mem_out 0x18#64 (by decide) (by decide) (by decide)).trans ((h3_mem_lt 0x18#64 (by decide)).trans hmsg.2.2.2)⟩
  have h4_r0 : st4.getMem 0x3300#64 = r.extractLsb' 0 64 := (h4_mem_out _ (by decide) (by decide) (by decide)).trans h3_r0
  have h4_r1 : st4.getMem 0x3308#64 = r.extractLsb' 64 64 := (h4_mem_out _ (by decide) (by decide) (by decide)).trans h3_r1
  have h4_r2 : st4.getMem 0x3310#64 = (r.extractLsb' 128 8).zeroExtend 64 := (h4_mem_out _ (by decide) (by decide) (by decide)).trans h3_r2
  have h4_rbytes : ∀ i < 17, st4.getByte (0x80#64 + BitVec.ofNat 64 i) = r.extractLsb' (8 * i) 8 := fun i hi => by
    have hcp := h4_cp i hi; rw [h3_a0, h3_a1] at hcp; rw [hcp]
    exact getByte_r_from_words st3 r h3_r0 h3_r1 h3_r2 i hi
  rw [map_execute_steps hblkP, map_execute_steps hm4]
  have hcharge : (fun r_1 : Execution => k (((r_1.charge (7 * 17 + 2) 0).charge blkSignPostR.res.cycles 0).charge
      (ORACLE_QUERY_RISCV_CYCLES * (qR sk msg).blocks) (qR sk msg).blocks |>.charge blkSignEntry.res.cycles 0)) =
      (fun exec : Execution => k (exec.charge C_SIGN_R R_COMPRESSIONS)) := by
    funext exec; congr 1
    simp only [charge_charge, blocks_qR, R_COMPRESSIONS, C_SIGN_R]
    exact charge_eq (by omega) (by omega)
  rw [hcharge]
  exact hcont r st4 (h4_pc.trans h3_ra)
    ((h4_reg sp (by decide) (by decide) (by decide) (by decide)).trans h3_sp)
    ((h4_reg gp (by decide) (by decide) (by decide) (by decide)).trans h3_gp)
    ((h4_reg s11 (by decide) (by decide) (by decide) (by decide)).trans h3_s11)
    h4_sk h4_msg h4_r0 h4_r1 h4_r2 h4_rbytes

/-! ### 3. `exec_powGrindLoop` & `exec_powGrind` (`idx 43..75`) -/

def S_POW_ITER : Nat :=
  1 + blkSignPowPreHash.res.steps + 1 + blkSignPowCheck.res.steps + 1 + blkSignPowNext.res.steps
def C_POW_ITER : Nat :=
  1 + blkSignPowPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkSignPowCheck.res.cycles + 1 + blkSignPowNext.res.cycles
def S_POW_LOOP_MAX (rem : Nat) : Nat := rem * S_POW_ITER + 1
def C_POW_LOOP_MAX (rem : Nat) : Nat := rem * C_POW_ITER + 1
def S_POW_MAX : Nat := blkSignPowSetup.res.steps + S_POW_LOOP_MAX T_POW
def C_POW_MAX : Nat := blkSignPowSetup.res.cycles + C_POW_LOOP_MAX T_POW

theorem exec_powGrindLoop {α : Type} (msg : Message) (r : Bytes 17) :
    ∀ (rem ctr : Nat) (s : MachineState) (fuel : Nat) (k : Execution → α)
      (cont : (Option (Bytes 4 × BitVec 256) × Nat) → OracleComp HashSpec α),
      ctr + rem = T_POW →
      s.pc = pcAt IDX_powLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s0 = BitVec.ofNat 64 ctr →
      s.getReg s1 = BitVec.ofNat 64 T_POW →
      s.getMem 0x2008#64 = msg.extractLsb' 0 64 →
      s.getMem 0x2010#64 = msg.extractLsb' 64 64 →
      s.getMem 0x2018#64 = msg.extractLsb' 128 64 →
      s.getMem 0x2020#64 = msg.extractLsb' 192 64 →
      s.getMem 0x2028#64 = r.extractLsb' 0 64 →
      s.getMem 0x2030#64 = r.extractLsb' 64 64 →
      s.getMem 0x2038#64 = (r.extractLsb' 128 8).zeroExtend 64 →
      (∀ (res : Option (Bytes 4 × BitVec 256) × Nat) (s' : MachineState) (fuel' cyc : Nat),
        fuel ≤ fuel' →
        cyc ≤ C_POW_LOOP_MAX rem →
        s'.getReg sp = s.getReg sp →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        (∀ a : Word, (a.toNat < 0x2000 ∨ (0x2008 ≤ a.toNat ∧ a.toNat < 0x2180) ∨ 0x21A0 ≤ a.toNat) →
          s'.getMem a = s.getMem a) →
        (res.1 = none → s'.pc = pcAt IDX_haltFail) →
        (∀ ctrBv d, res.1 = some (ctrBv, d) →
          s'.pc = pcAt IDX_powOk ∧
          s'.getReg s0 = ctrBv.zeroExtend 64 ∧
          s'.getMem 0x2180#64 = d.extractLsb' 0 64 ∧
          s'.getMem 0x2188#64 = d.extractLsb' 64 64 ∧
          s'.getMem 0x2190#64 = d.extractLsb' 128 64 ∧
          s'.getMem 0x2198#64 = d.extractLsb' 192 64) →
        (fun exec => k (exec.charge cyc res.2)) <$>
          Riscv.execute signImage fuel' s' = cont res) →
      k <$> Riscv.execute signImage (fuel + S_POW_LOOP_MAX rem) s =
        (powGrindLoop msg r rem ctr >>= cont) := by
  intro rem
  induction rem with
  | zero =>
    intro ctr s fuel k cont hsum hpc hgp hs11 hs0 hs1 _ _ _ _ _ _ _ hcont
    have hctr : ctr = T_POW := by omega
    subst hctr
    have hf_beq : fetch signImage s = some (.base (.BEQ s0 s1 0x218#13)) := fetch_sign (i := 60) hpc rfl
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt IDX_haltFail)) :=
      (step_beq_taken hf_beq (by rw [hs0, hs1])).of_state_eq
        (by rw [hpc, show pcAt IDX_powLoop + signExtend13 0x218#13 = pcAt IDX_haltFail by decide])
    have hfuel : fuel + S_POW_LOOP_MAX 0 = fuel + 1 := by simp [S_POW_LOOP_MAX]
    rw [hfuel, map_execute_steps hbeq]
    simp only [powGrindLoop, pure_bind]
    exact hcont (none, 0) (s.setPC (pcAt IDX_haltFail)) fuel 1
      (le_refl _) (by simp [C_POW_LOOP_MAX])
      (getReg_setPC ..) ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)
      (fun _ _ => getMem_setPC ..) (fun _ => rfl) (fun _ _ h => by cases h)
  | succ rem ih =>
    intro ctr s fuel k cont hsum hpc hgp hs11 hs0 hs1 hm1 hm2 hm3 hm4 hr0 hr1 hr2 hcont
    have hTpow : T_POW = 40400000 := rfl
    have hctr_lt : ctr < T_POW := by omega
    have hf_beq : fetch signImage s = some (.base (.BEQ s0 s1 0x218#13)) := fetch_sign (i := 60) hpc rfl
    have hne : s.getReg s0 ≠ s.getReg s1 := by
      rw [hs0, hs1]; intro heq; have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ctr < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : T_POW < 2 ^ 64)] at ht; omega
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt 61)) :=
      (step_beq_not_taken hf_beq hne).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 61)
    have hblk1 := (pathRun_sound cfgNA signImage (pcAt 68) st1 15 (pcAt 61)
      stGpS11 blkSignPowPreHash.res blkSignPowPreHash (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st1 (pcAt 61) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblk1
    set st2 := blkSignPowPreHash.res.toState st1
    have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := rfl
    have h2_s11 : st2.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := rfl
    have h2_sp : st2.getReg sp = s.getReg sp := (show st2.getReg sp = st1.getReg sp from rfl).trans (getReg_setPC ..)
    have h2_s0 : st2.getReg s0 = BitVec.ofNat 64 ctr := (show st2.getReg s0 = st1.getReg s0 from rfl).trans ((getReg_setPC ..).trans hs0)
    have h2_s1 : st2.getReg s1 = BitVec.ofNat 64 T_POW := (show st2.getReg s1 = st1.getReg s1 from rfl).trans ((getReg_setPC ..).trans hs1)
    have h2_frame : ∀ a : Word, a.toNat ≠ 0x2000 → st2.getMem a = s.getMem a := fun a hne => by
      rw [toState_getMem_frame (by
        simp only [blkSignPowPreHash.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p rfl; simp only [Addr.eval]; intro heq; subst heq; exact hne (by decide))]
      exact getMem_setPC ..
    let ctrBv : Bytes 4 := BitVec.ofNat 32 ctr
    have h2_w0 : st2.getMem 0x2000#64 = (ctrBv.zeroExtend 64 <<< 32) ||| 2#64 := by
      have hraw : st2.getMem 0x2000#64 = ((st1.getReg s0 <<< ((32#64 : Word).toNat % 64)) ||| 2#64) := rfl
      have hctr_ze : ctrBv.zeroExtend 64 = BitVec.ofNat 64 ctr := by
        apply BitVec.eq_of_toNat_eq
        simp only [ctrBv, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : ctr < 2 ^ 32), Nat.mod_eq_of_lt (by omega : ctr < 2 ^ 64)]
      rw [hraw, hctr_ze, show st1.getReg s0 = BitVec.ofNat 64 ctr from (getReg_setPC ..).trans hs0]
      rfl
    have h2_in : hashInput st2 = qHmsg ctrBv msg r := by
      rw [hashInput_eq_words st2 0 rfl (by decide) (by rw [show st2.getReg .x10 = 0x2000#64 from rfl]; decide)]
      let ws : List Word :=
        [ (ctrBv.zeroExtend 64 <<< 32) ||| 2#64,
          msg.extractLsb' 0 64, msg.extractLsb' 64 64, msg.extractLsb' 128 64, msg.extractLsb' 192 64,
          r.extractLsb' 0 64, r.extractLsb' 64 64, (r.extractLsb' 128 8).zeroExtend 64 ]
      have hrw : st2.readWords (st2.getReg .x10) (8 * (0 + 1)) = ws := by
        have ha10 : st2.getReg .x10 = 0x2000#64 := rfl
        rw [ha10]
        change st2.readWords 0x2000#64 ws.length = ws
        refine readWords_eq_of_getElem st2 ws 0x2000#64 ?_
        intro i hi
        change i < 8 at hi
        interval_cases i
        · simpa [ws] using h2_w0
        · exact (h2_frame _ (by decide)).trans hm1
        · exact (h2_frame _ (by decide)).trans hm2
        · exact (h2_frame _ (by decide)).trans hm3
        · exact (h2_frame _ (by decide)).trans hm4
        · exact (h2_frame _ (by decide)).trans hr0
        · exact (h2_frame _ (by decide)).trans hr1
        · exact (h2_frame _ (by decide)).trans hr2
      rw [hrw]
      exact queryOfWords_qHmsg ctrBv msg r
    have hf_ec : fetch signImage st2 = some (.base .ECALL) := fetch_sign (i := 68) rfl rfl
    have h2_t0 : st2.getReg .x5 = 0 := rfl
    have h2_hv : hashArgumentsValid st2 = true :=
      hashArgsValid_of_regs (src := 0x2000#64) (len := 64#64) (dst := 0x2180#64) rfl rfl rfl (by decide)
    have hfuel1 : fuel + S_POW_LOOP_MAX (rem + 1) =
        (((fuel + S_POW_LOOP_MAX rem + blkSignPowNext.res.steps + 1 + blkSignPowCheck.res.steps) + 1) +
          blkSignPowPreHash.res.steps) + 1 := by
      simp only [S_POW_LOOP_MAX, S_POW_ITER]; ring
    rw [hfuel1, map_execute_steps hbeq, map_execute_steps hblk1,
      map_execute_hash _ hf_ec h2_t0 h2_hv, h2_in]
    conv_rhs => rw [powGrindLoop]
    simp only [hashHmsg, bind_assoc]
    refine bind_congr fun d => ?_
    set st3 := writeHash st2 d
    have h3_pc : st3.pc = pcAt 69 := by rw [SignFors.pc_writeHash]; change pcAt 68 + 4#64 = pcAt 69; decide
    have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (SignFors.getReg_writeHash st2 d gp).trans h2_gp
    have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (SignFors.getReg_writeHash st2 d s11).trans h2_s11
    have h3_sp : st3.getReg sp = s.getReg sp := (SignFors.getReg_writeHash st2 d sp).trans h2_sp
    have h3_s0 : st3.getReg s0 = BitVec.ofNat 64 ctr := (SignFors.getReg_writeHash st2 d s0).trans h2_s0
    have h3_s1 : st3.getReg s1 = BitVec.ofNat 64 T_POW := (SignFors.getReg_writeHash st2 d s1).trans h2_s1
    have h3_out := SignFors.getMem_writeHash_2180 st2 d rfl
    have h3_frame : ∀ a : Word,
        (a.toNat < 0x2000 ∨ (0x2008 ≤ a.toNat ∧ a.toNat < 0x2180) ∨ 0x21A0 ≤ a.toNat) →
        st3.getMem a = s.getMem a := fun a ha =>
      (SignFors.getMem_writeHash_2180_frame st2 d a rfl
        (by rcases ha with h | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr h])).trans
        (h2_frame a (by rcases ha with h | ⟨h, _⟩ | h <;> omega))
    have hblkC := (pathRun_sound cfgNA signImage (pcAt 73) st3 10 (pcAt 69)
      stGpS11 blkSignPowCheck.res blkSignPowCheck (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st3 (pcAt 69) h3_pc h3_gp h3_s11] at hblkC
    set st4 := blkSignPowCheck.res.toState st3
    have h4_pc : st4.pc = pcAt 73 := rfl
    have h4_t0 : st4.getReg t0 = (powVal d).zeroExtend 64 := by
      have hraw : st4.getReg t0 = (((st3.getMem 0x2180#64) <<< 40) >>> 40) := rfl
      rw [hraw, h3_out.1]; exact powVal_shift_eq d
    have h4_t1 : st4.getReg t1 = 150#64 := rfl
    have h4_mem : ∀ a : Word, st4.getMem a = st3.getMem a := fun _ => rfl
    have hf_bltu : fetch signImage st4 = some (.base (.BLTU t0 t1 0xC#13)) := fetch_sign (i := 73) h4_pc rfl
    have hult : BitVec.ult (st4.getReg t0) (st4.getReg t1) = powGood d := by
      rw [h4_t0, h4_t1, BitVec.ult_eq_decide]
      simp only [powGood, POW_THRESH, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (powVal d).isLt (show 2 ^ 24 < 2 ^ 64 by decide)),
        show 150 % 2 ^ 64 = 150 by decide]
      rfl
    rw [map_execute_steps hblkC]
    cases hpg : powGood d with
    | true =>
      simp only [ite_true, pure_bind]
      have hbr : Steps signImage st4 1 1 (st4.setPC (pcAt IDX_powOk)) :=
        (step_bltu_taken hf_bltu (hult.trans hpg)).of_state_eq
          (by rw [h4_pc, show pcAt 73 + signExtend13 0xC#13 = pcAt IDX_powOk by decide])
      rw [map_execute_steps hbr]
      have hcyc_le : 1 + blkSignPowPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks +
          blkSignPowCheck.res.cycles + 1 ≤ C_POW_LOOP_MAX (rem + 1) := by
        rw [blocks_qHmsg]; simp only [C_POW_LOOP_MAX, C_POW_ITER, Nat.add_mul, Nat.one_mul]; omega
      have hcharge : (fun r_1 : Execution => k (((((r_1.charge 1 0).charge blkSignPowCheck.res.cycles 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks) (qHmsg ctrBv msg r).blocks).charge
          blkSignPowPreHash.res.cycles 0).charge 1 0)) =
          (fun exec : Execution => k (exec.charge
            (1 + blkSignPowPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks +
              blkSignPowCheck.res.cycles + 1) 1)) := by
        funext exec; congr 1
        simp only [charge_charge, blocks_qHmsg]
        exact charge_eq (by omega) (by omega)
      rw [hcharge]
      refine hcont (some (ctrBv, d), 1) (st4.setPC (pcAt IDX_powOk))
        (fuel + S_POW_LOOP_MAX rem + blkSignPowNext.res.steps)
        (1 + blkSignPowPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks +
          blkSignPowCheck.res.cycles + 1)
        (by omega) hcyc_le
        ((getReg_setPC ..).trans h3_sp) ((getReg_setPC ..).trans rfl) ((getReg_setPC ..).trans rfl)
        (fun a ha => (getMem_setPC ..).trans ((h4_mem a).trans (h3_frame a ha)))
        (fun h => by cases h) ?_
      intro c' d' heq
      injection heq with hpair; injection hpair with hc' hd'
      subst hc'; subst hd'
      have hctr_ze : ctrBv.zeroExtend 64 = BitVec.ofNat 64 ctr := by
        apply BitVec.eq_of_toNat_eq
        simp only [ctrBv, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : ctr < 2 ^ 32), Nat.mod_eq_of_lt (by omega : ctr < 2 ^ 64)]
      exact ⟨rfl, ((@getReg_setPC st4 (pcAt IDX_powOk) s0).trans h3_s0).trans hctr_ze.symm,
        (getMem_setPC ..).trans h3_out.1, (getMem_setPC ..).trans h3_out.2.1,
        (getMem_setPC ..).trans h3_out.2.2.1, (getMem_setPC ..).trans h3_out.2.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, bind_assoc]
      have hbr : Steps signImage st4 1 1 (st4.setPC (pcAt 74)) :=
        (step_bltu_not_taken hf_bltu (hult.trans hpg)).of_state_eq (by rw [h4_pc]; rfl)
      set st5 := st4.setPC (pcAt 74)
      have hblkN := (pathRun_sound cfgNA signImage (pcAt IDX_powLoop) st5 10 (pcAt 74)
        stGpS11 blkSignPowNext.res blkSignPowNext (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq st5 (pcAt 74) rfl (getReg_setPC ..) (getReg_setPC ..)] at hblkN
      set st6 := blkSignPowNext.res.toState st5
      have h6_s0 : st6.getReg s0 = BitVec.ofNat 64 (ctr + 1) := by
        have hraw : st6.getReg s0 = st5.getReg s0 + 1#64 := rfl
        rw [hraw, show st5.getReg s0 = BitVec.ofNat 64 ctr from (getReg_setPC ..).trans h3_s0, ← BitVec.ofNat_add]
      have h6_s1 : st6.getReg s1 = BitVec.ofNat 64 T_POW := (@getReg_setPC st4 (pcAt 74) s1).trans h3_s1
      have h6_sp : st6.getReg sp = s.getReg sp := (@getReg_setPC st4 (pcAt 74) sp).trans h3_sp
      have h6_frame : ∀ a : Word,
          (a.toNat < 0x2000 ∨ (0x2008 ≤ a.toNat ∧ a.toNat < 0x2180) ∨ 0x21A0 ≤ a.toNat) →
          st6.getMem a = s.getMem a := fun a ha => (@getMem_setPC st4 (pcAt 74) a).trans (h3_frame a ha)
      rw [map_execute_steps hbr, map_execute_steps hblkN]
      have hcharge : (fun r_1 : Execution => k ((((((r_1.charge blkSignPowNext.res.cycles 0).charge 1 0).charge
          blkSignPowCheck.res.cycles 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks) (qHmsg ctrBv msg r).blocks).charge
          blkSignPowPreHash.res.cycles 0).charge 1 0)) =
          (fun exec : Execution => k (exec.charge C_POW_ITER 1)) := by
        funext exec; congr 1
        simp only [charge_charge, blocks_qHmsg, C_POW_ITER]
        exact charge_eq (by omega) (by omega)
      rw [hcharge]
      refine ih (ctr + 1) st6 fuel (fun exec => k (exec.charge C_POW_ITER 1))
        (fun p => cont (p.1, p.2 + 1)) (by omega) rfl rfl rfl h6_s0 h6_s1
        ((h6_frame _ (by decide)).trans hm1) ((h6_frame _ (by decide)).trans hm2)
        ((h6_frame _ (by decide)).trans hm3) ((h6_frame _ (by decide)).trans hm4)
        ((h6_frame _ (by decide)).trans hr0) ((h6_frame _ (by decide)).trans hr1)
        ((h6_frame _ (by decide)).trans hr2) ?_
      intro res s' fuel' cyc' hf' hcyc' hsp' hgp' hs11' hfr' hnone hsome
      have hcharge' : (fun exec : Execution => k ((exec.charge cyc' res.2).charge C_POW_ITER 1)) =
          (fun exec : Execution => k (exec.charge (C_POW_ITER + cyc') (res.2 + 1))) := by
        funext exec; congr 1; simp only [charge_charge]; exact charge_eq (by omega) (by omega)
      rw [hcharge']
      exact hcont (res.1, res.2 + 1) s' fuel' (C_POW_ITER + cyc') hf'
        (by simp only [C_POW_LOOP_MAX, Nat.add_mul, Nat.one_mul] at hcyc' ⊢; omega)
        (hsp'.trans h6_sp) hgp' hs11'
        (fun a ha => (hfr' a ha).trans (h6_frame a ha)) hnone hsome

theorem exec_powGrind {α : Type} (msg : Message) (r : Bytes 17)
    (s : MachineState) (fuel : Nat) (k : Execution → α)
    (cont : (Option (Bytes 4 × BitVec 256) × Nat) → OracleComp HashSpec α)
    (hpc : s.pc = pcAt 43)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hmsg : MsgLoaded msg s)
    (hr0 : s.getMem 0x3300#64 = r.extractLsb' 0 64)
    (hr1 : s.getMem 0x3308#64 = r.extractLsb' 64 64)
    (hr2 : s.getMem 0x3310#64 = (r.extractLsb' 128 8).zeroExtend 64)
    (hcont : ∀ (res : Option (Bytes 4 × BitVec 256) × Nat) (s' : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_POW_MAX →
      s'.getReg sp = s.getReg sp →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      (∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → s'.getMem a = s.getMem a) →
      (res.1 = none → s'.pc = pcAt IDX_haltFail) →
      (∀ ctrBv d, res.1 = some (ctrBv, d) →
        s'.pc = pcAt IDX_powOk ∧
        s'.getReg s0 = ctrBv.zeroExtend 64 ∧
        s'.getMem 0x2180#64 = d.extractLsb' 0 64 ∧
        s'.getMem 0x2188#64 = d.extractLsb' 64 64 ∧
        s'.getMem 0x2190#64 = d.extractLsb' 128 64 ∧
        s'.getMem 0x2198#64 = d.extractLsb' 192 64) →
      (fun exec => k (exec.charge cyc res.2)) <$>
        Riscv.execute signImage fuel' s' = cont res) :
    k <$> Riscv.execute signImage (fuel + S_POW_MAX) s = (powGrind msg r >>= cont) := by
  have hblkS := (pathRun_sound cfgNA signImage (pcAt IDX_powLoop) s 30 (pcAt 43)
    stGpS11 blkSignPowSetup.res blkSignPowSetup (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt 43) hpc hgp hs11] at hblkS
  set st1 := blkSignPowSetup.res.toState s
  have h1_s1 : st1.getReg s1 = BitVec.ofNat 64 T_POW := by
    change (((0x2687#64 : Word) <<< 12) + 0x480#64) = BitVec.ofNat 64 T_POW; decide
  have h1_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → st1.getMem a = s.getMem a := fun a ha =>
    toState_getMem_frame (by
      simp only [blkSignPowSetup.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))
  have hfuel : fuel + S_POW_MAX = (fuel + S_POW_LOOP_MAX T_POW) + blkSignPowSetup.res.steps := by
    unfold S_POW_MAX; omega
  rw [hfuel, map_execute_steps hblkS]
  unfold powGrind
  refine exec_powGrindLoop msg r T_POW 0 st1 fuel
    (fun exec => k (exec.charge blkSignPowSetup.res.cycles 0)) cont (by omega)
    rfl rfl rfl rfl h1_s1 hmsg.1 hmsg.2.1 hmsg.2.2.1 hmsg.2.2.2 hr0 hr1 hr2 ?_
  intro res s' fuel' cyc' hf' hcyc' hsp' hgp' hs11' hfr' hnone hsome
  have hcharge : (fun exec : Execution => k ((exec.charge cyc' res.2).charge blkSignPowSetup.res.cycles 0)) =
      (fun exec : Execution => k (exec.charge (blkSignPowSetup.res.cycles + cyc') res.2)) := by
    funext exec; congr 1; simp only [charge_charge]; exact charge_eq (by omega) (by omega)
  rw [hcharge]
  exact hcont res s' fuel' (blkSignPowSetup.res.cycles + cyc') hf'
    (by unfold C_POW_MAX; omega) hsp' hgp' hs11'
    (fun a ha => (hfr' a (by rcases ha with h | h; exact Or.inl h; exact Or.inr (Or.inr (by omega)))).trans (h1_frame a ha))
    hnone hsome

/-! ### 3a. Mixed-height FORS wire offsets -/

/-- Byte offset of FORS tree `t` inside the FORS wire region (`0, 240, …, 1440, 1664`; `1888` at `t = 8`). -/
def sigTreeOff (t : Nat) : Nat := 240 * t - 16 * (t - 6)

/-- Wire bytes of FORS tree `t`: `240` (tall, `t < 6`) or `224` (short). -/
def sigTreeLen (t : Nat) : Nat := if t < 6 then 240 else 224

theorem sigTreeOff_succ (t : Nat) : sigTreeOff (t + 1) = sigTreeOff t + sigTreeLen t := by
  unfold sigTreeOff sigTreeLen; split <;> omega

theorem sigTreeLen_le (t : Nat) : sigTreeLen t ≤ 240 := by
  unfold sigTreeLen; split <;> omega

theorem sigTreeOff_le (t : Nat) (ht : t ≤ 8) : sigTreeOff t ≤ 1888 := by
  unfold sigTreeOff; omega

theorem sigTreeOff_add_len_le (j t : Nat) (h : j < t) : sigTreeOff j + sigTreeLen j ≤ sigTreeOff t := by
  unfold sigTreeOff sigTreeLen; split <;> omega

theorem sigTreeLen_eq (t : Fin 8) : sigTreeLen t.val = 16 * (forsHm1 t + 2) := by
  unfold sigTreeLen
  by_cases h : t.val < 6
  · rw [if_pos h, forsHm1_of_lt h]
  · rw [if_neg h, forsHm1_of_ge h]

/-! ### 3b. Mixed-height FORS wire layout: per-tree bytes → whole FORS region -/

/-- A short-tree wire encoding agrees bitwise with the first `224 B` of the uniform 14-slot encoding. -/
private theorem encodeForsShortTreeSig_getLsbD (x : ForsTreeSig) (q : Nat) (hq : q < 8 * 224) :
    (encodeForsShortTreeSig x).getLsbD q = (encodeForsTreeSig x).getLsbD q := by
  simp only [encodeForsShortTreeSig, encodeForsTreeSig, BitVec.getLsbD_cast, getLsbD_leCat]
  by_cases h128 : q < 128
  · simp only [h128, ite_true]
  · simp only [h128, ite_false]
    rw [getLsbD_leCatVec, getLsbD_leCatVec]
    split_ifs with h1 h2 <;> first | rfl | omega

private theorem fors_w_eq : 8 * FORS_TREE_BYTES = 1920 := by decide
private theorem fors_ws_eq : 8 * FORS_SHORT_TREE_BYTES = 1792 := by decide

/-- Bytes `[sigTreeOff j, sigTreeOff j + sigTreeLen j)` of the FORS wire region are the leading bytes
of the uniform encoding of tree `j`. -/
private theorem extract_encodeForsSig_tree (f : ForsSig) (j : Fin 8) (i : Nat)
    (hi : i < sigTreeLen j.val) :
    (encodeForsSig f).extractLsb' (8 * (sigTreeOff j.val + i)) 8 =
      (encodeForsTreeSig (f j)).extractLsb' (8 * i) 8 := by
  have hj8 := j.isLt
  have hw := fors_w_eq
  have hws := fors_ws_eq
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, encodeForsSig,
    BitVec.getLsbD_cast, getLsbD_leCat]
  by_cases h6 : j.val < 6
  · have hlen : i < 240 := by unfold sigTreeLen at hi; rw [if_pos h6] at hi; exact hi
    have hoff : sigTreeOff j.val = 240 * j.val := by unfold sigTreeOff; omega
    have hdiv : (8 * (sigTreeOff j.val + i) + b) / (8 * FORS_TREE_BYTES) = j.val := by
      rw [hw, hoff]; omega
    have hmod : (8 * (sigTreeOff j.val + i) + b) % (8 * FORS_TREE_BYTES) = 8 * i + b := by
      rw [hw, hoff]; omega
    have key : ∀ (x : Fin 6) (m : Nat), x.val = j.val → m = 8 * i + b →
        (encodeForsTreeSig (f (⟨x.val, by omega⟩ : Fin 8))).getLsbD m =
          (encodeForsTreeSig (f j)).getLsbD (8 * i + b) := by
      intro x m h1 h2; subst h2
      have hj : (⟨x.val, by omega⟩ : Fin 8) = j := Fin.ext h1
      rw [hj]
    rw [if_pos (by rw [hw, hoff]; omega), getLsbD_leCatVec, dif_pos (by rw [hw, hoff]; omega)]
    exact key _ _ hdiv hmod
  · have hlen : i < 224 := by unfold sigTreeLen at hi; rw [if_neg h6] at hi; exact hi
    have hoff : sigTreeOff j.val = 1440 + 224 * (j.val - 6) := by unfold sigTreeOff; omega
    have hdiv : 6 + (8 * (sigTreeOff j.val + i) + b - 6 * (8 * FORS_TREE_BYTES)) /
        (8 * FORS_SHORT_TREE_BYTES) = j.val := by
      rw [hw, hws, hoff]; omega
    have hmod : (8 * (sigTreeOff j.val + i) + b - 6 * (8 * FORS_TREE_BYTES)) %
        (8 * FORS_SHORT_TREE_BYTES) = 8 * i + b := by
      rw [hw, hws, hoff]; omega
    have key : ∀ (x : Fin 2) (m : Nat), 6 + x.val = j.val → m = 8 * i + b →
        (encodeForsShortTreeSig (f (⟨6 + x.val, by omega⟩ : Fin 8))).getLsbD m =
          (encodeForsTreeSig (f j)).getLsbD (8 * i + b) := by
      intro x m h1 h2; subst h2
      have hj : (⟨6 + x.val, by omega⟩ : Fin 8) = j := Fin.ext h1
      rw [hj]
      exact encodeForsShortTreeSig_getLsbD (f j) _ (by omega)
    rw [if_neg (by rw [hw, hoff]; omega), getLsbD_leCatVec, dif_pos (by rw [hw, hws, hoff]; omega)]
    exact key _ _ hdiv hmod

/-- Per-tree signature bytes assemble into the exact FORS wire region `encodeForsSig`. -/
private theorem forsRegion_of_trees (f : ForsSig) (s : MachineState)
    (h : ∀ j : Fin 8, ∀ i < sigTreeLen j.val,
      s.getByte (BitVec.ofNat 64 (0x95 + sigTreeOff j.val) + BitVec.ofNat 64 i) =
        (encodeForsTreeSig (f j)).extractLsb' (8 * i) 8) :
    ∀ i < FORS_BYTES, s.getByte (0x95#64 + BitVec.ofNat 64 i) =
      (encodeForsSig f).extractLsb' (8 * i) 8 := by
  intro i hi
  have hi' : i < 1888 := by have := fors_bytes_eq; omega
  obtain ⟨j, k, hk, hik⟩ : ∃ (j : Fin 8) (k : Nat), k < sigTreeLen j.val ∧ i = sigTreeOff j.val + k := by
    by_cases h1440 : i < 1440
    · refine ⟨⟨i / 240, by omega⟩, i % 240, ?_, ?_⟩
      · show i % 240 < sigTreeLen (i / 240)
        unfold sigTreeLen; rw [if_pos (by omega)]; omega
      · show i = sigTreeOff (i / 240) + i % 240
        unfold sigTreeOff; omega
    · refine ⟨⟨6 + (i - 1440) / 224, by omega⟩, (i - 1440) % 224, ?_, ?_⟩
      · show (i - 1440) % 224 < sigTreeLen (6 + (i - 1440) / 224)
        unfold sigTreeLen; rw [if_neg (by omega)]; omega
      · show i = sigTreeOff (6 + (i - 1440) / 224) + (i - 1440) % 224
        unfold sigTreeOff; omega
  have hjoff : sigTreeOff j.val + sigTreeLen j.val ≤ 1888 := by
    rw [← sigTreeOff_succ]; exact sigTreeOff_le _ (by have := j.isLt; omega)
  have haddr : (0x95#64 : Word) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 (0x95 + sigTreeOff j.val) + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr, h j k hk, hik]
  exact (extract_encodeForsSig_tree f j k hk).symm

/-! ### 4. `exec_forsLoop` (`idx 97..125`): 8-tree mixed-height FORS signing loop -/

/-- Compressions spent building FORS trees `tIdx .. tIdx + rem - 1`. -/
def forsRemComps : Nat → Nat → Nat
  | _, 0 => 0
  | tIdx, rem + 1 =>
      (if tIdx < 6 then FORS_TREE_COMPRESSIONS else FORS_SHORT_TREE_COMPRESSIONS) +
        forsRemComps (tIdx + 1) rem

theorem forsRemComps_all : forsRemComps 0 8 + FORS_ROOTS_COMPRESSIONS = FORS_SIGN_COMPRESSIONS := by
  decide

private theorem forsTreeCompressions_hm1 (t : Fin 8) :
    forsTreeCompressions (forsHm1 t) =
      if t.val < 6 then FORS_TREE_COMPRESSIONS else FORS_SHORT_TREE_COMPRESSIONS := by
  by_cases h : t.val < 6
  · rw [forsHm1_of_lt h, if_pos h]; decide
  · rw [forsHm1_of_ge h, if_neg h]; decide

private theorem S_FORS_MAX_hm1_le (t : Fin 8) : S_FORS_MAX (forsHm1 t) ≤ S_FORS_MAX 13 := by
  by_cases h : t.val < 6
  · rw [forsHm1_of_lt h]
  · rw [forsHm1_of_ge h, show S_FORS_MAX 13 = 2 * S_FORS_MAX 12 + S_FORS_REC_MAX from rfl]; omega

private theorem C_FORS_MAX_hm1_le (t : Fin 8) : C_FORS_MAX (forsHm1 t) ≤ C_FORS_MAX 13 := by
  by_cases h : t.val < 6
  · rw [forsHm1_of_lt h]
  · rw [forsHm1_of_ge h, show C_FORS_MAX 13 = 2 * C_FORS_MAX 12 + C_FORS_REC_MAX from rfl]; omega

/-- Address of the running FORS index word (`SIGN_HMSG` w2 for trees `0..3`, w3 for trees `4..7`). -/
def forsWordAddr (tIdx : Nat) : Word := if tIdx < 4 then 0x3330#64 else 0x3338#64

private theorem forsWordAddr_ne (tIdx : Nat) : forsWordAddr tIdx ≠ 0x3368#64 := by
  unfold forsWordAddr; split <;> decide

private theorem evalAddr_forsWord (tIdx : Nat) (ht : tIdx < 8) :
    BinOp.eval .sll (BinOp.eval .srl (BitVec.ofNat 64 tIdx) 2#64) 3#64 + 0x3330#64 =
      forsWordAddr tIdx := by
  interval_cases tIdx <;> first | rfl | decide

private theorem evalAddr_forsWord' (tIdx : Nat) (ht : tIdx < 8) :
    BinOp.eval .add (BinOp.eval .sll (BinOp.eval .srl (BitVec.ofNat 64 tIdx) 2#64) 3#64) 0x3330#64 =
      forsWordAddr tIdx :=
  evalAddr_forsWord tIdx ht

private theorem eval_forsLeafShift (tIdx : Nat) (ht : tIdx < 8) (w : Word) :
    BinOp.eval .srl (BinOp.eval .sll w 50#64)
        (BinOp.eval .sub 51#64 (BinOp.eval .sltu (BitVec.ofNat 64 tIdx) 6#64)) =
      (w <<< 50) >>> (if tIdx < 6 then 50 else 51) := by
  interval_cases tIdx <;> rfl

private theorem eval_forsHeightArg (tIdx : Nat) (ht : tIdx < 8) :
    BinOp.eval .add (BinOp.eval .sltu (BitVec.ofNat 64 tIdx) 6#64) 12#64 =
      BitVec.ofNat 64 (if tIdx < 6 then 13 else 12) := by
  interval_cases tIdx <;> first | rfl | decide

private theorem eval_forsCopyLen (tIdx : Nat) (ht : tIdx < 8) :
    BinOp.eval .add (BinOp.eval .sll (BinOp.eval .sltu (BitVec.ofNat 64 tIdx) 6#64) 4#64) 224#64 =
      BitVec.ofNat 64 (sigTreeLen tIdx) := by
  interval_cases tIdx <;> first | rfl | decide

private theorem eval_forsSigPtr (x tIdx : Nat) (ht : tIdx < 8) :
    BinOp.eval .add (BinOp.eval .add (BitVec.ofNat 64 x)
        (BinOp.eval .sll (BinOp.eval .sltu (BitVec.ofNat 64 tIdx) 6#64) 4#64)) 224#64 =
      BitVec.ofNat 64 (x + sigTreeLen tIdx) := by
  have h := eval_forsCopyLen tIdx ht
  simp only [BinOp.eval] at h ⊢
  rw [BitVec.add_assoc, h, ← BitVec.ofNat_add]

private theorem ushiftRight_ushiftRight' (x : Word) (a b : Nat) : (x >>> a) >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  congr 1; omega

/-- Leaf index of tree `t` from the running index word: the 14-bit field (tall) or the field
shifted right by one bit (short). -/
private theorem forsLeaf_shift (d : BitVec 256) (t : Fin 8) :
    (((if t.val < 4 then (d.extractLsb' 128 64) >>> (14 * t.val)
        else (d.extractLsb' 192 64) >>> (14 * (t.val - 4))) <<< 50) >>>
          (if t.val < 6 then 50 else 51)) =
      BitVec.ofNat 64 (forsLeafIdx t (hmsgForsIdx d t)) := by
  have hbase : (((if t.val < 4 then (d.extractLsb' 128 64) >>> (14 * t.val)
        else (d.extractLsb' 192 64) >>> (14 * (t.val - 4))) <<< 50) >>> 50) =
      (hmsgForsIdx d t).zeroExtend 64 := by
    by_cases h4 : t.val < 4
    · rw [if_pos h4]; exact hmsgForsIdx_shift_lo d t h4
    · rw [if_neg h4]; exact hmsgForsIdx_shift_hi d t h4
  have hlt := (hmsgForsIdx d t).isLt
  have hze : (hmsgForsIdx d t).zeroExtend 64 = BitVec.ofNat 64 (hmsgForsIdx d t).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (hmsgForsIdx d t).isLt (show 2 ^ 14 < 2 ^ 64 by decide))]
  by_cases h6 : t.val < 6
  · rw [if_pos h6, hbase, hze, forsLeafIdx_of_lt h6]
  · rw [if_neg h6, show (51 : Nat) = 50 + 1 from rfl, ← ushiftRight_ushiftRight', hbase, hze,
      forsLeafIdx_of_ge h6]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega

def S_FORS_ITER : Nat :=
  1 + blkSignForsCall.res.steps + S_FORS_MAX 13 + blkSignForsPostTree.res.steps +
    (7 * 240 + 2) + blkSignForsNext.res.steps
def C_FORS_ITER : Nat :=
  1 + blkSignForsCall.res.cycles + C_FORS_MAX 13 + blkSignForsPostTree.res.cycles +
    (7 * 240 + 2) + blkSignForsNext.res.cycles
def S_FORS_LOOP_MAX (rem : Nat) : Nat := rem * S_FORS_ITER + 1
def C_FORS_LOOP_MAX (rem : Nat) : Nat := rem * C_FORS_ITER + 1

theorem exec_forsLoop {α : Type} (sk : SecretKey) (r : Bytes 17) (powCtr : Bytes 4) (d : BitVec 256) :
    ∀ (rem tIdx : Nat) (roots : Fin 8 → Bytes 16) (sigs : ForsSig)
      (s : MachineState) (fuel : Nat) (k : Execution → α)
      (cont : ((Fin 8 → Bytes 16) × ForsSig) → OracleComp HashSpec α),
      tIdx + rem = 8 →
      s.pc = pcAt IDX_forsLoop →
      s.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s10 = posW0Base (hmsgPos d) →
      s.getReg s9 = BitVec.ofNat 64 tIdx →
      s.getReg s8 = BitVec.ofNat 64 (0x95 + sigTreeOff tIdx) →
      s.getReg s7 = 8#64 →
      SkLoaded sk s →
      s.getMem 0x3330#64 = (d.extractLsb' 128 64) >>> (14 * min tIdx 4) →
      s.getMem 0x3338#64 = (d.extractLsb' 192 64) >>> (14 * (tIdx - 4)) →
      s.getMem 0x3360#64 = (hmsgPos d).zeroExtend 64 →
      (∀ i < 17, s.getByte (0x80#64 + BitVec.ofNat 64 i) = r.extractLsb' (8 * i) 8) →
      (∀ i < 4, s.getByte (0x91#64 + BitVec.ofNat 64 i) = powCtr.extractLsb' (8 * i) 8) →
      (∀ j : Fin 8, j.val < tIdx →
        s.getMem (0x2200#64 + BitVec.ofNat 64 (16 * j.val)) = lo64 (roots j) ∧
        s.getMem (0x2208#64 + BitVec.ofNat 64 (16 * j.val)) = hi64 (roots j)) →
      (∀ j : Fin 8, j.val < tIdx → ∀ i < sigTreeLen j.val,
        s.getByte (BitVec.ofNat 64 (0x95 + sigTreeOff j.val) + BitVec.ofNat 64 i) =
          (encodeForsTreeSig (sigs j)).extractLsb' (8 * i) 8) →
      (∀ (res : (Fin 8 → Bytes 16) × ForsSig) (s' : MachineState) (fuel' cyc : Nat),
        fuel ≤ fuel' →
        cyc ≤ C_FORS_LOOP_MAX rem →
        s'.pc = pcAt IDX_forsDone →
        s'.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        s'.getReg s10 = posW0Base (hmsgPos d) →
        s'.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) →
        SkLoaded sk s' →
        s'.getMem 0x3360#64 = (hmsgPos d).zeroExtend 64 →
        (∀ j : Fin 8,
          s'.getMem (0x2200#64 + BitVec.ofNat 64 (16 * j.val)) = lo64 (res.1 j) ∧
          s'.getMem (0x2208#64 + BitVec.ofNat 64 (16 * j.val)) = hi64 (res.1 j)) →
        SigPrefixLoaded r powCtr res.2 s' →
        (fun exec => k (exec.charge cyc (forsRemComps tIdx rem))) <$>
          Riscv.execute signImage fuel' s' = cont res) →
      k <$> Riscv.execute signImage (fuel + S_FORS_LOOP_MAX rem) s =
        (forsSignTreesGen forsHm1 (hmsgPos d) (forsLeafIdxs (hmsgForsIdx d)) sk rem tIdx roots sigs
          >>= cont) := by
  intro rem
  induction rem with
  | zero =>
    intro tIdx roots sigs s fuel k cont hsum hpc hsp hgp hs11 hs10 hs9 hs8 hs7
      hsk _ _ hmpos hrbytes hpbytes hroots hsigs hcont
    have ht8 : tIdx = 8 := by omega
    subst ht8
    have hf_beq : fetch signImage s = some (.base (.BEQ s9 s7 0x74#13)) := fetch_sign (i := 97) hpc rfl
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt IDX_forsDone)) :=
      (step_beq_taken hf_beq (by rw [hs9, hs7])).of_state_eq
        (by rw [hpc, show pcAt IDX_forsLoop + signExtend13 0x74#13 = pcAt IDX_forsDone by decide])
    have hfuel : fuel + S_FORS_LOOP_MAX 0 = fuel + 1 := by simp [S_FORS_LOOP_MAX]
    rw [hfuel, map_execute_steps hbeq]
    simp only [forsSignTreesGen, pure_bind]
    exact hcont (roots, sigs) (s.setPC (pcAt IDX_forsDone)) fuel 1 (le_refl _) (by simp [C_FORS_LOOP_MAX])
      rfl ((getReg_setPC ..).trans hsp) ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)
      ((getReg_setPC ..).trans hs10) ((getReg_setPC ..).trans (hs8.trans rfl))
      ⟨(getMem_setPC ..).trans hsk.1, (getMem_setPC ..).trans hsk.2.1,
       (getMem_setPC ..).trans hsk.2.2.1, (getMem_setPC ..).trans hsk.2.2.2⟩
      ((getMem_setPC ..).trans hmpos)
      (fun j => ⟨(getMem_setPC ..).trans (hroots j j.isLt).1, (getMem_setPC ..).trans (hroots j j.isLt).2⟩)
      ⟨fun i hi => (getByte_setPC ..).trans (hrbytes i hi),
       fun i hi => (getByte_setPC ..).trans (hpbytes i hi),
       forsRegion_of_trees sigs _ (fun j i hi => (getByte_setPC ..).trans (hsigs j j.isLt i hi))⟩
  | succ rem ih =>
    intro tIdx roots sigs s fuel k cont hsum hpc hsp hgp hs11 hs10 hs9 hs8 hs7
      hsk hd2 hd3 hmpos hrbytes hpbytes hroots hsigs hcont
    have ht_lt : tIdx < 8 := by omega
    let t : Fin 8 := ⟨tIdx, ht_lt⟩
    have hhm_le : forsHm1 t ≤ 13 := forsHm1_le t
    have hlen_le : sigTreeLen tIdx ≤ 240 := sigTreeLen_le tIdx
    have hoff_le : sigTreeOff tIdx + sigTreeLen tIdx ≤ 1888 := by
      rw [← sigTreeOff_succ]; exact sigTreeOff_le _ (by omega)
    have hoff0 : sigTreeOff tIdx ≤ 1888 := by omega
    have hSmax := S_FORS_MAX_hm1_le t
    have hCmax := C_FORS_MAX_hm1_le t
    have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
    -- 1. idx 97: beq s9 s7 (not taken) -> pcAt 98
    have hf_beq : fetch signImage s = some (.base (.BEQ s9 s7 0x74#13)) := fetch_sign (i := 97) hpc rfl
    have hne8 : s.getReg s9 ≠ s.getReg s7 := by
      rw [hs9, hs7]; intro heq; have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tIdx < 2 ^ 64),
        show 8 % 2 ^ 64 = 8 by decide] at ht; omega
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt 98)) :=
      (step_beq_not_taken hf_beq hne8).of_state_eq (by rw [hpc]; rfl)
    set s98 := s.setPC (pcAt 98)
    have h98_gp : s98.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_setPC ..).trans hgp
    have h98_s11 : s98.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_setPC ..).trans hs11
    have h98_s9 : s98.getReg s9 = BitVec.ofNat 64 tIdx := (getReg_setPC ..).trans hs9
    have h98_sp : s98.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := (getReg_setPC ..).trans hsp
    have h98_s10 : s98.getReg s10 = posW0Base (hmsgPos d) := (getReg_setPC ..).trans hs10
    have h98_s8 : s98.getReg s8 = BitVec.ofNat 64 (0x95 + sigTreeOff tIdx) := (getReg_setPC ..).trans hs8
    have h98_s7 : s98.getReg s7 = 8#64 := (getReg_setPC ..).trans hs7
    have h98_mem : ∀ a : Word, s98.getMem a = s.getMem a := fun a => getMem_setPC ..
    -- 2. blkSignForsCall (98..112 -> IDX_procForsTree): index-word select, leaf index, height
    have hblkC := (pathRun_sound cfgNA signImage (pcAt IDX_procForsTree) s98 20 (pcAt 98)
      stGpS11 blkSignForsCall.res blkSignForsCall (by
        intro o ho
        simp only [blkSignForsCall.res, List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho
        simp only [Oblig.holds, Addr.eval, E.eval]
        rw [h98_s9, evalAddr_forsWord tIdx ht_lt]
        unfold forsWordAddr; split <;> decide)).1
    rw [stGpS11_toState_eq s98 (pcAt 98) rfl h98_gp h98_s11] at hblkC
    set sC := blkSignForsCall.res.toState s98
    have hC_rawmem : ∀ a : Word, sC.getMem a =
        (if a = 0x3368#64 then sC.getMem 0x3368#64 else
          if a = BinOp.eval .sll (BinOp.eval .srl (s98.getReg s9) 2#64) 3#64 + 0x3330#64 then
            BinOp.eval .srl (s98.getMem (BinOp.eval .add
              (BinOp.eval .sll (BinOp.eval .srl (s98.getReg s9) 2#64) 3#64) 0x3330#64)) 14#64
          else s98.getMem a) := fun a => rfl
    have hC_wsel : s98.getMem (forsWordAddr tIdx) =
        (if tIdx < 4 then (d.extractLsb' 128 64) >>> (14 * tIdx)
          else (d.extractLsb' 192 64) >>> (14 * (tIdx - 4))) := by
      unfold forsWordAddr
      by_cases ht4 : tIdx < 4
      · rw [if_pos ht4, if_pos ht4, h98_mem, hd2, Nat.min_eq_left (by omega)]
      · rw [if_neg ht4, if_neg ht4, h98_mem, hd3]
    have hC_tgt : sC.getMem 0x3368#64 = BitVec.ofNat 64 (forsLeafIdx t (hmsgForsIdx d t)) := by
      have hraw : sC.getMem 0x3368#64 =
          BinOp.eval .srl (BinOp.eval .sll (s98.getMem (BinOp.eval .add
            (BinOp.eval .sll (BinOp.eval .srl (s98.getReg s9) 2#64) 3#64) 0x3330#64)) 50#64)
            (BinOp.eval .sub 51#64 (BinOp.eval .sltu (s98.getReg s9) 6#64)) := rfl
      rw [hraw, h98_s9, evalAddr_forsWord' tIdx ht_lt, eval_forsLeafShift tIdx ht_lt, hC_wsel]
      exact forsLeaf_shift d t
    have hC_a0 : sC.getReg a0 = BitVec.ofNat 64 (forsHm1 t) := by
      have hraw : sC.getReg a0 = BinOp.eval .add (BinOp.eval .sltu (s98.getReg s9) 6#64) 12#64 := rfl
      rw [hraw, h98_s9, eval_forsHeightArg tIdx ht_lt]
      by_cases h6 : tIdx < 6
      · rw [if_pos h6, forsHm1_of_lt (t := t) h6]
      · rw [if_neg h6, forsHm1_of_ge (t := t) h6]
    have hC_frame : ∀ a : Word, a.toNat ≠ 0x3368 → a.toNat ≠ 0x3330 → a.toNat ≠ 0x3338 →
        sC.getMem a = s.getMem a := fun a h1 h2 h3 => by
      rw [hC_rawmem a, if_neg (by intro heq; subst heq; exact h1 (by decide)), h98_s9,
        evalAddr_forsWord tIdx ht_lt,
        if_neg (by unfold forsWordAddr; split <;> (intro heq; subst heq; first | exact h2 (by decide) | exact h3 (by decide)))]
      exact h98_mem a
    have hC_word : sC.getMem (forsWordAddr tIdx) = (s98.getMem (forsWordAddr tIdx)) >>> 14 := by
      rw [hC_rawmem (forsWordAddr tIdx), if_neg (forsWordAddr_ne tIdx), h98_s9,
        evalAddr_forsWord tIdx ht_lt, evalAddr_forsWord' tIdx ht_lt, if_pos rfl]
      rfl
    have hC_w2 : sC.getMem 0x3330#64 = (d.extractLsb' 128 64) >>> (14 * min (tIdx + 1) 4) := by
      by_cases ht4 : tIdx < 4
      · have ha : forsWordAddr tIdx = 0x3330#64 := if_pos ht4
        have hw := hC_word; rw [hC_wsel, ha, if_pos ht4] at hw
        rw [hw, ushiftRight_ushiftRight', Nat.min_eq_left (by omega),
          show 14 * (tIdx + 1) = 14 * tIdx + 14 by omega]
      · have ha : forsWordAddr tIdx = 0x3338#64 := if_neg ht4
        rw [hC_rawmem 0x3330#64, if_neg (by decide), h98_s9, evalAddr_forsWord tIdx ht_lt, ha,
          if_neg (by decide), h98_mem, hd2, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    have hC_w3 : sC.getMem 0x3338#64 = (d.extractLsb' 192 64) >>> (14 * (tIdx + 1 - 4)) := by
      by_cases ht4 : tIdx < 4
      · have ha : forsWordAddr tIdx = 0x3330#64 := if_pos ht4
        rw [hC_rawmem 0x3338#64, if_neg (by decide), h98_s9, evalAddr_forsWord tIdx ht_lt, ha,
          if_neg (by decide), h98_mem, hd3,
          show tIdx - 4 = 0 by omega, show tIdx + 1 - 4 = 0 by omega]
      · have ha : forsWordAddr tIdx = 0x3338#64 := if_neg ht4
        have hw := hC_word; rw [hC_wsel, ha, if_neg ht4] at hw
        rw [hw, ushiftRight_ushiftRight',
          show 14 * (tIdx + 1 - 4) = 14 * (tIdx - 4) + 14 by omega]
    have hC_sp : sC.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := h98_sp
    have hC_s10 : sC.getReg s10 = posW0Base (hmsgPos d) := h98_s10
    have hC_s9 : sC.getReg s9 = BitVec.ofNat 64 tIdx := h98_s9
    have hC_s8 : sC.getReg s8 = BitVec.ofNat 64 (0x95 + sigTreeOff tIdx) := h98_s8
    have hC_s7 : sC.getReg s7 = 8#64 := h98_s7
    have hspC : (sC.getReg sp).toNat = MEMORY_BYTES := by rw [hC_sp]; decide
    have hfuel1 : fuel + S_FORS_LOOP_MAX (rem + 1) =
        (((fuel + S_FORS_LOOP_MAX rem + blkSignForsNext.res.steps + (7 * 240 + 2) +
            blkSignForsPostTree.res.steps + (S_FORS_MAX 13 - S_FORS_MAX (forsHm1 t))) +
            S_FORS_MAX (forsHm1 t)) + blkSignForsCall.res.steps) + 1 := by
      simp only [S_FORS_LOOP_MAX, S_FORS_ITER, Nat.add_mul, Nat.one_mul]; omega
    rw [hfuel1, map_execute_steps hbeq, map_execute_steps hblkC]
    conv_rhs => rw [forsSignTreesGen]
    simp only [ht_lt, dite_true, bind_assoc]
    -- 3. SignFors.exec_forsTree (h = forsHm1 t, startPair = 0)
    refine exec_forsTree (hmsgPos d) t sk (forsLeafIdx t (hmsgForsIdx d t))
      (by have := forsLeafIdx_lt t (hmsgForsIdx d t)
          have h2 : 2 * 2 ^ forsHm1 t ≤ 2 * 2 ^ 13 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hhm_le)
          omega)
      (forsHm1 t) 0 sC
      (fuel + S_FORS_LOOP_MAX rem + blkSignForsNext.res.steps + (7 * 240 + 2) +
        blkSignForsPostTree.res.steps + (S_FORS_MAX 13 - S_FORS_MAX (forsHm1 t)))
      _ _ hhm_le (Nat.zero_mod _)
      (by rw [Nat.zero_add]; exact Nat.pow_le_pow_right (by decide) hhm_le)
      rfl rfl rfl hC_s10 hC_s9 hC_a0 rfl
      (by rw [hspC]; omega)
      (Nat.le_of_eq hspC)
      (by rw [hspC]; decide)
      (by change (pcAt 113).toNat % 2 = 0; decide)
      ⟨(hC_frame _ (by decide) (by decide) (by decide)).trans hsk.1,
       (hC_frame _ (by decide) (by decide) (by decide)).trans hsk.2.1,
       (hC_frame _ (by decide) (by decide) (by decide)).trans hsk.2.2.1,
       (hC_frame _ (by decide) (by decide) (by decide)).trans hsk.2.2.2⟩
      hC_tgt ?_
    intro ⟨root, auth, skVal⟩ sF fuelF cycF hfF hcycF hF_pc hF_a0 hF_a1 hF_cs hF_hit _
    have hIn : ForsInSubtree (forsLeafIdx t (hmsgForsIdx d t)) (forsHm1 t) 0 :=
      ⟨Nat.zero_le _, by have := forsLeafIdx_lt t (hmsgForsIdx d t); omega⟩
    obtain ⟨hF_harv, hF_out⟩ := hF_hit hIn
    have hF_pc' : sF.pc = pcAt 113 := hF_pc
    have hF_sp : sF.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := hF_cs.1.trans hC_sp
    have hF_gp : sF.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := hF_cs.2.1
    have hF_s11 : sF.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := hF_cs.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hF_s10 : sF.getReg s10 = posW0Base (hmsgPos d) := hF_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hC_s10
    have hF_s9 : sF.getReg s9 = BitVec.ofNat 64 tIdx := hF_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans hC_s9
    have hF_s8 : sF.getReg s8 = BitVec.ofNat 64 (0x95 + sigTreeOff tIdx) := hF_cs.2.2.2.2.2.2.2.2.2.2.1.trans hC_s8
    have hF_s7 : sF.getReg s7 = 8#64 := hF_cs.2.2.2.2.2.2.2.2.2.1.trans hC_s7
    have hF_frameC : ∀ a : Word,
        (a.toNat < 0x2000 ∨ (0x2200 ≤ a.toNat ∧ a.toNat < 0x3200) ∨ (0x3300 ≤ a.toNat ∧ a.toNat < 0x3368)) →
        sF.getMem a = sC.getMem a := fun a ha => by
      have hout : OutsideForsHit (sC.getReg sp).toNat (forsHm1 t) a := by
        rw [hspC]
        refine ⟨⟨?_, Or.inl (by rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)⟩, ?_⟩
        · rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h; exact Or.inr (by omega)]
        · rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr (by omega)]
      exact hF_out a hout
    have hF_frame : ∀ a : Word,
        (a.toNat < 0x2000 ∨ (0x2200 ≤ a.toNat ∧ a.toNat < 0x3200) ∨ (0x3340 ≤ a.toNat ∧ a.toNat < 0x3368)) →
        sF.getMem a = s.getMem a := fun a ha =>
      (hF_frameC a (by rcases ha with h | h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨by omega, h2⟩))).trans
        (hC_frame a (by rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
          (by rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩ <;> omega)
          (by rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩ <;> omega))
    -- 4. blkSignForsPostTree (113..123 -> IDX_procMemcpyBytes)
    have hF_s9_shl4 : (sF.getReg s9 <<< 4) = BitVec.ofNat 64 (16 * tIdx) := by
      rw [hF_s9]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hP_addr0 : (sF.getReg s9 <<< 4) + 0x2200#64 = 0x2200#64 + BitVec.ofNat 64 (16 * tIdx) := by
      rw [hF_s9_shl4, BitVec.add_comm]
    have hP_addr1 : (sF.getReg s9 <<< 4) + 0x2208#64 = 0x2208#64 + BitVec.ofNat 64 (16 * tIdx) := by
      rw [hF_s9_shl4, BitVec.add_comm]
    have hP_to0 : (0x2200#64 + BitVec.ofNat 64 (16 * tIdx)).toNat = 0x2200 + 16 * tIdx :=
      toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2200#64 : Word).toNat = 0x2200 by decide]; omega) (by decide)
    have hP_to1 : (0x2208#64 + BitVec.ofNat 64 (16 * tIdx)).toNat = 0x2208 + 16 * tIdx :=
      toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2208#64 : Word).toNat = 0x2208 by decide]; omega) (by decide)
    have hblkPT := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) sF 15 (pcAt IDX_forsPostTree)
      stGpS11 blkSignForsPostTree.res blkSignForsPostTree (by
        intro o ho
        simp only [blkSignForsPostTree.res, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, show (4#64 : Word).toNat % 64 = 4 by decide, hP_addr1]
          unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES, hP_to1]; omega
        · simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, show (4#64 : Word).toNat % 64 = 4 by decide, hP_addr0]
          unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES, hP_to0]; omega)).1
    rw [stGpS11_toState_eq sF (pcAt IDX_forsPostTree) hF_pc' hF_gp hF_s11] at hblkPT
    set sP := blkSignForsPostTree.res.toState sF
    have hP_pc : sP.pc = pcAt IDX_procMemcpyBytes := rfl
    have hP_a0 : sP.getReg a0 = BitVec.ofNat 64 (0x95 + sigTreeOff tIdx) := hF_s8
    have hP_a1 : sP.getReg a1 = 0x3200#64 := rfl
    have hP_a2 : sP.getReg a2 = BitVec.ofNat 64 (sigTreeLen tIdx) := by
      have hraw : sP.getReg a2 =
          BinOp.eval .add (BinOp.eval .sll (BinOp.eval .sltu (sF.getReg s9) 6#64) 4#64) 224#64 := rfl
      rw [hraw, hF_s9, eval_forsCopyLen tIdx ht_lt]
    have hP_s8 : sP.getReg s8 = BitVec.ofNat 64 (0x95 + sigTreeOff (tIdx + 1)) := by
      have hraw : sP.getReg s8 = BinOp.eval .add (BinOp.eval .add (sF.getReg s8)
          (BinOp.eval .sll (BinOp.eval .sltu (sF.getReg s9) 6#64) 4#64)) 224#64 := rfl
      rw [hraw, hF_s8, hF_s9, eval_forsSigPtr _ tIdx ht_lt, sigTreeOff_succ, Nat.add_assoc]
    have hP_ra : sP.getReg ra = pcAt IDX_forsNext := rfl
    have hP_root0 : sP.getMem (0x2200#64 + BitVec.ofNat 64 (16 * tIdx)) = lo64 root := by
      simp only [sP, Result.toState_getMem, blkSignForsPostTree.res, memEval, Addr.eval, E.eval, BinOp.eval,
        show (4#64 : Word).toNat % 64 = 4 by decide, hP_addr0, hP_addr1]
      rw [if_neg (by intro heq; have ht := congrArg BitVec.toNat heq; rw [hP_to0, hP_to1] at ht; omega),
        if_pos trivial, hF_a0]
    have hP_root1 : sP.getMem (0x2208#64 + BitVec.ofNat 64 (16 * tIdx)) = hi64 root := by
      simp only [sP, Result.toState_getMem, blkSignForsPostTree.res, memEval, Addr.eval, E.eval, BinOp.eval,
        show (4#64 : Word).toNat % 64 = 4 by decide, hP_addr1]
      rw [if_pos trivial, hF_a1]
    have hP_frame : ∀ a : Word,
        (a.toNat < 0x2200 + 16 * tIdx ∨ 0x2200 + 16 * tIdx + 16 ≤ a.toNat) → sP.getMem a = sF.getMem a := fun a ha =>
      toState_getMem_frame (by
        simp only [blkSignForsPostTree.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl)
        · simp only [Addr.eval, E.eval, BinOp.eval, show (4#64 : Word).toNat % 64 = 4 by decide, hP_addr1]
          intro heq; subst heq; rw [hP_to1] at ha; omega
        · simp only [Addr.eval, E.eval, BinOp.eval, show (4#64 : Word).toNat % 64 = 4 by decide, hP_addr0]
          intro heq; subst heq; rw [hP_to0] at ha; omega)
    -- 5. procMemcpyBytes(sigTreeLen tIdx): 0x3200 -> 0x95 + sigTreeOff tIdx
    obtain ⟨sM, hmM, hM_pc, hM_reg, hM_cp, hM_fr⟩ :=
      procMemcpyBytes_spec codeAt_sign_memcpyBytes (sigTreeLen tIdx) sP hP_pc hP_a2
        (by rw [hP_a0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [hP_a1, show (0x3200#64 : Word).toNat = 0x3200 by decide]; omega)
        (Or.inl (by rw [hP_a0, hP_a1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (0x3200#64 : Word).toNat = 0x3200 by decide]; omega))
        (by rw [hP_ra]; decide)
    have hM_pc' : sM.pc = pcAt IDX_forsNext := hM_pc.trans hP_ra
    have hM_mem_out : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ MEMORY_BYTES →
        (a.toNat + 8 ≤ 0x95 + sigTreeOff tIdx ∨ 0x95 + sigTreeOff (tIdx + 1) ≤ a.toNat) →
        sM.getMem a = sP.getMem a := by
      intro a hal hrng hout
      apply getMem_eq_of_getByte_eq hal hrng; intro k hk
      have hto : (a + BitVec.ofNat 64 k).toNat = a.toNat + k :=
        toNat_add_ofNat_lt (B := MEMORY_BYTES) (by omega) (by decide)
      rw [sigTreeOff_succ] at hout
      exact hM_fr _ (by rw [hP_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    -- 6. blkSignForsNext (124..125 -> IDX_forsLoop)
    have hM_gp : sM.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := hM_reg gp (by decide) (by decide) (by decide) (by decide)
    have hM_s11 : sM.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := hM_reg s11 (by decide) (by decide) (by decide) (by decide)
    have hblkN := (pathRun_sound cfgNA signImage (pcAt IDX_forsLoop) sM 10 (pcAt IDX_forsNext)
      stGpS11 blkSignForsNext.res blkSignForsNext (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sM (pcAt IDX_forsNext) hM_pc' hM_gp hM_s11] at hblkN
    set sN := blkSignForsNext.res.toState sM
    have hN_mem : ∀ a : Word, sN.getMem a = sM.getMem a := fun _ => rfl
    have hN_sp : sN.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := (hM_reg sp (by decide) (by decide) (by decide) (by decide)).trans hF_sp
    have hN_s10 : sN.getReg s10 = posW0Base (hmsgPos d) := (hM_reg s10 (by decide) (by decide) (by decide) (by decide)).trans hF_s10
    have hN_s7 : sN.getReg s7 = 8#64 := (hM_reg s7 (by decide) (by decide) (by decide) (by decide)).trans hF_s7
    have hN_s9 : sN.getReg s9 = BitVec.ofNat 64 (tIdx + 1) := by
      have hraw : sN.getReg s9 = sM.getReg s9 + 1#64 := rfl
      rw [hraw, (hM_reg s9 (by decide) (by decide) (by decide) (by decide)).trans hF_s9, ← BitVec.ofNat_add]
    have hN_s8 : sN.getReg s8 = BitVec.ofNat 64 (0x95 + sigTreeOff (tIdx + 1)) :=
      (hM_reg s8 (by decide) (by decide) (by decide) (by decide)).trans hP_s8
    have hoff1 : sigTreeOff (tIdx + 1) ≤ 1888 := sigTreeOff_le _ (by omega)
    have hN_preF : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ MEMORY_BYTES →
        (a.toNat + 8 ≤ 0x95 + sigTreeOff tIdx ∨ (0x3300 ≤ a.toNat ∧ a.toNat < 0x3368)) →
        sN.getMem a = sF.getMem a := fun a hal hrng ha => by
      rw [hN_mem, hM_mem_out a hal hrng (by rcases ha with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (by omega)),
        hP_frame a (by rcases ha with h | ⟨h, _⟩; exact Or.inl (by omega); exact Or.inr (by omega))]
    have hN_pre : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ MEMORY_BYTES →
        (a.toNat + 8 ≤ 0x95 + sigTreeOff tIdx ∨ (0x3340 ≤ a.toNat ∧ a.toNat < 0x3368)) →
        sN.getMem a = s.getMem a := fun a hal hrng ha => by
      rw [hN_preF a hal hrng (by rcases ha with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨by omega, h2⟩),
        hF_frame a (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr (Or.inr h))]
    have hN_w2 : sN.getMem 0x3330#64 = (d.extractLsb' 128 64) >>> (14 * min (tIdx + 1) 4) :=
      ((hN_preF _ (by decide) (by decide) (Or.inr (by decide))).trans
        (hF_frameC _ (Or.inr (Or.inr (by decide))))).trans hC_w2
    have hN_w3 : sN.getMem 0x3338#64 = (d.extractLsb' 192 64) >>> (14 * (tIdx + 1 - 4)) :=
      ((hN_preF _ (by decide) (by decide) (Or.inr (by decide))).trans
        (hF_frameC _ (Or.inr (Or.inr (by decide))))).trans hC_w3
    have hfuel2 : fuelF =
        ((fuelF - (blkSignForsPostTree.res.steps + (7 * sigTreeLen tIdx + 2) + blkSignForsNext.res.steps + S_FORS_LOOP_MAX rem)) +
          S_FORS_LOOP_MAX rem) + blkSignForsNext.res.steps + (7 * sigTreeLen tIdx + 2) + blkSignForsPostTree.res.steps := by omega
    rw [hfuel2, map_execute_steps hblkPT, map_execute_steps hmM, map_execute_steps hblkN]
    let treeC : Nat := forsTreeCompressions (forsHm1 t)
    have htc : treeC = if tIdx < 6 then FORS_TREE_COMPRESSIONS else FORS_SHORT_TREE_COMPRESSIONS :=
      forsTreeCompressions_hm1 t
    let stepCyc : Nat := 1 + blkSignForsCall.res.cycles + cycF +
      blkSignForsPostTree.res.cycles + (7 * sigTreeLen tIdx + 2) + blkSignForsNext.res.cycles
    have hcharge : (fun r_1 : Execution => k ((((((r_1.charge blkSignForsNext.res.cycles 0).charge (7 * sigTreeLen tIdx + 2) 0).charge
        blkSignForsPostTree.res.cycles 0).charge cycF (forsTreeCompressions (forsHm1 t))).charge
        blkSignForsCall.res.cycles 0).charge 1 0)) =
        (fun exec : Execution => k (exec.charge stepCyc treeC)) := by
      funext exec; congr 1
      simp only [charge_charge, stepCyc, treeC]
      exact charge_eq (by omega) (by omega)
    rw [hcharge]
    refine ih (tIdx + 1) (fun j => if j.val == tIdx then root else roots j)
      (fun j => if j.val == tIdx then ⟨skVal, padAuth auth⟩ else sigs j)
      sN (fuelF - (blkSignForsPostTree.res.steps + (7 * sigTreeLen tIdx + 2) + blkSignForsNext.res.steps + S_FORS_LOOP_MAX rem))
      (fun exec => k (exec.charge stepCyc treeC)) cont
      (by omega) rfl hN_sp rfl rfl hN_s10 hN_s9 hN_s8 hN_s7
      ⟨(hN_pre 0x20#64 (by decide) (by decide) (Or.inl (by rw [show (0x20#64 : Word).toNat = 0x20 by decide]; omega))).trans hsk.1,
       (hN_pre 0x28#64 (by decide) (by decide) (Or.inl (by rw [show (0x28#64 : Word).toNat = 0x28 by decide]; omega))).trans hsk.2.1,
       (hN_pre 0x30#64 (by decide) (by decide) (Or.inl (by rw [show (0x30#64 : Word).toNat = 0x30 by decide]; omega))).trans hsk.2.2.1,
       (hN_pre 0x38#64 (by decide) (by decide) (Or.inl (by rw [show (0x38#64 : Word).toNat = 0x38 by decide]; omega))).trans hsk.2.2.2⟩
      hN_w2 hN_w3
      ((hN_pre _ (by decide) (by decide) (Or.inr (by decide))).trans hmpos)
      (fun i hi => by
        rw [getByte_eq_of_getMem_eq (hN_mem _),
          hM_fr _ (Or.inl (by rw [hP_a0, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x80#64 : Word).toNat = 0x80 by decide]; omega) (by decide),
            show (0x80#64 : Word).toNat = 0x80 by decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
          getByte_eq_of_getMem_eq ((hP_frame _ (Or.inl (by
            rw [alignToDword_toNat, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x80#64 : Word).toNat = 0x80 by decide]; omega) (by decide),
              show (0x80#64 : Word).toNat = 0x80 by decide]; omega))).trans (hF_frame _ (Or.inl (by
            rw [alignToDword_toNat, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x80#64 : Word).toNat = 0x80 by decide]; omega) (by decide),
              show (0x80#64 : Word).toNat = 0x80 by decide]; omega))))]
        exact hrbytes i hi)
      (fun i hi => by
        rw [getByte_eq_of_getMem_eq (hN_mem _),
          hM_fr _ (Or.inl (by rw [hP_a0, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x91#64 : Word).toNat = 0x91 by decide]; omega) (by decide),
            show (0x91#64 : Word).toNat = 0x91 by decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
          getByte_eq_of_getMem_eq ((hP_frame _ (Or.inl (by
            rw [alignToDword_toNat, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x91#64 : Word).toNat = 0x91 by decide]; omega) (by decide),
              show (0x91#64 : Word).toNat = 0x91 by decide]; omega))).trans (hF_frame _ (Or.inl (by
            rw [alignToDword_toNat, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x91#64 : Word).toNat = 0x91 by decide]; omega) (by decide),
              show (0x91#64 : Word).toNat = 0x91 by decide]; omega))))]
        exact hpbytes i hi)
      ?_ ?_ ?_
    · -- FORS_ROOTS[0..tIdx]
      intro j hj
      have hj0_to : (0x2200#64 + BitVec.ofNat 64 (16 * j.val)).toNat = 0x2200 + 16 * j.val :=
        toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2200#64 : Word).toNat = 0x2200 by decide]; omega) (by decide)
      have hj8_to : (0x2208#64 + BitVec.ofNat 64 (16 * j.val)).toNat = 0x2208 + 16 * j.val :=
        toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2208#64 : Word).toNat = 0x2208 by decide]; omega) (by decide)
      have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
      by_cases hjt : j.val = tIdx
      · simp only [hjt, beq_self_eq_true, ite_true]
        refine ⟨?_, ?_⟩
        · rw [hN_mem, hM_mem_out _ (by rw [hP_to0]; omega) (by rw [hP_to0]; omega) (Or.inr (by rw [hP_to0]; omega))]
          exact hP_root0
        · rw [hN_mem, hM_mem_out _ (by rw [hP_to1]; omega) (by rw [hP_to1]; omega) (Or.inr (by rw [hP_to1]; omega))]
          exact hP_root1
      · have hjlt : j.val < tIdx := by omega
        simp only [beq_false_of_ne hjt, Bool.false_eq_true, ite_false]
        refine ⟨?_, ?_⟩
        · rw [hN_mem, hM_mem_out _ (by rw [hj0_to]; omega) (by rw [hj0_to]; omega) (Or.inr (by rw [hj0_to]; omega)),
            hP_frame _ (Or.inl (by rw [hj0_to]; omega)), hF_frame _ (Or.inr (Or.inl (by rw [hj0_to]; omega)))]
          exact (hroots j hjlt).1
        · rw [hN_mem, hM_mem_out _ (by rw [hj8_to]; omega) (by rw [hj8_to]; omega) (Or.inr (by rw [hj8_to]; omega)),
            hP_frame _ (Or.inl (by rw [hj8_to]; omega)), hF_frame _ (Or.inr (Or.inl (by rw [hj8_to]; omega)))]
          exact (hroots j hjlt).2
    · -- signature FORS trees [0..tIdx]
      intro j hj i hi
      by_cases hjt : j.val = tIdx
      · rw [hjt] at hi
        simp only [hjt, beq_self_eq_true, ite_true]
        rw [getByte_eq_of_getMem_eq (hN_mem _)]
        have hcp := hM_cp i hi; rw [hP_a0, hP_a1] at hcp; rw [hcp]
        have hP_harv : ForsHarvestLoaded (forsHm1 t) auth skVal sP := by
          refine ⟨(hP_frame _ (Or.inr (by rw [show (0x3200#64 : Word).toNat = 0x3200 by decide]; omega))).trans hF_harv.1,
            (hP_frame _ (Or.inr (by rw [show (0x3208#64 : Word).toNat = 0x3208 by decide]; omega))).trans hF_harv.2.1, fun k => ?_⟩
          have hk := k.isLt
          have hk0 : (0x3210#64 + BitVec.ofNat 64 (16 * k.val)).toNat = 0x3210 + 16 * k.val :=
            toNat_add_ofNat_lt (B := 0x4000) (by rw [show (0x3210#64 : Word).toNat = 0x3210 by decide]; omega) (by decide)
          have hk8 : (0x3218#64 + BitVec.ofNat 64 (16 * k.val)).toNat = 0x3218 + 16 * k.val :=
            toNat_add_ofNat_lt (B := 0x4000) (by rw [show (0x3218#64 : Word).toNat = 0x3218 by decide]; omega) (by decide)
          exact ⟨(hP_frame _ (Or.inr (by rw [hk0]; omega))).trans (hF_harv.2.2 k).1,
            (hP_frame _ (Or.inr (by rw [hk8]; omega))).trans (hF_harv.2.2 k).2⟩
        exact getByte_forsHarvest_from_words (forsHm1 t) hhm_le sP auth skVal hP_harv i
          (by rw [← sigTreeLen_eq t]; exact hi)
      · have hjlt : j.val < tIdx := by omega
        simp only [beq_false_of_ne hjt, Bool.false_eq_true, ite_false]
        have hjoff := sigTreeOff_add_len_le j.val tIdx hjlt
        have hato : (BitVec.ofNat 64 (0x95 + sigTreeOff j.val) + BitVec.ofNat 64 i).toNat = 0x95 + sigTreeOff j.val + i := by
          rw [toNat_add_ofNat_lt (B := 0x2000) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by decide),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [getByte_eq_of_getMem_eq (hN_mem _),
          hM_fr _ (Or.inl (by rw [hP_a0, hato, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
          getByte_eq_of_getMem_eq ((hP_frame _ (Or.inl (by rw [alignToDword_toNat, hato]; omega))).trans
            (hF_frame _ (Or.inl (by rw [alignToDword_toNat, hato]; omega))))]
        exact hsigs j hjlt i hi
    · -- Continuation
      intro res s' fuel' cyc' hf' hcyc' hpc' hsp' hgp' hs11' hs10' hs8' hsk' hmpos' hroots' hpref'
      have hcharge' : (fun exec : Execution => k ((exec.charge cyc' (forsRemComps (tIdx + 1) rem)).charge
          stepCyc treeC)) =
          (fun exec : Execution => k (exec.charge (stepCyc + cyc') (forsRemComps tIdx (rem + 1)))) := by
        funext exec; congr 1; simp only [charge_charge]
        exact charge_eq (by omega) (by
          rw [show forsRemComps tIdx (rem + 1) = treeC + forsRemComps (tIdx + 1) rem from by
            rw [forsRemComps, htc]]
          omega)
      rw [hcharge']
      have hstep_le : stepCyc ≤ C_FORS_ITER := by
        simp only [stepCyc, C_FORS_ITER]
        omega
      exact hcont res s' fuel' (stepCyc + cyc') (by omega)
        (by simp only [C_FORS_LOOP_MAX, Nat.add_mul, Nat.one_mul] at hcyc' ⊢; omega)
        hpc' hsp' hgp' hs11' hs10' hs8' hsk' hmpos' hroots' hpref'

/-! ### 5. Full `exec_signPre` (`idx 0..150`): `initialState` → `pcAt IDX_htLoop` (or `haltFail`) -/

def S_SIGN_PRE_MAX : Nat :=
  S_SIGN_R + S_POW_MAX +
    (blkSignPowOk1.res.steps + (7 * 4 + 2) + blkSignPowOk2.res.steps +
      S_FORS_LOOP_MAX 8 +
      blkSignForsRoots1.res.steps + (7 * 16 + 2) + blkSignForsRoots2.res.steps + 1 +
      blkSignHtInit.res.steps) + S_HALT_FAIL

def C_SIGN_PRE_MAX : Nat :=
  C_SIGN_R + C_POW_MAX +
    (blkSignPowOk1.res.cycles + (7 * 4 + 2) + blkSignPowOk2.res.cycles +
      C_FORS_LOOP_MAX 8 +
      blkSignForsRoots1.res.cycles + (7 * 16 + 2) + blkSignForsRoots2.res.cycles +
      3 * ORACLE_QUERY_RISCV_CYCLES + blkSignHtInit.res.cycles) + C_HALT_FAIL

private theorem readWords_qForsRoots_eq (s : MachineState) (pos : BitVec 48) (roots : Fin 8 → Bytes 16)
    (hw0 : s.getMem 0x2000#64 = hdrW0 TAG_FORS_ROOTS 0 pos)
    (hw1 : s.getMem 0x2008#64 = hdrW1 0 0 0 0)
    (hr : ∀ k : Fin 8,
      s.getMem (0x2010#64 + BitVec.ofNat 64 (16 * k.val)) = lo64 (roots k) ∧
      s.getMem (0x2018#64 + BitVec.ofNat 64 (16 * k.val)) = hi64 (roots k))
    (hz0 : s.getMem 0x2090#64 = 0#64) (hz1 : s.getMem 0x2098#64 = 0#64)
    (hz2 : s.getMem 0x20A0#64 = 0#64) (hz3 : s.getMem 0x20A8#64 = 0#64)
    (hz4 : s.getMem 0x20B0#64 = 0#64) (hz5 : s.getMem 0x20B8#64 = 0#64) :
    s.readWords 0x2000#64 24 =
      [hdrW0 TAG_FORS_ROOTS 0 pos, hdrW1 0 0 0 0] ++
      ((List.finRange 8).flatMap fun i => [lo64 (roots i), hi64 (roots i)]) ++
      List.replicate 6 0#64 := by
  let ws : List Word :=
    [hdrW0 TAG_FORS_ROOTS 0 pos, hdrW1 0 0 0 0] ++
    ((List.finRange 8).flatMap fun i => [lo64 (roots i), hi64 (roots i)]) ++
    List.replicate 6 0#64
  have hlen : ws.length = 24 := by simp [ws, List.length_flatMap]
  rw [show (24 : Nat) = ws.length from hlen.symm]
  refine readWords_eq_of_getElem s ws 0x2000#64 ?_
  intro i hi
  have hi24 : i < 24 := hlen ▸ hi
  match i with
  | 0 => exact hw0
  | 1 => exact hw1
  | 2 => exact (hr ⟨0, by decide⟩).1
  | 3 => exact (hr ⟨0, by decide⟩).2
  | 4 => exact (hr ⟨1, by decide⟩).1
  | 5 => exact (hr ⟨1, by decide⟩).2
  | 6 => exact (hr ⟨2, by decide⟩).1
  | 7 => exact (hr ⟨2, by decide⟩).2
  | 8 => exact (hr ⟨3, by decide⟩).1
  | 9 => exact (hr ⟨3, by decide⟩).2
  | 10 => exact (hr ⟨4, by decide⟩).1
  | 11 => exact (hr ⟨4, by decide⟩).2
  | 12 => exact (hr ⟨5, by decide⟩).1
  | 13 => exact (hr ⟨5, by decide⟩).2
  | 14 => exact (hr ⟨6, by decide⟩).1
  | 15 => exact (hr ⟨6, by decide⟩).2
  | 16 => exact (hr ⟨7, by decide⟩).1
  | 17 => exact (hr ⟨7, by decide⟩).2
  | 18 => exact hz0
  | 19 => exact hz1
  | 20 => exact hz2
  | 21 => exact hz3
  | 22 => exact hz4
  | 23 => exact hz5
  | i + 24 => omega

/-- End-to-end prologue + `hashR` + `powGrind` + `forsSign` refinement for `signImage` (`idx 0..150`).
Either halts `.failure` on `powGrind = none` with `R_COMPRESSIONS + powTrials` compressions,
or hands off to `contHt` at `pcAt IDX_htLoop` (`151`) with all FORS/prefix invariants established. -/
theorem exec_signPre {α : Type} (sk : SecretKey) (msg : Message)
    (s0 : MachineState) (fuel : Nat) (k : Execution → α)
    (contFail : Nat → OracleComp HashSpec α)
    (contHt : Bytes 17 → Bytes 4 → BitVec 256 → Bytes 16 → ForsSig → Nat → OracleComp HashSpec α)
    (hpc0 : s0.pc = pcAt 0)
    (hsp0 : s0.getReg sp = BitVec.ofNat 64 MEMORY_BYTES)
    (hsk0 : SkLoaded sk s0)
    (hmsg0 : MsgLoaded msg s0)
    (hfail : ∀ (stF : MachineState) (powTrials cyc : Nat),
      cyc ≤ C_SIGN_PRE_MAX →
      pure (k { exit := .failure, state := stF, cycles := cyc, compressions := R_COMPRESSIONS + powTrials }) =
        contFail powTrials)
    (hht : ∀ (r : Bytes 17) (powCtr : Bytes 4) (d : BitVec 256) (forsRoot : Bytes 16)
        (forsSig : ForsSig) (powTrials : Nat) (s' : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_SIGN_PRE_MAX →
      s'.pc = pcAt IDX_htLoop →
      s'.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s'.getReg s9 = 0#64 →
      s'.getReg s7 = (hmsgPos d).zeroExtend 64 →
      s'.getReg s4 = 5#64 →
      s'.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) →
      SkLoaded sk s' →
      s'.getMem 0x3340#64 = lo64 forsRoot →
      s'.getMem 0x3348#64 = hi64 forsRoot →
      SigPrefixLoaded r powCtr forsSig s' →
      (fun exec => k (exec.charge cyc (R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS))) <$>
        Riscv.execute signImage fuel' s' = contHt r powCtr d forsRoot forsSig powTrials) :
    k <$> Riscv.execute signImage (fuel + S_SIGN_PRE_MAX) s0 =
      (do
        let r ← hashR sk msg
        let (powOpt, powTrials) ← powGrind msg r
        match powOpt with
        | none => contFail powTrials
        | some (powCtr, d) => do
            let (forsRoot, forsSig) ← forsSign (hmsgPos d) (hmsgForsIdx d) sk
            contHt r powCtr d forsRoot forsSig powTrials) := by
  let S_REST : Nat :=
    blkSignPowOk1.res.steps + (7 * 4 + 2) + blkSignPowOk2.res.steps +
    S_FORS_LOOP_MAX 8 +
    blkSignForsRoots1.res.steps + (7 * 16 + 2) + blkSignForsRoots2.res.steps + 1 +
    blkSignHtInit.res.steps + S_HALT_FAIL
  have hfuel0 : fuel + S_SIGN_PRE_MAX = (fuel + S_REST + S_POW_MAX) + S_SIGN_R := by
    unfold S_SIGN_PRE_MAX S_REST; omega
  rw [hfuel0]
  refine exec_signR sk msg s0 (fuel + S_REST + S_POW_MAX) k _ hpc0 hsp0 hsk0 hmsg0 ?_
  intro r s43 h43_pc h43_sp h43_gp h43_s11 h43_sk h43_msg h43_r0 h43_r1 h43_r2 h43_rbytes
  refine exec_powGrind msg r s43 (fuel + S_REST)
    (fun exec => k (exec.charge C_SIGN_R R_COMPRESSIONS)) _
    h43_pc h43_gp h43_s11 h43_msg h43_r0 h43_r1 h43_r2 ?_
  intro ⟨powOpt, powTrials⟩ sP fuelP cycP hfP hcycP hP_sp hP_gp hP_s11 hP_fr hP_none hP_some
  cases powOpt with
  | none =>
    simp only
    have hfuelF : fuelP = (fuelP - S_HALT_FAIL) + S_HALT_FAIL := by unfold S_REST at hfP; omega
    rw [hfuelF, exec_signHaltFail sP (fuelP - S_HALT_FAIL) _ (hP_none rfl) hP_gp hP_s11]
    simp only [Execution.charge, Nat.add_zero]
    exact hfail (blkSignHaltFail.res.toState sP) powTrials (C_SIGN_R + (cycP + C_HALT_FAIL))
      (by unfold C_SIGN_PRE_MAX; omega)
  | some pair =>
    rcases pair with ⟨powCtr, d⟩
    simp only
    obtain ⟨hP_pc, hP_s0, hP_d0, hP_d1, hP_d2, hP_d3⟩ := hP_some powCtr d rfl
    have hP_sk : SkLoaded sk sP := ⟨
      (hP_fr _ (Or.inl (by decide))).trans h43_sk.1, (hP_fr _ (Or.inl (by decide))).trans h43_sk.2.1,
      (hP_fr _ (Or.inl (by decide))).trans h43_sk.2.2.1, (hP_fr _ (Or.inl (by decide))).trans h43_sk.2.2.2⟩
    have hP_rbytes : ∀ i < 17, sP.getByte (0x80#64 + BitVec.ofNat 64 i) = r.extractLsb' (8 * i) 8 := fun i hi => by
      rw [getByte_eq_of_getMem_eq (hP_fr _ (Or.inl (by
        rw [alignToDword_toNat, toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x80#64 : Word).toNat = 0x80 by decide]; omega) (by decide),
          show (0x80#64 : Word).toNat = 0x80 by decide]; omega)))]
      exact h43_rbytes i hi
    -- blkSignPowOk1 (76..80 -> IDX_procMemcpyBytes) + procMemcpyBytes(4) + blkSignPowOk2 (81..96 -> IDX_forsLoop)
    have hblkO1 := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) sP 10 (pcAt IDX_powOk)
      stGpS11 blkSignPowOk1.res blkSignPowOk1 (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sP (pcAt IDX_powOk) hP_pc hP_gp hP_s11] at hblkO1
    set sO1 := blkSignPowOk1.res.toState sP
    have hO1_a0 : sO1.getReg a0 = 0x91#64 := rfl
    have hO1_a1 : sO1.getReg a1 = 0x3350#64 := rfl
    have hO1_a2 : sO1.getReg a2 = 4#64 := rfl
    have hO1_ra : sO1.getReg ra = pcAt 81 := rfl
    have hO1_ctr : sO1.getMem 0x3350#64 = powCtr.zeroExtend 64 := hP_s0
    have hO1_fr : ∀ a : Word, a.toNat ≠ 0x3350 → sO1.getMem a = sP.getMem a := fun a hne =>
      toState_getMem_frame (by
        simp only [blkSignPowOk1.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p rfl; simp only [Addr.eval]; intro heq; subst heq; exact hne (by decide))
    obtain ⟨sM4, hmM4, hM4_pc, hM4_reg, hM4_cp, hM4_fr⟩ :=
      procMemcpyBytes_spec codeAt_sign_memcpyBytes 4 sO1 rfl hO1_a2
        (by rw [hO1_a0]; decide) (by rw [hO1_a1]; decide)
        (Or.inl (by rw [hO1_a0, hO1_a1]; decide)) (by rw [hO1_ra]; decide)
    have hM4_mem_out : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ MEMORY_BYTES →
        (a.toNat + 8 ≤ 0x91 ∨ 0x95 ≤ a.toNat) → sM4.getMem a = sO1.getMem a := by
      intro a hal hrng hout
      apply getMem_eq_of_getByte_eq hal hrng; intro k hk
      have hto : (a + BitVec.ofNat 64 k).toNat = a.toNat + k :=
        toNat_add_ofNat_lt (B := MEMORY_BYTES) (by omega) (by decide)
      exact hM4_fr _ (by rw [hO1_a0, hto, show (0x91#64 : Word).toNat = 0x91 by decide]; omega)
    have hblkO2 := (pathRun_sound cfgNA signImage (pcAt IDX_forsLoop) sM4 25 (pcAt 81)
      stGpS11 blkSignPowOk2.res blkSignPowOk2 (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sM4 (pcAt 81) (hM4_pc.trans hO1_ra)
      (hM4_reg gp (by decide) (by decide) (by decide) (by decide))
      (hM4_reg s11 (by decide) (by decide) (by decide) (by decide))] at hblkO2
    set sO2 := blkSignPowOk2.res.toState sM4
    have hO2_fr : ∀ a : Word, a.toNat < 0x3320 → sO2.getMem a = sM4.getMem a := fun a ha =>
      toState_getMem_frame (by
        simp only [blkSignPowOk2.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl) <;> (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))
    have hM4_d1 : sM4.getMem 0x2188#64 = d.extractLsb' 64 64 :=
      (hM4_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _ (by decide)).trans hP_d1)
    have hM4_d2 : sM4.getMem 0x2190#64 = d.extractLsb' 128 64 :=
      (hM4_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _ (by decide)).trans hP_d2)
    have hM4_d3 : sM4.getMem 0x2198#64 = d.extractLsb' 192 64 :=
      (hM4_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _ (by decide)).trans hP_d3)
    have hO2_pos : sO2.getMem 0x3360#64 = (hmsgPos d).zeroExtend 64 := by
      have hraw : sO2.getMem 0x3360#64 = (((sM4.getMem 0x2188#64) <<< 20) >>> 20) := rfl
      rw [hraw, hM4_d1]; exact hmsgPos_shift_eq d
    have hO2_s10 : sO2.getReg s10 = posW0Base (hmsgPos d) := by
      have hraw : sO2.getReg s10 = ((((sM4.getMem 0x2188#64) <<< 20) >>> 20) <<< 16) := rfl
      rw [hraw, hM4_d1, hmsgPos_shift_eq d]; rfl
    have hO2_d2 : sO2.getMem 0x3330#64 = d.extractLsb' 128 64 := by
      have hraw : sO2.getMem 0x3330#64 = sM4.getMem 0x2190#64 := rfl
      rw [hraw, hM4_d2]
    have hO2_d3 : sO2.getMem 0x3338#64 = d.extractLsb' 192 64 := by
      have hraw : sO2.getMem 0x3338#64 = sM4.getMem 0x2198#64 := rfl
      rw [hraw, hM4_d3]
    have hO2_sk : SkLoaded sk sO2 := ⟨
      (hO2_fr _ (by decide)).trans ((hM4_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _ (by decide)).trans hP_sk.1)),
      (hO2_fr _ (by decide)).trans ((hM4_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _ (by decide)).trans hP_sk.2.1)),
      (hO2_fr _ (by decide)).trans ((hM4_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _ (by decide)).trans hP_sk.2.2.1)),
      (hO2_fr _ (by decide)).trans ((hM4_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _ (by decide)).trans hP_sk.2.2.2))⟩
    have hO2_rbytes : ∀ i < 17, sO2.getByte (0x80#64 + BitVec.ofNat 64 i) = r.extractLsb' (8 * i) 8 := fun i hi => by
      have hto : (0x80#64 + BitVec.ofNat 64 i).toNat = 0x80 + i :=
        toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x80#64 : Word).toNat = 0x80 by decide]; omega) (by decide)
      rw [getByte_eq_of_getMem_eq (hO2_fr _ (by rw [alignToDword_toNat, hto]; omega)),
        hM4_fr _ (Or.inl (by rw [hO1_a0, hto, show (0x91#64 : Word).toNat = 0x91 by decide]; omega)),
        getByte_eq_of_getMem_eq (hO1_fr _ (by rw [alignToDword_toNat, hto]; omega))]
      exact hP_rbytes i hi
    have hO2_pbytes : ∀ i < 4, sO2.getByte (0x91#64 + BitVec.ofNat 64 i) = powCtr.extractLsb' (8 * i) 8 := fun i hi => by
      have hto : (0x91#64 + BitVec.ofNat 64 i).toNat = 0x91 + i :=
        toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x91#64 : Word).toNat = 0x91 by decide]; omega) (by decide)
      rw [getByte_eq_of_getMem_eq (hO2_fr _ (by rw [alignToDword_toNat, hto]; omega))]
      have hcp := hM4_cp i hi; rw [hO1_a0, hO1_a1] at hcp; rw [hcp]
      exact getByte_powCtr_from_word sO1 powCtr hO1_ctr i hi
    -- Run exec_forsLoop (8 trees)
    let S_FR : Nat := blkSignForsRoots1.res.steps + (7 * 16 + 2) + blkSignForsRoots2.res.steps + 1 + blkSignHtInit.res.steps
    have hfuelO : fuelP =
        (((fuelP - (blkSignPowOk1.res.steps + (7 * 4 + 2) + blkSignPowOk2.res.steps + S_FORS_LOOP_MAX 8)) +
          S_FORS_LOOP_MAX 8) + blkSignPowOk2.res.steps) + (7 * 4 + 2) + blkSignPowOk1.res.steps := by
      unfold S_REST at hfP; omega
    rw [hfuelO, map_execute_steps hblkO1, map_execute_steps hmM4, map_execute_steps hblkO2]
    rw [forsSign_def]
    unfold forsSignGen
    simp only [bind_assoc]
    refine exec_forsLoop sk r powCtr d 8 0 (fun _ => 0#128) (fun _ => ⟨0#128, fun _ => 0#128⟩)
      sO2 (fuelP - (blkSignPowOk1.res.steps + (7 * 4 + 2) + blkSignPowOk2.res.steps + S_FORS_LOOP_MAX 8))
      _ _ (by omega) rfl
      ((hM4_reg sp (by decide) (by decide) (by decide) (by decide)).trans (hP_sp.trans h43_sp))
      rfl rfl hO2_s10 rfl rfl rfl hO2_sk
      (hO2_d2.trans (BitVec.ushiftRight_zero _).symm) (hO2_d3.trans (BitVec.ushiftRight_zero _).symm)
      hO2_pos hO2_rbytes hO2_pbytes
      (fun _ h => by omega) (fun _ h => by omega) ?_
    intro ⟨roots, forsSig⟩ sFD fuelFD cycFD hfFD hcycFD hFD_pc hFD_sp hFD_gp hFD_s11 hFD_s10 hFD_s8
      hFD_sk hFD_pos hFD_roots hFD_pref
    -- blkSignForsRoots1 (126..132) + procMemcpyWords(16) + blkSignForsRoots2 (133..142) + ecall qForsRoots (143) + blkSignHtInit (144..150)
    have hblkR1 := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyWords) sFD 15 (pcAt IDX_forsDone)
      stGpS11 blkSignForsRoots1.res blkSignForsRoots1 (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sFD (pcAt IDX_forsDone) hFD_pc hFD_gp hFD_s11] at hblkR1
    set sR1 := blkSignForsRoots1.res.toState sFD
    have hR1_a0 : sR1.getReg a0 = 0x2010#64 := rfl
    have hR1_a1 : sR1.getReg a1 = 0x2200#64 := rfl
    have hR1_a2 : sR1.getReg a2 = 16#64 := rfl
    have hR1_ra : sR1.getReg ra = pcAt 133 := rfl
    have hR1_w0 : sR1.getMem 0x2000#64 = hdrW0 TAG_FORS_ROOTS 0 (pos48 (hmsgPos d)) := by
      have hraw : sR1.getMem 0x2000#64 = (sFD.getReg s10 ||| 0xB#64) := rfl
      rw [hraw, hFD_s10]
      exact posW0Base_or_tag (hmsgPos d) TAG_FORS_ROOTS
    have hR1_w1 : sR1.getMem 0x2008#64 = 0#64 := rfl
    have hR1_fr : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2010 ≤ a.toNat) → sR1.getMem a = sFD.getMem a := fun a ha =>
      toState_getMem_frame (by
        simp only [blkSignForsRoots1.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl) <;> (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))
    obtain ⟨sMW, hmMW, hMW_pc, hMW_reg, hMW_cp, hMW_fr⟩ :=
      procMemcpyWords_spec codeAt_sign_memcpyWords 16 sR1 rfl hR1_a2
        (by rw [hR1_a0]; decide) (by rw [hR1_a1]; decide)
        (by rw [hR1_a0]; decide) (by rw [hR1_a1]; decide)
        (Or.inl (by rw [hR1_a0, hR1_a1]; decide)) (by rw [hR1_ra]; decide)
    have hblkR2 := (pathRun_sound cfgNA signImage (pcAt 143) sMW 20 (pcAt 133)
      stGpS11 blkSignForsRoots2.res blkSignForsRoots2 (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sMW (pcAt 133) (hMW_pc.trans hR1_ra)
      (hMW_reg gp (by decide) (by decide) (by decide) (by decide))
      (hMW_reg s11 (by decide) (by decide) (by decide) (by decide))] at hblkR2
    set sR2 := blkSignForsRoots2.res.toState sMW
    have hR2_fr : ∀ a : Word, (a.toNat < 0x2090 ∨ 0x20C0 ≤ a.toNat) → sR2.getMem a = sMW.getMem a := fun a ha =>
      toState_getMem_frame (by
        simp only [blkSignForsRoots2.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))
    have hR2_in : hashInput sR2 = qForsRoots (pos48 (hmsgPos d)) roots := by
      rw [hashInput_eq_words sR2 2 rfl (by decide) (by rw [show sR2.getReg .x10 = 0x2000#64 from rfl]; decide)]
      have hrw : sR2.readWords (sR2.getReg .x10) (8 * (2 + 1)) =
          [hdrW0 TAG_FORS_ROOTS 0 (pos48 (hmsgPos d)), hdrW1 0 0 0 0] ++
          ((List.finRange 8).flatMap fun i => [lo64 (roots i), hi64 (roots i)]) ++
          List.replicate 6 0#64 := by
        have ha10 : sR2.getReg .x10 = 0x2000#64 := rfl
        rw [ha10]
        refine readWords_qForsRoots_eq sR2 (pos48 (hmsgPos d)) roots
          ((hR2_fr _ (by decide)).trans ((hMW_fr _ (Or.inl (by rw [hR1_a0]; decide))).trans hR1_w0))
          ((hR2_fr _ (by decide)).trans ((hMW_fr _ (Or.inl (by rw [hR1_a0]; decide))).trans hR1_w1))
          (fun k => ?_) rfl rfl rfl rfl rfl rfl
        have hk := k.isLt
        have hcp0 := hMW_cp (2 * k.val) (by omega); rw [hR1_a0, hR1_a1] at hcp0
        have hcp1 := hMW_cp (2 * k.val + 1) (by omega); rw [hR1_a0, hR1_a1] at hcp1
        have h80 : 8 * (2 * k.val) = 16 * k.val := by omega
        rw [h80] at hcp0
        have haddr_dst1 : (0x2018#64 : Word) + BitVec.ofNat 64 (16 * k.val) = 0x2010#64 + BitVec.ofNat 64 (8 * (2 * k.val + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2018#64 : Word).toNat = 0x2018 by decide]; omega) (by decide),
            toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2010#64 : Word).toNat = 0x2010 by decide]; omega) (by decide),
            show (0x2018#64 : Word).toNat = 0x2018 by decide, show (0x2010#64 : Word).toNat = 0x2010 by decide]; omega
        have haddr_src1 : (0x2200#64 : Word) + BitVec.ofNat 64 (8 * (2 * k.val + 1)) = 0x2208#64 + BitVec.ofNat 64 (16 * k.val) := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2200#64 : Word).toNat = 0x2200 by decide]; omega) (by decide),
            toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2208#64 : Word).toNat = 0x2208 by decide]; omega) (by decide),
            show (0x2200#64 : Word).toNat = 0x2200 by decide, show (0x2208#64 : Word).toNat = 0x2208 by decide]; omega
        refine ⟨?_, ?_⟩
        · rw [hR2_fr _ (Or.inl (by
              rw [toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2010#64 : Word).toNat = 0x2010 by decide]; omega) (by decide),
                show (0x2010#64 : Word).toNat = 0x2010 by decide]; omega)),
            hcp0,
            hR1_fr _ (Or.inr (by
              rw [toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2200#64 : Word).toNat = 0x2200 by decide]; omega) (by decide),
                show (0x2200#64 : Word).toNat = 0x2200 by decide]; omega))]
          exact (hFD_roots k).1
        · rw [hR2_fr _ (Or.inl (by
              rw [toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2018#64 : Word).toNat = 0x2018 by decide]; omega) (by decide),
                show (0x2018#64 : Word).toNat = 0x2018 by decide]; omega)),
            haddr_dst1, hcp1, haddr_src1,
            hR1_fr _ (Or.inr (by
              rw [toNat_add_ofNat_lt (B := 0x3000) (by rw [show (0x2208#64 : Word).toNat = 0x2208 by decide]; omega) (by decide),
                show (0x2208#64 : Word).toNat = 0x2208 by decide]; omega))]
          exact (hFD_roots k).2
      rw [hrw]
      exact queryOfWords_qForsRoots (pos48 (hmsgPos d)) roots
    have hf_ec : fetch signImage sR2 = some (.base .ECALL) := fetch_sign (i := 143) rfl rfl
    have hR2_t0 : sR2.getReg .x5 = 0 := rfl
    have hR2_hv : hashArgumentsValid sR2 = true :=
      hashArgsValid_of_regs (src := 0x2000#64) (len := 192#64) (dst := 0x2180#64) rfl rfl rfl (by decide)
    have hfuelR : fuelFD =
        ((((fuelFD - S_FR) + blkSignHtInit.res.steps) + 1) + blkSignForsRoots2.res.steps) +
          (7 * 16 + 2) + blkSignForsRoots1.res.steps := by
      unfold S_REST at hfP; unfold S_FR; omega
    rw [hfuelR, map_execute_steps hblkR1, map_execute_steps hmMW, map_execute_steps hblkR2,
      map_execute_hash _ hf_ec hR2_t0 hR2_hv, hR2_in]
    unfold hashForsRoots
    simp only [bind_map_left, pure_bind]
    refine bind_congr fun ansFR => ?_
    set forsRoot := trunc128 ansFR
    set sW := writeHash sR2 ansFR
    have hW_pc : sW.pc = pcAt 144 := by rw [SignFors.pc_writeHash]; change pcAt 143 + 4#64 = pcAt 144; decide
    have hW_gp : sW.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := SignFors.getReg_writeHash sR2 ansFR gp
    have hW_s11 : sW.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := SignFors.getReg_writeHash sR2 ansFR s11
    have hW_sp : sW.getReg sp = BitVec.ofNat 64 MEMORY_BYTES :=
      (SignFors.getReg_writeHash sR2 ansFR sp).trans ((hMW_reg sp (by decide) (by decide) (by decide) (by decide)).trans hFD_sp)
    have hW_s8 : sW.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) :=
      (SignFors.getReg_writeHash sR2 ansFR s8).trans ((hMW_reg s8 (by decide) (by decide) (by decide) (by decide)).trans hFD_s8)
    have hW_out := SignFors.getMem_writeHash_2180 sR2 ansFR rfl
    have hW_fr_out : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → sW.getMem a = sFD.getMem a := fun a ha => by
      rw [SignFors.getMem_writeHash_2180_frame sR2 ansFR a rfl (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr (by omega)),
        hR2_fr a (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr (by omega)),
        hMW_fr a (by rw [hR1_a0, show (0x2010#64 : Word).toNat = 0x2010 by decide]; rcases ha with h | h; exact Or.inl (by omega); exact Or.inr (by omega)),
        hR1_fr a (by rcases ha with h | h; exact Or.inl h; exact Or.inr (by omega))]
    have hblkHI := (pathRun_sound cfgNA signImage (pcAt IDX_htLoop) sW 15 (pcAt 144)
      stGpS11 blkSignHtInit.res blkSignHtInit (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sW (pcAt 144) hW_pc hW_gp hW_s11] at hblkHI
    set sHI := blkSignHtInit.res.toState sW
    have hHI_fr_lt : ∀ a : Word, a.toNat < 0x2000 → sHI.getMem a = sFD.getMem a := fun a ha => by
      rw [toState_getMem_frame (by
        simp only [blkSignHtInit.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl) <;> (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))]
      exact hW_fr_out a (Or.inl ha)
    have hHI_r0 : sHI.getMem 0x3340#64 = lo64 forsRoot := by
      have hraw : sHI.getMem 0x3340#64 = sW.getMem 0x2180#64 := rfl
      rw [hraw, hW_out.1]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [forsRoot, lo64, trunc128, hb]
    have hHI_r1 : sHI.getMem 0x3348#64 = hi64 forsRoot := by
      have hraw : sHI.getMem 0x3348#64 = sW.getMem 0x2188#64 := rfl
      rw [hraw, hW_out.2.1]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [forsRoot, hi64, trunc128, hb]
    have hHI_s7 : sHI.getReg s7 = (hmsgPos d).zeroExtend 64 := by
      have hraw : sHI.getReg s7 = sW.getMem 0x3360#64 := rfl
      rw [hraw, hW_fr_out _ (Or.inr (by decide)), hFD_pos]
    rw [map_execute_steps hblkHI]
    let totalCyc : Nat :=
      C_SIGN_R + cycP + blkSignPowOk1.res.cycles + (7 * 4 + 2) + blkSignPowOk2.res.cycles + cycFD +
      blkSignForsRoots1.res.cycles + (7 * 16 + 2) + blkSignForsRoots2.res.cycles +
      ORACLE_QUERY_RISCV_CYCLES * (qForsRoots (pos48 (hmsgPos d)) roots).blocks + blkSignHtInit.res.cycles
    have hcharge : (fun r_1 : Execution => k ((((((((((r_1.charge blkSignHtInit.res.cycles 0).charge
        (ORACLE_QUERY_RISCV_CYCLES * (qForsRoots (pos48 (hmsgPos d)) roots).blocks)
        (qForsRoots (pos48 (hmsgPos d)) roots).blocks).charge
        blkSignForsRoots2.res.cycles 0).charge (7 * 16 + 2) 0).charge
        blkSignForsRoots1.res.cycles 0).charge cycFD (forsRemComps 0 8)).charge
        blkSignPowOk2.res.cycles 0).charge (7 * 4 + 2) 0).charge
        blkSignPowOk1.res.cycles 0).charge cycP powTrials |>.charge C_SIGN_R R_COMPRESSIONS)) =
        (fun exec : Execution => k (exec.charge totalCyc (R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS))) := by
      funext exec; congr 1
      simp only [charge_charge, blocks_qForsRoots, totalCyc,
        show FORS_SIGN_COMPRESSIONS = forsRemComps 0 8 + 3 by decide]
      exact charge_eq (by omega) (by omega)
    rw [hcharge]
    have hcyc_le : totalCyc ≤ C_SIGN_PRE_MAX := by
      simp only [totalCyc, blocks_qForsRoots, C_SIGN_PRE_MAX]; omega
    exact hht r powCtr d forsRoot forsSig powTrials sHI (fuelFD - S_FR) totalCyc
      (by unfold S_REST at hfP; unfold S_FR; omega) hcyc_le
      rfl hW_sp rfl rfl rfl hHI_s7 rfl hW_s8
      ⟨(hHI_fr_lt _ (by decide)).trans hFD_sk.1, (hHI_fr_lt _ (by decide)).trans hFD_sk.2.1,
       (hHI_fr_lt _ (by decide)).trans hFD_sk.2.2.1, (hHI_fr_lt _ (by decide)).trans hFD_sk.2.2.2⟩
      hHI_r0 hHI_r1 (sigPrefixLoaded_of_mem_lt hFD_pref hHI_fr_lt)

end ShrincsGolfCandidate.W2.Ref.SignPre

#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.initialState_sign_loaded
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_signHaltOk
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_signHaltFail
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_signR
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_powGrind
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_forsLoop
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_signPre
