import ShrincsGolfCandidate.W2.Ref.SignFors
import ShrincsGolfCandidate.W2.Ref.SignPors
import ShrincsGolfCandidate.W2.Ref.PorsCheck

/-!
# Wave 3 Sign Main Prologue & PORS+FP Refinement (`SignPre`, `idx 0..85`)

Proves exact RV64IM refinement and worst-case step/cycle bounds on `W2.Prog.Sign.signImage`
from `initialState sub .sign (sk, msg)` through:
1. `exec_signHaltOk` (`idx 126..128`) and `exec_signHaltFail` (`idx 129..131`).
2. `exec_signR` (`idx 0..54`): computes `r ← hashR sk msg` and lays out the `H_msg` block words.
3. `exec_powGrindLoop` & `exec_powGrind` (`idx 55..69`): exact `powGrind msg r` (`T_POW = 33,500,000`
   trials) via `procPorsCheck_spec`, jumping to `pcAt IDX_haltFail` on `none` or `pcAt IDX_powOk`
   on `some (powCtr, d)` with `PorsIdxsAt (porsSorted (hmsgForsIdx d))` and `powGood d = true`.
4. `exec_signPre` (`idx 0..85`): full prologue + `hashR` + `powGrind` + `procPorsSign`, either
   halting `.failure` with `R_COMPRESSIONS + powTrials` compressions on `powGrind = none`,
   or landing cleanly at `pcAt IDX_htLoop` (`86`) with `SigPrefixLoaded r powCtr forsSig s'`,
   `SIGN_CUR_ROOT = forsRoot`, `s9 = 0`, `s7 = pos.zeroExtend 64`, `s4 = 5`,
   `s8 = 0x80 + OFF_HT_L0`, `SkLoaded sk s'`, `sp = MEMORY_BYTES`, `gp = 0x2000`, `s11 = 0x3000`.
-/

namespace ShrincsGolfCandidate.W2.Ref.SignPre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolfCandidate.W2.Ref
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks
open ShrincsGolfCandidate.W2.Ref.SignBlocks
open ShrincsGolfCandidate.W2.Ref.SignFors
open ShrincsGolfCandidate.W2.Ref.SignPors
open ShrincsGolfCandidate.W2.Ref.SignHtDriver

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

/-- Exact signature prefix `[0x80 .. 0x704)` (`1,668 B`): `rc[20] || encodeForsSig[1648]`. -/
abbrev SigPrefixLoaded (r : Bytes 17) (powCtr : Bytes 4) (fors : ForsSig) (s : MachineState) : Prop :=
  PreSigBytesLoaded r powCtr fors s

theorem sigPrefixLoaded_of_mem_lt {r : Bytes 17} {powCtr : Bytes 4} {fors : ForsSig}
    {s1 s2 : MachineState} (h : SigPrefixLoaded r powCtr fors s1)
    (hm : ∀ a : Word, a.toNat < 0x2000 → s2.getMem a = s1.getMem a) :
    SigPrefixLoaded r powCtr fors s2 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hRC : RC_BYTES = 20 := rfl
    have hAS : ADDR_SIGNATURE = 0x80 := rfl
    have hOR : OFF_R = 0 := rfl
    rw [getByte_eq_of_getMem_eq (hm _ (by
      rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    exact h.1 i hi
  · have hFB : FORS_BYTES = 1648 := rfl
    have hAS : ADDR_SIGNATURE = 0x80 := rfl
    have hOF : OFF_FORS = 20 := rfl
    rw [getByte_eq_of_getMem_eq (hm _ (by
      rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    exact h.2 i hi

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

private theorem hmsgPos_shift_eq (d : BitVec 256) :
    (((d.extractLsb' 0 64) <<< 20) >>> 20) = (hmsgPos d).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hmsgPos, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    Nat.zero_add, hi, decide_true, Bool.true_and]
  by_cases h44 : i < 44
  · have hlt : 20 + i < 64 := by omega
    have hsub : 20 + i - 20 = i := by omega
    simp [hi, h44, hlt, hsub]
  · have hge64 : ¬ (20 + i < 64) := by omega
    simp [h44, hge64]

private theorem extractByte_of_word (w : Word) (k : Nat) (_hk : k < 8) :
    extractByte w k = w.extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have h1 : k * 8 + i = 8 * k + i := by omega
  rw [h1]

private theorem getByte_rc_from_words (s : MachineState) (rc : Bytes 20)
    (hw0 : s.getMem 0x2008#64 = rc.extractLsb' 0 64)
    (hw1 : s.getMem 0x2010#64 = rc.extractLsb' 64 64)
    (hw2 : s.getMem 0x2018#64 = (rc.extractLsb' 128 32).zeroExtend 64) :
    ∀ i < 20, s.getByte (0x2008#64 + BitVec.ofNat 64 i) = rc.extractLsb' (8 * i) 8 := by
  intro i hi
  by_cases h8 : i < 8
  · rw [getByte_aligned_word s 0x2008#64 (by decide) i h8 (by decide), hw0, extractByte_of_word _ i h8]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [hb, show 8 * i + b < 64 by omega]
  · by_cases h16 : i < 16
    · have ha : 0x2008#64 + BitVec.ofNat 64 i = 0x2010#64 + BitVec.ofNat 64 (i - 8) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show 0x2008 % 2 ^ 64 = 0x2008 by decide, show 0x2010 % 2 ^ 64 = 0x2010 by decide,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i - 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x2008 + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x2010 + (i - 8) < 2 ^ 64)]
        omega
      rw [ha, getByte_aligned_word s 0x2010#64 (by decide) (i - 8) (by omega) (by decide), hw1,
        extractByte_of_word _ (i - 8) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        show 8 * (i - 8) + b < 64 by omega]
      congr 1; omega
    · have ha : 0x2008#64 + BitVec.ofNat 64 i = 0x2018#64 + BitVec.ofNat 64 (i - 16) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show 0x2008 % 2 ^ 64 = 0x2008 by decide, show 0x2018 % 2 ^ 64 = 0x2018 by decide,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i - 16 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x2008 + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x2018 + (i - 16) < 2 ^ 64)]
        omega
      rw [ha, getByte_aligned_word s 0x2018#64 (by decide) (i - 16) (by omega) (by decide), hw2,
        extractByte_of_word _ (i - 16) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        hb, decide_true, Bool.true_and, show 8 * (i - 16) + b < 64 by omega, show 8 * (i - 16) + b < 32 by omega]
      congr 1; omega

private theorem w_s2 (ans : BitVec 256) : (ans.extractLsb' 0 64) <<< 26 = rBase (truncR ans) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rBase, truncR, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h : i < 26
  · simp [h]
  · simp [h, show i - 26 < 38 by omega, show i - 26 < 64 by omega, show i - 26 < 134 by omega, show i - 26 < 136 by omega]

private theorem w_2 (ans : BitVec 256) :
    ((ans.extractLsb' 64 64) <<< 26) ||| ((ans.extractLsb' 0 64) >>> 38) = (truncR ans).extractLsb' 38 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [truncR, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h : i < 26
  · simp [h, show 38 + i < 64 by omega, show 38 + i < 136 by omega, show 38 + i < 134 by omega]
  · simp [h, show ¬ 38 + i < 64 by omega, show i - 26 < 64 by omega, show 38 + i < 136 by omega, show 38 + i < 134 by omega]
    congr 1; omega

private theorem w_3 (ans : BitVec 256) :
    (((ans.extractLsb' 128 64) <<< 58) >>> 32) ||| ((ans.extractLsb' 64 64) >>> 38) =
      ((truncR ans).extractLsb' 102 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [truncR, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h : i < 26
  · simp [show 38 + i < 64 by omega, show i < 32 by omega, show 32 + i < 58 by omega, show 102 + i < 136 by omega,
      show 102 + i < 134 by omega, show 64 + (38 + i) = 102 + i by omega]
  · by_cases h2 : i < 32
    · simp [show ¬ 38 + i < 64 by omega, show 32 + i < 64 by omega, show ¬ (32 + i < 58) by omega,
        show 32 + i - 58 < 64 by omega, show i < 32 by omega, show 102 + i < 136 by omega, show 102 + i < 134 by omega,
        show 128 + (32 + i - 58) = 102 + i by omega]
    · simp [h2, show ¬ 38 + i < 64 by omega, show ¬ 32 + i < 64 by omega]

private theorem rc_w3' (c : Bytes 4) (r : Bytes 17) :
    (r.extractLsb' 102 32).zeroExtend 64 = ((rcEncode c r).extractLsb' 128 32).zeroExtend 64 := by
  have : r.extractLsb' 102 32 = (rcEncode c r).extractLsb' 128 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [rcEncode, getLsbD_leCat, hi, show ¬ 128 + i < 26 by omega,
      show 128 + i - 26 < 134 by omega, show 102 + i = 128 + i - 26 by omega]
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
  have hblk := (pathRun_sound cfgNA signImage (pcAt 128) s 10 (pcAt IDX_htDone)
    stGpS11 blkSignHaltOk.res blkSignHaltOk (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_htDone) hpc hgp hs11] at hblk
  set st1 := blkSignHaltOk.res.toState s
  have hf : fetch signImage st1 = some (.base .ECALL) := fetch_sign (i := 128) rfl rfl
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
  have hblk := (pathRun_sound cfgNA signImage (pcAt 131) s 10 (pcAt IDX_haltFail)
    stGpS11 blkSignHaltFail.res blkSignHaltFail (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_haltFail) hpc hgp hs11] at hblk
  set st1 := blkSignHaltFail.res.toState s
  have hf : fetch signImage st1 = some (.base .ECALL) := fetch_sign (i := 131) rfl rfl
  have ht0 : st1.getReg t0 = 1#64 := rfl
  have ha0 : st1.getReg a0 ≠ 0#64 := by
    have h1 : st1.getReg a0 = 1#64 := rfl
    rw [h1]; decide
  have hfuel : fuel + S_HALT_FAIL = (fuel + 1) + blkSignHaltFail.res.steps := by
    unfold S_HALT_FAIL; omega
  rw [hfuel, map_execute_steps hblk, execute_halt fuel hf ht0, if_neg ha0]
  simp only [map_pure, Execution.charge, Nat.add_zero]
  rfl

/-! ### 2. `exec_signR` (`idx 0..54`): `r ← hashR sk msg` + `H_msg` block layout -/

def S_SIGN_R : Nat := blkSignEntry.res.steps + 1 + blkSignPostR.res.steps
def C_SIGN_R : Nat := blkSignEntry.res.cycles + 2 * ORACLE_QUERY_RISCV_CYCLES + blkSignPostR.res.cycles

theorem exec_signR {α : Type} (sk : SecretKey) (msg : Message)
    (s : MachineState) (fuel : Nat) (k : Execution → α)
    (cont : Bytes 17 → OracleComp HashSpec α)
    (hpc : s.pc = pcAt 0)
    (hsp : s.getReg sp = BitVec.ofNat 64 MEMORY_BYTES)
    (hsk : SkLoaded sk s)
    (hmsg : MsgLoaded msg s)
    (hcont : ∀ (r : Bytes 17) (s' : MachineState),
      r.toNat < 2 ^ 134 →
      s'.pc = pcAt 55 →
      s'.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      SkLoaded sk s' →
      s'.getReg s2 = rBase r →
      s'.getMem 0x2000#64 = 2#64 →
      s'.getMem 0x2010#64 = r.extractLsb' 38 64 →
      s'.getMem 0x2018#64 = (r.extractLsb' 102 32).zeroExtend 64 →
      s'.getMem 0x2020#64 = msg.extractLsb' 0 64 →
      s'.getMem 0x2028#64 = msg.extractLsb' 64 64 →
      s'.getMem 0x2030#64 = msg.extractLsb' 128 64 →
      s'.getMem 0x2038#64 = msg.extractLsb' 192 64 →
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
  have hfuel1 : fuel + S_SIGN_R = ((fuel + blkSignPostR.res.steps) + 1) + blkSignEntry.res.steps := by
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
  have hblkP := (pathRun_sound cfgNA signImage (pcAt 55) st2 30 (pcAt 32)
    stGpS11 blkSignPostR.res blkSignPostR (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st2 (pcAt 32) h2_pc h2_gp h2_s11] at hblkP
  set st3 := blkSignPostR.res.toState st2
  have h3_pc : st3.pc = pcAt 55 := rfl
  have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := rfl
  have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := rfl
  have h3_sp : st3.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := h2_sp
  have h3_s2 : st3.getReg s2 = rBase r := by
    have hraw : st3.getReg s2 = (st2.getMem 0x2180#64) <<< 26 := rfl
    rw [hraw, h2_out.1]; exact w_s2 ans
  have h3_w0 : st3.getMem 0x2000#64 = 2#64 := rfl
  have h3_w2 : st3.getMem 0x2010#64 = r.extractLsb' 38 64 := by
    have hraw : st3.getMem 0x2010#64 = ((st2.getMem 0x2188#64) <<< 26) ||| ((st2.getMem 0x2180#64) >>> 38) := rfl
    rw [hraw, h2_out.1, h2_out.2.1]; exact w_2 ans
  have h3_w3 : st3.getMem 0x2018#64 = (r.extractLsb' 102 32).zeroExtend 64 := by
    have hraw : st3.getMem 0x2018#64 =
        (((st2.getMem 0x2190#64) <<< 58) >>> 32) ||| ((st2.getMem 0x2188#64) >>> 38) := rfl
    rw [hraw, h2_out.2.1, h2_out.2.2.1]; exact w_3 ans
  have h3_m0 : st3.getMem 0x2020#64 = msg.extractLsb' 0 64 :=
    (show st3.getMem 0x2020#64 = st2.getMem 0x0#64 from rfl).trans ((h2_mem_lt _ (by decide)).trans hmsg.1)
  have h3_m1 : st3.getMem 0x2028#64 = msg.extractLsb' 64 64 :=
    (show st3.getMem 0x2028#64 = st2.getMem 0x8#64 from rfl).trans ((h2_mem_lt _ (by decide)).trans hmsg.2.1)
  have h3_m2 : st3.getMem 0x2030#64 = msg.extractLsb' 128 64 :=
    (show st3.getMem 0x2030#64 = st2.getMem 0x10#64 from rfl).trans ((h2_mem_lt _ (by decide)).trans hmsg.2.2.1)
  have h3_m3 : st3.getMem 0x2038#64 = msg.extractLsb' 192 64 :=
    (show st3.getMem 0x2038#64 = st2.getMem 0x18#64 from rfl).trans ((h2_mem_lt _ (by decide)).trans hmsg.2.2.2)
  have h3_mem_lt : ∀ a : Word, a.toNat < 0x2000 → st3.getMem a = s.getMem a := fun a ha => by
    rw [toState_getMem_frame (by
      simp only [blkSignPostR.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))]
    exact h2_mem_lt a ha
  have h3_sk : SkLoaded sk st3 := ⟨
    (h3_mem_lt 0x20#64 (by decide)).trans hsk.1, (h3_mem_lt 0x28#64 (by decide)).trans hsk.2.1,
    (h3_mem_lt 0x30#64 (by decide)).trans hsk.2.2.1, (h3_mem_lt 0x38#64 (by decide)).trans hsk.2.2.2⟩
  rw [map_execute_steps hblkP]
  have hcharge : (fun r_1 : Execution => k ((r_1.charge blkSignPostR.res.cycles 0).charge
      (ORACLE_QUERY_RISCV_CYCLES * (qR sk msg).blocks) (qR sk msg).blocks |>.charge blkSignEntry.res.cycles 0)) =
      (fun exec : Execution => k (exec.charge C_SIGN_R R_COMPRESSIONS)) := by
    funext exec; congr 1
    simp only [charge_charge, blocks_qR, R_COMPRESSIONS, C_SIGN_R]
    exact charge_eq (by omega) (by omega)
  rw [hcharge]
  exact hcont r st3 (truncR_lt ans) h3_pc h3_sp h3_gp h3_s11 h3_sk h3_s2 h3_w0 h3_w2 h3_w3
    h3_m0 h3_m1 h3_m2 h3_m3

/-! ### 3. `exec_powGrindLoop` & `exec_powGrind` (`idx 55..69`) -/

def S_POW_ITER : Nat :=
  1 + blkSignPowPreHash.res.steps + 1 + 1 + 980 + 1 + blkSignPowNext.res.steps
def C_POW_ITER : Nat :=
  1 + blkSignPowPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + 1 + 980 + 1 + blkSignPowNext.res.cycles
def S_POW_LOOP_MAX (rem : Nat) : Nat := rem * S_POW_ITER + 1
def C_POW_LOOP_MAX (rem : Nat) : Nat := rem * C_POW_ITER + 1
def S_POW_MAX : Nat := blkSignPowSetup.res.steps + S_POW_LOOP_MAX T_POW
def C_POW_MAX : Nat := blkSignPowSetup.res.cycles + C_POW_LOOP_MAX T_POW

theorem exec_powGrindLoop {α : Type} (msg : Message) (r : Bytes 17) (hr : r.toNat < 2 ^ 134) :
    ∀ (rem ctr : Nat) (s : MachineState) (fuel : Nat) (k : Execution → α)
      (cont : (Option (Bytes 4 × BitVec 256) × Nat) → OracleComp HashSpec α),
      ctr + rem = T_POW →
      s.pc = pcAt IDX_powLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s0 = BitVec.ofNat 64 ctr →
      s.getReg s1 = BitVec.ofNat 64 T_POW →
      s.getReg s2 = rBase r →
      s.getMem 0x2000#64 = 2#64 →
      s.getMem 0x2010#64 = r.extractLsb' 38 64 →
      s.getMem 0x2018#64 = (r.extractLsb' 102 32).zeroExtend 64 →
      s.getMem 0x2020#64 = msg.extractLsb' 0 64 →
      s.getMem 0x2028#64 = msg.extractLsb' 64 64 →
      s.getMem 0x2030#64 = msg.extractLsb' 128 64 →
      s.getMem 0x2038#64 = msg.extractLsb' 192 64 →
      (∀ (res : Option (Bytes 4 × BitVec 256) × Nat) (s' : MachineState) (fuel' cyc : Nat),
        fuel ≤ fuel' →
        cyc ≤ C_POW_LOOP_MAX rem →
        s'.getReg sp = s.getReg sp →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        (∀ a : Word, a.toNat % 8 = 0 →
          (a.toNat < 0x2008 ∨ (0x2010 ≤ a.toNat ∧ a.toNat < 0x2180) ∨
           (0x21A0 ≤ a.toNat ∧ a.toNat < ADDR_PORS_IDXS) ∨ ADDR_PORS_IDXS + 72 ≤ a.toNat) →
          s'.getMem a = s.getMem a) →
        (res.1 = none → s'.pc = pcAt IDX_haltFail) →
        (∀ ctrBv d, res.1 = some (ctrBv, d) →
          powGood d = true ∧
          s'.pc = pcAt IDX_powOk ∧
          s'.getMem 0x2008#64 = (rcEncode ctrBv r).extractLsb' 0 64 ∧
          s'.getMem 0x2180#64 = d.extractLsb' 0 64 ∧
          PorsIdxsAt s' (porsSorted (hmsgForsIdx d))) →
        (fun exec => k (exec.charge cyc res.2)) <$>
          Riscv.execute signImage fuel' s' = cont res) →
      k <$> Riscv.execute signImage (fuel + S_POW_LOOP_MAX rem) s =
        (powGrindLoop msg r rem ctr >>= cont) := by
  intro rem
  have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
  induction rem with
  | zero =>
    intro ctr s fuel k cont hsum hpc hgp hs11 hs0 hs1 _ _ _ _ _ _ _ _ hcont
    have hctr : ctr = T_POW := by omega
    subst hctr
    have hf_beq : fetch signImage s = some (.base (.BEQ s0 s1 (rel13 58 IDX_haltFail))) :=
      fetch_sign (i := 58) hpc rfl
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt IDX_haltFail)) :=
      (step_beq_taken hf_beq (by rw [hs0, hs1])).of_state_eq
        (by rw [hpc, show pcAt IDX_powLoop + signExtend13 (rel13 58 IDX_haltFail) = pcAt IDX_haltFail by decide])
    have hfuel : fuel + S_POW_LOOP_MAX 0 = fuel + 1 := by simp [S_POW_LOOP_MAX]
    rw [hfuel, map_execute_steps hbeq]
    simp only [powGrindLoop, pure_bind]
    exact hcont (none, 0) (s.setPC (pcAt IDX_haltFail)) fuel 1
      (le_refl _) (by simp [C_POW_LOOP_MAX])
      (getReg_setPC ..) ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)
      (fun _ _ _ => getMem_setPC ..) (fun _ => rfl) (fun _ _ h => by cases h)
  | succ rem ih =>
    intro ctr s fuel k cont hsum hpc hgp hs11 hs0 hs1 hs2 hw0 hw2 hw3 hm1 hm2 hm3 hm4 hcont
    have hTpow : T_POW = 33500000 := rfl
    have hctr_lt : ctr < T_POW := by omega
    have hf_beq : fetch signImage s = some (.base (.BEQ s0 s1 (rel13 58 IDX_haltFail))) :=
      fetch_sign (i := 58) hpc rfl
    have hne : s.getReg s0 ≠ s.getReg s1 := by
      rw [hs0, hs1]; intro heq; have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ctr < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : T_POW < 2 ^ 64)] at ht; omega
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt 59)) :=
      (step_beq_not_taken hf_beq hne).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 59)
    have hblk1 := (pathRun_sound cfgNA signImage (pcAt 65) st1 15 (pcAt 59)
      stGpS11 blkSignPowPreHash.res blkSignPowPreHash (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st1 (pcAt 59) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblk1
    set st2 := blkSignPowPreHash.res.toState st1
    have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := rfl
    have h2_s11 : st2.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := rfl
    have h2_sp : st2.getReg sp = s.getReg sp := (show st2.getReg sp = st1.getReg sp from rfl).trans (getReg_setPC ..)
    have h2_s0 : st2.getReg s0 = BitVec.ofNat 64 ctr := (show st2.getReg s0 = st1.getReg s0 from rfl).trans ((getReg_setPC ..).trans hs0)
    have h2_s1 : st2.getReg s1 = BitVec.ofNat 64 T_POW := (show st2.getReg s1 = st1.getReg s1 from rfl).trans ((getReg_setPC ..).trans hs1)
    have h2_s2 : st2.getReg s2 = rBase r := (show st2.getReg s2 = st1.getReg s2 from rfl).trans ((getReg_setPC ..).trans hs2)
    have h2_frame : ∀ a : Word, a.toNat ≠ 0x2008 → st2.getMem a = s.getMem a := fun a hne => by
      rw [toState_getMem_frame (by
        simp only [blkSignPowPreHash.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p rfl; simp only [Addr.eval]; intro heq; subst heq; exact hne (by decide))]
      exact getMem_setPC ..
    let ctrBv : Bytes 4 := BitVec.ofNat 32 ctr
    have hc26 : ctr < 2 ^ 26 := by rw [hTpow] at hctr_lt; omega
    have h2_w1 : st2.getMem 0x2008#64 = rBase r ||| BitVec.ofNat 64 ctr := by
      have hraw : st2.getMem 0x2008#64 = st1.getReg s2 ||| st1.getReg s0 := rfl
      rw [hraw, show st1.getReg s0 = BitVec.ofNat 64 ctr from (getReg_setPC ..).trans hs0,
        show st1.getReg s2 = rBase r from (getReg_setPC ..).trans hs2]
    have h2_in : hashInput st2 = qHmsg ctrBv msg r := by
      rw [hashInput_eq_words st2 0 rfl (by decide) (by rw [show st2.getReg .x10 = 0x2000#64 from rfl]; decide)]
      let ws : List Word :=
        [ 2#64, rBase r ||| BitVec.ofNat 64 ctr, r.extractLsb' 38 64, (r.extractLsb' 102 32).zeroExtend 64,
          msg.extractLsb' 0 64, msg.extractLsb' 64 64, msg.extractLsb' 128 64, msg.extractLsb' 192 64 ]
      have hrw : st2.readWords (st2.getReg .x10) (8 * (0 + 1)) = ws := by
        have ha10 : st2.getReg .x10 = 0x2000#64 := rfl
        rw [ha10]
        change st2.readWords 0x2000#64 ws.length = ws
        refine readWords_eq_of_getElem st2 ws 0x2000#64 ?_
        intro i hi
        change i < 8 at hi
        interval_cases i
        · exact (h2_frame _ (by decide)).trans hw0
        · exact h2_w1
        · exact (h2_frame _ (by decide)).trans hw2
        · exact (h2_frame _ (by decide)).trans hw3
        · exact (h2_frame _ (by decide)).trans hm1
        · exact (h2_frame _ (by decide)).trans hm2
        · exact (h2_frame _ (by decide)).trans hm3
        · exact (h2_frame _ (by decide)).trans hm4
      rw [hrw]
      exact queryOfWords_qHmsg ctr hc26 msg r hr
    have hf_ec : fetch signImage st2 = some (.base .ECALL) := fetch_sign (i := 65) rfl rfl
    have h2_t0 : st2.getReg .x5 = 0 := rfl
    have h2_hv : hashArgumentsValid st2 = true :=
      hashArgsValid_of_regs (src := 0x2000#64) (len := 64#64) (dst := 0x2180#64) rfl rfl rfl (by decide)
    have hfuel1 : fuel + S_POW_LOOP_MAX (rem + 1) =
        (((fuel + S_POW_LOOP_MAX rem + blkSignPowNext.res.steps + 1 + 980 + 1) + 1) +
          blkSignPowPreHash.res.steps) + 1 := by
      simp only [S_POW_LOOP_MAX, S_POW_ITER]; ring
    rw [hfuel1, map_execute_steps hbeq, map_execute_steps hblk1,
      map_execute_hash _ hf_ec h2_t0 h2_hv, h2_in]
    conv_rhs => rw [powGrindLoop]
    simp only [hashHmsg, bind_assoc]
    refine bind_congr fun d => ?_
    set st3 := writeHash st2 d
    have h3_pc : st3.pc = pcAt 66 := by rw [SignFors.pc_writeHash]; change pcAt 65 + 4#64 = pcAt 66; decide
    have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (SignFors.getReg_writeHash st2 d gp).trans h2_gp
    have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (SignFors.getReg_writeHash st2 d s11).trans h2_s11
    have h3_sp : st3.getReg sp = s.getReg sp := (SignFors.getReg_writeHash st2 d sp).trans h2_sp
    have h3_s0 : st3.getReg s0 = BitVec.ofNat 64 ctr := (SignFors.getReg_writeHash st2 d s0).trans h2_s0
    have h3_s1 : st3.getReg s1 = BitVec.ofNat 64 T_POW := (SignFors.getReg_writeHash st2 d s1).trans h2_s1
    have h3_s2 : st3.getReg s2 = rBase r := (SignFors.getReg_writeHash st2 d s2).trans h2_s2
    have h3_out := SignFors.getMem_writeHash_2180 st2 d rfl
    have h3_w1 : st3.getMem 0x2008#64 = rBase r ||| BitVec.ofNat 64 ctr :=
      (SignFors.getMem_writeHash_2180_frame st2 d _ rfl (Or.inl (by decide))).trans h2_w1
    have h3_frame : ∀ a : Word,
        (a.toNat < 0x2008 ∨ (0x2010 ≤ a.toNat ∧ a.toNat < 0x2180) ∨ 0x21A0 ≤ a.toNat) →
        st3.getMem a = s.getMem a := fun a ha =>
      (SignFors.getMem_writeHash_2180_frame st2 d a rfl
        (by rcases ha with h | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr h])).trans
        (h2_frame a (by rcases ha with h | ⟨h, _⟩ | h <;> omega))
    -- 66: `call (rel21 66 IDX_procPorsCheck)` + `procPorsCheck_spec`
    have hf66 : fetch signImage st3 = some (.base (.JAL ra (rel21 66 IDX_procPorsCheck))) :=
      fetch_sign (i := 66) h3_pc rfl
    set st3c := (st3.setReg ra (pcAt 67)).setPC (pcAt IDX_procPorsCheck)
    have hcall : Steps signImage st3 1 1 st3c :=
      (step_jal hf66).of_state_eq (by
        rw [h3_pc, show pcAt 66 + 4#64 = pcAt 67 by decide,
          show pcAt 66 + signExtend21 (rel21 66 IDX_procPorsCheck) = pcAt IDX_procPorsCheck by decide])
    have h3c_gp : st3c.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
      simp only [st3c, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : ra ≠ gp)]; exact h3_gp
    have h3c_ra : st3c.getReg ra = pcAt 67 := by
      simp only [st3c, getReg_setPC, getReg_setReg_eq (by decide : ra ≠ .x0)]
    have h3c_d : Words32At st3c (BitVec.ofNat 64 ADDR_HASH_OUT) d := by
      have hHO : BitVec.ofNat 64 ADDR_HASH_OUT = 0x2180#64 := by decide
      rw [hHO]
      exact ⟨by simp only [st3c, getMem_setPC, getMem_setReg]; exact h3_out.1,
             by simp only [st3c, getMem_setPC, getMem_setReg]; exact h3_out.2.1,
             by simp only [st3c, getMem_setPC, getMem_setReg]; exact h3_out.2.2.1,
             by simp only [st3c, getMem_setPC, getMem_setReg]; exact h3_out.2.2.2⟩
    obtain ⟨kChk, st4, hkChk, hstChk, h4_pc', h4_a0, h4_pors, h4_reg, h4_mem⟩ :=
      procPorsCheck_spec codeAt_sign_porsCheck st3c d rfl h3c_gp
        (by rw [h3c_ra]; decide) h3c_d
    have h4_pc : st4.pc = pcAt 67 := h4_pc'.trans h3c_ra
    have h4_reg_st3 : ∀ r, r ≠ a0 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → r ≠ ra →
        st4.getReg r = st3.getReg r := fun r ha0 ht0 ht1 ht2 ht3 ht4 ht5 ht6 hra => by
      rw [h4_reg r ha0 ht0 ht1 ht2 ht3 ht4 ht5 ht6]
      simp only [st3c, getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hra)]
    have h4_gp : st4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
      (h4_reg_st3 gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_gp
    have h4_s11 : st4.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
      (h4_reg_st3 s11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_s11
    have h4_sp : st4.getReg sp = s.getReg sp :=
      (h4_reg_st3 sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_sp
    have h4_s0 : st4.getReg s0 = BitVec.ofNat 64 ctr :=
      (h4_reg_st3 s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_s0
    have h4_s1 : st4.getReg s1 = BitVec.ofNat 64 T_POW :=
      (h4_reg_st3 s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_s1
    have h4_s2 : st4.getReg s2 = rBase r :=
      (h4_reg_st3 s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_s2
    have h4_frame : ∀ a : Word, a.toNat % 8 = 0 →
        (a.toNat < 0x2008 ∨ (0x2010 ≤ a.toNat ∧ a.toNat < 0x2180) ∨
         (0x21A0 ≤ a.toNat ∧ a.toNat < ADDR_PORS_IDXS) ∨ ADDR_PORS_IDXS + 72 ≤ a.toNat) →
        st4.getMem a = s.getMem a := fun a hal ha => by
      rw [h4_mem a hal (by rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inl h; exact Or.inr h])]
      simp only [st3c, getMem_setPC, getMem_setReg]
      exact h3_frame a (by rcases ha with h | h | ⟨h, _⟩ | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inr (Or.inr (by omega)))
    have hfuel2 : fuel + S_POW_LOOP_MAX rem + blkSignPowNext.res.steps + 1 + 980 + 1 =
        (((fuel + S_POW_LOOP_MAX rem + blkSignPowNext.res.steps + (980 - kChk)) + 1) + kChk) + 1 := by omega
    rw [hfuel2, map_execute_steps hcall, map_execute_steps hstChk]
    have hf67 : fetch signImage st4 = some (.base (.BNE a0 zero (rel13 67 IDX_powOk))) :=
      fetch_sign (i := 67) h4_pc rfl
    cases hpg : powGood d with
    | true =>
      simp only [ite_true, pure_bind]
      have ha0_ne : st4.getReg a0 ≠ st4.getReg zero := by
        rw [h4_a0, hpg, if_pos rfl, getReg_zero]; decide
      have hbr : Steps signImage st4 1 1 (st4.setPC (pcAt IDX_powOk)) :=
        (step_bne_taken hf67 ha0_ne).of_state_eq
          (by rw [h4_pc, show pcAt 67 + signExtend13 (rel13 67 IDX_powOk) = pcAt IDX_powOk by decide])
      rw [map_execute_steps hbr]
      have hcyc_le : 1 + blkSignPowPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks +
          1 + kChk + 1 ≤ C_POW_LOOP_MAX (rem + 1) := by
        rw [blocks_qHmsg]; simp only [C_POW_LOOP_MAX, C_POW_ITER, Nat.add_mul, Nat.one_mul]; omega
      have hcharge : (fun r_1 : Execution => k ((((((r_1.charge 1 0).charge kChk 0).charge 1 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks) (qHmsg ctrBv msg r).blocks).charge
          blkSignPowPreHash.res.cycles 0).charge 1 0)) =
          (fun exec : Execution => k (exec.charge
            (1 + blkSignPowPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks +
              1 + kChk + 1) 1)) := by
        funext exec; congr 1
        simp only [charge_charge, blocks_qHmsg]
        exact charge_eq (by omega) (by omega)
      rw [hcharge]
      refine hcont (some (ctrBv, d), 1) (st4.setPC (pcAt IDX_powOk))
        (fuel + S_POW_LOOP_MAX rem + blkSignPowNext.res.steps + (980 - kChk))
        (1 + blkSignPowPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks + 1 + kChk + 1)
        (by omega) hcyc_le
        ((getReg_setPC ..).trans h4_sp) ((getReg_setPC ..).trans h4_gp) ((getReg_setPC ..).trans h4_s11)
        (fun a hal ha => (getMem_setPC ..).trans (h4_frame a hal ha))
        (fun h => by cases h) ?_
      intro c' d' heq
      injection heq with hpair; injection hpair with hc' hd'
      subst hc'; subst hd'
      have hpors := h4_pors hpg
      exact ⟨hpg, rfl,
        (getMem_setPC ..).trans ((h4_mem _ (by decide) (Or.inl (by decide))).trans
          (by simp only [st3c, getMem_setPC, getMem_setReg]; exact h3_w1.trans (rc_w1 ctr hc26 r))),
        (getMem_setPC ..).trans ((h4_mem _ (by decide) (Or.inl (by decide))).trans
          (by simp only [st3c, getMem_setPC, getMem_setReg]; exact h3_out.1)),
        ⟨hpors.1, fun m => (getMem_setPC ..).trans (hpors.2 m)⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, bind_assoc]
      have ha0_eq : st4.getReg a0 = st4.getReg zero := by
        rw [h4_a0, hpg, if_neg Bool.false_ne_true, getReg_zero]
      have hbr : Steps signImage st4 1 1 (st4.setPC (pcAt 68)) :=
        (step_bne_not_taken hf67 ha0_eq).of_state_eq (by rw [h4_pc]; rfl)
      set st5 := st4.setPC (pcAt 68)
      have hblkN := (pathRun_sound cfgNA signImage (pcAt IDX_powLoop) st5 10 (pcAt 68)
        stGpS11 blkSignPowNext.res blkSignPowNext (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq st5 (pcAt 68) rfl ((getReg_setPC ..).trans h4_gp) ((getReg_setPC ..).trans h4_s11)] at hblkN
      set st6 := blkSignPowNext.res.toState st5
      have h6_s0 : st6.getReg s0 = BitVec.ofNat 64 (ctr + 1) := by
        have hraw : st6.getReg s0 = st5.getReg s0 + 1#64 := rfl
        rw [hraw, show st5.getReg s0 = BitVec.ofNat 64 ctr from (getReg_setPC ..).trans h4_s0, ← BitVec.ofNat_add]
      have h6_s1 : st6.getReg s1 = BitVec.ofNat 64 T_POW := (@getReg_setPC st4 (pcAt 68) s1).trans h4_s1
      have h6_s2 : st6.getReg s2 = rBase r := (@getReg_setPC st4 (pcAt 68) s2).trans h4_s2
      have h6_sp : st6.getReg sp = s.getReg sp := (@getReg_setPC st4 (pcAt 68) sp).trans h4_sp
      have h6_frame : ∀ a : Word, a.toNat % 8 = 0 →
          (a.toNat < 0x2008 ∨ (0x2010 ≤ a.toNat ∧ a.toNat < 0x2180) ∨
           (0x21A0 ≤ a.toNat ∧ a.toNat < ADDR_PORS_IDXS) ∨ ADDR_PORS_IDXS + 72 ≤ a.toNat) →
          st6.getMem a = s.getMem a := fun a hal ha => (@getMem_setPC st4 (pcAt 68) a).trans (h4_frame a hal ha)
      have hfuel3 : fuel + S_POW_LOOP_MAX rem + blkSignPowNext.res.steps + (980 - kChk) =
          ((fuel + (980 - kChk)) + S_POW_LOOP_MAX rem) + blkSignPowNext.res.steps := by omega
      rw [map_execute_steps hbr, hfuel3, map_execute_steps hblkN]
      let cThis := 1 + blkSignPowPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + 1 + kChk + 1 + blkSignPowNext.res.cycles
      have hcThis_le : cThis ≤ C_POW_ITER := by dsimp only [cThis, C_POW_ITER]; omega
      have hcharge : (fun r_1 : Execution => k (((((((r_1.charge blkSignPowNext.res.cycles 0).charge 1 0).charge
          kChk 0).charge 1 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qHmsg ctrBv msg r).blocks) (qHmsg ctrBv msg r).blocks).charge
          blkSignPowPreHash.res.cycles 0).charge 1 0)) =
          (fun exec : Execution => k (exec.charge cThis 1)) := by
        funext exec; congr 1
        simp only [charge_charge, blocks_qHmsg, cThis, Nat.mul_one]
        exact charge_eq (by omega) (by omega)
      rw [hcharge]
      refine ih (ctr + 1) st6 (fuel + (980 - kChk)) (fun exec => k (exec.charge cThis 1))
        (fun p => cont (p.1, p.2 + 1)) (by omega) rfl rfl rfl h6_s0 h6_s1 h6_s2
        ((h6_frame _ (by decide) (by decide)).trans hw0)
        ((h6_frame _ (by decide) (by decide)).trans hw2)
        ((h6_frame _ (by decide) (by decide)).trans hw3)
        ((h6_frame _ (by decide) (by decide)).trans hm1)
        ((h6_frame _ (by decide) (by decide)).trans hm2)
        ((h6_frame _ (by decide) (by decide)).trans hm3)
        ((h6_frame _ (by decide) (by decide)).trans hm4) ?_
      intro res s' fuel' cyc' hf' hcyc' hsp' hgp' hs11' hfr' hnone hsome
      have hcharge' : (fun exec : Execution => k ((exec.charge cyc' res.2).charge cThis 1)) =
          (fun exec : Execution => k (exec.charge (cThis + cyc') (res.2 + 1))) := by
        funext exec; congr 1; simp only [charge_charge]; exact charge_eq (by omega) (by omega)
      rw [hcharge']
      exact hcont (res.1, res.2 + 1) s' fuel' (cThis + cyc') (by omega)
        (by simp only [C_POW_LOOP_MAX, Nat.add_mul, Nat.one_mul] at hcyc' ⊢; omega)
        (hsp'.trans h6_sp) hgp' hs11'
        (fun a hal ha => (hfr' a hal ha).trans (h6_frame a hal ha)) hnone hsome

theorem exec_powGrind {α : Type} (msg : Message) (r : Bytes 17) (hr : r.toNat < 2 ^ 134)
    (s : MachineState) (fuel : Nat) (k : Execution → α)
    (cont : (Option (Bytes 4 × BitVec 256) × Nat) → OracleComp HashSpec α)
    (hpc : s.pc = pcAt 55)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs2 : s.getReg s2 = rBase r)
    (hw0 : s.getMem 0x2000#64 = 2#64)
    (hw2 : s.getMem 0x2010#64 = r.extractLsb' 38 64)
    (hw3 : s.getMem 0x2018#64 = (r.extractLsb' 102 32).zeroExtend 64)
    (hm0 : s.getMem 0x2020#64 = msg.extractLsb' 0 64)
    (hm1 : s.getMem 0x2028#64 = msg.extractLsb' 64 64)
    (hm2 : s.getMem 0x2030#64 = msg.extractLsb' 128 64)
    (hm3 : s.getMem 0x2038#64 = msg.extractLsb' 192 64)
    (hcont : ∀ (res : Option (Bytes 4 × BitVec 256) × Nat) (s' : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_POW_MAX →
      s'.getReg sp = s.getReg sp →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      (∀ a : Word, a.toNat % 8 = 0 → (a.toNat < 0x2000 ∨ ADDR_PORS_IDXS + 72 ≤ a.toNat) → s'.getMem a = s.getMem a) →
      (res.1 = none → s'.pc = pcAt IDX_haltFail) →
      (∀ ctrBv d, res.1 = some (ctrBv, d) →
        powGood d = true ∧
        s'.pc = pcAt IDX_powOk ∧
        (∀ i < 20, s'.getByte (0x2008#64 + BitVec.ofNat 64 i) = (rcEncode ctrBv r).extractLsb' (8 * i) 8) ∧
        s'.getMem 0x2180#64 = d.extractLsb' 0 64 ∧
        PorsIdxsAt s' (porsSorted (hmsgForsIdx d))) →
      (fun exec => k (exec.charge cyc res.2)) <$>
        Riscv.execute signImage fuel' s' = cont res) :
    k <$> Riscv.execute signImage (fuel + S_POW_MAX) s = (powGrind msg r >>= cont) := by
  have hblkS := (pathRun_sound cfgNA signImage (pcAt IDX_powLoop) s 10 (pcAt 55)
    stGpS11 blkSignPowSetup.res blkSignPowSetup (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt 55) hpc hgp hs11] at hblkS
  set st1 := blkSignPowSetup.res.toState s
  have h1_s1 : st1.getReg s1 = BitVec.ofNat 64 T_POW := by
    change (((0x1FF3#64 : Word) <<< 12) + signExtend12 0xB60#12) = BitVec.ofNat 64 T_POW; decide
  have h1_s2 : st1.getReg s2 = rBase r := (show st1.getReg s2 = s.getReg s2 from rfl).trans hs2
  have h1_mem : ∀ a : Word, st1.getMem a = s.getMem a := fun _ => rfl
  have hfuel : fuel + S_POW_MAX = (fuel + S_POW_LOOP_MAX T_POW) + blkSignPowSetup.res.steps := by
    unfold S_POW_MAX; omega
  rw [hfuel, map_execute_steps hblkS]
  unfold powGrind
  refine exec_powGrindLoop msg r hr T_POW 0 st1 fuel
    (fun exec => k (exec.charge blkSignPowSetup.res.cycles 0)) cont (by omega)
    rfl rfl rfl rfl h1_s1 h1_s2 ((h1_mem _).trans hw0) ((h1_mem _).trans hw2) ((h1_mem _).trans hw3)
    ((h1_mem _).trans hm0) ((h1_mem _).trans hm1) ((h1_mem _).trans hm2) ((h1_mem _).trans hm3) ?_
  intro res s' fuel' cyc' hf' hcyc' hsp' hgp' hs11' hfr' hnone hsome
  have hcharge : (fun exec : Execution => k ((exec.charge cyc' res.2).charge blkSignPowSetup.res.cycles 0)) =
      (fun exec : Execution => k (exec.charge (blkSignPowSetup.res.cycles + cyc') res.2)) := by
    funext exec; congr 1; simp only [charge_charge]; exact charge_eq (by omega) (by omega)
  rw [hcharge]
  refine hcont res s' fuel' (blkSignPowSetup.res.cycles + cyc') hf'
    (by unfold C_POW_MAX; omega) hsp' hgp' hs11'
    (fun a hal ha => (hfr' a hal (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr (Or.inr (Or.inr h)))).trans (h1_mem a))
    hnone ?_
  intro ctrBv d hres
  obtain ⟨hpg, hpc', hw1', hd0, hpors⟩ := hsome ctrBv d hres
  refine ⟨hpg, hpc', ?_, hd0, hpors⟩
  refine getByte_rc_from_words s' (rcEncode ctrBv r) hw1' ?_ ?_
  · rw [hfr' _ (by decide) (Or.inr (Or.inl ⟨by decide, by decide⟩)), h1_mem, hw2]; exact rc_w2 ctrBv r
  · rw [hfr' _ (by decide) (Or.inr (Or.inl ⟨by decide, by decide⟩)), h1_mem, hw3]; exact rc_w3' ctrBv r

/-! ### 4. `exec_signPre` (`idx 0..85`): full prologue + `hashR` + `powGrind` + `procPorsSign` + `htInit` -/

def S_SIGN_PRE_MAX : Nat :=
  S_SIGN_R + S_POW_MAX +
  blkSignPowOk1.res.steps + (7 * 20 + 2) + blkSignPowOk2.res.steps +
  S_PORS_SIGN_MAX + blkSignHtInit.res.steps + S_HALT_FAIL
def C_SIGN_PRE_MAX : Nat :=
  C_SIGN_R + C_POW_MAX +
  blkSignPowOk1.res.cycles + (7 * 20 + 2) + blkSignPowOk2.res.cycles +
  C_PORS_SIGN_MAX + blkSignHtInit.res.cycles + C_HALT_FAIL

/-- End-to-end prologue + `hashR` + `powGrind` + `forsSign` (`procPorsSign`) refinement for
`signImage` (`idx 0..85`). Either halts `.failure` on `powGrind = none` with
`R_COMPRESSIONS + powTrials` compressions, or hands off to `contHt` at `pcAt IDX_htLoop` (`86`). -/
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
    blkSignPowOk1.res.steps + (7 * 20 + 2) + blkSignPowOk2.res.steps +
    S_PORS_SIGN_MAX + blkSignHtInit.res.steps + S_HALT_FAIL
  have hfuel0 : fuel + S_SIGN_PRE_MAX = (fuel + S_REST + S_POW_MAX) + S_SIGN_R := by
    dsimp only [S_SIGN_PRE_MAX, S_REST]
    generalize S_POW_MAX = p; generalize S_PORS_SIGN_MAX = q; omega
  rw [hfuel0]
  refine exec_signR sk msg s0 (fuel + S_REST + S_POW_MAX) k _ hpc0 hsp0 hsk0 hmsg0 ?_
  intro r s55 hr h55_pc h55_sp h55_gp h55_s11 h55_sk h55_s2 h55_w0 h55_w2 h55_w3 h55_m0 h55_m1 h55_m2 h55_m3
  refine exec_powGrind msg r hr s55 (fuel + S_REST)
    (fun exec => k (exec.charge C_SIGN_R R_COMPRESSIONS)) _
    h55_pc h55_gp h55_s11 h55_s2 h55_w0 h55_w2 h55_w3 h55_m0 h55_m1 h55_m2 h55_m3 ?_
  intro ⟨powOpt, powTrials⟩ sP fuelP cycP hfP hcycP hP_sp hP_gp hP_s11 hP_fr hP_none hP_some
  cases powOpt with
  | none =>
    simp only
    have hfuelF : fuelP = (fuelP - S_HALT_FAIL) + S_HALT_FAIL := by
      have hle : S_HALT_FAIL ≤ fuelP := le_trans (by dsimp only [S_REST]; generalize S_PORS_SIGN_MAX = q; omega) hfP
      omega
    rw [hfuelF, exec_signHaltFail sP (fuelP - S_HALT_FAIL) _ (hP_none rfl) hP_gp hP_s11]
    simp only [Execution.charge, Nat.add_zero]
    exact hfail (blkSignHaltFail.res.toState sP) powTrials (C_SIGN_R + (cycP + C_HALT_FAIL))
      (by
        dsimp only [C_SIGN_PRE_MAX]
        generalize C_POW_MAX = cp at hcycP ⊢; generalize C_PORS_SIGN_MAX = cq
        omega)
  | some pair =>
    rcases pair with ⟨powCtr, d⟩
    simp only
    obtain ⟨hP_pg, hP_pc, hP_rc, hP_d0, hP_idxs⟩ := hP_some powCtr d rfl
    have hP_good : porsIdxGood (hmsgForsIdx d) = true := ((powGood_iff d).mp hP_pg).2
    have hP_sk : SkLoaded sk sP := ⟨
      (hP_fr _ (by decide) (Or.inl (by decide))).trans h55_sk.1,
      (hP_fr _ (by decide) (Or.inl (by decide))).trans h55_sk.2.1,
      (hP_fr _ (by decide) (Or.inl (by decide))).trans h55_sk.2.2.1,
      (hP_fr _ (by decide) (Or.inl (by decide))).trans h55_sk.2.2.2⟩
    -- 1. blkSignPowOk1 (`70..73 -> IDX_procMemcpyBytes`) + procMemcpyBytes(20) + blkSignPowOk2 (`74..80 -> IDX_procPorsSign`)
    have hblkO1 := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) sP 10 (pcAt IDX_powOk)
      stGpS11 blkSignPowOk1.res blkSignPowOk1 (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sP (pcAt IDX_powOk) hP_pc hP_gp hP_s11] at hblkO1
    set sO1 := blkSignPowOk1.res.toState sP
    have hO1_a0 : sO1.getReg a0 = 0x80#64 := rfl
    have hO1_a1 : sO1.getReg a1 = 0x2008#64 := rfl
    have hO1_a2 : sO1.getReg a2 = 20#64 := rfl
    have hO1_ra : sO1.getReg ra = pcAt 74 := rfl
    have hO1_fr : ∀ a : Word, sO1.getMem a = sP.getMem a := fun _ => rfl
    obtain ⟨sM20, hmM20, hM20_pc, hM20_reg, hM20_cp, hM20_fr⟩ :=
      procMemcpyBytes_spec codeAt_sign_memcpyBytes 20 sO1 rfl hO1_a2
        (by rw [hO1_a0]; decide) (by rw [hO1_a1]; decide)
        (Or.inl (by rw [hO1_a0, hO1_a1]; decide)) (by rw [hO1_ra]; decide)
    have hM20_mem_out : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ MEMORY_BYTES →
        (a.toNat + 8 ≤ 0x80 ∨ 0x94 ≤ a.toNat) → sM20.getMem a = sO1.getMem a := by
      intro a hal hrng hout
      apply getMem_eq_of_getByte_eq hal hrng; intro k hk
      have hto : (a + BitVec.ofNat 64 k).toNat = a.toNat + k :=
        toNat_add_ofNat_lt (B := MEMORY_BYTES) (by omega) (by decide)
      exact hM20_fr _ (by rw [hO1_a0, hto, show (0x80#64 : Word).toNat = 0x80 by decide]; omega)
    have hblkO2 := (pathRun_sound cfgNA signImage (pcAt IDX_procPorsSign) sM20 15 (pcAt 74)
      stGpS11 blkSignPowOk2.res blkSignPowOk2 (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sM20 (pcAt 74) (hM20_pc.trans hO1_ra)
      (hM20_reg gp (by decide) (by decide) (by decide) (by decide))
      (hM20_reg s11 (by decide) (by decide) (by decide) (by decide))] at hblkO2
    set sO2 := blkSignPowOk2.res.toState sM20
    have hO2_fr : ∀ a : Word, a.toNat ≠ 0x3360 → sO2.getMem a = sM20.getMem a := fun a hne =>
      toState_getMem_frame (by
        simp only [blkSignPowOk2.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p rfl; simp only [Addr.eval]; intro heq; subst heq; exact hne (by decide))
    have hM20_d0 : sM20.getMem 0x2180#64 = d.extractLsb' 0 64 :=
      (hM20_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _).trans hP_d0)
    have hO2_pos : sO2.getMem 0x3360#64 = (hmsgPos d).zeroExtend 64 := by
      have hraw : sO2.getMem 0x3360#64 = (((sM20.getMem 0x2180#64) <<< 20) >>> 20) := rfl
      rw [hraw, hM20_d0]; exact hmsgPos_shift_eq d
    have hO2_s10 : sO2.getReg s10 = posW0Base (hmsgPos d) := by
      have hraw : sO2.getReg s10 = ((((sM20.getMem 0x2180#64) <<< 20) >>> 20) <<< 16) := rfl
      rw [hraw, hM20_d0, hmsgPos_shift_eq d]; rfl
    have hO2_sp : sO2.getReg sp = BitVec.ofNat 64 MEMORY_BYTES :=
      (hM20_reg sp (by decide) (by decide) (by decide) (by decide)).trans (hP_sp.trans h55_sp)
    have hO2_ra : sO2.getReg ra = pcAt 81 := rfl
    have hO2_sk : SkLoaded sk sO2 := ⟨
      (hO2_fr _ (by decide)).trans ((hM20_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _).trans hP_sk.1)),
      (hO2_fr _ (by decide)).trans ((hM20_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _).trans hP_sk.2.1)),
      (hO2_fr _ (by decide)).trans ((hM20_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _).trans hP_sk.2.2.1)),
      (hO2_fr _ (by decide)).trans ((hM20_mem_out _ (by decide) (by decide) (by decide)).trans ((hO1_fr _).trans hP_sk.2.2.2))⟩
    have hO2_idxs : PorsIdxsAt sO2 (porsSorted (hmsgForsIdx d)) :=
      ⟨hP_idxs.1, fun m => by
        have hm := m.isLt
        have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
        have hM : MEMORY_BYTES = 2 ^ 24 := rfl
        have hto : (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * m.val)).toNat = ADDR_PORS_IDXS + 8 * m.val := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hO2_fr _ (by rw [hto]; omega),
          hM20_mem_out _ (by rw [hto]; omega) (by rw [hto]; omega) (Or.inr (by rw [hto]; omega)),
          hO1_fr _]
        exact hP_idxs.2 m⟩
    have hO2_rc : ∀ i < 20, sO2.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_R + i)) =
        (rcEncode powCtr r).extractLsb' (8 * i) 8 := fun i hi => by
      have hAS : ADDR_SIGNATURE = 0x80 := rfl
      have hOR : OFF_R = 0 := rfl
      have haddr : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_R + i) = 0x80#64 + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq; simp [hAS, hOR, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [haddr]
      have hto : (0x80#64 + BitVec.ofNat 64 i).toNat = 0x80 + i :=
        toNat_add_ofNat_lt (B := 0x2000) (by rw [show (0x80#64 : Word).toNat = 0x80 by decide]; omega) (by decide)
      rw [getByte_eq_of_getMem_eq (hO2_fr _ (by rw [alignToDword_toNat, hto]; omega))]
      have hcp := hM20_cp i hi; rw [hO1_a0, hO1_a1] at hcp; rw [hcp]
      rw [getByte_eq_of_getMem_eq (hO1_fr _)]
      exact hP_rc i hi
    -- 2. `exec_porsSign` (`202..389` -> `pcAt 81`)
    let S_PRE_PORS : Nat := blkSignPowOk1.res.steps + (7 * 20 + 2) + blkSignPowOk2.res.steps
    let fAfterPors : Nat := fuelP - (S_PRE_PORS + S_PORS_SIGN_MAX)
    have hfuelO : fuelP = (((fAfterPors + S_PORS_SIGN_MAX) + blkSignPowOk2.res.steps) + (7 * 20 + 2)) +
        blkSignPowOk1.res.steps := by
      have hle : S_PRE_PORS + S_PORS_SIGN_MAX ≤ fuelP := by
        have h1 : S_PRE_PORS + S_PORS_SIGN_MAX ≤ S_REST := by
          dsimp only [S_REST, S_PRE_PORS]; generalize S_PORS_SIGN_MAX = q; omega
        exact le_trans (le_trans h1 (Nat.le_add_left S_REST fuel)) hfP
      dsimp only [fAfterPors, S_PRE_PORS] at hle ⊢
      generalize S_PORS_SIGN_MAX = q at hle ⊢; omega
    rw [hfuelO, map_execute_steps hblkO1, map_execute_steps hmM20, map_execute_steps hblkO2]
    refine exec_porsSign (hmsgPos d) (hmsgForsIdx d) sk hP_good sO2 fAfterPors _ _
      MEMORY_BYTES (by decide) (le_refl _) (by decide)
      rfl rfl rfl hO2_sp rfl hO2_s10 (by rw [hO2_ra]; decide) hO2_sk hO2_idxs ?_
    intro forsRoot forsSig sPS fuelPS cycPS hfPS hcycPS hPS_pc hPS_gp hPS_s11 hPS_sp hPS_s8
      hPS_a0 hPS_a1 hPS_sk hPS_fors hPS_byte hPS_mem
    -- 3. `blkSignHtInit` (`81..85` -> `pcAt IDX_htLoop`)
    have hblkHI := (pathRun_sound cfgNA signImage (pcAt IDX_htLoop) sPS 15 (pcAt 81)
      stGpS11 blkSignHtInit.res blkSignHtInit (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sPS (pcAt 81) (hPS_pc.trans hO2_ra) hPS_gp hPS_s11] at hblkHI
    set sHI := blkSignHtInit.res.toState sPS
    have hHI_fr_lt : ∀ a : Word, a.toNat < 0x2000 → sHI.getMem a = sPS.getMem a := fun a ha =>
      toState_getMem_frame (by
        simp only [blkSignHtInit.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl) <;> (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))
    have hHI_r0 : sHI.getMem 0x3340#64 = lo64 forsRoot := by
      have hraw : sHI.getMem 0x3340#64 = sPS.getReg a0 := rfl
      rw [hraw, hPS_a0]
    have hHI_r1 : sHI.getMem 0x3348#64 = hi64 forsRoot := by
      have hraw : sHI.getMem 0x3348#64 = sPS.getReg a1 := rfl
      rw [hraw, hPS_a1]
    have hHI_s7 : sHI.getReg s7 = (hmsgPos d).zeroExtend 64 := by
      have hraw : sHI.getReg s7 = sPS.getMem 0x3360#64 := rfl
      rw [hraw, hPS_mem _ (by decide) (Or.inr (Or.inl ⟨by decide, by decide⟩)), hO2_pos]
    have hfuelPS_ge : fuel + blkSignHtInit.res.steps ≤ fuelPS := by
      have h1 : fuel + blkSignHtInit.res.steps ≤ fAfterPors := by
        have hsp : S_REST = (S_PRE_PORS + S_PORS_SIGN_MAX) + (blkSignHtInit.res.steps + S_HALT_FAIL) := by
          dsimp only [S_REST, S_PRE_PORS]; generalize S_PORS_SIGN_MAX = q; omega
        rw [hsp] at hfP
        have h2 : fuel + blkSignHtInit.res.steps + (S_PRE_PORS + S_PORS_SIGN_MAX) ≤ fuelP := by
          have h3 : fuel + blkSignHtInit.res.steps + (S_PRE_PORS + S_PORS_SIGN_MAX) ≤
              fuel + ((S_PRE_PORS + S_PORS_SIGN_MAX) + (blkSignHtInit.res.steps + S_HALT_FAIL)) := by
            generalize S_PRE_PORS + S_PORS_SIGN_MAX = m; omega
          exact le_trans h3 hfP
        exact Nat.le_sub_of_add_le h2
      exact le_trans h1 hfPS
    rw [show fuelPS = (fuelPS - blkSignHtInit.res.steps) + blkSignHtInit.res.steps by omega,
      map_execute_steps hblkHI]
    let totalCyc : Nat :=
      C_SIGN_R + cycP + blkSignPowOk1.res.cycles + (7 * 20 + 2) + blkSignPowOk2.res.cycles +
      cycPS + blkSignHtInit.res.cycles
    have hcharge : (fun r_1 : Execution => k (((((((r_1.charge blkSignHtInit.res.cycles 0).charge
        cycPS FORS_SIGN_COMPRESSIONS).charge blkSignPowOk2.res.cycles 0).charge (7 * 20 + 2) 0).charge
        blkSignPowOk1.res.cycles 0).charge cycP powTrials).charge C_SIGN_R R_COMPRESSIONS)) =
        (fun exec : Execution => k (exec.charge totalCyc (R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS))) := by
      funext exec; congr 1
      simp only [charge_charge, totalCyc]
      exact charge_eq (by omega) (by omega)
    rw [hcharge]
    have hcyc_le : totalCyc ≤ C_SIGN_PRE_MAX := by
      dsimp only [totalCyc, C_SIGN_PRE_MAX]
      generalize C_POW_MAX = cp at hcycP ⊢; generalize C_PORS_SIGN_MAX = cq at hcycPS ⊢; omega
    have hPS_pref : SigPrefixLoaded r powCtr forsSig sPS := by
      refine ⟨fun i hi => ?_, hPS_fors⟩
      have hRC : RC_BYTES = 20 := rfl
      have hAS : ADDR_SIGNATURE = 0x80 := rfl
      have hOR : OFF_R = 0 := rfl
      rw [hPS_byte _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
      exact hO2_rc i hi
    exact hht r powCtr d forsRoot forsSig powTrials sHI (fuelPS - blkSignHtInit.res.steps) totalCyc
      (by omega) hcyc_le rfl hPS_sp rfl rfl rfl hHI_s7 rfl hPS_s8
      ⟨(hHI_fr_lt _ (by decide)).trans hPS_sk.1, (hHI_fr_lt _ (by decide)).trans hPS_sk.2.1,
       (hHI_fr_lt _ (by decide)).trans hPS_sk.2.2.1, (hHI_fr_lt _ (by decide)).trans hPS_sk.2.2.2⟩
      hHI_r0 hHI_r1 (sigPrefixLoaded_of_mem_lt hPS_pref hHI_fr_lt)

end ShrincsGolfCandidate.W2.Ref.SignPre

#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.initialState_sign_loaded
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_signHaltOk
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_signHaltFail
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_signR
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_powGrind
#print axioms ShrincsGolfCandidate.W2.Ref.SignPre.exec_signPre
