import ShrincsGolfCandidate.W3.Ref.SignBlocks
import ShrincsGolfCandidate.W3.Ref.CporsMath
import ShrincsGolfCandidate.W3.Spec.Scheme

/-!
# Wave 3 (`B2`, `S = 3,939 B`) Sign Prologue & `H_msg` Grinding Refinement (`SignPre`, `idx 0..176` + `haltFail`)

Proves exact RV64IM refinement and worst-case step/cycle bounds on `W3.Prog.Sign.signImage` from
`initialState sub .sign (sk, msg)` through:
1. `initialState_sign_loaded` and `exec_signHaltFail` (`idx 273..275`).
2. `exec_cpUnpack` (`idx 84..102`): word-aligned unpacking of `f_0..f_8` into `[0x3380..0x33C8)`.
3. `exec_cpSort` (`idx 103..117`): 9-element pointer insertion sort, matching `W3.Spec.cpSorted d`
   via `CporsMath.sort_eq_insertionSort`.
4. `exec_cpOctCheck` (`idx 118..154`) & `exec_cpAccept_check` (`idx 81..154`): PoW check
   (`powVal d < 37500`), strict index ascent (`ascStrict (cpIdxs d)`), and 21-insn branchless
   `bitLen17` closed-form Octopus size check (`octSize (cpIdxs d) ≤ 92`), matching `cpAccept d`.
5. `exec_signR` (`idx 0..71`): `hashR sk msg`, storing `R_lo` at `0x0080..0x0088` and `0x3300..0x3308`,
   `R_hi4` at `0x3310`, pre-loading the `qHmsg` frame at `0x2000..0x2038`, and setting `s0 = 0`,
   `s1 = T_CPORS`, `s2 = (m0 <<< 32) ||| rhi`, `s3 = POW_THRESH`.
6. `exec_hmsgGrindLoop` & `exec_hmsgGrind` (`idx 72..156`): exact `W3.Spec.hmsgGrind msg rlo rhi`.
7. `exec_signPre_cporsOk` (`idx 0..156` + `haltFail`) and `exec_signPre` (`idx 0..176` + `haltFail`),
   delivering the exact handoff state at `pcAt IDX_octCntZero` (`177`) into `SignCpors`.
-/

namespace ShrincsGolfCandidate.W3.Ref.SignPre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Prog.Sign
open ShrincsGolfCandidate.W3.Ref.KeygenBlocks
open ShrincsGolfCandidate.W3.Ref.SignBlocks
open ShrincsGolfCandidate.W3.Ref.CporsMath

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! ### 1. Shared execution, `writeHash`, memory, bit-extraction, initial-state, and halt helpers -/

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

private theorem pc_writeHash (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4#64 := rfl

private theorem map_execute_steps {α : Type} {image : Image} {s t : MachineState} {steps cyc : Nat}
    (h : Steps image s steps cyc t) (fuel : Nat) (k : Execution → α) :
    k <$> Riscv.execute image (fuel + steps) s =
      (fun r => k (r.charge cyc 0)) <$> Riscv.execute image fuel t := by
  rw [Steps.execute h fuel, Functor.map_map]

private theorem map_execute_hash {α : Type} {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) (k : Execution → α) :
    k <$> Riscv.execute image (fuel + 1) s = (do
      let a ← HashSpec.query (hashInput s)
      (fun r => k (r.charge (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks)) <$>
        Riscv.execute image fuel (writeHash s a)) := by
  rw [execute_hash fuel hf ht0 hv, map_bind]
  refine bind_congr fun a => ?_
  rw [Functor.map_map]

private theorem getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem bv_ofNat_sub1 (n : Nat) :
    BitVec.ofNat 64 (n + 1) + signExtend12 0xFFF#12 = BitVec.ofNat 64 n := by
  rw [show signExtend12 0xFFF#12 = -(1#64) by decide, BitVec.ofNat_add, BitVec.add_assoc,
    show (1#64 : Word) + -(1#64) = 0#64 by decide, BitVec.add_zero]

private theorem bv_ofNat_sub8 (n : Nat) :
    BitVec.ofNat 64 (n + 8) + signExtend12 0xFF8#12 = BitVec.ofNat 64 n := by
  rw [show signExtend12 0xFF8#12 = -(8#64) by decide, BitVec.ofNat_add, BitVec.add_assoc,
    show (8#64 : Word) + -(8#64) = 0#64 by decide, BitVec.add_zero]

private theorem getReg_writeHash (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r := by
  unfold writeHash
  simp only [getReg_setPC, getReg_writeWords]

private theorem getMem_writeHash_2180 (s : MachineState) (ans : BitVec 256)
    (hdst : s.getReg a2 = 0x2180#64) :
    (writeHash s ans).getMem 0x2180#64 = ans.extractLsb' 0 64 ∧
    (writeHash s ans).getMem 0x2188#64 = ans.extractLsb' 64 64 ∧
    (writeHash s ans).getMem 0x2190#64 = ans.extractLsb' 128 64 ∧
    (writeHash s ans).getMem 0x2198#64 = ans.extractLsb' 192 64 := by
  have h := getMem_writeHash_word s ans (by rw [hdst]; decide)
  simpa only [hdst,
    show (0x2180#64 + 8#64 : Word) = 0x2188#64 by decide,
    show (0x2180#64 + 16#64 : Word) = 0x2190#64 by decide,
    show (0x2180#64 + 24#64 : Word) = 0x2198#64 by decide] using h

private theorem getMem_writeHash_2180_frame (s : MachineState) (ans : BitVec 256) (a : Word)
    (hdst : s.getReg a2 = 0x2180#64) (hout : a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) :
    (writeHash s ans).getMem a = s.getMem a := by
  apply getMem_writeHash_frame s ans a <;> rw [hdst] <;>
  · intro h; subst h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hout; omega

private theorem bv_add_ofNat_eq (base off : Nat) (h : base + off < 2 ^ 64) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 off = BitVec.ofNat 64 (base + off) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem bv_ofNat_toNat_lt (n : Nat) (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Any initial state for `.sign` starts at `pcAt 0`, `sp = MEMORY_BYTES`, with `sk` and `msg` loaded. -/
theorem initialState_sign_loaded (sub : Submission) (hl : sub.layout = W3_LAYOUT)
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
    simp only [W3_LAYOUT, ADDR_SECRETKEY, ADDR_MESSAGE, List.foldl,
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

/-! ### 1b. Bit-extraction and word-algebra helpers -/

private theorem bv_getLsbD_ge {n : Nat} (x : BitVec n) {i : Nat} (h : n ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem truncR_lo64 (ans : BitVec 256) :
    lo64 (truncR ans).1 = ans.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo64, truncR, hi]

private theorem truncR_hi64 (ans : BitVec 256) :
    hi64 (truncR ans).1 = ans.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi64, truncR, hi]

private theorem truncR_rhi_word (ans : BitVec 256) :
    (ans.extractLsb' 128 64) &&& 15#64 = (truncR ans).2.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [truncR, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h4 : i < 4
  · have h15 : (15#64 : Word).getLsbD i = true := by
      simp only [BitVec.getLsbD, show (15#64 : Word).toNat = 2 ^ 4 - 1 by decide,
        Nat.testBit_two_pow_sub_one, decide_eq_true h4]
    simp [h4, h15]
  · have h15 : (15#64 : Word).getLsbD i = false := by
      simp only [BitVec.getLsbD, show (15#64 : Word).toNat = 2 ^ 4 - 1 by decide,
        Nat.testBit_two_pow_sub_one, decide_eq_false h4]
    simp [h4, h15]

private theorem rhc_word_eq (rhi : BitVec 4) (ctr : Nat) (hctr : ctr < 2 ^ 28) :
    ((BitVec.ofNat 64 ctr) <<< 4) ||| rhi.zeroExtend 64 = (rhcOf rhi ctr).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rhcOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, getLsbD_leCat]
  by_cases h4 : i < 4
  · simp [h4, hi]
  · have hr0 : rhi.getLsbD i = false := bv_getLsbD_ge rhi (by omega)
    by_cases h32 : i < 32
    · have hlt28 : i - 4 < 28 := by omega
      have hct : (BitVec.ofNat 64 ctr).getLsbD (i - 4) = (BitVec.ofNat 28 ctr).getLsbD (i - 4) := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt_trans hctr (by decide) : ctr < 2 ^ 64),
          Nat.mod_eq_of_lt hctr]
      simp [h4, hi, hr0, hlt28, hct]
    · have hge28 : 28 ≤ i - 4 := by omega
      have hct0 : (BitVec.ofNat 64 ctr).getLsbD (i - 4) = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt_trans hctr (by decide) : ctr < 2 ^ 64)]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hctr (Nat.pow_le_pow_right (by omega) hge28))
      have hct28 : (BitVec.ofNat 28 ctr).getLsbD (i - 4) = false :=
        bv_getLsbD_ge (BitVec.ofNat 28 ctr) hge28
      simp [h4, hi, hr0, hct0, hct28]

private theorem hmsg_word3_eq (rhi : BitVec 4) (ctr : Nat) (m0 : Word) (hctr : ctr < 2 ^ 28) :
    ((BitVec.ofNat 64 ctr) <<< 4) ||| ((m0 <<< 32) ||| rhi.zeroExtend 64) =
      ((rhcOf rhi ctr).zeroExtend 64) ||| (m0 <<< 32) := by
  rw [← rhc_word_eq rhi ctr hctr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or]
  cases ((BitVec.ofNat 64 ctr <<< 4).getLsbD i) <;>
    cases ((m0 <<< 32).getLsbD i) <;>
    cases ((rhi.zeroExtend 64).getLsbD i) <;> rfl

private theorem powVal_ushr48_eq (d : BitVec 256) :
    (d.extractLsb' 0 64) >>> 48 = (powVal d).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [powVal, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h16 : i < 16
  · simp [h16, hi, show 48 + i < 64 by omega]
  · have hge64 : ¬ (48 + i < 64) := by omega
    simp [h16, hi, hge64]

private theorem hmsgPos_shift_eq (d : BitVec 256) :
    ((d.extractLsb' 0 64) <<< 21) >>> 21 = (hmsgPos d).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hmsgPos, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    Nat.zero_add, hi, decide_true, Bool.true_and]
  by_cases h43 : i < 43
  · simp [h43, hi, show 21 + i < 64 by omega, show 21 + i - 21 = i by omega]
  · have hge64 : ¬ (21 + i < 64) := by omega
    simp [h43, hge64]

private theorem word_field0_eq (d : BitVec 256) (w : Nat) (hw : w < 3) :
    (((d.extractLsb' (64 * (1 + w)) 64) <<< 46) >>> 46 : Word) =
      BitVec.ofNat 64 (hmsgField d ⟨3 * w, by omega⟩).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt18 : (hmsgField d ⟨3 * w, by omega⟩).toNat < 2 ^ 18 := (hmsgField d ⟨3 * w, by omega⟩).isLt
  have hlt64 : (hmsgField d ⟨3 * w, by omega⟩).toNat < 2 ^ 64 := lt_trans hlt18 (by decide)
  have hof : (BitVec.ofNat 64 (hmsgField d ⟨3 * w, by omega⟩).toNat).getLsbD i =
      (hmsgField d ⟨3 * w, by omega⟩).getLsbD i := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  rw [hof]
  simp only [hmsgField, fieldOff, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb']
  have hd : 3 * w / 3 = w := by omega
  have hm : 3 * w % 3 = 0 := by omega
  rw [hd, hm]
  by_cases h18 : i < 18
  · simp [hi, h18, show 46 + i < 64 by omega, show 46 + i - 46 = i by omega]
  · simp [h18, show ¬ (46 + i < 64) by omega]

private theorem word_field1_eq (d : BitVec 256) (w : Nat) (hw : w < 3) :
    ((((d.extractLsb' (64 * (1 + w)) 64) >>> 18) <<< 46) >>> 46 : Word) =
      BitVec.ofNat 64 (hmsgField d ⟨3 * w + 1, by omega⟩).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt18 : (hmsgField d ⟨3 * w + 1, by omega⟩).toNat < 2 ^ 18 := (hmsgField d ⟨3 * w + 1, by omega⟩).isLt
  have hlt64 : (hmsgField d ⟨3 * w + 1, by omega⟩).toNat < 2 ^ 64 := lt_trans hlt18 (by decide)
  have hof : (BitVec.ofNat 64 (hmsgField d ⟨3 * w + 1, by omega⟩).toNat).getLsbD i =
      (hmsgField d ⟨3 * w + 1, by omega⟩).getLsbD i := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  rw [hof]
  simp only [hmsgField, fieldOff, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb']
  have hd : (3 * w + 1) / 3 = w := by omega
  have hm : (3 * w + 1) % 3 = 1 := by omega
  rw [hd, hm]
  by_cases h18 : i < 18
  · simp [h18, show 46 + i < 64 by omega, show 46 + i - 46 = i by omega,
      show 18 + i < 64 by omega, show 64 * (1 + w) + (18 + i) = 64 * (1 + w) + 18 + i by omega]
  · simp [h18, show ¬ (46 + i < 64) by omega]

private theorem word_field2_eq (d : BitVec 256) (w : Nat) (hw : w < 3) :
    (((((d.extractLsb' (64 * (1 + w)) 64) >>> 18) >>> 18) <<< 46) >>> 46 : Word) =
      BitVec.ofNat 64 (hmsgField d ⟨3 * w + 2, by omega⟩).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt18 : (hmsgField d ⟨3 * w + 2, by omega⟩).toNat < 2 ^ 18 := (hmsgField d ⟨3 * w + 2, by omega⟩).isLt
  have hlt64 : (hmsgField d ⟨3 * w + 2, by omega⟩).toNat < 2 ^ 64 := lt_trans hlt18 (by decide)
  have hof : (BitVec.ofNat 64 (hmsgField d ⟨3 * w + 2, by omega⟩).toNat).getLsbD i =
      (hmsgField d ⟨3 * w + 2, by omega⟩).getLsbD i := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  rw [hof]
  simp only [hmsgField, fieldOff, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb']
  have hd : (3 * w + 2) / 3 = w := by omega
  have hm : (3 * w + 2) % 3 = 2 := by omega
  rw [hd, hm]
  by_cases h18 : i < 18
  · simp [h18, show 46 + i < 64 by omega, show 46 + i - 46 = i by omega,
      show 18 + (18 + i) < 64 by omega,
      show 64 * (1 + w) + (18 + (18 + i)) = 64 * (1 + w) + 36 + i by omega]
  · simp [h18, show ¬ (46 + i < 64) by omega]

/-! ### 1c. Halt-failure wrapper (`exec_signHaltFail`, `idx 273..275`) -/

def S_HALT_FAIL : Nat := blkSignHaltFail.res.steps + 1
def C_HALT_FAIL : Nat := blkSignHaltFail.res.cycles + 1

theorem exec_signHaltFail {α : Type} (s : MachineState) (fuel : Nat) (k : Execution → α)
    (hpc : s.pc = pcAt IDX_haltFail)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    k <$> Riscv.execute signImage (fuel + S_HALT_FAIL) s =
      pure (k { exit := .failure, state := blkSignHaltFail.res.toState s,
                cycles := C_HALT_FAIL, compressions := 0 }) := by
  have hblk := (pathRun_sound cfgNA signImage (pcAt 275) s 10 (pcAt IDX_haltFail)
    stGpS11 blkSignHaltFail.res blkSignHaltFail (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_haltFail) hpc hgp hs11] at hblk
  set st1 := blkSignHaltFail.res.toState s
  have hf : fetch signImage st1 = some (.base .ECALL) := fetch_sign (i := 275) rfl rfl
  have ht0 : st1.getReg t0 = 1#64 := rfl
  have ha0 : st1.getReg a0 ≠ 0#64 := by
    have h1 : st1.getReg a0 = 1#64 := rfl
    rw [h1]; decide
  have hfuel : fuel + S_HALT_FAIL = (fuel + 1) + blkSignHaltFail.res.steps := by
    unfold S_HALT_FAIL; omega
  rw [hfuel, map_execute_steps hblk, execute_halt fuel hf ht0, if_neg ha0]
  simp only [map_pure, Execution.charge, Nat.add_zero]
  rfl

/-! ### 2. `exec_cpUnpack` (`idx 84..102` → `pcAt 103`): unpack 9 × 18-bit fields -/

/-- Exact 9 unpacked 18-bit fields stored as 64-bit words at `[0x3380 .. 0x33C8)`. -/
def FieldsAt (xs : List Nat) (s : MachineState) : Prop :=
  xs.length = 9 ∧
  (∀ x ∈ xs, x < 2 ^ 18) ∧
  ∀ p < 9, s.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) = BitVec.ofNat 64 (xs.getD p 0)

/-- The 9 sorted 18-bit fields `cpSorted d` loaded at `[0x3380 .. 0x33C8)`. -/
def SortedFieldsLoaded (d : BitVec 256) (s : MachineState) : Prop :=
  ∀ j : Fin 9, s.getMem (BitVec.ofNat 64 (0x3380 + 8 * j.val)) =
    BitVec.ofNat 64 ((cpSorted d).getD j.val 0)

private theorem fieldsAt_sorted_imp (d : BitVec 256) (s : MachineState)
    (h : FieldsAt (cpSorted d) s) : SortedFieldsLoaded d s :=
  fun j => h.2.2 j.val j.isLt

def S_CP_UNPACK : Nat := blkSignCpUnpackInit.res.steps + 3 * (blkSignCpUnpackWord.res.steps + 1)
def C_CP_UNPACK : Nat := blkSignCpUnpackInit.res.cycles + 3 * (blkSignCpUnpackWord.res.cycles + 1)

private theorem exec_cpUnpackWord_one (d : BitVec 256) (w : Nat) (hw : w < 3) (s : MachineState)
    (hpc : s.pc = pcAt IDX_cpUnpackWord)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (ha3 : s.getReg a3 = BitVec.ofNat 64 (0x2188 + 8 * w))
    (ha4 : s.getReg a4 = BitVec.ofNat 64 (0x3380 + 24 * w))
    (ha5 : s.getReg a5 = BitVec.ofNat 64 (3 - w))
    (hdw : s.getMem (BitVec.ofNat 64 (0x2188 + 8 * w)) = d.extractLsb' (64 * (1 + w)) 64) :
    ∃ st' : MachineState,
      Steps signImage s (blkSignCpUnpackWord.res.steps + 1) (blkSignCpUnpackWord.res.cycles + 1) st' ∧
      st'.pc = (if w < 2 then pcAt IDX_cpUnpackWord else pcAt 103) ∧
      st'.getReg sp = s.getReg sp ∧
      st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      st'.getReg s0 = s.getReg s0 ∧
      st'.getReg s1 = s.getReg s1 ∧
      st'.getReg s2 = s.getReg s2 ∧
      st'.getReg s3 = s.getReg s3 ∧
      st'.getReg a3 = BitVec.ofNat 64 (0x2188 + 8 * (w + 1)) ∧
      st'.getReg a4 = BitVec.ofNat 64 (0x3380 + 24 * (w + 1)) ∧
      st'.getReg a5 = BitVec.ofNat 64 (3 - (w + 1)) ∧
      st'.getMem (BitVec.ofNat 64 (0x3380 + 8 * (3 * w))) =
        BitVec.ofNat 64 (hmsgField d ⟨3 * w, by omega⟩).toNat ∧
      st'.getMem (BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 1))) =
        BitVec.ofNat 64 (hmsgField d ⟨3 * w + 1, by omega⟩).toNat ∧
      st'.getMem (BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 2))) =
        BitVec.ofNat 64 (hmsgField d ⟨3 * w + 2, by omega⟩).toNat ∧
      (∀ a : Word, (a.toNat < 0x3380 + 24 * w ∨ 0x3380 + 24 * (w + 1) ≤ a.toNat) →
        st'.getMem a = s.getMem a) := by
  have hobl : ∀ o ∈ blkSignCpUnpackWord.res.st.obl, o.holds s := by
    intro o ho
    simp only [blkSignCpUnpackWord.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · simp only [Oblig.holds, Addr.eval, E.eval, ha4]
      rw [bv_add_ofNat_eq (0x3380 + 24 * w) 16 (by omega)]
      exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
        (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
    · simp only [Oblig.holds, Addr.eval, E.eval, ha4]
      rw [bv_add_ofNat_eq (0x3380 + 24 * w) 8 (by omega)]
      exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
        (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
    · simp only [Oblig.holds, Addr.eval, E.eval, ha4, BitVec.add_zero]
      exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
        (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
    · simp only [Oblig.holds, Addr.eval, E.eval, ha3, BitVec.add_zero]
      exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
        (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
  have hblk := (pathRun_sound cfgNA signImage (pcAt 102) s 25 (pcAt IDX_cpUnpackWord)
    stGpS11 blkSignCpUnpackWord.res blkSignCpUnpackWord hobl).1
  rw [stGpS11_toState_eq s (pcAt IDX_cpUnpackWord) hpc hgp hs11] at hblk
  set st1 := blkSignCpUnpackWord.res.toState s
  have h1_a3 : st1.getReg a3 = BitVec.ofNat 64 (0x2188 + 8 * (w + 1)) := by
    change s.getReg a3 + 8#64 = _
    rw [ha3, bv_add_ofNat_eq (0x2188 + 8 * w) 8 (by omega)]; congr 1
  have h1_a4 : st1.getReg a4 = BitVec.ofNat 64 (0x3380 + 24 * (w + 1)) := by
    change s.getReg a4 + 0x18#64 = _
    rw [ha4, bv_add_ofNat_eq (0x3380 + 24 * w) 24 (by omega)]; congr 1
  have h1_a5 : st1.getReg a5 = BitVec.ofNat 64 (3 - (w + 1)) := by
    change s.getReg a5 + signExtend12 0xFFF#12 = _
    rw [ha5, show 3 - w = (3 - (w + 1)) + 1 by omega]
    exact bv_ofNat_sub1 (3 - (w + 1))
  have haddr0 : s.getReg a4 + 0#64 = BitVec.ofNat 64 (0x3380 + 8 * (3 * w)) := by
    rw [ha4, BitVec.add_zero]; congr 1; omega
  have haddr1 : s.getReg a4 + 8#64 = BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 1)) := by
    rw [ha4, bv_add_ofNat_eq _ _ (by omega)]; congr 1; omega
  have haddr2 : s.getReg a4 + 16#64 = BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 2)) := by
    rw [ha4, bv_add_ofNat_eq _ _ (by omega)]; congr 1; omega
  have hne02 : BitVec.ofNat 64 (0x3380 + 8 * (3 * w)) ≠ BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 2)) := by
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_lt _ (by omega), bv_ofNat_toNat_lt _ (by omega)] at this; omega
  have hne01 : BitVec.ofNat 64 (0x3380 + 8 * (3 * w)) ≠ BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 1)) := by
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_lt _ (by omega), bv_ofNat_toNat_lt _ (by omega)] at this; omega
  have hne12 : BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 1)) ≠ BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 2)) := by
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_lt _ (by omega), bv_ofNat_toNat_lt _ (by omega)] at this; omega
  have h1_m0 : st1.getMem (BitVec.ofNat 64 (0x3380 + 8 * (3 * w))) =
      BitVec.ofNat 64 (hmsgField d ⟨3 * w, by omega⟩).toNat := by
    simp only [st1, Result.toState_getMem, blkSignCpUnpackWord.res, memEval, Addr.eval, E.eval, BinOp.eval,
      haddr0, haddr1, haddr2, if_neg hne02, if_neg hne01, ite_true, ha3, hdw]
    exact word_field0_eq d w hw
  have h1_m1 : st1.getMem (BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 1))) =
      BitVec.ofNat 64 (hmsgField d ⟨3 * w + 1, by omega⟩).toNat := by
    simp only [st1, Result.toState_getMem, blkSignCpUnpackWord.res, memEval, Addr.eval, E.eval, BinOp.eval,
      haddr1, haddr2, if_neg hne12, ite_true, ha3, hdw]
    exact word_field1_eq d w hw
  have h1_m2 : st1.getMem (BitVec.ofNat 64 (0x3380 + 8 * (3 * w + 2))) =
      BitVec.ofNat 64 (hmsgField d ⟨3 * w + 2, by omega⟩).toNat := by
    simp only [st1, Result.toState_getMem, blkSignCpUnpackWord.res, memEval, Addr.eval, E.eval, BinOp.eval,
      haddr2, ite_true, ha3, hdw]
    exact word_field2_eq d w hw
  have h1_fr : ∀ a : Word, (a.toNat < 0x3380 + 24 * w ∨ 0x3380 + 24 * (w + 1) ≤ a.toNat) →
      st1.getMem a = s.getMem a := fun a ha =>
    toState_getMem_frame (by
      simp only [blkSignCpUnpackWord.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl)
      · simp only [Addr.eval, E.eval, haddr2]; intro heq; subst heq
        rw [bv_ofNat_toNat_lt _ (by omega)] at ha; omega
      · simp only [Addr.eval, E.eval, haddr1]; intro heq; subst heq
        rw [bv_ofNat_toNat_lt _ (by omega)] at ha; omega
      · simp only [Addr.eval, E.eval, haddr0]; intro heq; subst heq
        rw [bv_ofNat_toNat_lt _ (by omega)] at ha; omega)
  have hf_bne : fetch signImage st1 = some (.base (.BNE a5 zero 0x1FC4#13)) := fetch_sign (i := 102) rfl rfl
  by_cases hw2 : w < 2
  · have hne0 : st1.getReg a5 ≠ st1.getReg zero := by
      rw [h1_a5, getReg_zero]; intro h
      have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_lt _ (by omega)] at this; simp at this; omega
    have hbr : Steps signImage st1 1 1 (st1.setPC (pcAt IDX_cpUnpackWord)) :=
      (step_bne_taken hf_bne hne0).of_state_eq
        (by change st1.setPC (pcAt 102 + signExtend13 0x1FC4#13) = _
            rw [show pcAt 102 + signExtend13 0x1FC4#13 = pcAt IDX_cpUnpackWord by decide])
    refine ⟨st1.setPC (pcAt IDX_cpUnpackWord), hblk.trans hbr, by simp [hw2],
      getReg_setPC .., (getReg_setPC ..).trans rfl, (getReg_setPC ..).trans rfl,
      getReg_setPC .., getReg_setPC .., getReg_setPC .., getReg_setPC ..,
      (getReg_setPC ..).trans h1_a3, (getReg_setPC ..).trans h1_a4, (getReg_setPC ..).trans h1_a5,
      (getMem_setPC ..).trans h1_m0, (getMem_setPC ..).trans h1_m1, (getMem_setPC ..).trans h1_m2,
      fun a ha => (getMem_setPC ..).trans (h1_fr a ha)⟩
  · have hw_eq : w = 2 := by omega
    have heq0 : st1.getReg a5 = st1.getReg zero := by
      rw [h1_a5, hw_eq, getReg_zero]
    have hbr : Steps signImage st1 1 1 (st1.setPC (pcAt 103)) :=
      (step_bne_not_taken hf_bne heq0).of_state_eq (by change st1.setPC (pcAt 102 + 4#64) = _; rfl)
    refine ⟨st1.setPC (pcAt 103), hblk.trans hbr, by simp [hw2],
      getReg_setPC .., (getReg_setPC ..).trans rfl, (getReg_setPC ..).trans rfl,
      getReg_setPC .., getReg_setPC .., getReg_setPC .., getReg_setPC ..,
      (getReg_setPC ..).trans h1_a3, (getReg_setPC ..).trans h1_a4, (getReg_setPC ..).trans h1_a5,
      (getMem_setPC ..).trans h1_m0, (getMem_setPC ..).trans h1_m1, (getMem_setPC ..).trans h1_m2,
      fun a ha => (getMem_setPC ..).trans (h1_fr a ha)⟩

private theorem exec_cpUnpack (d : BitVec 256) (s : MachineState)
    (hpc : s.pc = pcAt 84)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hd1 : s.getMem 0x2188#64 = d.extractLsb' 64 64)
    (hd2 : s.getMem 0x2190#64 = d.extractLsb' 128 64)
    (hd3 : s.getMem 0x2198#64 = d.extractLsb' 192 64) :
    ∃ st' : MachineState,
      Steps signImage s S_CP_UNPACK C_CP_UNPACK st' ∧
      st'.pc = pcAt 103 ∧
      st'.getReg sp = s.getReg sp ∧
      st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      st'.getReg s0 = s.getReg s0 ∧
      st'.getReg s1 = s.getReg s1 ∧
      st'.getReg s2 = s.getReg s2 ∧
      st'.getReg s3 = s.getReg s3 ∧
      FieldsAt (List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat)) st' ∧
      (∀ a : Word, (a.toNat < 0x3380 ∨ 0x33C8 ≤ a.toNat) → st'.getMem a = s.getMem a) := by
  have hblkI := (pathRun_sound cfgNA signImage (pcAt IDX_cpUnpackWord) s 10 (pcAt 84)
    stGpS11 blkSignCpUnpackInit.res blkSignCpUnpackInit (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt 84) hpc hgp hs11] at hblkI
  set st0 := blkSignCpUnpackInit.res.toState s
  have h0_mem : ∀ a : Word, st0.getMem a = s.getMem a := fun _ => rfl
  obtain ⟨st1, hs1, h1_pc, h1_sp, h1_gp, h1_s11, h1_s0, h1_s1, h1_s2, h1_s3,
    h1_a3, h1_a4, h1_a5, h1_f0, h1_f1, h1_f2, h1_fr⟩ :=
    exec_cpUnpackWord_one d 0 (by omega) st0 rfl rfl rfl rfl rfl rfl hd1
  obtain ⟨st2, hs2, h2_pc, h2_sp, h2_gp, h2_s11, h2_s0, h2_s1, h2_s2, h2_s3,
    h2_a3, h2_a4, h2_a5, h2_f3, h2_f4, h2_f5, h2_fr⟩ :=
    exec_cpUnpackWord_one d 1 (by omega) st1 (by simpa using h1_pc) h1_gp h1_s11 h1_a3 h1_a4 h1_a5
      ((h1_fr _ (Or.inl (by decide))).trans hd2)
  obtain ⟨st3, hs3, h3_pc, h3_sp, h3_gp, h3_s11, h3_s0, h3_s1, h3_s2, h3_s3,
    _, _, _, h3_f6, h3_f7, h3_f8, h3_fr⟩ :=
    exec_cpUnpackWord_one d 2 (by omega) st2 (by simpa using h2_pc) h2_gp h2_s11 h2_a3 h2_a4 h2_a5
      ((h2_fr _ (Or.inl (by decide))).trans ((h1_fr _ (Or.inl (by decide))).trans hd3))
  have hsteps : Steps signImage s S_CP_UNPACK C_CP_UNPACK st3 := by
    have h := ((hblkI.trans hs1).trans hs2).trans hs3
    have hS : blkSignCpUnpackInit.res.steps + (blkSignCpUnpackWord.res.steps + 1) +
        (blkSignCpUnpackWord.res.steps + 1) + (blkSignCpUnpackWord.res.steps + 1) = S_CP_UNPACK := by
      unfold S_CP_UNPACK; omega
    have hC : blkSignCpUnpackInit.res.cycles + (blkSignCpUnpackWord.res.cycles + 1) +
        (blkSignCpUnpackWord.res.cycles + 1) + (blkSignCpUnpackWord.res.cycles + 1) = C_CP_UNPACK := by
      unfold C_CP_UNPACK; omega
    rwa [hS, hC] at h
  refine ⟨st3, hsteps, by simpa using h3_pc, h3_sp.trans (h2_sp.trans h1_sp), h3_gp, h3_s11,
    h3_s0.trans (h2_s0.trans h1_s0), h3_s1.trans (h2_s1.trans h1_s1),
    h3_s2.trans (h2_s2.trans h1_s2), h3_s3.trans (h2_s3.trans h1_s3), ?_, ?_⟩
  · refine ⟨by simp, ?_, ?_⟩
    · intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact (hmsgField d j).isLt
    · intro p hp
      have hget : (List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat)).getD p 0 =
          (hmsgField d ⟨p, hp⟩).toNat := by
        rw [getD_eq_getElem _ p 0 (by simp; exact hp), List.getElem_ofFn]
      rw [hget]
      interval_cases p
      · exact (h3_fr _ (Or.inl (by decide))).trans ((h2_fr _ (Or.inl (by decide))).trans h1_f0)
      · exact (h3_fr _ (Or.inl (by decide))).trans ((h2_fr _ (Or.inl (by decide))).trans h1_f1)
      · exact (h3_fr _ (Or.inl (by decide))).trans ((h2_fr _ (Or.inl (by decide))).trans h1_f2)
      · exact (h3_fr _ (Or.inl (by decide))).trans h2_f3
      · exact (h3_fr _ (Or.inl (by decide))).trans h2_f4
      · exact (h3_fr _ (Or.inl (by decide))).trans h2_f5
      · exact h3_f6
      · exact h3_f7
      · exact h3_f8
  · intro a ha
    have hfr3 : st3.getMem a = st2.getMem a := h3_fr a (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    have hfr2 : st2.getMem a = st1.getMem a := h2_fr a (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    have hfr1 : st1.getMem a = st0.getMem a := h1_fr a (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    exact hfr3.trans (hfr2.trans (hfr1.trans (h0_mem a)))

/-! ### 3. `exec_cpSort` (`idx 103..117` → `pcAt IDX_sortDone`): 9-element insertion sort -/

private theorem pairwise_insert_at {pref : List Nat} {j key : Nat}
    (hpref : pref.Pairwise (· ≤ ·))
    (hj : j ≤ pref.length)
    (hlo : ∀ k < j, pref.getD k 0 ≤ key)
    (hhi : ∀ k, j ≤ k → k < pref.length → key < pref.getD k 0) :
    (pref.take j ++ [key] ++ pref.drop j).Pairwise (· ≤ ·) := by
  have h1 : (pref.take j).Pairwise (· ≤ ·) := hpref.take
  have h2 : (pref.drop j).Pairwise (· ≤ ·) := hpref.drop
  have htake_le : ∀ x ∈ pref.take j, x ≤ key := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hk_j : k < j := by rw [List.length_take] at hk; omega
    have hk_p : k < pref.length := by omega
    have hget : (pref.take j)[k] = pref.getD k 0 := by
      rw [List.getElem_take, getD_eq_getElem _ _ _ hk_p]
    rw [hget]
    exact hlo k hk_j
  have hdrop_gt : ∀ y ∈ pref.drop j, key ≤ y := by
    intro y hy
    rw [List.mem_iff_getElem] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    have hjk : j + k < pref.length := by rw [List.length_drop] at hk; omega
    have hget : (pref.drop j)[k] = pref.getD (j + k) 0 := by
      rw [List.getElem_drop, getD_eq_getElem _ _ _ hjk]
    rw [hget]
    exact Nat.le_of_lt (hhi (j + k) (by omega) hjk)
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨h1, ?_, ?_⟩
  · rw [List.singleton_append, List.pairwise_cons]
    exact ⟨hdrop_gt, h2⟩
  · intro x hx y hy
    rw [List.singleton_append] at hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact htake_le x hx
    · exact le_trans (htake_le x hx) (hdrop_gt y hy')

private theorem perm_insert_at (pref suf : List Nat) (j key : Nat) :
    (pref.take j ++ [key] ++ pref.drop j ++ suf).Perm (pref ++ [key] ++ suf) := by
  have h1 : (pref.take j ++ [key] ++ pref.drop j).Perm (pref ++ [key]) := by
    have hsplit : pref = pref.take j ++ pref.drop j := (List.take_append_drop j pref).symm
    conv_rhs => rw [hsplit]
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  exact List.Perm.append_right suf h1

private def S_SORT_INNER_STEP : Nat :=
  1 + blkSignSortInnerLoad.res.steps + 1 + blkSignSortInnerShift.res.steps
private def C_SORT_INNER_STEP : Nat :=
  1 + blkSignSortInnerLoad.res.cycles + 1 + blkSignSortInnerShift.res.cycles
private def S_SORT_PLACE_STEP : Nat :=
  1 + blkSignSortInnerLoad.res.steps + 1 + blkSignSortPlace.res.steps
private def C_SORT_PLACE_STEP : Nat :=
  1 + blkSignSortInnerLoad.res.cycles + 1 + blkSignSortPlace.res.cycles

private def S_SORT_OUTER_BASE : Nat :=
  1 + blkSignSortOuterBody.res.steps + S_SORT_PLACE_STEP
private def C_SORT_OUTER_BASE : Nat :=
  1 + blkSignSortOuterBody.res.cycles + C_SORT_PLACE_STEP

private def triTail (rem : Nat) : Nat := rem * (17 - rem) / 2

def S_CP_SORT_MAX : Nat := blkSignSortInit.res.steps + 8 * S_SORT_OUTER_BASE + 36 * S_SORT_INNER_STEP + 1
def C_CP_SORT_MAX : Nat := blkSignSortInit.res.cycles + 8 * C_SORT_OUTER_BASE + 36 * C_SORT_INNER_STEP + 1

private theorem exec_sortPlace (pref suf : List Nat) (i j key : Nat) (s : MachineState)
    (hi : i < 9) (hj : j ≤ i) (hlen_p : pref.length = i) (hlen_s : suf.length = 8 - i)
    (hpref : pref.Pairwise (· ≤ ·))
    (hpb : ∀ x ∈ pref, x < 2 ^ 18) (hkb : key < 2 ^ 18) (hsb : ∀ x ∈ suf, x < 2 ^ 18)
    (hlo : ∀ k < j, pref.getD k 0 ≤ key)
    (hhi : ∀ k, j ≤ k → k < i → key < pref.getD k 0)
    (hpc : s.pc = pcAt IDX_sortPlace)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (ha3 : s.getReg a3 = 0x3380#64)
    (ht6 : s.getReg t6 = 0x33C8#64)
    (ht0 : s.getReg t0 = BitVec.ofNat 64 (0x3380 + 8 * i))
    (ht2 : s.getReg t2 = BitVec.ofNat 64 key)
    (ht3 : s.getReg t3 = BitVec.ofNat 64 (0x3378 + 8 * j))
    (hmem_lo : ∀ p < j, s.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) = BitVec.ofNat 64 (pref.getD p 0))
    (hmem_hi : ∀ p, j < p → p ≤ i →
      s.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) = BitVec.ofNat 64 (pref.getD (p - 1) 0))
    (hmem_suf : ∀ p, i < p → p < 9 →
      s.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) = BitVec.ofNat 64 (suf.getD (p - i - 1) 0)) :
    let xs' := pref.take j ++ [key] ++ pref.drop j ++ suf
    ∃ st' : MachineState,
      Steps signImage s blkSignSortPlace.res.steps blkSignSortPlace.res.cycles st' ∧
      st'.pc = pcAt IDX_sortOuter ∧
      st'.getReg sp = s.getReg sp ∧
      st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      st'.getReg s0 = s.getReg s0 ∧
      st'.getReg s1 = s.getReg s1 ∧
      st'.getReg s2 = s.getReg s2 ∧
      st'.getReg s3 = s.getReg s3 ∧
      st'.getReg a3 = 0x3380#64 ∧
      st'.getReg t6 = 0x33C8#64 ∧
      st'.getReg t0 = BitVec.ofNat 64 (0x3380 + 8 * (i + 1)) ∧
      (xs'.take (i + 1)).Pairwise (· ≤ ·) ∧
      xs'.Perm (pref ++ [key] ++ suf) ∧
      FieldsAt xs' st' ∧
      (∀ a : Word, (a.toNat < 0x3380 ∨ 0x33C8 ≤ a.toNat) → st'.getMem a = s.getMem a) := by
  dsimp only
  set xs' := pref.take j ++ [key] ++ pref.drop j ++ suf
  have haddr_w : s.getReg t3 + 8#64 = BitVec.ofNat 64 (0x3380 + 8 * j) := by
    rw [ht3, bv_add_ofNat_eq _ _ (by omega)]; congr 1; omega
  have hobl : ∀ o ∈ blkSignSortPlace.res.st.obl, o.holds s := by
    intro o ho
    simp only [blkSignSortPlace.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl
    simp only [Oblig.holds, Addr.eval, E.eval, haddr_w]
    exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
      (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
  have hblk := (pathRun_sound cfgNA signImage (pcAt IDX_sortOuter) s 10 (pcAt IDX_sortPlace)
    stGpS11 blkSignSortPlace.res blkSignSortPlace hobl).1
  rw [stGpS11_toState_eq s (pcAt IDX_sortPlace) hpc hgp hs11] at hblk
  set st' := blkSignSortPlace.res.toState s
  have ht0' : st'.getReg t0 = BitVec.ofNat 64 (0x3380 + 8 * (i + 1)) := by
    change s.getReg t0 + 8#64 = _
    rw [ht0, bv_add_ofNat_eq (0x3380 + 8 * i) 8 (by omega)]; congr 1
  have hlen_ins : (pref.take j ++ [key] ++ pref.drop j).length = i + 1 := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton, hlen_p]
    omega
  have hlen_xs' : xs'.length = 9 := by
    simp only [xs', List.length_append, hlen_ins, hlen_s]; omega
  have htake_eq : xs'.take (i + 1) = pref.take j ++ [key] ++ pref.drop j := by
    dsimp only [xs']
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hpw' : (xs'.take (i + 1)).Pairwise (· ≤ ·) := by
    rw [htake_eq]
    exact pairwise_insert_at hpref (by omega) hlo (by simpa [hlen_p] using hhi)
  have hperm' : xs'.Perm (pref ++ [key] ++ suf) := perm_insert_at pref suf j key
  have hbound' : ∀ x ∈ xs', x < 2 ^ 18 := by
    intro x hx
    have hx' := hperm'.subset hx
    simp only [List.mem_append, List.mem_singleton] at hx'
    rcases hx' with (h1 | rfl) | h2
    · exact hpb x h1
    · exact hkb
    · exact hsb x h2
  have hm_eq : ∀ p < 9, st'.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) = BitVec.ofNat 64 (xs'.getD p 0) := by
    intro p hp
    have hget : xs'.getD p 0 =
        if p < j then pref.getD p 0
        else if p = j then key
        else if p ≤ i then pref.getD (p - 1) 0
        else suf.getD (p - i - 1) 0 := by
      have hp_lt : p < xs'.length := by omega
      rw [getD_eq_getElem _ _ _ hp_lt]
      dsimp only [xs']
      by_cases hpi : p < i + 1
      · rw [List.getElem_append_left (by omega)]
        by_cases hpj : p < j
        · rw [if_pos hpj, List.getElem_append_left (by simp [List.length_take, hlen_p]; omega),
            List.getElem_append_left (by simp [List.length_take, hlen_p]; omega),
            List.getElem_take, getD_eq_getElem _ _ _ (by omega)]
        · rw [if_neg hpj]
          by_cases hpeq : p = j
          · subst hpeq
            rw [if_pos rfl, List.getElem_append_left (by simp [List.length_take, hlen_p]; omega),
              List.getElem_append_right (by simp [List.length_take, hlen_p])]
            simp [List.length_take, hlen_p, show min p i = p by omega]
          · rw [if_neg hpeq, if_pos (by omega),
              List.getElem_append_right (by simp [List.length_take, hlen_p]; omega),
              List.getElem_drop, getD_eq_getElem _ _ _ (by omega)]
            congr 1
            simp [List.length_take, hlen_p, show min j i = j by omega]; omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          List.getElem_append_right (by omega), getD_eq_getElem _ _ _ (by omega)]
        congr 1; omega
    rw [hget]
    by_cases hpeq : p = j
    · subst hpeq
      simp only [lt_irrefl, ite_false, ite_true]
      simp only [st', Result.toState_getMem, blkSignSortPlace.res, memEval, Addr.eval, E.eval, haddr_w,
        ite_true, ht2]
    · have hne : BitVec.ofNat 64 (0x3380 + 8 * p) ≠ BitVec.ofNat 64 (0x3380 + 8 * j) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_lt _ (by omega), bv_ofNat_toNat_lt _ (by omega)] at this; omega
      have hst_p : st'.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) = s.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) := by
        simp only [st', Result.toState_getMem, blkSignSortPlace.res, memEval, Addr.eval, E.eval, haddr_w,
          if_neg hne]
      rw [hst_p]
      by_cases hpj : p < j
      · rw [if_pos hpj]; exact hmem_lo p hpj
      · rw [if_neg hpj, if_neg hpeq]
        by_cases hpi : p ≤ i
        · rw [if_pos hpi]; exact hmem_hi p (by omega) hpi
        · rw [if_neg hpi]; exact hmem_suf p (by omega) hp
  refine ⟨st', hblk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha3, ht6, ht0',
    hpw', hperm', ⟨hlen_xs', hbound', hm_eq⟩, ?_⟩
  intro a ha
  exact toState_getMem_frame (by
    simp only [blkSignSortPlace.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl; simp only [Addr.eval, E.eval, haddr_w]; intro heq; subst heq
    rw [bv_ofNat_toNat_lt _ (by omega)] at ha; omega)

private theorem exec_sortInner (pref suf : List Nat) (i key : Nat)
    (hi : i < 9) (hlen_p : pref.length = i) (hlen_s : suf.length = 8 - i)
    (hpref : pref.Pairwise (· ≤ ·))
    (hpb : ∀ x ∈ pref, x < 2 ^ 18) (hkb : key < 2 ^ 18) (hsb : ∀ x ∈ suf, x < 2 ^ 18) :
    ∀ (j : Nat) (s : MachineState),
      j ≤ i →
      (∀ k, j ≤ k → k < i → key < pref.getD k 0) →
      s.pc = pcAt IDX_sortInner →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg a3 = 0x3380#64 →
      s.getReg t6 = 0x33C8#64 →
      s.getReg t0 = BitVec.ofNat 64 (0x3380 + 8 * i) →
      s.getReg t2 = BitVec.ofNat 64 key →
      s.getReg t3 = BitVec.ofNat 64 (0x3378 + 8 * j) →
      (∀ p < j, s.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) = BitVec.ofNat 64 (pref.getD p 0)) →
      (∀ p, j < p → p ≤ i →
        s.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) = BitVec.ofNat 64 (pref.getD (p - 1) 0)) →
      (∀ p, i < p → p < 9 →
        s.getMem (BitVec.ofNat 64 (0x3380 + 8 * p)) = BitVec.ofNat 64 (suf.getD (p - i - 1) 0)) →
      ∃ (xs' : List Nat) (steps cyc : Nat) (st' : MachineState),
        Steps signImage s steps cyc st' ∧
        steps ≤ j * S_SORT_INNER_STEP + S_SORT_PLACE_STEP ∧
        cyc ≤ j * C_SORT_INNER_STEP + C_SORT_PLACE_STEP ∧
        st'.pc = pcAt IDX_sortOuter ∧
        st'.getReg sp = s.getReg sp ∧
        st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
        st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
        st'.getReg s0 = s.getReg s0 ∧
        st'.getReg s1 = s.getReg s1 ∧
        st'.getReg s2 = s.getReg s2 ∧
        st'.getReg s3 = s.getReg s3 ∧
        st'.getReg a3 = 0x3380#64 ∧
        st'.getReg t6 = 0x33C8#64 ∧
        st'.getReg t0 = BitVec.ofNat 64 (0x3380 + 8 * (i + 1)) ∧
        (xs'.take (i + 1)).Pairwise (· ≤ ·) ∧
        xs'.Perm (pref ++ [key] ++ suf) ∧
        FieldsAt xs' st' ∧
        (∀ a : Word, (a.toNat < 0x3380 ∨ 0x33C8 ≤ a.toNat) → st'.getMem a = s.getMem a) := by
  intro j
  induction j with
  | zero =>
    intro s hj hhi hpc hgp hs11 ha3 ht6 ht0 ht2 ht3 hlo hhi_m hsuf
    have hf_bltu : fetch signImage s = some (.base (.BLTU t3 a3 0x18#13)) :=
      fetch_sign (i := IDX_sortInner) hpc rfl
    have hult : BitVec.ult (s.getReg t3) (s.getReg a3) = true := by
      rw [ht3, ha3]; decide
    have hbr : Steps signImage s 1 1 (s.setPC (pcAt IDX_sortPlace)) :=
      (step_bltu_taken hf_bltu hult).of_state_eq
        (by rw [hpc, show pcAt IDX_sortInner + signExtend13 0x18#13 = pcAt IDX_sortPlace by decide])
    obtain ⟨st', hpl, hpc', hsp', hgp', hs11', hs0', hs1', hs2', hs3', ha3', ht6', ht0',
      hpw', hperm', hfa', hfr'⟩ :=
      exec_sortPlace pref suf i 0 key (s.setPC (pcAt IDX_sortPlace))
        hi hj hlen_p hlen_s hpref hpb hkb hsb (fun _ hk => by omega) hhi
        rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)
        ((getReg_setPC ..).trans ha3) ((getReg_setPC ..).trans ht6)
        ((getReg_setPC ..).trans ht0) ((getReg_setPC ..).trans ht2) ((getReg_setPC ..).trans ht3)
        (fun p hp => (getMem_setPC ..).trans (hlo p hp))
        (fun p h1 h2 => (getMem_setPC ..).trans (hhi_m p h1 h2))
        (fun p h1 h2 => (getMem_setPC ..).trans (hsuf p h1 h2))
    refine ⟨_, _, _, st', hbr.trans hpl,
      by unfold S_SORT_PLACE_STEP; omega, by unfold C_SORT_PLACE_STEP; omega,
      hpc', hsp'.trans (getReg_setPC ..), hgp', hs11',
      hs0'.trans (getReg_setPC ..), hs1'.trans (getReg_setPC ..),
      hs2'.trans (getReg_setPC ..), hs3'.trans (getReg_setPC ..),
      ha3', ht6', ht0', hpw', hperm', hfa',
      fun a ha => (hfr' a ha).trans (getMem_setPC ..)⟩
  | succ j ih =>
    intro s hj hhi hpc hgp hs11 ha3 ht6 ht0 ht2 ht3 hlo hhi_m hsuf
    have hj_lt : j < i := by omega
    have ht3_eq : s.getReg t3 = BitVec.ofNat 64 (0x3380 + 8 * j) := by
      rw [ht3]; congr 1; omega
    have hf_bltu : fetch signImage s = some (.base (.BLTU t3 a3 0x18#13)) :=
      fetch_sign (i := IDX_sortInner) hpc rfl
    have hult : BitVec.ult (s.getReg t3) (s.getReg a3) = false := by
      rw [ht3_eq, ha3, BitVec.ult_eq_decide, decide_eq_false_iff_not]
      rw [bv_ofNat_toNat_lt _ (by omega), show (0x3380#64 : Word).toNat = 0x3380 by decide]; omega
    have hbr1 : Steps signImage s 1 1 (s.setPC (pcAt 110)) :=
      (step_bltu_not_taken hf_bltu hult).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 110)
    have h1_t3 : st1.getReg t3 = BitVec.ofNat 64 (0x3380 + 8 * j) := (getReg_setPC ..).trans ht3_eq
    have hoblL : ∀ o ∈ blkSignSortInnerLoad.res.st.obl, o.holds st1 := by
      intro o ho
      simp only [blkSignSortInnerLoad.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl
      simp only [Oblig.holds, Addr.eval, E.eval, h1_t3, BitVec.add_zero]
      exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
        (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
    have hblkL := (pathRun_sound cfgNA signImage (pcAt 111) st1 10 (pcAt 110)
      stGpS11 blkSignSortInnerLoad.res blkSignSortInnerLoad hoblL).1
    rw [stGpS11_toState_eq st1 (pcAt 110) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblkL
    set st2 := blkSignSortInnerLoad.res.toState st1
    have h2_mem : ∀ a : Word, st2.getMem a = s.getMem a := by
      intro a; change st1.getMem a = _; exact getMem_setPC ..
    have h2_reg : ∀ r, (r = sp ∨ r = s0 ∨ r = s1 ∨ r = s2 ∨ r = s3 ∨
        r = a3 ∨ r = t6 ∨ r = t0 ∨ r = t2 ∨ r = t3) → st2.getReg r = s.getReg r := by
      intro r hr
      have h1 : st2.getReg r = st1.getReg r := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact h1.trans (getReg_setPC ..)
    have h2_t2 : st2.getReg t2 = BitVec.ofNat 64 key := (h2_reg t2 (by simp)).trans ht2
    have h2_t3 : st2.getReg t3 = BitVec.ofNat 64 (0x3378 + 8 * (j + 1)) := (h2_reg t3 (by simp)).trans ht3
    have h2_t3' : st2.getReg t3 = BitVec.ofNat 64 (0x3380 + 8 * j) := h1_t3
    have h2_t5 : st2.getReg t5 = BitVec.ofNat 64 (pref.getD j 0) := by
      change st1.getMem (st1.getReg t3) = _
      rw [h1_t3, getMem_setPC]
      exact hlo j (by omega)
    have hpj_lt : pref.getD j 0 < 2 ^ 18 := by
      rw [getD_eq_getElem _ _ _ (by omega)]
      exact hpb _ (List.getElem_mem _)
    have hf_bgeu : fetch signImage st2 = some (.base (.BGEU t2 t5 0x10#13)) := fetch_sign (i := 111) rfl rfl
    have hult2 : BitVec.ult (st2.getReg t2) (st2.getReg t5) = decide (key < pref.getD j 0) := by
      rw [h2_t2, h2_t5, BitVec.ult_eq_decide, bv_ofNat_toNat_lt _ (by omega), bv_ofNat_toNat_lt _ (by omega)]
    by_cases hcmp : key < pref.getD j 0
    · -- Shift right & recurse to j
      have hbr2 : Steps signImage st2 1 1 (st2.setPC (pcAt 112)) :=
        (step_bgeu_not_taken hf_bgeu (hult2.trans (decide_eq_true hcmp))).of_state_eq
          (by change st2.setPC (pcAt 111 + 4#64) = _; rfl)
      set st3 := st2.setPC (pcAt 112)
      have h3_t3 : st3.getReg t3 = BitVec.ofNat 64 (0x3380 + 8 * j) := (getReg_setPC ..).trans h2_t3'
      have h3_t5 : st3.getReg t5 = BitVec.ofNat 64 (pref.getD j 0) := (getReg_setPC ..).trans h2_t5
      have haddr_sh : st3.getReg t3 + 8#64 = BitVec.ofNat 64 (0x3380 + 8 * (j + 1)) := by
        rw [h3_t3, bv_add_ofNat_eq (0x3380 + 8 * j) 8 (by omega)]; congr 1
      have hoblS : ∀ o ∈ blkSignSortInnerShift.res.st.obl, o.holds st3 := by
        intro o ho
        simp only [blkSignSortInnerShift.res, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl
        simp only [Oblig.holds, Addr.eval, E.eval, haddr_sh]
        exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
          (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
      have hblkS := (pathRun_sound cfgNA signImage (pcAt IDX_sortInner) st3 10 (pcAt 112)
        stGpS11 blkSignSortInnerShift.res blkSignSortInnerShift hoblS).1
      rw [stGpS11_toState_eq st3 (pcAt 112) rfl (getReg_setPC ..) (getReg_setPC ..)] at hblkS
      set st4 := blkSignSortInnerShift.res.toState st3
      have h4_reg : ∀ r, (r = sp ∨ r = s0 ∨ r = s1 ∨ r = s2 ∨ r = s3 ∨
          r = a3 ∨ r = t6 ∨ r = t0 ∨ r = t2) → st4.getReg r = s.getReg r := by
        intro r hr
        have h1 : st4.getReg r = st3.getReg r := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hr2 : r = sp ∨ r = s0 ∨ r = s1 ∨ r = s2 ∨ r = s3 ∨
            r = a3 ∨ r = t6 ∨ r = t0 ∨ r = t2 ∨ r = t3 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        exact h1.trans ((getReg_setPC ..).trans (h2_reg r hr2))
      have h4_t3 : st4.getReg t3 = BitVec.ofNat 64 (0x3378 + 8 * j) := by
        change st3.getReg t3 + signExtend12 0xFF8#12 = _
        rw [h3_t3, show 0x3380 + 8 * j = (0x3378 + 8 * j) + 8 by omega]
        exact bv_ofNat_sub8 (0x3378 + 8 * j)
      have h4_fr : ∀ a : Word, a ≠ BitVec.ofNat 64 (0x3380 + 8 * (j + 1)) → st4.getMem a = s.getMem a := fun a hne => by
        have h := toState_getMem_frame (r := blkSignSortInnerShift.res) (s := st3) (a := a) (by
          simp only [blkSignSortInnerShift.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro p rfl; simp only [Addr.eval, E.eval, haddr_sh]; exact hne)
        exact h.trans ((getMem_setPC ..).trans (h2_mem a))
      have h4_wr : st4.getMem (BitVec.ofNat 64 (0x3380 + 8 * (j + 1))) = BitVec.ofNat 64 (pref.getD j 0) := by
        simp only [st4, Result.toState_getMem, blkSignSortInnerShift.res, memEval, Addr.eval, E.eval,
          haddr_sh, ite_true, h3_t5]
      have hhi' : ∀ k, j ≤ k → k < i → key < pref.getD k 0 := by
        intro k hjk hki
        by_cases hkj : k = j
        · subst hkj; exact hcmp
        · exact hhi k (by omega) hki
      obtain ⟨xs', steps', cyc', st', hih, hst_le, hcy_le, hpc', hsp', hgp', hs11',
        hs0', hs1', hs2', hs3', ha3', ht6', ht0', hpw', hperm', hfa', hfr'⟩ :=
        ih st4 (by omega) hhi' rfl rfl rfl
          ((h4_reg a3 (by simp)).trans ha3)
          ((h4_reg t6 (by simp)).trans ht6)
          ((h4_reg t0 (by simp)).trans ht0)
          ((h4_reg t2 (by simp)).trans ht2) h4_t3
          (fun p hp => (h4_fr _ (by
            intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_lt _ (by omega), bv_ofNat_toNat_lt _ (by omega)] at this; omega)).trans (hlo p (by omega)))
          (fun p h1 h2 => by
            by_cases hpj : p = j + 1
            · subst hpj; simpa using h4_wr
            · exact (h4_fr _ (by
                intro h; have := congrArg BitVec.toNat h
                rw [bv_ofNat_toNat_lt _ (by omega), bv_ofNat_toNat_lt _ (by omega)] at this; omega)).trans (hhi_m p (by omega) h2))
          (fun p h1 h2 => (h4_fr _ (by
            intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_lt _ (by omega), bv_ofNat_toNat_lt _ (by omega)] at this; omega)).trans (hsuf p h1 h2))
      refine ⟨xs', _, _, st', (((hbr1.trans hblkL).trans hbr2).trans hblkS).trans hih,
        by simp only [S_SORT_INNER_STEP, Nat.add_mul, Nat.one_mul] at hst_le ⊢; omega,
        by simp only [C_SORT_INNER_STEP, Nat.add_mul, Nat.one_mul] at hcy_le ⊢; omega,
        hpc', hsp'.trans (h4_reg sp (by simp)), hgp', hs11',
        hs0'.trans (h4_reg s0 (by simp)),
        hs1'.trans (h4_reg s1 (by simp)),
        hs2'.trans (h4_reg s2 (by simp)),
        hs3'.trans (h4_reg s3 (by simp)),
        ha3', ht6', ht0', hpw', hperm', hfa', ?_⟩
      intro a ha
      refine (hfr' a ha).trans (h4_fr a ?_)
      intro heq; subst heq; rw [bv_ofNat_toNat_lt _ (by omega)] at ha; omega
    · -- Place at j + 1 (`pref.getD j 0 ≤ key`)
      have hle_j : pref.getD j 0 ≤ key := by omega
      have hlo_all : ∀ k < j + 1, pref.getD k 0 ≤ key := by
        intro k hk
        by_cases hkj : k = j
        · subst hkj; exact hle_j
        · have hkj_lt : k < j := by omega
          have hp_kj : pref[k]'(by omega) ≤ pref[j]'(by omega) :=
            List.pairwise_iff_getElem.mp hpref k j (by omega) (by omega) hkj_lt
          rw [getD_eq_getElem _ _ _ (by omega)]
          rw [getD_eq_getElem _ _ _ (by omega)] at hle_j
          exact le_trans hp_kj hle_j
      have hbr2 : Steps signImage st2 1 1 (st2.setPC (pcAt IDX_sortPlace)) :=
        (step_bgeu_taken hf_bgeu (hult2.trans (decide_eq_false hcmp))).of_state_eq
          (by change st2.setPC (pcAt 111 + signExtend13 0x10#13) = _
              rw [show pcAt 111 + signExtend13 0x10#13 = pcAt IDX_sortPlace by decide])
      obtain ⟨st', hpl, hpc', hsp', hgp', hs11', hs0', hs1', hs2', hs3', ha3', ht6', ht0',
        hpw', hperm', hfa', hfr'⟩ :=
        exec_sortPlace pref suf i (j + 1) key (st2.setPC (pcAt IDX_sortPlace))
          hi hj hlen_p hlen_s hpref hpb hkb hsb hlo_all hhi
          rfl (getReg_setPC ..) (getReg_setPC ..)
          ((getReg_setPC ..).trans ((h2_reg a3 (by simp)).trans ha3))
          ((getReg_setPC ..).trans ((h2_reg t6 (by simp)).trans ht6))
          ((getReg_setPC ..).trans ((h2_reg t0 (by simp)).trans ht0))
          ((getReg_setPC ..).trans h2_t2) ((getReg_setPC ..).trans h2_t3)
          (fun p hp => (getMem_setPC ..).trans ((h2_mem _).trans (hlo p hp)))
          (fun p h1 h2 => (getMem_setPC ..).trans ((h2_mem _).trans (hhi_m p h1 h2)))
          (fun p h1 h2 => (getMem_setPC ..).trans ((h2_mem _).trans (hsuf p h1 h2)))
      refine ⟨_, _, _, st', ((hbr1.trans hblkL).trans hbr2).trans hpl,
        by unfold S_SORT_PLACE_STEP; omega, by unfold C_SORT_PLACE_STEP; omega,
        hpc', hsp'.trans ((getReg_setPC ..).trans (h2_reg sp (by simp))), hgp', hs11',
        hs0'.trans ((getReg_setPC ..).trans (h2_reg s0 (by simp))),
        hs1'.trans ((getReg_setPC ..).trans (h2_reg s1 (by simp))),
        hs2'.trans ((getReg_setPC ..).trans (h2_reg s2 (by simp))),
        hs3'.trans ((getReg_setPC ..).trans (h2_reg s3 (by simp))),
        ha3', ht6', ht0', hpw', hperm', hfa',
        fun a ha => (hfr' a ha).trans ((getMem_setPC ..).trans (h2_mem a))⟩

private theorem exec_sortOuter :
    ∀ (rem i : Nat) (xs : List Nat) (s : MachineState),
      i + rem = 9 →
      1 ≤ i →
      (xs.take i).Pairwise (· ≤ ·) →
      FieldsAt xs s →
      s.pc = pcAt IDX_sortOuter →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg a3 = 0x3380#64 →
      s.getReg t6 = 0x33C8#64 →
      s.getReg t0 = BitVec.ofNat 64 (0x3380 + 8 * i) →
      ∃ (xs' : List Nat) (steps cyc : Nat) (st' : MachineState),
        Steps signImage s steps cyc st' ∧
        steps ≤ rem * S_SORT_OUTER_BASE + triTail rem * S_SORT_INNER_STEP + 1 ∧
        cyc ≤ rem * C_SORT_OUTER_BASE + triTail rem * C_SORT_INNER_STEP + 1 ∧
        st'.pc = pcAt IDX_sortDone ∧
        st'.getReg sp = s.getReg sp ∧
        st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
        st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
        st'.getReg s0 = s.getReg s0 ∧
        st'.getReg s1 = s.getReg s1 ∧
        st'.getReg s2 = s.getReg s2 ∧
        st'.getReg s3 = s.getReg s3 ∧
        xs'.Pairwise (· ≤ ·) ∧
        xs'.Perm xs ∧
        FieldsAt xs' st' ∧
        (∀ a : Word, (a.toNat < 0x3380 ∨ 0x33C8 ≤ a.toNat) → st'.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro i xs s hsum _ hpw hfa hpc hgp hs11 _ ht6 ht0
    have hi9 : i = 9 := by omega
    subst hi9
    have hf_beq : fetch signImage s = some (.base (.BEQ t0 t6 0x30#13)) :=
      fetch_sign (i := IDX_sortOuter) hpc rfl
    have heq : s.getReg t0 = s.getReg t6 := by rw [ht0, ht6]
    have hbr : Steps signImage s 1 1 (s.setPC (pcAt IDX_sortDone)) :=
      (step_beq_taken hf_beq heq).of_state_eq
        (by rw [hpc, show pcAt IDX_sortOuter + signExtend13 0x30#13 = pcAt IDX_sortDone by decide])
    have hpw_all : xs.Pairwise (· ≤ ·) := by
      rwa [List.take_of_length_le (by rw [hfa.1])] at hpw
    refine ⟨xs, 1, 1, s.setPC (pcAt IDX_sortDone), hbr, by omega, by omega, rfl,
      getReg_setPC .., (getReg_setPC ..).trans hgp, (getReg_setPC ..).trans hs11,
      getReg_setPC .., getReg_setPC .., getReg_setPC .., getReg_setPC ..,
      hpw_all, List.Perm.refl _, ⟨hfa.1, hfa.2.1, fun p hp => (getMem_setPC ..).trans (hfa.2.2 p hp)⟩,
      fun _ _ => getMem_setPC ..⟩
  | succ rem ih =>
    intro i xs s hsum hi1 hpw hfa hpc hgp hs11 ha3 ht6 ht0
    have hi9 : i < 9 := by omega
    have hf_beq : fetch signImage s = some (.base (.BEQ t0 t6 0x30#13)) :=
      fetch_sign (i := IDX_sortOuter) hpc rfl
    have hne : s.getReg t0 ≠ s.getReg t6 := by
      rw [ht0, ht6]; intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_lt _ (by omega), show (0x33C8#64 : Word).toNat = 0x33C8 by decide] at this; omega
    have hbr : Steps signImage s 1 1 (s.setPC (pcAt 107)) :=
      (step_beq_not_taken hf_beq hne).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 107)
    have h1_t0 : st1.getReg t0 = BitVec.ofNat 64 (0x3380 + 8 * i) := (getReg_setPC ..).trans ht0
    have hoblB : ∀ o ∈ blkSignSortOuterBody.res.st.obl, o.holds st1 := by
      intro o ho
      simp only [blkSignSortOuterBody.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl
      simp only [Oblig.holds, Addr.eval, E.eval, h1_t0, BitVec.add_zero]
      exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
        (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
    have hblkB := (pathRun_sound cfgNA signImage (pcAt IDX_sortInner) st1 10 (pcAt 107)
      stGpS11 blkSignSortOuterBody.res blkSignSortOuterBody hoblB).1
    rw [stGpS11_toState_eq st1 (pcAt 107) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblkB
    set st2 := blkSignSortOuterBody.res.toState st1
    let pref := xs.take i
    let key := xs.getD i 0
    let suf := xs.drop (i + 1)
    have hlen_p : pref.length = i := by simp [pref, List.length_take, hfa.1]; omega
    have hlen_s : suf.length = 8 - i := by simp [suf, List.length_drop, hfa.1]
    have hxs_split : xs = pref ++ [key] ++ suf := by
      have hi_lt : i < xs.length := by rw [hfa.1]; omega
      have h1 : xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
      have h2 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
      rw [h1, h2, List.append_assoc, List.singleton_append]
      simp only [pref, key, suf, getD_eq_getElem _ _ _ hi_lt]
    have hpb : ∀ x ∈ pref, x < 2 ^ 18 := fun x hx => hfa.2.1 x (List.mem_of_mem_take hx)
    have hkb : key < 2 ^ 18 := by
      have hi_lt : i < xs.length := by rw [hfa.1]; omega
      dsimp only [key]; rw [getD_eq_getElem _ _ _ hi_lt]
      exact hfa.2.1 _ (List.getElem_mem hi_lt)
    have hsb : ∀ x ∈ suf, x < 2 ^ 18 := fun x hx => hfa.2.1 x (List.mem_of_mem_drop hx)
    have h2_t2 : st2.getReg t2 = BitVec.ofNat 64 key := by
      change st1.getMem (st1.getReg t0) = _
      rw [h1_t0, getMem_setPC]
      exact hfa.2.2 i hi9
    have h2_t3 : st2.getReg t3 = BitVec.ofNat 64 (0x3378 + 8 * i) := by
      change st1.getReg t0 + signExtend12 0xFF8#12 = _
      rw [h1_t0, show 0x3380 + 8 * i = (0x3378 + 8 * i) + 8 by omega]
      exact bv_ofNat_sub8 (0x3378 + 8 * i)
    have h2_mem : ∀ a : Word, st2.getMem a = s.getMem a := by
      intro a; change st1.getMem a = _; exact getMem_setPC ..
    have h2_reg : ∀ r, (r = sp ∨ r = s0 ∨ r = s1 ∨ r = s2 ∨ r = s3 ∨
        r = a3 ∨ r = t6) → st2.getReg r = s.getReg r := by
      intro r hr
      have h1 : st2.getReg r = st1.getReg r := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact h1.trans (getReg_setPC ..)
    obtain ⟨xs1, sIn, cIn, st3, hIn, hsIn_le, hcIn_le, h3_pc, h3_sp, h3_gp, h3_s11,
      h3_s0, h3_s1, h3_s2, h3_s3, h3_a3, h3_t6, h3_t0, h3_pw, h3_perm, h3_fa, h3_fr⟩ :=
      exec_sortInner pref suf i key hi9 hlen_p hlen_s hpw hpb hkb hsb i st2 (le_refl i)
        (fun _ h1 h2 => by omega) rfl rfl rfl
        ((h2_reg a3 (by simp)).trans ha3) ((h2_reg t6 (by simp)).trans ht6) h1_t0 h2_t2 h2_t3
        (fun p hp => by
          rw [h2_mem, hfa.2.2 p (by omega)]
          congr 1
          rw [getD_eq_getElem _ _ _ (by rw [hfa.1]; omega),
            getD_eq_getElem _ _ _ (by rw [hlen_p]; omega)]
          simp [pref, List.getElem_take])
        (fun _ h1 h2 => by omega)
        (fun p h1 h2 => by
          rw [h2_mem, hfa.2.2 p h2]
          congr 1
          rw [getD_eq_getElem _ _ _ (by rw [hfa.1]; omega),
            getD_eq_getElem _ _ _ (by rw [hlen_s]; omega)]
          simp [suf, List.getElem_drop, show i + 1 + (p - i - 1) = p by omega])
    obtain ⟨xs', sOut, cOut, st', hOut, hsOut_le, hcOut_le, hpc', hsp', hgp', hs11',
      hs0', hs1', hs2', hs3', hpw', hperm', hfa', hfr'⟩ :=
      ih (i + 1) xs1 st3 (by omega) (by omega) h3_pw h3_fa h3_pc h3_gp h3_s11 h3_a3 h3_t6 h3_t0
    have htri : i + triTail rem = triTail (rem + 1) := by
      have hrem_lt : rem < 8 := by omega
      have hi_eq : i = 8 - rem := by omega
      rw [hi_eq]; unfold triTail
      interval_cases rem <;> decide
    refine ⟨xs', _, _, st', ((hbr.trans hblkB).trans hIn).trans hOut, ?_, ?_,
      hpc', hsp'.trans (h3_sp.trans (h2_reg sp (by simp))), hgp', hs11',
      hs0'.trans (h3_s0.trans (h2_reg s0 (by simp))),
      hs1'.trans (h3_s1.trans (h2_reg s1 (by simp))),
      hs2'.trans (h3_s2.trans (h2_reg s2 (by simp))),
      hs3'.trans (h3_s3.trans (h2_reg s3 (by simp))),
      hpw', hperm'.trans (hxs_split ▸ h3_perm), hfa',
      fun a ha => (hfr' a ha).trans ((h3_fr a ha).trans (h2_mem a))⟩
    · have hmul : (i + triTail rem) * S_SORT_INNER_STEP = triTail (rem + 1) * S_SORT_INNER_STEP :=
        congrArg (· * S_SORT_INNER_STEP) htri
      rw [Nat.add_mul] at hmul
      simp only [S_SORT_OUTER_BASE, Nat.add_mul, Nat.one_mul] at hsOut_le ⊢
      omega
    · have hmul : (i + triTail rem) * C_SORT_INNER_STEP = triTail (rem + 1) * C_SORT_INNER_STEP :=
        congrArg (· * C_SORT_INNER_STEP) htri
      rw [Nat.add_mul] at hmul
      simp only [C_SORT_OUTER_BASE, Nat.add_mul, Nat.one_mul] at hcOut_le ⊢
      omega

private theorem exec_cpSort (d : BitVec 256) (s : MachineState)
    (hpc : s.pc = pcAt 103)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hfa : FieldsAt (List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat)) s) :
    ∃ (steps cyc : Nat) (st' : MachineState),
      Steps signImage s steps cyc st' ∧
      steps ≤ S_CP_SORT_MAX ∧
      cyc ≤ C_CP_SORT_MAX ∧
      st'.pc = pcAt IDX_sortDone ∧
      st'.getReg sp = s.getReg sp ∧
      st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      st'.getReg s0 = s.getReg s0 ∧
      st'.getReg s1 = s.getReg s1 ∧
      st'.getReg s2 = s.getReg s2 ∧
      st'.getReg s3 = s.getReg s3 ∧
      FieldsAt (cpSorted d) st' ∧
      (∀ a : Word, (a.toNat < 0x3380 ∨ 0x33C8 ≤ a.toNat) → st'.getMem a = s.getMem a) := by
  have hblkI := (pathRun_sound cfgNA signImage (pcAt IDX_sortOuter) s 10 (pcAt 103)
    stGpS11 blkSignSortInit.res blkSignSortInit (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt 103) hpc hgp hs11] at hblkI
  set st0 := blkSignSortInit.res.toState s
  have h0_pw : ((List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat)).take 1).Pairwise (· ≤ ·) := by
    have hlen : ((List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat)).take 1).length ≤ 1 := by simp
    cases h : (List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat)).take 1 with
    | nil => simp
    | cons x rest =>
      cases rest with
      | nil => simp
      | cons _ _ => rw [h] at hlen; simp at hlen
  obtain ⟨xs', steps', cyc', st', hOut, hst_le, hcy_le, hpc', hsp', hgp', hs11',
    hs0', hs1', hs2', hs3', hpw', hperm', hfa', hfr'⟩ :=
    exec_sortOuter 8 1 (List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat)) st0
      (by omega) (by omega) h0_pw hfa rfl rfl rfl rfl rfl rfl
  have hxs_eq : xs' = cpSorted d := sort_eq_insertionSort hperm' hpw'
  subst hxs_eq
  refine ⟨_, _, st', hblkI.trans hOut,
    by unfold S_CP_SORT_MAX; rw [show triTail 8 = 36 by decide] at hst_le; omega,
    by unfold C_CP_SORT_MAX; rw [show triTail 8 = 36 by decide] at hcy_le; omega,
    hpc', hsp', hgp', hs11', hs0', hs1', hs2', hs3', hfa', hfr'⟩

/-! ### 4. `exec_cpOctCheck` (`idx 118..154`) & `exec_cpAccept_check` (`idx 81..154`) -/

private def bitLen17Rv (a0 : Word) : Word :=
  let s1 := (a0 >>> 16) <<< 4
  let a1 := a0 >>> (s1.toNat % 64)
  let b1 := s1 + 1#64
  let s2 := (if BitVec.ult 0#64 (a1 >>> 8) then 1#64 else 0#64) <<< 3
  let a2 := a1 >>> (s2.toNat % 64)
  let b2 := b1 + s2
  let s3 := (if BitVec.ult 0#64 (a2 >>> 4) then 1#64 else 0#64) <<< 2
  let a3 := a2 >>> (s3.toNat % 64)
  let b3 := b2 + s3
  let s4 := (if BitVec.ult 0#64 (a3 >>> 2) then 1#64 else 0#64) <<< 1
  let a4 := a3 >>> (s4.toNat % 64)
  let b4 := b3 + s4
  b4 + (a4 >>> 1)

private theorem bitLen17Rv_eq_bitLen17 (v : Nat) (hv : v < 2 ^ 17) :
    bitLen17Rv (BitVec.ofNat 64 v) = bitLen17 (BitVec.ofNat 64 v) := by
  have hs1_lt : (((BitVec.ofNat 64 v) >>> 16) <<< 4 : Word).toNat < 64 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_lt v (lt_trans hv (by decide))]
    have hdiv : v / 2 ^ 16 ≤ 1 := by omega
    have hmul : (v / 2 ^ 16) * 2 ^ 4 ≤ 16 := by omega
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : v / 2 ^ 16 * 2 ^ 4 < 2 ^ 64)]
    omega
  have hult_iff : ∀ (w : Word), BitVec.ult 0#64 w = decide (0#64 < w) := fun w => by
    rw [BitVec.ult_eq_decide, decide_eq_decide]
    exact BitVec.lt_def.symm
  unfold bitLen17Rv bitLen17
  dsimp only
  simp only [hult_iff, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt hs1_lt]
  have hs2 : ((if 0#64 < (((BitVec.ofNat 64 v) >>> (((BitVec.ofNat 64 v) >>> 16) <<< 4 : Word).toNat) >>> 8)
      then (1#64 : Word) else 0#64) <<< 3).toNat < 64 := by
    split_ifs <;> decide
  rw [Nat.mod_eq_of_lt hs2]
  have hs3 : ∀ w : Word, ((if 0#64 < w then (1#64 : Word) else 0#64) <<< 2).toNat < 64 := fun w => by
    split_ifs <;> decide
  have hs4 : ∀ w : Word, ((if 0#64 < w then (1#64 : Word) else 0#64) <<< 1).toNat < 64 := fun w => by
    split_ifs <;> decide
  rw [Nat.mod_eq_of_lt (hs3 _), Nat.mod_eq_of_lt (hs4 _)]

private theorem blkSignOctStep_a5_eq (s : MachineState) (v : Nat) (h1 : 1 ≤ v) (h2 : v < 2 ^ 17)
    (hxor : (s.getReg t0 ^^^ s.getReg t1) = BitVec.ofNat 64 v) :
    (blkSignOctStep.res.toState s).getReg a5 = s.getReg a5 + BitVec.ofNat 64 (Nat.log2 v + 1) := by
  have hraw : (blkSignOctStep.res.toState s).getReg a5 =
      s.getReg a5 + bitLen17Rv (s.getReg t0 ^^^ s.getReg t1) := rfl
  rw [hraw, hxor, bitLen17Rv_eq_bitLen17 v h2]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [bitLen17_toNat v h1 h2, bv_ofNat_toNat_lt]
  have hlog : Nat.log2 v < 17 := (Nat.log2_lt (by omega)).mpr h2
  omega

private theorem bv_ushr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n) >>> 1 : Word) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    bv_ofNat_toNat_lt n hn, bv_ofNat_toNat_lt (n / 2) (by omega)]

private theorem bv_xor_ofNat (a b : Nat) (ha : a < 2 ^ 17) (hb : b < 2 ^ 17) :
    (BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b : Word) = BitVec.ofNat 64 (a ^^^ b) := by
  have hxor_lt : a ^^^ b < 2 ^ 17 := Nat.xor_lt_two_pow ha hb
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_lt a (lt_trans ha (by decide)),
    bv_ofNat_toNat_lt b (lt_trans hb (by decide)),
    bv_ofNat_toNat_lt (a ^^^ b) (lt_trans hxor_lt (by decide))]

private theorem nat_xor_pos_of_lt {a b : Nat} (h : a < b) : 1 ≤ a ^^^ b := by
  by_contra h0
  have heq0 : a ^^^ b = 0 := by omega
  have hab : a = b := by
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun n => n.testBit i) heq0
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  omega

private theorem ascStrict_drop_cons {idxs : List Nat} {i : Nat}
    (hi : i + 1 < idxs.length) :
    ascStrict (idxs.drop i) =
      (decide (idxs.getD i 0 < idxs.getD (i + 1) 0) && ascStrict (idxs.drop (i + 1))) := by
  have h1 : idxs.drop i = idxs[i]'(by omega) :: idxs.drop (i + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have h2 : idxs.drop (i + 1) = idxs[i + 1]'hi :: idxs.drop (i + 2) :=
    List.drop_eq_getElem_cons hi
  rw [h1, h2, ascStrict]
  simp only [getD_eq_getElem _ _ _ (by omega : i < idxs.length),
    getD_eq_getElem _ _ _ hi]

private theorem sumAdjBitLen_drop_cons {idxs : List Nat} {i : Nat}
    (hi : i + 1 < idxs.length) :
    sumAdjBitLen (idxs.drop i) =
      (Nat.log2 (idxs.getD i 0 ^^^ idxs.getD (i + 1) 0) + 1) + sumAdjBitLen (idxs.drop (i + 1)) := by
  have h1 : idxs.drop i = idxs[i]'(by omega) :: idxs.drop (i + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have h2 : idxs.drop (i + 1) = idxs[i + 1]'hi :: idxs.drop (i + 2) :=
    List.drop_eq_getElem_cons hi
  rw [h1, h2, sumAdjBitLen]
  simp only [getD_eq_getElem _ _ _ (by omega : i < idxs.length),
    getD_eq_getElem _ _ _ hi]

private def S_OCT_ITER : Nat :=
  1 + blkSignOctLoad.res.steps + 1 + blkSignOctStep.res.steps
private def C_OCT_ITER : Nat :=
  1 + blkSignOctLoad.res.cycles + 1 + blkSignOctStep.res.cycles
private def S_OCT_END : Nat :=
  1 + blkSignOctDone.res.steps + 1
private def C_OCT_END : Nat :=
  1 + blkSignOctDone.res.cycles + 1

def S_CP_OCT_MAX : Nat := blkSignOctInit.res.steps + 8 * S_OCT_ITER + S_OCT_END
def C_CP_OCT_MAX : Nat := blkSignOctInit.res.cycles + 8 * C_OCT_ITER + C_OCT_END

private theorem exec_octCheckLoop (d : BitVec 256) :
    ∀ (rem i acc : Nat) (s : MachineState),
      i + rem = 8 →
      acc ≤ 17 * i →
      FieldsAt (cpSorted d) s →
      s.pc = pcAt IDX_octCheckLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg a3 = BitVec.ofNat 64 (0x3380 + 8 * i) →
      s.getReg a4 = BitVec.ofNat 64 rem →
      s.getReg a5 = BitVec.ofNat 64 acc →
      ∃ (steps cyc : Nat) (st' : MachineState),
        Steps signImage s steps cyc st' ∧
        steps ≤ rem * S_OCT_ITER + S_OCT_END ∧
        cyc ≤ rem * C_OCT_ITER + C_OCT_END ∧
        st'.pc = (if ascStrict ((cpIdxs d).drop i) &&
                     decide (acc + sumAdjBitLen ((cpIdxs d).drop i) < CP_MMAX)
                  then pcAt IDX_cporsOk else pcAt IDX_cpNext) ∧
        st'.getReg sp = s.getReg sp ∧
        st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
        st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
        st'.getReg s0 = s.getReg s0 ∧
        st'.getReg s1 = s.getReg s1 ∧
        st'.getReg s2 = s.getReg s2 ∧
        st'.getReg s3 = s.getReg s3 ∧
        (∀ a : Word, st'.getMem a = s.getMem a) := by
  have hlen_s : (cpSorted d).length = 9 := cpSorted_length d
  have hlen_i : (cpIdxs d).length = 9 := by simp [cpIdxs, hlen_s]
  have hpw_s : (cpSorted d).Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hpw_i : (cpIdxs d).Pairwise (· ≤ ·) := by
    unfold cpIdxs
    exact List.Pairwise.map (· / CP_C) (fun _ _ h => Nat.div_le_div_right h) hpw_s
  intro rem
  induction rem with
  | zero =>
    intro i acc s hsum hacc _ hpc hgp hs11 _ ha4 ha5
    have hi8 : i = 8 := by omega
    subst hi8
    have hdrop1 : (cpIdxs d).drop 8 = [(cpIdxs d)[8]'(by omega)] := by
      have h1 := List.drop_eq_getElem_cons (l := cpIdxs d) (i := 8) (by omega)
      have h2 : (cpIdxs d).drop 9 = [] := List.drop_eq_nil_of_le (by omega)
      rw [h1, h2]
    have hasc_last : ascStrict ((cpIdxs d).drop 8) = true := by rw [hdrop1, ascStrict]
    have hsum_last : sumAdjBitLen ((cpIdxs d).drop 8) = 0 := by rw [hdrop1, sumAdjBitLen]
    have hf_beq : fetch signImage s = some (.base (.BEQ a4 zero 0x80#13)) :=
      fetch_sign (i := IDX_octCheckLoop) hpc rfl
    have heq0 : s.getReg a4 = s.getReg zero := by rw [ha4, getReg_zero]
    have hbr1 : Steps signImage s 1 1 (s.setPC (pcAt IDX_octCheckDone)) :=
      (step_beq_taken hf_beq heq0).of_state_eq
        (by rw [hpc, show pcAt IDX_octCheckLoop + signExtend13 0x80#13 = pcAt IDX_octCheckDone by decide])
    set st1 := s.setPC (pcAt IDX_octCheckDone)
    have hblkD := (pathRun_sound cfgNA signImage (pcAt 154) st1 10 (pcAt IDX_octCheckDone)
      stGpS11 blkSignOctDone.res blkSignOctDone (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st1 (pcAt IDX_octCheckDone) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblkD
    set st2 := blkSignOctDone.res.toState st1
    have h2_a5 : st2.getReg a5 = BitVec.ofNat 64 acc := by
      change st1.getReg a5 = _; exact (getReg_setPC ..).trans ha5
    have h2_t0 : st2.getReg t0 = BitVec.ofNat 64 CP_MMAX := rfl
    have h2_mem : ∀ a : Word, st2.getMem a = s.getMem a := by
      intro a; change st1.getMem a = _; exact getMem_setPC ..
    have h2_reg : ∀ r, (r = sp ∨ r = s0 ∨ r = s1 ∨ r = s2 ∨ r = s3) → st2.getReg r = s.getReg r := by
      intro r hr
      have h1 : st2.getReg r = st1.getReg r := by
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
      exact h1.trans (getReg_setPC ..)
    have hf_bltu : fetch signImage st2 = some (.base (.BLTU a5 t0 12#13)) := fetch_sign (i := 154) rfl rfl
    have hult : BitVec.ult (st2.getReg a5) (st2.getReg t0) = decide (acc < CP_MMAX) := by
      rw [h2_a5, h2_t0, BitVec.ult_eq_decide, bv_ofNat_toNat_lt _ (by omega),
        bv_ofNat_toNat_lt _ (by unfold CP_MMAX; omega)]
    rw [hasc_last, hsum_last, Nat.add_zero, Bool.true_and]
    by_cases hlt : acc < CP_MMAX
    · have hbr2 : Steps signImage st2 1 1 (st2.setPC (pcAt IDX_cporsOk)) :=
        (step_bltu_taken hf_bltu (hult.trans (decide_eq_true hlt))).of_state_eq
          (by change st2.setPC (pcAt 154 + signExtend13 12#13) = _
              rw [show pcAt 154 + signExtend13 12#13 = pcAt IDX_cporsOk by decide])
      refine ⟨_, _, st2.setPC (pcAt IDX_cporsOk), (hbr1.trans hblkD).trans hbr2,
        by unfold S_OCT_END; omega, by unfold C_OCT_END; omega, by simp [hlt],
        (getReg_setPC ..).trans (h2_reg sp (by simp)), (getReg_setPC ..).trans rfl, (getReg_setPC ..).trans rfl,
        (getReg_setPC ..).trans (h2_reg s0 (by simp)), (getReg_setPC ..).trans (h2_reg s1 (by simp)),
        (getReg_setPC ..).trans (h2_reg s2 (by simp)), (getReg_setPC ..).trans (h2_reg s3 (by simp)),
        fun a => (getMem_setPC ..).trans (h2_mem a)⟩
    · have hbr2 : Steps signImage st2 1 1 (st2.setPC (pcAt IDX_cpNext)) :=
        (step_bltu_not_taken hf_bltu (hult.trans (decide_eq_false hlt))).of_state_eq
          (by change st2.setPC (pcAt 154 + 4#64) = _; rfl)
      refine ⟨_, _, st2.setPC (pcAt IDX_cpNext), (hbr1.trans hblkD).trans hbr2,
        by unfold S_OCT_END; omega, by unfold C_OCT_END; omega, by simp [hlt],
        (getReg_setPC ..).trans (h2_reg sp (by simp)), (getReg_setPC ..).trans rfl, (getReg_setPC ..).trans rfl,
        (getReg_setPC ..).trans (h2_reg s0 (by simp)), (getReg_setPC ..).trans (h2_reg s1 (by simp)),
        (getReg_setPC ..).trans (h2_reg s2 (by simp)), (getReg_setPC ..).trans (h2_reg s3 (by simp)),
        fun a => (getMem_setPC ..).trans (h2_mem a)⟩
  | succ rem ih =>
    intro i acc s hsum hacc hfa hpc hgp hs11 ha3 ha4 ha5
    have hi8 : i < 8 := by omega
    have hf_beq : fetch signImage s = some (.base (.BEQ a4 zero 0x80#13)) :=
      fetch_sign (i := IDX_octCheckLoop) hpc rfl
    have hne0 : s.getReg a4 ≠ s.getReg zero := by
      rw [ha4, getReg_zero]; intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_lt _ (by omega)] at this; simp at this
    have hbr1 : Steps signImage s 1 1 (s.setPC (pcAt 122)) :=
      (step_beq_not_taken hf_beq hne0).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 122)
    have h1_a3 : st1.getReg a3 = BitVec.ofNat 64 (0x3380 + 8 * i) := (getReg_setPC ..).trans ha3
    have haddr1 : st1.getReg a3 + 8#64 = BitVec.ofNat 64 (0x3380 + 8 * (i + 1)) := by
      rw [h1_a3, bv_add_ofNat_eq (0x3380 + 8 * i) 8 (by omega)]; congr 1
    have hoblL : ∀ o ∈ blkSignOctLoad.res.st.obl, o.holds st1 := by
      intro o ho
      simp only [blkSignOctLoad.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · simp only [Oblig.holds, Addr.eval, E.eval, haddr1]
        exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
          (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
      · simp only [Oblig.holds, Addr.eval, E.eval, h1_a3, BitVec.add_zero]
        exact accessValid_8_of_bounds (by rw [bv_ofNat_toNat_lt _ (by omega)]; omega)
          (by rw [bv_ofNat_toNat_lt _ (by omega)]; unfold MEMORY_BYTES; omega)
    have hblkL := (pathRun_sound cfgNA signImage (pcAt 126) st1 10 (pcAt 122)
      stGpS11 blkSignOctLoad.res blkSignOctLoad hoblL).1
    rw [stGpS11_toState_eq st1 (pcAt 122) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblkL
    set st2 := blkSignOctLoad.res.toState st1
    have h2_mem : ∀ a : Word, st2.getMem a = s.getMem a := by
      intro a; change st1.getMem a = _; exact getMem_setPC ..
    have h2_reg : ∀ r, (r = sp ∨ r = s0 ∨ r = s1 ∨ r = s2 ∨ r = s3 ∨ r = a4 ∨ r = a5) →
        st2.getReg r = s.getReg r := by
      intro r hr
      have h1 : st2.getReg r = st1.getReg r := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact h1.trans (getReg_setPC ..)
    have hf0_lt : (cpSorted d).getD i 0 < 2 ^ 18 := by
      rw [getD_eq_getElem _ _ _ (by omega)]; exact hfa.2.1 _ (List.getElem_mem _)
    have hf1_lt : (cpSorted d).getD (i + 1) 0 < 2 ^ 18 := by
      rw [getD_eq_getElem _ _ _ (by omega)]; exact hfa.2.1 _ (List.getElem_mem _)
    have hidx0 : (cpIdxs d).getD i 0 = (cpSorted d).getD i 0 / 2 := by
      rw [getD_eq_getElem _ _ _ (by omega), getD_eq_getElem _ _ _ (by omega)]
      simp [cpIdxs, CP_C]
    have hidx1 : (cpIdxs d).getD (i + 1) 0 = (cpSorted d).getD (i + 1) 0 / 2 := by
      rw [getD_eq_getElem _ _ _ (by omega), getD_eq_getElem _ _ _ (by omega)]
      simp [cpIdxs, CP_C]
    have hidx0_lt : (cpIdxs d).getD i 0 < 2 ^ 17 := by omega
    have hidx1_lt : (cpIdxs d).getD (i + 1) 0 < 2 ^ 17 := by omega
    have h2_t0 : st2.getReg t0 = BitVec.ofNat 64 ((cpIdxs d).getD i 0) := by
      change (st1.getMem (st1.getReg a3)) >>> 1 = _
      rw [h1_a3, getMem_setPC, hfa.2.2 i (by omega),
        bv_ushr1_ofNat _ (lt_trans hf0_lt (by decide)), hidx0]
    have h2_t1 : st2.getReg t1 = BitVec.ofNat 64 ((cpIdxs d).getD (i + 1) 0) := by
      change (st1.getMem (st1.getReg a3 + 8#64)) >>> 1 = _
      rw [haddr1, getMem_setPC, hfa.2.2 (i + 1) (by omega),
        bv_ushr1_ofNat _ (lt_trans hf1_lt (by decide)), hidx1]
    have hle_idx : (cpIdxs d).getD i 0 ≤ (cpIdxs d).getD (i + 1) 0 := by
      rw [getD_eq_getElem _ _ _ (by omega), getD_eq_getElem _ _ _ (by omega)]
      exact List.pairwise_iff_getElem.mp hpw_i i (i + 1) (by omega) (by omega) (by omega)
    have hf_beq2 : fetch signImage st2 = some (.base (.BEQ t0 t1 0x74#13)) := fetch_sign (i := 126) rfl rfl
    rw [ascStrict_drop_cons (by omega), sumAdjBitLen_drop_cons (by omega)]
    by_cases hdup : (cpIdxs d).getD i 0 = (cpIdxs d).getD (i + 1) 0
    · -- Duplicate index: branch taken to IDX_cpNext
      have heq_t : st2.getReg t0 = st2.getReg t1 := by rw [h2_t0, h2_t1, hdup]
      have hbr2 : Steps signImage st2 1 1 (st2.setPC (pcAt IDX_cpNext)) :=
        (step_beq_taken hf_beq2 heq_t).of_state_eq
          (by change st2.setPC (pcAt 126 + signExtend13 0x74#13) = _
              rw [show pcAt 126 + signExtend13 0x74#13 = pcAt IDX_cpNext by decide])
      have hnlt : ¬ ((cpIdxs d).getD i 0 < (cpIdxs d).getD (i + 1) 0) := by omega
      refine ⟨_, _, st2.setPC (pcAt IDX_cpNext), (hbr1.trans hblkL).trans hbr2,
        by simp only [S_OCT_ITER, Nat.add_mul, Nat.one_mul]; omega,
        by simp only [C_OCT_ITER, Nat.add_mul, Nat.one_mul]; omega,
        by rw [decide_eq_false hnlt]; simp,
        (getReg_setPC ..).trans (h2_reg sp (by simp)), (getReg_setPC ..).trans rfl, (getReg_setPC ..).trans rfl,
        (getReg_setPC ..).trans (h2_reg s0 (by simp)), (getReg_setPC ..).trans (h2_reg s1 (by simp)),
        (getReg_setPC ..).trans (h2_reg s2 (by simp)), (getReg_setPC ..).trans (h2_reg s3 (by simp)),
        fun a => (getMem_setPC ..).trans (h2_mem a)⟩
    · -- Strictly ascending pair: run blkSignOctStep & recurse
      have hlt_idx : (cpIdxs d).getD i 0 < (cpIdxs d).getD (i + 1) 0 := by omega
      have hne_t : st2.getReg t0 ≠ st2.getReg t1 := by
        rw [h2_t0, h2_t1]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_lt _ (by omega), bv_ofNat_toNat_lt _ (by omega)] at this; exact hdup this
      have hbr2 : Steps signImage st2 1 1 (st2.setPC (pcAt 127)) :=
        (step_beq_not_taken hf_beq2 hne_t).of_state_eq (by change st2.setPC (pcAt 126 + 4#64) = _; rfl)
      set st3 := st2.setPC (pcAt 127)
      have hblkS := (pathRun_sound cfgNA signImage (pcAt IDX_octCheckLoop) st3 35 (pcAt 127)
        stGpS11 blkSignOctStep.res blkSignOctStep (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq st3 (pcAt 127) rfl (getReg_setPC ..) (getReg_setPC ..)] at hblkS
      set st4 := blkSignOctStep.res.toState st3
      let v := (cpIdxs d).getD i 0 ^^^ (cpIdxs d).getD (i + 1) 0
      have hv1 : 1 ≤ v := nat_xor_pos_of_lt hlt_idx
      have hv2 : v < 2 ^ 17 := Nat.xor_lt_two_pow hidx0_lt hidx1_lt
      have hlog_le : Nat.log2 v + 1 ≤ 17 := by
        have := (Nat.log2_lt (by omega)).mpr hv2; omega
      have h3_xor : st3.getReg t0 ^^^ st3.getReg t1 = BitVec.ofNat 64 v := by
        rw [getReg_setPC, getReg_setPC, h2_t0, h2_t1]
        exact bv_xor_ofNat _ _ hidx0_lt hidx1_lt
      have h4_a5 : st4.getReg a5 = BitVec.ofNat 64 (acc + (Nat.log2 v + 1)) := by
        rw [blkSignOctStep_a5_eq st3 v hv1 hv2 h3_xor,
          show st3.getReg a5 = BitVec.ofNat 64 acc from (getReg_setPC ..).trans ((h2_reg a5 (by simp)).trans ha5),
          bv_add_ofNat_eq _ _ (by omega)]
      have h4_a3 : st4.getReg a3 = BitVec.ofNat 64 (0x3380 + 8 * (i + 1)) := by
        change st3.getReg a3 + 8#64 = _
        rw [show st3.getReg a3 = BitVec.ofNat 64 (0x3380 + 8 * i) from (getReg_setPC ..).trans h1_a3,
          bv_add_ofNat_eq (0x3380 + 8 * i) 8 (by omega)]; congr 1
      have h4_a4 : st4.getReg a4 = BitVec.ofNat 64 rem := by
        change st3.getReg a4 + signExtend12 0xFFF#12 = _
        rw [show st3.getReg a4 = BitVec.ofNat 64 (rem + 1) from (getReg_setPC ..).trans ((h2_reg a4 (by simp)).trans ha4)]
        exact bv_ofNat_sub1 rem
      have h4_mem : ∀ a : Word, st4.getMem a = s.getMem a := by
        intro a; change st3.getMem a = _; exact (getMem_setPC ..).trans (h2_mem a)
      have h4_reg : ∀ r, (r = sp ∨ r = s0 ∨ r = s1 ∨ r = s2 ∨ r = s3) → st4.getReg r = s.getReg r := by
        intro r hr
        have h1 : st4.getReg r = st3.getReg r := by
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
        have hr2 : r = sp ∨ r = s0 ∨ r = s1 ∨ r = s2 ∨ r = s3 ∨ r = a4 ∨ r = a5 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp
        exact h1.trans ((getReg_setPC ..).trans (h2_reg r hr2))
      have h4_fa : FieldsAt (cpSorted d) st4 :=
        ⟨hfa.1, hfa.2.1, fun p hp => (h4_mem _).trans (hfa.2.2 p hp)⟩
      obtain ⟨steps', cyc', st', hih, hst_le, hcy_le, hpc', hsp', hgp', hs11',
        hs0', hs1', hs2', hs3', hmem'⟩ :=
        ih (i + 1) (acc + (Nat.log2 v + 1)) st4 (by omega) (by omega) h4_fa rfl rfl rfl h4_a3 h4_a4 h4_a5
      refine ⟨_, _, st', (((hbr1.trans hblkL).trans hbr2).trans hblkS).trans hih,
        by simp only [S_OCT_ITER, Nat.add_mul, Nat.one_mul] at hst_le ⊢; omega,
        by simp only [C_OCT_ITER, Nat.add_mul, Nat.one_mul] at hcy_le ⊢; omega, ?_,
        hsp'.trans (h4_reg sp (by simp)), hgp', hs11',
        hs0'.trans (h4_reg s0 (by simp)),
        hs1'.trans (h4_reg s1 (by simp)),
        hs2'.trans (h4_reg s2 (by simp)),
        hs3'.trans (h4_reg s3 (by simp)),
        fun a => (hmem' a).trans (h4_mem a)⟩
      rw [hpc', decide_eq_true hlt_idx, Bool.true_and, Nat.add_assoc]

private theorem exec_cpOctCheck (d : BitVec 256) (s : MachineState)
    (hpc : s.pc = pcAt IDX_sortDone)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hfa : FieldsAt (cpSorted d) s) :
    ∃ (steps cyc : Nat) (st' : MachineState),
      Steps signImage s steps cyc st' ∧
      steps ≤ S_CP_OCT_MAX ∧
      cyc ≤ C_CP_OCT_MAX ∧
      st'.pc = (if ascStrict (cpIdxs d) && decide (octSize (cpIdxs d) ≤ CP_MMAX)
                then pcAt IDX_cporsOk else pcAt IDX_cpNext) ∧
      st'.getReg sp = s.getReg sp ∧
      st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      st'.getReg s0 = s.getReg s0 ∧
      st'.getReg s1 = s.getReg s1 ∧
      st'.getReg s2 = s.getReg s2 ∧
      st'.getReg s3 = s.getReg s3 ∧
      (∀ a : Word, st'.getMem a = s.getMem a) := by
  have hblkI := (pathRun_sound cfgNA signImage (pcAt IDX_octCheckLoop) s 10 (pcAt IDX_sortDone)
    stGpS11 blkSignOctInit.res blkSignOctInit (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_sortDone) hpc hgp hs11] at hblkI
  set st0 := blkSignOctInit.res.toState s
  obtain ⟨steps', cyc', st', hloop, hst_le, hcy_le, hpc', hsp', hgp', hs11',
    hs0', hs1', hs2', hs3', hmem'⟩ :=
    exec_octCheckLoop d 8 0 0 st0 (by omega) (by omega) hfa rfl rfl rfl rfl rfl rfl
  refine ⟨_, _, st', hblkI.trans hloop,
    by unfold S_CP_OCT_MAX; omega, by unfold C_CP_OCT_MAX; omega, ?_,
    hsp', hgp', hs11', hs0', hs1', hs2', hs3', hmem'⟩
  rw [hpc', List.drop_zero, Nat.zero_add]
  cases hasc : ascStrict (cpIdxs d) with
  | false => simp
  | true =>
    have hlen_i : (cpIdxs d).length = 9 := by simp [cpIdxs, cpSorted_length, CP_K]
    have hlt_i : ∀ x ∈ cpIdxs d, x < 2 ^ 17 := by
      intro x hx
      simp only [cpIdxs, List.mem_map] at hx
      obtain ⟨f, hf, rfl⟩ := hx
      have hf_lt := hfa.2.1 f hf
      unfold CP_C; omega
    have hoct := octSize_eq_one_add_sumAdj (cpIdxs d) hasc hlen_i hlt_i
    have hiff : decide (sumAdjBitLen (cpIdxs d) < CP_MMAX) = decide (octSize (cpIdxs d) ≤ CP_MMAX) := by
      rw [hoct, decide_eq_decide]; omega
    simp [hiff]

def S_CP_CHECK_MAX : Nat :=
  blkSignCpPow.res.steps + 1 + S_CP_UNPACK + S_CP_SORT_MAX + S_CP_OCT_MAX
def C_CP_CHECK_MAX : Nat :=
  blkSignCpPow.res.cycles + 1 + C_CP_UNPACK + C_CP_SORT_MAX + C_CP_OCT_MAX

/-- Combined deterministic `cpAccept d` evaluation (`idx 81..154`): jumps to `pcAt IDX_cporsOk`
(with `SortedFieldsLoaded d`) if `cpAccept d = true`, or `pcAt IDX_cpNext` if `cpAccept d = false`. -/
private theorem exec_cpAccept_check (d : BitVec 256) (s : MachineState)
    (hpc : s.pc = pcAt 81)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs3 : s.getReg s3 = BitVec.ofNat 64 POW_THRESH)
    (hd0 : s.getMem 0x2180#64 = d.extractLsb' 0 64)
    (hd1 : s.getMem 0x2188#64 = d.extractLsb' 64 64)
    (hd2 : s.getMem 0x2190#64 = d.extractLsb' 128 64)
    (hd3 : s.getMem 0x2198#64 = d.extractLsb' 192 64) :
    ∃ (steps cyc : Nat) (st' : MachineState),
      Steps signImage s steps cyc st' ∧
      steps ≤ S_CP_CHECK_MAX ∧
      cyc ≤ C_CP_CHECK_MAX ∧
      st'.pc = (if cpAccept d then pcAt IDX_cporsOk else pcAt IDX_cpNext) ∧
      st'.getReg sp = s.getReg sp ∧
      st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      st'.getReg s0 = s.getReg s0 ∧
      st'.getReg s1 = s.getReg s1 ∧
      st'.getReg s2 = s.getReg s2 ∧
      st'.getReg s3 = BitVec.ofNat 64 POW_THRESH ∧
      (cpAccept d = true → SortedFieldsLoaded d st') ∧
      (∀ a : Word, (a.toNat < 0x3380 ∨ 0x33C8 ≤ a.toNat) → st'.getMem a = s.getMem a) := by
  have hblkP := (pathRun_sound cfgNA signImage (pcAt 83) s 10 (pcAt 81)
    stGpS11 blkSignCpPow.res blkSignCpPow (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt 81) hpc hgp hs11] at hblkP
  set st1 := blkSignCpPow.res.toState s
  have h1_t0 : st1.getReg t0 = (powVal d).zeroExtend 64 := by
    change (s.getMem 0x2180#64) >>> 48 = _
    rw [hd0]; exact powVal_ushr48_eq d
  have h1_s3 : st1.getReg s3 = BitVec.ofNat 64 POW_THRESH := hs3
  have hf_bgeu : fetch signImage st1 = some (.base (.BGEU t0 s3 0x120#13)) := fetch_sign (i := 83) rfl rfl
  have hult : BitVec.ult (st1.getReg t0) (st1.getReg s3) = powGood d := by
    rw [h1_t0, h1_s3, BitVec.ult_eq_decide]
    simp only [powGood, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (powVal d).isLt (by decide : 2 ^ 16 < 2 ^ 64)),
      bv_ofNat_toNat_lt POW_THRESH (by unfold POW_THRESH; decide)]
  cases hpg : powGood d with
  | false =>
    have hbr : Steps signImage st1 1 1 (st1.setPC (pcAt IDX_cpNext)) :=
      (step_bgeu_taken hf_bgeu (hult.trans hpg)).of_state_eq
        (by change st1.setPC (pcAt 83 + signExtend13 0x120#13) = _
            rw [show pcAt 83 + signExtend13 0x120#13 = pcAt IDX_cpNext by decide])
    have hacc : cpAccept d = false := by simp [cpAccept, hpg]
    refine ⟨_, _, st1.setPC (pcAt IDX_cpNext), hblkP.trans hbr,
      by unfold S_CP_CHECK_MAX; omega, by unfold C_CP_CHECK_MAX; omega,
      by simp [hacc],
      getReg_setPC .., (getReg_setPC ..).trans rfl, (getReg_setPC ..).trans rfl,
      getReg_setPC .., getReg_setPC .., getReg_setPC .., (getReg_setPC ..).trans hs3,
      (fun h => by rw [hacc] at h; cases h), fun _ _ => getMem_setPC ..⟩
  | true =>
    have hbr : Steps signImage st1 1 1 (st1.setPC (pcAt 84)) :=
      (step_bgeu_not_taken hf_bgeu (hult.trans hpg)).of_state_eq
        (by change st1.setPC (pcAt 83 + 4#64) = _; rfl)
    set st2 := st1.setPC (pcAt 84)
    obtain ⟨stU, hU, hU_pc, hU_sp, hU_gp, hU_s11, hU_s0, hU_s1, hU_s2, hU_s3, hU_fa, hU_fr⟩ :=
      exec_cpUnpack d st2 rfl (getReg_setPC ..) (getReg_setPC ..)
        ((getMem_setPC ..).trans hd1) ((getMem_setPC ..).trans hd2) ((getMem_setPC ..).trans hd3)
    obtain ⟨sS, cS, stS, hS, hsS_le, hcS_le, hS_pc, hS_sp, hS_gp, hS_s11,
      hS_s0, hS_s1, hS_s2, hS_s3, hS_fa, hS_fr⟩ :=
      exec_cpSort d stU hU_pc hU_gp hU_s11 hU_fa
    obtain ⟨sO, cO, stO, hO, hsO_le, hcO_le, hO_pc, hO_sp, hO_gp, hO_s11,
      hO_s0, hO_s1, hO_s2, hO_s3, hO_mem⟩ :=
      exec_cpOctCheck d stS hS_pc hS_gp hS_s11 hS_fa
    have hacc_eq : cpAccept d = (ascStrict (cpIdxs d) && decide (octSize (cpIdxs d) ≤ CP_MMAX)) := by
      simp [cpAccept, hpg]
    refine ⟨_, _, stO, (((hblkP.trans hbr).trans hU).trans hS).trans hO,
      by unfold S_CP_CHECK_MAX; omega, by unfold C_CP_CHECK_MAX; omega,
      by rw [hacc_eq]; exact hO_pc,
      hO_sp.trans (hS_sp.trans (hU_sp.trans (getReg_setPC ..))), hO_gp, hO_s11,
      hO_s0.trans (hS_s0.trans (hU_s0.trans (getReg_setPC ..))),
      hO_s1.trans (hS_s1.trans (hU_s1.trans (getReg_setPC ..))),
      hO_s2.trans (hS_s2.trans (hU_s2.trans (getReg_setPC ..))),
      hO_s3.trans (hS_s3.trans (hU_s3.trans ((getReg_setPC ..).trans hs3))),
      fun _ => fieldsAt_sorted_imp d stO ⟨hS_fa.1, hS_fa.2.1, fun p hp => (hO_mem _).trans (hS_fa.2.2 p hp)⟩,
      fun a ha => (hO_mem a).trans ((hS_fr a ha).trans ((hU_fr a ha).trans (getMem_setPC ..)))⟩

/-! ### 5. `exec_signR` (`idx 0..71`): `hashR sk msg` + `H_msg` frame setup -/

def S_SIGN_R : Nat := blkSignEntry.res.steps + 1 + blkSignPostR.res.steps
def C_SIGN_R : Nat := blkSignEntry.res.cycles + 2 * ORACLE_QUERY_RISCV_CYCLES + blkSignPostR.res.cycles

theorem exec_signR {α : Type} (sk : SecretKey) (msg : Message)
    (s : MachineState) (fuel : Nat) (k : Execution → α)
    (cont : (Bytes 16 × BitVec 4) → OracleComp HashSpec α)
    (hpc : s.pc = pcAt 0)
    (hsp : s.getReg sp = BitVec.ofNat 64 MEMORY_BYTES)
    (hsk : SkLoaded sk s)
    (hmsg : MsgLoaded msg s)
    (hcont : ∀ (rlo : Bytes 16) (rhi : BitVec 4) (s' : MachineState),
      s'.pc = pcAt IDX_cporsLoop →
      s'.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s'.getReg s0 = 0#64 →
      s'.getReg s1 = BitVec.ofNat 64 T_CPORS →
      s'.getReg s2 = ((msg.extractLsb' 0 64) <<< 32) ||| rhi.zeroExtend 64 →
      s'.getReg s3 = BitVec.ofNat 64 POW_THRESH →
      SkLoaded sk s' →
      s'.getMem 0x0080#64 = lo64 rlo →
      s'.getMem 0x0088#64 = hi64 rlo →
      s'.getMem 0x3310#64 = rhi.zeroExtend 64 →
      s'.getMem 0x2000#64 = 2#64 →
      s'.getMem 0x2008#64 = lo64 rlo →
      s'.getMem 0x2010#64 = hi64 rlo →
      s'.getMem 0x2020#64 = ((msg.extractLsb' 0 64) >>> 32) ||| ((msg.extractLsb' 64 64) <<< 32) →
      s'.getMem 0x2028#64 = ((msg.extractLsb' 64 64) >>> 32) ||| ((msg.extractLsb' 128 64) <<< 32) →
      s'.getMem 0x2030#64 = ((msg.extractLsb' 128 64) >>> 32) ||| ((msg.extractLsb' 192 64) <<< 32) →
      s'.getMem 0x2038#64 = (msg.extractLsb' 192 64) >>> 32 →
      (fun exec => k (exec.charge C_SIGN_R R_COMPRESSIONS)) <$>
        Riscv.execute signImage fuel s' = cont (rlo, rhi)) :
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
  set rlo := (truncR ans).1
  set rhi := (truncR ans).2
  set st2 := writeHash st1 ans
  have h2_pc : st2.pc = pcAt 32 := by
    rw [pc_writeHash]; change pcAt 31 + 4#64 = pcAt 32; decide
  have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_writeHash st1 ans gp).trans h1_gp
  have h2_s11 : st2.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_writeHash st1 ans s11).trans h1_s11
  have h2_sp : st2.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := (getReg_writeHash st1 ans sp).trans h1_sp
  have h2_out := getMem_writeHash_2180 st1 ans rfl
  have h2_mem_lt : ∀ a : Word, a.toNat < 0x2000 → st2.getMem a = s.getMem a := fun a ha =>
    (getMem_writeHash_2180_frame st1 ans a rfl (Or.inl (by omega))).trans (h1_mem_lt a ha)
  have hblkP := (pathRun_sound cfgNA signImage (pcAt IDX_cporsLoop) st2 50 (pcAt 32)
    stGpS11 blkSignPostR.res blkSignPostR (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st2 (pcAt 32) h2_pc h2_gp h2_s11] at hblkP
  set st3 := blkSignPostR.res.toState st2
  have h3_fr_lt80 : ∀ a : Word, a.toNat < 0x80 → st3.getMem a = s.getMem a := fun a ha => by
    rw [toState_getMem_frame (by
      simp only [blkSignPostR.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))]
    exact h2_mem_lt a (by omega)
  have h3_s1 : st3.getReg s1 = BitVec.ofNat 64 T_CPORS := by
    change (((0x3474#64 : Word) <<< 12) + signExtend12 0xBC0#12) = BitVec.ofNat 64 T_CPORS; decide
  have h3_s3 : st3.getReg s3 = BitVec.ofNat 64 POW_THRESH := by
    change (((9#64 : Word) <<< 12) + signExtend12 0x27C#12) = BitVec.ofNat 64 POW_THRESH; decide
  have h3_s2 : st3.getReg s2 = ((msg.extractLsb' 0 64) <<< 32) ||| rhi.zeroExtend 64 := by
    change ((st2.getMem 0#64) <<< 32) ||| ((st2.getMem 0x2190#64) &&& 15#64) = _
    rw [h2_mem_lt 0#64 (by decide), hmsg.1, h2_out.2.2.1, truncR_rhi_word ans]
  have h3_rlo0 : st3.getMem 0x0080#64 = lo64 rlo := by
    change st2.getMem 0x2180#64 = _; rw [h2_out.1, truncR_lo64]
  have h3_rlo1 : st3.getMem 0x0088#64 = hi64 rlo := by
    change st2.getMem 0x2188#64 = _; rw [h2_out.2.1, truncR_hi64]
  have h3_rhi : st3.getMem 0x3310#64 = rhi.zeroExtend 64 := by
    change (st2.getMem 0x2190#64) &&& 15#64 = _; rw [h2_out.2.2.1, truncR_rhi_word ans]
  have h3_h1 : st3.getMem 0x2008#64 = lo64 rlo := by
    change st2.getMem 0x2180#64 = _; rw [h2_out.1, truncR_lo64]
  have h3_h2 : st3.getMem 0x2010#64 = hi64 rlo := by
    change st2.getMem 0x2188#64 = _; rw [h2_out.2.1, truncR_hi64]
  have h3_h4 : st3.getMem 0x2020#64 = ((msg.extractLsb' 0 64) >>> 32) ||| ((msg.extractLsb' 64 64) <<< 32) := by
    change ((st2.getMem 0#64) >>> 32) ||| ((st2.getMem 8#64) <<< 32) = _
    rw [h2_mem_lt 0#64 (by decide), h2_mem_lt 8#64 (by decide), hmsg.1, hmsg.2.1]
  have h3_h5 : st3.getMem 0x2028#64 = ((msg.extractLsb' 64 64) >>> 32) ||| ((msg.extractLsb' 128 64) <<< 32) := by
    change ((st2.getMem 8#64) >>> 32) ||| ((st2.getMem 0x10#64) <<< 32) = _
    rw [h2_mem_lt 8#64 (by decide), h2_mem_lt 0x10#64 (by decide), hmsg.2.1, hmsg.2.2.1]
  have h3_h6 : st3.getMem 0x2030#64 = ((msg.extractLsb' 128 64) >>> 32) ||| ((msg.extractLsb' 192 64) <<< 32) := by
    change ((st2.getMem 0x10#64) >>> 32) ||| ((st2.getMem 0x18#64) <<< 32) = _
    rw [h2_mem_lt 0x10#64 (by decide), h2_mem_lt 0x18#64 (by decide), hmsg.2.2.1, hmsg.2.2.2]
  have h3_h7 : st3.getMem 0x2038#64 = (msg.extractLsb' 192 64) >>> 32 := by
    change (st2.getMem 0x18#64) >>> 32 = _
    rw [h2_mem_lt 0x18#64 (by decide), hmsg.2.2.2]
  have h3_sk : SkLoaded sk st3 := ⟨
    (h3_fr_lt80 0x20#64 (by decide)).trans hsk.1,
    (h3_fr_lt80 0x28#64 (by decide)).trans hsk.2.1,
    (h3_fr_lt80 0x30#64 (by decide)).trans hsk.2.2.1,
    (h3_fr_lt80 0x38#64 (by decide)).trans hsk.2.2.2⟩
  rw [map_execute_steps hblkP]
  have hcharge : (fun r_1 : Execution => k (((r_1.charge blkSignPostR.res.cycles 0).charge
      (ORACLE_QUERY_RISCV_CYCLES * (qR sk msg).blocks) (qR sk msg).blocks).charge blkSignEntry.res.cycles 0)) =
      (fun exec : Execution => k (exec.charge C_SIGN_R R_COMPRESSIONS)) := by
    funext exec; congr 1
    simp only [charge_charge, blocks_qR, R_COMPRESSIONS, C_SIGN_R]
    exact charge_eq (by omega) (by omega)
  rw [hcharge]
  exact hcont rlo rhi st3 rfl h2_sp rfl rfl rfl h3_s1 h3_s2 h3_s3 h3_sk
    h3_rlo0 h3_rlo1 h3_rhi rfl h3_h1 h3_h2 h3_h4 h3_h5 h3_h6 h3_h7

/-! ### 6. `exec_hmsgGrindLoop` & `exec_hmsgGrind` (`idx 72..156`) -/

def S_HMSG_ITER : Nat :=
  1 + blkSignCpPreHash.res.steps + 1 + S_CP_CHECK_MAX + blkSignCpNext.res.steps
def C_HMSG_ITER : Nat :=
  1 + blkSignCpPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + C_CP_CHECK_MAX + blkSignCpNext.res.cycles
def S_HMSG_LOOP_MAX (rem : Nat) : Nat := rem * S_HMSG_ITER + 1
def C_HMSG_LOOP_MAX (rem : Nat) : Nat := rem * C_HMSG_ITER + 1

theorem C_HMSG_ITER_eq : C_HMSG_ITER = 748 := by decide
theorem C_HMSG_ITER_le_800 : C_HMSG_ITER ≤ 800 := by decide

theorem exec_hmsgGrindLoop {α : Type} (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) :
    ∀ (rem ctr : Nat) (s : MachineState) (fuel : Nat) (k : Execution → α)
      (cont : (Option (Nat × BitVec 256) × Nat) → OracleComp HashSpec α),
      ctr + rem = T_CPORS →
      s.pc = pcAt IDX_cporsLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s0 = BitVec.ofNat 64 ctr →
      s.getReg s1 = BitVec.ofNat 64 T_CPORS →
      s.getReg s2 = ((msg.extractLsb' 0 64) <<< 32) ||| rhi.zeroExtend 64 →
      s.getReg s3 = BitVec.ofNat 64 POW_THRESH →
      s.getMem 0x2000#64 = 2#64 →
      s.getMem 0x2008#64 = lo64 rlo →
      s.getMem 0x2010#64 = hi64 rlo →
      s.getMem 0x2020#64 = ((msg.extractLsb' 0 64) >>> 32) ||| ((msg.extractLsb' 64 64) <<< 32) →
      s.getMem 0x2028#64 = ((msg.extractLsb' 64 64) >>> 32) ||| ((msg.extractLsb' 128 64) <<< 32) →
      s.getMem 0x2030#64 = ((msg.extractLsb' 128 64) >>> 32) ||| ((msg.extractLsb' 192 64) <<< 32) →
      s.getMem 0x2038#64 = (msg.extractLsb' 192 64) >>> 32 →
      (∀ (res : Option (Nat × BitVec 256) × Nat) (s' : MachineState) (fuel' cyc : Nat),
        fuel ≤ fuel' →
        cyc ≤ C_HMSG_LOOP_MAX rem →
        s'.getReg sp = s.getReg sp →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        (∀ a : Word,
          (a.toNat < 0x2000 ∨ (0x2040 ≤ a.toNat ∧ a.toNat < 0x2180) ∨
            (0x21A0 ≤ a.toNat ∧ a.toNat < 0x3380) ∨ 0x33C8 ≤ a.toNat) →
          s'.getMem a = s.getMem a) →
        (res.1 = none → s'.pc = pcAt IDX_haltFail) →
        (∀ c d, res.1 = some (c, d) →
          c < T_CPORS ∧
          cpAccept d = true ∧
          s'.pc = pcAt IDX_cporsOk ∧
          s'.getReg s0 = BitVec.ofNat 64 c ∧
          s'.getMem 0x2180#64 = d.extractLsb' 0 64 ∧
          s'.getMem 0x2188#64 = d.extractLsb' 64 64 ∧
          s'.getMem 0x2190#64 = d.extractLsb' 128 64 ∧
          s'.getMem 0x2198#64 = d.extractLsb' 192 64 ∧
          SortedFieldsLoaded d s') →
        (fun exec => k (exec.charge cyc res.2)) <$>
          Riscv.execute signImage fuel' s' = cont res) →
      k <$> Riscv.execute signImage (fuel + S_HMSG_LOOP_MAX rem) s =
        (hmsgGrindLoop msg rlo rhi rem ctr >>= cont) := by
  intro rem
  induction rem with
  | zero =>
    intro ctr s fuel k cont hsum hpc hgp hs11 hs0 hs1 _ _ _ _ _ _ _ _ _ hcont
    have hctr : ctr = T_CPORS := by omega
    subst hctr
    have hf_beq : fetch signImage s = some (.base (.BEQ s0 s1 0x324#13)) :=
      fetch_sign (i := IDX_cporsLoop) hpc rfl
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt IDX_haltFail)) :=
      (step_beq_taken hf_beq (by rw [hs0, hs1])).of_state_eq
        (by rw [hpc, show pcAt IDX_cporsLoop + signExtend13 0x324#13 = pcAt IDX_haltFail by decide])
    have hfuel : fuel + S_HMSG_LOOP_MAX 0 = fuel + 1 := by simp [S_HMSG_LOOP_MAX]
    rw [hfuel, map_execute_steps hbeq]
    simp only [hmsgGrindLoop, pure_bind]
    exact hcont (none, 0) (s.setPC (pcAt IDX_haltFail)) fuel 1
      (le_refl _) (by simp [C_HMSG_LOOP_MAX])
      (getReg_setPC ..) ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)
      (fun _ _ => getMem_setPC ..) (fun _ => rfl) (fun _ _ h => by cases h)
  | succ rem ih =>
    intro ctr s fuel k cont hsum hpc hgp hs11 hs0 hs1 hs2 hs3 hm0 hm1 hm2 hm4 hm5 hm6 hm7 hcont
    have hTcp : T_CPORS = 55000000 := rfl
    have hctr_lt : ctr < T_CPORS := by omega
    have hctr28 : ctr < 2 ^ 28 := by omega
    have hf_beq : fetch signImage s = some (.base (.BEQ s0 s1 0x324#13)) :=
      fetch_sign (i := IDX_cporsLoop) hpc rfl
    have hne : s.getReg s0 ≠ s.getReg s1 := by
      rw [hs0, hs1]; intro heq; have ht := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_lt ctr (by omega), bv_ofNat_toNat_lt T_CPORS (by omega)] at ht; omega
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt 73)) :=
      (step_beq_not_taken hf_beq hne).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 73)
    have hblk1 := (pathRun_sound cfgNA signImage (pcAt 80) st1 15 (pcAt 73)
      stGpS11 blkSignCpPreHash.res blkSignCpPreHash (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st1 (pcAt 73) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblk1
    set st2 := blkSignCpPreHash.res.toState st1
    have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := rfl
    have h2_s11 : st2.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := rfl
    have h2_sp : st2.getReg sp = s.getReg sp := (show st2.getReg sp = st1.getReg sp from rfl).trans (getReg_setPC ..)
    have h2_s0 : st2.getReg s0 = BitVec.ofNat 64 ctr := (show st2.getReg s0 = st1.getReg s0 from rfl).trans ((getReg_setPC ..).trans hs0)
    have h2_s1 : st2.getReg s1 = BitVec.ofNat 64 T_CPORS := (show st2.getReg s1 = st1.getReg s1 from rfl).trans ((getReg_setPC ..).trans hs1)
    have h2_s2 : st2.getReg s2 = ((msg.extractLsb' 0 64) <<< 32) ||| rhi.zeroExtend 64 :=
      (show st2.getReg s2 = st1.getReg s2 from rfl).trans ((getReg_setPC ..).trans hs2)
    have h2_s3 : st2.getReg s3 = BitVec.ofNat 64 POW_THRESH :=
      (show st2.getReg s3 = st1.getReg s3 from rfl).trans ((getReg_setPC ..).trans hs3)
    have h2_fr : ∀ a : Word, a.toNat ≠ 0x2018 → st2.getMem a = s.getMem a := fun a hne => by
      rw [toState_getMem_frame (by
        simp only [blkSignCpPreHash.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro p rfl; simp only [Addr.eval]; intro heq; subst heq; exact hne (by decide))]
      exact getMem_setPC ..
    have h2_w3 : st2.getMem 0x2018#64 = ((rhcOf rhi ctr).zeroExtend 64) ||| ((msg.extractLsb' 0 64) <<< 32) := by
      change ((st1.getReg s0) <<< 4) ||| (st1.getReg s2) = _
      rw [show st1.getReg s0 = BitVec.ofNat 64 ctr from (getReg_setPC ..).trans hs0,
        show st1.getReg s2 = ((msg.extractLsb' 0 64) <<< 32) ||| rhi.zeroExtend 64 from (getReg_setPC ..).trans hs2]
      exact hmsg_word3_eq rhi ctr (msg.extractLsb' 0 64) hctr28
    have h2_in : hashInput st2 = qHmsg rlo (rhcOf rhi ctr) msg := by
      rw [hashInput_eq_words st2 0 rfl (by decide) (by rw [show st2.getReg .x10 = 0x2000#64 from rfl]; decide)]
      let m0 := msg.extractLsb' 0 64
      let m1 := msg.extractLsb' 64 64
      let m2 := msg.extractLsb' 128 64
      let m3 := msg.extractLsb' 192 64
      let ws : List Word :=
        [ 2#64, lo64 rlo, hi64 rlo,
          ((rhcOf rhi ctr).zeroExtend 64) ||| (m0 <<< 32),
          (m0 >>> 32) ||| (m1 <<< 32),
          (m1 >>> 32) ||| (m2 <<< 32),
          (m2 >>> 32) ||| (m3 <<< 32),
          m3 >>> 32 ]
      have hrw : st2.readWords (st2.getReg .x10) (8 * (0 + 1)) = ws := by
        have ha10 : st2.getReg .x10 = 0x2000#64 := rfl
        rw [ha10]
        change st2.readWords 0x2000#64 ws.length = ws
        refine readWords_eq_of_getElem st2 ws 0x2000#64 ?_
        intro i hi
        change i < 8 at hi
        interval_cases i
        · exact (h2_fr _ (by decide)).trans hm0
        · exact (h2_fr _ (by decide)).trans hm1
        · exact (h2_fr _ (by decide)).trans hm2
        · simpa [ws, m0] using h2_w3
        · exact (h2_fr _ (by decide)).trans hm4
        · exact (h2_fr _ (by decide)).trans hm5
        · exact (h2_fr _ (by decide)).trans hm6
        · exact (h2_fr _ (by decide)).trans hm7
      rw [hrw]
      exact queryOfWords_qHmsg rlo (rhcOf rhi ctr) msg
    have hf_ec : fetch signImage st2 = some (.base .ECALL) := fetch_sign (i := 80) rfl rfl
    have h2_t0 : st2.getReg .x5 = 0 := rfl
    have h2_hv : hashArgumentsValid st2 = true :=
      hashArgsValid_of_regs (src := 0x2000#64) (len := 64#64) (dst := 0x2180#64) rfl rfl rfl (by decide)
    have hfuel1 : fuel + S_HMSG_LOOP_MAX (rem + 1) =
        (((fuel + S_HMSG_LOOP_MAX rem + blkSignCpNext.res.steps + S_CP_CHECK_MAX) + 1) +
          blkSignCpPreHash.res.steps) + 1 := by
      simp only [S_HMSG_LOOP_MAX, S_HMSG_ITER]; ring
    rw [hfuel1, map_execute_steps hbeq, map_execute_steps hblk1,
      map_execute_hash _ hf_ec h2_t0 h2_hv, h2_in]
    conv_rhs => rw [hmsgGrindLoop]
    simp only [hashHmsg, bind_assoc]
    refine bind_congr fun d => ?_
    set st3 := writeHash st2 d
    have h3_pc : st3.pc = pcAt 81 := by rw [pc_writeHash]; change pcAt 80 + 4#64 = pcAt 81; decide
    have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_writeHash st2 d gp).trans h2_gp
    have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_writeHash st2 d s11).trans h2_s11
    have h3_sp : st3.getReg sp = s.getReg sp := (getReg_writeHash st2 d sp).trans h2_sp
    have h3_s0 : st3.getReg s0 = BitVec.ofNat 64 ctr := (getReg_writeHash st2 d s0).trans h2_s0
    have h3_s1 : st3.getReg s1 = BitVec.ofNat 64 T_CPORS := (getReg_writeHash st2 d s1).trans h2_s1
    have h3_s2 : st3.getReg s2 = ((msg.extractLsb' 0 64) <<< 32) ||| rhi.zeroExtend 64 :=
      (getReg_writeHash st2 d s2).trans h2_s2
    have h3_s3 : st3.getReg s3 = BitVec.ofNat 64 POW_THRESH := (getReg_writeHash st2 d s3).trans h2_s3
    have h3_out := getMem_writeHash_2180 st2 d rfl
    have h3_fr : ∀ a : Word, (a.toNat ≠ 0x2018 ∧ (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat)) →
        st3.getMem a = s.getMem a := fun a ⟨hne, hout⟩ =>
      (getMem_writeHash_2180_frame st2 d a rfl hout).trans (h2_fr a hne)
    obtain ⟨sChk, cChk, st4, hChk, hsChk_le, hcChk_le, h4_pc, h4_sp, h4_gp, h4_s11,
      h4_s0, h4_s1, h4_s2, h4_s3, h4_sort, h4_fr⟩ :=
      exec_cpAccept_check d st3 h3_pc h3_gp h3_s11 h3_s3
        h3_out.1 h3_out.2.1 h3_out.2.2.1 h3_out.2.2.2
    have hfuelC : fuel + S_HMSG_LOOP_MAX rem + blkSignCpNext.res.steps + S_CP_CHECK_MAX =
        (fuel + S_HMSG_LOOP_MAX rem + blkSignCpNext.res.steps + (S_CP_CHECK_MAX - sChk)) + sChk := by
      omega
    rw [hfuelC, map_execute_steps hChk]
    cases hacc : cpAccept d with
    | true =>
      simp only [ite_true, pure_bind]
      have h4_pc' : st4.pc = pcAt IDX_cporsOk := by simpa [hacc] using h4_pc
      let iterCyc := 1 + blkSignCpPreHash.res.cycles +
        ORACLE_QUERY_RISCV_CYCLES * (qHmsg rlo (rhcOf rhi ctr) msg).blocks + cChk
      have hcyc_le : iterCyc ≤ C_HMSG_LOOP_MAX (rem + 1) := by
        simp only [iterCyc, blocks_qHmsg, C_HMSG_LOOP_MAX, C_HMSG_ITER, Nat.add_mul, Nat.one_mul]
        omega
      have hcharge : (fun r_1 : Execution => k ((((r_1.charge cChk 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qHmsg rlo (rhcOf rhi ctr) msg).blocks)
          (qHmsg rlo (rhcOf rhi ctr) msg).blocks).charge blkSignCpPreHash.res.cycles 0).charge 1 0)) =
          (fun exec : Execution => k (exec.charge iterCyc 1)) := by
        funext exec; congr 1
        simp only [charge_charge, blocks_qHmsg, iterCyc]
        exact charge_eq (by omega) (by omega)
      rw [hcharge]
      refine hcont (some (ctr, d), 1) st4
        (fuel + S_HMSG_LOOP_MAX rem + blkSignCpNext.res.steps + (S_CP_CHECK_MAX - sChk))
        iterCyc (by omega) hcyc_le
        (h4_sp.trans h3_sp) h4_gp h4_s11 ?_ (fun h => by cases h) ?_
      · intro a ha
        have h4a : st4.getMem a = st3.getMem a := h4_fr a (by rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inl h; exact Or.inr h])
        have h3a : st3.getMem a = s.getMem a := h3_fr a ⟨by rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega,
          by rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr h; exact Or.inr (by omega)]⟩
        exact h4a.trans h3a
      · intro c' d' heq
        injection heq with hpair; injection hpair with hc' hd'
        subst hc'; subst hd'
        exact ⟨hctr_lt, hacc, h4_pc', h4_s0.trans h3_s0,
          (h4_fr _ (Or.inl (by decide))).trans h3_out.1,
          (h4_fr _ (Or.inl (by decide))).trans h3_out.2.1,
          (h4_fr _ (Or.inl (by decide))).trans h3_out.2.2.1,
          (h4_fr _ (Or.inl (by decide))).trans h3_out.2.2.2,
          h4_sort hacc⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, bind_assoc]
      have h4_pc' : st4.pc = pcAt IDX_cpNext := by simpa [hacc] using h4_pc
      have hblkN := (pathRun_sound cfgNA signImage (pcAt IDX_cporsLoop) st4 10 (pcAt IDX_cpNext)
        stGpS11 blkSignCpNext.res blkSignCpNext (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq st4 (pcAt IDX_cpNext) h4_pc' h4_gp h4_s11] at hblkN
      set st5 := blkSignCpNext.res.toState st4
      have h5_s0 : st5.getReg s0 = BitVec.ofNat 64 (ctr + 1) := by
        change st4.getReg s0 + 1#64 = _
        rw [h4_s0.trans h3_s0, bv_add_ofNat_eq _ _ (by omega)]
      have h5_sp : st5.getReg sp = s.getReg sp := h4_sp.trans h3_sp
      have h5_s1 : st5.getReg s1 = BitVec.ofNat 64 T_CPORS := h4_s1.trans h3_s1
      have h5_s2 : st5.getReg s2 = ((msg.extractLsb' 0 64) <<< 32) ||| rhi.zeroExtend 64 := h4_s2.trans h3_s2
      have h5_s3 : st5.getReg s3 = BitVec.ofNat 64 POW_THRESH := h4_s3
      have h5_fr : ∀ a : Word, (a.toNat ≠ 0x2018 ∧ (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) ∧
          (a.toNat < 0x3380 ∨ 0x33C8 ≤ a.toNat)) → st5.getMem a = s.getMem a := fun a ⟨hne, ho1, ho2⟩ =>
        (h4_fr a ho2).trans (h3_fr a ⟨hne, ho1⟩)
      have hfuelN : fuel + S_HMSG_LOOP_MAX rem + blkSignCpNext.res.steps + (S_CP_CHECK_MAX - sChk) =
          ((fuel + (S_CP_CHECK_MAX - sChk)) + S_HMSG_LOOP_MAX rem) + blkSignCpNext.res.steps := by
        omega
      rw [hfuelN, map_execute_steps hblkN]
      let stepCyc := 1 + blkSignCpPreHash.res.cycles +
        ORACLE_QUERY_RISCV_CYCLES * (qHmsg rlo (rhcOf rhi ctr) msg).blocks + cChk + blkSignCpNext.res.cycles
      have hstep_le : stepCyc ≤ C_HMSG_ITER := by
        simp only [stepCyc, blocks_qHmsg, C_HMSG_ITER]; omega
      have hcharge : (fun r_1 : Execution => k (((((r_1.charge blkSignCpNext.res.cycles 0).charge cChk 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qHmsg rlo (rhcOf rhi ctr) msg).blocks)
          (qHmsg rlo (rhcOf rhi ctr) msg).blocks).charge blkSignCpPreHash.res.cycles 0).charge 1 0)) =
          (fun exec : Execution => k (exec.charge stepCyc 1)) := by
        funext exec; congr 1
        simp only [charge_charge, blocks_qHmsg, stepCyc]
        exact charge_eq (by omega) (by omega)
      rw [hcharge]
      refine ih (ctr + 1) st5 (fuel + (S_CP_CHECK_MAX - sChk))
        (fun exec => k (exec.charge stepCyc 1)) (fun p => cont (p.1, p.2 + 1))
        (by omega) rfl rfl rfl h5_s0 h5_s1 h5_s2 h5_s3
        ((h5_fr _ (by decide)).trans hm0) ((h5_fr _ (by decide)).trans hm1)
        ((h5_fr _ (by decide)).trans hm2) ((h5_fr _ (by decide)).trans hm4)
        ((h5_fr _ (by decide)).trans hm5) ((h5_fr _ (by decide)).trans hm6)
        ((h5_fr _ (by decide)).trans hm7) ?_
      intro res s' fuel' cyc' hf' hcyc' hsp' hgp' hs11' hfr' hnone hsome
      have hcharge' : (fun exec : Execution => k ((exec.charge cyc' res.2).charge stepCyc 1)) =
          (fun exec : Execution => k (exec.charge (stepCyc + cyc') (res.2 + 1))) := by
        funext exec; congr 1; simp only [charge_charge]; exact charge_eq (by omega) (by omega)
      rw [hcharge']
      exact hcont (res.1, res.2 + 1) s' fuel' (stepCyc + cyc') (by omega)
        (by simp only [C_HMSG_LOOP_MAX, Nat.add_mul, Nat.one_mul] at hcyc' ⊢; omega)
        (hsp'.trans h5_sp) hgp' hs11'
        (fun a ha => (hfr' a ha).trans (h5_fr a ⟨by rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega,
          by rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr h; exact Or.inr (by omega)],
          by rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inl h; exact Or.inr h]⟩))
        hnone hsome

/-! ### 7. Full `exec_signPre_raw`, `exec_signPre_cporsOk` (`idx 0..156`), & `exec_signPre` (`idx 0..176` → `IDX_octCntZero`) -/

def S_SIGN_PRE_RAW_MAX : Nat := S_SIGN_R + S_HMSG_LOOP_MAX T_CPORS
def C_SIGN_PRE_RAW_MAX : Nat := C_SIGN_R + C_HMSG_LOOP_MAX T_CPORS

def S_SIGN_PRE_CPORSOK_MAX : Nat := S_SIGN_PRE_RAW_MAX + S_HALT_FAIL
def C_SIGN_PRE_CPORSOK_MAX : Nat := C_SIGN_PRE_RAW_MAX + C_HALT_FAIL

def S_SIGN_PRE_MAX : Nat := S_SIGN_PRE_CPORSOK_MAX + blkSignCporsOk.res.steps
def C_SIGN_PRE_MAX : Nat := C_SIGN_PRE_CPORSOK_MAX + blkSignCporsOk.res.cycles

/-- Prologue + `hashR` + `hmsgGrind` (`idx 0..156`), handing off at `pcAt IDX_haltFail` (`273`)
on `none` or `pcAt IDX_cporsOk` (`157`) on `some (ctr, d)`. -/
theorem exec_signPre_raw {α : Type} (sk : SecretKey) (msg : Message)
    (st0 : MachineState) (fuel : Nat) (k : Execution → α)
    (contFail : Nat → OracleComp HashSpec α)
    (contOk : Bytes 16 → BitVec 4 → Nat → BitVec 256 → Nat → OracleComp HashSpec α)
    (hpc0 : st0.pc = pcAt 0)
    (hsp0 : st0.getReg sp = BitVec.ofNat 64 MEMORY_BYTES)
    (hsk0 : SkLoaded sk st0)
    (hmsg0 : MsgLoaded msg st0)
    (hfail : ∀ (trials : Nat) (s' : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_SIGN_PRE_RAW_MAX →
      s'.pc = pcAt IDX_haltFail →
      s'.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      (fun exec => k (exec.charge cyc (R_COMPRESSIONS + trials))) <$>
        Riscv.execute signImage fuel' s' = contFail trials)
    (hok : ∀ (rlo : Bytes 16) (rhi : BitVec 4) (ctr : Nat) (d : BitVec 256) (trials : Nat)
        (s' : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_SIGN_PRE_RAW_MAX →
      ctr < T_CPORS →
      cpAccept d = true →
      s'.pc = pcAt IDX_cporsOk →
      s'.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s'.getReg s0 = BitVec.ofNat 64 ctr →
      SkLoaded sk s' →
      s'.getMem 0x0080#64 = lo64 rlo →
      s'.getMem 0x0088#64 = hi64 rlo →
      s'.getMem 0x3310#64 = rhi.zeroExtend 64 →
      s'.getMem 0x2180#64 = d.extractLsb' 0 64 →
      s'.getMem 0x2188#64 = d.extractLsb' 64 64 →
      s'.getMem 0x2190#64 = d.extractLsb' 128 64 →
      s'.getMem 0x2198#64 = d.extractLsb' 192 64 →
      SortedFieldsLoaded d s' →
      (fun exec => k (exec.charge cyc (R_COMPRESSIONS + trials))) <$>
        Riscv.execute signImage fuel' s' = contOk rlo rhi ctr d trials) :
    k <$> Riscv.execute signImage (fuel + S_SIGN_PRE_RAW_MAX) st0 =
      (do
        let (rlo, rhi) ← hashR sk msg
        let (gOpt, trials) ← hmsgGrind msg rlo rhi
        match gOpt with
        | none => contFail trials
        | some (ctr, d) => contOk rlo rhi ctr d trials) := by
  have hfuel0 : fuel + S_SIGN_PRE_RAW_MAX = (fuel + S_HMSG_LOOP_MAX T_CPORS) + S_SIGN_R := by
    unfold S_SIGN_PRE_RAW_MAX; omega
  rw [hfuel0]
  refine exec_signR sk msg st0 (fuel + S_HMSG_LOOP_MAX T_CPORS) k _ hpc0 hsp0 hsk0 hmsg0 ?_
  intro rlo rhi s72 h72_pc h72_sp h72_gp h72_s11 h72_s0 h72_s1 h72_s2 h72_s3
    h72_sk h72_rlo0 h72_rlo1 h72_rhi h72_m0 h72_m1 h72_m2 h72_m4 h72_m5 h72_m6 h72_m7
  unfold hmsgGrind
  refine exec_hmsgGrindLoop msg rlo rhi T_CPORS 0 s72 fuel
    (fun exec => k (exec.charge C_SIGN_R R_COMPRESSIONS)) _ (by omega)
    h72_pc h72_gp h72_s11 h72_s0 h72_s1 h72_s2 h72_s3
    h72_m0 h72_m1 h72_m2 h72_m4 h72_m5 h72_m6 h72_m7 ?_
  intro ⟨gOpt, trials⟩ sP fuelP cycP hfP hcycP hP_sp hP_gp hP_s11 hP_fr hP_none hP_some
  have hcharge : (fun exec : Execution => k ((exec.charge cycP trials).charge C_SIGN_R R_COMPRESSIONS)) =
      (fun exec : Execution => k (exec.charge (C_SIGN_R + cycP) (R_COMPRESSIONS + trials))) := by
    funext exec; congr 1; simp only [charge_charge]; exact charge_eq (by omega) (by omega)
  cases gOpt with
  | none =>
    simp only
    rw [hcharge]
    exact hfail trials sP fuelP (C_SIGN_R + cycP) hfP (by unfold C_SIGN_PRE_RAW_MAX; omega)
      (hP_none rfl) (hP_sp.trans h72_sp) hP_gp hP_s11
  | some pair =>
    rcases pair with ⟨ctr, d⟩
    simp only
    obtain ⟨hctr_lt, hacc, hP_pc, hP_s0, hP_d0, hP_d1, hP_d2, hP_d3, hP_sort⟩ := hP_some ctr d rfl
    have hP_sk : SkLoaded sk sP := ⟨
      (hP_fr _ (Or.inl (by decide))).trans h72_sk.1,
      (hP_fr _ (Or.inl (by decide))).trans h72_sk.2.1,
      (hP_fr _ (Or.inl (by decide))).trans h72_sk.2.2.1,
      (hP_fr _ (Or.inl (by decide))).trans h72_sk.2.2.2⟩
    rw [hcharge]
    exact hok rlo rhi ctr d trials sP fuelP (C_SIGN_R + cycP) hfP
      (by unfold C_SIGN_PRE_RAW_MAX; omega) hctr_lt hacc hP_pc (hP_sp.trans h72_sp) hP_gp hP_s11 hP_s0
      hP_sk ((hP_fr _ (Or.inl (by decide))).trans h72_rlo0) ((hP_fr _ (Or.inl (by decide))).trans h72_rlo1)
      ((hP_fr _ (Or.inr (Or.inr (Or.inl (by decide))))).trans h72_rhi)
      hP_d0 hP_d1 hP_d2 hP_d3 hP_sort

/-- Prologue + `hashR` + `hmsgGrind` + `haltFail`, landing at `pcAt IDX_cporsOk` (`157`) on success. -/
theorem exec_signPre_cporsOk {α : Type} (sk : SecretKey) (msg : Message)
    (st0 : MachineState) (fuel : Nat) (k : Execution → α)
    (contFail : Nat → OracleComp HashSpec α)
    (contOk : Bytes 16 → BitVec 4 → Nat → BitVec 256 → Nat → OracleComp HashSpec α)
    (hpc0 : st0.pc = pcAt 0)
    (hsp0 : st0.getReg sp = BitVec.ofNat 64 MEMORY_BYTES)
    (hsk0 : SkLoaded sk st0)
    (hmsg0 : MsgLoaded msg st0)
    (hfail : ∀ (stF : MachineState) (trials cyc : Nat),
      cyc ≤ C_SIGN_PRE_CPORSOK_MAX →
      pure (k { exit := .failure, state := stF, cycles := cyc, compressions := R_COMPRESSIONS + trials }) =
        contFail trials)
    (hok : ∀ (rlo : Bytes 16) (rhi : BitVec 4) (ctr : Nat) (d : BitVec 256) (trials : Nat)
        (s' : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_SIGN_PRE_CPORSOK_MAX →
      ctr < T_CPORS →
      cpAccept d = true →
      s'.pc = pcAt IDX_cporsOk →
      s'.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s'.getReg s0 = BitVec.ofNat 64 ctr →
      SkLoaded sk s' →
      s'.getMem 0x0080#64 = lo64 rlo →
      s'.getMem 0x0088#64 = hi64 rlo →
      s'.getMem 0x3310#64 = rhi.zeroExtend 64 →
      s'.getMem 0x2180#64 = d.extractLsb' 0 64 →
      s'.getMem 0x2188#64 = d.extractLsb' 64 64 →
      s'.getMem 0x2190#64 = d.extractLsb' 128 64 →
      s'.getMem 0x2198#64 = d.extractLsb' 192 64 →
      SortedFieldsLoaded d s' →
      (fun exec => k (exec.charge cyc (R_COMPRESSIONS + trials))) <$>
        Riscv.execute signImage fuel' s' = contOk rlo rhi ctr d trials) :
    k <$> Riscv.execute signImage (fuel + S_SIGN_PRE_CPORSOK_MAX) st0 =
      (do
        let (rlo, rhi) ← hashR sk msg
        let (gOpt, trials) ← hmsgGrind msg rlo rhi
        match gOpt with
        | none => contFail trials
        | some (ctr, d) => contOk rlo rhi ctr d trials) := by
  have hfuel0 : fuel + S_SIGN_PRE_CPORSOK_MAX = (fuel + S_HALT_FAIL) + S_SIGN_PRE_RAW_MAX := by
    unfold S_SIGN_PRE_CPORSOK_MAX; omega
  rw [hfuel0]
  refine exec_signPre_raw sk msg st0 (fuel + S_HALT_FAIL) k contFail contOk hpc0 hsp0 hsk0 hmsg0 ?_ ?_
  · intro trials sP fuelP cycP hfP hcycP hP_pc _ hP_gp hP_s11
    have hfuelF : fuelP = (fuelP - S_HALT_FAIL) + S_HALT_FAIL := by omega
    rw [hfuelF, exec_signHaltFail sP (fuelP - S_HALT_FAIL) _ hP_pc hP_gp hP_s11]
    simp only [Execution.charge, Nat.add_zero]
    exact hfail (blkSignHaltFail.res.toState sP) trials (cycP + C_HALT_FAIL)
      (by unfold C_SIGN_PRE_CPORSOK_MAX; omega)
  · intro rlo rhi ctr d trials sP fuelP cycP hfP hcycP hctr hacc hpc hsp hgp hs11 hs0
      hsk hrlo0 hrlo1 hrhi hd0 hd1 hd2 hd3 hsort
    exact hok rlo rhi ctr d trials sP fuelP cycP (by omega)
      (by unfold C_SIGN_PRE_CPORSOK_MAX; omega) hctr hacc hpc hsp hgp hs11 hs0
      hsk hrlo0 hrlo1 hrhi hd0 hd1 hd2 hd3 hsort

/-- End-to-end prologue + `hashR` + `hmsgGrind` + `haltFail` + `cporsOk` (`idx 0..176`),
handing off cleanly at `pcAt IDX_octCntZero` (`177`) into `SignCpors` with `R_lo`, `rhc`,
`pos`, `s10 = posW0Base pos`, `nextIdx = 0`, `t0 = 0x3500`, `t1 = 17`, and `SortedFieldsLoaded d`. -/
theorem exec_signPre {α : Type} (sk : SecretKey) (msg : Message)
    (st0 : MachineState) (fuel : Nat) (k : Execution → α)
    (contFail : Nat → OracleComp HashSpec α)
    (contCpors : Bytes 16 → BitVec 4 → Nat → BitVec 256 → Nat → OracleComp HashSpec α)
    (hpc0 : st0.pc = pcAt 0)
    (hsp0 : st0.getReg sp = BitVec.ofNat 64 MEMORY_BYTES)
    (hsk0 : SkLoaded sk st0)
    (hmsg0 : MsgLoaded msg st0)
    (hfail : ∀ (stF : MachineState) (trials cyc : Nat),
      cyc ≤ C_SIGN_PRE_MAX →
      pure (k { exit := .failure, state := stF, cycles := cyc, compressions := R_COMPRESSIONS + trials }) =
        contFail trials)
    (hcpors : ∀ (rlo : Bytes 16) (rhi : BitVec 4) (ctr : Nat) (d : BitVec 256) (trials : Nat)
        (s' : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_SIGN_PRE_MAX →
      ctr < T_CPORS →
      cpAccept d = true →
      s'.pc = pcAt IDX_octCntZero →
      s'.getReg sp = BitVec.ofNat 64 MEMORY_BYTES →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s'.getReg s10 = posW0Base (hmsgPos d) →
      s'.getReg t0 = 0x3500#64 →
      s'.getReg t1 = 17#64 →
      SkLoaded sk s' →
      s'.getMem 0x0080#64 = lo64 rlo →
      s'.getMem 0x0088#64 = hi64 rlo →
      s'.getMem 0x3318#64 = (rhcOf rhi ctr).zeroExtend 64 →
      s'.getMem 0x3360#64 = (hmsgPos d).zeroExtend 64 →
      s'.getMem 0x3370#64 = 0#64 →
      SortedFieldsLoaded d s' →
      (fun exec => k (exec.charge cyc (R_COMPRESSIONS + trials))) <$>
        Riscv.execute signImage fuel' s' = contCpors rlo rhi ctr d trials) :
    k <$> Riscv.execute signImage (fuel + S_SIGN_PRE_MAX) st0 =
      (do
        let (rlo, rhi) ← hashR sk msg
        let (gOpt, trials) ← hmsgGrind msg rlo rhi
        match gOpt with
        | none => contFail trials
        | some (ctr, d) => contCpors rlo rhi ctr d trials) := by
  have hfuel0 : fuel + S_SIGN_PRE_MAX = (fuel + blkSignCporsOk.res.steps) + S_SIGN_PRE_CPORSOK_MAX := by
    unfold S_SIGN_PRE_MAX; omega
  rw [hfuel0]
  refine exec_signPre_cporsOk sk msg st0 (fuel + blkSignCporsOk.res.steps) k contFail contCpors
    hpc0 hsp0 hsk0 hmsg0
    (fun stF trials cyc hcyc => hfail stF trials cyc (by unfold C_SIGN_PRE_MAX; omega)) ?_
  intro rlo rhi ctr d trials sP fuelP cycP hfP hcycP hctr_lt hacc hP_pc hP_sp hP_gp hP_s11 hP_s0
    hP_sk hP_rlo0 hP_rlo1 hP_rhi hP_d0 hP_d1 hP_d2 hP_d3 hP_sort
  have hblkO := (pathRun_sound cfgNA signImage (pcAt IDX_octCntZero) sP 30 (pcAt IDX_cporsOk)
    stGpS11 blkSignCporsOk.res blkSignCporsOk (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq sP (pcAt IDX_cporsOk) hP_pc hP_gp hP_s11] at hblkO
  set sO := blkSignCporsOk.res.toState sP
  have hO_fr : ∀ a : Word, (a.toNat < 0x3318 ∨ 0x3380 ≤ a.toNat) → sO.getMem a = sP.getMem a := fun a ha =>
    toState_getMem_frame (by
      simp only [blkSignCporsOk.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))
  have hO_rhc : sO.getMem 0x3318#64 = (rhcOf rhi ctr).zeroExtend 64 := by
    change ((sP.getReg s0) <<< 4) ||| (sP.getMem 0x3310#64) = _
    rw [hP_s0, hP_rhi]
    have hctr28 : ctr < 2 ^ 28 := by unfold T_CPORS at hctr_lt; omega
    exact rhc_word_eq rhi ctr hctr28
  have hO_pos : sO.getMem 0x3360#64 = (hmsgPos d).zeroExtend 64 := by
    change ((sP.getMem 0x2180#64) <<< 21) >>> 21 = _
    rw [hP_d0]; exact hmsgPos_shift_eq d
  have hO_s10 : sO.getReg s10 = posW0Base (hmsgPos d) := by
    change (((sP.getMem 0x2180#64) <<< 21) >>> 21) <<< 16 = _
    rw [hP_d0, hmsgPos_shift_eq d]; rfl
  have hO_sk : SkLoaded sk sO := ⟨
    (hO_fr _ (Or.inl (by decide))).trans hP_sk.1,
    (hO_fr _ (Or.inl (by decide))).trans hP_sk.2.1,
    (hO_fr _ (Or.inl (by decide))).trans hP_sk.2.2.1,
    (hO_fr _ (Or.inl (by decide))).trans hP_sk.2.2.2⟩
  have hO_sort : SortedFieldsLoaded d sO := fun j =>
    (hO_fr _ (Or.inr (by rw [bv_ofNat_toNat_lt _ (by have := j.isLt; omega)]; omega))).trans (hP_sort j)
  have hfuelO : fuelP = (fuelP - blkSignCporsOk.res.steps) + blkSignCporsOk.res.steps := by omega
  rw [hfuelO, map_execute_steps hblkO]
  have hcharge : (fun exec : Execution => k ((exec.charge blkSignCporsOk.res.cycles 0).charge cycP (R_COMPRESSIONS + trials))) =
      (fun exec : Execution => k (exec.charge (cycP + blkSignCporsOk.res.cycles) (R_COMPRESSIONS + trials))) := by
    funext exec; congr 1; simp only [charge_charge]; exact charge_eq (by omega) (by omega)
  rw [hcharge]
  exact hcpors rlo rhi ctr d trials sO (fuelP - blkSignCporsOk.res.steps) (cycP + blkSignCporsOk.res.cycles)
    (by omega) (by unfold C_SIGN_PRE_MAX; omega) hctr_lt hacc rfl hP_sp rfl rfl hO_s10 rfl rfl
    hO_sk ((hO_fr _ (Or.inl (by decide))).trans hP_rlo0) ((hO_fr _ (Or.inl (by decide))).trans hP_rlo1)
    hO_rhc hO_pos rfl hO_sort

end ShrincsGolfCandidate.W3.Ref.SignPre
