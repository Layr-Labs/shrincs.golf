import ShrincsGolfCandidate.W2.Ref.Common
import ShrincsGolfCandidate.W2.Ref.PorsCheck
import ShrincsGolfCandidate.W2.Prog.Verify
import ShrincsGolfCandidate.ShrincsRvTactic

/-!
# Wave 3 (`S = 3,987 B`) Verifier Stage 2 (`stageFors`: PORS+FP Octopus + Zero-Pad)

Proves exact `OracleComp HashSpec` refinement and cycle ceiling (`≤ 46,000` cycles) for
`stageFors` (`idx 222..346`, 125 instructions):
1. Phase A (`222..252`): 9 PORS leaf hashes (`porsVerifyLeaves`), storing values in `PORS_VALS`.
2. Phase B (`253..329`): 17-level Octopus climb (`porsVerifyClimb`), consuming `authUsed ≤ 94`
   siblings from `0x124` and computing the 16-byte PORS root in `PORS_VALS[0]`.
3. Phase C (`330..346`): Zero-padding verification (`porsAuthPadZero`) on the remaining
   `94 - authUsed` auth slots, rejecting via `haltFail` on any nonzero slot, else copying
   `PORS_VALS[0]` into `CUR_NODE` with `s2 = 0x704 = ADDR_SIGNATURE + OFF_HT_L0`.
-/

namespace ShrincsGolfCandidate.W2.Ref
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm ShrincsGolfCandidate.W2.Spec ShrincsGolfCandidate.W2.Prog
open RiscvZkvm.Rv64 MachineState OracleComp

/-! ### 1. Local PC helpers and `shrincs_block` witnesses for `stageFors` -/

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
    rw [hpc]; unfold pcOf; rw [add_word_const]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  exact codeAt_fetch_at hstage hget hdec hpc'

-- Phase A blocks (`idx 222..252`)
shrincs_block blk_VF_A0   := symRun {} ((stageFors.drop 0).take 11) (pcOf 222) 16
shrincs_block blk_VF_A1   := symRun {} ((stageFors.drop 11).take 6) (pcOf 233) 10
shrincs_block blk_VF_A2   := symRun { noAlias := true } ((stageFors.drop 23).take 7) (pcOf 245) 12

-- Phase B blocks (`idx 253..329`)
shrincs_block blk_VF_B0   := symRun {} ((stageFors.drop 31).take 8) (pcOf 253) 12
shrincs_block blk_VF_B1   := symRun {} ((stageFors.drop 39).take 2) (pcOf 261) 6
shrincs_block blk_VF_I0   := symRun {} ((stageFors.drop 41).take 6) (pcOf 263) 10
shrincs_block blk_VF_PAIR := symRun { noAlias := true } ((stageFors.drop 53).take 10) (pcOf 275) 14
shrincs_block blk_VF_EVEN := symRun { noAlias := true } ((stageFors.drop 64).take 8) (pcOf 286) 12
shrincs_block blk_VF_ODD  := symRun { noAlias := true } ((stageFors.drop 73).take 8) (pcOf 295) 12
shrincs_block blk_VF_AA   := symRun {} ((stageFors.drop 81).take 3) (pcOf 303) 6
shrincs_block blk_VF_DH   := symRun {} ((stageFors.drop 84).take 4) (pcOf 306) 8
shrincs_block blk_VF_ST   := symRun { noAlias := true } ((stageFors.drop 93).take 10) (pcOf 315) 14
shrincs_block blk_VF_LT   := symRun {} ((stageFors.drop 104).take 3) (pcOf 326) 6

-- Phase C blocks (`idx 330..346`)
shrincs_block blk_VF_P0   := symRun {} ((stageFors.drop 109).take 4) (pcOf 331) 8
shrincs_block blk_VF_P1   := symRun {} ((stageFors.drop 113).take 3) (pcOf 335) 6
shrincs_block blk_VF_P2   := symRun {} ((stageFors.drop 118).take 3) (pcOf 340) 6
shrincs_block blk_VF_OK   := symRun {} ((stageFors.drop 121).take 4) (pcOf 343) 8

/-! ### 2. Small arithmetic, header-packing, and memory predicates -/

private theorem ofNat64_ne_of_ne' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a : Word) ≠ BitVec.ofNat 64 b := by
  intro h
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact hne h'

private theorem toNat_ofNat64_lt {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a : Word).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private theorem accessValid8_ofNat {a : Nat} (hal : a % 8 = 0) (hrng : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  unfold accessValid rangeValid
  rw [toNat_ofNat64_lt (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hrng, hal⟩

private theorem add_ofNat_eq {a b c : Nat} (h : a + b = c) :
    (BitVec.ofNat 64 a : Word) + BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  rw [← BitVec.ofNat_add, h]

private theorem add_ofNat_8 (a : Nat) :
    (BitVec.ofNat 64 a : Word) + 8#64 = BitVec.ofNat 64 (a + 8) := by
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

private theorem sub1_ofNat_eq {a : Nat} (ha : 0 < a) :
    (BitVec.ofNat 64 a : Word) + signExtend12 0xFFF#12 = BitVec.ofNat 64 (a - 1) := by
  have hm : signExtend12 0xFFF#12 = (-1#64 : Word) := by decide
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [hm, Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.add_assoc,
    show (BitVec.ofNat 64 1 : Word) + (-1#64) = 0#64 by decide, BitVec.add_zero, Nat.add_sub_cancel]

private theorem addrHdrW0_pors_eq (tag : Byte) (pos : BitVec 44) :
    ((pos.zeroExtend 64 <<< 16) ||| tag.zeroExtend 64) =
      addrHdrW0 tag 0#8 (pos48 pos) := by
  rw [addrHdrW0_eq_or]
  have h0 : ((0#8 : Byte).zeroExtend 64 <<< 8) = 0#64 := rfl
  rw [h0, BitVec.or_zero, BitVec.or_comm]
  have hpos : pos.zeroExtend 64 = (pos48 pos).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have hlt := pos.isLt
    simp only [pos48, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : pos.toNat < 2 ^ 48), Nat.mod_eq_of_lt (by omega : pos.toNat < 2 ^ 64)]
  rw [hpos]

private theorem addrHdrW1_porsNode_eq {height nodeIdx : Nat}
    (hh : height < 2 ^ 16) (hn : nodeIdx < 2 ^ 16) :
    ((BitVec.ofNat 64 nodeIdx <<< 16) ||| BitVec.ofNat 64 height) =
      addrHdrW1 (addr16 height) (addr16 nodeIdx) 0#16 0#16 := by
  rw [addrHdrW1_eq_or, BitVec.or_comm]
  have h0a : ((0#16 : BitVec 16).zeroExtend 64 <<< 32) = 0#64 := rfl
  have h0b : ((0#16 : BitVec 16).zeroExtend 64 <<< 48) = 0#64 := rfl
  rw [h0a, h0b, BitVec.or_zero, BitVec.or_zero]
  have ha : (addr16 height).zeroExtend 64 = BitVec.ofNat 64 height := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (by omega : height < 2 ^ 64)]
  have hb : (addr16 nodeIdx).zeroExtend 64 = BitVec.ofNat 64 nodeIdx := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : nodeIdx < 2 ^ 64)]
  rw [ha, hb]

private theorem shl_ofNat {n k : Nat} (h : n * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 n : Word) <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hn : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)) h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

private theorem shr1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n : Word) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]

private theorem and1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n : Word) &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64)]
  change n &&& 1 = n % 2
  rw [Nat.and_one_is_mod]

private theorem add_word_ofNat_mod (a b : Nat) (h : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b : Word).toNat = a + b := by
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Predicate: `PORS_IDXS[start .. start + nodes.length)` and `PORS_VALS[start .. start + nodes.length)`
hold the `(index, hash)` pairs in `nodes`. -/
def PorsNodesAt (s : MachineState) (start : Nat) (nodes : List (Nat × Bytes 16)) : Prop :=
  ∀ j (hj : j < nodes.length),
    s.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (start + j))) = BitVec.ofNat 64 (nodes[j]'hj).1 ∧
    Words16At s (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * (start + j))) (nodes[j]'hj).2

private theorem porsNodesAt_of_mem_eq {s1 s2 : MachineState} {start : Nat}
    {nodes : List (Nat × Bytes 16)} (h : PorsNodesAt s1 start nodes)
    (hidx : ∀ j, j < nodes.length →
      s2.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (start + j))) =
      s1.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (start + j))))
    (hval0 : ∀ j, j < nodes.length →
      s2.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * (start + j))) =
      s1.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * (start + j))))
    (hval1 : ∀ j, j < nodes.length →
      s2.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * (start + j)) + 8#64) =
      s1.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * (start + j)) + 8#64)) :
    PorsNodesAt s2 start nodes := by
  intro j hj
  refine ⟨by rw [hidx j hj]; exact (h j hj).1,
    ⟨by rw [hval0 j hj]; exact (h j hj).2.1,
     by rw [hval1 j hj]; exact (h j hj).2.2⟩⟩

/-! ### 3. Phase A (`idx 233..252`): 9 PORS leaf hashes (`porsVerifyLeaves`) -/

private theorem exec_stageFors_leafLoop
    {pos : BitVec 44} {sorted : List Nat} {skVals : Fin PORS_K → Bytes 16}
    (hlen : sorted.length = 9)
    (hlt : ∀ x ∈ sorted, x < 2 ^ 17) :
    ∀ (rem : Nat) (i : Nat) (done : List (Nat × Bytes 16))
      (fuel maxRestCyc : Nat) (s : MachineState),
      rem + i = 9 → rem > 0 →
      done.length = i →
      270 * rem ≤ fuel →
      s.pc = pcOf 233 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s0 = pos.zeroExtend 64 →
      s.getReg s2 = BitVec.ofNat 64 (0x94 + 16 * i) →
      s.getReg s4 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i) →
      s.getReg s5 = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i) →
      s.getReg s6 = BitVec.ofNat 64 rem →
      s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_PORS_LEAF 0#8 (pos48 pos) →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 40)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
      PorsIdxsAt s sorted →
      PorsNodesAt s 0 done →
      (∀ t : Fin 9, BytesAt s (BitVec.ofNat 64 (0x94 + 16 * t.val)) (skVals t)) →
      ∀ (cont : List (Nat × Bytes 16) → OracleComp HashSpec (Exit × Nat)),
      (∀ (tail : List (Nat × Bytes 16)) (s' : MachineState) (fuel' : Nat),
        tail.map Prod.fst = (sorted.drop i).take rem →
        fuel - 270 * rem ≤ fuel' →
        s'.pc = pcOf 253 →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s0 = pos.zeroExtend 64 →
        s'.getReg s2 = BitVec.ofNat 64 0x124 →
        PorsNodesAt s' 0 (done ++ tail) →
        (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → s'.getMem wa = s.getMem wa) →
        ExecMatches verifyImage fuel' s' (cont tail) maxRestCyc) →
      ExecMatches verifyImage fuel s
        (porsVerifyLeaves pos sorted skVals rem i >>= fun tail =>
          (fun r => (r.1, rem + r.2)) <$> cont tail)
        (270 * rem + maxRestCyc) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ hgt; omega
  | succ rem' ih =>
      intro i done fuel maxRestCyc s hsum _ hdone_len hfuel hpc hgp hs0 hs2 hs4 hs5 hs6
        hw0 hz32 hz40 hz48 hz56 hidxs hdone hsk cont hcont
      have hi_lt : i < 9 := by omega
      have hst := codeAt_verify_stageFors
      have hS : SCRATCH_BASE = 0x2000 := rfl
      have hHI : ADDR_HASH_IN = 0x2000 := rfl
      have hHO : ADDR_HASH_OUT = 0x2180 := rfl
      have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
      have hPV : ADDR_PORS_VALS = 0x2480 := rfl
      have hM : MEMORY_BYTES = 2 ^ 24 := rfl
      set idx := sorted.getD i 0
      have hidx_mem : s.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i)) = BitVec.ofNat 64 idx :=
        hidxs.2 ⟨i, hi_lt⟩
      have hidx_lt : idx < 2 ^ 17 := by
        have hget : idx = sorted[i]'(by omega) := by
          simp [idx, List.getD_eq_getElem?_getD, show i < sorted.length by omega]
        rw [hget]; exact hlt _ (List.getElem_mem _)
      -- 1. blk_VF_A1 (`233..238`, 6 insns) -> call `procMemcpyBytes`
      have hA1 : Steps verifyImage s 6 6 (blk_VF_A1.res.toState s) :=
        symRun_sound blk_VF_A1 (codeAt_of_stage hst (off := 11) (len := 6) (by rw [stageFors_length]; omega)) s hpc (by
          simp only [blk_VF_A1.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs4, hgp, hS, BitVec.add_zero]
          refine ⟨?_, accessValid8_ofNat (by omega) (by omega)⟩
          rw [← BitVec.ofNat_add]; exact accessValid8_ofNat (by omega) (by omega))
      set b1 := blk_VF_A1.res.toState s
      have hb1_pc : b1.pc = pcOf OFF_MEMCPY_BYTES := by simp [b1, blk_VF_A1.res, E.eval, pcOf, OFF_MEMCPY_BYTES]
      have hb1_ra : b1.getReg ra = pcOf 239 := by simp [b1, blk_VF_A1.res, RegFile.get, E.eval, pcOf]
      have hb1_a0 : b1.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by
        simp [b1, blk_VF_A1.res, RegFile.get, E.eval, BinOp.eval, hgp, hS, hHI]
      have hb1_a1 : b1.getReg a1 = BitVec.ofNat 64 (0x94 + 16 * i) := by
        simp [b1, blk_VF_A1.res, RegFile.get, E.eval, hs2]
      have hb1_a2 : b1.getReg a2 = 16#64 := by simp [b1, blk_VF_A1.res, RegFile.get, E.eval]
      have hb1_gp : b1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b1, blk_VF_A1.res, RegFile.get, E.eval, hgp]
      have hb1_s0 : b1.getReg s0 = pos.zeroExtend 64 := by simp [b1, blk_VF_A1.res, RegFile.get, E.eval, hs0]
      have hb1_s2 : b1.getReg s2 = BitVec.ofNat 64 (0x94 + 16 * i) := by simp [b1, blk_VF_A1.res, RegFile.get, E.eval, hs2]
      have hb1_s4 : b1.getReg s4 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i) := by simp [b1, blk_VF_A1.res, RegFile.get, E.eval, hs4]
      have hb1_s5 : b1.getReg s5 = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i) := by simp [b1, blk_VF_A1.res, RegFile.get, E.eval, hs5]
      have hb1_s6 : b1.getReg s6 = BitVec.ofNat 64 (rem' + 1) := by simp [b1, blk_VF_A1.res, RegFile.get, E.eval, hs6]
      have hb1_mem_ne : ∀ wa : Word, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) → b1.getMem wa = s.getMem wa := by
        intro wa hne
        apply Result.toState_getMem_frame blk_VF_A1.res s wa
        simp only [blk_VF_A1.res, List.mem_singleton, forall_eq, Addr.eval, E.eval, BinOp.eval, hgp, hS, hHI]
        rw [← BitVec.ofNat_add]; exact hne
      have hb1_w1 : b1.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = BitVec.ofNat 64 idx := by
        simp only [b1, blk_VF_A1.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          hgp, hs4, hS, hHI, BitVec.add_zero]
        rw [← BitVec.ofNat_add, if_pos rfl]
        exact hidx_mem
      -- 2. procMemcpyBytes (16 bytes: `0x94 + 16*i -> ADDR_HASH_IN + 16`, 114 steps)
      obtain ⟨m1, hm1, hm1_pc, hm1_keep, hm1_cp, hm1_fr⟩ :=
        procMemcpyBytes_spec codeAt_verify_memcpyBytes 16 b1 hb1_pc hb1_a2
          (by rw [hb1_a0]; decide)
          (by rw [hb1_a1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (Or.inr (by rw [hb1_a0, hb1_a1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
          (by rw [hb1_ra]; decide)
      have hm1_pc' : m1.pc = pcOf 239 := by rw [hm1_pc, hb1_ra]
      have hm1_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
          (wa.toNat < ADDR_HASH_IN + 16 ∨ ADDR_HASH_IN + 32 ≤ wa.toNat) → m1.getMem wa = b1.getMem wa := by
        intro wa hwa hrng hdisj
        refine getMem_eq_of_getByte_eq hwa hrng (fun k hk => ?_)
        have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hm1_fr _ (by rw [hb1_a0, hto, show (BitVec.ofNat 64 (ADDR_HASH_IN + 16)).toNat = ADDR_HASH_IN + 16 by decide]; omega)
      -- 3. insn 239 (`addi s2 s2 16`) -> `pcOf 240`
      let s240 := (m1.setReg s2 (BitVec.ofNat 64 (0x94 + 16 * (i + 1)))).setPC (pcOf 240)
      have st239 : Steps verifyImage m1 1 1 s240 :=
        (step_addi (fetch_stage_at hst (off := 17) (by rfl) (decode_addi ..) hm1_pc')).of_state_eq
          (by simp only [s240, hm1_keep s2 (by decide) (by decide) (by decide) (by decide), hb1_s2,
                show signExtend12 16#12 = 16#64 by decide, hm1_pc',
                show pcOf 239 + 4#64 = pcOf 240 by decide]
              rw [add_ofNat_eq (c := 0x94 + 16 * (i + 1)) (by omega)])
      -- 4. hashScratch 0 64 0x180 at `240..244` (`qPorsLeaf`)
      have hcodeH : CodeAt verifyImage (pcOf 240) (hashScratch 0#12 64#12 0x180#12) := by
        have h := codeAt_of_stage hst (off := 18) (len := 5) (by rw [stageFors_length]; omega)
        have hpc' : pcOf (IDX_FORS + 18) = pcOf 240 := rfl
        rw [hpc'] at h
        have hdrop : (stageFors.drop 18).take 5 = hashScratch 0#12 64#12 0x180#12 := by
          simp [stageFors, hashScratch]
        rwa [hdrop] at h
      have hs240_gp : s240.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s240, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s2 ≠ gp),
          hm1_keep gp (by decide) (by decide) (by decide) (by decide), hb1_gp]
      have hsk_words : Words16At s240 (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) (skVals ⟨i, hi_lt⟩) := by
        have hb : BytesAt m1 (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) (skVals ⟨i, hi_lt⟩) := by
          intro k hk
          have hcp := hm1_cp k hk; rw [hb1_a0, hb1_a1] at hcp; rw [hcp]
          have haddr_lt : (BitVec.ofNat 64 (0x94 + 16 * i) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
            rw [add_word_ofNat_mod _ _ (by omega)]; omega
          rw [getByte_eq_of_getMem_lt haddr_lt (fun wa _ hlt' => hb1_mem_ne wa (by
            intro heq; have := congrArg BitVec.toNat heq
            rw [toNat_ofNat64_lt (by omega)] at this; omega))]
          exact hsk ⟨i, hi_lt⟩ k hk
        have hw := words16At_of_bytesAt (by decide) (by decide) hb
        exact ⟨by simp only [s240, getMem_setPC, getMem_setReg]; exact hw.1,
               by simp only [s240, getMem_setPC, getMem_setReg]; exact hw.2⟩
      set qL := qPorsLeaf (pos48 pos) (addr16 (idx % 65536)) (addr16 (idx / 65536)) (skVals ⟨i, hi_lt⟩)
      have hqL_eq : hashInput (((((s240.setReg a0 (s240.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2
          (s240.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 240 + 16#64)) = qL := by
        apply hashInput_qPorsLeaf
        · simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ a0),
            getReg_setReg_ne _ _ _ _ (by decide : a2 ≠ a0), getReg_setReg_ne _ _ _ _ (by decide : a1 ≠ a0),
            getReg_setReg_eq (by decide : a0 ≠ .x0), hs240_gp, hS, hHI,
            show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
        · simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ a1),
            getReg_setReg_ne _ _ _ _ (by decide : a2 ≠ a1), getReg_setReg_eq (by decide : a1 ≠ .x0)]; decide
        · simp only [getMem_setPC, getMem_setReg, s240]
          rw [hm1_mem_out _ (by decide) (by decide) (Or.inl (by decide)),
            hb1_mem_ne _ (by decide), hw0]
        · simp only [getMem_setPC, getMem_setReg, s240]
          rw [hm1_mem_out _ (by decide) (by decide) (Or.inl (by decide)), hb1_w1, addrHdrW1_porsLeaf idx hidx_lt]
        · exact ⟨by simp only [getMem_setPC, getMem_setReg]; exact hsk_words.1,
                 by simp only [getMem_setPC, getMem_setReg]; exact hsk_words.2⟩
        · simp only [getMem_setPC, getMem_setReg, s240]
          rw [hm1_mem_out _ (by decide) (by decide) (Or.inr (by decide)), hb1_mem_ne _ (by decide), hz32]
        · simp only [getMem_setPC, getMem_setReg, s240]
          rw [hm1_mem_out _ (by decide) (by decide) (Or.inr (by decide)), hb1_mem_ne _ (by decide), hz40]
        · simp only [getMem_setPC, getMem_setReg, s240]
          rw [hm1_mem_out _ (by decide) (by decide) (Or.inr (by decide)), hb1_mem_ne _ (by decide), hz48]
        · simp only [getMem_setPC, getMem_setReg, s240]
          rw [hm1_mem_out _ (by decide) (by decide) (Or.inr (by decide)), hb1_mem_ne _ (by decide), hz56]
      have hspec_step :
          (porsVerifyLeaves pos sorted skVals (rem' + 1) i >>= fun tail =>
            (fun r => (r.1, rem' + 1 + r.2)) <$> cont tail) =
          ((HashSpec.query qL : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
            (fun r => (r.1, qL.blocks + r.2)) <$>
              (porsVerifyLeaves pos sorted skVals rem' (i + 1) >>= fun rest =>
                (fun r => (r.1, rem' + r.2)) <$> cont ((idx, trunc128 ans) :: rest))) := by
        have hi_lt' : i < PORS_K := hi_lt
        conv_lhs => unfold porsVerifyLeaves
        dsimp only
        rw [dif_pos hi_lt']
        simp only [hashPorsLeaf, qL, idx, blocks_qPorsLeaf,
          bind_assoc, bind_map_left, map_bind, Functor.map_map, pure_bind]
        refine bind_congr fun ans => bind_congr fun rest => ?_
        congr 1; funext ⟨e, c⟩; exact Prod.ext rfl (by omega)
      have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      have hblk : qL.blocks = 1 := blocks_qPorsLeaf ..
      have hpre121 : Steps verifyImage s 121 121 s240 :=
        Steps.of_eq (Steps.trans hA1 (Steps.trans hm1 st239)) (by omega) (by omega)
      refine ((ExecMatches.of_steps (by omega : 121 ≤ fuel) hpre121
        (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * qL.blocks + (8 + (270 * rem' + maxRestCyc))) ?_).of_spec_eq hspec_step.symm).mono_cycles
        (by rw [hOQ, hblk]; omega)
      refine ExecMatches.of_hashScratch (by omega) hcodeH rfl
        (by rw [hs240_gp]; decide) (by decide) (by rw [hs240_gp]; decide)
        (by rw [hs240_gp]; decide) (by rw [hs240_gp]; decide) hqL_eq ?_
      intro ans
      set leaf := trunc128 ans
      set sH4 := ((((s240.setReg a0 (s240.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2
        (s240.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 240 + 16#64)
      set sW := writeHash sH4 ans
      have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
        simp only [sH4, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ a2),
          getReg_setReg_eq (by decide : a2 ≠ .x0), hs240_gp]; decide
      have hhS_pc : sW.pc = pcOf 245 := by simp only [sW, pc_writeHash, sH4, pc_setPC']; decide
      have hhS_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → sW.getReg r = s240.getReg r := by
        intro r h0 h1 h2 ht0; simp only [sW, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0), getReg_setReg_ne _ _ _ _ (Ne.symm h2),
          getReg_setReg_ne _ _ _ _ (Ne.symm h1), getReg_setReg_ne _ _ _ _ (Ne.symm h0)]
      have hhS_gp : sW.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        rw [hhS_keep gp (by decide) (by decide) (by decide) (by decide), hs240_gp]
      have hhS_s0 : sW.getReg s0 = pos.zeroExtend 64 := by
        rw [hhS_keep s0 (by decide) (by decide) (by decide) (by decide)]
        simp only [s240, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s2 ≠ s0),
          hm1_keep s0 (by decide) (by decide) (by decide) (by decide), hb1_s0]
      have hhS_s2 : sW.getReg s2 = BitVec.ofNat 64 (0x94 + 16 * (i + 1)) := by
        rw [hhS_keep s2 (by decide) (by decide) (by decide) (by decide)]
        simp only [s240, getReg_setPC, getReg_setReg_eq (by decide : s2 ≠ .x0)]
      have hhS_s4 : sW.getReg s4 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i) := by
        rw [hhS_keep s4 (by decide) (by decide) (by decide) (by decide)]
        simp only [s240, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s2 ≠ s4),
          hm1_keep s4 (by decide) (by decide) (by decide) (by decide), hb1_s4]
      have hhS_s5 : sW.getReg s5 = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i) := by
        rw [hhS_keep s5 (by decide) (by decide) (by decide) (by decide)]
        simp only [s240, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s2 ≠ s5),
          hm1_keep s5 (by decide) (by decide) (by decide) (by decide), hb1_s5]
      have hhS_s6 : sW.getReg s6 = BitVec.ofNat 64 (rem' + 1) := by
        rw [hhS_keep s6 (by decide) (by decide) (by decide) (by decide)]
        simp only [s240, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s2 ≠ s6),
          hm1_keep s6 (by decide) (by decide) (by decide) (by decide), hb1_s6]
      have hhS_out : Words16At sW (BitVec.ofNat 64 ADDR_HASH_OUT) leaf := by
        have h := words16At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide); rwa [hsH4_a2] at h
      have hhS_mem_out : ∀ wa : Word,
          (wa.toNat < ADDR_HASH_OUT ∨ ADDR_HASH_OUT + 32 ≤ wa.toNat) → sW.getMem wa = s240.getMem wa := by
        intro wa hdisj
        simp only [sW]; rw [getMem_writeHash_hashOut_frame hsH4_a2 hdisj]
        simp only [sH4, getMem_setPC, getMem_setReg]
      -- 5. blk_VF_A2 (`245..251`, 7 insns) -> store `leaf` to `PORS_VALS[i]`, increment ptrs, `s6 -= 1`
      have hA2 : Steps verifyImage sW 7 7 (blk_VF_A2.res.toState sW) :=
        symRun_sound blk_VF_A2 (codeAt_of_stage hst (off := 23) (len := 7) (by rw [stageFors_length]; omega)) sW hhS_pc (by
          simp only [blk_VF_A2.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hhS_gp, hhS_s5, hS, BitVec.add_zero, ← BitVec.ofNat_add]
          repeat (first | exact accessValid8_ofNat (by omega) (by omega) | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega) | constructor))
      set b2 := blk_VF_A2.res.toState sW
      have hb2_pc : b2.pc = pcOf 252 := by simp [b2, blk_VF_A2.res, E.eval, pcOf]
      have hb2_gp : b2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b2, blk_VF_A2.res, RegFile.get, E.eval, hhS_gp]
      have hb2_s0 : b2.getReg s0 = pos.zeroExtend 64 := by simp [b2, blk_VF_A2.res, RegFile.get, E.eval, hhS_s0]
      have hb2_s2 : b2.getReg s2 = BitVec.ofNat 64 (0x94 + 16 * (i + 1)) := by simp [b2, blk_VF_A2.res, RegFile.get, E.eval, hhS_s2]
      have hb2_s4 : b2.getReg s4 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (i + 1)) := by
        simp only [b2, blk_VF_A2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hhS_s4]
        exact add_ofNat_eq (c := ADDR_PORS_IDXS + 8 * (i + 1)) (by omega)
      have hb2_s5 : b2.getReg s5 = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * (i + 1)) := by
        simp only [b2, blk_VF_A2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hhS_s5]
        exact add_ofNat_eq (c := ADDR_PORS_VALS + 16 * (i + 1)) (by omega)
      have hb2_s6 : b2.getReg s6 = BitVec.ofNat 64 rem' := by
        simp only [b2, blk_VF_A2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hhS_s6]
        have h1 : (18446744073709551615#64 : Word) = signExtend12 0xFFF#12 := by decide
        rw [h1, sub1_ofNat_eq (by omega : 0 < rem' + 1), Nat.add_sub_cancel]
      have hb2_mem_ne : ∀ wa : Word,
          wa ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i) →
          wa ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i + 8) →
          b2.getMem wa = sW.getMem wa := by
        intro wa h1 h2
        apply Result.toState_getMem_frame blk_VF_A2.res sW wa
        simp only [blk_VF_A2.res, List.mem_cons, List.not_mem_nil, or_false, Addr.eval, E.eval, BinOp.eval,
          hhS_s5, BitVec.add_zero]
        rintro x (rfl | rfl)
        · simp only [Addr.eval, E.eval, BinOp.eval, hhS_s5]; rw [← BitVec.ofNat_add]; exact h2
        · simp only [Addr.eval, E.eval, BinOp.eval, hhS_s5, BitVec.add_zero]; exact h1
      have hb2_leaf : Words16At b2 (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i)) leaf := by
        have hho0 : BitVec.ofNat 64 SCRATCH_BASE + 0x180#64 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
        have hho1 : BitVec.ofNat 64 SCRATCH_BASE + 0x188#64 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
        constructor
        · simp only [b2, blk_VF_A2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hhS_gp, hhS_s5, BitVec.add_zero, hho0, ← BitVec.ofNat_add]
          rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)), if_pos trivial]
          exact hhS_out.1
        · simp only [b2, blk_VF_A2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hhS_gp, hhS_s5, hho1, if_pos rfl]
          exact hhS_out.2
      have hmem_s_b2_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN →
          b2.getMem wa = s.getMem wa := by
        intro wa hwa hlt'
        rw [hb2_mem_ne wa (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hlt'; omega)
              (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hlt'; omega),
          hhS_mem_out wa (Or.inl (by omega)),
          show s240.getMem wa = m1.getMem wa from by simp [s240, getMem_setPC, getMem_setReg],
          hm1_mem_out wa hwa (by omega) (Or.inl (by omega)),
          hb1_mem_ne wa (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hlt'; omega)]
      have hmem_s_b2_hi : ∀ {wa : Word}, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
          ADDR_PORS_IDXS ≤ wa.toNat →
          wa ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i) →
          wa ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i + 8) →
          b2.getMem wa = s.getMem wa := by
        intro wa hwa hrng hge hne0 hne1
        rw [hb2_mem_ne wa hne0 hne1,
          hhS_mem_out wa (Or.inr (by omega)),
          show s240.getMem wa = m1.getMem wa from by simp [s240, getMem_setPC, getMem_setReg],
          hm1_mem_out wa hwa hrng (Or.inr (by omega)),
          hb1_mem_ne wa (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hge; omega)]
      have hdone' : PorsNodesAt b2 0 (done ++ [(idx, leaf)]) := by
        intro j hj
        rw [List.length_append, List.length_singleton] at hj
        by_cases hjlt : j < done.length
        · rw [List.getElem_append_left hjlt]
          refine ⟨?_, ?_, ?_⟩
          · exact (hmem_s_b2_hi (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
              (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hdone j hjlt).1
          · exact (hmem_s_b2_hi (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
              (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hdone j hjlt).2.1
          · rw [add_ofNat_8]
            exact (hmem_s_b2_hi (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
              (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (by rw [← add_ofNat_8]; exact (hdone j hjlt).2.2)
        · have hji : j = i := by omega
          have heq : (done ++ [(idx, leaf)])[j]'(by omega) = (idx, leaf) := by
            rw [List.getElem_append_right (by omega)]
            simp [show j - done.length = 0 by omega]
          rw [heq, hji, Nat.zero_add]
          refine ⟨?_, hb2_leaf⟩
          exact (hmem_s_b2_hi (by rw [toNat_ofNat64_lt (by omega)]; omega)
            (by rw [toNat_ofNat64_lt (by omega)]; omega)
            (by rw [toNat_ofNat64_lt (by omega)]; omega)
            (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
            (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans hidx_mem
      -- 6. Branch at `252`: `bne s6 zero (rel13 252 233)`
      cases rem' with
      | zero =>
          have st252 : Steps verifyImage b2 1 1 (b2.setPC (pcOf 253)) :=
            (step_bne_not_taken (fetch_stage_at hst (off := 30) (by rfl) (decode_bne _ _ _ (by decide)) hb2_pc)
              (by rw [hb2_s6, getReg_zero])).of_state_eq
              (by rw [hb2_pc, show pcOf 252 + 4#64 = pcOf 253 by decide])
          have htail : Steps verifyImage sW 8 8 (b2.setPC (pcOf 253)) :=
            Steps.of_eq (Steps.trans hA2 st252) (by omega) (by omega)
          have hspec_base :
              (porsVerifyLeaves pos sorted skVals 0 (i + 1) >>= fun rest =>
                (fun r => (r.1, 0 + r.2)) <$> cont ((idx, leaf) :: rest)) =
              cont [(idx, leaf)] := by
            simp [porsVerifyLeaves]
          refine ((ExecMatches.of_steps (by omega : 8 ≤ fuel - 121 - 5) htail
            (maxCyc := maxRestCyc) ?_).of_spec_eq hspec_base.symm).mono_cycles (by omega)
          have hfst1 : ([(idx, leaf)]).map Prod.fst = (sorted.drop i).take 1 := by
            have hget : idx = sorted[i]'(by omega) := by
              simp [idx, List.getD_eq_getElem?_getD, show i < sorted.length by omega]
            rw [List.map_cons, List.map_nil, hget, List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
          exact hcont [(idx, leaf)] (b2.setPC (pcOf 253)) (fuel - 121 - 5 - 8) hfst1 (by omega) rfl
            (by simp [getReg_setPC, hb2_gp]) (by simp [getReg_setPC, hb2_s0])
            (by simp [getReg_setPC, hb2_s2, show 0x94 + 16 * (i + 1) = 0x124 by omega])
            (porsNodesAt_of_mem_eq hdone' (fun _ _ => getMem_setPC ..) (fun _ _ => getMem_setPC ..)
              (fun _ _ => getMem_setPC ..))
            (fun wa hwa hlt' => by rw [getMem_setPC]; exact hmem_s_b2_lt wa hwa hlt')
      | succ rem'' =>
          have st252 : Steps verifyImage b2 1 1 (b2.setPC (pcOf 233)) :=
            (step_bne_taken (fetch_stage_at hst (off := 30) (by rfl) (decode_bne _ _ _ (by decide)) hb2_pc)
              (by rw [hb2_s6, getReg_zero]; exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).of_state_eq
              (by rw [hb2_pc, show pcOf 252 + signExtend13 (rel13 252 233) = pcOf 233 by decide])
          have htail : Steps verifyImage sW 8 8 (b2.setPC (pcOf 233)) :=
            Steps.of_eq (Steps.trans hA2 st252) (by omega) (by omega)
          refine ExecMatches.of_steps (by omega : 8 ≤ fuel - 121 - 5) htail ?_
          have hhi_eq : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN + 64 →
              (wa.toNat < ADDR_HASH_IN + 8 ∨ ADDR_HASH_IN + 32 ≤ wa.toNat) →
              (b2.setPC (pcOf 233)).getMem wa = s.getMem wa := by
            intro wa hwa hlt64 hdisj
            rw [getMem_setPC,
              hb2_mem_ne wa (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hlt64; omega)
                (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hlt64; omega),
              hhS_mem_out wa (Or.inl (by omega)),
              show s240.getMem wa = m1.getMem wa from by simp [s240, getMem_setPC, getMem_setReg],
              hm1_mem_out wa hwa (by omega) (by rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr h),
              hb1_mem_ne wa (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hdisj; omega)]
          refine ih (i + 1) (done ++ [(idx, leaf)]) (fuel - 121 - 5 - 8) maxRestCyc (b2.setPC (pcOf 233))
            (by omega) (by omega) (by simp [hdone_len]) (by omega) rfl
            (by rw [getReg_setPC, hb2_gp]) (by rw [getReg_setPC, hb2_s0])
            (by rw [getReg_setPC, hb2_s2]) (by rw [getReg_setPC, hb2_s4])
            (by rw [getReg_setPC, hb2_s5]) (by rw [getReg_setPC, hb2_s6])
            (by rw [hhi_eq _ (by decide) (by decide) (Or.inl (by decide)), hw0])
            (by rw [hhi_eq _ (by decide) (by decide) (Or.inr (by decide)), hz32])
            (by rw [hhi_eq _ (by decide) (by decide) (Or.inr (by decide)), hz40])
            (by rw [hhi_eq _ (by decide) (by decide) (Or.inr (by decide)), hz48])
            (by rw [hhi_eq _ (by decide) (by decide) (Or.inr (by decide)), hz56])
            ⟨hidxs.1, fun m => by
              have hm := m.isLt
              rw [getMem_setPC]
              exact (hmem_s_b2_hi (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hidxs.2 m)⟩
            (porsNodesAt_of_mem_eq hdone' (fun _ _ => getMem_setPC ..) (fun _ _ => getMem_setPC ..)
              (fun _ _ => getMem_setPC ..))
            (fun t k hk => by
              have hlt' : (BitVec.ofNat 64 (0x94 + 16 * t.val) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
                have := t.isLt; rw [add_word_ofNat_mod _ _ (by omega)]; omega
              rw [getByte_eq_of_getMem_lt (s1 := b2.setPC (pcOf 233)) (s2 := s) hlt' (fun wa hwa hltw => by rw [getMem_setPC]; exact hmem_s_b2_lt wa hwa hltw)]
              exact hsk t k hk)
            (fun rest => cont ((idx, leaf) :: rest)) ?_
          intro rest s' fuel' hrest_fst hf' hpc' hgp' hs0' hs2' hnodes' hmem'
          have hcat : done ++ (idx, leaf) :: rest = (done ++ [(idx, leaf)]) ++ rest := (List.append_assoc done [(idx, leaf)] rest).symm
          have hfst_succ : ((idx, leaf) :: rest).map Prod.fst = (sorted.drop i).take (rem'' + 1 + 1) := by
            have hget : idx = sorted[i]'(by omega) := by
              simp [idx, List.getD_eq_getElem?_getD, show i < sorted.length by omega]
            conv_rhs => rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
            rw [List.map_cons, hrest_fst, hget]
          have hfuel_out : fuel - 270 * (rem'' + 1 + 1) ≤ fuel' := by
            simp only [Nat.sub_sub] at hf'
            have hle : 121 + 5 + 8 + 270 * (rem'' + 1) ≤ 270 * (rem'' + 1 + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (121 + 5 + 8)]
              exact Nat.add_le_add_left (by decide) _
            exact Nat.le_trans (Nat.sub_le_sub_left hle fuel) hf'
          exact hcont ((idx, leaf) :: rest) s' fuel' hfst_succ hfuel_out hpc' hgp' hs0' hs2'
            (by rw [hcat]; exact hnodes')
            (fun wa hwa hltw => by rw [hmem' wa hwa hltw, getMem_setPC]; exact hmem_s_b2_lt wa hwa hltw)

/-! ### 4. Phase B (`idx 263..329`): Octopus inner step (`porsVerifyStep`) and 17-level climb (`porsVerifyClimb`) -/

set_option maxHeartbeats 800000 in
private theorem exec_stageFors_innerLoop
    {pos : BitVec 44} {height : Nat} {auth : Fin PORS_MAX_AUTH → Bytes 16}
    (hheight_pos : 1 ≤ height) (hheight_le : height ≤ 17) :
    ∀ (n : Nat) (rem done : List (Nat × Bytes 16)) (inIdx outIdx curLen authIdx : Nat)
      (fuel maxRestCyc : Nat) (s : MachineState),
      rem.length ≤ n → rem ≠ [] →
      outIdx ≤ inIdx → inIdx + rem.length = curLen → curLen ≤ 9 →
      done.length = outIdx →
      (∀ p ∈ rem, p.1 < 2 ^ 17) →
      authIdx + (octStep (rem.map Prod.fst)).2.length ≤ PORS_MAX_AUTH →
      300 * (octStep (rem.map Prod.fst)).1.length ≤ fuel →
      s.pc = pcOf 263 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s0 = pos.zeroExtend 64 →
      s.getReg s1 = BitVec.ofNat 64 height →
      s.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * authIdx) →
      s.getReg s3 = BitVec.ofNat 64 curLen →
      s.getReg s4 = BitVec.ofNat 64 inIdx →
      s.getReg s5 = BitVec.ofNat 64 outIdx →
      s.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - authIdx) →
      s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_PORS_NODE 0#8 (pos48 pos) →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
      PorsNodesAt s 0 done →
      PorsNodesAt s inIdx rem →
      (∀ j : Fin PORS_MAX_AUTH, BytesAt s (BitVec.ofNat 64 (0x124 + 16 * j.val)) (auth j)) →
      ∀ (cont : List (Nat × Bytes 16) → Nat → OracleComp HashSpec (Exit × Nat)),
      (∀ (tail : List (Nat × Bytes 16)) (authIdx' : Nat) (s' : MachineState) (fuel' : Nat),
        tail.map Prod.fst = (octStep (rem.map Prod.fst)).1 →
        authIdx' = authIdx + (octStep (rem.map Prod.fst)).2.length →
        fuel - 300 * (octStep (rem.map Prod.fst)).1.length ≤ fuel' →
        s'.pc = pcOf 326 →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s0 = pos.zeroExtend 64 →
        s'.getReg s1 = BitVec.ofNat 64 height →
        s'.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * authIdx') →
        s'.getReg s5 = BitVec.ofNat 64 (outIdx + tail.length) →
        s'.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - authIdx') →
        s'.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_PORS_NODE 0#8 (pos48 pos) →
        s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
        s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
        PorsNodesAt s' 0 (done ++ tail) →
        (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → s'.getMem wa = s.getMem wa) →
        ExecMatches verifyImage fuel' s' (cont tail authIdx') maxRestCyc) →
      ExecMatches verifyImage fuel s
        (porsVerifyStep pos height auth rem authIdx >>= fun (tail, authIdx', c) =>
          (fun r => (r.1, c + r.2)) <$> cont tail authIdx')
        (300 * (octStep (rem.map Prod.fst)).1.length + maxRestCyc) := by
  intro n
  induction n with
  | zero =>
      intro rem _ _ _ _ _ _ _ _ hle hne
      cases rem with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hle
  | succ n' ih =>
      intro rem done inIdx outIdx curLen authIdx fuel maxRestCyc s
        hlen hne hout_le hsum hcur_le hdone_len hrem_lt hauth_le hfuel
        hpc hgp hs0 hs1 hs2 hs3 hs4 hs5 hs8 hw0 hz48 hz56 hdone hrem hauth cont hcont
      have hst := codeAt_verify_stageFors
      have hS : SCRATCH_BASE = 0x2000 := rfl
      have hHI : ADDR_HASH_IN = 0x2000 := rfl
      have hHO : ADDR_HASH_OUT = 0x2180 := rfl
      have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
      have hPV : ADDR_PORS_VALS = 0x2480 := rfl
      have hMA : PORS_MAX_AUTH = 94 := rfl
      have hM : MEMORY_BYTES = 2 ^ 24 := rfl
      rcases rem with _ | ⟨⟨x, vx⟩, remTail⟩
      · exact absurd rfl hne
      have hx_lt : x < 2 ^ 17 := hrem_lt (x, vx) List.mem_cons_self
      -- 1. blk_VF_I0 (`263..268`, 6 insns) -> `pcOf 269`
      have hI0_addr : ((BitVec.ofNat 64 inIdx <<< 3) + BitVec.ofNat 64 SCRATCH_BASE) + 0x420#64 =
          BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * inIdx) := by
        rw [shl_ofNat (n := inIdx) (k := 3) (by omega), hS, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hI0 : Steps verifyImage s 6 6 (blk_VF_I0.res.toState s) :=
        symRun_sound blk_VF_I0 (codeAt_of_stage hst (off := 41) (len := 6) (by rw [stageFors_length]; omega)) s hpc (by
          simp only [blk_VF_I0.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs4, hgp, show (3#64 : Word).toNat % 64 = 3 by decide]
          rw [hI0_addr]
          exact accessValid8_ofNat (by omega) (by omega))
      set bI0 := blk_VF_I0.res.toState s
      have hbI0_pc : bI0.pc = pcOf 269 := by simp [bI0, blk_VF_I0.res, E.eval, pcOf]
      have hbI0_gp : bI0.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [bI0, blk_VF_I0.res, RegFile.get, E.eval, hgp]
      have hbI0_s0 : bI0.getReg s0 = pos.zeroExtend 64 := by simp [bI0, blk_VF_I0.res, RegFile.get, E.eval, hs0]
      have hbI0_s1 : bI0.getReg s1 = BitVec.ofNat 64 height := by simp [bI0, blk_VF_I0.res, RegFile.get, E.eval, hs1]
      have hbI0_s2 : bI0.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * authIdx) := by simp [bI0, blk_VF_I0.res, RegFile.get, E.eval, hs2]
      have hbI0_s3 : bI0.getReg s3 = BitVec.ofNat 64 curLen := by simp [bI0, blk_VF_I0.res, RegFile.get, E.eval, hs3]
      have hbI0_s4 : bI0.getReg s4 = BitVec.ofNat 64 inIdx := by simp [bI0, blk_VF_I0.res, RegFile.get, E.eval, hs4]
      have hbI0_s5 : bI0.getReg s5 = BitVec.ofNat 64 outIdx := by simp [bI0, blk_VF_I0.res, RegFile.get, E.eval, hs5]
      have hbI0_s8 : bI0.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - authIdx) := by simp [bI0, blk_VF_I0.res, RegFile.get, E.eval, hs8]
      have hbI0_t0 : bI0.getReg t0 = BitVec.ofNat 64 (SCRATCH_BASE + 8 * inIdx) := by
        simp only [bI0, blk_VF_I0.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
          hs4, hgp, show (3#64 : Word).toNat % 64 = 3 by decide]
        rw [shl_ofNat (n := inIdx) (k := 3) (by omega)]
        exact add_ofNat_eq (c := SCRATCH_BASE + 8 * inIdx) (by omega)
      have hbI0_t1 : bI0.getReg t1 = BitVec.ofNat 64 (SCRATCH_BASE + 16 * inIdx) := by
        simp only [bI0, blk_VF_I0.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
          hs4, hgp, show (4#64 : Word).toNat % 64 = 4 by decide]
        rw [shl_ofNat (n := inIdx) (k := 4) (by omega)]
        exact add_ofNat_eq (c := SCRATCH_BASE + 16 * inIdx) (by omega)
      have hbI0_s6 : bI0.getReg s6 = BitVec.ofNat 64 x := by
        simp only [bI0, blk_VF_I0.res, Result.toState_getReg, RegFile.get, Addr.eval, E.eval, BinOp.eval,
          hs4, hgp, show (3#64 : Word).toNat % 64 = 3 by decide]
        rw [hI0_addr]
        have h0 := (hrem 0 (by simp)).1; simp only [Nat.add_zero] at h0; exact h0
      have hbI0_t2 : bI0.getReg t2 = BitVec.ofNat 64 (x % 2) := by
        simp only [bI0, blk_VF_I0.res, Result.toState_getReg, RegFile.get, Addr.eval, E.eval, BinOp.eval,
          hs4, hgp, show (3#64 : Word).toNat % 64 = 3 by decide]
        rw [hI0_addr]
        have hx0 : s.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * inIdx)) = BitVec.ofNat 64 x := by have h0 := (hrem 0 (by simp)).1; simp only [Nat.add_zero] at h0; exact h0
        rw [hx0, and1_ofNat (by omega)]
      have hbI0_mem : ∀ wa, bI0.getMem wa = s.getMem wa := fun _ => rfl
      -- Shared continuation from `doHash` (`pcOf 306`) after left/right are in `HASH_IN+16..48`
      have hdoHash : ∀ (s306 : MachineState) (fuel306 : Nat) (nextRem : List (Nat × Bytes 16))
          (nextInIdx nextAuthIdx : Nat) (leftV rightV : Bytes 16),
          nextRem.length ≤ n' →
          outIdx + 1 ≤ nextInIdx → nextInIdx + nextRem.length = curLen →
          nextAuthIdx + (octStep (nextRem.map Prod.fst)).2.length ≤ PORS_MAX_AUTH →
          300 * (octStep (nextRem.map Prod.fst)).1.length + 150 ≤ fuel306 →
          s306.pc = pcOf 306 →
          s306.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
          s306.getReg s0 = pos.zeroExtend 64 →
          s306.getReg s1 = BitVec.ofNat 64 height →
          s306.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * nextAuthIdx) →
          s306.getReg s3 = BitVec.ofNat 64 curLen →
          s306.getReg s4 = BitVec.ofNat 64 nextInIdx →
          s306.getReg s5 = BitVec.ofNat 64 outIdx →
          s306.getReg s6 = BitVec.ofNat 64 x →
          s306.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - nextAuthIdx) →
          s306.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_PORS_NODE 0#8 (pos48 pos) →
          Words16At s306 (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) leftV →
          Words16At s306 (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) rightV →
          s306.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
          s306.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
          PorsNodesAt s306 0 done →
          PorsNodesAt s306 nextInIdx nextRem →
          (∀ p ∈ nextRem, p.1 < 2 ^ 17) →
          (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → s306.getMem wa = s.getMem wa) →
          (octStep (((x, vx) :: remTail).map Prod.fst)).1 = x / 2 :: (octStep (nextRem.map Prod.fst)).1 →
          nextAuthIdx + (octStep (nextRem.map Prod.fst)).2.length =
            authIdx + (octStep (((x, vx) :: remTail).map Prod.fst)).2.length →
          (fuel - 300 * (octStep (((x, vx) :: remTail).map Prod.fst)).1.length ≤
            fuel306 - 20 - 300 * (octStep (nextRem.map Prod.fst)).1.length) →
          ExecMatches verifyImage fuel306 s306
            (hashPorsNode pos height (x / 2) leftV rightV >>= fun parent =>
              porsVerifyStep pos height auth nextRem nextAuthIdx >>= fun (ps, authIdx', c) =>
                (fun r => (r.1, (c + 1) + r.2)) <$> cont ((x / 2, parent) :: ps) authIdx')
            (150 + 300 * (octStep (nextRem.map Prod.fst)).1.length + maxRestCyc) := by
        intro s306 fuel306 nextRem nextInIdx nextAuthIdx leftV rightV
          hnr_len hout1_le hnsum hnauth_le hfuel306
          hpc306 hgp306 hs0_306 hs1_306 hs2_306 hs3_306 hs4_306 hs5_306 hs6_306 hs8_306
          hw0_306 hL306 hR306 hz48_306 hz56_306 hdone306 hrem306 hnr_lt hmem306_lt
          hoct1_eq hoct2_eq hfuel_link
        -- A. blk_VF_DH (`306..309`, 4 insns) -> `pcOf 310`
        have hDH : Steps verifyImage s306 4 4 (blk_VF_DH.res.toState s306) :=
          symRun_sound blk_VF_DH (codeAt_of_stage hst (off := 84) (len := 4) (by rw [stageFors_length]; omega)) s306 hpc306 (by
            simp only [blk_VF_DH.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp306, hS]
            rw [← BitVec.ofNat_add]
            exact accessValid8_ofNat (by omega) (by omega))
        set bDH := blk_VF_DH.res.toState s306
        have hbDH_pc : bDH.pc = pcOf 310 := by simp [bDH, blk_VF_DH.res, E.eval, pcOf]
        have hbDH_gp : bDH.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [bDH, blk_VF_DH.res, RegFile.get, E.eval, hgp306]
        have hbDH_s0 : bDH.getReg s0 = pos.zeroExtend 64 := by simp [bDH, blk_VF_DH.res, RegFile.get, E.eval, hs0_306]
        have hbDH_s1 : bDH.getReg s1 = BitVec.ofNat 64 height := by simp [bDH, blk_VF_DH.res, RegFile.get, E.eval, hs1_306]
        have hbDH_s2 : bDH.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * nextAuthIdx) := by simp [bDH, blk_VF_DH.res, RegFile.get, E.eval, hs2_306]
        have hbDH_s3 : bDH.getReg s3 = BitVec.ofNat 64 curLen := by simp [bDH, blk_VF_DH.res, RegFile.get, E.eval, hs3_306]
        have hbDH_s4 : bDH.getReg s4 = BitVec.ofNat 64 nextInIdx := by simp [bDH, blk_VF_DH.res, RegFile.get, E.eval, hs4_306]
        have hbDH_s5 : bDH.getReg s5 = BitVec.ofNat 64 outIdx := by simp [bDH, blk_VF_DH.res, RegFile.get, E.eval, hs5_306]
        have hbDH_s6 : bDH.getReg s6 = BitVec.ofNat 64 (x / 2) := by
          simp only [bDH, blk_VF_DH.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
            hs6_306, show (1#64 : Word).toNat % 64 = 1 by decide]
          exact shr1_ofNat (by omega)
        have hbDH_s8 : bDH.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - nextAuthIdx) := by simp [bDH, blk_VF_DH.res, RegFile.get, E.eval, hs8_306]
        have hbDH_mem_ne : ∀ wa : Word, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) → bDH.getMem wa = s306.getMem wa := by
          intro wa hne
          apply Result.toState_getMem_frame blk_VF_DH.res s306 wa
          simp only [blk_VF_DH.res, List.mem_singleton, forall_eq, Addr.eval, E.eval, BinOp.eval, hgp306, hS, hHI]
          rw [← BitVec.ofNat_add]; exact hne
        have hbDH_w1 : bDH.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) =
            addrHdrW1 (addr16 height) (addr16 (x / 2)) 0#16 0#16 := by
          simp only [bDH, blk_VF_DH.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hgp306, hs1_306, hs6_306, hS, hHI, ← BitVec.ofNat_add, ite_true,
            show (1#64 : Word).toNat % 64 = 1 by decide, show (16#64 : Word).toNat % 64 = 16 by decide]
          rw [shr1_ofNat (by omega)]
          exact addrHdrW1_porsNode_eq (by omega) (by omega)
        -- B. hashScratch 0 64 0x180 at `310..314` (`qPorsNode`)
        have hcodeH : CodeAt verifyImage (pcOf 310) (hashScratch 0#12 64#12 0x180#12) := by
          have h := codeAt_of_stage hst (off := 88) (len := 5) (by rw [stageFors_length]; omega)
          have hpc' : pcOf (IDX_FORS + 88) = pcOf 310 := rfl
          rw [hpc'] at h
          have hdrop : (stageFors.drop 88).take 5 = hashScratch 0#12 64#12 0x180#12 := by
            simp [stageFors, hashScratch]
          rwa [hdrop] at h
        set qN := qPorsNode (pos48 pos) (addr16 height) (addr16 (x / 2)) leftV rightV
        have hqN_eq : hashInput (((((bDH.setReg a0 (bDH.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2
            (bDH.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 310 + 16#64)) = qN := by
          apply hashInput_qPorsNode
          · simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ a0),
              getReg_setReg_ne _ _ _ _ (by decide : a2 ≠ a0), getReg_setReg_ne _ _ _ _ (by decide : a1 ≠ a0),
              getReg_setReg_eq (by decide : a0 ≠ .x0), hbDH_gp, hS, hHI,
              show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
          · simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ a1),
              getReg_setReg_ne _ _ _ _ (by decide : a2 ≠ a1), getReg_setReg_eq (by decide : a1 ≠ .x0)]; decide
          · simp only [getMem_setPC, getMem_setReg]; rw [hbDH_mem_ne _ (by decide), hw0_306]
          · simp only [getMem_setPC, getMem_setReg]; exact hbDH_w1
          · exact ⟨by simp only [getMem_setPC, getMem_setReg]; rw [hbDH_mem_ne _ (by decide)]; exact hL306.1,
                   by simp only [getMem_setPC, getMem_setReg]
                      rw [← BitVec.ofNat_add, hbDH_mem_ne _ (by decide),
                        BitVec.ofNat_add]; exact hL306.2⟩
          · exact ⟨by simp only [getMem_setPC, getMem_setReg]; rw [hbDH_mem_ne _ (by decide)]; exact hR306.1,
                   by simp only [getMem_setPC, getMem_setReg]
                      rw [← BitVec.ofNat_add, hbDH_mem_ne _ (by decide),
                        BitVec.ofNat_add]; exact hR306.2⟩
          · simp only [getMem_setPC, getMem_setReg]; rw [hbDH_mem_ne _ (by decide), hz48_306]
          · simp only [getMem_setPC, getMem_setReg]; rw [hbDH_mem_ne _ (by decide), hz56_306]
        have hspec_bind :
            (hashPorsNode pos height (x / 2) leftV rightV >>= fun parent =>
              porsVerifyStep pos height auth nextRem nextAuthIdx >>= fun (ps, authIdx', c) =>
                (fun r => (r.1, (c + 1) + r.2)) <$> cont ((x / 2, parent) :: ps) authIdx') =
            ((HashSpec.query qN : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
              (fun r => (r.1, qN.blocks + r.2)) <$>
                (porsVerifyStep pos height auth nextRem nextAuthIdx >>= fun (ps, authIdx', c) =>
                  (fun r => (r.1, c + r.2)) <$> cont ((x / 2, trunc128 ans) :: ps) authIdx')) := by
          simp only [hashPorsNode, qN, blocks_qPorsNode, bind_assoc, bind_map_left, map_bind, Functor.map_map]
          refine bind_congr fun ans => bind_congr fun ⟨ps, authIdx', c⟩ => ?_
          congr 1; funext ⟨e, c'⟩; exact Prod.ext rfl (by omega)
        have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
        have hblk : qN.blocks = 1 := blocks_qPorsNode ..
        refine ((ExecMatches.of_steps (by omega : 4 ≤ fuel306) hDH
          (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * qN.blocks +
            (11 + (300 * (octStep (nextRem.map Prod.fst)).1.length + maxRestCyc))) ?_).of_spec_eq hspec_bind.symm).mono_cycles
          (by rw [hOQ, hblk]; omega)
        refine ExecMatches.of_hashScratch (by omega) hcodeH hbDH_pc
          (by rw [hbDH_gp]; decide) (by decide) (by rw [hbDH_gp]; decide)
          (by rw [hbDH_gp]; decide) (by rw [hbDH_gp]; decide) hqN_eq ?_
        intro ans
        set parent := trunc128 ans
        set sH4 := ((((bDH.setReg a0 (bDH.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2
          (bDH.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 310 + 16#64)
        set sW := writeHash sH4 ans
        have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
          simp only [sH4, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ a2),
            getReg_setReg_eq (by decide : a2 ≠ .x0), hbDH_gp]; decide
        have hhS_pc : sW.pc = pcOf 315 := by simp only [sW, pc_writeHash, sH4, pc_setPC']; decide
        have hhS_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → sW.getReg r = bDH.getReg r := by
          intro r h0 h1 h2 ht0; simp only [sW, getReg_writeHash, sH4, getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0), getReg_setReg_ne _ _ _ _ (Ne.symm h2),
            getReg_setReg_ne _ _ _ _ (Ne.symm h1), getReg_setReg_ne _ _ _ _ (Ne.symm h0)]
        have hhS_gp : sW.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hhS_keep gp (by decide) (by decide) (by decide) (by decide), hbDH_gp]
        have hhS_s0 : sW.getReg s0 = pos.zeroExtend 64 := by rw [hhS_keep s0 (by decide) (by decide) (by decide) (by decide), hbDH_s0]
        have hhS_s1 : sW.getReg s1 = BitVec.ofNat 64 height := by rw [hhS_keep s1 (by decide) (by decide) (by decide) (by decide), hbDH_s1]
        have hhS_s2 : sW.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * nextAuthIdx) := by rw [hhS_keep s2 (by decide) (by decide) (by decide) (by decide), hbDH_s2]
        have hhS_s3 : sW.getReg s3 = BitVec.ofNat 64 curLen := by rw [hhS_keep s3 (by decide) (by decide) (by decide) (by decide), hbDH_s3]
        have hhS_s4 : sW.getReg s4 = BitVec.ofNat 64 nextInIdx := by rw [hhS_keep s4 (by decide) (by decide) (by decide) (by decide), hbDH_s4]
        have hhS_s5 : sW.getReg s5 = BitVec.ofNat 64 outIdx := by rw [hhS_keep s5 (by decide) (by decide) (by decide) (by decide), hbDH_s5]
        have hhS_s6 : sW.getReg s6 = BitVec.ofNat 64 (x / 2) := by rw [hhS_keep s6 (by decide) (by decide) (by decide) (by decide), hbDH_s6]
        have hhS_s8 : sW.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - nextAuthIdx) := by rw [hhS_keep s8 (by decide) (by decide) (by decide) (by decide), hbDH_s8]
        have hhS_out : Words16At sW (BitVec.ofNat 64 ADDR_HASH_OUT) parent := by
          have h := words16At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide); rwa [hsH4_a2] at h
        have hhS_mem_out : ∀ wa : Word,
            (wa.toNat < ADDR_HASH_OUT ∨ ADDR_HASH_OUT + 32 ≤ wa.toNat) → sW.getMem wa = bDH.getMem wa := by
          intro wa hdisj; simp only [sW]; rw [getMem_writeHash_hashOut_frame hsH4_a2 hdisj]
          simp only [sH4, getMem_setPC, getMem_setReg]
        -- C. blk_VF_ST (`315..324`, 10 insns) -> write `PORS_IDXS[outIdx]` and `PORS_VALS[outIdx]`, `s5 += 1`
        have hST_idxA : ((BitVec.ofNat 64 outIdx <<< 3) + BitVec.ofNat 64 SCRATCH_BASE) + 0x420#64 =
            BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * outIdx) := by
          rw [shl_ofNat (n := outIdx) (k := 3) (by omega), hS, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have hST_val0A : ((BitVec.ofNat 64 outIdx <<< 4) + BitVec.ofNat 64 SCRATCH_BASE) + 0x480#64 =
            BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * outIdx) := by
          rw [shl_ofNat (n := outIdx) (k := 4) (by omega), hS, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have hST_val1A : ((BitVec.ofNat 64 outIdx <<< 4) + BitVec.ofNat 64 SCRATCH_BASE) + 0x488#64 =
            BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * outIdx + 8) := by
          rw [shl_ofNat (n := outIdx) (k := 4) (by omega), hS, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have hho0 : BitVec.ofNat 64 SCRATCH_BASE + 0x180#64 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
        have hho1 : BitVec.ofNat 64 SCRATCH_BASE + 0x188#64 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
        have hST : Steps verifyImage sW 10 10 (blk_VF_ST.res.toState sW) :=
          symRun_sound blk_VF_ST (codeAt_of_stage hst (off := 93) (len := 10) (by rw [stageFors_length]; omega)) sW hhS_pc (by
            simp only [blk_VF_ST.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hhS_gp, hhS_s5,
              show (3#64 : Word).toNat % 64 = 3 by decide, show (4#64 : Word).toNat % 64 = 4 by decide]
            rw [hST_idxA, hST_val0A, hST_val1A, hho0, hho1, add_ofNat_8]
            repeat (first | exact accessValid8_ofNat (by omega) (by omega) | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega) | constructor))
        set bST := blk_VF_ST.res.toState sW
        have hbST_pc : bST.pc = pcOf 325 := by simp [bST, blk_VF_ST.res, E.eval, pcOf]
        have hbST_gp : bST.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [bST, blk_VF_ST.res, RegFile.get, E.eval, hhS_gp]
        have hbST_s0 : bST.getReg s0 = pos.zeroExtend 64 := by simp [bST, blk_VF_ST.res, RegFile.get, E.eval, hhS_s0]
        have hbST_s1 : bST.getReg s1 = BitVec.ofNat 64 height := by simp [bST, blk_VF_ST.res, RegFile.get, E.eval, hhS_s1]
        have hbST_s2 : bST.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * nextAuthIdx) := by simp [bST, blk_VF_ST.res, RegFile.get, E.eval, hhS_s2]
        have hbST_s3 : bST.getReg s3 = BitVec.ofNat 64 curLen := by simp [bST, blk_VF_ST.res, RegFile.get, E.eval, hhS_s3]
        have hbST_s4 : bST.getReg s4 = BitVec.ofNat 64 nextInIdx := by simp [bST, blk_VF_ST.res, RegFile.get, E.eval, hhS_s4]
        have hbST_s5 : bST.getReg s5 = BitVec.ofNat 64 (outIdx + 1) := by
          simp only [bST, blk_VF_ST.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hhS_s5]
          exact add_ofNat_eq (c := outIdx + 1) (by omega)
        have hbST_s8 : bST.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - nextAuthIdx) := by simp [bST, blk_VF_ST.res, RegFile.get, E.eval, hhS_s8]
        have hbST_mem_ne : ∀ wa : Word,
            wa ≠ BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * outIdx) →
            wa ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * outIdx) →
            wa ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * outIdx + 8) →
            bST.getMem wa = sW.getMem wa := by
          intro wa h1 h2 h3
          apply Result.toState_getMem_frame blk_VF_ST.res sW wa
          simp only [blk_VF_ST.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl | rfl)
          · simp only [Addr.eval, E.eval, BinOp.eval, hhS_gp, hhS_s5, show (4#64 : Word).toNat % 64 = 4 by decide]
            rw [hST_val1A]; exact h3
          · simp only [Addr.eval, E.eval, BinOp.eval, hhS_gp, hhS_s5, show (4#64 : Word).toNat % 64 = 4 by decide]
            rw [hST_val0A]; exact h2
          · simp only [Addr.eval, E.eval, BinOp.eval, hhS_gp, hhS_s5, show (3#64 : Word).toNat % 64 = 3 by decide]
            rw [hST_idxA]; exact h1
        have hbST_idx_new : bST.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * outIdx)) = BitVec.ofNat 64 (x / 2) := by
          simp only [bST, blk_VF_ST.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hhS_gp, hhS_s5, hhS_s6,
            show (3#64 : Word).toNat % 64 = 3 by decide, show (4#64 : Word).toNat % 64 = 4 by decide]
          rw [hST_val1A, hST_val0A, hST_idxA,
            if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)), if_pos rfl]
        have hbST_val_new : Words16At bST (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * outIdx)) parent := by
          constructor
          · simp only [bST, blk_VF_ST.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              hhS_gp, hhS_s5, show (4#64 : Word).toNat % 64 = 4 by decide]
            rw [hST_val1A, hST_val0A, hho0,
              if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)), if_pos rfl]
            exact hhS_out.1
          · rw [← BitVec.ofNat_add]
            simp only [bST, blk_VF_ST.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              hhS_gp, hhS_s5, show (4#64 : Word).toNat % 64 = 4 by decide]
            rw [hST_val1A, hho1, if_pos rfl]
            exact hhS_out.2
        have hmem_306_ST : ∀ {wa : Word},
            wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) →
            (wa.toNat < ADDR_HASH_OUT ∨ ADDR_HASH_OUT + 32 ≤ wa.toNat) →
            wa ≠ BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * outIdx) →
            wa ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * outIdx) →
            wa ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * outIdx + 8) →
            bST.getMem wa = s306.getMem wa := by
          intro wa hne8 hdisj h1 h2 h3
          rw [hbST_mem_ne wa h1 h2 h3, hhS_mem_out wa hdisj, hbDH_mem_ne wa hne8]
        have hmem_ST_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN →
            bST.getMem wa = s.getMem wa := by
          intro wa hwa hltw
          rw [hmem_306_ST (wa := wa)
            (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
            (Or.inl (by omega))
            (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
            (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
            (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)]
          exact hmem306_lt wa hwa hltw
        have hdone_ST : PorsNodesAt bST 0 (done ++ [(x / 2, parent)]) := by
          intro j hj
          rw [List.length_append, List.length_singleton] at hj
          by_cases hjlt : j < done.length
          · rw [List.getElem_append_left hjlt]
            refine ⟨?_, ?_, ?_⟩
            · exact (hmem_306_ST (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hdone306 j hjlt).1
            · exact (hmem_306_ST (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hdone306 j hjlt).2.1
            · rw [add_ofNat_8]
              exact (hmem_306_ST (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (by rw [← add_ofNat_8]; exact (hdone306 j hjlt).2.2)
          · have hjo : j = outIdx := by omega
            have heq : (done ++ [(x / 2, parent)])[j]'(by omega) = (x / 2, parent) := by
              rw [List.getElem_append_right (by omega)]
              simp [show j - done.length = 0 by omega]
            rw [heq, hjo, Nat.zero_add]
            exact ⟨hbST_idx_new, hbST_val_new⟩
        -- D. Branch at `325`: `bltu s4 s3 (rel13 325 263)`
        cases hnr_eq : nextRem with
        | nil =>
            have hni_eq : nextInIdx = curLen := by rw [hnr_eq] at hnsum; simpa using hnsum
            have st325 : Steps verifyImage bST 1 1 (bST.setPC (pcOf 326)) :=
              (step_bltu_not_taken (fetch_stage_at hst (off := 103) (by rfl) (decode_bltu _ _ _ (by decide)) hbST_pc)
                (by rw [hbST_s4, hbST_s3, hni_eq, BitVec.ult_eq_decide]; simp)).of_state_eq
                (by rw [hbST_pc, show pcOf 325 + 4#64 = pcOf 326 by decide])
            have htail11 : Steps verifyImage sW 11 11 (bST.setPC (pcOf 326)) :=
              Steps.of_eq (Steps.trans hST st325) (by omega) (by omega)
            have hspec_nil :
                (porsVerifyStep pos height auth [] nextAuthIdx >>= fun (ps, authIdx', c) =>
                  (fun r => (r.1, c + r.2)) <$> cont ((x / 2, parent) :: ps) authIdx') =
                cont [(x / 2, parent)] nextAuthIdx := by
              simp [porsVerifyStep]
            refine (ExecMatches.of_steps (by omega : 11 ≤ fuel306 - 4 - 5) htail11
              (maxCyc := maxRestCyc) ?_).of_spec_eq hspec_nil.symm |>.mono_cycles (by omega)
            rw [hnr_eq] at hoct1_eq hoct2_eq hfuel_link
            simp only [List.map_nil, octStep, List.length_nil, Nat.add_zero, Nat.mul_zero, Nat.sub_zero] at hoct1_eq hoct2_eq hfuel_link
            exact hcont [(x / 2, parent)] nextAuthIdx (bST.setPC (pcOf 326)) (fuel306 - 4 - 5 - 11)
              (by simpa using hoct1_eq.symm) hoct2_eq (by omega) rfl
              (by rw [getReg_setPC, hbST_gp]) (by rw [getReg_setPC, hbST_s0])
              (by rw [getReg_setPC, hbST_s1]) (by rw [getReg_setPC, hbST_s2])
              (by rw [getReg_setPC, hbST_s5]; simp)
              (by rw [getReg_setPC, hbST_s8])
              (by rw [getMem_setPC, hmem_306_ST (by decide) (Or.inl (by decide))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)), hw0_306])
              (by rw [getMem_setPC, hmem_306_ST (by decide) (Or.inl (by decide))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)), hz48_306])
              (by rw [getMem_setPC, hmem_306_ST (by decide) (Or.inl (by decide))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)), hz56_306])
              (porsNodesAt_of_mem_eq hdone_ST (fun _ _ => getMem_setPC ..) (fun _ _ => getMem_setPC ..)
                (fun _ _ => getMem_setPC ..))
              (fun wa hwa hltw => by rw [getMem_setPC]; exact hmem_ST_lt wa hwa hltw)
        | cons hd' tl' =>
            have hni_lt : nextInIdx < curLen := by rw [hnr_eq] at hnsum; simp at hnsum; omega
            have st325 : Steps verifyImage bST 1 1 (bST.setPC (pcOf 263)) :=
              (step_bltu_taken (fetch_stage_at hst (off := 103) (by rfl) (decode_bltu _ _ _ (by decide)) hbST_pc)
                (by rw [hbST_s4, hbST_s3, BitVec.ult_eq_decide, decide_eq_true_eq,
                      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hni_lt)).of_state_eq
                (by rw [hbST_pc, show pcOf 325 + signExtend13 (rel13 325 263) = pcOf 263 by decide])
            have htail11 : Steps verifyImage sW 11 11 (bST.setPC (pcOf 263)) :=
              Steps.of_eq (Steps.trans hST st325) (by omega) (by omega)
            rw [← hnr_eq]
            refine ExecMatches.of_steps (by omega : 11 ≤ fuel306 - 4 - 5) htail11 ?_
            have hrem_ST : PorsNodesAt (bST.setPC (pcOf 263)) nextInIdx nextRem := by
              intro j hj
              refine ⟨?_, ?_, ?_⟩
              · rw [getMem_setPC]
                exact (hmem_306_ST (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                  (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))
                  (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                  (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                  (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hrem306 j hj).1
              · rw [getMem_setPC]
                exact (hmem_306_ST (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                  (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))
                  (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                  (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                  (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hrem306 j hj).2.1
              · rw [getMem_setPC, add_ofNat_8]
                exact (hmem_306_ST (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                  (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))
                  (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                  (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                  (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (by rw [← add_ofNat_8]; exact (hrem306 j hj).2.2)
            refine ih nextRem (done ++ [(x / 2, parent)]) nextInIdx (outIdx + 1) curLen nextAuthIdx
              (fuel306 - 4 - 5 - 11) maxRestCyc (bST.setPC (pcOf 263))
              hnr_len (by rw [hnr_eq]; simp) hout1_le hnsum hcur_le (by simp [hdone_len])
              hnr_lt hnauth_le (by omega) rfl
              (by rw [getReg_setPC, hbST_gp]) (by rw [getReg_setPC, hbST_s0])
              (by rw [getReg_setPC, hbST_s1]) (by rw [getReg_setPC, hbST_s2])
              (by rw [getReg_setPC, hbST_s3]) (by rw [getReg_setPC, hbST_s4])
              (by rw [getReg_setPC, hbST_s5]) (by rw [getReg_setPC, hbST_s8])
              (by rw [getMem_setPC, hmem_306_ST (by decide) (Or.inl (by decide))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)), hw0_306])
              (by rw [getMem_setPC, hmem_306_ST (by decide) (Or.inl (by decide))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)), hz48_306])
              (by rw [getMem_setPC, hmem_306_ST (by decide) (Or.inl (by decide))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)), hz56_306])
              (porsNodesAt_of_mem_eq hdone_ST (fun _ _ => getMem_setPC ..) (fun _ _ => getMem_setPC ..)
                (fun _ _ => getMem_setPC ..))
              hrem_ST
              (fun j k hk => by
                have hlt' : (BitVec.ofNat 64 (0x124 + 16 * j.val) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
                  have := j.isLt; rw [add_word_ofNat_mod _ _ (by omega)]; omega
                rw [getByte_eq_of_getMem_lt (s1 := bST.setPC (pcOf 263)) (s2 := s) hlt' (fun wa hwa hltw => by rw [getMem_setPC]; exact hmem_ST_lt wa hwa hltw)]
                exact hauth j k hk)
              (fun ps authIdx' => cont ((x / 2, parent) :: ps) authIdx') ?_
            intro ps authIdx' s' fuel' hps_fst ha'_eq hf' hpc' hgp' hs0' hs1' hs2' hs5' hs8'
              hw0' hz48' hz56' hnodes' hmem'
            have hcat : done ++ (x / 2, parent) :: ps = (done ++ [(x / 2, parent)]) ++ ps := (List.append_assoc done [(x / 2, parent)] ps).symm
            exact hcont ((x / 2, parent) :: ps) authIdx' s' fuel'
              (by rw [List.map_cons, hps_fst, ← hoct1_eq]) (by omega) (by omega) hpc' hgp' hs0' hs1' hs2'
              (by rw [hs5']; congr 1; simp; omega)
              hs8' hw0' hz48' hz56' (by rw [hcat]; exact hnodes')
              (fun wa hwa hltw => by rw [hmem' wa hwa hltw, getMem_setPC]; exact hmem_ST_lt wa hwa hltw)
      -- Helper for non-pair path (`285..305`)
      have hnotPair : ∀ (s285 : MachineState) (cPre : Nat) (hpre : Steps verifyImage s cPre cPre s285),
          cPre ≤ 12 →
          s285.pc = pcOf 285 →
          s285.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
          s285.getReg s0 = pos.zeroExtend 64 →
          s285.getReg s1 = BitVec.ofNat 64 height →
          s285.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * authIdx) →
          s285.getReg s3 = BitVec.ofNat 64 curLen →
          s285.getReg s4 = BitVec.ofNat 64 inIdx →
          s285.getReg s5 = BitVec.ofNat 64 outIdx →
          s285.getReg s6 = BitVec.ofNat 64 x →
          s285.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - authIdx) →
          s285.getReg t1 = BitVec.ofNat 64 (SCRATCH_BASE + 16 * inIdx) →
          s285.getReg t2 = BitVec.ofNat 64 (x % 2) →
          (∀ wa, s285.getMem wa = s.getMem wa) →
          (octStep (((x, vx) :: remTail).map Prod.fst)).1 = x / 2 :: (octStep (remTail.map Prod.fst)).1 →
          (octStep (((x, vx) :: remTail).map Prod.fst)).2 = (x ^^^ 1) :: (octStep (remTail.map Prod.fst)).2 →
          ExecMatches verifyImage fuel s
            (let sib := if h : authIdx < PORS_MAX_AUTH then auth ⟨authIdx, h⟩ else 0#128
             let parentC := if x % 2 == 0 then hashPorsNode pos height (x / 2) vx sib
                            else hashPorsNode pos height (x / 2) sib vx
             parentC >>= fun parent =>
               porsVerifyStep pos height auth remTail (authIdx + 1) >>= fun (ps, authIdx', c) =>
                 (fun r => (r.1, (c + 1) + r.2)) <$> cont ((x / 2, parent) :: ps) authIdx')
            (300 * (octStep (((x, vx) :: remTail).map Prod.fst)).1.length + maxRestCyc) := by
        intro s285 cPre hpre hcPre hpc285 hgp285 hs0_285 hs1_285 hs2_285 hs3_285 hs4_285 hs5_285
          hs6_285 hs8_285 ht1_285 ht2_285 hmem285 hoct1_np hoct2_np
        have hauth_lt : authIdx < PORS_MAX_AUTH := by
          rw [hoct2_np, List.length_cons] at hauth_le; omega
        have hnauth_le : (authIdx + 1) + (octStep (remTail.map Prod.fst)).2.length ≤ PORS_MAX_AUTH := by
          rw [hoct2_np, List.length_cons] at hauth_le; omega
        have hoct1_len : (octStep (((x, vx) :: remTail).map Prod.fst)).1.length =
            (octStep (remTail.map Prod.fst)).1.length + 1 := by
          rw [hoct1_np, List.length_cons]
        have hoct2_sum : (authIdx + 1) + (octStep (remTail.map Prod.fst)).2.length =
            authIdx + (octStep (((x, vx) :: remTail).map Prod.fst)).2.length := by
          rw [hoct2_np, List.length_cons]; omega
        set sib := auth ⟨authIdx, hauth_lt⟩
        have hremTail_at : PorsNodesAt s (inIdx + 1) remTail := by
          intro j hj
          have h := hrem (j + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
        have hvx_at : Words16At s285 (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * inIdx)) vx := by
          have h : Words16At s (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * inIdx)) vx := by have h0 := (hrem 0 (by simp)).2; simp only [Nat.add_zero] at h0; exact h0
          exact ⟨by rw [hmem285]; exact h.1, by rw [hmem285]; exact h.2⟩
        have hafterAuth : ∀ (s303 : MachineState) (cMid : Nat)
            (hmid : Steps verifyImage s285 cMid cMid s303) (hcMid : cMid ≤ 125)
            (leftV rightV : Bytes 16),
            s303.pc = pcOf 303 →
            s303.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
            s303.getReg s0 = pos.zeroExtend 64 →
            s303.getReg s1 = BitVec.ofNat 64 height →
            s303.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * authIdx) →
            s303.getReg s3 = BitVec.ofNat 64 curLen →
            s303.getReg s4 = BitVec.ofNat 64 inIdx →
            s303.getReg s5 = BitVec.ofNat 64 outIdx →
            s303.getReg s6 = BitVec.ofNat 64 x →
            s303.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - authIdx) →
            Words16At s303 (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) leftV →
            Words16At s303 (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) rightV →
            (∀ {wa : Word}, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
              (wa.toNat < ADDR_HASH_IN + 16 ∨ ADDR_HASH_IN + 48 ≤ wa.toNat) → s303.getMem wa = s.getMem wa) →
            ExecMatches verifyImage fuel s
              (hashPorsNode pos height (x / 2) leftV rightV >>= fun parent =>
                porsVerifyStep pos height auth remTail (authIdx + 1) >>= fun (ps, authIdx', c) =>
                  (fun r => (r.1, (c + 1) + r.2)) <$> cont ((x / 2, parent) :: ps) authIdx')
              (300 * (octStep (((x, vx) :: remTail).map Prod.fst)).1.length + maxRestCyc) := by
          intro s303 cMid hmid hcMid leftV rightV hpc303 hgp303 hs0_303 hs1_303 hs2_303 hs3_303
            hs4_303 hs5_303 hs6_303 hs8_303 hL303 hR303 hmem303
          have hAA : Steps verifyImage s303 3 3 (blk_VF_AA.res.toState s303) :=
            symRun_sound blk_VF_AA (codeAt_of_stage hst (off := 81) (len := 3) (by rw [stageFors_length]; omega)) s303 hpc303
              (by simp [blk_VF_AA.res, Result.obligs, Oblig.all])
          set bAA := blk_VF_AA.res.toState s303
          have hpre_all : Steps verifyImage s (cPre + cMid + 3) (cPre + cMid + 3) bAA :=
            Steps.of_eq (Steps.trans hpre (Steps.trans hmid hAA)) (by omega) (by omega)
          have hbAA_mem : ∀ wa, bAA.getMem wa = s303.getMem wa := fun _ => rfl
          have hrem_len : remTail.length + 1 = curLen - inIdx := by simp at hsum; omega
          refine (ExecMatches.of_steps (by omega : cPre + cMid + 3 ≤ fuel) hpre_all
            (maxCyc := 150 + 300 * (octStep (remTail.map Prod.fst)).1.length + maxRestCyc) ?_).mono_cycles
            (by rw [hoct1_len]; omega)
          exact hdoHash bAA (fuel - (cPre + cMid + 3)) remTail (inIdx + 1) (authIdx + 1) leftV rightV
            (by simp at hlen; omega) (by omega) (by simp at hsum; omega) hnauth_le (by omega)
            (by simp [bAA, blk_VF_AA.res, E.eval, pcOf])
            (by simp [bAA, blk_VF_AA.res, RegFile.get, E.eval, hgp303])
            (by simp [bAA, blk_VF_AA.res, RegFile.get, E.eval, hs0_303])
            (by simp [bAA, blk_VF_AA.res, RegFile.get, E.eval, hs1_303])
            (by simp only [bAA, blk_VF_AA.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs2_303]
                exact add_ofNat_eq (c := 0x124 + 16 * (authIdx + 1)) (by omega))
            (by simp [bAA, blk_VF_AA.res, RegFile.get, E.eval, hs3_303])
            (by simp only [bAA, blk_VF_AA.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs4_303]
                exact add_ofNat_eq (c := inIdx + 1) (by omega))
            (by simp [bAA, blk_VF_AA.res, RegFile.get, E.eval, hs5_303])
            (by simp [bAA, blk_VF_AA.res, RegFile.get, E.eval, hs6_303])
            (by simp only [bAA, blk_VF_AA.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs8_303]
                have h1 : (18446744073709551615#64 : Word) = signExtend12 0xFFF#12 := by decide
                rw [h1, sub1_ofNat_eq (by omega : 0 < PORS_MAX_AUTH - authIdx),
                  show PORS_MAX_AUTH - authIdx - 1 = PORS_MAX_AUTH - (authIdx + 1) by omega])
            (by rw [hbAA_mem, hmem303 (by decide) (by decide) (Or.inl (by decide)), hw0])
            ⟨by rw [hbAA_mem]; exact hL303.1, by rw [hbAA_mem]; exact hL303.2⟩
            ⟨by rw [hbAA_mem]; exact hR303.1, by rw [hbAA_mem]; exact hR303.2⟩
            (by rw [hbAA_mem, hmem303 (by decide) (by decide) (Or.inr (by decide)), hz48])
            (by rw [hbAA_mem, hmem303 (by decide) (by decide) (Or.inr (by decide)), hz56])
            (porsNodesAt_of_mem_eq hdone
              (fun j hj => by rw [hbAA_mem, hmem303 (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))])
              (fun j hj => by rw [hbAA_mem, hmem303 (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))])
              (by intro j hj; rw [hbAA_mem, add_ofNat_8]
                  exact hmem303 (by rw [toNat_ofNat64_lt (by omega)]; omega)
                    (by rw [toNat_ofNat64_lt (by omega)]; omega)
                    (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))))
            (porsNodesAt_of_mem_eq hremTail_at
              (fun j hj => by rw [hbAA_mem, hmem303 (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))])
              (fun j hj => by rw [hbAA_mem, hmem303 (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (by rw [toNat_ofNat64_lt (by omega)]; omega)
                (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))])
              (by intro j hj; rw [hbAA_mem, add_ofNat_8]
                  exact hmem303 (by rw [toNat_ofNat64_lt (by omega)]; omega)
                    (by rw [toNat_ofNat64_lt (by omega)]; omega)
                    (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))))
            (fun p hp => hrem_lt p (List.mem_cons_of_mem _ hp))
            (fun wa hwa hltw => by rw [hbAA_mem, hmem303 (wa := wa) hwa (by omega) (Or.inl (by omega))])
            hoct1_np hoct2_sum (by omega)
        -- Dispatch `285`: `bne t2 zero (rel13 285 295)`
        by_cases heven : x % 2 = 0
        · simp only [hauth_lt, ↓reduceDIte, heven, beq_self_eq_true, ↓reduceIte]
          let s286 := s285.setPC (pcOf 286)
          have st285 : Steps verifyImage s285 1 1 s286 :=
            (step_bne_not_taken (fetch_stage_at hst (off := 63) (by rfl) (decode_bne _ _ _ (by decide)) hpc285)
              (by rw [ht2_285, heven, getReg_zero])).of_state_eq
              (by rw [hpc285, show pcOf 285 + 4#64 = pcOf 286 by decide])
          have hEv : Steps verifyImage s286 8 8 (blk_VF_EVEN.res.toState s286) :=
            symRun_sound blk_VF_EVEN (codeAt_of_stage hst (off := 64) (len := 8) (by rw [stageFors_length]; omega)) s286 rfl (by
              simp only [blk_VF_EVEN.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                s286, getReg_setPC, hgp285, ht1_285, hS, ← BitVec.ofNat_add]
              repeat (first | exact accessValid8_ofNat (by omega) (by omega) | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega) | constructor))
          set bEv := blk_VF_EVEN.res.toState s286
          have hbEv_ra : bEv.getReg ra = pcOf 294 := by simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, pcOf]
          have hbEv_a0 : bEv.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by
            simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, BinOp.eval, s286, getReg_setPC, hgp285, hS, hHI]
          have hbEv_a1 : bEv.getReg a1 = BitVec.ofNat 64 (0x124 + 16 * authIdx) := by
            simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hs2_285]
          have hbEv_a2 : bEv.getReg a2 = 16#64 := by simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval]
          have hbEv_mem_ne : ∀ wa : Word, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) →
              wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) → bEv.getMem wa = s.getMem wa := by
            intro wa h1 h2
            rw [Result.toState_getMem_frame blk_VF_EVEN.res s286 wa (by
              simp only [blk_VF_EVEN.res, List.mem_cons, List.not_mem_nil, or_false]
              rintro x (rfl | rfl)
              · simp only [Addr.eval, E.eval, BinOp.eval, s286, getReg_setPC, hgp285, hS]
                rw [← BitVec.ofNat_add]; exact h2
              · simp only [Addr.eval, E.eval, BinOp.eval, s286, getReg_setPC, hgp285, hS]
                rw [← BitVec.ofNat_add]; exact h1), getMem_setPC, hmem285]
          have hbEv_L : Words16At bEv (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) vx := by
            constructor
            · simp only [bEv, blk_VF_EVEN.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
                s286, getReg_setPC, getMem_setPC, hgp285, ht1_285, hS]
              simp only [← BitVec.ofNat_add]
              rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
                if_pos (congrArg (BitVec.ofNat 64) (by omega)),
                show BitVec.ofNat 64 (8192 + 16 * inIdx + 1152) = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * inIdx) from
                  congrArg (BitVec.ofNat 64) (by omega)]
              exact hvx_at.1
            · rw [add_ofNat_8]
              simp only [bEv, blk_VF_EVEN.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
                s286, getReg_setPC, getMem_setPC, hgp285, ht1_285, hS, ← BitVec.ofNat_add]
              rw [if_pos (congrArg (BitVec.ofNat 64) (by omega)),
                show BitVec.ofNat 64 (8192 + 16 * inIdx + 1160) = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * inIdx) + 8#64 by
                  rw [add_ofNat_8]; exact congrArg (BitVec.ofNat 64) (by omega)]
              exact hvx_at.2
          obtain ⟨mEv, hmEv_st, hmEv_pc, hmEv_keep, hmEv_cp, hmEv_fr⟩ :=
            procMemcpyBytes_spec codeAt_verify_memcpyBytes 16 bEv
              (by simp [bEv, blk_VF_EVEN.res, E.eval, pcOf, OFF_MEMCPY_BYTES]) hbEv_a2
              (by rw [hbEv_a0]; decide)
              (by rw [hbEv_a1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
              (Or.inr (by rw [hbEv_a0, hbEv_a1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
              (by rw [hbEv_ra]; decide)
          have hmEv_pc' : mEv.pc = pcOf 294 := by rw [hmEv_pc, hbEv_ra]
          have st294 : Steps verifyImage mEv 1 1 (mEv.setPC (pcOf 303)) :=
            (step_jal (fetch_stage_at hst (off := 72) (by rfl) (decode_jal _ _ (by decide)) hmEv_pc')).of_state_eq
              (by rw [setReg_zero, hmEv_pc', show pcOf 294 + signExtend21 (rel21 294 303) = pcOf 303 by decide])
          have hmEv_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
              (wa.toNat < ADDR_HASH_IN + 32 ∨ ADDR_HASH_IN + 48 ≤ wa.toNat) → mEv.getMem wa = bEv.getMem wa := by
            intro wa hwa hrng hdisj
            refine getMem_eq_of_getByte_eq hwa hrng (fun k hk => ?_)
            have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            exact hmEv_fr _ (by rw [hbEv_a0, hto, show (BitVec.ofNat 64 (ADDR_HASH_IN + 32)).toNat = ADDR_HASH_IN + 32 by decide]; omega)
          have hmEv_R : Words16At (mEv.setPC (pcOf 303)) (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) sib := by
            have hb : BytesAt mEv (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) sib := by
              intro k hk
              have hcp := hmEv_cp k hk; rw [hbEv_a0, hbEv_a1] at hcp; rw [hcp]
              have hlt' : (BitVec.ofNat 64 (0x124 + 16 * authIdx) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
                rw [add_word_ofNat_mod _ _ (by omega)]; omega
              rw [getByte_eq_of_getMem_lt hlt' (fun wa _ hltw => hbEv_mem_ne wa
                (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
                (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega))]
              exact hauth ⟨authIdx, hauth_lt⟩ k hk
            have hw := words16At_of_bytesAt (by decide) (by decide) hb
            exact ⟨by rw [getMem_setPC]; exact hw.1, by rw [getMem_setPC]; exact hw.2⟩
          exact hafterAuth (mEv.setPC (pcOf 303)) 124
            (Steps.of_eq (Steps.trans st285 (Steps.trans hEv (Steps.trans hmEv_st st294))) (by omega) (by omega))
            (by omega) vx sib rfl
            (by rw [getReg_setPC, hmEv_keep gp (by decide) (by decide) (by decide) (by decide)]; simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hgp285])
            (by rw [getReg_setPC, hmEv_keep s0 (by decide) (by decide) (by decide) (by decide)]; simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hs0_285])
            (by rw [getReg_setPC, hmEv_keep s1 (by decide) (by decide) (by decide) (by decide)]; simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hs1_285])
            (by rw [getReg_setPC, hmEv_keep s2 (by decide) (by decide) (by decide) (by decide)]; simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hs2_285])
            (by rw [getReg_setPC, hmEv_keep s3 (by decide) (by decide) (by decide) (by decide)]; simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hs3_285])
            (by rw [getReg_setPC, hmEv_keep s4 (by decide) (by decide) (by decide) (by decide)]; simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hs4_285])
            (by rw [getReg_setPC, hmEv_keep s5 (by decide) (by decide) (by decide) (by decide)]; simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hs5_285])
            (by rw [getReg_setPC, hmEv_keep s6 (by decide) (by decide) (by decide) (by decide)]; simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hs6_285])
            (by rw [getReg_setPC, hmEv_keep s8 (by decide) (by decide) (by decide) (by decide)]; simp [bEv, blk_VF_EVEN.res, RegFile.get, E.eval, s286, getReg_setPC, hs8_285])
            ⟨by rw [getMem_setPC, hmEv_mem_out _ (by decide) (by decide) (Or.inl (by decide))]; exact hbEv_L.1,
             by rw [getMem_setPC, hmEv_mem_out _ (by decide) (by decide) (Or.inl (by decide))]; exact hbEv_L.2⟩
            hmEv_R
            (fun {wa} hwa hrng hdisj => by
              rw [getMem_setPC, hmEv_mem_out wa hwa hrng (by rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr h),
                hbEv_mem_ne wa
                  (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hdisj; omega)
                  (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hdisj; omega)])
        · have hodd_b : (x % 2 == 0) = false := beq_false_of_ne heven
          simp only [hauth_lt, ↓reduceDIte, hodd_b, Bool.false_eq_true, ↓reduceIte]
          let s295 := s285.setPC (pcOf 295)
          have st285 : Steps verifyImage s285 1 1 s295 :=
            (step_bne_taken (fetch_stage_at hst (off := 63) (by rfl) (decode_bne _ _ _ (by decide)) hpc285)
              (by rw [ht2_285, getReg_zero]; exact ofNat64_ne_of_ne' (by omega) (by omega) heven)).of_state_eq
              (by rw [hpc285, show pcOf 285 + signExtend13 (rel13 285 295) = pcOf 295 by decide])
          have hOd : Steps verifyImage s295 8 8 (blk_VF_ODD.res.toState s295) :=
            symRun_sound blk_VF_ODD (codeAt_of_stage hst (off := 73) (len := 8) (by rw [stageFors_length]; omega)) s295 rfl (by
              simp only [blk_VF_ODD.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                s295, getReg_setPC, hgp285, ht1_285, hS, ← BitVec.ofNat_add]
              repeat (first | exact accessValid8_ofNat (by omega) (by omega) | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega) | constructor))
          set bOd := blk_VF_ODD.res.toState s295
          have hbOd_ra : bOd.getReg ra = pcOf 303 := by simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, pcOf]
          have hbOd_a0 : bOd.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by
            simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, BinOp.eval, s295, getReg_setPC, hgp285, hS, hHI]
          have hbOd_a1 : bOd.getReg a1 = BitVec.ofNat 64 (0x124 + 16 * authIdx) := by
            simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hs2_285]
          have hbOd_a2 : bOd.getReg a2 = 16#64 := by simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval]
          have hbOd_mem_ne : ∀ wa : Word, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) →
              wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) → bOd.getMem wa = s.getMem wa := by
            intro wa h1 h2
            rw [Result.toState_getMem_frame blk_VF_ODD.res s295 wa (by
              simp only [blk_VF_ODD.res, List.mem_cons, List.not_mem_nil, or_false]
              rintro x (rfl | rfl)
              · simp only [Addr.eval, E.eval, BinOp.eval, s295, getReg_setPC, hgp285, hS]
                rw [← BitVec.ofNat_add]; exact h2
              · simp only [Addr.eval, E.eval, BinOp.eval, s295, getReg_setPC, hgp285, hS]
                rw [← BitVec.ofNat_add]; exact h1), getMem_setPC, hmem285]
          have hbOd_R : Words16At bOd (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) vx := by
            constructor
            · simp only [bOd, blk_VF_ODD.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
                s295, getReg_setPC, getMem_setPC, hgp285, ht1_285, hS]
              simp only [← BitVec.ofNat_add]
              rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
                if_pos (congrArg (BitVec.ofNat 64) (by omega)),
                show BitVec.ofNat 64 (8192 + 16 * inIdx + 1152) = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * inIdx) from
                  congrArg (BitVec.ofNat 64) (by omega)]
              exact hvx_at.1
            · rw [add_ofNat_8]
              simp only [bOd, blk_VF_ODD.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
                s295, getReg_setPC, getMem_setPC, hgp285, ht1_285, hS, ← BitVec.ofNat_add]
              rw [if_pos (congrArg (BitVec.ofNat 64) (by omega)),
                show BitVec.ofNat 64 (8192 + 16 * inIdx + 1160) = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * inIdx) + 8#64 by
                  rw [add_ofNat_8]; exact congrArg (BitVec.ofNat 64) (by omega)]
              exact hvx_at.2
          obtain ⟨mOd, hmOd_st, hmOd_pc, hmOd_keep, hmOd_cp, hmOd_fr⟩ :=
            procMemcpyBytes_spec codeAt_verify_memcpyBytes 16 bOd
              (by simp [bOd, blk_VF_ODD.res, E.eval, pcOf, OFF_MEMCPY_BYTES]) hbOd_a2
              (by rw [hbOd_a0]; decide)
              (by rw [hbOd_a1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
              (Or.inr (by rw [hbOd_a0, hbOd_a1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
              (by rw [hbOd_ra]; decide)
          have hmOd_pc' : mOd.pc = pcOf 303 := by rw [hmOd_pc, hbOd_ra]
          have hmOd_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
              (wa.toNat < ADDR_HASH_IN + 16 ∨ ADDR_HASH_IN + 32 ≤ wa.toNat) → mOd.getMem wa = bOd.getMem wa := by
            intro wa hwa hrng hdisj
            refine getMem_eq_of_getByte_eq hwa hrng (fun k hk => ?_)
            have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            exact hmOd_fr _ (by rw [hbOd_a0, hto, show (BitVec.ofNat 64 (ADDR_HASH_IN + 16)).toNat = ADDR_HASH_IN + 16 by decide]; omega)
          have hmOd_L : Words16At mOd (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) sib := by
            have hb : BytesAt mOd (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) sib := by
              intro k hk
              have hcp := hmOd_cp k hk; rw [hbOd_a0, hbOd_a1] at hcp; rw [hcp]
              have hlt' : (BitVec.ofNat 64 (0x124 + 16 * authIdx) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
                rw [add_word_ofNat_mod _ _ (by omega)]; omega
              rw [getByte_eq_of_getMem_lt hlt' (fun wa _ hltw => hbOd_mem_ne wa
                (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
                (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega))]
              exact hauth ⟨authIdx, hauth_lt⟩ k hk
            exact words16At_of_bytesAt (by decide) (by decide) hb
          exact hafterAuth mOd 123
            (Steps.of_eq (Steps.trans st285 (Steps.trans hOd hmOd_st)) (by omega) (by omega))
            (by omega) sib vx hmOd_pc'
            (by rw [hmOd_keep gp (by decide) (by decide) (by decide) (by decide)]; simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hgp285])
            (by rw [hmOd_keep s0 (by decide) (by decide) (by decide) (by decide)]; simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hs0_285])
            (by rw [hmOd_keep s1 (by decide) (by decide) (by decide) (by decide)]; simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hs1_285])
            (by rw [hmOd_keep s2 (by decide) (by decide) (by decide) (by decide)]; simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hs2_285])
            (by rw [hmOd_keep s3 (by decide) (by decide) (by decide) (by decide)]; simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hs3_285])
            (by rw [hmOd_keep s4 (by decide) (by decide) (by decide) (by decide)]; simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hs4_285])
            (by rw [hmOd_keep s5 (by decide) (by decide) (by decide) (by decide)]; simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hs5_285])
            (by rw [hmOd_keep s6 (by decide) (by decide) (by decide) (by decide)]; simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hs6_285])
            (by rw [hmOd_keep s8 (by decide) (by decide) (by decide) (by decide)]; simp [bOd, blk_VF_ODD.res, RegFile.get, E.eval, s295, getReg_setPC, hs8_285])
            hmOd_L
            ⟨by rw [hmOd_mem_out _ (by decide) (by decide) (Or.inr (by decide))]; exact hbOd_R.1,
             by rw [hmOd_mem_out _ (by decide) (by decide) (Or.inr (by decide))]; exact hbOd_R.2⟩
            (fun {wa} hwa hrng hdisj => by
              rw [hmOd_mem_out wa hwa hrng (by rcases hdisj with h | h; exact Or.inl h; exact Or.inr (by omega)),
                hbOd_mem_ne wa
                  (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hdisj; omega)
                  (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hdisj; omega)])
      -- 2. Dispatch at `269..274` based on `x % 2`, `remTail`
      by_cases heven : x % 2 = 0
      · let s270 := bI0.setPC (pcOf 270)
        have st269 : Steps verifyImage bI0 1 1 s270 :=
          (step_bne_not_taken (fetch_stage_at hst (off := 47) (by rfl) (decode_bne _ _ _ (by decide)) hbI0_pc)
            (by rw [hbI0_t2, heven, getReg_zero])).of_state_eq
            (by rw [hbI0_pc, show pcOf 269 + 4#64 = pcOf 270 by decide])
        let s271 := (s270.setReg t3 (BitVec.ofNat 64 (inIdx + 1))).setPC (pcOf 271)
        have st270 : Steps verifyImage s270 1 1 s271 :=
          (step_addi (fetch_stage_at hst (off := 48) (by rfl) (decode_addi ..) rfl)).of_state_eq
            (by simp only [s271, s270, getReg_setPC, hbI0_s4,
                  show signExtend12 1#12 = 1#64 by decide,
                  pc_setPC', setPC_setPC, show pcOf 270 + 4#64 = pcOf 271 by decide]
                rw [← BitVec.ofNat_add])
        cases remTail with
        | nil =>
            have hge : curLen ≤ inIdx + 1 := by simp at hsum; omega
            let s285 := s271.setPC (pcOf 285)
            have st271 : Steps verifyImage s271 1 1 s285 :=
              (step_bgeu_taken (fetch_stage_at hst (off := 49) (by rfl) (decode_bgeu _ _ _ (by decide)) rfl)
                (by simp only [s271, s270, getReg_setPC, getReg_setReg_eq (by decide : t3 ≠ .x0),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s3), hbI0_s3,
                      BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : inIdx + 1 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : curLen < 2 ^ 64)]; omega)).of_state_eq
                (by simp only [s285, s271, pc_setPC', setPC_setPC,
                      show pcOf 271 + signExtend13 (rel13 271 285) = pcOf 285 by decide])
            have hspec_sing :
                (porsVerifyStep pos height auth [(x, vx)] authIdx >>= fun (tail, authIdx', c) =>
                  (fun r => (r.1, c + r.2)) <$> cont tail authIdx') =
                (let sib := if h : authIdx < PORS_MAX_AUTH then auth ⟨authIdx, h⟩ else 0#128
                 let parentC := if x % 2 == 0 then hashPorsNode pos height (x / 2) vx sib
                                else hashPorsNode pos height (x / 2) sib vx
                 parentC >>= fun parent =>
                   porsVerifyStep pos height auth [] (authIdx + 1) >>= fun (ps, authIdx', c) =>
                     (fun r => (r.1, (c + 1) + r.2)) <$> cont ((x / 2, parent) :: ps) authIdx') := by
              simp [porsVerifyStep, heven, bind_assoc]
            rw [hspec_sing]
            exact hnotPair s285 9 (Steps.of_eq (Steps.trans hI0 (Steps.trans st269 (Steps.trans st270 st271))) (by omega) (by omega))
              (by omega) rfl
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ gp), hbI0_gp])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s0), hbI0_s0])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s1), hbI0_s1])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s2), hbI0_s2])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s3), hbI0_s3])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s4), hbI0_s4])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s5), hbI0_s5])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s6), hbI0_s6])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s8), hbI0_s8])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t1), hbI0_t1])
              (by simp [s285, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t2), hbI0_t2])
              (fun wa => by simp [s285, s271, s270, getMem_setPC, getMem_setReg, hbI0_mem])
              (by simp [octStep]) (by simp [octStep])
        | cons yv rest =>
            rcases yv with ⟨y, vy⟩
            have hlt_cur : inIdx + 1 < curLen := by simp at hsum; omega
            let s272 := s271.setPC (pcOf 272)
            have st271 : Steps verifyImage s271 1 1 s272 :=
              (step_bgeu_not_taken (fetch_stage_at hst (off := 49) (by rfl) (decode_bgeu _ _ _ (by decide)) rfl)
                (by simp only [s271, s270, getReg_setPC, getReg_setReg_eq (by decide : t3 ≠ .x0),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s3), hbI0_s3,
                      BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : inIdx + 1 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : curLen < 2 ^ 64)]; exact hlt_cur)).of_state_eq
                (by simp only [s272, s271, pc_setPC', setPC_setPC, show pcOf 271 + 4#64 = pcOf 272 by decide])
            have hy_addr : s272.getReg t0 + signExtend12 0x428#12 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (inIdx + 1)) := by
              simp only [s272, s271, s270, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t0),
                hbI0_t0, hS, show signExtend12 0x428#12 = 0x428#64 by decide]
              exact add_ofNat_eq (c := ADDR_PORS_IDXS + 8 * (inIdx + 1)) (by omega)
            have hy_mem : s272.getMem (s272.getReg t0 + signExtend12 0x428#12) = BitVec.ofNat 64 y := by
              rw [hy_addr]; simp only [s272, s271, s270, getMem_setPC, getMem_setReg, hbI0_mem]
              exact (hrem 1 (by simp)).1
            let s273 := (s272.setReg t4 (BitVec.ofNat 64 y)).setPC (pcOf 273)
            have st272 : Steps verifyImage s272 1 1 s273 :=
              (Asm.step_ld (fetch_stage_at hst (off := 50) (by rfl) (decode_ld ..) rfl)
                (by rw [hy_addr]; exact accessValid8_ofNat (by omega) (by omega))).of_state_eq
                (by rw [hy_mem]; simp only [s273, s272, pc_setPC', setPC_setPC, show pcOf 272 + 4#64 = pcOf 273 by decide])
            let s274 := (s273.setReg t5 (BitVec.ofNat 64 (x + 1))).setPC (pcOf 274)
            have st273 : Steps verifyImage s273 1 1 s274 :=
              (step_addi (fetch_stage_at hst (off := 51) (by rfl) (decode_addi ..) rfl)).of_state_eq
                (by simp only [s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s6),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s6), hbI0_s6,
                      show signExtend12 1#12 = 1#64 by decide,
                      pc_setPC', setPC_setPC, show pcOf 273 + 4#64 = pcOf 274 by decide]
                    rw [← BitVec.ofNat_add])
            have hy_lt : y < 2 ^ 17 := hrem_lt (y, vy) (List.mem_cons_of_mem _ List.mem_cons_self)
            by_cases hpair : y = x + 1
            · -- PAIR!
              let s275 := s274.setPC (pcOf 275)
              have st274 : Steps verifyImage s274 1 1 s275 :=
                (step_bne_not_taken (fetch_stage_at hst (off := 52) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
                  (by simp only [s274, s273, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t4),
                        getReg_setReg_eq (by decide : t4 ≠ .x0), getReg_setReg_eq (by decide : t5 ≠ .x0), hpair])).of_state_eq
                  (by simp only [s275, s274, pc_setPC', setPC_setPC, show pcOf 274 + 4#64 = pcOf 275 by decide])
              have hs275_gp : s275.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
                simp [s275, s274, s273, s272, s271, s270, getReg_setPC,
                  getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ gp), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ gp),
                  getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ gp), hbI0_gp]
              have hs275_t1 : s275.getReg t1 = BitVec.ofNat 64 (SCRATCH_BASE + 16 * inIdx) := by
                simp [s275, s274, s273, s272, s271, s270, getReg_setPC,
                  getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t1), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t1),
                  getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t1), hbI0_t1]
              have hPr : Steps verifyImage s275 10 10 (blk_VF_PAIR.res.toState s275) :=
                symRun_sound blk_VF_PAIR (codeAt_of_stage hst (off := 53) (len := 10) (by rw [stageFors_length]; omega)) s275 rfl (by
                  simp only [blk_VF_PAIR.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                    hs275_gp, hs275_t1, hS, ← BitVec.ofNat_add]
                  repeat (first | exact accessValid8_ofNat (by omega) (by omega) | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega) | constructor))
              set bPr := blk_VF_PAIR.res.toState s275
              have hpre22 : Steps verifyImage s 22 22 bPr :=
                Steps.of_eq (Steps.trans hI0 (Steps.trans st269 (Steps.trans st270
                  (Steps.trans st271 (Steps.trans st272 (Steps.trans st273 (Steps.trans st274 hPr)))))))
                  (by omega) (by omega)
              have hs275_mem : ∀ wa, s275.getMem wa = s.getMem wa := fun _ => by
                simp [s275, s274, s273, s272, s271, s270, getMem_setPC, getMem_setReg, hbI0_mem]
              have hbPr_mem_ne : ∀ {wa : Word},
                  wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) →
                  wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) →
                  wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) →
                  wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) →
                  bPr.getMem wa = s.getMem wa := by
                intro wa h1 h2 h3 h4
                rw [Result.toState_getMem_frame blk_VF_PAIR.res s275 wa (by
                  simp only [blk_VF_PAIR.res, List.mem_cons, List.not_mem_nil, or_false]
                  rintro x (rfl | rfl | rfl | rfl)
                  · simp only [Addr.eval, E.eval, BinOp.eval, hs275_gp, hS]; rw [← BitVec.ofNat_add]; exact h4
                  · simp only [Addr.eval, E.eval, BinOp.eval, hs275_gp, hS]; rw [← BitVec.ofNat_add]; exact h3
                  · simp only [Addr.eval, E.eval, BinOp.eval, hs275_gp, hS]; rw [← BitVec.ofNat_add]; exact h2
                  · simp only [Addr.eval, E.eval, BinOp.eval, hs275_gp, hS]; rw [← BitVec.ofNat_add]; exact h1), hs275_mem]
              have hpair_cond : (x % 2 == 0 && y == x + 1) = true := by simp [heven, hpair]
              have hoct1_p : (octStep (((x, vx) :: (y, vy) :: rest).map Prod.fst)).1 =
                  x / 2 :: (octStep (rest.map Prod.fst)).1 := by simp [octStep, hpair_cond]
              have hoct2_p : (octStep (((x, vx) :: (y, vy) :: rest).map Prod.fst)).2 =
                  (octStep (rest.map Prod.fst)).2 := by simp [octStep, hpair_cond]
              have hspec_pair :
                  (porsVerifyStep pos height auth ((x, vx) :: (y, vy) :: rest) authIdx >>= fun (tail, authIdx', c) =>
                    (fun r => (r.1, c + r.2)) <$> cont tail authIdx') =
                  (hashPorsNode pos height (x / 2) vx vy >>= fun parent =>
                    porsVerifyStep pos height auth rest authIdx >>= fun (ps, authIdx', c) =>
                      (fun r => (r.1, (c + 1) + r.2)) <$> cont ((x / 2, parent) :: ps) authIdx') := by
                simp [porsVerifyStep, hpair_cond, bind_assoc]
              rw [hspec_pair]
              have hoct1_len : (octStep (((x, vx) :: (y, vy) :: rest).map Prod.fst)).1.length =
                  (octStep (rest.map Prod.fst)).1.length + 1 := by rw [hoct1_p, List.length_cons]
              refine (ExecMatches.of_steps (by omega : 22 ≤ fuel) hpre22
                (maxCyc := 150 + 300 * (octStep (rest.map Prod.fst)).1.length + maxRestCyc) ?_).mono_cycles
                (by rw [hoct1_len]; omega)
              have hrest_len : rest.length + 2 = curLen - inIdx := by simp at hsum; omega
              have hrest_at : PorsNodesAt s (inIdx + 2) rest := by
                intro j hj; have h := hrem (j + 2) (by simp; omega)
                simpa [Nat.add_assoc, Nat.add_comm 2 j] using h
              have hs275_keep : ∀ r, r ≠ t3 → r ≠ t4 → r ≠ t5 → s275.getReg r = bI0.getReg r := by
                intro r h3 h4 h5
                simp only [s275, s274, s273, s272, s271, s270, getReg_setPC,
                  getReg_setReg_ne _ _ _ _ (Ne.symm h5), getReg_setReg_ne _ _ _ _ (Ne.symm h4),
                  getReg_setReg_ne _ _ _ _ (Ne.symm h3)]
              exact hdoHash bPr (fuel - 22) rest (inIdx + 2) authIdx vx vy
                (by simp at hlen; omega) (by omega) (by simp at hsum; omega)
                (by rw [← hoct2_p]; exact hauth_le) (by omega)
                (by simp [bPr, blk_VF_PAIR.res, E.eval, pcOf])
                (by simp [bPr, blk_VF_PAIR.res, RegFile.get, E.eval, hs275_gp])
                (by simp [bPr, blk_VF_PAIR.res, RegFile.get, E.eval, hs275_keep s0 (by decide) (by decide) (by decide), hbI0_s0])
                (by simp [bPr, blk_VF_PAIR.res, RegFile.get, E.eval, hs275_keep s1 (by decide) (by decide) (by decide), hbI0_s1])
                (by simp [bPr, blk_VF_PAIR.res, RegFile.get, E.eval, hs275_keep s2 (by decide) (by decide) (by decide), hbI0_s2])
                (by simp [bPr, blk_VF_PAIR.res, RegFile.get, E.eval, hs275_keep s3 (by decide) (by decide) (by decide), hbI0_s3])
                (by simp only [bPr, blk_VF_PAIR.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
                      hs275_keep s4 (by decide) (by decide) (by decide), hbI0_s4]
                    exact add_ofNat_eq (c := inIdx + 2) (by omega))
                (by simp [bPr, blk_VF_PAIR.res, RegFile.get, E.eval, hs275_keep s5 (by decide) (by decide) (by decide), hbI0_s5])
                (by simp [bPr, blk_VF_PAIR.res, RegFile.get, E.eval, hs275_keep s6 (by decide) (by decide) (by decide), hbI0_s6])
                (by simp [bPr, blk_VF_PAIR.res, RegFile.get, E.eval, hs275_keep s8 (by decide) (by decide) (by decide), hbI0_s8])
                (by rw [hbPr_mem_ne (by decide) (by decide) (by decide) (by decide), hw0])
                ⟨by simp only [bPr, blk_VF_PAIR.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
                      hs275_gp, hs275_t1, hS, ← BitVec.ofNat_add]
                    rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
                      if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
                      if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
                      if_pos (congrArg (BitVec.ofNat 64) (by omega)), hs275_mem,
                      show BitVec.ofNat 64 (8192 + 16 * inIdx + 1152) = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * inIdx) from
                        congrArg (BitVec.ofNat 64) (by omega)]
                    have h0 := (hrem 0 (by simp)).2.1; simp only [Nat.add_zero] at h0; exact h0,
                 by rw [add_ofNat_8]
                    simp only [bPr, blk_VF_PAIR.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
                      hs275_gp, hs275_t1, hS, ← BitVec.ofNat_add]
                    rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
                      if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
                      if_pos (congrArg (BitVec.ofNat 64) (by omega)), hs275_mem,
                      show BitVec.ofNat 64 (8192 + 16 * inIdx + 1160) = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * inIdx) + 8#64 by
                        rw [add_ofNat_8]; exact congrArg (BitVec.ofNat 64) (by omega)]
                    have h0 := (hrem 0 (by simp)).2.2; simp only [Nat.add_zero] at h0; exact h0⟩
                ⟨by simp only [bPr, blk_VF_PAIR.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
                      hs275_gp, hs275_t1, hS, ← BitVec.ofNat_add]
                    rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
                      if_pos (congrArg (BitVec.ofNat 64) (by omega)), hs275_mem,
                      show BitVec.ofNat 64 (8192 + 16 * inIdx + 1168) = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * (inIdx + 1)) from
                        congrArg (BitVec.ofNat 64) (by omega)]
                    exact (hrem 1 (by simp)).2.1,
                 by rw [add_ofNat_8]
                    simp only [bPr, blk_VF_PAIR.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
                      hs275_gp, hs275_t1, hS, ← BitVec.ofNat_add]
                    rw [if_pos (congrArg (BitVec.ofNat 64) (by omega)), hs275_mem,
                      show BitVec.ofNat 64 (8192 + 16 * inIdx + 1176) = BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * (inIdx + 1)) + 8#64 by
                        rw [add_ofNat_8]; exact congrArg (BitVec.ofNat 64) (by omega)]
                    exact (hrem 1 (by simp)).2.2⟩
                (by rw [hbPr_mem_ne (by decide) (by decide) (by decide) (by decide), hz48])
                (by rw [hbPr_mem_ne (by decide) (by decide) (by decide) (by decide), hz56])
                (porsNodesAt_of_mem_eq hdone
                  (fun j hj => hbPr_mem_ne (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)))
                  (fun j hj => hbPr_mem_ne (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)))
                  (by intro j hj; rw [add_ofNat_8]
                      exact hbPr_mem_ne (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))))
                (porsNodesAt_of_mem_eq hrest_at
                  (fun j hj => hbPr_mem_ne (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)))
                  (fun j hj => hbPr_mem_ne (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                    (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)))
                  (by intro j hj; rw [add_ofNat_8]
                      exact hbPr_mem_ne (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
                        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))))
                (fun p hp => hrem_lt p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
                (fun wa _ hltw => hbPr_mem_ne (wa := wa)
                  (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
                  (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
                  (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
                  (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega))
                hoct1_p (by rw [hoct2_p]) (by omega)
            · -- Even non-pair
              let s285 := s274.setPC (pcOf 285)
              have st274 : Steps verifyImage s274 1 1 s285 :=
                (step_bne_taken (fetch_stage_at hst (off := 52) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
                  (by simp only [s274, s273, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t4),
                        getReg_setReg_eq (by decide : t4 ≠ .x0), getReg_setReg_eq (by decide : t5 ≠ .x0)]
                      exact ofNat64_ne_of_ne' (by omega) (by omega) hpair)).of_state_eq
                  (by simp only [s285, s274, pc_setPC', setPC_setPC,
                        show pcOf 274 + signExtend13 (rel13 274 285) = pcOf 285 by decide])
              have hnp_cond : (x % 2 == 0 && y == x + 1) = false := by simp [heven, beq_false_of_ne hpair]
              have hspec_np :
                  (porsVerifyStep pos height auth ((x, vx) :: (y, vy) :: rest) authIdx >>= fun (tail, authIdx', c) =>
                    (fun r => (r.1, c + r.2)) <$> cont tail authIdx') =
                  (let sib := if h : authIdx < PORS_MAX_AUTH then auth ⟨authIdx, h⟩ else 0#128
                   let parentC := if x % 2 == 0 then hashPorsNode pos height (x / 2) vx sib
                                  else hashPorsNode pos height (x / 2) sib vx
                   parentC >>= fun parent =>
                     porsVerifyStep pos height auth ((y, vy) :: rest) (authIdx + 1) >>= fun (ps, authIdx', c) =>
                       (fun r => (r.1, (c + 1) + r.2)) <$> cont ((x / 2, parent) :: ps) authIdx') := by
                simp [porsVerifyStep, hnp_cond, heven, hpair, bind_assoc]
              rw [hspec_np]
              exact hnotPair s285 12
                (Steps.of_eq (Steps.trans hI0 (Steps.trans st269 (Steps.trans st270
                  (Steps.trans st271 (Steps.trans st272 (Steps.trans st273 st274)))))) (by omega) (by omega))
                (by omega) rfl
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ gp), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ gp),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ gp), hbI0_gp])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ s0), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s0),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s0), hbI0_s0])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ s1), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s1),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s1), hbI0_s1])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ s2), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s2),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s2), hbI0_s2])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ s3), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s3),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s3), hbI0_s3])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ s4), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s4),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s4), hbI0_s4])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ s5), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s5),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s5), hbI0_s5])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ s6), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s6),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s6), hbI0_s6])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ s8), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s8),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s8), hbI0_s8])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t1), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t1),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t1), hbI0_t1])
                (by simp [s285, s274, s273, s272, s271, s270, getReg_setPC,
                      getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t2), getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t2),
                      getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t2), hbI0_t2])
                (fun wa => by simp [s285, s274, s273, s272, s271, s270, getMem_setPC, getMem_setReg, hbI0_mem])
                (by simp [octStep, hnp_cond]) (by simp [octStep, hnp_cond])
      · -- Odd
        let s285 := bI0.setPC (pcOf 285)
        have st269 : Steps verifyImage bI0 1 1 s285 :=
          (step_bne_taken (fetch_stage_at hst (off := 47) (by rfl) (decode_bne _ _ _ (by decide)) hbI0_pc)
            (by rw [hbI0_t2, getReg_zero]; exact ofNat64_ne_of_ne' (by omega) (by omega) heven)).of_state_eq
            (by rw [hbI0_pc, show pcOf 269 + signExtend13 (rel13 269 285) = pcOf 285 by decide])
        have hodd_b : (x % 2 == 0) = false := beq_false_of_ne heven
        have hspec_odd :
            (porsVerifyStep pos height auth ((x, vx) :: remTail) authIdx >>= fun (tail, authIdx', c) =>
              (fun r => (r.1, c + r.2)) <$> cont tail authIdx') =
            (let sib := if h : authIdx < PORS_MAX_AUTH then auth ⟨authIdx, h⟩ else 0#128
             let parentC := if x % 2 == 0 then hashPorsNode pos height (x / 2) vx sib
                            else hashPorsNode pos height (x / 2) sib vx
             parentC >>= fun parent =>
               porsVerifyStep pos height auth remTail (authIdx + 1) >>= fun (ps, authIdx', c) =>
                 (fun r => (r.1, (c + 1) + r.2)) <$> cont ((x / 2, parent) :: ps) authIdx') := by
          cases remTail with
          | nil => simp [porsVerifyStep, hodd_b, bind_assoc]
          | cons yv rest => simp [porsVerifyStep, hodd_b, bind_assoc]
        have hoct1_odd : (octStep (((x, vx) :: remTail).map Prod.fst)).1 =
            x / 2 :: (octStep (remTail.map Prod.fst)).1 := by
          cases remTail with
          | nil => simp [octStep]
          | cons yv rest => simp [octStep, hodd_b]
        have hoct2_odd : (octStep (((x, vx) :: remTail).map Prod.fst)).2 =
            (x ^^^ 1) :: (octStep (remTail.map Prod.fst)).2 := by
          cases remTail with
          | nil => simp [octStep]
          | cons yv rest => simp [octStep, hodd_b]
        rw [hspec_odd]
        exact hnotPair s285 7 (Steps.of_eq (Steps.trans hI0 st269) (by omega) (by omega))
          (by omega) rfl
          (by simp [s285, getReg_setPC, hbI0_gp]) (by simp [s285, getReg_setPC, hbI0_s0])
          (by simp [s285, getReg_setPC, hbI0_s1]) (by simp [s285, getReg_setPC, hbI0_s2])
          (by simp [s285, getReg_setPC, hbI0_s3]) (by simp [s285, getReg_setPC, hbI0_s4])
          (by simp [s285, getReg_setPC, hbI0_s5]) (by simp [s285, getReg_setPC, hbI0_s6])
          (by simp [s285, getReg_setPC, hbI0_s8]) (by simp [s285, getReg_setPC, hbI0_t1])
          (by simp [s285, getReg_setPC, hbI0_t2]) (fun wa => by simp [s285, getMem_setPC, hbI0_mem])
          hoct1_odd hoct2_odd

/-- 17-level Octopus climb (`idx 261..329`), matching `porsVerifyClimb`. -/
private theorem exec_stageFors_levelLoop
    {pos : BitVec 44} {auth : Fin PORS_MAX_AUTH → Bytes 16} :
    ∀ (remLevels lvl : Nat) (cur : List (Nat × Bytes 16)) (authIdx : Nat)
      (fuel maxRestCyc : Nat) (s : MachineState),
      remLevels + lvl = 17 → remLevels > 0 →
      cur ≠ [] → cur.length ≤ 9 →
      (∀ p ∈ cur, p.1 < 2 ^ remLevels) →
      (cur.map Prod.fst).Pairwise (· < ·) →
      authIdx + octAuthCount remLevels (cur.map Prod.fst) ≤ PORS_MAX_AUTH →
      6 * remLevels + 300 * (cur.length + octAuthCount remLevels (cur.map Prod.fst)) ≤ fuel →
      s.pc = pcOf 261 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s0 = pos.zeroExtend 64 →
      s.getReg s1 = BitVec.ofNat 64 (lvl + 1) →
      s.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * authIdx) →
      s.getReg s3 = BitVec.ofNat 64 cur.length →
      s.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - authIdx) →
      s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_PORS_NODE 0#8 (pos48 pos) →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
      PorsNodesAt s 0 cur →
      (∀ j : Fin PORS_MAX_AUTH, BytesAt s (BitVec.ofNat 64 (0x124 + 16 * j.val)) (auth j)) →
      ∀ (cont : List (Nat × Bytes 16) → Nat → OracleComp HashSpec (Exit × Nat)),
      (∀ (finalCur : List (Nat × Bytes 16)) (authIdx' : Nat) (s' : MachineState) (fuel' : Nat),
        finalCur.length = 1 →
        authIdx' = authIdx + octAuthCount remLevels (cur.map Prod.fst) →
        fuel - (6 * remLevels + 300 * (cur.length + octAuthCount remLevels (cur.map Prod.fst))) ≤ fuel' →
        s'.pc = pcOf 330 →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s0 = pos.zeroExtend 64 →
        s'.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * authIdx') →
        s'.getReg s8 = BitVec.ofNat 64 (PORS_MAX_AUTH - authIdx') →
        PorsNodesAt s' 0 finalCur →
        (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → s'.getMem wa = s.getMem wa) →
        ExecMatches verifyImage fuel' s' (cont finalCur authIdx') maxRestCyc) →
      ExecMatches verifyImage fuel s
        (porsVerifyClimb pos auth remLevels lvl cur authIdx >>= fun (finalCur, authIdx', c) =>
          (fun r => (r.1, c + r.2)) <$> cont finalCur authIdx')
        (6 * remLevels + 300 * (cur.length + octAuthCount remLevels (cur.map Prod.fst)) + maxRestCyc) := by
  intro remLevels
  induction remLevels with
  | zero => intro _ _ _ _ _ _ _ hgt; omega
  | succ rem' ih =>
      intro lvl cur authIdx fuel maxRestCyc s hsum _ hcur_ne hcur_le hcur_lt hcur_ss hauth_le hfuel
        hpc hgp hs0 hs1 hs2 hs3 hs8 hw0 hz48 hz56 hcur hauth cont hcont
      have hst := codeAt_verify_stageFors
      have hHI : ADDR_HASH_IN = 0x2000 := rfl
      have hMA : PORS_MAX_AUTH = 94 := rfl
      have hB1 : Steps verifyImage s 2 2 (blk_VF_B1.res.toState s) :=
        symRun_sound blk_VF_B1 (codeAt_of_stage hst (off := 39) (len := 2) (by rw [stageFors_length]; omega)) s hpc
          (by simp [blk_VF_B1.res, Result.obligs, Oblig.all])
      set b1 := blk_VF_B1.res.toState s
      have hb1_mem : ∀ wa, b1.getMem wa = s.getMem wa := fun _ => rfl
      have hoct_succ : octAuthCount (rem' + 1) (cur.map Prod.fst) =
          (octStep (cur.map Prod.fst)).2.length + octAuthCount rem' (octStep (cur.map Prod.fst)).1 :=
        octAuthCount_succ rem' (cur.map Prod.fst)
      have hbal : 2 * (octStep (cur.map Prod.fst)).1.length =
          cur.length + (octStep (cur.map Prod.fst)).2.length := by
        have h := octStep_balance (cur.map Prod.fst); rw [List.length_map] at h; omega
      have hnext_len_le : (octStep (cur.map Prod.fst)).1.length ≤ cur.length := by
        have h := octStep_len_le (cur.map Prod.fst); rw [List.length_map] at h; exact h
      have hpow_le : 2 ^ (rem' + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
      have hspec_lvl :
          (porsVerifyClimb pos auth (rem' + 1) lvl cur authIdx >>= fun (finalCur, authIdx', c) =>
            (fun r => (r.1, c + r.2)) <$> cont finalCur authIdx') =
          (porsVerifyStep pos (lvl + 1) auth cur authIdx >>= fun (nextCur, authIdx1, c1) =>
            (fun r => (r.1, c1 + r.2)) <$>
              (porsVerifyClimb pos auth rem' (lvl + 1) nextCur authIdx1 >>= fun (finalCur, authIdx', c2) =>
                (fun r => (r.1, c2 + r.2)) <$> cont finalCur authIdx')) := by
        simp only [porsVerifyClimb, bind_assoc, map_bind, Functor.map_map, pure_bind]
        refine bind_congr fun ⟨nextCur, authIdx1, c1⟩ => bind_congr fun ⟨finalCur, authIdx', c2⟩ => ?_
        congr 1; funext ⟨e, c⟩; exact Prod.ext rfl (by omega)
      have hcyc_bound :
          2 + (300 * (octStep (cur.map Prod.fst)).1.length +
            (4 + (6 * rem' + 300 * ((octStep (cur.map Prod.fst)).1.length + octAuthCount rem' (octStep (cur.map Prod.fst)).1) + maxRestCyc))) ≤
          6 * (rem' + 1) + 300 * (cur.length + octAuthCount (rem' + 1) (cur.map Prod.fst)) + maxRestCyc := by
        omega
      refine ((ExecMatches.of_steps (by omega : 2 ≤ fuel) hB1
        (maxCyc := 300 * (octStep (cur.map Prod.fst)).1.length +
          (4 + (6 * rem' + 300 * ((octStep (cur.map Prod.fst)).1.length + octAuthCount rem' (octStep (cur.map Prod.fst)).1) + maxRestCyc))) ?_).of_spec_eq hspec_lvl.symm).mono_cycles hcyc_bound
      refine exec_stageFors_innerLoop (by omega) (by omega) cur.length cur [] 0 0 cur.length authIdx
        (fuel - 2)
        (4 + (6 * rem' + 300 * ((octStep (cur.map Prod.fst)).1.length + octAuthCount rem' (octStep (cur.map Prod.fst)).1) + maxRestCyc))
        b1 (Nat.le_refl _) hcur_ne (Nat.le_refl _) (by omega) hcur_le rfl
        (fun p hp => Nat.lt_of_lt_of_le (hcur_lt p hp) hpow_le)
        (by omega) (by omega)
        (by simp [b1, blk_VF_B1.res, E.eval, pcOf])
        (by simp [b1, blk_VF_B1.res, RegFile.get, E.eval, hgp])
        (by simp [b1, blk_VF_B1.res, RegFile.get, E.eval, hs0])
        (by simp [b1, blk_VF_B1.res, RegFile.get, E.eval, hs1])
        (by simp [b1, blk_VF_B1.res, RegFile.get, E.eval, hs2])
        (by simp [b1, blk_VF_B1.res, RegFile.get, E.eval, hs3])
        (by simp [b1, blk_VF_B1.res, RegFile.get, E.eval])
        (by simp [b1, blk_VF_B1.res, RegFile.get, E.eval])
        (by simp [b1, blk_VF_B1.res, RegFile.get, E.eval, hs8])
        (by rw [hb1_mem]; exact hw0) (by rw [hb1_mem]; exact hz48) (by rw [hb1_mem]; exact hz56)
        (fun j hj => by simp at hj)
        (porsNodesAt_of_mem_eq hcur (fun _ _ => hb1_mem _) (fun _ _ => hb1_mem _) (fun _ _ => hb1_mem _))
        (fun j k hk => by
          have hlt' : (BitVec.ofNat 64 (0x124 + 16 * j.val) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
            have := j.isLt; rw [add_word_ofNat_mod _ _ (by omega)]; omega
          rw [getByte_eq_of_getMem_lt hlt' (fun wa _ _ => hb1_mem wa)]
          exact hauth j k hk)
        (fun nextCur authIdx1 =>
          porsVerifyClimb pos auth rem' (lvl + 1) nextCur authIdx1 >>= fun (finalCur, authIdx', c2) =>
            (fun r => (r.1, c2 + r.2)) <$> cont finalCur authIdx') ?_
      intro nextCur authIdx1 s326 fuel326 hnc_fst ha1_eq hf326 hpc326 hgp326 hs0_326 hs1_326
        hs2_326 hs5_326 hs8_326 hw0_326 hz48_326 hz56_326 hnc_nodes hmem326_lt
      simp only [List.nil_append, Nat.zero_add] at hnc_nodes hs5_326
      have hnc_len : nextCur.length = (octStep (cur.map Prod.fst)).1.length := by
        rw [← List.length_map Prod.fst, hnc_fst]
      have hnc_ne : nextCur ≠ [] := by
        intro hnil
        have h1 : (octStep (cur.map Prod.fst)).1 = [] := by rw [← hnc_fst, hnil]; rfl
        exact octStep_nonempty (by intro he; exact hcur_ne (List.map_eq_nil_iff.mp he)) h1
      have hnc_ss : (nextCur.map Prod.fst).Pairwise (· < ·) := by
        rw [hnc_fst]; exact octStep_strictSorted hcur_ss
      have hnc_lt : ∀ p ∈ nextCur, p.1 < 2 ^ rem' := by
        intro p hp
        have hmem_fst : p.1 ∈ (octStep (cur.map Prod.fst)).1 := by
          rw [← hnc_fst]; exact List.mem_map_of_mem hp
        obtain ⟨x, hx, hpx⟩ := octStep_fst_mem_div hmem_fst
        obtain ⟨⟨x', vx'⟩, hx', rfl⟩ := List.mem_map.mp hx
        have hxlt := hcur_lt (x', vx') hx'
        rw [Nat.pow_succ] at hxlt; omega
      have hLT : Steps verifyImage s326 3 3 (blk_VF_LT.res.toState s326) :=
        symRun_sound blk_VF_LT (codeAt_of_stage hst (off := 104) (len := 3) (by rw [stageFors_length]; omega)) s326 hpc326
          (by simp [blk_VF_LT.res, Result.obligs, Oblig.all])
      set bLT := blk_VF_LT.res.toState s326
      have hbLT_pc : bLT.pc = pcOf 329 := by simp [bLT, blk_VF_LT.res, E.eval, pcOf]
      have hbLT_s1 : bLT.getReg s1 = BitVec.ofNat 64 (lvl + 2) := by
        simp only [bLT, blk_VF_LT.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs1_326]
        exact add_ofNat_eq (c := lvl + 2) (by omega)
      have hbLT_t0 : bLT.getReg t0 = BitVec.ofNat 64 18 := by simp [bLT, blk_VF_LT.res, RegFile.get, E.eval]
      have hbLT_mem : ∀ wa, bLT.getMem wa = s326.getMem wa := fun _ => rfl
      cases rem' with
      | zero =>
          have hlvl16 : lvl + 2 = 18 := by omega
          have st329 : Steps verifyImage bLT 1 1 (bLT.setPC (pcOf 330)) :=
            (step_bltu_not_taken (fetch_stage_at hst (off := 107) (by rfl) (decode_bltu _ _ _ (by decide)) hbLT_pc)
              (by rw [hbLT_s1, hbLT_t0, hlvl16, BitVec.ult_eq_decide]; decide)).of_state_eq
              (by rw [hbLT_pc, show pcOf 329 + 4#64 = pcOf 330 by decide])
          have htail4 : Steps verifyImage s326 4 4 (bLT.setPC (pcOf 330)) :=
            Steps.of_eq (Steps.trans hLT st329) (by omega) (by omega)
          have hnc_len1 : nextCur.length = 1 := by
            rcases nextCur with _ | ⟨a, tl⟩
            · exact absurd rfl hnc_ne
            · cases tl with
              | nil => rfl
              | cons b tl' =>
                  simp only [List.map_cons, List.pairwise_cons] at hnc_ss
                  have ha0 : a.1 < 1 := hnc_lt a List.mem_cons_self
                  have hb0 : b.1 < 1 := hnc_lt b (List.mem_cons_of_mem _ List.mem_cons_self)
                  have hab : a.1 < b.1 := hnc_ss.1 b.1 List.mem_cons_self
                  omega
          have hspec_base :
              (porsVerifyClimb pos auth 0 (lvl + 1) nextCur authIdx1 >>= fun (finalCur, authIdx', c2) =>
                (fun r => (r.1, c2 + r.2)) <$> cont finalCur authIdx') =
              cont nextCur authIdx1 := by
            simp [porsVerifyClimb]
          refine ((ExecMatches.of_steps (by omega : 4 ≤ fuel326) htail4
            (maxCyc := maxRestCyc) ?_).of_spec_eq hspec_base.symm).mono_cycles (by omega)
          have hoct0 : octAuthCount 0 (octStep (cur.map Prod.fst)).1 = 0 := by
            simp [octAuthCount, octAuthCoords]
          exact hcont nextCur authIdx1 (bLT.setPC (pcOf 330)) (fuel326 - 4) hnc_len1
            (by rw [ha1_eq, hoct_succ, hoct0, Nat.add_zero])
            (by omega) rfl
            (by simp [getReg_setPC, bLT, blk_VF_LT.res, RegFile.get, E.eval, hgp326])
            (by simp [getReg_setPC, bLT, blk_VF_LT.res, RegFile.get, E.eval, hs0_326])
            (by simp [getReg_setPC, bLT, blk_VF_LT.res, RegFile.get, E.eval, hs2_326])
            (by simp [getReg_setPC, bLT, blk_VF_LT.res, RegFile.get, E.eval, hs8_326])
            (porsNodesAt_of_mem_eq hnc_nodes (fun _ _ => by rw [getMem_setPC, hbLT_mem])
              (fun _ _ => by rw [getMem_setPC, hbLT_mem]) (fun _ _ => by rw [getMem_setPC, hbLT_mem]))
            (fun wa hwa hltw => by rw [getMem_setPC, hbLT_mem, hmem326_lt wa hwa hltw, hb1_mem])
      | succ rem'' =>
          have hlvl_lt : lvl + 2 < 18 := by omega
          have st329 : Steps verifyImage bLT 1 1 (bLT.setPC (pcOf 261)) :=
            (step_bltu_taken (fetch_stage_at hst (off := 107) (by rfl) (decode_bltu _ _ _ (by decide)) hbLT_pc)
              (by rw [hbLT_s1, hbLT_t0, BitVec.ult_eq_decide, decide_eq_true_eq,
                    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlvl_lt)).of_state_eq
              (by rw [hbLT_pc, show pcOf 329 + signExtend13 (rel13 329 261) = pcOf 261 by decide])
          have htail4 : Steps verifyImage s326 4 4 (bLT.setPC (pcOf 261)) :=
            Steps.of_eq (Steps.trans hLT st329) (by omega) (by omega)
          have hnext_auth_eq : octAuthCount (rem'' + 1) (nextCur.map Prod.fst) =
              octAuthCount (rem'' + 1) (octStep (cur.map Prod.fst)).1 := by rw [hnc_fst]
          refine (ExecMatches.of_steps (by omega : 4 ≤ fuel326) htail4
            (maxCyc := 6 * (rem'' + 1) + 300 * (nextCur.length + octAuthCount (rem'' + 1) (nextCur.map Prod.fst)) + maxRestCyc) ?_).mono_cycles (by
            rw [hnc_len, hnext_auth_eq])
          refine ih (lvl + 1) nextCur authIdx1 (fuel326 - 4) maxRestCyc (bLT.setPC (pcOf 261))
            (by omega) (by omega) hnc_ne (by omega) hnc_lt hnc_ss
            (by rw [ha1_eq, hnext_auth_eq]; omega)
            (by rw [hnc_len, hnext_auth_eq]; omega) rfl
            (by simp [getReg_setPC, bLT, blk_VF_LT.res, RegFile.get, E.eval, hgp326])
            (by simp [getReg_setPC, bLT, blk_VF_LT.res, RegFile.get, E.eval, hs0_326])
            (by rw [getReg_setPC, hbLT_s1])
            (by simp [getReg_setPC, bLT, blk_VF_LT.res, RegFile.get, E.eval, hs2_326])
            (by simp [getReg_setPC, bLT, blk_VF_LT.res, RegFile.get, E.eval, hs5_326])
            (by simp [getReg_setPC, bLT, blk_VF_LT.res, RegFile.get, E.eval, hs8_326])
            (by rw [getMem_setPC, hbLT_mem, hw0_326])
            (by rw [getMem_setPC, hbLT_mem, hz48_326])
            (by rw [getMem_setPC, hbLT_mem, hz56_326])
            (porsNodesAt_of_mem_eq hnc_nodes (fun _ _ => by rw [getMem_setPC, hbLT_mem])
              (fun _ _ => by rw [getMem_setPC, hbLT_mem]) (fun _ _ => by rw [getMem_setPC, hbLT_mem]))
            (fun j k hk => by
              have hlt' : (BitVec.ofNat 64 (0x124 + 16 * j.val) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
                have := j.isLt; rw [add_word_ofNat_mod _ _ (by omega)]; omega
              rw [getByte_eq_of_getMem_lt (s1 := bLT.setPC (pcOf 261)) (s2 := s) hlt' (fun wa hwa hltw => by
                rw [getMem_setPC, hbLT_mem, hmem326_lt wa hwa hltw, hb1_mem])]
              exact hauth j k hk)
            cont ?_
          intro finalCur authIdx' s' fuel' hfl ha'_eq hf' hpc' hgp' hs0' hs2' hs8' hnodes' hmem'
          exact hcont finalCur authIdx' s' fuel' hfl
            (by rw [ha'_eq, ha1_eq, hnext_auth_eq, hoct_succ]; omega)
            (by rw [hnc_len, hnext_auth_eq] at hf'; omega)
            hpc' hgp' hs0' hs2' hs8' hnodes'
            (fun wa hwa hltw => by rw [hmem' wa hwa hltw, getMem_setPC, hbLT_mem, hmem326_lt wa hwa hltw, hb1_mem])

/-! ### 5. Phase C (`idx 330..346`): Trailing zero-pad check (`porsAuthPadZero`) + root copy -/

private theorem porsAuthPadZero_iff (auth : Fin PORS_MAX_AUTH → Bytes 16) (authUsed : Nat) :
    porsAuthPadZero auth authUsed = true ↔
      ∀ j : Fin PORS_MAX_AUTH, authUsed ≤ j.val → auth j = 0#128 := by
  unfold porsAuthPadZero
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have h1 := h j (List.mem_finRange j)
    have hlt : ¬ j.val < authUsed := by omega
    simp only [hlt, decide_false, Bool.false_or, beq_iff_eq] at h1
    exact h1
  · intro h j _
    by_cases hlt : j.val < authUsed
    · simp [hlt]
    · simp [hlt, h j (by omega)]

private theorem words16_or_zero_iff (v : Bytes 16) :
    (v.extractLsb' 0 64 ||| v.extractLsb' 64 64) = 0#64 ↔ v = 0#128 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have hb := congrArg (fun w : Word => w.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
        h64, decide_true, Bool.true_and, Nat.zero_add, Bool.or_eq_false_iff] at hb
      simp [hb.1]
    · have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) h
      have hlt : i - 64 < 64 := by omega
      have hadd : 64 + (i - 64) = i := by omega
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
        hlt, decide_true, Bool.true_and, hadd, Bool.or_eq_false_iff] at hb
      simp [hb.2]
  · intro hv; subst hv; decide

private theorem exec_stageFors_padLoop
    {pos : BitVec 44} {auth : Fin PORS_MAX_AUTH → Bytes 16} {root : Bytes 16} :
    ∀ (authRem authIdx : Nat) (fuel maxRestCyc : Nat) (s : MachineState),
      authIdx + authRem = PORS_MAX_AUTH →
      130 * authRem + 10 ≤ fuel →
      s.pc = pcOf 330 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s0 = pos.zeroExtend 64 →
      s.getReg s2 = BitVec.ofNat 64 (0x124 + 16 * authIdx) →
      s.getReg s8 = BitVec.ofNat 64 authRem →
      Words16At s (BitVec.ofNat 64 ADDR_PORS_VALS) root →
      (∀ j : Fin PORS_MAX_AUTH, BytesAt s (BitVec.ofNat 64 (0x124 + 16 * j.val)) (auth j)) →
      ∀ (cont : OracleComp HashSpec (Exit × Nat)),
      (∀ (s' : MachineState) (fuel' : Nat),
        fuel - (130 * authRem + 10) ≤ fuel' →
        s'.pc = pcOf IDX_HT →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s0 = pos.zeroExtend 64 →
        s'.getReg s2 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) →
        Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) root →
        (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → s'.getMem wa = s.getMem wa) →
        ExecMatches verifyImage fuel' s' cont maxRestCyc) →
      ExecMatches verifyImage fuel s
        (if porsAuthPadZero auth authIdx then cont else pure (.failure, 0))
        (130 * authRem + 10 + maxRestCyc) := by
  intro authRem
  induction authRem with
  | zero =>
      intro authIdx fuel maxRestCyc s hsum hfuel hpc hgp hs0 hs2 hs8 hroot hauth cont hcont
      have hst := codeAt_verify_stageFors
      have hS : SCRATCH_BASE = 0x2000 := rfl
      have hCN : ADDR_CUR_NODE = 0x21A0 := rfl
      have hPV : ADDR_PORS_VALS = 0x2480 := rfl
      have hMA : PORS_MAX_AUTH = 94 := rfl
      have hpad_true : porsAuthPadZero auth authIdx = true :=
        (porsAuthPadZero_iff auth authIdx).mpr (fun j hj => absurd hj (by omega))
      rw [hpad_true, if_pos rfl]
      let s343 := s.setPC (pcOf 343)
      have st330 : Steps verifyImage s 1 1 s343 :=
        (step_beq_taken (fetch_stage_at hst (off := 108) (by rfl) (decode_beq _ _ _ (by decide)) hpc)
          (by rw [hs8, getReg_zero])).of_state_eq
          (by rw [hpc, show pcOf 330 + signExtend13 (rel13 330 343) = pcOf 343 by decide])
      have hOK : Steps verifyImage s343 4 4 (blk_VF_OK.res.toState s343) :=
        symRun_sound blk_VF_OK (codeAt_of_stage hst (off := 121) (len := 4) (by rw [stageFors_length])) s343 rfl
          (by simp [blk_VF_OK.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, s343, getReg_setPC, hgp, hS]; decide)
      set bOK := blk_VF_OK.res.toState s343
      have hsteps5 : Steps verifyImage s 5 5 bOK :=
        Steps.of_eq (Steps.trans st330 hOK) (by omega) (by omega)
      refine (ExecMatches.of_steps (by omega : 5 ≤ fuel) hsteps5 (maxCyc := maxRestCyc) ?_).mono_cycles (by omega)
      have hbOK_cur : Words16At bOK (BitVec.ofNat 64 ADDR_CUR_NODE) root := by
        constructor
        · simp only [bOK, blk_VF_OK.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            s343, getReg_setPC, getMem_setPC, hgp, hS, hCN]
          simp only [← BitVec.ofNat_add]
          rw [if_neg (by decide), if_pos (by decide)]
          exact hroot.1
        · rw [add_ofNat_8]
          simp only [bOK, blk_VF_OK.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            s343, getReg_setPC, getMem_setPC, hgp, hS, hCN, ← BitVec.ofNat_add]
          rw [if_pos (by decide), show BitVec.ofNat 64 (8192 + 1160) = BitVec.ofNat 64 ADDR_PORS_VALS + 8#64 by decide]
          exact hroot.2
      have hbOK_mem_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → bOK.getMem wa = s.getMem wa := by
        intro wa _ hltw
        rw [Result.toState_getMem_frame blk_VF_OK.res s343 wa (by
          simp only [blk_VF_OK.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl)
          · simp only [Addr.eval, E.eval, BinOp.eval, s343, getReg_setPC, hgp, hS]
            intro h; rw [h] at hltw; revert hltw; decide
          · simp only [Addr.eval, E.eval, BinOp.eval, s343, getReg_setPC, hgp, hS]
            intro h; rw [h] at hltw; revert hltw; decide), getMem_setPC]
      exact hcont bOK (fuel - 5) (by omega)
        (by simp [bOK, blk_VF_OK.res, E.eval, pcOf, IDX_HT])
        (by simp [bOK, blk_VF_OK.res, RegFile.get, E.eval, s343, getReg_setPC, hgp])
        (by simp [bOK, blk_VF_OK.res, RegFile.get, E.eval, s343, getReg_setPC, hs0])
        (by simp [bOK, blk_VF_OK.res, RegFile.get, E.eval, s343, getReg_setPC, hs2]
            have h94 : authIdx = 94 := by omega
            rw [h94]; decide)
        hbOK_cur hbOK_mem_lt
  | succ rem' ih =>
      intro authIdx fuel maxRestCyc s hsum hfuel hpc hgp hs0 hs2 hs8 hroot hauth cont hcont
      have hst := codeAt_verify_stageFors
      have hS : SCRATCH_BASE = 0x2000 := rfl
      have hHI : ADDR_HASH_IN = 0x2000 := rfl
      have hAUX : ADDR_AUX_NODE = 0x21E0 := rfl
      have hPV : ADDR_PORS_VALS = 0x2480 := rfl
      have hMA : PORS_MAX_AUTH = 94 := rfl
      have hM : MEMORY_BYTES = 2 ^ 24 := rfl
      have hai_lt : authIdx < PORS_MAX_AUTH := by omega
      set slot := auth ⟨authIdx, hai_lt⟩
      let s331 := s.setPC (pcOf 331)
      have st330 : Steps verifyImage s 1 1 s331 :=
        (step_beq_not_taken (fetch_stage_at hst (off := 108) (by rfl) (decode_beq _ _ _ (by decide)) hpc)
          (by rw [hs8, getReg_zero]; exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).of_state_eq
          (by rw [hpc, show pcOf 330 + 4#64 = pcOf 331 by decide])
      have hP0 : Steps verifyImage s331 4 4 (blk_VF_P0.res.toState s331) :=
        symRun_sound blk_VF_P0 (codeAt_of_stage hst (off := 109) (len := 4) (by rw [stageFors_length]; omega)) s331 rfl
          (by simp [blk_VF_P0.res, Result.obligs, Oblig.all])
      set bP0 := blk_VF_P0.res.toState s331
      have hbP0_ra : bP0.getReg ra = pcOf 335 := by simp [bP0, blk_VF_P0.res, RegFile.get, E.eval, pcOf]
      have hbP0_a0 : bP0.getReg a0 = BitVec.ofNat 64 ADDR_AUX_NODE := by
        simp [bP0, blk_VF_P0.res, RegFile.get, E.eval, BinOp.eval, s331, getReg_setPC, hgp, hS, hAUX]
      have hbP0_a1 : bP0.getReg a1 = BitVec.ofNat 64 (0x124 + 16 * authIdx) := by
        simp [bP0, blk_VF_P0.res, RegFile.get, E.eval, s331, getReg_setPC, hs2]
      have hbP0_a2 : bP0.getReg a2 = 16#64 := by simp [bP0, blk_VF_P0.res, RegFile.get, E.eval]
      have hbP0_mem : ∀ wa, bP0.getMem wa = s.getMem wa := fun _ => by
        simp [bP0, blk_VF_P0.res, Result.toState_getMem, memEval, s331, getMem_setPC]
      obtain ⟨mP, hmP_st, hmP_pc, hmP_keep, hmP_cp, hmP_fr⟩ :=
        procMemcpyBytes_spec codeAt_verify_memcpyBytes 16 bP0
          (by simp [bP0, blk_VF_P0.res, E.eval, pcOf, OFF_MEMCPY_BYTES]) hbP0_a2
          (by rw [hbP0_a0]; decide)
          (by rw [hbP0_a1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (Or.inr (by rw [hbP0_a0, hbP0_a1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
          (by rw [hbP0_ra]; decide)
      have hmP_pc' : mP.pc = pcOf 335 := by rw [hmP_pc, hbP0_ra]
      have hmP_gp : mP.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        rw [hmP_keep gp (by decide) (by decide) (by decide) (by decide)]
        simp [bP0, blk_VF_P0.res, RegFile.get, E.eval, s331, getReg_setPC, hgp]
      have hmP_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
          (wa.toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ wa.toNat) → mP.getMem wa = s.getMem wa := by
        intro wa hwa hrng hdisj
        rw [← hbP0_mem wa]
        refine getMem_eq_of_getByte_eq hwa hrng (fun k hk => ?_)
        have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hmP_fr _ (by rw [hbP0_a0, hto, show (BitVec.ofNat 64 ADDR_AUX_NODE).toNat = ADDR_AUX_NODE by decide]; omega)
      have hmP_slot : Words16At mP (BitVec.ofNat 64 ADDR_AUX_NODE) slot := by
        have hb : BytesAt mP (BitVec.ofNat 64 ADDR_AUX_NODE) slot := by
          intro k hk
          have hcp := hmP_cp k hk; rw [hbP0_a0, hbP0_a1] at hcp; rw [hcp]
          have hlt' : (BitVec.ofNat 64 (0x124 + 16 * authIdx) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
            rw [add_word_ofNat_mod _ _ (by omega)]; omega
          rw [getByte_eq_of_getMem_lt hlt' (fun wa _ _ => hbP0_mem wa)]
          exact hauth ⟨authIdx, hai_lt⟩ k hk
        exact words16At_of_bytesAt (by decide) (by decide) hb
      have hP1 : Steps verifyImage mP 3 3 (blk_VF_P1.res.toState mP) :=
        symRun_sound blk_VF_P1 (codeAt_of_stage hst (off := 113) (len := 3) (by rw [stageFors_length]; omega)) mP hmP_pc'
          (by simp [blk_VF_P1.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hmP_gp]; decide)
      set bP1 := blk_VF_P1.res.toState mP
      have hbP1_pc : bP1.pc = pcOf 338 := by simp [bP1, blk_VF_P1.res, E.eval, pcOf]
      have hbP1_t0 : bP1.getReg t0 = (slot.extractLsb' 0 64 ||| slot.extractLsb' 64 64) := by
        have h0 : BitVec.ofNat 64 SCRATCH_BASE + 0x1E0#64 = BitVec.ofNat 64 ADDR_AUX_NODE := by decide
        have h1 : BitVec.ofNat 64 SCRATCH_BASE + 0x1E8#64 = BitVec.ofNat 64 ADDR_AUX_NODE + 8#64 := by decide
        simp only [bP1, blk_VF_P1.res, Result.toState_getReg, RegFile.get, Addr.eval, E.eval, BinOp.eval,
          hmP_gp, h0, h1, hmP_slot.1, hmP_slot.2]
      have hpre122 : Steps verifyImage s 122 122 bP1 :=
        Steps.of_eq (Steps.trans st330 (Steps.trans hP0 (Steps.trans hmP_st hP1))) (by omega) (by omega)
      by_cases hzero : slot = 0#128
      · have hpad_step : porsAuthPadZero auth authIdx = porsAuthPadZero auth (authIdx + 1) := by
          cases h1 : porsAuthPadZero auth authIdx <;> cases h2 : porsAuthPadZero auth (authIdx + 1)
          · rfl
          · exfalso
            have h2' := (porsAuthPadZero_iff auth (authIdx + 1)).mp h2
            have h1' : porsAuthPadZero auth authIdx = true := (porsAuthPadZero_iff auth authIdx).mpr (fun j hj => by
              by_cases hjeq : j.val = authIdx
              · have : j = ⟨authIdx, hai_lt⟩ := Fin.ext hjeq; rw [this]; exact hzero
              · exact h2' j (by omega))
            rw [h1'] at h1; cases h1
          · exfalso
            have h1' := (porsAuthPadZero_iff auth authIdx).mp h1
            have h2' : porsAuthPadZero auth (authIdx + 1) = true := (porsAuthPadZero_iff auth (authIdx + 1)).mpr (fun j hj =>
              h1' j (by omega))
            rw [h2'] at h2; cases h2
          · rfl
        rw [hpad_step]
        let s340 := bP1.setPC (pcOf 340)
        have st338 : Steps verifyImage bP1 1 1 s340 :=
          (step_beq_taken (fetch_stage_at hst (off := 116) (by rfl) (decode_beq _ _ _ (by decide)) hbP1_pc)
            (by rw [hbP1_t0, (words16_or_zero_iff slot).mpr hzero, getReg_zero])).of_state_eq
            (by rw [hbP1_pc, show pcOf 338 + signExtend13 (rel13 338 340) = pcOf 340 by decide])
        have hP2 : Steps verifyImage s340 3 3 (blk_VF_P2.res.toState s340) :=
          symRun_sound blk_VF_P2 (codeAt_of_stage hst (off := 118) (len := 3) (by rw [stageFors_length]; omega)) s340 rfl
            (by simp [blk_VF_P2.res, Result.obligs, Oblig.all])
        set bP2 := blk_VF_P2.res.toState s340
        have hstep126 : Steps verifyImage s 126 126 bP2 :=
          Steps.of_eq (Steps.trans hpre122 (Steps.trans st338 hP2)) (by omega) (by omega)
        have hbP2_mem : ∀ wa, bP2.getMem wa = mP.getMem wa := fun _ => by
          simp [bP2, blk_VF_P2.res, Result.toState_getMem, memEval, s340, getMem_setPC, bP1, blk_VF_P1.res]
        refine (ExecMatches.of_steps (by omega : 126 ≤ fuel) hstep126 (maxCyc := 130 * rem' + 10 + maxRestCyc) ?_).mono_cycles (by omega)
        refine ih (authIdx + 1) (fuel - 126) maxRestCyc bP2 (by omega) (by omega)
          (by simp [bP2, blk_VF_P2.res, E.eval, pcOf])
          (by simp [bP2, blk_VF_P2.res, RegFile.get, E.eval, s340, getReg_setPC, bP1, blk_VF_P1.res, hmP_gp])
          (by simp only [bP2, blk_VF_P2.res, Result.toState_getReg, RegFile.get, E.eval, s340, getReg_setPC, bP1, blk_VF_P1.res]
              rw [hmP_keep s0 (by decide) (by decide) (by decide) (by decide)]
              simp [bP0, blk_VF_P0.res, RegFile.get, E.eval, s331, getReg_setPC, hs0])
          (by simp only [bP2, blk_VF_P2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
                s340, getReg_setPC, bP1, blk_VF_P1.res]
              rw [hmP_keep s2 (by decide) (by decide) (by decide) (by decide)]
              simp only [bP0, blk_VF_P0.res, Result.toState_getReg, RegFile.get, E.eval, s331, getReg_setPC, hs2]
              exact add_ofNat_eq (c := 0x124 + 16 * (authIdx + 1)) (by omega))
          (by simp only [bP2, blk_VF_P2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
                s340, getReg_setPC, bP1, blk_VF_P1.res]
              rw [hmP_keep s8 (by decide) (by decide) (by decide) (by decide)]
              simp only [bP0, blk_VF_P0.res, Result.toState_getReg, RegFile.get, E.eval, s331, getReg_setPC, hs8]
              have h1 : (18446744073709551615#64 : Word) = signExtend12 0xFFF#12 := by decide
              rw [h1, sub1_ofNat_eq (by omega : 0 < rem' + 1), Nat.add_sub_cancel])
          ⟨by rw [hbP2_mem, hmP_mem_out _ (by decide) (by decide) (Or.inr (by decide))]; exact hroot.1,
           by rw [hbP2_mem, hmP_mem_out _ (by decide) (by decide) (Or.inr (by decide))]; exact hroot.2⟩
          (fun j k hk => by
            have hlt' : (BitVec.ofNat 64 (0x124 + 16 * j.val) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
              have := j.isLt; rw [add_word_ofNat_mod _ _ (by omega)]; omega
            rw [getByte_eq_of_getMem_lt (s1 := bP2) (s2 := s) hlt' (fun wa hwa hltw => by
              rw [hbP2_mem, hmP_mem_out wa hwa (by omega) (Or.inl (by omega))])]
            exact hauth j k hk)
          cont ?_
        intro s' fuel' hf' hpc' hgp' hs0' hs2' hcur' hmem'
        exact hcont s' fuel' (by omega) hpc' hgp' hs0' hs2' hcur'
          (fun wa hwa hltw => by rw [hmem' wa hwa hltw, hbP2_mem, hmP_mem_out wa hwa (by omega) (Or.inl (by omega))])
      · have hpad_false : porsAuthPadZero auth authIdx = false := by
          apply Bool.eq_false_iff.mpr; intro ht
          exact hzero ((porsAuthPadZero_iff auth authIdx).mp ht ⟨authIdx, hai_lt⟩ (Nat.le_refl _))
        rw [hpad_false]; simp only [Bool.false_eq_true, ↓reduceIte]
        let s339 := bP1.setPC (pcOf 339)
        have st338 : Steps verifyImage bP1 1 1 s339 :=
          (step_beq_not_taken (fetch_stage_at hst (off := 116) (by rfl) (decode_beq _ _ _ (by decide)) hbP1_pc)
            (by rw [hbP1_t0, getReg_zero]; intro heq; exact hzero ((words16_or_zero_iff slot).mp heq))).of_state_eq
            (by rw [hbP1_pc, show pcOf 338 + 4#64 = pcOf 339 by decide])
        let sFail := s339.setPC (pcOf OFF_HALT_FAIL)
        have st339 : Steps verifyImage s339 1 1 sFail :=
          (step_jal (fetch_stage_at hst (off := 117) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq
            (by simp only [sFail, s339, setReg_zero, pc_setPC', setPC_setPC,
                  show pcOf 339 + signExtend21 (back21 339 OFF_HALT_FAIL) = pcOf OFF_HALT_FAIL by decide])
        have hstep124 : Steps verifyImage s 124 124 sFail :=
          Steps.of_eq (Steps.trans hpre122 (Steps.trans st338 st339)) (by omega) (by omega)
        exact (ExecMatches.of_steps (by omega : 124 ≤ fuel) hstep124
          (ExecMatches.of_haltFail (by omega) codeAt_verify_haltFail rfl)).mono_cycles (by omega)

/-! ### 6. Top-level Stage 2 theorem `exec_stageFors_core` (`≤ 46,000` cycles) -/

theorem exec_stageFors_core
    {pos : BitVec 44} {idxs : Fin 9 → BitVec 17} {sig : ForsSig}
    (hgood : porsIdxGood idxs = true)
    {fuel maxRestCyc : Nat} {s : MachineState}
    (hfuel : 46000 ≤ fuel)
    (hpc : s.pc = pcOf IDX_FORS)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs0 : s.getReg s0 = pos.zeroExtend 64)
    (hidxs : PorsIdxsAt s (porsSorted idxs))
    (hsk : ∀ t : Fin 9, BytesAt s (BitVec.ofNat 64 (0x94 + 16 * t.val)) (sig.skVals t))
    (hauth : ∀ j : Fin PORS_MAX_AUTH, BytesAt s (BitVec.ofNat 64 (0x124 + 16 * j.val)) (sig.auth j))
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (forsRoot : Bytes 16) (s' : MachineState) (fuel' : Nat),
      fuel - 46000 ≤ fuel' →
      s'.pc = pcOf IDX_HT →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s0 = pos.zeroExtend 64 →
      s'.getReg s2 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) →
      Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) forsRoot →
      (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → s'.getMem wa = s.getMem wa) →
      ExecMatches verifyImage fuel' s' (cont forsRoot) maxRestCyc) :
    ExecMatches verifyImage fuel s
      (forsVerify pos idxs sig >>= fun (rootOpt, forsComp) =>
        match rootOpt with
        | none => pure (.failure, forsComp)
        | some root => (fun r => (r.1, forsComp + r.2)) <$> cont root)
      (46000 + maxRestCyc) := by
  have hsorted_len : (porsSorted idxs).length = 9 := porsSorted_length idxs
  have hsorted_lt : ∀ x ∈ porsSorted idxs, x < 2 ^ 17 := fun _ hx => porsSorted_lt idxs hx
  have hsorted_ss : (porsSorted idxs).Pairwise (· < ·) := by
    have ⟨hinj, _⟩ := (porsIdxGood_iff idxs).mp hgood
    exact (strictSorted_iff_pairwise_lt _).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hinj)
  have hoct_le : octAuthCount PORS_A (porsSorted idxs) ≤ PORS_MAX_AUTH :=
    ((porsIdxGood_iff idxs).mp hgood).2
  set sorted := porsSorted idxs
  have hst := codeAt_verify_stageFors
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
  have hPV : ADDR_PORS_VALS = 0x2480 := rfl
  have hMA : PORS_MAX_AUTH = 94 := rfl
  -- 1. Phase A setup: `blk_VF_A0` (`222..232`, 11 insns) -> `pcOf 233`
  have hA0 : Steps verifyImage s 11 11 (blk_VF_A0.res.toState s) :=
    symRun_sound blk_VF_A0 (codeAt_of_stage hst (off := 0) (len := 11) (by rw [stageFors_length]; omega)) s hpc
      (by simp [blk_VF_A0.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp]; decide)
  set bA0 := blk_VF_A0.res.toState s
  have hbA0_mem_ne : ∀ wa : Word,
      wa ≠ BitVec.ofNat 64 ADDR_HASH_IN →
      wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) →
      wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) →
      wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 48) →
      wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 56) →
      bA0.getMem wa = s.getMem wa := by
    intro wa h0 h32 h40 h48 h56
    apply Result.toState_getMem_frame blk_VF_A0.res s wa
    simp only [blk_VF_A0.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · simp only [Addr.eval, E.eval, BinOp.eval, hgp, hS]; rw [← BitVec.ofNat_add]; exact h56
    · simp only [Addr.eval, E.eval, BinOp.eval, hgp, hS]; rw [← BitVec.ofNat_add]; exact h48
    · simp only [Addr.eval, E.eval, BinOp.eval, hgp, hS]; rw [← BitVec.ofNat_add]; exact h40
    · simp only [Addr.eval, E.eval, BinOp.eval, hgp, hS]; rw [← BitVec.ofNat_add]; exact h32
    · simp only [Addr.eval, E.eval, BinOp.eval, hgp, hS, BitVec.add_zero]; exact h0
  have hbA0_mem_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → bA0.getMem wa = s.getMem wa := by
    intro wa _ hltw
    exact hbA0_mem_ne wa
      (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
      (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
      (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
      (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
      (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
  have hspec_all :
      (forsVerify pos idxs sig >>= fun (rootOpt, forsComp) =>
        match rootOpt with
        | none => pure (.failure, forsComp)
        | some root => (fun r => (r.1, forsComp + r.2)) <$> cont root) =
      (porsVerifyLeaves pos sorted sig.skVals 9 0 >>= fun leaves =>
        (fun r => (r.1, 9 + r.2)) <$>
          (porsVerifyClimb pos sig.auth 17 0 leaves 0 >>= fun (top, authUsed, climbComp) =>
            (fun r => (r.1, climbComp + r.2)) <$>
              (if porsAuthPadZero sig.auth authUsed then
                 match top with
                 | [(_, root)] => cont root
                 | _ => pure (.failure, 0)
               else pure (.failure, 0)))) := by
    unfold forsVerify
    simp only [PORS_K, PORS_A, bind_assoc, map_bind, Functor.map_map]
    refine bind_congr fun leaves => bind_congr fun ⟨top, authUsed, climbComp⟩ => ?_
    cases hpad : porsAuthPadZero sig.auth authUsed with
    | false => simp [Nat.add_assoc]
    | true =>
        cases top with
        | nil => simp [Nat.add_assoc]
        | cons hd tl =>
            cases tl with
            | nil =>
                simp only [ite_true, pure_bind, Functor.map_map]
                congr 1; funext ⟨e, c⟩; exact Prod.ext rfl (by omega)
            | cons _ _ => simp [Nat.add_assoc]
  refine ((ExecMatches.of_steps (by omega : 11 ≤ fuel) hA0
    (maxCyc := 270 * 9 + (8 + (6 * 17 + 300 * (9 + octAuthCount 17 sorted) + (130 * 94 + 10 + maxRestCyc)))) ?_).of_spec_eq hspec_all.symm).mono_cycles (by
      have : octAuthCount 17 sorted ≤ 94 := hoct_le; omega)
  refine exec_stageFors_leafLoop hsorted_len hsorted_lt 9 0 [] (fuel - 11)
    (8 + (6 * 17 + 300 * (9 + octAuthCount 17 sorted) + (130 * 94 + 10 + maxRestCyc)))
    bA0 rfl (by omega) rfl (by omega)
    (by simp [bA0, blk_VF_A0.res, E.eval, pcOf])
    (by simp [bA0, blk_VF_A0.res, RegFile.get, E.eval, hgp])
    (by simp [bA0, blk_VF_A0.res, RegFile.get, E.eval, hs0])
    (by simp [bA0, blk_VF_A0.res, RegFile.get, E.eval])
    (by simp [bA0, blk_VF_A0.res, RegFile.get, E.eval, BinOp.eval, hgp, hS, hPI])
    (by simp [bA0, blk_VF_A0.res, RegFile.get, E.eval, BinOp.eval, hgp, hS, hPV])
    (by simp [bA0, blk_VF_A0.res, RegFile.get, E.eval])
    (by simp only [bA0, blk_VF_A0.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          hgp, hs0, hS, hHI, show (16#64 : Word).toNat % 64 = 16 by decide]
        simp only [show (8192#64 : Word) = 8192#64 + 56#64 ↔ False by decide, ite_false,
          show (8192#64 : Word) = 8192#64 + 48#64 ↔ False by decide,
          show (8192#64 : Word) = 8192#64 + 40#64 ↔ False by decide,
          show (8192#64 : Word) = 8192#64 + 32#64 ↔ False by decide,
          show (8192#64 : Word) = 8192#64 + 0#64 ↔ True by decide, ite_true]
        exact addrHdrW0_pors_eq TAG_PORS_LEAF pos)
    (by simp [bA0, blk_VF_A0.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hgp, hS, hHI])
    (by simp [bA0, blk_VF_A0.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hgp, hS, hHI])
    (by simp [bA0, blk_VF_A0.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hgp, hS, hHI])
    (by simp [bA0, blk_VF_A0.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hgp, hS, hHI])
    ⟨hidxs.1, fun m => by
      have hm := m.isLt
      rw [hbA0_mem_ne _ (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))]
      exact hidxs.2 m⟩
    (fun j hj => by simp at hj)
    (fun t k hk => by
      have hlt' : (BitVec.ofNat 64 (0x94 + 16 * t.val) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
        have := t.isLt; rw [add_word_ofNat_mod _ _ (by omega)]; omega
      rw [getByte_eq_of_getMem_lt hlt' hbA0_mem_lt]; exact hsk t k hk)
    _ ?_
  intro leaves s253 fuel253 hleaves_fst hf253 hpc253 hgp253 hs0_253 hs2_253 hleaves_nodes hmem253_lt
  rw [List.drop_zero, List.take_of_length_le (by rw [hsorted_len])] at hleaves_fst
  simp only [List.nil_append] at hleaves_nodes
  have hleaves_len : leaves.length = 9 := by rw [← List.length_map Prod.fst, hleaves_fst, hsorted_len]
  have hleaves_ne : leaves ≠ [] := by intro h; rw [h] at hleaves_len; cases hleaves_len
  have hleaves_lt : ∀ p ∈ leaves, p.1 < 2 ^ 17 := fun p hp =>
    hsorted_lt p.1 (by rw [← hleaves_fst]; exact List.mem_map_of_mem hp)
  have hleaves_ss : (leaves.map Prod.fst).Pairwise (· < ·) := by rw [hleaves_fst]; exact hsorted_ss
  -- 2. Phase B setup: `blk_VF_B0` (`253..260`, 8 insns) -> `pcOf 261`
  have hB0 : Steps verifyImage s253 8 8 (blk_VF_B0.res.toState s253) :=
    symRun_sound blk_VF_B0 (codeAt_of_stage hst (off := 31) (len := 8) (by rw [stageFors_length]; omega)) s253 hpc253
      (by simp [blk_VF_B0.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp253]; decide)
  set bB0 := blk_VF_B0.res.toState s253
  have hbB0_mem_ne : ∀ {wa : Word},
      wa ≠ BitVec.ofNat 64 ADDR_HASH_IN →
      wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 48) →
      wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 56) →
      bB0.getMem wa = s253.getMem wa := by
    intro wa h0 h48 h56
    apply Result.toState_getMem_frame blk_VF_B0.res s253 wa
    simp only [blk_VF_B0.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    · simp only [Addr.eval, E.eval, BinOp.eval, hgp253, hS]; rw [← BitVec.ofNat_add]; exact h56
    · simp only [Addr.eval, E.eval, BinOp.eval, hgp253, hS]; rw [← BitVec.ofNat_add]; exact h48
    · simp only [Addr.eval, E.eval, BinOp.eval, hgp253, hS, BitVec.add_zero]; exact h0
  have hbB0_mem_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → bB0.getMem wa = s.getMem wa := by
    intro wa hwa hltw
    rw [hbB0_mem_ne (wa := wa)
      (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
      (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega)
      (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at hltw; omega),
      hmem253_lt wa hwa hltw, hbA0_mem_lt wa hwa hltw]
  refine ExecMatches.of_steps (by omega : 8 ≤ fuel253) hB0 ?_
  -- 3. Phase B climb (`exec_stageFors_levelLoop`, `261..329` -> `330`)
  refine (exec_stageFors_levelLoop (pos := pos) 17 0 leaves 0 (fuel253 - 8) (130 * 94 + 10 + maxRestCyc) bB0
    rfl (by omega) hleaves_ne (by omega) hleaves_lt hleaves_ss
    (by rw [hleaves_fst, Nat.zero_add]; exact hoct_le)
    (by rw [hleaves_len, hleaves_fst]; have : octAuthCount 17 sorted ≤ 94 := hoct_le; omega)
    (by simp [bB0, blk_VF_B0.res, E.eval, pcOf])
    (by simp [bB0, blk_VF_B0.res, RegFile.get, E.eval, hgp253])
    (by simp [bB0, blk_VF_B0.res, RegFile.get, E.eval, hs0_253])
    (by simp [bB0, blk_VF_B0.res, RegFile.get, E.eval])
    (by simp [bB0, blk_VF_B0.res, RegFile.get, E.eval, hs2_253])
    (by simp [bB0, blk_VF_B0.res, RegFile.get, E.eval, hleaves_len])
    (by simp [bB0, blk_VF_B0.res, RegFile.get, E.eval, hMA])
    (by simp only [bB0, blk_VF_B0.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          hgp253, hs0_253, hS, hHI, show (16#64 : Word).toNat % 64 = 16 by decide]
        simp only [show (8192#64 : Word) = 8192#64 + 56#64 ↔ False by decide, ite_false,
          show (8192#64 : Word) = 8192#64 + 48#64 ↔ False by decide,
          show (8192#64 : Word) = 8192#64 + 0#64 ↔ True by decide, ite_true]
        exact addrHdrW0_pors_eq TAG_PORS_NODE pos)
    (by simp [bB0, blk_VF_B0.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hgp253, hS, hHI])
    (by simp [bB0, blk_VF_B0.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hgp253, hS, hHI])
    (porsNodesAt_of_mem_eq hleaves_nodes
      (fun j hj => hbB0_mem_ne (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)))
      (fun j hj => hbB0_mem_ne (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
        (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)))
      (by intro j hj; rw [add_ofNat_8]
          exact hbB0_mem_ne (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
            (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))
            (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))))
    (fun j k hk => by
      have hlt' : (BitVec.ofNat 64 (0x124 + 16 * j.val) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
        have := j.isLt; rw [add_word_ofNat_mod _ _ (by omega)]; omega
      rw [getByte_eq_of_getMem_lt hlt' hbB0_mem_lt]; exact hauth j k hk)
    (fun top authUsed =>
      if porsAuthPadZero sig.auth authUsed then
        match top with
        | [(_, root)] => cont root
        | _ => pure (.failure, 0)
      else pure (.failure, 0))
    ?_).mono_cycles (by rw [hleaves_len, hleaves_fst])
  intro finalCur authUsed s330 fuel330 hfl haU_eq hf330 hpc330 hgp330 hs0_330 hs2_330 hs8_330 hfinal_nodes hmem330_lt
  rcases finalCur with _ | ⟨⟨rIdx, root⟩, tl⟩
  · simp at hfl
  · cases tl with
    | cons _ _ => simp at hfl
    | nil =>
        have hroot_at : Words16At s330 (BitVec.ofNat 64 ADDR_PORS_VALS) root := by
          simpa [Nat.add_zero] using (hfinal_nodes 0 (by simp)).2
        have hPA : PORS_A = 17 := rfl
        have hoct_le' : octAuthCount 17 sorted ≤ 94 := by simpa [hPA, hMA] using hoct_le
        have hf330' : fuel253 - 8 - (6 * 17 + 300 * (9 + octAuthCount 17 sorted)) ≤ fuel330 := by
          simpa only [hleaves_len, hleaves_fst] using hf330
        have haU_le : authUsed ≤ 94 := by rw [haU_eq, Nat.zero_add, hleaves_fst]; exact hoct_le'
        -- 4. Phase C (`exec_stageFors_padLoop`, `330..346` -> `IDX_HT` or `haltFail`)
        refine (exec_stageFors_padLoop (94 - authUsed) authUsed fuel330 maxRestCyc s330
          (by omega) (by clear * - hfuel hf253 hf330' hoct_le' haU_le; omega)
          hpc330 hgp330 hs0_330 hs2_330 (by simpa [hMA] using hs8_330) hroot_at
          (fun j k hk => by
            have hlt' : (BitVec.ofNat 64 (0x124 + 16 * j.val) + BitVec.ofNat 64 k).toNat < ADDR_HASH_IN := by
              have := j.isLt; rw [add_word_ofNat_mod _ _ (by omega)]; omega
            rw [getByte_eq_of_getMem_lt (s1 := s330) (s2 := s) hlt' (fun wa hwa hltw => by rw [hmem330_lt wa hwa hltw, hbB0_mem_lt wa hwa hltw])]
            exact hauth j k hk)
          (cont root) ?_).mono_cycles (by omega)
        intro s' fuel' hf' hpc' hgp' hs0' hs2' hcur' hmem'
        have hfuel_all : fuel - 46000 ≤ fuel' := by
          have h1 : fuel - 2441 ≤ fuel253 := by simp only [Nat.sub_sub] at hf253; exact hf253
          have h2 : fuel - 33451 ≤ fuel330 := by
            have hc : 8 + (6 * 17 + 300 * (9 + octAuthCount 17 sorted)) ≤ 31010 :=
              Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left 300 (Nat.add_le_add_left hoct_le' 9)) _) _
            simp only [Nat.sub_sub] at hf330'
            have hsub := Nat.le_trans (Nat.sub_le_sub_right h1 _) hf330'
            rw [Nat.sub_sub] at hsub
            exact Nat.le_trans (Nat.sub_le_sub_left (Nat.add_le_add_left hc 2441) fuel) hsub
          have h3 : 130 * (94 - authUsed) + 10 ≤ 12230 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 130 (Nat.sub_le 94 authUsed)) 10
          have h4 := Nat.le_trans (Nat.sub_le_sub_right h2 _) hf'
          rw [Nat.sub_sub] at h4
          exact Nat.le_trans (Nat.sub_le_sub_left (Nat.le_trans (Nat.add_le_add_left h3 33451) (by decide)) fuel) h4
        exact hcont root s' fuel' hfuel_all
          hpc' hgp' hs0' hs2' hcur'
          (fun wa hwa hltw => by rw [hmem' wa hwa hltw, hmem330_lt wa hwa hltw, hbB0_mem_lt wa hwa hltw])

end ShrincsGolfCandidate.W2.Ref

#print axioms ShrincsGolfCandidate.W2.Ref.exec_stageFors_core
