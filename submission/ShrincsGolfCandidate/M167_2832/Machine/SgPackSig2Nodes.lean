import ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2Rec

/-!
# `M167_2832` Compact `pack_sig`: Node Loop (`SgPackSig2Nodes.lean`)

The loop at `nd_loop` (idx 12..32) runs over the 170 nodes. Per node it writes the 15-byte record,
the digit `D[11 + i]`, and (for the 133 chain-like nodes) bit 120 into the bit field byte `0xa92 + i/8`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Predicates & pure helpers -/

/-- Bit 120 of chain-like node `k` (`false` past 133). -/
def cbit (p : ParsedSig) (k : Nat) : Bool :=
  if h : k < 133 then (p.chainLike ⟨k, h⟩).getLsbD 120 else false

/-- Node `i` of the node array (`0..132` chain-like, `133..169` Merkle). -/
def nodeOf (p : ParsedSig) (i : Nat) : Node :=
  if h : i < 133 then p.chainLike ⟨i, h⟩
  else if h2 : i - 133 < 37 then p.merkle ⟨i - 133, h2⟩ else 0#129

/-- Bit accumulator `t5` before node `i`: bits `8 (i/8) .. i-1` (only meaningful when `i % 8 ≠ 0`). -/
def T5Inv (p : ParsedSig) (i : Nat) (w : Word) : Prop :=
  i % 8 ≠ 0 → ∀ k < 64, w.getLsbD k = (decide (k < i % 8) && cbit p (8 * (i / 8) + k))

/-- Signature bytes `[lo, hi)` at `0x50` are final. -/
def SigRange (s : MachineState) (p : ParsedSig) (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi → s.getByte (BitVec.ofNat 64 (0x50 + k)) = (encodeSig p).extractLsb' (8 * k) 8

/-- Small digit `D[j]` at `0x1a00 + 8 j`. -/
def DigAt (s : MachineState) (p : ParsedSig) (j : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (0x1a00 + 8 * j)) = BitVec.ofNat 64 ((smallDigitsOf p).getD j 0)

def ps2NodeClob : List Reg := [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x18, .x20, .x30, .x31]

theorem bv_srl_srl (x : Word) (a b : Nat) : (x >>> a) >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]

theorem bv_and7 (i : Nat) (hi : i < 2 ^ 64) : BitVec.ofNat 64 i &&& 7#64 = BitVec.ofNat 64 (i % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (7#64 : Word) = BitVec.ofNat 64 (2 ^ 3 - 1) from rfl, bv_and_mask_toNat _ 3 (by decide),
    bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt (by omega)]
  all_goals norm_num

theorem bv_bne_zero {n : Nat} (hn : n < 2 ^ 64) (h : n ≠ 0) : (BitVec.ofNat 64 n != 0#64) = true := by
  rw [bne_iff_ne]; intro heq
  have := congrArg BitVec.toNat heq
  rw [bv_ofNat_toNat_of_lt hn] at this; exact h this

theorem getLsbD_ofNat_bit (c : Bool) (j : Nat) :
    (BitVec.ofNat 64 (if c then 1 else 0)).getLsbD j = (decide (j = 0) && c) := by
  rcases c with _ | _ <;> rcases j with _ | j <;>
    first | rfl | (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])

theorem t5_update (p : ParsedSig) (i : Nat) (old : Word) (hold : T5Inv p i old) :
    ∀ k < 64, ((if i % 8 = 0 then 0#64 else old) |||
        (BitVec.ofNat 64 (if cbit p i then 1 else 0) <<< (i % 8))).getLsbD k =
      (decide (k ≤ i % 8) && cbit p (8 * (i / 8) + k)) := by
  intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_ofNat_bit]
  rcases Nat.lt_trichotomy k (i % 8) with hlt | heq | hgt
  · have h0 : i % 8 ≠ 0 := by omega
    rw [if_neg h0, hold h0 k hk]
    simp only [show decide (k < i % 8) = true from decide_eq_true hlt,
      show decide (k ≤ i % 8) = true from decide_eq_true (by omega),
      Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
  · have hfirst : (if i % 8 = 0 then 0#64 else old).getLsbD k = false := by
      by_cases h0 : i % 8 = 0
      · rw [if_pos h0]; simp
      · rw [if_neg h0, hold h0 k hk]; simp [heq]
    rw [hfirst, heq, show 8 * (i / 8) + i % 8 = i by omega]
    simp [show i % 8 < 64 by omega]
  · have hfirst : (if i % 8 = 0 then 0#64 else old).getLsbD k = false := by
      by_cases h0 : i % 8 = 0
      · rw [if_pos h0]; simp
      · rw [if_neg h0, hold h0 k hk]; simp [show ¬ (k < i % 8) by omega]
    rw [hfirst]
    simp [show ¬ (k - i % 8 = 0) by omega, show ¬ (k ≤ i % 8) by omega]

theorem encodeSig_mid_bit (p : ParsedSig) (q k : Nat) (hq : q < 16) (hk : k < 8) :
    (encodeSig p).getLsbD (8 * (2626 + q) + k) = cbit p (8 * q + k) := by
  have hc : 8 * q + k < 133 := by omega
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2626 + q) + k < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2626 + q) + k < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2626 + q) + k < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show ¬ (8 * (2626 + q) + k < BIT_OFF_MID) by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2626 + q) + k < BIT_OFF_SMALL by
      unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega,
    show 8 * (2626 + q) + k - BIT_OFF_MID = 8 * q + k by
      unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    ↓reduceDIte]
  unfold cbit; rw [dif_pos hc]

theorem encodeSig_rec_lo (p : ParsedSig) (i b : Nat) (hi : i < 170) (hb : b < 8) :
    (encodeSig p).extractLsb' (8 * (15 * i + b)) 8 = (nodeLo0 (nodeOf p i)).extractLsb' (8 * b) 8 := by
  by_cases hic : i < 133
  · rw [encodeSig_byte_r0c_lo p i b hic hb, nodeOf, dif_pos hic]
  · have h := encodeSig_byte_r0m_lo p (i - 133) b (by omega) hb
    rw [show 1995 + 15 * (i - 133) + b = 15 * i + b by omega] at h
    rw [h, nodeOf, dif_neg hic, dif_pos (by omega : i - 133 < 37)]

theorem encodeSig_rec_hi (p : ParsedSig) (i b : Nat) (hi : i < 170) (hb : b < 7) :
    (encodeSig p).extractLsb' (8 * (15 * i + 8 + b)) 8 = (nodeLo1 (nodeOf p i)).extractLsb' (8 * b) 8 := by
  by_cases hic : i < 133
  · rw [encodeSig_byte_r0c_hi p i b hic hb, nodeOf, dif_pos hic]
  · have h := encodeSig_byte_r0m_hi p (i - 133) b (by omega) hb
    rw [show 1995 + 15 * (i - 133) + 8 + b = 15 * i + 8 + b by omega] at h
    rw [h, nodeOf, dif_neg hic, dif_pos (by omega : i - 133 < 37)]

theorem nodeAt_of {s0 : MachineState} {p : ParsedSig} (hpm : ParsedSigInMem s0 p) (i : Nat) (hi : i < 170) :
    NodeAt s0 (BitVec.ofNat 64 (0x2000 + 32 * i)) (nodeOf p i) := by
  by_cases hic : i < 133
  · have h := hpm.2.2.2.2.1 ⟨i, hic⟩
    rw [nodeOf, dif_pos hic]
    rw [show ADDR_NARR + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 (0x2000 + 32 * i) from bv_ofNat_add _ _] at h
    exact h
  · have h := hpm.2.2.2.2.2 ⟨i - 133, by unfold N_MERKLE_UNCARRY; omega⟩
    rw [nodeOf, dif_neg hic, dif_pos (by omega : i - 133 < 37)]
    rw [show ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN_LIKE + (i - 133))) = BitVec.ofNat 64 (0x2000 + 32 * i) by
      rw [show ADDR_NARR = BitVec.ofNat 64 0x2000 from rfl, bv_ofNat_add]; congr 1; unfold N_CHAIN_LIKE; omega] at h
    exact h

theorem ps2_out2 {x : Word} (hx : 0x2000 ≤ x.toNat) :
    ∀ rng ∈ [((0x50 : Nat), (0xb60 : Nat)), ((0x1a00 : Nat), (0x1fb0 : Nat))], x.toNat < rng.1 ∨ rng.2 ≤ x.toNat := by
  intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> (right; dsimp only; omega)

/-! ### 2. Chain node body (idx 13..27): bit field byte & hi digit -/

theorem ps2_node_chain_body {image : Image} (hc : PackSig2Code image) (p : ParsedSig) (i : Nat) (hi : i < 133)
    (u : MachineState) (hpc : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 13))
    (h13 : u.getReg .x13 = nodeLo1 (p.chainLike ⟨i, hi⟩))
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h21 : u.getReg .x21 = BitVec.ofNat 64 133)
    (h23 : u.getReg .x23 = BitVec.ofNat 64 0xa92) (h20 : u.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * i))
    (hhi : u.getMem (BitVec.ofNat 64 (0x2000 + 32 * i) + 16#64) =
      BitVec.ofNat 64 (nodeHiBit (p.chainLike ⟨i, hi⟩)))
    (ht5 : T5Inv p i (u.getReg .x30)) :
    ∃ st v, Steps image u st st v ∧ st ≤ 15 ∧ v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 28) ∧
      v.getReg .x5 = BitVec.ofNat 64 ((p.chainLike ⟨i, hi⟩).toNat / 2 ^ 121) ∧
      (∀ k < 64, (v.getReg .x30).getLsbD k = (decide (k ≤ i % 8) && cbit p (8 * (i / 8) + k))) ∧
      RegsPreserved [.x5, .x6, .x7, .x30] u v ∧
      v.getByte (BitVec.ofNat 64 (0xa92 + i / 8)) = (v.getReg .x30).truncate 8 ∧
      (∀ x, x ≠ BitVec.ofNat 64 (0xa92 + i / 8) → v.getByte x = u.getByte x) ∧
      MemEqOutside [(0xa90, 0xaa8)] u v := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set nd := p.chainLike ⟨i, hi⟩ with hnd
  -- N1 (13..14): `srli t0, a3, 56; bgeu s1, s5, nd_store`
  have hst1 := symRun_reloc psN1Sym psIndepN1 (CodeAt.sub hc.ps 13 2 (by decide)) u hpc
    (by simp [Result.obligs, psN1Sym.res, Oblig.all])
  set u1 := psN1Sym.res.st.toState u
    (psN1Sym.res.pc.eval u + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 15) := by
    rw [hu1, SymState.toState_pc]; dsimp only [psN1Sym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval]; rw [h9, h21]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu1pr : RegsPreserved [.x5] u u1 := regsPreserved_of_sym psPresN1 u _
  have hu1m : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil psMemN1 u _
  have hu1_5 : u1.getReg .x5 = nodeLo1 nd >>> (56 : Nat) := by
    rw [hu1, SymState.toState_getReg]; dsimp only [psN1Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h13, show (56#64 : Word).toNat % 64 = 56 from rfl]
  have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hu1pr .x9 (by decide)).trans h9
  -- N2 (15..18): bit, shift, `bnez`
  have hst2 := symRun_reloc psN2Sym psIndepN2 (CodeAt.sub hc.ps 15 4 (by decide)) u1 hu1pc
    (by simp [Result.obligs, psN2Sym.res, Oblig.all])
  set u2 := psN2Sym.res.st.toState u1
    (psN2Sym.res.pc.eval u1 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hu2
  have hu2pr : RegsPreserved [.x6, .x7] u1 u2 := regsPreserved_of_sym psPresN2 u1 _
  have hu2m : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psMemN2 u1 _
  have hand7 : u1.getReg .x9 &&& 7#64 = BitVec.ofNat 64 (i % 8) := by rw [hu1_9]; exact bv_and7 i (by omega)
  have hcb : cbit p i = nd.getLsbD 120 := by unfold cbit; rw [dif_pos hi]
  have hbit : u1.getReg .x5 &&& 1#64 = BitVec.ofNat 64 (if cbit p i then 1 else 0) := by
    rw [hu1_5, node_bit120_word, hcb]
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (if cbit p i then 1 else 0) <<< (i % 8) := by
    rw [hu2, SymState.toState_getReg]; dsimp only [psN2Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hbit, hand7, bv_ofNat_toNat_of_lt (by omega : i % 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i % 8 < 64)]
  -- reach `nd_acc` (idx 20), clearing `t5` when `i % 8 = 0`
  obtain ⟨st3, u3, hst3, hst3le, hu3pc, hu3_30, hu3pr, hu3m⟩ : ∃ st3 u3, Steps image u2 st3 st3 u3 ∧ st3 ≤ 1 ∧
      u3.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 20) ∧
      u3.getReg .x30 = (if i % 8 = 0 then 0#64 else u.getReg .x30) ∧
      RegsPreserved [.x30] u2 u3 ∧ (∀ a, u3.getMem a = u2.getMem a) := by
    by_cases h0 : i % 8 = 0
    · have hu2pc : u2.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 19) := by
        rw [hu2, SymState.toState_pc]; dsimp only [psN2Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hand7, h0]; rfl)]
        dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
      have hst := symRun_reloc psN3Sym psIndepN3 (CodeAt.sub hc.ps 19 1 (by decide)) u2 hu2pc
        (by simp [Result.obligs, psN3Sym.res, Oblig.all])
      refine ⟨_, _, Steps.of_eq hst rfl (by simp [psN3Sym.res]), by simp [psN3Sym.res], ?_, ?_,
        regsPreserved_of_sym psPresN3 u2 _, SymState.memEq_of_nil psMemN3 u2 _⟩
      · rw [SymState.toState_pc]; dsimp only [psN3Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
      · rw [if_pos h0, SymState.toState_getReg]; rfl
    · have hu2pc : u2.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 20) := by
        rw [hu2, SymState.toState_pc]; dsimp only [psN2Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hand7]; exact bv_bne_zero (by omega) h0)]
        dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
      exact ⟨0, u2, Steps.refl _, by omega, hu2pc,
        by rw [if_neg h0, hu2pr .x30 (by decide), hu1pr .x30 (by decide)], RegsPreserved.refl _ _, fun _ => rfl⟩
  -- N4 (20..22): address and `or`
  have hst4 := symRun_reloc psN4Sym psIndepN4 (CodeAt.sub hc.ps 20 3 (by decide)) u3 hu3pc
    (by simp [Result.obligs, psN4Sym.res, Oblig.all])
  set u4 := psN4Sym.res.st.toState u3
    (psN4Sym.res.pc.eval u3 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hu4
  have hu4pc : u4.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 23) := by
    rw [hu4, SymState.toState_pc]; dsimp only [psN4Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu4pr : RegsPreserved [.x7, .x30] u3 u4 := regsPreserved_of_sym psPresN4 u3 _
  have hu4m : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil psMemN4 u3 _
  have hu3_9 : u3.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hu3pr .x9 (by decide), hu2pr .x9 (by decide), hu1_9]
  have hu3_23 : u3.getReg .x23 = BitVec.ofNat 64 0xa92 := by
    rw [hu3pr .x23 (by decide), hu2pr .x23 (by decide), hu1pr .x23 (by decide), h23]
  have hu4_7 : u4.getReg .x7 = BitVec.ofNat 64 (0xa92 + i / 8) := by
    rw [hu4, SymState.toState_getReg]; dsimp only [psN4Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu3_9, hu3_23, show (3#64 : Word).toNat % 64 = 3 from rfl, bv_srli_toNat,
      bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64), bv_ofNat_add]
    congr 1; omega
  have hu4_30 : u4.getReg .x30 = (if i % 8 = 0 then 0#64 else u.getReg .x30) |||
      (BitVec.ofNat 64 (if cbit p i then 1 else 0) <<< (i % 8)) := by
    rw [hu4, SymState.toState_getReg]; dsimp only [psN4Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu3_30, hu3pr .x6 (by decide), hu2_6]
  have hT := t5_update p i (u.getReg .x30) ht5
  -- `sb t5, 0(t2)` (idx 23)
  have hf23 : fetch image u4 = some (.base (.SB .x7 .x30 0#12)) := by
    rw [CodeAt.fetch_at hc.ps 23 0x01e38023#32 rfl u4 hu4pc]; rfl
  have haddr : u4.getReg .x7 + signExtend12 0#12 = BitVec.ofNat 64 (0xa92 + i / 8) := by
    rw [hu4_7]; simp [signExtend12]
  have hst5 := Steps.of_sb hf23 (by rw [haddr]; exact accessValid_byte2 (by omega))
  set u5 := (u4.setByte (u4.getReg .x7 + signExtend12 0#12) ((u4.getReg .x30).truncate 8)).setPC
    (u4.pc + 4#64) with hu5
  have hu5pc : u5.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 24) := by
    rw [hu5, pc_setPC2, hu4pc, BitVec.add_assoc]; rfl
  have hu5r : ∀ q, u5.getReg q = u4.getReg q := fun q => by
    rw [hu5, MachineState.getReg_setPC, getReg_setByte2]
  have hu5_20 : u5.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * i) := by
    rw [hu5r, hu4pr .x20 (by decide), hu3pr .x20 (by decide), hu2pr .x20 (by decide),
      hu1pr .x20 (by decide), h20]
  have hu5_5 : u5.getReg .x5 = nodeLo1 nd >>> (56 : Nat) := by
    rw [hu5r, hu4pr .x5 (by decide), hu3pr .x5 (by decide), hu2pr .x5 (by decide), hu1_5]
  have hsrc16 : (BitVec.ofNat 64 (0x2000 + 32 * i) + 16#64).toNat = 0x2010 + 32 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hne16 : BitVec.ofNat 64 (0x2000 + 32 * i) + 16#64 ≠ alignToDword (BitVec.ofNat 64 (0xa92 + i / 8)) := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [hsrc16, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h1; omega
  have hu5mem16 : u5.getMem (BitVec.ofNat 64 (0x2000 + 32 * i) + 16#64) = BitVec.ofNat 64 (nodeHiBit nd) := by
    rw [hu5, MachineState.getMem_setPC, haddr, getMem_setByte_ne _ _ _ _ hne16, hu4m, hu3m, hu2m, hu1m, hhi]
  -- N5 (24..27): `D = (w1 >> 57) | (w2 << 7)`
  have hst6 := symRun_reloc psN5Sym psIndepN5 (CodeAt.sub hc.ps 24 4 (by decide)) u5 hu5pc
    (by dsimp only [Result.obligs, Oblig.all, psN5Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hu5_20]; exact bgsAccessValid8 (by rw [hsrc16]; omega) (by rw [hsrc16]; omega))
  set u6 := psN5Sym.res.st.toState u5
    (psN5Sym.res.pc.eval u5 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hu6
  have hu6pc : u6.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 28) := by
    rw [hu6, SymState.toState_pc]; dsimp only [psN5Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu6pr : RegsPreserved [.x5, .x6] u5 u6 := regsPreserved_of_sym psPresN5 u5 _
  have hu6m : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil psMemN5 u5 _
  have hu6_5 : u6.getReg .x5 = BitVec.ofNat 64 (nd.toNat / 2 ^ 121) := by
    rw [hu6, SymState.toState_getReg]; dsimp only [psN5Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu5_5, hu5_20, hu5mem16, show (1#64 : Word).toNat % 64 = 1 from rfl,
      show (7#64 : Word).toNat % 64 = 7 from rfl, bv_srl_srl]
    exact node_hiDig_chain nd
  have hu6_30 : u6.getReg .x30 = u4.getReg .x30 := by rw [hu6pr .x30 (by decide), hu5r]
  have hu6b : ∀ x, u6.getByte x = (u4.setByte (BitVec.ofNat 64 (0xa92 + i / 8)) ((u4.getReg .x30).truncate 8)).getByte x :=
    fun x => by unfold MachineState.getByte; rw [hu6m, hu5, MachineState.getMem_setPC, haddr]
  have hu4b : ∀ x, u4.getByte x = u.getByte x := fun x => by
    unfold MachineState.getByte; rw [hu4m, hu3m, hu2m, hu1m]
  refine ⟨_, u6, Steps.of_eq (hst1.trans (hst2.trans (hst3.trans (hst4.trans (hst5.trans hst6)))))
      (by simp [psN1Sym.res, psN2Sym.res, psN4Sym.res, psN5Sym.res]; rfl)
      (by simp [psN1Sym.res, psN2Sym.res, psN4Sym.res, psN5Sym.res]),
    by (try simp [psN1Sym.res, psN2Sym.res, psN4Sym.res, psN5Sym.res]); omega,
    hu6pc, hu6_5, fun k hk => by rw [hu6_30, hu4_30]; exact hT k hk, ?_, ?_, ?_, ?_⟩
  · have hp5 : RegsPreserved [.x5, .x6, .x7, .x30] u4 u5 := fun q _ => hu5r q
    exact (hu1pr.sgWeaken (by decide)).sgComp ((hu2pr.sgWeaken (by decide)).sgComp
      ((hu3pr.sgWeaken (by decide)).sgComp ((hu4pr.sgWeaken (by decide)).sgComp
        (hp5.sgComp (hu6pr.sgWeaken (by decide))))))
  · rw [hu6b, getByte_setByte_eq, hu6_30]
  · intro x hx; rw [hu6b, getByte_setByte_ne _ _ _ _ hx, hu4b]
  · intro wa hwa
    have hne : wa ≠ alignToDword (BitVec.ofNat 64 (0xa92 + i / 8)) := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h1
      rcases hwa _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; omega)
    rw [hu6m, hu5, MachineState.getMem_setPC, haddr, getMem_setByte_ne _ _ _ _ hne, hu4m, hu3m, hu2m, hu1m]

/-! ### 3. Node middle part (idx 13..27, both kinds) -/

theorem ps2_node_mid {image : Image} (hc : PackSig2Code image) (p : ParsedSig) (i : Nat) (hi : i < 170)
    (u : MachineState) (hpc : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 13))
    (h13 : u.getReg .x13 = nodeLo1 (nodeOf p i))
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h21 : u.getReg .x21 = BitVec.ofNat 64 133)
    (h23 : u.getReg .x23 = BitVec.ofNat 64 0xa92) (h20 : u.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * i))
    (hhi : u.getMem (BitVec.ofNat 64 (0x2000 + 32 * i) + 16#64) = BitVec.ofNat 64 (nodeHiBit (nodeOf p i)))
    (ht5 : T5Inv p (min i 133) (u.getReg .x30))
    (hmid : SigRange u p 2626 (2626 + min (i / 8) 16)) :
    ∃ st v, Steps image u st st v ∧ st ≤ 15 ∧ v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 28) ∧
      (Encodable p → v.getReg .x5 = BitVec.ofNat 64 ((smallDigitsOf p).getD (11 + i) 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x30] u v ∧
      MemEqOutside [(0xa90, 0xaa8)] u v ∧
      (∀ x : Word, x.toNat < 0xa92 → v.getByte x = u.getByte x) ∧
      SigRange v p 2626 (2626 + min ((i + 1) / 8) 16) ∧
      T5Inv p (min (i + 1) 133) (v.getReg .x30) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  by_cases hic : i < 133
  · have hnd : nodeOf p i = p.chainLike ⟨i, hic⟩ := by rw [nodeOf, dif_pos hic]
    rw [hnd] at h13 hhi
    obtain ⟨st, v, hst, hstle, hvpc, hv5, hv30, hvpr, hvb, hvbo, hvm⟩ :=
      ps2_node_chain_body hc p i hic u hpc h13 h9 h21 h23 h20 hhi
        (by rw [Nat.min_eq_left (by omega)] at ht5; exact ht5)
    refine ⟨st, v, hst, hstle, hvpc, fun _ => ?_, hvpr, hvm, fun x hx => hvbo x ?_, ?_, ?_⟩
    · rw [hv5, (smallDigitsOf_getD_eq p).2.2.1 i hic]
    · intro heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at hx; omega
    · intro k hk1 hk2
      by_cases hold : k < 2626 + min (i / 8) 16
      · rw [hvbo _ (bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))]; exact hmid k hk1 hold
      · have hq : k = 0xa92 + i / 8 - 0x50 := by omega
        have h7 : i % 8 = 7 := by omega
        have hk' : 0x50 + k = 0xa92 + i / 8 := by omega
        rw [hk', hvb]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hv30 b (by omega),
          show 8 * k + b = 8 * (2626 + i / 8) + b by omega, encodeSig_mid_bit p (i / 8) b (by omega) hb]
        simp [hb, show b ≤ i % 8 by omega]
    · rw [Nat.min_eq_left (by omega : i + 1 ≤ 133)]
      intro hne k hk
      rw [hv30 k hk, show (i + 1) / 8 = i / 8 by omega, show (i + 1) % 8 = i % 8 + 1 by omega]
      congr 1
      by_cases hkk : k ≤ i % 8
      · simp [hkk, show k < i % 8 + 1 by omega]
      · simp [hkk, show ¬ (k < i % 8 + 1) by omega]
  · -- Merkle node: `bgeu s1, s5, nd_store` is taken
    have hst1 := symRun_reloc psN1Sym psIndepN1 (CodeAt.sub hc.ps 13 2 (by decide)) u hpc
      (by simp [Result.obligs, psN1Sym.res, Oblig.all])
    set u1 := psN1Sym.res.st.toState u
      (psN1Sym.res.pc.eval u + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 28) := by
      rw [hu1, SymState.toState_pc]; dsimp only [psN1Sym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval]; rw [h9, h21]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
    have hu1pr : RegsPreserved [.x5] u u1 := regsPreserved_of_sym psPresN1 u _
    have hu1m : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil psMemN1 u _
    have hnd : nodeOf p i = p.merkle ⟨i - 133, by unfold N_MERKLE_UNCARRY; omega⟩ := by
      rw [nodeOf, dif_neg hic, dif_pos (by omega : i - 133 < 37)]
    refine ⟨_, u1, hst1, by simp [psN1Sym.res], hu1pc, fun hp => ?_, hu1pr.sgWeaken (by decide),
      fun a _ => hu1m a, fun x _ => by unfold MachineState.getByte; rw [hu1m], ?_, ?_⟩
    · rw [hu1, SymState.toState_getReg]; dsimp only [psN1Sym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h13, show (56#64 : Word).toNat % 64 = 56 from rfl, hnd,
        node_hiDig_merkle (hp.2.2.2.2.2 ⟨i - 133, by unfold N_MERKLE_UNCARRY; omega⟩),
        show 11 + i = 144 + (i - 133) by omega,
        (smallDigitsOf_getD_eq p).2.2.2 (i - 133) (by omega)]
    · rw [show min ((i + 1) / 8) 16 = min (i / 8) 16 by omega]
      intro k hk1 hk2; unfold MachineState.getByte; rw [hu1m]; exact hmid k hk1 hk2
    · rw [show min (i + 1) 133 = min i 133 by omega, hu1pr .x30 (by decide)]; exact ht5

/-! ### 4. One node iteration (idx 12..32) -/

theorem ps2_node_iter {image : Image} (hc : PackSig2Code image) (p : ParsedSig) (s0 : MachineState)
    (hpm : ParsedSigInMem s0 p) (i : Nat) (hi : i < 170) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 12))
    (hm0 : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (0x50 + 15 * i))
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * i))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (0x1a58 + 8 * i))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 i) (h8 : s.getReg .x8 = BitVec.ofNat 64 7)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 133) (h22 : s.getReg .x22 = BitVec.ofNat 64 170)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 0xa92)
    (hsig : SigRange s p 0 (15 * i)) (hmid : SigRange s p 2626 (2626 + min (i / 8) 16))
    (hdig : Encodable p → ∀ j < i, DigAt s p (11 + j))
    (ht5 : T5Inv p (min i 133) (s.getReg .x30)) :
    ∃ st t, Steps image s st st t ∧ st ≤ 93 ∧
      (i + 1 < 170 → t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 12)) ∧
      (i + 1 = 170 → t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 33)) ∧
      MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 t ∧
      t.getReg .x10 = BitVec.ofNat 64 (0x50 + 15 * (i + 1)) ∧
      t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * (i + 1)) ∧
      t.getReg .x18 = BitVec.ofNat 64 (0x1a58 + 8 * (i + 1)) ∧
      t.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
      RegsPreserved ps2NodeClob s t ∧
      SigRange t p 0 (15 * (i + 1)) ∧
      SigRange t p 2626 (2626 + min ((i + 1) / 8) 16) ∧
      (Encodable p → ∀ j < i + 1, DigAt t p (11 + j)) ∧
      T5Inv p (min (i + 1) 133) (t.getReg .x30) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hnd := nodeAt_of hpm i hi
  have hsrcN : (BitVec.ofNat 64 (0x2000 + 32 * i)).toNat = 0x2000 + 32 * i := bv_ofNat_toNat_of_lt (by omega)
  have hsrc8 : (BitVec.ofNat 64 (0x2000 + 32 * i) + 8#64).toNat = 0x2008 + 32 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsrc16 : (BitVec.ofNat 64 (0x2000 + 32 * i) + 16#64).toNat = 0x2010 + 32 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs_lo0 : s.getMem (BitVec.ofNat 64 (0x2000 + 32 * i)) = nodeLo0 (nodeOf p i) := by
    rw [hm0 _ (ps2_out2 (by rw [hsrcN]; omega))]; exact hnd.1
  have hs_lo1 : s.getMem (BitVec.ofNat 64 (0x2000 + 32 * i) + 8#64) = nodeLo1 (nodeOf p i) := by
    rw [hm0 _ (ps2_out2 (by rw [hsrc8]; omega))]; exact hnd.2.1
  -- 1. `jal t6, rec`: 15-byte record
  obtain ⟨s1, hst1, hs1pc, hs1_10, hs1_13, hs1pr, hs1m, hs1b0, hs1b1, hs1bo⟩ :=
    ps2_rec hc 12 0x13800fef#32 0x138#21 rfl rfl (by decide) s hpc (0x50 + 15 * i) 7 (by decide) (by decide)
      (by omega) (by omega) (BitVec.ofNat 64 (0x2000 + 32 * i)) (by rw [hsrcN]; omega) (by rw [hsrcN]; omega)
      (by rw [hsrcN]; omega) h10 h8 h20
  have hs1r : ∀ r, r ∉ [.x1, .x5, .x10, .x11, .x12, .x13, .x31] → s1.getReg r = s.getReg r := hs1pr
  have hs1hi : s1.getMem (BitVec.ofNat 64 (0x2000 + 32 * i) + 16#64) = BitVec.ofNat 64 (nodeHiBit (nodeOf p i)) := by
    rw [hs1m _ (ps2_out_sig (by rw [hsrc16]; omega)), hm0 _ (ps2_out2 (by rw [hsrc16]; omega))]; exact hnd.2.2
  have hs1mid : SigRange s1 p 2626 (2626 + min (i / 8) 16) := by
    intro k hk1 hk2
    rw [hs1bo _ (fun j hj => bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))]; exact hmid k hk1 hk2
  -- 2. body (idx 13..27)
  obtain ⟨st2, v, hst2, hst2le, hvpc, hv5, hvpr, hvm, hvbo, hvmid, hvt5⟩ :=
    ps2_node_mid hc p i hi s1 hs1pc (hs1_13.trans hs_lo1) ((hs1r .x9 (by decide)).trans h9)
      ((hs1r .x21 (by decide)).trans h21) ((hs1r .x23 (by decide)).trans h23)
      ((hs1r .x20 (by decide)).trans h20) hs1hi (by rw [hs1r .x30 (by decide)]; exact ht5) hs1mid
  have hvr : ∀ r, r ∉ [.x5, .x6, .x7, .x30] → v.getReg r = s1.getReg r := hvpr
  have hv18 : v.getReg .x18 = BitVec.ofNat 64 (0x1a58 + 8 * i) := by
    rw [hvr .x18 (by decide), hs1r .x18 (by decide), h18]
  have hv18N : (BitVec.ofNat 64 (0x1a58 + 8 * i)).toNat = 0x1a58 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
  -- 3. N6 (idx 28..32): `sd t0, 0(s2)`, advance, `bltu s1, s6, nd_loop`
  have hst3 := symRun_reloc psN6Sym psIndepN6 (CodeAt.sub hc.ps 28 5 (by decide)) v hvpc
    (by dsimp only [Result.obligs, Oblig.all, psN6Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hv18, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hv18N]; omega) (by rw [hv18N]; omega))
  set t := psN6Sym.res.st.toState v
    (psN6Sym.res.pc.eval v + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with ht
  have htpr : RegsPreserved [.x9, .x18, .x20] v t := regsPreserved_of_sym psPresN6 v _
  have hv9 : v.getReg .x9 = BitVec.ofNat 64 i := by rw [hvr .x9 (by decide), hs1r .x9 (by decide), h9]
  have hv22 : v.getReg .x22 = BitVec.ofNat 64 170 := by rw [hvr .x22 (by decide), hs1r .x22 (by decide), h22]
  have hv20 : v.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * i) := by
    rw [hvr .x20 (by decide), hs1r .x20 (by decide), h20]
  have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have htm : MemEqOutside [(0x1a58 + 8 * i, 0x1a58 + 8 * i + 8)] v t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psN6Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]
    rw [hv18, BitVec.add_zero]
    intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hv18N] at h; omega)
  have htD : t.getMem (BitVec.ofNat 64 (0x1a58 + 8 * i)) = v.getReg .x5 := by
    rw [ht, SymState.toState_getMem]; dsimp only [psN6Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hv18, BitVec.add_zero])]
    rfl
  have htb : ∀ x : Word, (x.toNat < 0x1a58 + 8 * i ∨ 0x1a58 + 8 * i + 8 ≤ x.toNat) → t.getByte x = v.getByte x := by
    intro x hx; unfold MachineState.getByte
    rw [htm _ (fun rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      rw [alignToDword_toNat]; dsimp only; omega)]
  refine ⟨_, t, Steps.of_eq (hst1.trans (hst2.trans hst3)) rfl
      (by simp [psN6Sym.res]),
    by simp [psN6Sym.res]; omega, fun hlt => ?_, fun heq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; dsimp only [psN6Sym.res]
    rw [sgEval_ite_true (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hv9, hv22, hadd1]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i + 1 < 2 ^ 64)]; omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  · rw [ht, SymState.toState_pc]; dsimp only [psN6Sym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hv9, hv22, hadd1]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i + 1 < 2 ^ 64)]; omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  · intro a ha
    have ha1 := ha _ (List.mem_cons_self ..)
    have ha2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at ha1 ha2
    rw [htm a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hvm a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hs1m a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hm0 a ha]
  · rw [htpr .x10 (by decide), hvr .x10 (by decide), hs1_10]; congr 1
  · rw [ht, SymState.toState_getReg]; dsimp only [psN6Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hv20, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]; congr 1
  · rw [ht, SymState.toState_getReg]; dsimp only [psN6Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hv18, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  · rw [ht, SymState.toState_getReg]; dsimp only [psN6Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hv9, hadd1]
  · exact (hs1pr.sgWeaken (by decide)).sgComp ((hvpr.sgWeaken (by decide)).sgComp (htpr.sgWeaken (by decide)))
  · intro k hk1 hk2
    have hkN : (BitVec.ofNat 64 (0x50 + k)).toNat = 0x50 + k := bv_ofNat_toNat_of_lt (by omega)
    rw [htb _ (by rw [hkN]; omega), hvbo _ (by rw [hkN]; omega)]
    by_cases hk : k < 15 * i
    · rw [hs1bo _ (fun j hj => bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))]; exact hsig k hk1 hk
    · by_cases hk8 : k < 15 * i + 8
      · rw [show 0x50 + k = 0x50 + 15 * i + (k - 15 * i) by omega, hs1b0 (k - 15 * i) (by omega), hs_lo0,
          show k = 15 * i + (k - 15 * i) by omega, encodeSig_rec_lo p i (k - 15 * i) hi (by omega)]
        congr 2; omega
      · rw [show 0x50 + k = 0x50 + 15 * i + 8 + (k - 15 * i - 8) by omega, hs1b1 (k - 15 * i - 8) (by omega),
          hs_lo1, show k = 15 * i + 8 + (k - 15 * i - 8) by omega,
          encodeSig_rec_hi p i (k - 15 * i - 8) hi (by omega)]
        congr 2; omega
  · intro k hk1 hk2
    have hkN : (BitVec.ofNat 64 (0x50 + k)).toNat = 0x50 + k := bv_ofNat_toNat_of_lt (by omega)
    rw [htb _ (by rw [hkN]; omega)]; exact hvmid k hk1 hk2
  · intro hp j hj
    unfold DigAt
    by_cases hji : j < i
    · have hjN : (BitVec.ofNat 64 (0x1a00 + 8 * (11 + j))).toNat = 0x1a00 + 8 * (11 + j) :=
        bv_ofNat_toNat_of_lt (by omega)
      rw [htm _ (fun rng hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; rw [hjN]; omega),
        hvm _ (fun rng hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; rw [hjN]; omega),
        hs1m _ (fun rng hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; rw [hjN]; omega)]
      exact hdig hp j hji
    · have hji' : j = i := by omega
      subst hji'
      rw [show 0x1a00 + 8 * (11 + j) = 0x1a58 + 8 * j by omega, htD, hv5 hp]
  · rw [htpr .x30 (by decide)]; exact hvt5

/-! ### 5. The node loop (idx 12..32, 170 iterations) -/

theorem ps2_node_loop {image : Image} (hc : PackSig2Code image) (p : ParsedSig) (s0 : MachineState)
    (hpm : ParsedSigInMem s0 p) :
    ∀ (m i : Nat) (s : MachineState), i + m = 170 → 0 < m →
      s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 12) →
      MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 s →
      s.getReg .x10 = BitVec.ofNat 64 (0x50 + 15 * i) →
      s.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 (0x1a58 + 8 * i) →
      s.getReg .x9 = BitVec.ofNat 64 i → s.getReg .x8 = BitVec.ofNat 64 7 →
      s.getReg .x21 = BitVec.ofNat 64 133 → s.getReg .x22 = BitVec.ofNat 64 170 →
      s.getReg .x23 = BitVec.ofNat 64 0xa92 →
      SigRange s p 0 (15 * i) → SigRange s p 2626 (2626 + min (i / 8) 16) →
      (Encodable p → ∀ j < i, DigAt s p (11 + j)) →
      T5Inv p (min i 133) (s.getReg .x30) →
      ∃ st t, Steps image s st st t ∧ st ≤ 93 * m ∧
        t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 33) ∧
        MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 t ∧
        t.getReg .x10 = BitVec.ofNat 64 (0x50 + 2550) ∧
        RegsPreserved ps2NodeClob s t ∧
        SigRange t p 0 2550 ∧ SigRange t p 2626 2642 ∧
        (Encodable p → ∀ j < 170, DigAt t p (11 + j)) ∧
        T5Inv p 133 (t.getReg .x30) := by
  intro m
  induction m with
  | zero => intro _ _ _ hm; omega
  | succ m ih =>
    intro i s him _ hpc hm0 h10 h20 h18 h9 h8 h21 h22 h23 hsig hmid hdig ht5
    obtain ⟨st, t, hst, hstle, htpcL, htpcE, htm, ht10, ht20, ht18, ht9, htpr, htsig, htmid, htdig, htt5⟩ :=
      ps2_node_iter hc p s0 hpm i (by omega) s hpc hm0 h10 h20 h18 h9 h8 h21 h22 h23 hsig hmid hdig ht5
    by_cases hlast : i + 1 = 170
    · refine ⟨st, t, hst, by omega, htpcE hlast, htm, by rw [ht10, hlast], htpr, ?_, ?_, ?_, ?_⟩
      · rw [show 2550 = 15 * (i + 1) by omega]; exact htsig
      · rw [show 2642 = 2626 + min ((i + 1) / 8) 16 by omega]; exact htmid
      · rw [show 170 = i + 1 by omega]; exact htdig
      · rw [show 133 = min (i + 1) 133 by omega]; exact htt5
    · obtain ⟨st', t', hst', hst'le, ht'pc, ht'm, ht'10, ht'pr, ht'sig, ht'mid, ht'dig, ht't5⟩ :=
        ih (i + 1) t (by omega) (by omega) (htpcL (by omega)) htm ht10 ht20 ht18 ht9
          ((htpr .x8 (by decide)).trans h8) ((htpr .x21 (by decide)).trans h21)
          ((htpr .x22 (by decide)).trans h22) ((htpr .x23 (by decide)).trans h23) htsig htmid htdig htt5
      exact ⟨st + st', t', hst.trans hst', by rw [Nat.mul_succ]; omega, ht'pc, ht'm, ht'10,
        htpr.sgComp ht'pr, ht'sig, ht'mid, ht'dig, ht't5⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2
