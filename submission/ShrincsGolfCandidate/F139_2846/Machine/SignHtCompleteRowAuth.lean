import ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots
import ShrincsGolfCandidate.F139_2846.Machine.CommonSub

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowAuth

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep (treeAddress NodeAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private def copyCode := (sign_block_2514.drop 2).take 17
shrincs_block copyBlock := symRun { noAlias := true } copyCode 0x251c#64 17

abbrev authOffset : Fin 4 → Nat := ![4, 13, 22, 30]
abbrev slot (i : Nat) : Word := BitVec.ofNat 64 (0x2cd8 + 16 * i)
abbrev range (i : Nat) : List (Nat × Nat) := [(0x2cd8 + 16 * i, 0x2cd8 + 16 * (i + 1))]
abbrev clobbers : List Reg := [.x10, .x11, .x12, .x13]

theorem slot_eq (i : Fin 36) : slot i.val = WireSlots.merkleAddr i :=
  (bv_ofNat_add _ _).symm

private theorem indexReg (lf k : Nat) (hl : lf < 1024) (hk : k ≤ 10) :
    BinOp.eval (.w .srl) (BitVec.ofNat 64 lf) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (lf / 2 ^ k) := by
  let w := (BitVec.ofNat 64 lf).truncate 32 >>> k
  have hw : w.toNat = lf / 2 ^ k := by
    simp only [w, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : lf < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lf < 2 ^ 32)]
  have hm : w.msb = false := by
    rw [BitVec.msb_eq_decide, hw]
    exact decide_eq_false_iff_not.mpr (by have := Nat.div_le_self lf (2 ^ k); omega)
  have hShift : ((BitVec.ofNat 64 k).truncate 32).toNat % 32 = k := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change (((BitVec.ofNat 64 lf).truncate 32) >>> (((BitVec.ofNat 64 k).truncate 32).toNat % 32)).signExtend 64 = _
  rw [hShift]
  apply BitVec.eq_of_toNat_eq
  change (w.signExtend 64).toNat = _
  simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw, hm,
    Bool.false_eq_true, if_false, Nat.add_zero]

private theorem xor_one (n : Nat) (hn : n < 1024) :
    BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  have hx : n ^^^ 1 < 1024 := Nat.xor_lt_two_pow (show n < 2 ^ 10 from hn) (by decide : 1 < 2 ^ 10)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (n ^^^ 1) < 2 ^ 64)]

private theorem scale16 (n : Nat) (hn : n < 1024) :
    ((BitVec.ofNat 64 n <<< 32) >>> 28) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Copy the selected sibling from the completed row into its wire slot. -/
theorem copy (s : MachineState) (p : Word) (l : Fin 4) (lf k : Nat) (node : NodeM)
    (hl : lf < 1024) (hk : 0 < k ∧ k ≤ 10) (hIndex : authOffset l + k - 1 < 36)
    (hpc : s.pc = 0x251c#64) (hSp : s.getReg .x2 = p)
    (hLow : accessValid (p + 8#64) 8 = true) (hHigh : accessValid (p + 48#64) 8 = true)
    (hOff : s.getReg .x10 = BitVec.ofNat 64 (authOffset l))
    (hHeight : s.getReg .x21 = BitVec.ofNat 64 k)
    (hLf : s.getMem (p + 48#64) = BitVec.ofNat 64 lf)
    (hBase : s.getMem (p + 8#64) = 0x2cd8#64)
    (hNode : NodeAt s ((lf / 2 ^ k) ^^^ 1) node) :
    let i := authOffset l + k - 1
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = 0x2560#64 ∧
      t.getMem (slot i) = (packNodeM node).1 ∧ t.getMem (slot i + 8#64) = (packNodeM node).2 ∧
      RegsPreserved clobbers s t ∧ MemEqOutside (range i) s t := by
  let t := copyBlock.res.toState s
  let i := authOffset l + k - 1
  let src := (lf / 2 ^ k) ^^^ 1
  have hsib : src < 1024 := Nat.xor_lt_two_pow ((Nat.div_le_self lf _).trans_lt hl : lf / 2 ^ k < 2 ^ 10) (by decide : 1 < 2 ^ 10)
  have hsAddr :
      ((((BinOp.eval (.w .srl) (s.getMem (s.getReg .x2 + 48#64)) (s.getReg .x21)) ^^^ 1#64) <<< 32) >>> 28) +
        0x4000#64 = treeAddress src := by
    rw [hSp, hHeight, hLf, indexReg lf k hl hk.2, xor_one _ (by have := Nat.div_le_self lf (2 ^ k); omega),
      scale16 _ hsib, BitVec.add_comm, show (0x4000#64 : Word) = BitVec.ofNat 64 0x4000 from rfl, bv_ofNat_add]
  have hiRaw : (s.getReg .x21 + s.getReg .x10) + 0xffffffffffffffff#64 = BitVec.ofNat 64 i := by
    rw [hHeight, hOff, bv_ofNat_add]
    rw [← show (-1#64 : Word) = 0xffffffffffffffff#64 from rfl, ← BitVec.sub_eq_add_neg]
    have hOffLt : authOffset l ≤ 30 := by fin_cases l <;> decide
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by dsimp [i]; omega)
  have hDst : ((((s.getReg .x21 + s.getReg .x10) + 0xffffffffffffffff#64) <<< 32) >>> 28) +
      s.getMem (s.getReg .x2 + 8#64) = slot i := by
    rw [hiRaw, hSp, hBase, scale16 i (by omega), BitVec.add_comm,
      show (0x2cd8#64 : Word) = BitVec.ofNat 64 0x2cd8 from rfl, bv_ofNat_add]
  have hDstNorm : ((BitVec.ofNat 64 i <<< 32) >>> 28) + 0x2cd8#64 = slot i := by
    rw [scale16 i (by omega), BitVec.add_comm, show (0x2cd8#64 : Word) = BitVec.ofNat 64 0x2cd8 from rfl, bv_ofNat_add]
  have hSrcPlus :
      ((((BinOp.eval (.w .srl) (s.getMem (s.getReg .x2 + 48#64)) (s.getReg .x21)) ^^^ 1#64) <<< 32) >>> 28) +
        0x4008#64 = treeAddress src + 8#64 := by
    rw [← hsAddr, BitVec.add_assoc]
    rfl
  simp only [BinOp.eval, hSp, hLf] at hSrcPlus
  have hvSrc (off : Nat) (ho : off = 0 ∨ off = 8) :
      accessValid (treeAddress src + BitVec.ofNat 64 off) 8 = true := by
    rw [bv_ofNat_add]
    have hn : (BitVec.ofNat 64 (0x4000 + 16 * src + off)).toNat = 0x4000 + 16 * src + off :=
      bv_ofNat_toNat_of_lt (by rcases ho with rfl | rfl <;> omega)
    apply accessValid_of_nat <;> rw [hn]
    · unfold MEMORY_BYTES
      rcases ho with rfl | rfl <;> omega
    · rcases ho with rfl | rfl <;> omega
  have hvDst (off : Nat) (ho : off = 0 ∨ off = 8) :
      accessValid (slot i + BitVec.ofNat 64 off) 8 = true := by
    rw [bv_ofNat_add]
    have hn : (BitVec.ofNat 64 (0x2cd8 + 16 * i + off)).toNat = 0x2cd8 + 16 * i + off :=
      bv_ofNat_toNat_of_lt (by rcases ho with rfl | rfl <;> omega)
    apply accessValid_of_nat <;> rw [hn]
    · unfold MEMORY_BYTES
      rcases ho with rfl | rfl <;> omega
    · rcases ho with rfl | rfl <;> omega
  have hSrcNat : (treeAddress src).toNat = 0x4000 + 16 * src := bv_ofNat_toNat_of_lt (by omega)
  have hDstNat : (slot i + 8#64).toNat = 0x2cd8 + 16 * i + 8 := by
    rw [slot, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
  have hSep : treeAddress src ≠ slot i + 8#64 := by
    intro he
    have hh := congrArg BitVec.toNat he
    rw [hSrcNat, hDstNat] at hh
    omega
  have hNe : slot i ≠ slot i + 8#64 := by
    intro h
    exact (by decide : (0#64 : Word) ≠ 8#64) (word_add_cancel_left (by simpa only [BitVec.add_zero] using h))
  have hsNe : slot i + 8#64 ≠ slot i := hNe.symm
  have h0 := hvSrc 0 (by decide)
  have h1 := hvSrc 8 (by decide)
  have h2 := hvDst 0 (by decide)
  have h3 := hvDst 8 (by decide)
  have h32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have h28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have hsAddr' := hsAddr
  simp only [BinOp.eval, hSp, hLf, h32, h28] at hsAddr'
  have ho : copyBlock.res.obligs s := by
    simp only [Result.obligs, copyBlock.res, Oblig.all, Bool.and_eq_true, decide_eq_true_eq, Oblig.holds, E.eval,
      Addr.eval, BinOp.eval, hSp, hLow, hHigh, hLf, hBase, hiRaw, h32, h28, hDstNorm, hsAddr', hSrcPlus,
      BitVec.add_zero, hSep, hNe, hsNe, h0, h1, h2, h3, and_true, true_and, not_false_eq_true]
    exact ⟨by simpa only [BitVec.add_zero] using h2, hSep, by simpa only [BitVec.add_zero] using h0⟩
  refine ⟨t, symRun_sound copyBlock (CodeAt.sub codeAt_sign_block_2514 2 17 (by decide)) s hpc ho,
    rfl, ?_, ?_, SymState.regsPreserved (st := copyBlock.res.st) rfl s _, ?_⟩
  · have hs0 : s.getMem (treeAddress src) = (packNodeM node).1 := hNode.1
    have hsNorm := hsAddr
    simp [BinOp.eval, hSp, hLf] at hsNorm
    simp only [t, copyBlock.res, memEval, Result.toState_getMem, Addr.eval, E.eval, BinOp.eval,
      hSp, hBase, hLf, hiRaw, h32, h28, BitVec.add_zero]
    change (if slot i = _ then _ else _) = _
    rw [hDstNorm, if_pos rfl]
    simpa [hsNorm] using hs0
  · have hs1 : s.getMem (treeAddress src + 8#64) = (packNodeM node).2 := hNode.2
    have hsNorm := hSrcPlus
    simp at hsNorm
    simp only [t, copyBlock.res, memEval, Result.toState_getMem, Addr.eval, E.eval, BinOp.eval,
      hSp, hBase, hLf, hiRaw, h32, h28, BitVec.add_zero]
    change (if slot i + 8#64 = _ then _ else _) = _
    rw [hDstNorm, if_neg hsNe, if_pos rfl]
    simpa [hsNorm] using hs1
  · apply SymState.memEqOutside
    intro kv hk' a ha he
    have hout := ha _ (List.mem_singleton_self _)
    rw [he] at hout
    simp only [copyBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, hSp, hBase, hiRaw, hDst, Prod.fst, Prod.snd] at hout
    · change (((BitVec.ofNat 64 i <<< 32) >>> 28) + 0x2cd8#64 + 0#64).toNat < 0x2cd8 + 16 * i ∨
          0x2cd8 + 16 * (i + 1) ≤ (((BitVec.ofNat 64 i <<< 32) >>> 28) + 0x2cd8#64 + 0#64).toNat at hout
      rw [BitVec.add_zero, hDstNorm,
        show (slot i).toNat = 0x2cd8 + 16 * i from bv_ofNat_toNat_of_lt (by omega)] at hout
      omega
    · change (((BitVec.ofNat 64 i <<< 32) >>> 28) + 0x2cd8#64 + 8#64).toNat < 0x2cd8 + 16 * i ∨
          0x2cd8 + 16 * (i + 1) ≤ (((BitVec.ofNat 64 i <<< 32) >>> 28) + 0x2cd8#64 + 8#64).toNat at hout
      rw [scale16 i (by omega), BitVec.add_comm _ (0x2cd8#64 : Word),
        show (0x2cd8#64 : Word) = BitVec.ofNat 64 0x2cd8 from rfl, bv_ofNat_add, hDstNat] at hout
      omega

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowAuth
