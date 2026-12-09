import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail

/-!
# `M167_2832` `pack_sig` Horner Mixed-Radix Encoding (`SgPackSigHorner.lean`)

Proves `ps_horner_spec` and `ps_horner_steps_any` (`CODE_pack_sig[151..210]` plus the two
out-of-line stubs `CODE_sg_ps_merkle_small` and `CODE_sg_ps_step1_pack`): encodes all 180
small digits in `ADDR_SMALL_DIGS` into 49 32-bit limbs at `ADDR_SMALL_LIMBS` whose
`FracCodec.ofLimbs` equals `FracCodec.encode smallRadList (smallDigitsOf p)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### `muladd_limbs32` Call Helpers -/

private theorem ps_call_muladd {image : Image} (hc : PackSigCode image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (D carry : Nat) (ls : List Nat) (hD : D ≤ 2 ^ 32) (hcarry : carry < 2 ^ 32)
    (hfit : FracCodec.ofLimbs ls * D + carry < 2 ^ (32 * 49))
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ (ls' : List Nat) (t : MachineState),
      Steps image s 448 595 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1988)] s t ∧
      LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + carry := by
  obtain ⟨t, hst, htpc, htpr, htm, hres⟩ :=
    ps_call_muladd_cond hc.ps hc.mal idx w imm hw hdec htgt s hpc D carry ls True
      (fun _ => ⟨hD, hcarry, hfit, ha0, ha1, hls⟩)
  obtain ⟨ls', htls, hval⟩ := hres trivial
  exact ⟨ls', t, hst, htpc, htpr, htm, htls, hval⟩

private theorem ps_call_muladd_any {image : Image} (hc : PackSigCode image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) :
    ∃ t : MachineState,
      Steps image s 448 595 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1988)] s t := by
  obtain ⟨t, hst, htpc, htpr, htm, -⟩ :=
    ps_call_muladd_cond hc.ps hc.mal idx w imm hw hdec htgt s hpc 0 0 [] False (fun h => h.elim)
  exact ⟨t, hst, htpc, htpr, htm⟩

/-! ### Symbolic Blocks (`159..180`, `CODE_sg_ps_step1_pack[0..17]`, `200..210`) -/

private def psH167Init : List (BitVec 32) := (CODE_pack_sig.drop 159).take 3
private def psH167Body : List (BitVec 32) := (CODE_pack_sig.drop 162).take 16
private def psH167Step : List (BitVec 32) := (CODE_pack_sig.drop 179).take 2
private def psS1Init   : List (BitVec 32) := CODE_sg_ps_step1_pack.take 3
private def psS1Body   : List (BitVec 32) := (CODE_sg_ps_step1_pack.drop 3).take 12
private def psS1Step   : List (BitVec 32) := (CODE_sg_ps_step1_pack.drop 16).take 2
private def psHHeadIni : List (BitVec 32) := (CODE_pack_sig.drop 200).take 3
private def psHHeadBdy : List (BitVec 32) := (CODE_pack_sig.drop 203).take 5
private def psHHeadStp : List (BitVec 32) := (CODE_pack_sig.drop 209).take 2

shrincs_block psH167InitSym := symRun {} psH167Init 0x1000#64 6
shrincs_block psH167BodySym := symRun {} psH167Body 0x1000#64 20
shrincs_block psH167StepSym := symRun {} psH167Step 0x1000#64 4
shrincs_block psS1InitSym   := symRun {} psS1Init   0x1000#64 6
shrincs_block psS1BodySym   := symRun {} psS1Body   0x1000#64 16
shrincs_block psS1StepSym   := symRun {} psS1Step   0x1000#64 4
shrincs_block psHHeadIniSym := symRun {} psHHeadIni 0x1000#64 6
shrincs_block psHHeadBdySym := symRun {} psHHeadBdy 0x1000#64 8
shrincs_block psHHeadStpSym := symRun {} psHHeadStp 0x1000#64 4

private theorem psIndepH167Init : allPcIndep psH167Init = true := rfl
private theorem psIndepH167Body : allPcIndep psH167Body = true := rfl
private theorem psIndepH167Step : allPcIndep psH167Step = true := rfl
private theorem psIndepS1Init   : allPcIndep psS1Init   = true := rfl
private theorem psIndepS1Body   : allPcIndep psS1Body   = true := rfl
private theorem psIndepS1Step   : allPcIndep psS1Step   = true := rfl
private theorem psIndepHHeadIni : allPcIndep psHHeadIni = true := rfl
private theorem psIndepHHeadBdy : allPcIndep psHHeadBdy = true := rfl
private theorem psIndepHHeadStp : allPcIndep psHHeadStp = true := rfl

private theorem psPresH167Init : regFilePreserved [.x9, .x18] psH167InitSym.res.st.regs = true := rfl
private theorem psPresH167Body : regFilePreserved [.x5, .x6, .x7, .x10, .x11] psH167BodySym.res.st.regs = true := rfl
private theorem psPresH167Step : regFilePreserved [.x9] psH167StepSym.res.st.regs = true := rfl
private theorem psPresS1Init   : regFilePreserved [.x9, .x18] psS1InitSym.res.st.regs = true := rfl
private theorem psPresS1Body   : regFilePreserved [.x5, .x6, .x7, .x10, .x11] psS1BodySym.res.st.regs = true := rfl
private theorem psPresS1Step   : regFilePreserved [.x9] psS1StepSym.res.st.regs = true := rfl
private theorem psPresHHeadIni : regFilePreserved [.x9, .x18] psHHeadIniSym.res.st.regs = true := rfl
private theorem psPresHHeadBdy : regFilePreserved [.x5, .x6, .x10, .x11] psHHeadBdySym.res.st.regs = true := rfl
private theorem psPresHHeadStp : regFilePreserved [.x9] psHHeadStpSym.res.st.regs = true := rfl

private theorem psMemH167Init : psH167InitSym.res.st.mem = [] := rfl
private theorem psMemH167Body : psH167BodySym.res.st.mem = [] := rfl
private theorem psMemH167Step : psH167StepSym.res.st.mem = [] := rfl
private theorem psMemS1Init   : psS1InitSym.res.st.mem   = [] := rfl
private theorem psMemS1Body   : psS1BodySym.res.st.mem   = [] := rfl
private theorem psMemS1Step   : psS1StepSym.res.st.mem   = [] := rfl
private theorem psMemHHeadIni : psHHeadIniSym.res.st.mem = [] := rfl
private theorem psMemHHeadBdy : psHHeadBdySym.res.st.mem = [] := rfl
private theorem psMemHHeadStp : psHHeadStpSym.res.st.mem = [] := rfl

/-! ### Part B: 31 × `135^4` Chain-Digit Loop (`159..180`) -/

private theorem ps_h167_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p) :
    ∀ (j : Nat), j ≤ 30 →
    ∀ (ls : List Nat) (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x288#64 →
      SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (19 + 4 * (j + 1)) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = BitVec.ofNat 64 (135 ^ 4) →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 475 * (j + 1) ∧ cyc ≤ 630 * (j + 1) ∧
        t.pc = SG_PC_pack_sig + 0x2d4#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1988)] s t ∧
        LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 19 := by
  intro j; induction j with
  | zero =>
    intro _ ls s hpc hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 0 <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 152#64 := by decide
    have hstB := symRun_reloc psH167BodySym psIndepH167Body (CodeAt.sub hc.ps 162 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH167BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq]; decide)
    set s1 := psH167BodySym.res.st.toState s (psH167BodySym.res.pc.eval s + ((base + 0x288#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 178) := by
      rw [SymState.toState_pc]; dsimp only [psH167BodySym.res, E.eval]; exact bv_reloc_off base 0x288#64 0x1040#64 0x2c8#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Body s _
    set d0 := (smallDigitsOf p).getD 19 0
    set d1 := (smallDigitsOf p).getD 20 0
    set d2 := (smallDigitsOf p).getD 21 0
    set d3 := (smallDigitsOf p).getD 22 0
    have hd0 : d0 < 135 := by have h := smallDigitsOf_lt_rad hp 19 (by omega); rw [smallRadList_getD_val.2.2 19 (by omega) (by omega)] at h; exact h
    have hd1 : d1 < 135 := by have h := smallDigitsOf_lt_rad hp 20 (by omega); rw [smallRadList_getD_val.2.2 20 (by omega) (by omega)] at h; exact h
    have hd2 : d2 < 135 := by have h := smallDigitsOf_lt_rad hp 21 (by omega); rw [smallRadList_getD_val.2.2 21 (by omega) (by omega)] at h; exact h
    have hd3 : d3 < 135 := by have h := smallDigitsOf_lt_rad hp 22 (by omega); rw [smallRadList_getD_val.2.2 22 (by omega) (by omega)] at h; exact h
    set chunk := ((d3 * 135 + d2) * 135 + d1) * 135 + d0
    have hchunkLt : chunk < 135 ^ 4 := by omega
    have htv19 : tailVal p 19 = tailVal p 23 * 135 ^ 4 + chunk := by
      rw [tailVal_step hp 19 (by omega), tailVal_step hp 20 (by omega), tailVal_step hp 21 (by omega), tailVal_step hp 22 (by omega),
        smallRadList_getD_val.2.2 19 (by omega) (by omega), smallRadList_getD_val.2.2 20 (by omega) (by omega),
        smallRadList_getD_val.2.2 21 (by omega) (by omega), smallRadList_getD_val.2.2 22 (by omega) (by omega)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 chunk := by
      rw [SymState.toState_getReg]; dsimp only [psH167BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h19, h9, hptrEq,
        show (ADDR_SMALL_DIGS + 152#64 + 24#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 22) from by decide,
        show (ADDR_SMALL_DIGS + 152#64 + 16#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 21) from by decide,
        show (ADDR_SMALL_DIGS + 152#64 + 8#64 : Word)  = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 20) from by decide,
        show (ADDR_SMALL_DIGS + 152#64 : Word)         = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 19) from by decide,
        hdg 22 (by decide), hdg 21 (by decide), hdg 20 (by decide), hdg 19 (by decide)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hfit : FracCodec.ofLimbs ls * 135 ^ 4 + chunk < 2 ^ (32 * 49) := by
      rw [hval, ← htv19, show 32 * 49 = 8 * SMALL_BYTES by decide]; exact tailVal_lt hp 19 (by decide)
    obtain ⟨ls', s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 178 0xebdfe0ef#32 0x1feebc#21 rfl rfl (by decide) (135 ^ 4) chunk ls (by decide) (by omega) hfit
        s1 hs1pc (by rw [SymState.toState_getReg]; dsimp only [psH167BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18)
        hs1_11 ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psH167StepSym psIndepH167Step (CodeAt.sub hc.ps 179 2 (by decide)) s2 hs2pc (by trivial)
    set t := psH167StepSym.res.st.toState s2 (psH167StepSym.res.pc.eval s2 + ((base + 0x2cc#64) - 0x1000#64))
    have htpc : t.pc = base + 0x2d4#64 := by
      rw [SymState.toState_pc]; dsimp only [psH167StepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2cc#64 0x1008#64 0x2d4#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresH167Step s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Step s2 _
    exact ⟨ls', _, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a)),
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (htm2 _).trans (hs2ls.2.2 i hi)⟩, by rw [hs2val, hval, ← htv19]⟩
  | succ j' ih =>
    intro hj ls s hpc hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set idx := 19 + 4 * (j' + 1)
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 (j' + 1) <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (2#64 : Word).toNat % 64 = 2 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hptrOff : ∀ off : Nat, off ≤ 3 → ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * off) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hptrN : ∀ off : Nat, off ≤ 3 → (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hptr0 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx)).toNat = 0x1a00 + 8 * idx := by simpa using hptrN 0 (by omega)
    have hstB := symRun_reloc psH167BodySym psIndepH167Body (CodeAt.sub hc.ps 162 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH167BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq,
            show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega)]
          simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hptr0]; omega) (by rw [hptr0]; omega),
                 bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 3 (by omega)]; omega) (by rw [hptrN 3 (by omega)]; omega)⟩)
    set s1 := psH167BodySym.res.st.toState s (psH167BodySym.res.pc.eval s + ((base + 0x288#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 178) := by
      rw [SymState.toState_pc]; dsimp only [psH167BodySym.res, E.eval]; exact bv_reloc_off base 0x288#64 0x1040#64 0x2c8#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Body s _
    set d0 := (smallDigitsOf p).getD idx 0
    set d1 := (smallDigitsOf p).getD (idx + 1) 0
    set d2 := (smallDigitsOf p).getD (idx + 2) 0
    set d3 := (smallDigitsOf p).getD (idx + 3) 0
    have hd0 : d0 < 135 := by have h := smallDigitsOf_lt_rad hp idx (by omega); rw [smallRadList_getD_val.2.2 idx (by omega) (by omega)] at h; exact h
    have hd1 : d1 < 135 := by have h := smallDigitsOf_lt_rad hp (idx + 1) (by omega); rw [smallRadList_getD_val.2.2 (idx + 1) (by omega) (by omega)] at h; exact h
    have hd2 : d2 < 135 := by have h := smallDigitsOf_lt_rad hp (idx + 2) (by omega); rw [smallRadList_getD_val.2.2 (idx + 2) (by omega) (by omega)] at h; exact h
    have hd3 : d3 < 135 := by have h := smallDigitsOf_lt_rad hp (idx + 3) (by omega); rw [smallRadList_getD_val.2.2 (idx + 3) (by omega) (by omega)] at h; exact h
    set chunk := ((d3 * 135 + d2) * 135 + d1) * 135 + d0
    have hchunkLt : chunk < 135 ^ 4 := by omega
    have htv : tailVal p idx = tailVal p (idx + 4) * 135 ^ 4 + chunk := by
      rw [tailVal_step hp idx (by omega), tailVal_step hp (idx + 1) (by omega),
        tailVal_step hp (idx + 2) (by omega), tailVal_step hp (idx + 3) (by omega),
        smallRadList_getD_val.2.2 idx (by omega) (by omega), smallRadList_getD_val.2.2 (idx + 1) (by omega) (by omega),
        smallRadList_getD_val.2.2 (idx + 2) (by omega) (by omega), smallRadList_getD_val.2.2 (idx + 3) (by omega) (by omega)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 chunk := by
      rw [SymState.toState_getReg]; dsimp only [psH167BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h19, h9, hptrEq,
        show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
        show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
        hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega),
        hdg (idx + 3) (by unfold SMALL_DIGITS; omega), hdg (idx + 2) (by unfold SMALL_DIGITS; omega),
        hdg (idx + 1) (by unfold SMALL_DIGITS; omega), hdg idx (by unfold SMALL_DIGITS; omega)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hidx4 : idx + 4 = 19 + 4 * (j' + 1 + 1) := by omega
    have hfit : FracCodec.ofLimbs ls * 135 ^ 4 + chunk < 2 ^ (32 * 49) := by
      rw [hval, ← hidx4, ← htv, show 32 * 49 = 8 * SMALL_BYTES by decide]; exact tailVal_lt hp idx (by omega)
    obtain ⟨ls1, s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 178 0xebdfe0ef#32 0x1feebc#21 rfl rfl (by decide) (135 ^ 4) chunk ls (by decide) (by omega) hfit
        s1 hs1pc (by rw [SymState.toState_getReg]; dsimp only [psH167BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18)
        hs1_11 ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psH167StepSym psIndepH167Step (CodeAt.sub hc.ps 179 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psH167StepSym.res.st.toState s2 (psH167StepSym.res.pc.eval s2 + ((base + 0x2cc#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
      rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x288#64 := by
      rw [SymState.toState_pc]; dsimp only [psH167StepSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]
        exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2cc#64 0xfbc#64 0x288#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresH167Step s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Step s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1988)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨ls', stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3, htls', htval'⟩ :=
      ih (by omega) ls1 s3 hs3pc
        (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
        ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
        (by rw [hs2val, hval, ← hidx4, ← htv])
        (by rw [SymState.toState_getReg]; dsimp only [psH167StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨ls', _, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, htls', htval'⟩

/-! ### Part C: 3 × `143^3` Step-1 Digit Stub (`CODE_sg_ps_step1_pack[0..18]`) -/

private theorem ps_step1_step {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (j : Nat) (hj : j < 3) (s : MachineState)
    (hpc : s.pc = SG_PC_ps_step1_pack + BitVec.ofNat 64 (4 * 3))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 j)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (143 ^ 3))
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ (st cyc : Nat) (t : MachineState),
      Steps image s st cyc t ∧ st ≤ 465 ∧ cyc ≤ 630 ∧
      t.pc = SG_PC_ps_step1_pack + BitVec.ofNat 64 (4 * (if 0 < j then 3 else 18)) ∧
      t.getReg .x9 = BitVec.ofNat 64 j + 0xffffffffffffffff#64 ∧
      RegsPreserved (.x9 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1988)] s t ∧
      (TailGood p (10 + 3 * (j + 1)) s → TailGood p (10 + 3 * j) t) := by
  set base := SG_PC_ps_step1_pack
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set idx := 10 + 3 * j
  have hptrOff : ∀ off : Nat, off ≤ 2 →
      ADDR_SMALL_DIGS + BitVec.ofNat 64 j * 24#64 + BitVec.ofNat 64 (8 * (10 + off)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
    rw [BitVec.add_assoc]; refine congrArg (ADDR_SMALL_DIGS + ·) (BitVec.eq_of_toNat_eq ?_)
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hptrN : ∀ off : Nat, off ≤ 2 →
      (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
  have hstB := symRun_reloc psS1BodySym psIndepS1Body (CodeAt.sub hc.s1Pack 3 12 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psS1BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [h19, h9,
          show (96#64 : Word) = BitVec.ofNat 64 (8 * (10 + 2)) from rfl,
          show (88#64 : Word) = BitVec.ofNat 64 (8 * (10 + 1)) from rfl,
          show (80#64 : Word) = BitVec.ofNat 64 (8 * (10 + 0)) from rfl,
          hptrOff 2 (by omega), hptrOff 1 (by omega), hptrOff 0 (by omega)]
        exact ⟨bgsAccessValid8 (by rw [hptrN 0 (by omega)]; omega) (by rw [hptrN 0 (by omega)]; omega),
               bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
               bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega)⟩)
  set s1 := psS1BodySym.res.st.toState s _ with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 15) := by
    rw [hs1, SymState.toState_pc]; dsimp only [psS1BodySym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresS1Body s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemS1Body s _
  set d0 := (smallDigitsOf p).getD idx 0
  set d1 := (smallDigitsOf p).getD (idx + 1) 0
  set d2 := (smallDigitsOf p).getD (idx + 2) 0
  set chunk := (d2 * 143 + d1) * 143 + d0
  have htv : Encodable p → tailVal p idx = tailVal p (idx + 3) * 143 ^ 3 + chunk := fun hp => by
    rw [tailVal_step hp idx (by omega), tailVal_step hp (idx + 1) (by omega), tailVal_step hp (idx + 2) (by omega),
      smallRadList_getD_val.2.1 idx (by omega) (by omega),
      smallRadList_getD_val.2.1 (idx + 1) (by omega) (by omega),
      smallRadList_getD_val.2.1 (idx + 2) (by omega) (by omega)]
    dsimp only [chunk, d0, d1, d2]; ring
  have hidx3 : idx + 3 = 10 + 3 * (j + 1) := by omega
  obtain ⟨ls, hls⟩ : ∃ ls : List Nat, TailGood p (10 + 3 * (j + 1)) s →
      LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p (10 + 3 * (j + 1)) := by
    by_cases hg : TailGood p (10 + 3 * (j + 1)) s
    · obtain ⟨ls, h⟩ := hg.2.2; exact ⟨ls, fun _ => h⟩
    · exact ⟨[], fun h => absurd h hg⟩
  obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1, hs2G⟩ :=
    ps_call_muladd_cond hc.s1Pack hc.mal 15 0xd64fe0ef#32 0x1fe564#21 rfl rfl (by decide) s1 hs1pc
      (143 ^ 3) chunk ls (TailGood p (10 + 3 * (j + 1)) s) (fun hg => by
        obtain ⟨hl, hval⟩ := hls hg
        have hd0 : d0 < 143 := by have h := smallDigitsOf_lt_rad hg.1 idx (by omega); rw [smallRadList_getD_val.2.1 idx (by omega) (by omega)] at h; exact h
        have hd1 : d1 < 143 := by have h := smallDigitsOf_lt_rad hg.1 (idx + 1) (by omega); rw [smallRadList_getD_val.2.1 (idx + 1) (by omega) (by omega)] at h; exact h
        have hd2 : d2 < 143 := by have h := smallDigitsOf_lt_rad hg.1 (idx + 2) (by omega); rw [smallRadList_getD_val.2.1 (idx + 2) (by omega) (by omega)] at h; exact h
        have hchunkLt : chunk < 143 ^ 3 := by omega
        refine ⟨by decide, by omega, ?_,
          by rw [hs1, SymState.toState_getReg]; dsimp only [psS1BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18,
          ?_, LimbsAt.of_memEq hl hs1m⟩
        · rw [hval, ← hidx3, ← htv hg.1, show 32 * 49 = 8 * SMALL_BYTES by decide]; exact tailVal_lt hg.1 idx (by omega)
        · rw [hs1, SymState.toState_getReg]; dsimp only [psS1BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [h19, h9,
            show (96#64 : Word) = BitVec.ofNat 64 (8 * (10 + 2)) from rfl,
            show (88#64 : Word) = BitVec.ofNat 64 (8 * (10 + 1)) from rfl,
            show (80#64 : Word) = BitVec.ofNat 64 (8 * (10 + 0)) from rfl,
            hptrOff 2 (by omega), hptrOff 1 (by omega), hptrOff 0 (by omega),
            show idx + 0 = idx from Nat.add_zero idx,
            hg.2.1 (idx + 2) (by unfold SMALL_DIGITS; omega),
            hg.2.1 (idx + 1) (by unfold SMALL_DIGITS; omega),
            hg.2.1 idx (by unfold SMALL_DIGITS; omega)]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
  have hs2pr : RegsPreserved callerClob s s2 :=
    (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x1800, 0x1988)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 j := (hs2pr .x9 (by decide)).trans h9
  have hstS := symRun_reloc psS1StepSym psIndepS1Step (CodeAt.sub hc.s1Pack 16 2 (by decide)) s2 hs2pc (by trivial)
  set t := psS1StepSym.res.st.toState s2 _ with ht
  have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresS1Step s2 _
  have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemS1Step s2 _
  have htm : MemEqOutside [(0x1800, 0x1988)] s t := fun a ha => (htm2 a).trans (hs2m a ha)
  refine ⟨_, _, t, (hstB.trans hstM).trans hstS,
    by dsimp only [psS1BodySym.res, psS1StepSym.res]; omega,
    by dsimp only [psS1BodySym.res, psS1StepSym.res]; omega, ?_, ?_,
    (hs2pr.sgWeaken (by decide)).sgComp (htpr2.sgWeaken (by decide)), htm, fun hg => ?_⟩
  · rw [ht, SymState.toState_pc]; dsimp only [psS1StepSym.res]
    cases j with
    | zero =>
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2_9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
    | succ j' =>
      have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
        rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
          BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2_9, hdec9]; exact bv_not_slt_zero (by omega)),
        if_pos (Nat.succ_pos _)]
      dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [psS1StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2_9]
  · obtain ⟨ls', hl', hv'⟩ := hs2G hg
    exact ⟨hg.1, smallDigsAt_limbs hg.2.1 htm, ls', LimbsAt.of_memEq hl' htm2, by rw [hv', (hls hg).2, ← hidx3, ← htv hg.1]⟩

private theorem ps_step1_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) :
    ∀ (j : Nat), j < 3 → ∀ (s : MachineState),
      s.pc = SG_PC_ps_step1_pack + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = BitVec.ofNat 64 (143 ^ 3) →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 465 * (j + 1) ∧ cyc ≤ 630 * (j + 1) ∧
        t.pc = SG_PC_ps_step1_pack + BitVec.ofNat 64 (4 * 18) ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1988)] s t ∧
        (TailGood p (10 + 3 * (j + 1)) s → TailGood p 10 t) := by
  intro j; induction j with
  | zero =>
    intro hj s hpc h9 h18 h19
    obtain ⟨st, cyc, t, hst, hstLe, hcycLe, htpc, _, htpr, htm, hG⟩ :=
      ps_step1_step hc p 0 hj s hpc h9 h18 h19
    exact ⟨st, cyc, t, hst, by omega, by omega, by simpa using htpc, htpr, htm, hG⟩
  | succ j ih =>
    intro hj s hpc h9 h18 h19
    obtain ⟨st1, cyc1, u, hst, hst1Le, hcyc1Le, hupc, hu9, hupr, hum, hG⟩ :=
      ps_step1_step hc p (j + 1) hj s hpc h9 h18 h19
    have hdec9 : BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j := by
      rw [show BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 j + 1#64 from (bv_ofNat_add j 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    obtain ⟨st2, cyc2, t, hst', hst2Le, hcyc2Le, htpc, htpr, htm, hG'⟩ := ih (by omega) u (by simpa using hupc)
      (hu9.trans hdec9) ((hupr .x18 (by decide)).trans h18) ((hupr .x19 (by decide)).trans h19)
    exact ⟨st1 + st2, cyc1 + cyc2, t, hst.trans hst', by omega, by omega, htpc,
      hupr.sgComp htpr, hum.trans htm, fun h => hG' (hG h)⟩

/-- `CODE_pack_sig[181]` → `CODE_sg_ps_step1_pack[0..18]` → `CODE_pack_sig[200]`.
    Conditional on `TailGood`, serving both `ps_horner_spec` and `ps_horner_steps_any`. -/
private theorem ps_step1_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x2d4#64) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ (st cyc : Nat) (t : MachineState),
      Steps image s st cyc t ∧ st ≤ 1400 ∧ cyc ≤ 1900 ∧
      t.pc = SG_PC_pack_sig + 0x320#64 ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1988)] s t ∧
      (TailGood p 19 s → TailGood p 10 t) := by
  have hj1 := ps_j hc.ps 181 0x1110006f#32 0x910#21 rfl rfl s hpc
  set s0 := s.setPC (s.pc + signExtend21 0x910#21)
  have hs0pc : s0.pc = SG_PC_ps_step1_pack := by dsimp only [s0, MachineState.setPC]; rw [hpc]; decide
  have hs0r : ∀ r, s0.getReg r = s.getReg r := fun r => MachineState.getReg_setPC ..
  have hs0m : ∀ a, s0.getMem a = s.getMem a := fun a => MachineState.getMem_setPC ..
  have hstI := symRun_reloc psS1InitSym psIndepS1Init (CodeAt.sub hc.s1Pack 0 3 (by decide)) s0 hs0pc (by trivial)
  set s1 := psS1InitSym.res.st.toState s0 _
  have hs1pc : s1.pc = SG_PC_ps_step1_pack + BitVec.ofNat 64 (4 * 3) := by
    rw [SymState.toState_pc]; dsimp only [psS1InitSym.res, E.eval]; decide
  have hs1pr : RegsPreserved [.x9, .x18] s0 s1 := regsPreserved_of_sym psPresS1Init s0 _
  have hs1m : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil psMemS1Init s0 _
  obtain ⟨stL, cycL, s2, hstL, hstLLe, hcycLLe, hs2pc, hs2pr, hs2m, hG⟩ :=
    ps_step1_loop hc p 2 (by decide) s1 hs1pc
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; rfl)
      ((hs1pr .x19 (by decide)).trans ((hs0r .x19).trans h19))
  have hj2 := ps_j hc.s1Pack 18 0xef4ff06f#32 0x1ff6f4#21 rfl rfl s2 hs2pc
  set t := s2.setPC (s2.pc + signExtend21 0x1ff6f4#21)
  have htpc : t.pc = SG_PC_pack_sig + 0x320#64 := by dsimp only [t, MachineState.setPC]; rw [hs2pc]; decide
  have htr : ∀ r, t.getReg r = s2.getReg r := fun r => MachineState.getReg_setPC ..
  have htm2 : ∀ a, t.getMem a = s2.getMem a := fun a => MachineState.getMem_setPC ..
  refine ⟨_, _, t, ((hj1.trans hstI).trans hstL).trans hj2,
    by dsimp only [psS1InitSym.res]; omega,
    by dsimp only [psS1InitSym.res]; omega,
    htpc, ?_, fun a ha => (htm2 a).trans ((hs2m a ha).trans ((hs1m a).trans (hs0m a))), fun hg => ?_⟩
  · intro r hr
    rw [htr r]
    have h1 : r ∉ (.x9 :: callerClob) := fun h => hr (by revert h; cases r <;> decide)
    have h2 : r ∉ [.x9, .x18] := fun h => hr (by revert h; cases r <;> decide)
    rw [hs2pr r h1, hs1pr r h2, hs0r r]
  · obtain ⟨hp, hd, ls, hl, hv⟩ := hg
    have hg1 : TailGood p 19 s1 :=
      ⟨hp, fun k hk => ((hs1m _).trans (hs0m _)).trans (hd k hk), ls,
       LimbsAt.of_memEq hl (fun a => (hs1m a).trans (hs0m a)), hv⟩
    obtain ⟨hp', hd', ls', hl', hv'⟩ := hG hg1
    exact ⟨hp', fun k hk => (htm2 _).trans (hd' k hk), ls', LimbsAt.of_memEq hl' htm2, hv'⟩

/-! ### Part E: 10 Head Radices Loop (`200..210`) -/

private theorem ps_hhead_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p) :
    ∀ (k : Nat), k ≤ 9 →
    ∀ (ls : List Nat) (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x32c#64 →
      RodataAt s → SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (k + 1) →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 465 * (k + 1) ∧ cyc ≤ 615 * (k + 1) ∧
        t.pc = SG_PC_pack_sig + 0x34c#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1988)] s t ∧
        LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 0 := by
  intro k; induction k with
  | zero =>
    intro _ ls s hpc hro hdg hls hval h9 h18 h19
    set base := SG_PC_pack_sig
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9]; decide)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    have hr0 := smallRadList_getD_val.1 0 (by decide)
    have hd0 : (smallDigitsOf p).getD 0 0 < smallHeadRad 0 := by
      have h := smallDigitsOf_lt_rad hp 0 (by decide); rw [hr0.1] at h; exact h
    have htv0 : tailVal p 0 = tailVal p 1 * smallHeadRad 0 + (smallDigitsOf p).getD 0 0 := by
      rw [tailVal_step hp 0 (by decide), hr0.1]; ring
    have hfit : FracCodec.ofLimbs ls * smallHeadRad 0 + (smallDigitsOf p).getD 0 0 < 2 ^ (32 * 49) := by
      rw [hval, ← htv0, show 32 * 49 = 8 * SMALL_BYTES by decide]; exact tailVal_lt hp 0 (by decide)
    obtain ⟨ls', s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) (smallHeadRad 0) ((smallDigitsOf p).getD 0 0) ls
        (by omega) (by omega) hfit s1 hs1pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h18, h9, show (BitVec.ofNat 64 0 <<< ((3#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (8 * 0) from by decide]
            exact hro.smallHead 0 (by decide))
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, show (BitVec.ofNat 64 0 <<< ((3#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (8 * 0) from by decide]
            exact hdg 0 (by decide))
        ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set t := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have htpc : t.pc = base + 0x34c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0x1008#64 0x34c#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresHHeadStp s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    exact ⟨ls', _, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a)),
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (htm2 _).trans (hs2ls.2.2 i hi)⟩, by rw [hs2val, hval, ← htv0]⟩
  | succ k' ih =>
    intro hk ls s hpc hro hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hsh8 : BitVec.ofNat 64 (k' + 1) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (k' + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hroN : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0xfffac0 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]; omega
    have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0x1a00 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9, hsh8]; simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hdgN]; omega) (by rw [hdgN]; omega),
                 bgsAccessValid8 (by rw [hroN]; omega) (by rw [hroN]; omega)⟩)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    have hrk := smallRadList_getD_val.1 (k' + 1) (by omega)
    have hdk : (smallDigitsOf p).getD (k' + 1) 0 < smallHeadRad (k' + 1) := by
      have h := smallDigitsOf_lt_rad hp (k' + 1) (by omega); rw [hrk.1] at h; exact h
    have htvk : tailVal p (k' + 1) = tailVal p (k' + 2) * smallHeadRad (k' + 1) + (smallDigitsOf p).getD (k' + 1) 0 := by
      rw [tailVal_step hp (k' + 1) (by omega), hrk.1]; ring
    have hfit : FracCodec.ofLimbs ls * smallHeadRad (k' + 1) + (smallDigitsOf p).getD (k' + 1) 0 < 2 ^ (32 * 49) := by
      rw [hval, ← htvk, show 32 * 49 = 8 * SMALL_BYTES by decide]; exact tailVal_lt hp (k' + 1) (by omega)
    obtain ⟨ls1, s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) (smallHeadRad (k' + 1)) ((smallDigitsOf p).getD (k' + 1) 0) ls
        (by omega) (by omega) hfit s1 hs1pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h18, h9, hsh8]; exact hro.smallHead (k' + 1) (by omega))
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, hsh8]; exact hdg (k' + 1) (by unfold SMALL_DIGITS; omega))
        ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k' := by
      rw [show BitVec.ofNat 64 (k' + 1) = BitVec.ofNat 64 k' + 1#64 from (bv_ofNat_add k' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x32c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]
        exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0xfe8#64 0x32c#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresHHeadStp s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1988)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨ls', stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3, htls', htval'⟩ :=
      ih (by omega) ls1 s3 hs3pc
        (hro.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; decide))
        (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
        ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
        (by rw [hs2val, hval, ← htvk])
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadStpSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨ls', _, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, htls', htval'⟩

theorem ps_horner_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x25c#64)
    (hro : RodataAt s) (hdg : SmallDigsAt s p)
    (hls : LimbsAt s (List.replicate 49 0)) (hval0 : FracCodec.ofLimbs (List.replicate 49 0) = 0)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
      Steps image s st cyc t ∧ st ≤ 38000 ∧ cyc ≤ 50500 ∧
      t.pc = SG_PC_pack_sig + 0x34c#64 ∧
      RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1988)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = FracCodec.encode smallRadList (smallDigitsOf p) := by
  set base := SG_PC_pack_sig
  -- A. Merkle digits `179..143`
  obtain ⟨stA, cycA, s2, hstA, hstALe, hcycALe, hs2pc, hs2pr, hs2m, hs2G⟩ := ps_mix_spec hc p s hpc h19
  obtain ⟨-, -, ls1, hs2ls, hs2val⟩ := hs2G ⟨hp, hdg, _, hls, hval0.trans (tailVal_180 p).symm⟩
  -- B. 31 × 135^4 loop
  have hstI1 := symRun_reloc psH167InitSym psIndepH167Init (CodeAt.sub hc.ps 159 3 (by decide)) s2 hs2pc (by trivial)
  set s3 := psH167InitSym.res.st.toState s2 (psH167InitSym.res.pc.eval s2 + ((base + 0x27c#64) - 0x1000#64))
  have hs3pc : s3.pc = base + 0x288#64 := by
    rw [SymState.toState_pc]; dsimp only [psH167InitSym.res, E.eval]; exact bv_reloc_off base 0x27c#64 0x100c#64 0x288#64 (by decide)
  have hs3pr2 : RegsPreserved [.x9, .x18] s2 s3 := regsPreserved_of_sym psPresH167Init s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Init s2 _
  have hs3m : MemEqOutside [(0x1800, 0x1988)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
  have hs3pr : RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s s3 :=
    (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
  obtain ⟨ls2, stB, cycB, s4, hstB, hstBLe, hcycBLe, hs4pc, hs4pr3, hs4m3, hs4ls, hs4val⟩ :=
    ps_h167_loop hc p hp 30 le_rfl ls1 s3 hs3pc
      (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
      hs2val rfl rfl
      ((hs3pr .x19 (by decide)).trans h19)
  have hs4m : MemEqOutside [(0x1800, 0x1988)] s s4 := hs3m.trans hs4m3
  have hs4pr : RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s s4 :=
    hs3pr.sgComp (hs4pr3.sgWeaken (by decide))
  have hs4dg : SmallDigsAt s4 p := hdg.of_memEqOutside hs4m (fun r hr => by simp at hr; subst hr; right; decide)
  -- C. 3 × 143^3 step1 stub (`d[10..18]`)
  obtain ⟨stC, cycC, s8, hstC, hstCLe, hcycCLe, hs8pc, hs8pr4, hs8m4, hs8G⟩ :=
    ps_step1_spec hc p s4 hs4pc ((hs4pr .x19 (by decide)).trans h19)
  obtain ⟨-, -, ls4, hs8ls, hs8val⟩ := hs8G ⟨hp, hs4dg, ls2, hs4ls, hs4val⟩
  have hs8m : MemEqOutside [(0x1800, 0x1988)] s s8 := hs4m.trans hs8m4
  have hs8pr : RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s s8 :=
    hs4pr.sgComp (hs8pr4.sgWeaken (by decide))
  -- E. 10 head radices loop
  have hstI2 := symRun_reloc psHHeadIniSym psIndepHHeadIni (CodeAt.sub hc.ps 200 3 (by decide)) s8 hs8pc (by trivial)
  set s9 := psHHeadIniSym.res.st.toState s8 (psHHeadIniSym.res.pc.eval s8 + ((base + 0x320#64) - 0x1000#64))
  have hs9pc : s9.pc = base + 0x32c#64 := by
    rw [SymState.toState_pc]; dsimp only [psHHeadIniSym.res, E.eval]; exact bv_reloc_off base 0x320#64 0x100c#64 0x32c#64 (by decide)
  have hs9pr8 : RegsPreserved [.x9, .x18] s8 s9 := regsPreserved_of_sym psPresHHeadIni s8 _
  have hs9m8 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil psMemHHeadIni s8 _
  have hs9m : MemEqOutside [(0x1800, 0x1988)] s s9 := fun a ha => (hs9m8 a).trans (hs8m a ha)
  have hs9pr : RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s s9 :=
    hs8pr.sgComp (hs9pr8.sgWeaken (by decide))
  obtain ⟨ls', stE, cycE, t, hstE, hstELe, hcycELe, htpc, htpr9, htm9, htls', htval'⟩ :=
    ps_hhead_loop hc p hp 9 le_rfl ls4 s9 hs9pc
      (hro.of_memEqOutside hs9m (fun r hr => by simp at hr; subst hr; decide))
      (hdg.of_memEqOutside hs9m (fun r hr => by simp at hr; subst hr; right; decide))
      ⟨hs8ls.1, hs8ls.2.1, fun i hi => (hs9m8 _).trans (hs8ls.2.2 i hi)⟩
      hs8val rfl rfl
      ((hs9pr .x19 (by decide)).trans h19)
  exact ⟨ls', _, _, t, (((hstA.trans hstI1).trans hstB).trans hstC).trans (hstI2.trans hstE),
    by dsimp only [psH167InitSym.res, psHHeadIniSym.res]; omega,
    by dsimp only [psH167InitSym.res, psHHeadIniSym.res]; omega,
    htpc, hs9pr.sgComp (htpr9.sgWeaken (by decide)), hs9m.trans htm9, htls', htval'⟩

/-! ### Untracked Horner Loops (`ps_horner_steps_any`) -/

private theorem ps_h167_loop_any {image : Image} (hc : PackSigCode image) :
    ∀ (j : Nat), j ≤ 30 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x288#64 →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ st cyc t,
        Steps image s st cyc t ∧ st ≤ 475 * (j + 1) ∧ cyc ≤ 630 * (j + 1) ∧
        t.pc = SG_PC_pack_sig + 0x2d4#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1988)] s t := by
  intro j; induction j with
  | zero =>
    intro _ s hpc h9 h19
    set base := SG_PC_pack_sig
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 0 <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 152#64 := by decide
    have hstB := symRun_reloc psH167BodySym psIndepH167Body (CodeAt.sub hc.ps 162 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH167BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]; rw [h19, h9, hptrEq]; decide)
    set s1 := psH167BodySym.res.st.toState s (psH167BodySym.res.pc.eval s + ((base + 0x288#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 178) := by
      rw [SymState.toState_pc]; dsimp only [psH167BodySym.res, E.eval]; exact bv_reloc_off base 0x288#64 0x1040#64 0x2c8#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Body s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 178 0xebdfe0ef#32 0x1feebc#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psH167StepSym psIndepH167Step (CodeAt.sub hc.ps 179 2 (by decide)) s2 hs2pc (by trivial)
    set t := psH167StepSym.res.st.toState s2 (psH167StepSym.res.pc.eval s2 + ((base + 0x2cc#64) - 0x1000#64))
    have htpc : t.pc = base + 0x2d4#64 := by
      rw [SymState.toState_pc]; dsimp only [psH167StepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2cc#64 0x1008#64 0x2d4#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresH167Step s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Step s2 _
    exact ⟨_, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega, by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))⟩
  | succ j' ih =>
    intro hj s hpc h9 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set idx := 19 + 4 * (j' + 1)
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 (j' + 1) <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (2#64 : Word).toNat % 64 = 2 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hptrOff : ∀ off : Nat, off ≤ 3 → ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * off) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
      rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_DIGS + ·) (by rw [bv_ofNat_add, show 8 * idx + 8 * off = 8 * (idx + off) by omega])
    have hptrN : ∀ off : Nat, off ≤ 3 → (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hptr0 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx)).toNat = 0x1a00 + 8 * idx := by simpa using hptrN 0 (by omega)
    have hstB := symRun_reloc psH167BodySym psIndepH167Body (CodeAt.sub hc.ps 162 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH167BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq, show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega)]
          simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hptr0]; omega) (by rw [hptr0]; omega),
                 bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 3 (by omega)]; omega) (by rw [hptrN 3 (by omega)]; omega)⟩)
    set s1 := psH167BodySym.res.st.toState s (psH167BodySym.res.pc.eval s + ((base + 0x288#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 178) := by
      rw [SymState.toState_pc]; dsimp only [psH167BodySym.res, E.eval]; exact bv_reloc_off base 0x288#64 0x1040#64 0x2c8#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Body s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 178 0xebdfe0ef#32 0x1feebc#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psH167StepSym psIndepH167Step (CodeAt.sub hc.ps 179 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psH167StepSym.res.st.toState s2 (psH167StepSym.res.pc.eval s2 + ((base + 0x2cc#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
      rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x288#64 := by
      rw [SymState.toState_pc]; dsimp only [psH167StepSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]; exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2cc#64 0xfbc#64 0x288#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresH167Step s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Step s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1988)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 := ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3⟩ :=
      ih (by omega) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psH167StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨_, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega, by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3⟩

private theorem ps_hhead_loop_any {image : Image} (hc : PackSigCode image) :
    ∀ (k : Nat), k ≤ 9 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x32c#64 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ st cyc t,
        Steps image s st cyc t ∧ st ≤ 465 * (k + 1) ∧ cyc ≤ 615 * (k + 1) ∧
        t.pc = SG_PC_pack_sig + 0x34c#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1988)] s t := by
  intro k; induction k with
  | zero =>
    intro _ s hpc h9 h18 h19
    set base := SG_PC_pack_sig
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]; rw [h18, h19, h9]; decide)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set t := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have htpc : t.pc = base + 0x34c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0x1008#64 0x34c#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresHHeadStp s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    exact ⟨_, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega, by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))⟩
  | succ k' ih =>
    intro hk s hpc h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hsh8 : BitVec.ofNat 64 (k' + 1) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (k' + 1)) := by
      apply BitVec.eq_of_toNat_eq; rw [show (3#64 : Word).toNat % 64 = 3 from rfl]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hroN : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0xfffac0 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]; omega
    have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0x1a00 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9, hsh8]; simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hdgN]; omega) (by rw [hdgN]; omega), bgsAccessValid8 (by rw [hroN]; omega) (by rw [hroN]; omega)⟩)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k' := by
      rw [show BitVec.ofNat 64 (k' + 1) = BitVec.ofNat 64 k' + 1#64 from (bv_ofNat_add k' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x32c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]; exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0xfe8#64 0x32c#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresHHeadStp s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1988)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 := ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3⟩ :=
      ih (by omega) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadStpSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨_, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega, by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3⟩

theorem ps_horner_steps_any {image : Image} (hc : PackSigCode image)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x25c#64) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ st cyc t,
      Steps image s st cyc t ∧ st ≤ 38000 ∧ cyc ≤ 50500 ∧
      t.pc = SG_PC_pack_sig + 0x34c#64 ∧
      RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1988)] s t := by
  set base := SG_PC_pack_sig
  let dummyP : ParsedSig := ⟨0, fun _ => 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  obtain ⟨stA, cycA, s2, hstA, hstALe, hcycALe, hs2pc, hs2pr, hs2m, -⟩ :=
    ps_mix_spec hc dummyP s hpc h19
  have hstI1 := symRun_reloc psH167InitSym psIndepH167Init (CodeAt.sub hc.ps 159 3 (by decide)) s2 hs2pc (by trivial)
  set s3 := psH167InitSym.res.st.toState s2 (psH167InitSym.res.pc.eval s2 + ((base + 0x27c#64) - 0x1000#64))
  have hs3pc : s3.pc = base + 0x288#64 := by
    rw [SymState.toState_pc]; dsimp only [psH167InitSym.res, E.eval]; exact bv_reloc_off base 0x27c#64 0x100c#64 0x288#64 (by decide)
  have hs3pr2 : RegsPreserved [.x9, .x18] s2 s3 := regsPreserved_of_sym psPresH167Init s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Init s2 _
  have hs3m : MemEqOutside [(0x1800, 0x1988)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
  have hs3pr : RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s s3 :=
    (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
  obtain ⟨stB, cycB, s4, hstB, hstBLe, hcycBLe, hs4pc, hs4pr3, hs4m3⟩ :=
    ps_h167_loop_any hc 30 le_rfl s3 hs3pc rfl ((hs3pr .x19 (by decide)).trans h19)
  have hs4m : MemEqOutside [(0x1800, 0x1988)] s s4 := hs3m.trans hs4m3
  have hs4pr : RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s s4 :=
    hs3pr.sgComp (hs4pr3.sgWeaken (by decide))
  obtain ⟨stC, cycC, s8, hstC, hstCLe, hcycCLe, hs8pc, hs8pr4, hs8m4, -⟩ :=
    ps_step1_spec hc dummyP s4 hs4pc ((hs4pr .x19 (by decide)).trans h19)
  have hs8m : MemEqOutside [(0x1800, 0x1988)] s s8 := hs4m.trans hs8m4
  have hs8pr : RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s s8 :=
    hs4pr.sgComp (hs8pr4.sgWeaken (by decide))
  have hstI2 := symRun_reloc psHHeadIniSym psIndepHHeadIni (CodeAt.sub hc.ps 200 3 (by decide)) s8 hs8pc (by trivial)
  set s9 := psHHeadIniSym.res.st.toState s8 (psHHeadIniSym.res.pc.eval s8 + ((base + 0x320#64) - 0x1000#64))
  have hs9pc : s9.pc = base + 0x32c#64 := by
    rw [SymState.toState_pc]; dsimp only [psHHeadIniSym.res, E.eval]; exact bv_reloc_off base 0x320#64 0x100c#64 0x32c#64 (by decide)
  have hs9pr8 : RegsPreserved [.x9, .x18] s8 s9 := regsPreserved_of_sym psPresHHeadIni s8 _
  have hs9m8 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil psMemHHeadIni s8 _
  have hs9m : MemEqOutside [(0x1800, 0x1988)] s s9 := fun a ha => (hs9m8 a).trans (hs8m a ha)
  have hs9pr : RegsPreserved (.x9 :: .x18 :: .x20 :: .x21 :: .x22 :: callerClob) s s9 :=
    hs8pr.sgComp (hs9pr8.sgWeaken (by decide))
  obtain ⟨stE, cycE, t, hstE, hstELe, hcycELe, htpc, htpr9, htm9⟩ :=
    ps_hhead_loop_any hc 9 le_rfl s9 hs9pc rfl rfl ((hs9pr .x19 (by decide)).trans h19)
  exact ⟨_, _, t, (((hstA.trans hstI1).trans hstB).trans hstC).trans (hstI2.trans hstE),
    by dsimp only [psH167InitSym.res, psHHeadIniSym.res]; omega,
    by dsimp only [psH167InitSym.res, psHHeadIniSym.res]; omega,
    htpc, hs9pr.sgComp (htpr9.sgWeaken (by decide)), hs9m.trans htm9⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner
