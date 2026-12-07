import ShrincsGolfCandidate.M167_2832.Machine.VfStartStages
import ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack

/-!
# `M167_2832` Compact `vf_start` Tail (`CODE_golf_vf_start_tail`, 66 insns) & Stage Proofs

`CODE_rodata_unpack` (24 insns at `0x1000..0x1060`) + `[jal ra, unpack_sig]` (1 insn at `0x1060`) +
`CODE_golf_vf_start_tail` (66 insns at `0x1064..0x116c`) replaces the 92-insn `CODE_vf_start`
(`368 B`) with 91 insns (`364 B`, `-4 B` net code AND `-706 B` RODATA = **`-710 B`**!),
placing the rigid middle block `verifyMidCode` (`hout_node_c1 .. unrank_wots_mitm`, 657 insns) at
`GVF_MID_BASE = 0x116c#64`.

Key size-reduction techniques in `CODE_golf_vf_start_tail`:
1. Persistent `s7 = 0x1000#64` (`ADDR_HBUF`) across `wireHMsg`, `authTopReconstruct`, and PK compare.
2. `ld t3, 560(sp)` reads `HMSG_T_MSG` directly from `DATA_BASE + 560 = 0xfffe20#64`.
3. Drops redundant `sd zero, 56(s7)` (`0x1038`) and `sd zero, 848(s7)` (`0x1350`) using initial zero RAM.
4. Reorders `build_dp0_only` (A & B) and `build_cum_a` BEFORE `bgs_verify`, passing `bgs_verify`'s
   `(a0..a5)` directly into `golf_ht_verify` with zero callee-saved spills/moves (`-12` insns!).
5. Shares the halt `ecall` between success, PK-mismatch (`a0 = 1` already from `ht_verify`), and `vf_fail`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfVfStartStages

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfDecodeHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsDpProof
open ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.VfStartStages
open ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Fixed Layout Addresses & `CODE_golf_vf_start_tail` (`0x1064..0x116c`) -/

abbrev GVF_START_BASE : Word := 0x1060#64
abbrev GVF_TAIL_BASE  : Word := 0x1064#64
abbrev GVF_MID_BASE   : Word := 0x116c#64

abbrev GVF_PC_hout_node_c1       : Word := GVF_MID_BASE
abbrev GVF_PC_hout_nodem         : Word := GVF_MID_BASE + 0x0030#64
abbrev GVF_PC_hash_merge_m       : Word := GVF_MID_BASE + 0x0064#64
abbrev GVF_PC_run_chain          : Word := GVF_MID_BASE + 0x00b4#64
abbrev GVF_PC_divmod_144_nhtx    : Word := GVF_MID_BASE + 0x0168#64
abbrev GVF_PC_divmod_128_64      : Word := GVF_MID_BASE + 0x01cc#64
abbrev GVF_PC_unrank_cw          : Word := GVF_MID_BASE + 0x0214#64
abbrev GVF_PC_check_hmsg         : Word := GVF_MID_BASE + 0x0294#64
abbrev GVF_PC_decode_hmsg_fields : Word := GVF_MID_BASE + 0x0334#64
abbrev GVF_PC_build_dp0_only     : Word := GVF_MID_BASE + 0x04e8#64
abbrev GVF_PC_build_cum_a        : Word := GVF_MID_BASE + 0x05c4#64
abbrev GVF_PC_unrank_wots_mitm   : Word := GVF_MID_BASE + 0x067c#64
abbrev GVF_PC_golf_ht_verify     : Word := GVF_MID_BASE + 0x0a44#64
abbrev GVF_PC_golf_bgs_verify    : Word := GVF_MID_BASE + 0x0d0c#64

def CODE_golf_vf_start_tail : List (BitVec 32) := [
  0x10050063#32, 0x00001bb7#32, 0x00300293#32, 0x005bb023#32, 0x060bb303#32, 0x068bb383#32, 0x006bb423#32, 0x007bb823#32,
  0x03003303#32, 0x006bbc23#32, 0x03803303#32, 0x026bb023#32, 0x04003303#32, 0x026bb423#32, 0x04803303#32, 0x026bb823#32,
  0x00000293#32, 0x000b8513#32, 0x04000593#32, 0x040b8613#32, 0x00000073#32, 0x348000ef#32, 0x0a050463#32, 0x00058413#32,
  0x00058513#32, 0x3d8000ef#32, 0x090bb303#32, 0x098bb383#32, 0x23013e03#32, 0x03c30eb3#32, 0x03c33f33#32, 0x03c38fb3#32,
  0x01ff0f33#32, 0x008e8eb3#32, 0x008ebfb3#32, 0x01ff0f33#32, 0x038f5f93#32, 0x08500313#32, 0x066ff463#32, 0x35dbb023#32,
  0x35ebb423#32, 0x00010537#32, 0x00b00593#32, 0x02b00613#32, 0x1a300693#32, 0x53c000ef#32, 0x00028537#32, 0x00b00593#32,
  0x03500613#32, 0x1d700693#32, 0x528000ef#32, 0x600000ef#32, 0x545000ef#32, 0x279000ef#32, 0x02050463#32, 0x040bb303#32,
  0x02003383#32, 0x00731a63#32, 0x048bb303#32, 0x02803383#32, 0x00731463#32, 0x00000513#32, 0x00100293#32, 0x00000073#32,
  0x00100513#32, 0xff5ff06f#32
]

theorem CODE_golf_vf_start_tail_length : CODE_golf_vf_start_tail.length = 66 := by decide

/-! ### 2. Symbolic Basic Blocks for `CODE_golf_vf_start_tail` -/

theorem gvfSub {image : Image} (htail : CodeAt image GVF_TAIL_BASE CODE_golf_vf_start_tail)
    (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = sliceCode CODE_golf_vf_start_tail off len)
    (hlen : off + len ≤ CODE_golf_vf_start_tail.length) :
    CodeAt image (GVF_TAIL_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub htail off len hlen

def gvfBlkBr1       : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 0 1
def gvfBlkHMsg      : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 1 19
def gvfBlkBr2       : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 22 1
def gvfBlkPreDec    : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 23 2
def gvfBlkAuthTop   : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 26 13
def gvfBlkAuthTopSt : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 39 2
def gvfBlkDpPrepA   : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 41 4
def gvfBlkDpPrepB   : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 46 4
def gvfBlkBr3       : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 54 1
def gvfBlkPkCmp0    : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 55 3
def gvfBlkPkCmp1    : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 58 3
def gvfBlkOk        : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 61 2
def gvfBlkHalt      : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 62 1
def gvfBlkFail      : List (BitVec 32) := sliceCode CODE_golf_vf_start_tail 64 2

shrincs_block gvfSymBr1       := symRun {} gvfBlkBr1       0x1000#64 4
shrincs_block gvfSymHMsg      := symRun {} gvfBlkHMsg      0x1000#64 24
shrincs_block gvfSymBr2       := symRun {} gvfBlkBr2       0x1000#64 4
shrincs_block gvfSymPreDec    := symRun {} gvfBlkPreDec    0x1000#64 4
shrincs_block gvfSymAuthTop   := symRun {} gvfBlkAuthTop   0x1000#64 18
shrincs_block gvfSymAuthTopSt := symRun {} gvfBlkAuthTopSt 0x1000#64 6
shrincs_block gvfSymDpPrepA   := symRun {} gvfBlkDpPrepA   0x1000#64 8
shrincs_block gvfSymDpPrepB   := symRun {} gvfBlkDpPrepB   0x1000#64 8
shrincs_block gvfSymBr3       := symRun {} gvfBlkBr3       0x1000#64 4
shrincs_block gvfSymPkCmp0    := symRun {} gvfBlkPkCmp0    0x1000#64 6
shrincs_block gvfSymPkCmp1    := symRun {} gvfBlkPkCmp1    0x1000#64 6
shrincs_block gvfSymOk        := symRun {} gvfBlkOk        0x1000#64 4
shrincs_block gvfSymHalt      := symRun {} gvfBlkHalt      0x1000#64 4
shrincs_block gvfSymFail      := symRun {} gvfBlkFail      0x1000#64 4

theorem gvfIndepBr1       : allPcIndep gvfBlkBr1       = true := rfl
theorem gvfIndepHMsg      : allPcIndep gvfBlkHMsg      = true := rfl
theorem gvfIndepBr2       : allPcIndep gvfBlkBr2       = true := rfl
theorem gvfIndepPreDec    : allPcIndep gvfBlkPreDec    = true := rfl
theorem gvfIndepAuthTop   : allPcIndep gvfBlkAuthTop   = true := rfl
theorem gvfIndepAuthTopSt : allPcIndep gvfBlkAuthTopSt = true := rfl
theorem gvfIndepDpPrepA   : allPcIndep gvfBlkDpPrepA   = true := rfl
theorem gvfIndepDpPrepB   : allPcIndep gvfBlkDpPrepB   = true := rfl
theorem gvfIndepBr3       : allPcIndep gvfBlkBr3       = true := rfl
theorem gvfIndepPkCmp0    : allPcIndep gvfBlkPkCmp0    = true := rfl
theorem gvfIndepPkCmp1    : allPcIndep gvfBlkPkCmp1    = true := rfl
theorem gvfIndepOk        : allPcIndep gvfBlkOk        = true := rfl
theorem gvfIndepHalt      : allPcIndep gvfBlkHalt      = true := rfl
theorem gvfIndepFail      : allPcIndep gvfBlkFail      = true := rfl

theorem gvfMemNilBr1     : gvfSymBr1.res.st.mem     = [] := rfl
theorem gvfMemNilBr2     : gvfSymBr2.res.st.mem     = [] := rfl
theorem gvfMemNilPreDec  : gvfSymPreDec.res.st.mem  = [] := rfl
theorem gvfMemNilAuthTop : gvfSymAuthTop.res.st.mem = [] := rfl
theorem gvfMemNilDpPrepA : gvfSymDpPrepA.res.st.mem = [] := rfl
theorem gvfMemNilDpPrepB : gvfSymDpPrepB.res.st.mem = [] := rfl
theorem gvfMemNilBr3     : gvfSymBr3.res.st.mem     = [] := rfl
theorem gvfMemNilPkCmp0  : gvfSymPkCmp0.res.st.mem  = [] := rfl
theorem gvfMemNilPkCmp1  : gvfSymPkCmp1.res.st.mem  = [] := rfl
theorem gvfMemNilOk      : gvfSymOk.res.st.mem      = [] := rfl
theorem gvfMemNilHalt    : gvfSymHalt.res.st.mem    = [] := rfl
theorem gvfMemNilFail    : gvfSymFail.res.st.mem    = [] := rfl

/-! ### 3. Halt & Fail Stage Specs -/

theorem gvf_halt_spec {image : Image} (htail : CodeAt image GVF_TAIL_BASE CODE_golf_vf_start_tail)
    (u : MachineState) (hpc : u.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 62)) :
    ∃ v, Steps image u 1 1 v ∧
      fetch image v = some (.base .ECALL) ∧
      v.getReg .x5 = 1#64 ∧ v.getReg .x10 = u.getReg .x10 := by
  have hst := symRun_reloc gvfSymHalt gvfIndepHalt (gvfSub htail 62 1 gvfBlkHalt rfl (by decide)) u hpc
    (by simp [Result.obligs, gvfSymHalt.res, Oblig.all])
  set v := gvfSymHalt.res.st.toState u
    (gvfSymHalt.res.pc.eval u + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 62)) - 0x1000#64)) with hv
  have hv_pc : v.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 63) := by
    rw [hv, SymState.toState_pc]; simp only [gvfSymHalt.res, E.eval]; decide
  refine ⟨v, Steps.of_eq hst (by simp [gvfSymHalt.res]) (by simp [gvfSymHalt.res]),
    by rw [CodeAt.fetch_at htail 63 0x00000073#32 rfl v hv_pc, decode_ecall],
    by rw [hv, SymState.toState_getReg]; simp [gvfSymHalt.res, RegFile.get, E.eval],
    by rw [hv, SymState.toState_getReg]; simp [gvfSymHalt.res, RegFile.get, E.eval]⟩

theorem gvf_failHalt_spec {image : Image} (htail : CodeAt image GVF_TAIL_BASE CODE_golf_vf_start_tail)
    (u : MachineState) (hpc : u.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 64)) :
    ∃ v, Steps image u 3 3 v ∧
      fetch image v = some (.base .ECALL) ∧
      v.getReg .x5 = 1#64 ∧ v.getReg .x10 = 1#64 := by
  have hstF := symRun_reloc gvfSymFail gvfIndepFail (gvfSub htail 64 2 gvfBlkFail rfl (by decide)) u hpc
    (by simp [Result.obligs, gvfSymFail.res, Oblig.all])
  set u1 := gvfSymFail.res.st.toState u
    (gvfSymFail.res.pc.eval u + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 64)) - 0x1000#64)) with hu1
  have hu1_pc : u1.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 62) := by
    rw [hu1, SymState.toState_pc]; simp only [gvfSymFail.res, E.eval]; decide
  have hu1_10 : u1.getReg .x10 = 1#64 := by
    rw [hu1, SymState.toState_getReg]; simp [gvfSymFail.res, RegFile.get, E.eval]
  obtain ⟨v, hstH, hfv, hv5, hv10⟩ := gvf_halt_spec htail u1 hu1_pc
  exact ⟨v, Steps.of_eq (hstF.trans hstH) (by simp [gvfSymFail.res]) (by simp [gvfSymFail.res]),
    hfv, hv5, hv10.trans hu1_10⟩

/-! ### 4. `authTopReconstruct` Stage Spec (`tIdx 26..40`) -/

theorem gvf_authTop_spec {image : Image} (htail : CodeAt image GVF_TAIL_BASE CODE_golf_vf_start_tail)
    (p : ParsedSig) (carryMsg : Nat) (hcarry : carryMsg < HMSG_T_MSG)
    (s : MachineState) (hpc : s.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 26))
    (hro : RodataAt s) (hsig : SigInMem s p)
    (hx2 : s.getReg .x2 = DATA_BASE) (hx8 : s.getReg .x8 = BitVec.ofNat 64 carryMsg)
    (hx23 : s.getReg .x23 = 0x1000#64)
    (hzero1350 : s.getMem 0x1350#64 = 0#64) :
    match authTopReconstruct p.authTopRem carryMsg with
    | none =>
        ∃ st cyc t, st ≤ 13 ∧ cyc ≤ 26 ∧ Steps image s st cyc t ∧
          t.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 64)
    | some authTop =>
        ∃ st cyc t, st ≤ 15 ∧ cyc ≤ 28 ∧ Steps image s st cyc t ∧
          t.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 41) ∧
          NodeAt t ADDR_AUTH_TOP authTop ∧
          t.getReg .x2 = DATA_BASE ∧
          t.getReg .x23 = 0x1000#64 ∧
          MemEqOutside [(0x1340, 0x1358)] s t := by
  have hst1 := symRun_reloc gvfSymAuthTop gvfIndepAuthTop
    (gvfSub htail 26 13 gvfBlkAuthTop rfl (by decide)) s hpc
    (by simp [Result.obligs, gvfSymAuthTop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx2, hx23, DATA_BASE]; decide)
  set u1 := gvfSymAuthTop.res.st.toState s
    (gvfSymAuthTop.res.pc.eval s + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s u1 :=
    SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gvfMemNilAuthTop s _
  have hremLo : s.getMem (4096#64 + 144#64) = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := hsig.topRemLo
  have hremHi : s.getMem (4096#64 + 152#64) = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := hsig.topRemHi
  have hTmsg : s.getMem (DATA_BASE + 560#64) = BitVec.ofNat 64 HMSG_T_MSG := hro.hmsgConsts.2.2.2.2.2.2.1
  have hfit := authTopRem_fit hsig.enc.2.1 hcarry
  have hm := u128_mul_add_merkle (rem := p.authTopRem) (T := HMSG_T_MSG) (carry := carryMsg)
    (by decide) (by unfold HMSG_T_MSG at hcarry; omega) hfit
  dsimp only at hm
  set lo : Word := BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) * BitVec.ofNat 64 HMSG_T_MSG + BitVec.ofNat 64 carryMsg
  set cr : Word := if lo.ult (BitVec.ofNat 64 carryMsg) = true then 1 else 0
  set hi : Word := rv64_mulhu (BitVec.ofNat 64 (p.authTopRem % 2 ^ 64)) (BitVec.ofNat 64 HMSG_T_MSG) +
    BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) * BitVec.ofNat 64 HMSG_T_MSG + cr
  have hu1_29 : u1.getReg .x29 = lo := by
    simp only [hu1, SymState.toState_getReg, gvfSymAuthTop.res, RegFile.get, E.eval, BinOp.eval,
      hx2, hx23, hremLo, hTmsg, hx8, lo]
  have hu1_30 : u1.getReg .x30 = hi := by
    simp only [hu1, SymState.toState_getReg, gvfSymAuthTop.res, RegFile.get, E.eval, BinOp.eval,
      hx2, hx23, hremLo, hremHi, hTmsg, hx8, hi, cr, lo, BitVec.ult]
  have hu1_23 : u1.getReg .x23 = 0x1000#64 := (hreg1 .x23 (by decide)).trans hx23
  unfold authTopReconstruct
  dsimp only
  by_cases hlt : p.authTopRem * HMSG_T_MSG + carryMsg < MERKLE_RADIX
  · rw [if_pos hlt]
    have hult_true : (hi >>> 56).ult 133#64 = true := hm.2.2.1.mpr hlt
    have hu1_pc : u1.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 39) := by
      rw [hu1, SymState.toState_pc]
      simp only [gvfSymAuthTop.res, E.eval, BinOp.eval, CmpOp.eval, hx2, hx23, hremLo, hremHi, hTmsg, hx8,
        show (56#64 : Word).toNat % 64 = 56 from rfl]
      change (if !((hi >>> 56).ult 133#64) then _ else _) + _ = _
      rw [hult_true]; decide
    have hst2 := symRun_reloc gvfSymAuthTopSt gvfIndepAuthTopSt
      (gvfSub htail 39 2 gvfBlkAuthTopSt rfl (by decide)) u1 hu1_pc
      (by simp [Result.obligs, gvfSymAuthTopSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1_23]; decide)
    set u2 := gvfSymAuthTopSt.res.st.toState u1
      (gvfSymAuthTopSt.res.pc.eval u1 + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hu2
    have hreg2 : RegsPreserved [] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hparts := hm.2.2.2 hlt
    refine ⟨gvfSymAuthTop.res.steps + gvfSymAuthTopSt.res.steps,
      gvfSymAuthTop.res.cycles + gvfSymAuthTopSt.res.cycles, u2,
      by simp [gvfSymAuthTop.res, gvfSymAuthTopSt.res],
      by simp [gvfSymAuthTop.res, gvfSymAuthTopSt.res],
      hst1.trans hst2,
      by rw [hu2, SymState.toState_pc]; simp only [gvfSymAuthTopSt.res, E.eval]; decide,
      ⟨by rw [hu2, SymState.toState_getMem]
          simp only [gvfSymAuthTopSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_AUTH_TOP, hu1_23, hu1_29, hparts.1,
            show (4096#64 : Word) + 832#64 = 4928#64 from rfl,
            show (4096#64 : Word) + 840#64 = 4936#64 from rfl,
            show (4928#64 : Word) ≠ 4936#64 by decide, ↓reduceIte],
       by rw [hu2, SymState.toState_getMem]
          simp only [gvfSymAuthTopSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_AUTH_TOP, hu1_23, hu1_30, hparts.2.1,
            show (4096#64 : Word) + 840#64 = 4936#64 from rfl,
            show (4928#64 : Word) + 8#64 = 4936#64 from rfl, ↓reduceIte],
       by rw [hu2, SymState.toState_getMem]
          simp only [gvfSymAuthTopSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_AUTH_TOP, hu1_23, hparts.2.2,
            show (4096#64 : Word) + 832#64 = 4928#64 from rfl,
            show (4096#64 : Word) + 840#64 = 4936#64 from rfl,
            show (4928#64 : Word) + 16#64 = 0x1350#64 from rfl,
            show (0x1350#64 : Word) ≠ 4936#64 by decide,
            show (0x1350#64 : Word) ≠ 4928#64 by decide, ↓reduceIte]
          exact (hmem1 0x1350#64).trans hzero1350⟩,
      (hreg2 .x2 (by decide)).trans ((hreg1 .x2 (by decide)).trans hx2),
      (hreg2 .x23 (by decide)).trans hu1_23,
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hu2, SymState.toState_getMem, memEval_eq_of_ne u1 _ a (by
          intro kv hkv; simp only [gvfSymAuthTopSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl <;> (
            intro heq; have h1 := congrArg BitVec.toNat heq
            simp only [Addr.eval, E.eval, BinOp.eval, hu1_23] at h1
            first | (change a.toNat = 0x1340 at h1; omega)
                  | (change a.toNat = 0x1348 at h1; omega))), hmem1]⟩
  · rw [if_neg hlt]
    have hult_false : (hi >>> 56).ult 133#64 = false := by
      cases hc : (hi >>> 56).ult 133#64
      · rfl
      · exact False.elim (hlt (hm.2.2.1.mp hc))
    have hu1_pc : u1.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 64) := by
      rw [hu1, SymState.toState_pc]
      simp only [gvfSymAuthTop.res, E.eval, BinOp.eval, CmpOp.eval, hx2, hx23, hremLo, hremHi, hTmsg, hx8,
        show (56#64 : Word).toNat % 64 = 56 from rfl]
      change (if !((hi >>> 56).ult 133#64) then _ else _) + _ = _
      rw [hult_false]; decide
    exact ⟨gvfSymAuthTop.res.steps, gvfSymAuthTop.res.cycles, u1,
      by simp [gvfSymAuthTop.res], by simp [gvfSymAuthTop.res], hst1, hu1_pc⟩

/-! ### 5. Reordered `DP0_A`, `DP0_B`, `CUM_A` Stage Spec (`tIdx 41..51`) -/

theorem gvf_dpAndCumA_spec {image : Image}
    (htail : CodeAt image GVF_TAIL_BASE CODE_golf_vf_start_tail)
    (hdp0 : CodeAt image GVF_PC_build_dp0_only CODE_build_dp0_only)
    (hcuma : CodeAt image GVF_PC_build_cum_a CODE_build_cum_a)
    (s : MachineState) (hpc : s.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 41))
    (hzero : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0#64) :
    ∃ st cyc t, st ≤ 61800 ∧ cyc ≤ 69350 ∧
      Steps image s st cyc t ∧
      t.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 52) ∧
      Dp0InMem t ADDR_DP0_A 11 43 419 ∧
      Dp0InMem t ADDR_DP0_B 11 53 471 ∧
      CumAInMem t ∧
      t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x23 = s.getReg .x23 ∧
      MemEqOutside [(0x10000, 0x43490)] s t := by
  have hstP1 := symRun_reloc gvfSymDpPrepA gvfIndepDpPrepA
    (gvfSub htail 41 4 gvfBlkDpPrepA rfl (by decide)) s hpc
    (by simp [Result.obligs, gvfSymDpPrepA.res, Oblig.all])
  set u1 := gvfSymDpPrepA.res.st.toState s
    (gvfSymDpPrepA.res.pc.eval s + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 41)) - 0x1000#64)) with hu1
  have hu1_pc : u1.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 45) := by
    rw [hu1, SymState.toState_pc]; simp only [gvfSymDpPrepA.res, E.eval]; decide
  have hregP1 : RegsPreserved [.x10, .x11, .x12, .x13] s u1 := SymState.regsPreserved (by decide) s _
  have hmemP1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gvfMemNilDpPrepA s _
  have hfjA : fetch image u1 = some (.base (.JAL .x1 1340#21)) := by
    rw [CodeAt.fetch_at htail 45 0x53c000ef#32 rfl u1 hu1_pc]; rfl
  have hstJA := Steps.of_jal_ra hfjA
  set u1a := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 1340#21) with hu1a
  obtain ⟨u2, stA, cycA, hstA_le, hcycA_le, hstA, hu2_pc, hdpA2, hregA, hmemA⟩ :=
    buildDp0Only_spec hdp0 (tblBase := ADDR_DP0_A) (by decide) (by decide)
      11 43 419 (by decide) (by decide) (by decide) (by decide) (by decide) u1a
      (by change u1.pc + _ = _; rw [hu1_pc]; decide)
      (fun a h1 h2 => by rw [hu1a, jal_getMem, hmemP1]; exact hzero a (by change 0x10000 ≤ a.toNat at h1; omega) (by change a.toNat < 0x10000 + 12 * 8192 at h2; omega))
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, gvfSymDpPrepA.res, RegFile.get, E.eval, ADDR_DP0_A])
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, gvfSymDpPrepA.res, RegFile.get, E.eval])
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, gvfSymDpPrepA.res, RegFile.get, E.eval])
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, gvfSymDpPrepA.res, RegFile.get, E.eval])
  have hstA_bd : stA ≤ 22300 := le_trans hstA_le dp0RowsCost_A_st
  have hcycA_bd : cycA ≤ 22300 := le_trans hcycA_le dp0RowsCost_A_cyc
  have hu2_pc' : u2.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 46) := by
    rw [hu2_pc, hu1a, jal_getReg_x1, hu1_pc]; decide
  have hstP2 := symRun_reloc gvfSymDpPrepB gvfIndepDpPrepB
    (gvfSub htail 46 4 gvfBlkDpPrepB rfl (by decide)) u2 hu2_pc'
    (by simp [Result.obligs, gvfSymDpPrepB.res, Oblig.all])
  set u3 := gvfSymDpPrepB.res.st.toState u2
    (gvfSymDpPrepB.res.pc.eval u2 + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 46)) - 0x1000#64)) with hu3
  have hu3_pc : u3.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 50) := by
    rw [hu3, SymState.toState_pc]; simp only [gvfSymDpPrepB.res, E.eval]; decide
  have hregP2 : RegsPreserved [.x10, .x11, .x12, .x13] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemP2 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil gvfMemNilDpPrepB u2 _
  have hfjB : fetch image u3 = some (.base (.JAL .x1 1320#21)) := by
    rw [CodeAt.fetch_at htail 50 0x528000ef#32 rfl u3 hu3_pc]; rfl
  have hstJB := Steps.of_jal_ra hfjB
  set u3a := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 1320#21) with hu3a
  obtain ⟨u4, stB, cycB, hstB_le, hcycB_le, hstB, hu4_pc, hdpB4, hregB, hmemB⟩ :=
    buildDp0Only_spec hdp0 (tblBase := ADDR_DP0_B) (by decide) (by decide)
      11 53 471 (by decide) (by decide) (by decide) (by decide) (by decide) u3a
      (by change u3.pc + _ = _; rw [hu3_pc]; decide)
      (fun a h1 h2 => by
        rw [hu3a, jal_getMem, hmemP2,
          hmemA a (by intro r hr; simp at hr; subst hr; right; change 0x28000 ≤ a.toNat at h1; change 0x10000 + 12 * 8192 ≤ a.toNat; omega),
          hu1a, jal_getMem, hmemP1]
        exact hzero a (by change 0x28000 ≤ a.toNat at h1; omega) (by change a.toNat < 0x28000 + 12 * 8192 at h2; omega))
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, gvfSymDpPrepB.res, RegFile.get, E.eval, ADDR_DP0_B])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, gvfSymDpPrepB.res, RegFile.get, E.eval])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, gvfSymDpPrepB.res, RegFile.get, E.eval])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, gvfSymDpPrepB.res, RegFile.get, E.eval])
  have hstB_bd : stB ≤ 26800 := le_trans hstB_le dp0RowsCost_B_st
  have hcycB_bd : cycB ≤ 26800 := le_trans hcycB_le dp0RowsCost_B_cyc
  have hu4_pc' : u4.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 51) := by
    rw [hu4_pc, hu3a, jal_getReg_x1, hu3_pc]; decide
  have hdpA4 : Dp0InMem u4 ADDR_DP0_A 11 43 419 :=
    hdpA2.of_memEqOutside (ranges := [(0x28000, 0x40000)])
      (fun a ha => by rw [hmemB a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)), hu3a, jal_getMem, hmemP2])
      (by decide) (by decide) (by decide) (by intro r hr; simp at hr; subst hr; right; decide)
  have hfjC : fetch image u4 = some (.base (.JAL .x1 1536#21)) := by
    rw [CodeAt.fetch_at htail 51 0x600000ef#32 rfl u4 hu4_pc']; rfl
  have hstJC := Steps.of_jal_ra hfjC
  set u4a := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 1536#21) with hu4a
  obtain ⟨u5, hstC, hu5_pc, hcum5, hregC, hmemC⟩ :=
    buildCumA_spec hcuma u4a (by change u4.pc + _ = _; rw [hu4_pc']; decide)
      (hdpA4.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by intro _ h; cases h))
  have hu5_pc' : u5.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 52) := by
    rw [hu5_pc, hu4a, jal_getReg_x1, hu4_pc']; decide
  have hsaved : ∀ r, r ∉ (.x1 :: wotsDpClob) → r ∉ ([.x10, .x11, .x12, .x13] : List Reg) →
      u5.getReg r = s.getReg r := fun r hr1 hr2 => by
    have hne1 : r ≠ .x1 := fun h => hr1 (by simp [h])
    have hrw : r ∉ wotsDpClob := fun h => hr1 (by simp [h])
    rw [hregC r hrw, hu4a, jal_getReg_ne _ _ _ hne1, hregB r hrw, hu3a, jal_getReg_ne _ _ _ hne1,
      hregP2 r hr2, hregA r hrw, hu1a, jal_getReg_ne _ _ _ hne1, hregP1 r hr2]
  have htot := (((((hstP1.trans hstJA).trans hstA).trans hstP2).trans hstJB).trans hstB).trans (hstJC.trans hstC)
  refine ⟨_, _, u5,
    by simp [gvfSymDpPrepA.res, gvfSymDpPrepB.res]; omega,
    by simp [gvfSymDpPrepA.res, gvfSymDpPrepB.res]; omega,
    htot, hu5_pc',
    hdpA4.of_memEqOutside (ranges := [(0x40000, 0x43490)])
      (fun a ha => by rw [hmemC a ha, hu4a, jal_getMem]) (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; subst hr; right; decide),
    hdpB4.of_memEqOutside (ranges := [(0x40000, 0x43490)])
      (fun a ha => by rw [hmemC a ha, hu4a, jal_getMem]) (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; subst hr; right; decide),
    hcum5,
    hsaved .x2 (by decide) (by decide),
    hsaved .x23 (by decide) (by decide),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemC a (by intro r hr; simp at hr; subst hr; omega), hu4a, jal_getMem,
        hmemB a (by intro r hr; simp at hr; subst hr; change a.toNat < 0x28000 ∨ 0x28000 + 12 * 8192 ≤ a.toNat; omega),
        hu3a, jal_getMem, hmemP2,
        hmemA a (by intro r hr; simp at hr; subst hr; change a.toNat < 0x10000 ∨ 0x10000 + 12 * 8192 ≤ a.toNat; omega),
        hu1a, jal_getMem, hmemP1]⟩

/-! ### 6. Tail PK Compare & Shared Halt Spec (`tIdx 54..65`) -/

theorem gvf_tail_spec {image : Image} (htail : CodeAt image GVF_TAIL_BASE CODE_golf_vf_start_tail)
    (pk : PublicKey) (res : Option (BitVec 256))
    (s : MachineState) (hpc : s.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 54))
    (hx23 : s.getReg .x23 = 0x1000#64)
    (hpk0 : s.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hres : match res with
      | none => s.getReg .x10 = 0#64
      | some finalRaw =>
          s.getReg .x10 = 1#64 ∧
          s.getMem ADDR_HOUT = finalRaw.extractLsb' 0 64 ∧
          s.getMem (ADDR_HOUT + 8#64) = finalRaw.extractLsb' 64 64) :
    let ok := match res with | none => false | some finalRaw => pkRootOf finalRaw == pk
    ∃ st cyc t, st ≤ 10 ∧ cyc ≤ 10 ∧
      Steps image s st cyc t ∧
      fetch image t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = (if ok then 0#64 else 1#64) := by
  intro ok
  have hstB3 := symRun_reloc gvfSymBr3 gvfIndepBr3 (gvfSub htail 54 1 gvfBlkBr3 rfl (by decide)) s hpc
    (by simp [Result.obligs, gvfSymBr3.res, Oblig.all])
  set u1 := gvfSymBr3.res.st.toState s
    (gvfSymBr3.res.pc.eval s + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 54)) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [] s u1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gvfMemNilBr3 s _
  have hu1_23 : u1.getReg .x23 = 0x1000#64 := (hreg1 .x23 (by decide)).trans hx23
  cases res with
  | none =>
    have hu1_pc : u1.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 64) := by
      rw [hu1, SymState.toState_pc]; simp only [gvfSymBr3.res, E.eval, CmpOp.eval, hres]; decide
    obtain ⟨t, hstF, hft, ht5, ht10⟩ := gvf_failHalt_spec htail u1 hu1_pc
    exact ⟨gvfSymBr3.res.steps + 3, gvfSymBr3.res.cycles + 3, t,
      by simp [gvfSymBr3.res], by simp [gvfSymBr3.res], hstB3.trans hstF, hft, ht5, ht10⟩
  | some finalRaw =>
    obtain ⟨hx10, hw0, hw1⟩ := hres
    have hu1_10 : u1.getReg .x10 = 1#64 := (hreg1 .x10 (by decide)).trans hx10
    have hu1_pc : u1.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 55) := by
      rw [hu1, SymState.toState_pc]; simp only [gvfSymBr3.res, E.eval, CmpOp.eval, hx10]; decide
    have hstC0 := symRun_reloc gvfSymPkCmp0 gvfIndepPkCmp0
      (gvfSub htail 55 3 gvfBlkPkCmp0 rfl (by decide)) u1 hu1_pc
      (by simp [Result.obligs, gvfSymPkCmp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1_23]; decide)
    set u2 := gvfSymPkCmp0.res.st.toState u1
      (gvfSymPkCmp0.res.pc.eval u1 + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 55)) - 0x1000#64)) with hu2
    have hreg2 : RegsPreserved [.x6, .x7] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil gvfMemNilPkCmp0 u1 _ a).trans (hmem1 a)
    have hu2_23 : u2.getReg .x23 = 0x1000#64 := (hreg2 .x23 (by decide)).trans hu1_23
    have hu2_10 : u2.getReg .x10 = 1#64 := (hreg2 .x10 (by decide)).trans hu1_10
    have h4160 : u1.getMem (4096#64 + 64#64) = finalRaw.extractLsb' 0 64 := (hmem1 ADDR_HOUT).trans hw0
    have h32 : u1.getMem 32#64 = pk.extractLsb' 0 64 := (hmem1 32#64).trans hpk0
    by_cases heq0 : finalRaw.extractLsb' 0 64 = pk.extractLsb' 0 64
    · have hu2_pc : u2.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 58) := by
        rw [hu2, SymState.toState_pc]
        simp only [gvfSymPkCmp0.res, E.eval, BinOp.eval, CmpOp.eval, bne, hu1_23, h4160, h32, heq0,
          beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        decide
      have hstC1 := symRun_reloc gvfSymPkCmp1 gvfIndepPkCmp1
        (gvfSub htail 58 3 gvfBlkPkCmp1 rfl (by decide)) u2 hu2_pc
        (by simp [Result.obligs, gvfSymPkCmp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu2_23]; decide)
      set u3 := gvfSymPkCmp1.res.st.toState u2
        (gvfSymPkCmp1.res.pc.eval u2 + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 58)) - 0x1000#64)) with hu3
      have hreg3 : RegsPreserved [.x6, .x7] u2 u3 := SymState.regsPreserved (by decide) u2 _
      have hu3_10 : u3.getReg .x10 = 1#64 := (hreg3 .x10 (by decide)).trans hu2_10
      have h4168 : u2.getMem (4096#64 + 72#64) = finalRaw.extractLsb' 64 64 := (hmem2 (ADDR_HOUT + 8#64)).trans hw1
      have h40 : u2.getMem 40#64 = pk.extractLsb' 64 64 := (hmem2 40#64).trans hpk8
      by_cases heq1 : finalRaw.extractLsb' 64 64 = pk.extractLsb' 64 64
      · have hok : ok = true := by
          simp only [ok, beq_iff_eq]; exact (pkRootOf_eq_iff finalRaw pk).mp ⟨heq0, heq1⟩
        have hu3_pc : u3.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 61) := by
          rw [hu3, SymState.toState_pc]
          simp only [gvfSymPkCmp1.res, E.eval, BinOp.eval, CmpOp.eval, bne, hu2_23, h4168, h40, heq1,
            beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          decide
        have hstOk := symRun_reloc gvfSymOk gvfIndepOk
          (gvfSub htail 61 2 gvfBlkOk rfl (by decide)) u3 hu3_pc
          (by simp [Result.obligs, gvfSymOk.res, Oblig.all])
        set t := gvfSymOk.res.st.toState u3
          (gvfSymOk.res.pc.eval u3 + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 61)) - 0x1000#64)) with ht
        have ht_pc : t.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 63) := by
          rw [ht, SymState.toState_pc]; simp only [gvfSymOk.res, E.eval]; decide
        refine ⟨_, _, t,
          by simp [gvfSymBr3.res, gvfSymPkCmp0.res, gvfSymPkCmp1.res, gvfSymOk.res],
          by simp [gvfSymBr3.res, gvfSymPkCmp0.res, gvfSymPkCmp1.res, gvfSymOk.res],
          ((hstB3.trans hstC0).trans hstC1).trans hstOk,
          by rw [CodeAt.fetch_at htail 63 0x00000073#32 rfl t ht_pc, decode_ecall],
          by rw [ht, SymState.toState_getReg]; simp [gvfSymOk.res, RegFile.get, E.eval],
          by rw [hok]; rw [ht, SymState.toState_getReg]; simp [gvfSymOk.res, RegFile.get, E.eval]⟩
      · have hok : ok = false := by
          simp only [ok, beq_eq_false_iff_ne]
          intro h; exact heq1 ((pkRootOf_eq_iff finalRaw pk).mpr h).2
        have hne1 : (finalRaw.extractLsb' 64 64 == pk.extractLsb' 64 64) = false := beq_false_of_ne heq1
        have hu3_pc : u3.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 62) := by
          rw [hu3, SymState.toState_pc]
          simp only [gvfSymPkCmp1.res, E.eval, BinOp.eval, CmpOp.eval, bne, hu2_23, h4168, h40, hne1,
            Bool.not_false, ↓reduceIte]
          decide
        obtain ⟨t, hstH, hft, ht5, ht10⟩ := gvf_halt_spec htail u3 hu3_pc
        refine ⟨_, _, t,
          by simp [gvfSymBr3.res, gvfSymPkCmp0.res, gvfSymPkCmp1.res],
          by simp [gvfSymBr3.res, gvfSymPkCmp0.res, gvfSymPkCmp1.res],
          ((hstB3.trans hstC0).trans hstC1).trans hstH, hft, ht5, by rw [hok]; exact ht10.trans hu3_10⟩
    · have hok : ok = false := by
        simp only [ok, beq_eq_false_iff_ne]
        intro h; exact heq0 ((pkRootOf_eq_iff finalRaw pk).mpr h).1
      have hne0 : (finalRaw.extractLsb' 0 64 == pk.extractLsb' 0 64) = false := beq_false_of_ne heq0
      have hu2_pc : u2.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 62) := by
        rw [hu2, SymState.toState_pc]
        simp only [gvfSymPkCmp0.res, E.eval, BinOp.eval, CmpOp.eval, bne, hu1_23, h4160, h32, hne0,
          Bool.not_false, ↓reduceIte]
        decide
      obtain ⟨t, hstH, hft, ht5, ht10⟩ := gvf_halt_spec htail u2 hu2_pc
      refine ⟨_, _, t,
        by simp [gvfSymBr3.res, gvfSymPkCmp0.res],
        by simp [gvfSymBr3.res, gvfSymPkCmp0.res],
        (hstB3.trans hstC0).trans hstH, hft, ht5, by rw [hok]; exact ht10.trans hu2_10⟩

end ShrincsGolfCandidate.M167_2832.Machine.GolfVfStartStages
