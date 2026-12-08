import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
import ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof

/-!
# `M167_2832` L3 WOTS+C Leaf Skip Proof (`SgHtLeafSkipProof.lean`)

Proves `htLeafSkip_spec` (`CODE_ht_leaf_skip`, 52 insns + padding at `SG_PC_ht_leaf_skip = 0x2b70`),
matching `Scheme.htLeafSkipM skSeed 3 0 lf digs` for L3 signing (`L = 22, W = 43`): `pis_starts`
(two PRF calls, starts of chains `0 .. 21` into the `ADDR_SG_CHAINS` slots), then for each chain
the `42 - digs[c]` prefix steps from its start, stored back into the same slot.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Reusable Symbolic Helpers -/

theorem sg_jal {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) :=
  Steps.of_jal_ra (by rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec])

theorem sg_bv_add_ne (x a b : Word) (h : a ≠ b) : x + a ≠ x + b := by
  intro heq; apply h; have := congrArg (· - x) heq
  simpa [BitVec.add_comm x] using this

theorem sg_sh_1  : (1#64  : Word).toNat % 64 = 1  := rfl
theorem sg_sh_3  : (3#64  : Word).toNat % 64 = 3  := rfl
theorem sg_sh_5  : (5#64  : Word).toNat % 64 = 5  := rfl
theorem sg_sh_12 : (12#64 : Word).toNat % 64 = 12 := rfl
theorem sg_sh_16 : (16#64 : Word).toNat % 64 = 16 := rfl
theorem sg_sh_28 : (28#64 : Word).toNat % 64 = 28 := rfl

theorem sg_writeHash_memEqOutside (s : MachineState) (ans : BitVec 256) (h12 : s.getReg .x12 = ADDR_HOUT) :
    MemEqOutside [(0x1000, 0x1060)] s (writeHash s ans) := fun a ha => by
  have h0 := ha (0x1000, 0x1060) (List.mem_cons_self ..)
  exact writeHash_getMem_ne s ans a
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)

/-! ### Code Bundle & Symbolic Basic Blocks -/

structure HtLeafSkipCode (image : Image) : Prop where
  rc  : CodeAt image SG_PC_run_chain CODE_run_chain
  hls : CodeAt image SG_PC_ht_leaf_skip CODE_ht_leaf_skip
  ps  : CodeAt image SG_PC_pis_starts CODE_pis_starts

theorem htLeafSkipCode_SG : HtLeafSkipCode signImage :=
  ⟨codeAt_SG_run_chain, codeAt_SG_ht_leaf_skip, codeAt_SG_pis_starts⟩

private def hlsPro : List (BitVec 32) := CODE_ht_leaf_skip.take 12
private def hlsS5  : List (BitVec 32) := (CODE_ht_leaf_skip.drop 13).take 1
private def hlsPre : List (BitVec 32) := (CODE_ht_leaf_skip.drop 14).take 22
private def hlsSt  : List (BitVec 32) := (CODE_ht_leaf_skip.drop 37).take 10
private def hlsEp  : List (BitVec 32) := (CODE_ht_leaf_skip.drop 47).take 4

shrincs_block hlsProSym := symRun {} hlsPro 0x1000#64 16
shrincs_block hlsS5Sym  := symRun {} hlsS5  0x1000#64 4
shrincs_block hlsPreSym := symRun {} hlsPre 0x1000#64 26
shrincs_block hlsStSym  := symRun {} hlsSt  0x1000#64 14
shrincs_block hlsEpSym  := symRun {} hlsEp  0x1000#64 8

private theorem hlsIndepPro : allPcIndep hlsPro = true := rfl
private theorem hlsIndepS5  : allPcIndep hlsS5  = true := rfl
private theorem hlsIndepPre : allPcIndep hlsPre = true := rfl
private theorem hlsIndepSt  : allPcIndep hlsSt  = true := rfl
private theorem hlsIndepEp  : allPcIndep hlsEp  = true := rfl

private theorem hlsPresPro : regFilePreserved [.x2, .x8, .x10, .x11, .x12, .x13, .x14, .x15] hlsProSym.res.st.regs = true := rfl
private theorem hlsPresS5  : regFilePreserved [.x21] hlsS5Sym.res.st.regs = true := rfl
private theorem hlsPresPre : regFilePreserved callerClob hlsPreSym.res.st.regs = true := rfl
private theorem hlsPresSt  : regFilePreserved [.x5, .x6, .x21] hlsStSym.res.st.regs = true := rfl
private theorem hlsPresEp  : regFilePreserved [.x1, .x2, .x8, .x21] hlsEpSym.res.st.regs = true := rfl

private theorem hlsMemS5  : hlsS5Sym.res.st.mem = [] := rfl
private theorem hlsMemPre : hlsPreSym.res.st.mem = [] := rfl
private theorem hlsMemEp  : hlsEpSym.res.st.mem = [] := rfl

def hlsRange (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x5c800, 0x5cac0), (sp.toNat - 64, sp.toNat)]

/-! ### BitVec & Arithmetic Helpers -/

private theorem bv_sub42 (d : Nat) (hd : d ≤ 42) :
    42#64 - BitVec.ofNat 64 d = BitVec.ofNat 64 (42 - d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show (42#64 : Word).toNat = 42 from rfl,
    bv_ofNat_toNat_of_lt (by omega : d < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 42 - d < 2 ^ 64)]
  omega

private theorem bv_wotsDigs_addr (ch : Nat) (hch : ch < 22) :
    (BitVec.ofNat 64 ch <<< 3) + 0x1260#64 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ch) := by
  rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv_sgChains_off (ch off : Nat) (_hch : ch < 22) (_hoff : off ≤ 16) :
    (BitVec.ofNat 64 ch <<< 5) + BitVec.ofNat 64 (0x5c800 + off) =
      ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch) + BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_SG_CHAINS, Nat.shiftLeft_eq]; omega

private theorem bv_sgChains_0 (ch : Nat) (hch : ch < 22) :
    (BitVec.ofNat 64 ch <<< 5) + 0x5c800#64 = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch) := by
  simpa using bv_sgChains_off ch 0 hch (by omega)

private theorem bv_sgChains_toNat (ch off : Nat) (hch : ch < 22) (hoff : off ≤ 16) :
    (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch) + BitVec.ofNat 64 off).toNat = 0x5c800 + 32 * ch + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega

private theorem bv_wotsDigs_toNat (ch : Nat) (hch : ch < 22) :
    (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ch)).toNat = 0x1260 + 8 * ch := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WOTS_DIGS]; omega

private theorem hls_packHdr0_f3 (lf ch : Nat) (hlf : lf < 512) (hch : ch < 22) :
    ((0x3000#64 ||| (BitVec.ofNat 64 lf <<< 16)) ||| (BitVec.ofNat 64 ch <<< 28)) =
      packHdr0 0 KIND_F_HT 3 lf ch 0 0 := by
  have h := packHdr0_fHt 3 lf ch (by decide) (by omega) (by omega)
  simpa [show (BitVec.ofNat 64 3 <<< 12 : Word) = 0x3000#64 from by decide] using h

private theorem sgChains_append_one {s : MachineState} {xs : List Node} {nd : Node}
    (hxs : SgChainsInMem s xs) (hnd : NodeAt s (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * xs.length)) nd) :
    SgChainsInMem s (xs ++ [nd]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact hxs j hlt
  · have hjeq : j = xs.length := by omega
    subst hjeq
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    simpa using hnd

private theorem sgChains_of_memEq {s t : MachineState} {xs : List Node} {ranges : List (Nat × Nat)}
    (hxs : SgChainsInMem s xs) (hm : MemEqOutside ranges s t) (hlen : xs.length ≤ 22)
    (hout : ∀ j < xs.length, ∀ r ∈ ranges,
      0x5c800 + 32 * j + 16 < r.1 ∨ r.2 ≤ 0x5c800 + 32 * j) :
    SgChainsInMem t xs := fun j hj => by
  have hnd := hxs j hj
  have h0 : (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j)).toNat = 0x5c800 + 32 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
  have h8 := bv_sgChains_toNat j 8 (by omega) (by omega)
  have h16 := bv_sgChains_toNat j 16 (by omega) (by omega)
  exact hnd.of_memEqOutside hm
    (fun r hr => by have := hout j hj r hr; rw [h0]; omega)
    (fun r hr => by have := hout j hj r hr; rw [h8]; omega)
    (fun r hr => by have := hout j hj r hr; rw [h16]; omega)

private theorem hls_sp64_off (sp : Word) (hspLo : 0xf0200 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (off : Nat) (hoff : off ≤ 56) :
    (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off := by
  have hsp' : sp + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (sp.toNat - 64) :=
    bv_add_neg_const sp 0xffffffffffffffc0#64 64 hspHi (by omega) (by decide)
  rw [hsp', BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]


/-- Chain starts `j ≥ c` (`c ≤ j < 22`) still in their `ADDR_SG_CHAINS` slots. -/
def SkStartsInMem (s : MachineState) (p0 p1 : BitVec 256) (c : Nat) : Prop :=
  ∀ j, c ≤ j → j < 22 →
    s.getMem (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j)) = nodeLo0 (seedNode (pisStartOf p0 p1 j)) ∧
    s.getMem (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) + 8#64) = nodeLo1 (seedNode (pisStartOf p0 p1 j))

private theorem hls_slot_toNat (j : Nat) (hj : j < 22) :
    (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j)).toNat = 0x5c800 + 32 * j := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega

/-! ### One Chain Iteration (`14..46`) -/

private theorem hls_iter_spec {image : Image} (hc : HtLeafSkipCode image)
    (lf : Nat) (p0 p1 : BitVec 256) (digs : WotsDigits) (c : Nat) (midsAcc : List Node)
    (hlf : lf < 512) (hdigB : ∀ c < 22, wotsNat digs c ≤ 42) (hc22 : c < 22) (hlen : midsAcc.length = c)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_leaf_skip + 0x38#64)
    (hdigs : WotsDigsInMem s digs 22)
    (hch : SgChainsInMem s midsAcc.reverse)
    (hst : SkStartsInMem s p0 p1 c)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 lf)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 c) :
    SimRun image s (htChainM 3 0 lf c 0 (42 - wotsNat digs c) (seedNode (pisStartOf p0 p1 c))) 857
      (fun t m cst =>
        t.pc = SG_PC_ht_leaf_skip + (if c + 1 < 22 then 0x38#64 else 0xbc#64) ∧
        t.getReg .x21 = BitVec.ofNat 64 (c + 1) ∧
        SgChainsInMem t (m :: midsAcc).reverse ∧
        SkStartsInMem t p0 p1 (c + 1) ∧
        WotsDigsInMem t digs 22 ∧
        RegsPreserved (.x21 :: callerClob) s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c800 + 32 * c, 0x5c800 + 32 * c + 24)] s t ∧
        cst.steps ≤ 857 ∧
        cst.cycles ≤ 941 + 42 * ORACLE_QUERY_RISCV_CYCLES) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_ht_leaf_skip
  have hd_le : wotsNat digs c ≤ 42 := hdigB c hc22
  have hch0 := bv_sgChains_0 c hc22
  have hch8 := bv_sgChains_off c 8 hc22 (by omega)
  have hch16 := bv_sgChains_off c 16 hc22 (by omega)
  have hwd := bv_wotsDigs_addr c hc22
  have hslot := hls_slot_toNat c hc22
  have hslot8 := bv_sgChains_toNat c 8 hc22 (by omega)
  have hslot16 := bv_sgChains_toNat c 16 hc22 (by omega)
  -- 1. Pre block (`14..35`, 22 insns)
  have hblkPre := symRun_reloc hlsPreSym hlsIndepPre (CodeAt.sub hc.hls 14 22 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hlsPreSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_3, sg_sh_5, h21, hwd, hch8, hch0]
        refine ⟨bgsAccessValid8 (by rw [bv_wotsDigs_toNat c hc22]; omega) (by rw [bv_wotsDigs_toNat c hc22]; omega),
                bgsAccessValid8 (by rw [hslot8]; omega) (by rw [hslot8]; omega),
                bgsAccessValid8 (by rw [hslot]; omega) (by rw [hslot]; omega)⟩)
  set s1 := hlsPreSym.res.st.toState s (hlsPreSym.res.pc.eval s + ((base + 0x38#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x90#64 := by
    rw [SymState.toState_pc]; dsimp only [hlsPreSym.res, E.eval]
    exact bv_reloc_off base 0x38#64 0x1058#64 0x90#64 (by decide)
  have hs1pr : RegsPreserved callerClob s s1 := regsPreserved_of_sym hlsPresPre s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hlsMemPre s _
  have hjal := sg_jal hc.hls 36 0x8c9fe0ef#32 0x1fe8c8#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1fe8c8#21)
  have hs2pc : s2.pc = SG_PC_run_chain := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_ra : s2.getReg .x1 = base + 0x94#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2r : ∀ r, r ≠ .x1 → s2.getReg r = s1.getReg r := fun r hr => by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs2m : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨hsd0, hsd1, hsd2⟩ := seedNode_parts (pisStartOf p0 p1 c)
  have hstart := hst c le_rfl hc22
  have hdig := hdigs c hc22
  have hrc := runChain_spec hc.rc s2 hs2pc KIND_F_HT 3 lf c 0 0 (42 - wotsNat digs c) true
    (seedNode (pisStartOf p0 p1 c)) (by omega)
    (by rw [hs2r .x10 (by decide), SymState.toState_getReg]
        dsimp only [hlsPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [sg_sh_5, h21, hch0]; exact hstart.1)
    (by rw [hs2r .x11 (by decide), SymState.toState_getReg]
        dsimp only [hlsPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [sg_sh_5, h21, hch8]
        have := hstart.2
        rwa [show ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + 8#64 =
          ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + BitVec.ofNat 64 8 from rfl] at this)
    (by rw [hs2r .x12 (by decide), SymState.toState_getReg, hsd2]; rfl)
    (by rw [hs2r .x13 (by decide), SymState.toState_getReg]
        dsimp only [hlsPreSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [sg_sh_16, sg_sh_28, h8, h21]; exact hls_packHdr0_f3 lf c hlf hc22)
    (by rw [hs2r .x14 (by decide), SymState.toState_getReg]; rfl)
    (by rw [hs2r .x15 (by decide), SymState.toState_getReg]; rfl)
    (by rw [hs2r .x16 (by decide), SymState.toState_getReg]
        dsimp only [hlsPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [sg_sh_3, h21, hwd, hdig]; exact bv_sub42 _ hd_le)
    (by rw [hs2r .x17 (by decide), SymState.toState_getReg]; rfl)
  rw [chainIdeal_eq_htChainM] at hrc
  have hrun := SimRun.steps_then (hblkPre.trans hjal) hrc
  refine (SimRun.then_exists_steps hrun (k := 10)
    (Q := fun t m cst =>
      t.pc = base + (if c + 1 < 22 then 0x38#64 else 0xbc#64) ∧
      t.getReg .x21 = BitVec.ofNat 64 (c + 1) ∧
      SgChainsInMem t (m :: midsAcc).reverse ∧
      SkStartsInMem t p0 p1 (c + 1) ∧
      WotsDigsInMem t digs 22 ∧
      RegsPreserved (.x21 :: callerClob) s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x5c800 + 32 * c, 0x5c800 + 32 * c + 24)] s t ∧
      cst.steps ≤ 857 ∧
      cst.cycles ≤ 941 + 42 * ORACLE_QUERY_RISCV_CYCLES)
    (fun s3 m c3 hP3 _ => by
      obtain ⟨c3', ⟨hs3pc, hm0, hm1, hm2, hs3pr, hs3m, hst3, hcyc3, _, _⟩, _, rfl⟩ := hP3
      have hs3pc' : s3.pc = base + 0x94#64 := by rw [hs3pc, hs2_ra]; decide
      have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 c := by
        rw [hs3pr .x21 (by decide), hs2r .x21 (by decide), hs1pr .x21 (by decide), h21]
      -- 2. Store + next (`37..46`, 10 insns)
      have hblkSt := symRun_reloc hlsStSym hlsIndepSt (CodeAt.sub hc.hls 37 10 (by decide)) s3 hs3pc'
        (by dsimp only [Result.obligs, Oblig.all, hlsStSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            rw [sg_sh_5, hs3_21, hch16, hch8, hch0]
            refine ⟨bgsAccessValid8 (by rw [hslot16]; omega) (by rw [hslot16]; omega),
                    bgsAccessValid8 (by rw [hslot8]; omega) (by rw [hslot8]; omega),
                    bgsAccessValid8 (by rw [hslot]; omega) (by rw [hslot]; omega)⟩)
      set s4 := hlsStSym.res.st.toState s3 (hlsStSym.res.pc.eval s3 + ((base + 0x94#64) - 0x1000#64))
      have hs4pr : RegsPreserved [.x5, .x6, .x21] s3 s4 := regsPreserved_of_sym hlsPresSt s3 _
      have hc1 : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 (c + 1) := by
        rw [SymState.toState_getReg]; dsimp only [hlsStSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs3_21, hc1]
      have hs4m : MemEqOutside [(0x5c800 + 32 * c, 0x5c800 + 32 * c + 24)] s3 s4 := by
        apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hlsStSym.res] at hkv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;> (
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs3_21]
          (first | rw [hch16] | rw [hch8] | rw [hch0]); intro heq; subst heq
          rcases ha _ (List.mem_cons_self ..) with h | h <;> (
            dsimp only at h
            (first | rw [hslot16] at h | rw [hslot8] at h | rw [hslot] at h)
            omega))
      have hslotv : NodeAt s4 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c)) m := by
        refine ⟨?_, ?_, ?_⟩
        · rw [SymState.toState_getMem]; dsimp only [hlsStSym.res]
          rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs3_21, hch16]; intro h; have := congrArg BitVec.toNat h; rw [hslot, hslot16] at this; omega),
              sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs3_21, hch8]; intro h; have := congrArg BitVec.toNat h; rw [hslot, hslot8] at this; omega),
              sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs3_21, hch0])]
          exact hm0
        · rw [SymState.toState_getMem]; dsimp only [hlsStSym.res]
          rw [show ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + 8#64 =
                ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + BitVec.ofNat 64 8 from rfl]
          rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs3_21, hch16]; intro h; have := congrArg BitVec.toNat h; rw [hslot8, hslot16] at this; omega),
              sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs3_21, hch8])]
          exact hm1
        · rw [SymState.toState_getMem]; dsimp only [hlsStSym.res]
          rw [show ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + 16#64 =
                ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + BitVec.ofNat 64 16 from rfl]
          rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs3_21, hch16])]
          exact hm2
      have hs3_out : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → s3.getMem a = s.getMem a := fun a ha => by
        rw [hs3m a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact ha), hs2m, hs1m]
      refine ⟨s4, 10, 10, le_rfl, Steps.of_eq hblkSt (by dsimp only [hlsStSym.res]) (by dsimp only [hlsStSym.res]),
        ?_, hs4_21, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [SymState.toState_pc]; dsimp only [hlsStSym.res, E.eval, CmpOp.eval, BinOp.eval]
        simp only [hs3_21, hc1]
        by_cases hlt : c + 1 < 22
        · have hult : (BitVec.ofNat 64 (c + 1)).ult 22#64 = true := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
          simp only [hlt, hult, ↓reduceIte]
          exact bv_reloc_off base 0x94#64 _ 0x38#64 (by decide)
        · have hult : (BitVec.ofNat 64 (c + 1)).ult 22#64 = false := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
          simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base 0x94#64 _ 0xbc#64 (by decide)
      · rw [List.reverse_cons]
        refine sgChains_append_one (fun j hj => ?_) (by rw [List.length_reverse, hlen]; exact hslotv)
        rw [List.length_reverse, hlen] at hj
        obtain ⟨hn0, hn8, hn16⟩ := hch j (by rw [List.length_reverse, hlen]; exact hj)
        have hjn := hls_slot_toNat j (by omega)
        have hjn8 := bv_sgChains_toNat j 8 (by omega) (by omega)
        have hjn16 := bv_sgChains_toNat j 16 (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hs4m _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [hjn]; omega),
            hs3_out _ (by rw [hjn]; omega)]; exact hn0
        · rw [hs4m _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [hjn8]; omega),
            hs3_out _ (by rw [hjn8]; omega)]; exact hn8
        · rw [hs4m _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [hjn16]; omega),
            hs3_out _ (by rw [hjn16]; omega)]; exact hn16
      · intro j hj1 hj2
        have hjn := hls_slot_toNat j hj2
        have hjn8 := bv_sgChains_toNat j 8 hj2 (by omega)
        obtain ⟨h0, h1⟩ := hst j (by omega) hj2
        refine ⟨?_, ?_⟩
        · rw [hs4m _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [hjn]; omega),
            hs3_out _ (by rw [hjn]; omega)]; exact h0
        · rw [hs4m _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [hjn8]; omega),
            hs3_out _ (by rw [hjn8]; omega)]; exact h1
      · refine WotsDigsInMem.of_memEqOutside (ranges := [(0x1000, 0x1060), (0x5c800 + 32 * c, 0x5c800 + 32 * c + 24)])
          (fun a ha => ?_) hdigs (fun c' hc' r hr => ?_)
        · rw [hs4m a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha _ (by simp)),
            hs3_out a (by have := ha (0x1000, 0x1060) (by simp); omega)]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (rw [bv_wotsDigs_toNat c' hc']; omega)
      · intro r hr
        have hrS : r ∉ [Reg.x5, Reg.x6, Reg.x21] := fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with rfl | rfl | rfl <;> simp [callerClob])
        have hrC : r ∉ callerClob := fun h => hr (List.mem_cons_of_mem _ h)
        have hrR : r ∉ runChainClob := fun h => hrC (by
          simp only [runChainClob, callerClob, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h])
        have hr1 : r ≠ .x1 := fun h => hrC (h ▸ by simp [callerClob])
        rw [hs4pr r hrS, hs3pr r hrR, hs2r r hr1, hs1pr r hrC]
      · intro a ha
        rw [hs4m a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
          hs3_out a (by have := ha (0x1000, 0x1060) (by simp); omega)]
      · dsimp only [ExecCost.add, hlsPreSym.res, hlsStSym.res]; omega
      · dsimp only [ExecCost.add, hlsPreSym.res, hlsStSym.res]
        have : (21 + ORACLE_QUERY_RISCV_CYCLES) * (42 - wotsNat digs c) ≤ (21 + ORACLE_QUERY_RISCV_CYCLES) * 42 :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (21 + ORACLE_QUERY_RISCV_CYCLES) * 42 = 882 + 42 * ORACLE_QUERY_RISCV_CYCLES := by ring
        omega)).conseq (by dsimp only [hlsPreSym.res]; omega) (fun t m cst hQ _ => hQ)

/-! ### Chain Loop Induction -/

private theorem hls_loop_spec {image : Image} (hc : HtLeafSkipCode image)
    (lf : Nat) (p0 p1 : BitVec 256) (digs : WotsDigits)
    (hlf : lf < 512) (hdigB : ∀ c < 22, wotsNat digs c ≤ 42) :
    ∀ (rem : Nat) (midsAcc : List Node) (s : MachineState),
      rem + 1 ≤ 22 →
      midsAcc.length = 22 - (rem + 1) →
      s.pc = SG_PC_ht_leaf_skip + 0x38#64 →
      WotsDigsInMem s digs 22 →
      SgChainsInMem s midsAcc.reverse →
      SkStartsInMem s p0 p1 (22 - (rem + 1)) →
      s.getReg .x8 = BitVec.ofNat 64 lf →
      s.getReg .x21 = BitVec.ofNat 64 (22 - (rem + 1)) →
      SimRun image s
        (htLeafSkipChainsM 3 0 lf (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
          (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) digs (rem + 1) (22 - (rem + 1)) midsAcc)
        ((rem + 1) * 857)
        (fun t res c =>
          t.pc = SG_PC_ht_leaf_skip + 0xbc#64 ∧
          res.length = 22 ∧
          SgChainsInMem t res ∧
          RegsPreserved (.x21 :: callerClob) s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x5c800, 0x5cac0)] s t ∧
          c.steps ≤ (rem + 1) * 857 ∧
          c.cycles ≤ (rem + 1) * (941 + 42 * ORACLE_QUERY_RISCV_CYCLES)) := by
  intro rem
  induction rem with
  | zero =>
    intro midsAcc s _ hlen hpc hdigs hch hst h8 h21
    have hstep := hls_iter_spec hc lf p0 p1 digs 21 midsAcc hlf hdigB (by decide) (by simpa using hlen) s hpc hdigs hch
      (by simpa using hst) h8 (by simpa using h21)
    have hEq : htLeafSkipChainsM 3 0 lf (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
        (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) digs (0 + 1) (22 - (0 + 1)) midsAcc =
        (htChainM 3 0 lf 21 0 (42 - wotsNat digs 21) (seedNode (pisStartOf p0 p1 21)) >>= fun m =>
          pure (m :: midsAcc).reverse) := by
      simp only [htLeafSkipChainsM, show htW 3 - 1 = 42 from rfl, pisStartOf_eq]
    rw [hEq]
    have hbind := hstep.bind (ideal₂ := fun m => pure (m :: midsAcc).reverse) (m₂ := 0)
      (P₂ := fun u m _ t res c0 => t = u ∧ res = (m :: midsAcc).reverse ∧ c0 = ExecCost.zero)
      (fun u m _ _ _ => SimRun.of_steps_val _ (Steps.refl u))
    refine hbind.conseq (by omega) ?_
    rintro t res c ⟨u, m, c1, c2, ⟨hupc, _, hch', _, _, hreg, hmem, hst1, hcyc1⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    refine ⟨by simpa using hupc, by simp [hlen], hch', hreg, ?_, by dsimp only [ExecCost.add, ExecCost.zero]; omega,
      by dsimp only [ExecCost.add, ExecCost.zero]; omega⟩
    intro a ha; exact hmem a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ha (0x1000, 0x1060) (by simp)
      · have := ha (0x5c800, 0x5cac0) (by simp); omega)
  | succ rem' ih =>
    intro midsAcc s hrem hlen hpc hdigs hch hst h8 h21
    have hc_lt : 22 - (rem' + 1 + 1) < 22 := by omega
    have hc_next : 22 - (rem' + 1 + 1) + 1 = 22 - (rem' + 1) := by omega
    have hstep := hls_iter_spec hc lf p0 p1 digs (22 - (rem' + 1 + 1)) midsAcc hlf hdigB hc_lt hlen s hpc hdigs hch
      hst h8 h21
    have hEq : htLeafSkipChainsM 3 0 lf (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
        (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) digs (rem' + 1 + 1) (22 - (rem' + 1 + 1)) midsAcc =
        (htChainM 3 0 lf (22 - (rem' + 1 + 1)) 0 (42 - wotsNat digs (22 - (rem' + 1 + 1)))
            (seedNode (pisStartOf p0 p1 (22 - (rem' + 1 + 1)))) >>= fun m =>
          htLeafSkipChainsM 3 0 lf (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
            (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) digs (rem' + 1) (22 - (rem' + 1 + 1) + 1) (m :: midsAcc)) := by
      simp only [htLeafSkipChainsM, show htW 3 - 1 = 42 from rfl, pisStartOf_eq]
    rw [hEq]
    have hbind := hstep.bind
      (ideal₂ := fun m => htLeafSkipChainsM 3 0 lf (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
            (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) digs (rem' + 1) (22 - (rem' + 1 + 1) + 1) (m :: midsAcc))
      (m₂ := (rem' + 1) * 857)
      (P₂ := fun u _ _ t res c2 =>
        t.pc = SG_PC_ht_leaf_skip + 0xbc#64 ∧
        res.length = 22 ∧
        SgChainsInMem t res ∧
        RegsPreserved (.x21 :: callerClob) u t ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c800, 0x5cac0)] u t ∧
        c2.steps ≤ (rem' + 1) * 857 ∧
        c2.cycles ≤ (rem' + 1) * (941 + 42 * ORACLE_QUERY_RISCV_CYCLES))
      (fun u m c1 hP1 _ => by
        obtain ⟨hupc, hu21, huch, hust, hudigs, hureg, humem, _, _⟩ := hP1
        rw [if_pos (by omega)] at hupc
        rw [hc_next] at hu21 hust ⊢
        have hrec := ih (m :: midsAcc) u (by omega) (by simp [hlen]; omega) hupc hudigs huch hust
          (by rw [hureg .x8 (by decide), h8]) hu21
        exact hrec.conseq le_rfl (fun t res c2 hQ _ => hQ))
    refine hbind.conseq (by simp only [Nat.add_mul, Nat.one_mul]; omega) ?_
    rintro t res c ⟨u, m, c1, c2, ⟨_, _, _, _, _, hreg1, hmem1, hst1, hcyc1⟩, _,
      ⟨htpc, hlen2, hch2, hreg2, hmem2, hst2, hcyc2⟩, _, rfl⟩ _
    refine ⟨htpc, hlen2, hch2, fun reg hr => (hreg2 reg hr).trans (hreg1 reg hr), ?_, ?_, ?_⟩
    · intro a ha
      rw [hmem2 a ha, hmem1 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha (0x1000, 0x1060) (by simp)
        · have := ha (0x5c800, 0x5cac0) (by simp); omega)]
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hst2 ⊢; omega
    · dsimp only [ExecCost.add]
      generalize 941 + 42 * ORACLE_QUERY_RISCV_CYCLES = X at hcyc1 hcyc2 ⊢
      simp only [Nat.add_mul, Nat.one_mul] at hcyc2 ⊢; omega

/-! ### Full `ht_leaf_skip` Specification -/

private theorem htLeafSkipM_eq (skSeed : BitVec 128) (lf : Nat) (digs : WotsDigits) :
    htLeafSkipM skSeed 3 0 lf digs =
      (pisPrfPairM skSeed 3 0 lf >>= fun pp =>
        htLeafSkipChainsM 3 0 lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (21 + 1) (22 - (21 + 1)) []) := by
  simp only [htLeafSkipM, htLeafSkipPairsM, pisPrfPairM, bind_assoc, pure_bind]; rfl

theorem htLeafSkip_spec {image : Image} (hc : HtLeafSkipCode image)
    (skSeed : BitVec 128) (lf : Nat) (digs : WotsDigits)
    (hlf : lf < 512) (hdigB : ∀ c < 22, wotsNat digs c ≤ 42)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0200 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_leaf_skip)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf)
    (hsk : SkSeedInMem s skSeed)
    (hdigs : WotsDigsInMem s digs 22) :
    SimRun image s (htLeafSkipM skSeed 3 0 lf digs) 24800
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        res.length = 22 ∧
        SgChainsInMem t res ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (hlsRange sp) s t ∧
        c.steps ≤ 24800 ∧
        c.cycles ≤ 26700 + 926 * ORACLE_QUERY_RISCV_CYCLES) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_ht_leaf_skip
  set sp' := sp + 0xffffffffffffffc0#64
  have hsp'_n : sp'.toNat = sp.toNat - 64 := by
    have h := hls_sp64_off sp hspLo hspHi 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hsp'_off : ∀ off : Nat, off ≤ 56 → (sp' + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hls_sp64_off sp hspLo hspHi off ho
  have hsp'_back : sp' + 64#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp'_n, show (64#64 : Word).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hne := sg_bv_add_ne sp'
  have hsp64 : sp + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (sp.toNat - 64) :=
    bv_add_neg_const sp _ 64 hspHi (by omega) (by decide)
  have hsp56 : sp + 0xffffffffffffffc8#64 = BitVec.ofNat 64 (sp.toNat - 56) :=
    bv_add_neg_const sp _ 56 hspHi (by omega) (by decide)
  have hsp16 : sp + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (sp.toNat - 16) :=
    bv_add_neg_const sp _ 16 hspHi (by omega) (by decide)
  have hA8 : sp' + 8#64 = BitVec.ofNat 64 (sp.toNat - 56) := by
    apply BitVec.eq_of_toNat_eq; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp'_off 8 (by omega),
      bv_ofNat_toNat_of_lt (by omega)]; omega
  have hA48 : sp' + 48#64 = BitVec.ofNat 64 (sp.toNat - 16) := by
    apply BitVec.eq_of_toNat_eq; rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, hsp'_off 48 (by omega),
      bv_ofNat_toNat_of_lt (by omega)]; omega
  have hvalid : ∀ k : Nat, 8 ≤ k → k ≤ 64 → k % 8 = 0 → accessValid (BitVec.ofNat 64 (sp.toNat - k)) 8 = true :=
    fun k h1 h2 h3 => bgsAccessValid8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  -- 1. Prologue (`0..11`, 12 insns)
  have hblkPro := symRun_reloc hlsProSym hlsIndepPro (CodeAt.sub hc.hls 0 12 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero base).symm)
    (by dsimp only [Result.obligs, Oblig.all, hlsProSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hsp, hsp16, hsp56, hsp64]
        exact ⟨hvalid 16 (by omega) (by omega) (by omega), hvalid 56 (by omega) (by omega) (by omega),
          hvalid 64 (by omega) (by omega) (by omega)⟩)
  set s1 := hlsProSym.res.st.toState s (hlsProSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 0)) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x30#64 := by
    rw [SymState.toState_pc]; dsimp only [hlsProSym.res, E.eval]
    exact bv_reloc_off base _ 0x1030#64 0x30#64 (by decide)
  have hs1pr : RegsPreserved [.x2, .x8, .x10, .x11, .x12, .x13, .x14, .x15] s s1 := regsPreserved_of_sym hlsPresPro s _
  have hs1_2 : s1.getReg .x2 = sp' := by
    rw [SymState.toState_getReg]; dsimp only [hlsProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 lf := by
    rw [SymState.toState_getReg]; dsimp only [hlsProSym.res, RegFile.get, E.eval]; exact ha0
  have hs1m : MemEqOutside [(sp.toNat - 64, sp.toNat)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hlsProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    have h0 := ha (sp.toNat - 64, sp.toNat) (by simp)
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp]
      first | rw [hsp16] | rw [hsp56] | rw [hsp64]
      intro heq; subst heq; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega)
  have hfr : s1.getMem (BitVec.ofNat 64 (sp.toNat - 64)) = s.getReg .x1 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 56)) = s.getReg .x8 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x21 := by
    have hn : ∀ a b : Nat, a ≤ 64 → b ≤ 64 → a ≠ b → BitVec.ofNat 64 (sp.toNat - a) ≠ BitVec.ofNat 64 (sp.toNat - b) :=
      fun a b ha hb hab => bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hlsProSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp16]; exact hn 64 16 (by omega) (by omega) (by omega)),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp56]; exact hn 64 56 (by omega) (by omega) (by omega)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp64])]; rfl
    · rw [SymState.toState_getMem]; dsimp only [hlsProSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp16]; exact hn 56 16 (by omega) (by omega) (by omega)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp56])]; rfl
    · rw [SymState.toState_getMem]; dsimp only [hlsProSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp16])]; rfl
  -- 2. `jal pis_starts` (`12`) + `pis_starts`
  have hjal := sg_jal hc.hls 12 0xbadfe0ef#32 0x1febac#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1febac#21)
  have hs2pc : s2.pc = SG_PC_pis_starts := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_ra : s2.getReg .x1 = base + 0x34#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2r : ∀ r, r ≠ .x1 → s2.getReg r = s1.getReg r := fun r hr => by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs2m : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs2_sk : SkSeedInMem s2 skSeed := by
    refine ⟨by rw [hs2m]; exact (hs1m _ (fun r hr => by simp at hr; subst hr; left; simp; omega)).trans hsk.1,
      by rw [hs2m]; exact (hs1m _ (fun r hr => by simp at hr; subst hr; left; simp; omega)).trans hsk.2⟩
  have hps := pisStarts_spec hc.ps s2 hs2pc skSeed 3 0 lf 22 0x5c800 5 (by decide) (by omega)
    (by decide) le_rfl (Or.inr rfl) (by decide) (by decide) (by decide) hs2_sk
    (by rw [hs2r .x10 (by decide), SymState.toState_getReg]; rfl)
    (by rw [hs2r .x11 (by decide), SymState.toState_getReg]; rfl)
    (by rw [hs2r .x12 (by decide), SymState.toState_getReg]; dsimp only [hlsProSym.res, RegFile.get, E.eval]; exact ha0)
    (by rw [hs2r .x13 (by decide), SymState.toState_getReg]; rfl)
    (by rw [hs2r .x14 (by decide), SymState.toState_getReg]; rfl)
    (by rw [hs2r .x15 (by decide), SymState.toState_getReg]; rfl)
  have hrunPs := SimRun.steps_then (hblkPro.trans hjal) hps
  rw [htLeafSkipM_eq]
  have hbind := hrunPs.bind
    (ideal₂ := fun pp => htLeafSkipChainsM 3 0 lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (21 + 1) (22 - (21 + 1)) [])
    (m₂ := 1 + 22 * 857 + 5)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      res.length = 22 ∧
      SgChainsInMem t res ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (hlsRange sp) s t ∧
      c2.steps ≤ 1 + 22 * 857 + 5 ∧
      c2.cycles ≤ 6 + 22 * (941 + 42 * ORACLE_QUERY_RISCV_CYCLES))
    (fun u pp c1 hP1 _ => by
      obtain ⟨c1', ⟨hupc, hust, hureg, humem, _, _, _, _⟩, _, rfl⟩ := hP1
      have hupc' : u.pc = base + 0x34#64 := by rw [hupc, hs2_ra]; decide
      have hur : ∀ r, r ∉ pisStartsClob → r ≠ .x1 → u.getReg r = s1.getReg r := fun r h1 h2 => by
        rw [hureg r h1, hs2r r h2]
      have hu_out : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) →
          (a.toNat < 0x5c800 ∨ 0x5cac0 ≤ a.toNat) → u.getMem a = s1.getMem a := fun a h1 h2 => by
        rw [humem a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact h1
          · simp only; omega), hs2m]
      -- `li s5, 0` (`13`)
      have hblkS5 := symRun_reloc hlsS5Sym hlsIndepS5 (CodeAt.sub hc.hls 13 1 (by decide)) u hupc'
        (by dsimp only [Result.obligs, hlsS5Sym.res, Oblig.all])
      set v := hlsS5Sym.res.st.toState u (hlsS5Sym.res.pc.eval u + ((base + 0x34#64) - 0x1000#64))
      have hvpc : v.pc = base + 0x38#64 := by
        rw [SymState.toState_pc]; dsimp only [hlsS5Sym.res, E.eval]
        exact bv_reloc_off base 0x34#64 0x1004#64 0x38#64 (by decide)
      have hvpr : RegsPreserved [.x21] u v := regsPreserved_of_sym hlsPresS5 u _
      have hvm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil hlsMemS5 u _
      have hv21 : v.getReg .x21 = BitVec.ofNat 64 (22 - (21 + 1)) := by
        rw [SymState.toState_getReg]; rfl
      have hloop := hls_loop_spec hc lf pp.1 pp.2 digs hlf hdigB 21 [] v le_rfl rfl hvpc
        (WotsDigsInMem.of_memEqOutside (ranges := [(0x1000, 0x1060), (0x5c800, 0x5cac0), (sp.toNat - 64, sp.toNat)])
          (fun a ha => by
            rw [hvm, hu_out a (by have := ha (0x1000, 0x1060) (by simp); omega)
                (by have := ha (0x5c800, 0x5cac0) (by simp); omega)]
            exact hs1m a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha _ (by simp)))
          hdigs
          (fun c hc' r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> (rw [bv_wotsDigs_toNat c hc']; omega)))
        (fun j hj => by simp at hj)
        (fun j _ hj2 => by
          obtain ⟨h0, h1⟩ := hust j hj2
          have hjn : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) = BitVec.ofNat 64 (0x5c800 + j * 2 ^ 5) := by
            rw [show ADDR_SG_CHAINS = BitVec.ofNat 64 0x5c800 from rfl, bv_ofNat_add]
            exact congrArg (BitVec.ofNat 64) (by ring)
          have hjn8 : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) + 8#64 = BitVec.ofNat 64 (0x5c800 + j * 2 ^ 5 + 8) := by
            rw [hjn, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
          refine ⟨?_, ?_⟩
          · rw [hvm, hjn]; exact h0
          · rw [hvm, hjn, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact h1)
        (by rw [hvpr .x8 (by decide), hur .x8 (by decide) (by decide), hs1_8])
        hv21
      have hrunL := SimRun.steps_then hblkS5 hloop
      refine (SimRun.then_exists_steps hrunL (k := 5)
        (Q := fun t res c2 =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          res.length = 22 ∧
          SgChainsInMem t res ∧
          RegsPreserved callerClob s t ∧
          MemEqOutside (hlsRange sp) s t ∧
          c2.steps ≤ 1 + 22 * 857 + 5 ∧
          c2.cycles ≤ 6 + 22 * (941 + 42 * ORACLE_QUERY_RISCV_CYCLES))
        (fun w res c3 hP3 _ => by
          obtain ⟨c3', ⟨hwpc, hres, hwch, hwreg, hwmem, hst3, hcyc3⟩, _, rfl⟩ := hP3
          have hw_sp : w.getReg .x2 = sp' := by
            rw [hwreg .x2 (by decide), hvpr .x2 (by decide), hur .x2 (by decide) (by decide), hs1_2]
          have hw_out : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) →
              (a.toNat < 0x5c800 ∨ 0x5cac0 ≤ a.toNat) → w.getMem a = s1.getMem a := fun a h1 h2 => by
            rw [hwmem a (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact h1
              · simp only; omega), hvm, hu_out a h1 h2]
          have hfrw : ∀ k : Nat, 8 ≤ k → k ≤ 64 →
              w.getMem (BitVec.ofNat 64 (sp.toNat - k)) = s1.getMem (BitVec.ofNat 64 (sp.toNat - k)) :=
            fun k h1 h2 => hw_out _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          have hA0 : sp' = BitVec.ofNat 64 (sp.toNat - 64) := hsp64
          have hblkEp := symRun_reloc hlsEpSym hlsIndepEp (CodeAt.sub hc.hls 47 4 (by decide)) w hwpc
            (by dsimp only [Result.obligs, Oblig.all, hlsEpSym.res, Oblig.holds, Addr.eval, E.eval]
                rw [hw_sp]
                simp only [hA48, hA8, BitVec.add_zero]
                rw [hA0]
                exact ⟨hvalid 16 (by omega) (by omega) (by omega), hvalid 56 (by omega) (by omega) (by omega),
                  hvalid 64 (by omega) (by omega) (by omega)⟩)
          set w1 := hlsEpSym.res.st.toState w (hlsEpSym.res.pc.eval w + ((base + 0xbc#64) - 0x1000#64))
          have hw1pc : w1.pc = base + 0xcc#64 := by
            rw [SymState.toState_pc]; dsimp only [hlsEpSym.res, E.eval]
            exact bv_reloc_off base 0xbc#64 0x1010#64 0xcc#64 (by decide)
          have hret := Steps.of_ret hc.hls 51 rfl w1 (by rw [hw1pc])
          have hw1pr : RegsPreserved [.x1, .x2, .x8, .x21] w w1 := regsPreserved_of_sym hlsPresEp w _
          have hw1m : ∀ a, w1.getMem a = w.getMem a := SymState.memEq_of_nil hlsMemEp w _
          refine ⟨w1.setPC (w1.getReg .x1 &&& ~~~1#64), 5, 5, le_rfl,
            Steps.of_eq (hblkEp.trans hret) (by dsimp only [hlsEpSym.res]) (by dsimp only [hlsEpSym.res]),
            ?_, hres, ?_, ?_, ?_, ?_, ?_⟩
          · change w1.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
            exact congrArg (· &&& ~~~1#64) (by
              rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval]
              rw [hw_sp, hA0]; exact (hfrw 64 (by omega) (by omega)).trans hfr.1)
          · intro j hj; have hnd := hwch j hj
            exact ⟨(MachineState.getMem_setPC ..).trans ((hw1m _).trans hnd.1),
              (MachineState.getMem_setPC ..).trans ((hw1m _).trans hnd.2.1),
              (MachineState.getMem_setPC ..).trans ((hw1m _).trans hnd.2.2)⟩
          · intro r hr; rw [MachineState.getReg_setPC]
            by_cases hsaved : r ∈ ([.x2, .x8, .x21] : List Reg)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsaved
              rcases hsaved with rfl | rfl | rfl
              · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, BinOp.eval]
                rw [hw_sp, hsp'_back, hsp]
              · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                rw [hw_sp, hA8]; exact (hfrw 56 (by omega) (by omega)).trans hfr.2.1
              · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                rw [hw_sp, hA48]; exact (hfrw 16 (by omega) (by omega)).trans hfr.2.2
            · have h1 : r ∉ [.x1, .x2, .x8, .x21] := by revert hr hsaved; cases r <;> decide
              have h2 : r ∉ (.x21 :: callerClob) := by revert hr hsaved; cases r <;> decide
              have h3 : r ∉ [Reg.x21] := by revert hr hsaved; cases r <;> decide
              have h4 : r ∉ pisStartsClob := by revert hr hsaved; cases r <;> decide
              have h5 : r ≠ .x1 := by revert hr hsaved; cases r <;> decide
              have h6 : r ∉ [Reg.x2, Reg.x8, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15] := by
                revert hr hsaved; cases r <;> decide
              rw [hw1pr r h1, hwreg r h2, hvpr r h3, hur r h4 h5, hs1pr r h6]
          · intro a ha; rw [MachineState.getMem_setPC, hw1m]
            have ha1 := ha (0x1000, 0x1060) (by simp [hlsRange])
            have ha2 := ha (0x5c800, 0x5cac0) (by simp [hlsRange])
            have ha3 := ha (sp.toNat - 64, sp.toNat) (by simp [hlsRange])
            rw [hw_out a ha1 ha2]
            exact hs1m a (fun r hr => by simp at hr; subst hr; exact ha3)
          · dsimp only [ExecCost.add, hlsS5Sym.res]; omega
          · dsimp only [ExecCost.add, hlsS5Sym.res]; omega)).conseq (by dsimp only [hlsS5Sym.res]; omega)
            (fun t res c hQ _ => hQ))
  refine hbind.conseq (by dsimp only [hlsProSym.res, PIS_STEPS]; omega) ?_
  rintro t res c ⟨u, pp, c1, c2, ⟨c1', ⟨_, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
    ⟨htpc, hres, hch, hreg, hmem, hst2, hcyc2⟩, _, rfl⟩ _
  refine ⟨htpc, hres, hch, hreg, hmem, ?_, ?_⟩
  · dsimp only [ExecCost.add, hlsProSym.res]; unfold PIS_STEPS at hst1; omega
  · dsimp only [ExecCost.add, hlsProSym.res]; unfold PIS_CYCLES at hcyc1; omega

end ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
