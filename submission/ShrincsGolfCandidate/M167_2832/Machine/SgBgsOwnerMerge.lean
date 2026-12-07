import ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerEdge

/-!
# `M167_2832` BGS Owner Pair-Merge Loop (`SgBgsOwnerMerge.lean`)

Proves the BGS node-merge loop `bbo_p_loop` (`229..262`, matching `Scheme.bgsNodeMergeListM`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerMerge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerEdge

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem bv_edge_add32 (x : Word) : x + 377888#64 = ADDR_BGS_EDGE + x + 32#64 := by
  rw [show (377888#64 : Word) = ADDR_BGS_EDGE + 32#64 from rfl]; abel
theorem bv_edge_add40 (x : Word) : x + 377896#64 = ADDR_BGS_EDGE + x + 40#64 := by
  rw [show (377896#64 : Word) = ADDR_BGS_EDGE + 40#64 from rfl]; abel
theorem bv_edge_add48 (x : Word) : x + 377904#64 = ADDR_BGS_EDGE + x + 48#64 := by
  rw [show (377904#64 : Word) = ADDR_BGS_EDGE + 48#64 from rfl]; abel

theorem packHdr0_bgsNode (ri p d : Nat) (hri : ri < 12) (hp : p < 16) (hd : d < 4) :
    (((0x500#64 : Word) ||| (BitVec.ofNat 64 ri <<< 12)) ||| (BitVec.ofNat 64 p <<< 16)) |||
      (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_NODE ri p d 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_NODE ri p d 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  simpa [KIND_BGS_NODE, show ((0#64 ||| (5#64 <<< 8)) : Word) = 0x500#64 from rfl] using h

private theorem nat_or_zero_fin :
    ∀ (ri : Fin 12) (d : Fin 4), (ri.val ||| d.val = 0) → ri.val = 0 ∧ d.val = 0 := by decide

private def bboP0Blk    : List (BitVec 32) := (CODE_bgs_build_owner.drop 216).take 16
private def bboPDispBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 233).take 2
private def bboPJmpBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 236).take 1
private def bboPC1Blk   : List (BitVec 32) := (CODE_bgs_build_owner.drop 237).take 1
private def bboPStBlk   : List (BitVec 32) := (CODE_bgs_build_owner.drop 239).take 8

shrincs_block bboP0Sym    := symRun {} bboP0Blk    0x1000#64 24
shrincs_block bboPDispSym := symRun {} bboPDispBlk 0x1000#64 6
shrincs_block bboPJmpSym  := symRun {} bboPJmpBlk  0x1000#64 4
shrincs_block bboPC1Sym   := symRun {} bboPC1Blk   0x1000#64 4
shrincs_block bboPStSym   := symRun {} bboPStBlk   0x1000#64 14

private theorem bboIndepP0    : allPcIndep bboP0Blk    = true := rfl
private theorem bboIndepPDisp : allPcIndep bboPDispBlk = true := rfl
private theorem bboIndepPJmp  : allPcIndep bboPJmpBlk  = true := rfl
private theorem bboIndepPC1   : allPcIndep bboPC1Blk   = true := rfl
private theorem bboIndepPSt   : allPcIndep bboPStBlk   = true := rfl

private theorem bboPresP0    : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] bboP0Sym.res.st.regs = true := rfl
private theorem bboPresPDisp : regFilePreserved [.x5] bboPDispSym.res.st.regs = true := rfl
private theorem bboPresPJmp  : regFilePreserved [] bboPJmpSym.res.st.regs = true := rfl
private theorem bboPresPC1   : regFilePreserved [.x13] bboPC1Sym.res.st.regs = true := rfl
private theorem bboPresPSt   : regFilePreserved [.x5, .x6, .x27] bboPStSym.res.st.regs = true := rfl

private theorem bboMemP0    : bboP0Sym.res.st.mem    = [] := rfl
private theorem bboMemPDisp : bboPDispSym.res.st.mem = [] := rfl
private theorem bboMemPJmp  : bboPJmpSym.res.st.mem  = [] := rfl
private theorem bboMemPC1   : bboPC1Sym.res.st.mem   = [] := rfl

private theorem bbo_p_one {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner d p nextN : Nat) (l r : Node)
    (hri : ri < 12) (hd : d < 4) (hp : p < nextN) (hnextN : nextN ≤ 8)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x360#64)
    (hl : NodeAt s (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * (2 * p))) l)
    (hr : NodeAt s (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * (2 * p + 1))) r)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 nextN)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 p) :
    SimRun image s
      (do let mh ← hQuery (wireBgsNode pos ri owner d p l r)
          pure (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh))
      75
      (fun t nd c =>
        t.pc = SG_PC_bgs_build_owner + (if p + 1 < nextN then 0x360#64 else 0x3dc#64) ∧
        t.getReg .x27 = BitVec.ofNat 64 (p + 1) ∧
        RegsPreserved bboJClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s t ∧
        NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p)) nd ∧
        c.steps ≤ 75 ∧
        c.cycles ≤ 75 + ORACLE_QUERY_RISCV_CYCLES) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_build_owner
  have hp64 : BitVec.ofNat 64 p <<< 6 = BitVec.ofNat 64 (64 * p) := bv_shift6_eq p (by omega)
  have hp32 : BitVec.ofNat 64 p <<< 5 = BitVec.ofNat 64 (32 * p) := bv_shift5_eq p (by omega)
  have he_l : ADDR_BGS_EDGE + BitVec.ofNat 64 (64 * p) = ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * (2 * p)) := by
    congr 1; apply congrArg (BitVec.ofNat 64); omega
  have he_r : ADDR_BGS_EDGE + BitVec.ofNat 64 (64 * p) + 32#64 = ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * (2 * p + 1)) := by
    rw [BitVec.add_assoc]; congr 1; rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    apply congrArg (BitVec.ofNat 64); omega
  have he_r8 : ADDR_BGS_EDGE + BitVec.ofNat 64 (64 * p) + 40#64 = ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * (2 * p + 1)) + 8#64 := by
    rw [show (40#64 : Word) = 32#64 + 8#64 from rfl, ← BitVec.add_assoc, he_r]
  have he_r16 : ADDR_BGS_EDGE + BitVec.ofNat 64 (64 * p) + 48#64 = ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * (2 * p + 1)) + 16#64 := by
    rw [show (48#64 : Word) = 32#64 + 16#64 from rfl, ← BitVec.add_assoc, he_r]
  have he0 : (ADDR_BGS_EDGE + BitVec.ofNat 64 (64 * p)).toNat = 0x5c400 + 64 * p := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_EDGE]; omega
  have he_off : ∀ off : Nat, off ≤ 48 → (ADDR_BGS_EDGE + BitVec.ofNat 64 (64 * p) + BitVec.ofNat 64 off).toNat = 0x5c400 + 64 * p + off :=
    fun off hoff => by rw [BitVec.toNat_add, he0, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hblk0 := symRun_reloc bboP0Sym bboIndepP0 (CodeAt.sub hc.bbo 216 16 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, bboP0Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_6, h27, hp64, bv_edge_add0, bv_edge_add8, bv_edge_add16, bv_edge_add32, bv_edge_add40, bv_edge_add48]
        exact ⟨bgsAccessValid8 (by rw [he_off 48 (by omega)]; omega) (by rw [he_off 48 (by omega)]; omega),
               bgsAccessValid8 (by rw [he_off 40 (by omega)]; omega) (by rw [he_off 40 (by omega)]; omega),
               bgsAccessValid8 (by rw [he_off 32 (by omega)]; omega) (by rw [he_off 32 (by omega)]; omega),
               bgsAccessValid8 (by rw [he_off 16 (by omega)]; omega) (by rw [he_off 16 (by omega)]; omega),
               bgsAccessValid8 (by rw [he_off 8 (by omega)]; omega) (by rw [he_off 8 (by omega)]; omega),
               bgsAccessValid8 (by rw [he0]; omega) (by rw [he0]; omega)⟩)
  set s1 := bboP0Sym.res.st.toState s (bboP0Sym.res.pc.eval s + ((base + 0x360#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x3a0#64 := by
    rw [SymState.toState_pc]; dsimp only [bboP0Sym.res, E.eval]
    exact bv_reloc_off base 0x360#64 0x1040#64 0x3a0#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s1 :=
    regsPreserved_of_sym bboPresP0 s _
  have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bboMemP0 s _
  have hcallM := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 232 0xe81fe0ef#32 rfl s1 hs1pc]; rfl :
    fetch image s1 = some (.base (.JAL .x1 0x1fee80#21)))
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1fee80#21)
  have hs2pc : s2.pc = SG_PC_hash_merge_m := by change s1.pc + signExtend21 0x1fee80#21 = _; rw [hs1pc]; decide
  have hs2_ra : s2.getReg .x1 = base + 0x3a4#64 := by change s1.pc + 4#64 = _; rw [hs1pc]; decide
  have hs2_r : ∀ r : Reg, r ≠ .x1 → s2.getReg r = s1.getReg r := fun r hr => by
    change ((s1.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hhm := hashMergeM_spec hc.hmm s2 hs2pc KIND_BGS_NODE ri (bgsWord1 pos 0 owner) p d l r
    ((hs2_r .x10 (by decide)).trans (by
      rw [SymState.toState_getReg]; dsimp only [bboP0Sym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sh_12, sh_16, sh_28, h8, h27, h24, BitVec.or_comm (BitVec.ofNat 64 ri <<< 12) (1280#64 : Word)]; exact packHdr0_bgsNode ri p d hri (by omega) hd))
    ((hs2_r .x11 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboP0Sym.res, RegFile.get, E.eval]; exact h20))
    ((hs2_r .x12 (by decide)).trans (by
      rw [SymState.toState_getReg]; dsimp only [bboP0Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [sh_6, h27, hp64, bv_edge_add0, he_l]; exact hl.1))
    ((hs2_r .x13 (by decide)).trans (by
      rw [SymState.toState_getReg]; dsimp only [bboP0Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [sh_6, h27, hp64, bv_edge_add8, he_l]; exact hl.2.1))
    ((hs2_r .x14 (by decide)).trans (by
      rw [SymState.toState_getReg]; dsimp only [bboP0Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [sh_6, h27, hp64, bv_edge_add16, he_l]; exact hl.2.2))
    ((hs2_r .x15 (by decide)).trans (by
      rw [SymState.toState_getReg]; dsimp only [bboP0Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [sh_6, h27, hp64, bv_edge_add32, he_r]; exact hr.1))
    ((hs2_r .x16 (by decide)).trans (by
      rw [SymState.toState_getReg]; dsimp only [bboP0Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [sh_6, h27, hp64, bv_edge_add40, he_r8]; exact hr.2.1))
    ((hs2_r .x17 (by decide)).trans (by
      rw [SymState.toState_getReg]; dsimp only [bboP0Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [sh_6, h27, hp64, bv_edge_add48, he_r16]; exact hr.2.2))
  have hhm_q : wireCircuit 1 le_rfl KIND_BGS_NODE ri (bgsWord1 pos 0 owner) p d 0 [l, r] =
      wireBgsNode pos ri owner d p l r := rfl
  rw [hhm_q] at hhm
  have hrun := (SimRun.steps_then (hblk0.trans hcallM) hhm).map
    (fun mh => if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh)
  have hfin := hrun.then_steps_var (M := 26)
    (Q := fun t nd c =>
      t.pc = base + (if p + 1 < nextN then 0x360#64 else 0x3dc#64) ∧
      t.getReg .x27 = BitVec.ofNat 64 (p + 1) ∧
      RegsPreserved bboJClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s t ∧
      NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p)) nd ∧
      c.steps ≤ 75 ∧
      c.cycles ≤ 75 + ORACLE_QUERY_RISCV_CYCLES)
    (fun s3 nd c3 hP3 _ => by
      obtain ⟨mh, ⟨c3', ⟨hs3pc', hm0, hm8, hm16, _, hs3pr2, hs3m2, hst3, hcyc3, _, _⟩, _, rfl⟩, rfl⟩ := hP3
      have hs3pc : s3.pc = base + 0x3a4#64 := by rw [hs3pc', hs2_ra]; decide
      have hs3pr : RegsPreserved callerClob s s3 :=
        (hs1pr.sgWeaken (by decide)).sgComp (fun r hr =>
          (hs3pr2 r (by intro hm; exact hr (by simp [hashMergeMClob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
            (hs2_r r (fun h => hr (by subst h; decide))))
      have hs3_8  : s3.getReg .x8  = BitVec.ofNat 64 ri    := (hs3pr .x8  (by decide)).trans h8
      have hs3_22 : s3.getReg .x22 = BitVec.ofNat 64 nextN := (hs3pr .x22 (by decide)).trans h22
      have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 d     := (hs3pr .x24 (by decide)).trans h24
      have hs3_27 : s3.getReg .x27 = BitVec.ofNat 64 p     := (hs3pr .x27 (by decide)).trans h27
      have hblkD := symRun_reloc bboPDispSym bboIndepPDisp (CodeAt.sub hc.bbo 233 2 (by decide)) s3 hs3pc (by trivial)
      set s4 := bboPDispSym.res.st.toState s3 (bboPDispSym.res.pc.eval s3 + ((base + 0x3a4#64) - 0x1000#64))
      have hs4pr3 : RegsPreserved [.x5] s3 s4 := regsPreserved_of_sym bboPresPDisp s3 _
      have hs4m3 : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty bboMemPDisp s3 _
      have h_or0 : (BitVec.ofNat 64 ri ||| BitVec.ofNat 64 d = 0#64) ↔ (ri = 0 ∧ d = 0) := by
        constructor
        · intro h
          have h1 : (BitVec.ofNat 64 ri ||| BitVec.ofNat 64 d).toNat = 0 := by rw [h]; rfl
          rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
          exact nat_or_zero_fin ⟨ri, hri⟩ ⟨d, hd⟩ h1
        · rintro ⟨rfl, rfl⟩; rfl
      obtain ⟨stR, cycR, s5, hstR, hstR_le, hcycR_le, hs5pc, hs5_10, hs5_11, hs5_12, hs5pr3, hs5m3⟩ :
          ∃ stR cycR s5, Steps image s3 stR cycR s5 ∧ stR ≤ 17 ∧ cycR ≤ 20 ∧
            s5.pc = base + 0x3bc#64 ∧
            s5.getReg .x10 = nodeLo0 (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh) ∧
            s5.getReg .x11 = nodeLo1 (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh) ∧
            s5.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh)) ∧
            RegsPreserved callerClob s3 s5 ∧
            MemEqOutside [] s3 s5 := by
        by_cases h0 : ri = 0 ∧ d = 0
        · rw [if_pos h0]
          have hs4pc : s4.pc = base + 0x3ac#64 := by
            rw [SymState.toState_pc]; dsimp only [bboPDispSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_8, hs3_24, h0.1, h0.2]; rfl)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x3a4#64 0x1008#64 0x3ac#64 (by decide)
          have hcallR := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 235 0xe41fe0ef#32 rfl s4 hs4pc]; rfl :
            fetch image s4 = some (.base (.JAL .x1 0x1fee40#21)))
          set s4a := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x1fee40#21)
          have hs4apc : s4a.pc = SG_PC_hout_nodem := by change s4.pc + signExtend21 0x1fee40#21 = _; rw [hs4pc]; decide
          have hs4a_ra : s4a.getReg .x1 = base + 0x3b0#64 := by change s4.pc + 4#64 = _; rw [hs4pc]; decide
          have hs4a_r : ∀ r : Reg, r ≠ .x1 → s4a.getReg r = s4.getReg r := fun r hr => by
            change ((s4.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
          have hs4a_m : ∀ a, s4a.getMem a = s3.getMem a := fun a => by
            change ((s4.setReg .x1 _).setPC _).getMem a = _; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs4m3 a (by simp)
          obtain ⟨s4b, hstH, hs4bpc', hs4b_10, hs4b_11, hs4b_12, hs4bpr, hs4bm⟩ :=
            houtNodeM_spec hc.hnm s4a hs4apc mh ((hs4a_m _).trans hm0) ((hs4a_m _).trans hm8) ((hs4a_m _).trans hm16)
          have hs4bpc : s4b.pc = base + 0x3b0#64 := by rw [hs4bpc', hs4a_ra]; decide
          have hblkJ := symRun_reloc bboPJmpSym bboIndepPJmp (CodeAt.sub hc.bbo 236 1 (by decide)) s4b hs4bpc (by trivial)
          set s5 := bboPJmpSym.res.st.toState s4b (bboPJmpSym.res.pc.eval s4b + ((base + 0x3b0#64) - 0x1000#64))
          have hs5pr4b : RegsPreserved [] s4b s5 := regsPreserved_of_sym bboPresPJmp s4b _
          have hs5m4b : MemEqOutside [] s4b s5 := memEqOutside_of_sym_empty bboMemPJmp s4b _
          refine ⟨_, _, s5, ((hblkD.trans hcallR).trans hstH).trans hblkJ,
            by dsimp only [bboPDispSym.res, bboPJmpSym.res]; decide,
            by dsimp only [bboPDispSym.res, bboPJmpSym.res]; decide,
            by rw [SymState.toState_pc]; dsimp only [bboPJmpSym.res, E.eval]; exact bv_reloc_off base 0x3b0#64 0x100c#64 0x3bc#64 (by decide),
            (hs5pr4b .x10 (by simp)).trans hs4b_10, (hs5pr4b .x11 (by simp)).trans hs4b_11, (hs5pr4b .x12 (by simp)).trans hs4b_12,
            ((hs4pr3.sgWeaken (by decide)).sgComp (fun r hr =>
              (hs4bpr r (by intro hm; exact hr (by simp [houtNodeC1Clob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
                (hs4a_r r (fun h => hr (by subst h; decide))))).sgComp (hs5pr4b.sgWeaken (by simp)),
            fun a _ => (hs5m4b a (by simp)).trans ((hs4bm a).trans (hs4a_m a))⟩
        · rw [if_neg h0]
          have hne0 : BitVec.ofNat 64 ri ||| BitVec.ofNat 64 d ≠ 0#64 := mt h_or0.mp h0
          have hs4pc : s4.pc = base + 0x3b4#64 := by
            rw [SymState.toState_pc]; dsimp only [bboPDispSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_8, hs3_24]; simp [hne0])]
            dsimp only [E.eval]; exact bv_reloc_off base 0x3a4#64 0x1010#64 0x3b4#64 (by decide)
          have hblkC1 := symRun_reloc bboPC1Sym bboIndepPC1 (CodeAt.sub hc.bbo 237 1 (by decide)) s4 hs4pc (by trivial)
          set s4a := bboPC1Sym.res.st.toState s4 (bboPC1Sym.res.pc.eval s4 + ((base + 0x3b4#64) - 0x1000#64))
          have hs4apc : s4a.pc = base + 0x3b8#64 := by
            rw [SymState.toState_pc]; dsimp only [bboPC1Sym.res, E.eval]
            exact bv_reloc_off base 0x3b4#64 0x1004#64 0x3b8#64 (by decide)
          have hs4apr : RegsPreserved [.x13] s4 s4a := regsPreserved_of_sym bboPresPC1 s4 _
          have hs4am : MemEqOutside [] s4 s4a := memEqOutside_of_sym_empty bboMemPC1 s4 _
          have hcallR := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 238 0xe05fe0ef#32 rfl s4a hs4apc]; rfl :
            fetch image s4a = some (.base (.JAL .x1 0x1fee04#21)))
          set s4b := (s4a.setReg .x1 (s4a.pc + 4#64)).setPC (s4a.pc + signExtend21 0x1fee04#21)
          have hs4bpc : s4b.pc = SG_PC_hout_node_c1 := by change s4a.pc + signExtend21 0x1fee04#21 = _; rw [hs4apc]; decide
          have hs4b_ra : s4b.getReg .x1 = base + 0x3bc#64 := by change s4a.pc + 4#64 = _; rw [hs4apc]; decide
          have hs4b_r : ∀ r : Reg, r ≠ .x1 → s4b.getReg r = s4a.getReg r := fun r hr => by
            change ((s4a.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
          have hs4b_m : ∀ a, s4b.getMem a = s3.getMem a := fun a => by
            change ((s4a.setReg .x1 _).setPC _).getMem a = _
            rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact (hs4am a (by simp)).trans (hs4m3 a (by simp))
          obtain ⟨s5, hstH, hs5pc', hs5_10, hs5_11, hs5_12, hs5pr4b, hs5m4b⟩ :=
            houtNodeChain_spec hc.hnc1 s4b hs4bpc mh
              ((hs4b_r .x13 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
              ((hs4b_m _).trans hm0) ((hs4b_m _).trans hm8) ((hs4b_m _).trans hm16)
          refine ⟨_, _, s5, ((hblkD.trans hblkC1).trans hcallR).trans hstH,
            by dsimp only [bboPDispSym.res, bboPC1Sym.res]; decide,
            by dsimp only [bboPDispSym.res, bboPC1Sym.res]; decide,
            by rw [hs5pc', hs4b_ra]; decide, hs5_10, hs5_11, hs5_12,
            ((hs4pr3.sgWeaken (by decide)).sgComp (hs4apr.sgWeaken (by decide))).sgComp (fun r hr =>
              (hs5pr4b r (by intro hm; exact hr (by simp [houtNodeC1Clob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
                (hs4b_r r (fun h => hr (by subst h; decide)))),
            fun a _ => (hs5m4b a).trans (hs4b_m a)⟩
      have hs5_22 : s5.getReg .x22 = BitVec.ofNat 64 nextN := (hs5pr3 .x22 (by decide)).trans hs3_22
      have hs5_27 : s5.getReg .x27 = BitVec.ofNat 64 p     := (hs5pr3 .x27 (by decide)).trans hs3_27
      have hc0 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p)).toNat = 0x5c200 + 32 * p := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_CUR]; omega
      have hc8 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) + 8#64).toNat = 0x5c200 + 32 * p + 8 := by
        rw [BitVec.toNat_add, hc0]; simp; omega
      have hc16 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) + 16#64).toNat = 0x5c200 + 32 * p + 16 := by
        rw [BitVec.toNat_add, hc0]; simp; omega
      have hblkSt := symRun_reloc bboPStSym bboIndepPSt (CodeAt.sub hc.bbo 239 8 (by decide)) s5 hs5pc
        (by dsimp only [Result.obligs, Oblig.all, bboPStSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            rw [sh_5, hs5_27, hp32, bv_cur_add0, bv_cur_add8, bv_cur_add16]
            exact ⟨bgsAccessValid8 (by rw [hc16]; omega) (by rw [hc16]; omega),
                   bgsAccessValid8 (by rw [hc8]; omega) (by rw [hc8]; omega),
                   bgsAccessValid8 (by rw [hc0]; omega) (by rw [hc0]; omega)⟩)
      set t := bboPStSym.res.st.toState s5 (bboPStSym.res.pc.eval s5 + ((base + 0x3bc#64) - 0x1000#64))
      have hp1 : s5.getReg .x27 + 1#64 = BitVec.ofNat 64 (p + 1) := by
        rw [hs5_27, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have htpc : t.pc = base + (if p + 1 < nextN then 0x360#64 else 0x3dc#64) := by
        rw [SymState.toState_pc]; dsimp only [bboPStSym.res]
        have hult : BitVec.ult (s5.getReg .x27 + 1#64) (s5.getReg .x22) = true ↔ p + 1 < nextN := by
          rw [hp1, hs5_22, BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
        by_cases hlt : p + 1 < nextN
        · rw [if_pos hlt, sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult.mpr hlt)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x3bc#64 0x0fa4#64 0x360#64 (by decide)
        · rw [if_neg hlt, sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hlt))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x3bc#64 0x1020#64 0x3dc#64 (by decide)
      have htm5 : MemEqOutside [(0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s5 t := by
        apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboPStSym.res] at hkv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;> (
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_27, hp32]
          first | rw [bv_cur_add16] | rw [bv_cur_add8] | rw [bv_cur_add0]
          intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;>
            (dsimp only at h; (first | rw [hc16] at h | rw [hc8] at h | rw [hc0] at h); omega))
      have htm : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s t := by
        have h1 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s s3 :=
          (sgMemEq_nil_weaken hs1m).trans (hs3m2.sgWeaken (by
            intro r hr; simp only [hashBufRange, List.mem_singleton] at hr; subst hr
            exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩))
        have h2 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s5 t :=
          htm5.sgWeaken (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
                            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
        exact (h1.trans (sgMemEq_nil_weaken hs5m3)).trans h2
      have htnd : NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p)) (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh) := by
        have hne1 : ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) ≠ ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) + 16#64 :=
          fun h => by have := congrArg BitVec.toNat h; rw [hc0, hc16] at this; omega
        have hne2 : ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) ≠ ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) + 8#64 :=
          fun h => by have := congrArg BitVec.toNat h; rw [hc0, hc8] at this; omega
        have hne3 : ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) + 8#64 ≠ ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) + 16#64 :=
          fun h => by have := congrArg BitVec.toNat h; rw [hc8, hc16] at this; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [SymState.toState_getMem]; dsimp only [bboPStSym.res]
          rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_27, hp32, bv_cur_add16]; exact hne1),
              sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_27, hp32, bv_cur_add8]; exact hne2),
              sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_27, hp32, bv_cur_add0])]
          exact hs5_10
        · rw [SymState.toState_getMem]; dsimp only [bboPStSym.res]
          rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_27, hp32, bv_cur_add16]; exact hne3),
              sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_27, hp32, bv_cur_add8])]
          exact hs5_11
        · rw [SymState.toState_getMem]; dsimp only [bboPStSym.res]
          rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_27, hp32, bv_cur_add16])]
          exact hs5_12
      refine ⟨_, _, t, by dsimp only [bboPStSym.res]; omega, hstR.trans hblkSt, htpc,
        by rw [SymState.toState_getReg]; dsimp only [bboPStSym.res, RegFile.get, E.eval, BinOp.eval]; exact hp1,
        ((hs3pr.sgComp hs5pr3).sgWeaken (by decide)).sgComp ((regsPreserved_of_sym bboPresPSt s5 _).sgWeaken (by decide)),
        htm, htnd, ?_, ?_⟩
      · dsimp only [ExecCost.add, bboP0Sym.res, bboPStSym.res] at *; omega
      · dsimp only [ExecCost.add, bboP0Sym.res, bboPStSym.res] at *; omega)
  rw [bind_pure_eq_map]
  exact hfin.conseq (by dsimp only [bboP0Sym.res]; omega) (fun _ _ _ h _ => h)

/-- Full pair-merge loop `bbo_p_loop` (`229..262`, `base + 0x394` → `base + 0x41c`):
    matches `Scheme.bgsNodeMergeListM pos ri owner d p remList acc`. -/
theorem bbo_p_loop_spec {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner d nextN : Nat) (allEdge : List Node)
    (hri : ri < 12) (hd : d < 4) (hnextN : nextN ≤ 8) :
    ∀ (remPairs : Nat) (remList acc : List Node) (p : Nat),
      remList.length = 2 * remPairs →
      p + remPairs = nextN →
      acc.length = p →
      0 < remPairs →
      (∀ i < 2 * remPairs, remList.getD i 0 = allEdge.getD (2 * p + i) 0) →
      ∀ (s : MachineState),
        s.pc = SG_PC_bgs_build_owner + 0x360#64 →
        NodeArrayAt s ADDR_BGS_EDGE (2 * nextN) allEdge →
        NodeArrayAt s ADDR_BGS_CUR p acc.reverse →
        s.getReg .x8 = BitVec.ofNat 64 ri →
        s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
        s.getReg .x22 = BitVec.ofNat 64 nextN →
        s.getReg .x24 = BitVec.ofNat 64 d →
        s.getReg .x27 = BitVec.ofNat 64 p →
        SimRun image s (bgsNodeMergeListM pos ri owner d p remList acc)
          (75 * remPairs)
          (fun t res c =>
            t.pc = SG_PC_bgs_build_owner + 0x3dc#64 ∧
            RegsPreserved bboJClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * nextN)] s t ∧
            NodeArrayAt t ADDR_BGS_CUR nextN res ∧
            c.steps ≤ 75 * remPairs ∧
            c.cycles ≤ (75 + ORACLE_QUERY_RISCV_CYCLES) * remPairs) := by
  intro remPairs
  induction remPairs with
  | zero => intro _ _ _ _ _ _ hpos; omega
  | succ r' ih =>
    intro remList acc p hlen hplen hacclen _ hmatch s hpc hedge hcur h8 h20 h22 h24 h27
    rcases remList with _ | ⟨l, _ | ⟨r, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    simp only [List.length_cons] at hlen
    have hp_lt : p < nextN := by omega
    have hl_eq : l = allEdge.getD (2 * p) 0 := by
      have := hmatch 0 (by omega); simpa using this
    have hr_eq : r = allEdge.getD (2 * p + 1) 0 := by
      have := hmatch 1 (by omega); simpa using this
    have hone := bbo_p_one hc pos ri owner d p nextN l r hri hd hp_lt hnextN s hpc
      (hl_eq ▸ hedge.2 (2 * p) (by omega)) (hr_eq ▸ hedge.2 (2 * p + 1) (by omega))
      h8 h20 h22 h24 h27
    have hcur_ext : ∀ (s1 : MachineState) (nd : Node),
        MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s s1 →
        NodeAt s1 (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p)) nd →
        NodeArrayAt s1 ADDR_BGS_CUR (p + 1) (nd :: acc).reverse := by
      intro s1 nd hm1 hnd1
      refine ⟨by simp [hacclen], fun i hi => ?_⟩
      rw [List.reverse_cons]
      by_cases hilt : i < p
      · have hget : (acc.reverse ++ [nd]).getD i 0 = acc.reverse.getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hacclen]; omega)]
        rw [hget]
        have ha : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * i)).toNat = 0x5c200 + 32 * i := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_CUR]; omega
        have ha8 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * i) + 8#64).toNat = 0x5c200 + 32 * i + 8 := by
          rw [BitVec.toNat_add, ha]; simp; omega
        have ha16 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * i) + 16#64).toNat = 0x5c200 + 32 * i + 16 := by
          rw [BitVec.toNat_add, ha]; simp; omega
        exact (hcur.2 i hilt).of_memEqOutside hm1
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> (rw [ha]; omega))
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> (rw [ha8]; omega))
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> (rw [ha16]; omega))
      · have hieq : i = p := by omega
        rw [hieq]
        have hget : (acc.reverse ++ [nd]).getD p 0 = nd := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hacclen])]; simp [hacclen]
        rw [hget]; exact hnd1
    have hweak1 : ∀ rng ∈ [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)],
        ∃ rng2 ∈ [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * nextN)], rng2.1 ≤ rng.1 ∧ rng.2 ≤ rng2.2 := by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl
      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩
    have hstep_eq : bgsNodeMergeListM pos ri owner d p (l :: r :: rest) acc =
        (do let nd ← (do let mh ← hQuery (wireBgsNode pos ri owner d p l r)
                         pure (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh))
            bgsNodeMergeListM pos ri owner d (p + 1) rest (nd :: acc)) := by
      simp [bgsNodeMergeListM, bind_assoc, pure_bind]
    rw [hstep_eq]
    cases r' with
    | zero =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        have hp1_eq : p + 1 = nextN := by omega
        have hbind := hone.bind
          (ideal₂ := fun nd => pure (nd :: acc).reverse)
          (m₂ := 0)
          (P₂ := fun _ _ _ t res c2 =>
            t.pc = SG_PC_bgs_build_owner + 0x3dc#64 ∧
            RegsPreserved bboJClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * nextN)] s t ∧
            NodeArrayAt t ADDR_BGS_CUR nextN res ∧
            c2 = .zero)
          (fun s1 nd _ hP1 _ => by
            obtain ⟨hs1pc, _, hs1pr, hs1m, hs1nd, _, _⟩ := hP1
            rw [if_neg (by omega : ¬ p + 1 < nextN)] at hs1pc
            have hs1cur := hcur_ext s1 nd hs1m hs1nd
            rw [hp1_eq] at hs1cur
            refine (SimRun.of_steps_val (nd :: acc).reverse (Steps.refl s1)).conseq le_rfl ?_
            rintro t res c2 ⟨rfl, rfl, rfl⟩ _
            exact ⟨hs1pc, hs1pr, hs1m.sgWeaken hweak1, hs1cur, rfl⟩)
        refine hbind.conseq (by omega) ?_
        rintro t res c ⟨_, nd, c1, c2, ⟨_, _, _, _, _, hst1, hcyc1⟩, _, ⟨htpc, htpr, htm, htcur, rfl⟩, _, rfl⟩ _
        exact ⟨htpc, htpr, htm, htcur, by simp only [ExecCost.add, ExecCost.zero] at *; omega,
          by simp only [ExecCost.add, ExecCost.zero] at *; omega⟩
    | succ r'' =>
      have hbind := hone.bind
        (ideal₂ := fun nd => bgsNodeMergeListM pos ri owner d (p + 1) rest (nd :: acc))
        (m₂ := 75 * (r'' + 1))
        (P₂ := fun _ _ _ t res c2 =>
          t.pc = SG_PC_bgs_build_owner + 0x3dc#64 ∧
          RegsPreserved bboJClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * nextN)] s t ∧
          NodeArrayAt t ADDR_BGS_CUR nextN res ∧
          c2.steps ≤ 75 * (r'' + 1) ∧
          c2.cycles ≤ (75 + ORACLE_QUERY_RISCV_CYCLES) * (r'' + 1))
        (fun s1 nd _ hP1 _ => by
          obtain ⟨hs1pc, hs1_27, hs1pr, hs1m, hs1nd, _, _⟩ := hP1
          rw [if_pos (by omega : p + 1 < nextN)] at hs1pc
          have hs1edge : NodeArrayAt s1 ADDR_BGS_EDGE (2 * nextN) allEdge :=
            hedge.of_memEqOutside hs1m (by simp [ADDR_BGS_EDGE, MEMORY_BYTES]; omega)
              (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                                  rcases hrng with rfl | rfl <;> left <;> (simp [ADDR_BGS_EDGE]; try omega))
          have hrec := ih rest (nd :: acc) (p + 1) (by omega) (by omega) (by simp [hacclen]) (by omega)
            (fun i hi => by have := hmatch (i + 2) (by omega); simpa [show 2 * p + (i + 2) = 2 * (p + 1) + i by omega] using this)
            s1 hs1pc hs1edge (hcur_ext s1 nd hs1m hs1nd)
            ((hs1pr .x8 (by decide)).trans h8) ((hs1pr .x20 (by decide)).trans h20)
            ((hs1pr .x22 (by decide)).trans h22) ((hs1pr .x24 (by decide)).trans h24) hs1_27
          refine hrec.conseq le_rfl ?_
          rintro t res c2 ⟨htpc, htpr1, htm1, htcur, hst2, hcyc2⟩ _
          have htm_all : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * nextN)] s t :=
            (hs1m.sgWeaken hweak1).trans (htm1.sgWeaken (by
              intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl
              · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, le_rfl⟩))
          exact ⟨htpc, hs1pr.sgComp htpr1, htm_all, htcur, hst2, hcyc2⟩)
      refine hbind.conseq (by omega) ?_
      rintro t res c ⟨_, nd, c1, c2, ⟨_, _, _, _, _, hst1, hcyc1⟩, _, ⟨htpc, htpr, htm, htcur, hst2, hcyc2⟩, _, rfl⟩ _
      have hmul : (75 + ORACLE_QUERY_RISCV_CYCLES) * (r'' + 1 + 1) =
          (75 + ORACLE_QUERY_RISCV_CYCLES) + (75 + ORACLE_QUERY_RISCV_CYCLES) * (r'' + 1) := by ring
      exact ⟨htpc, htpr, htm, htcur, by dsimp only [ExecCost.add] at *; omega,
        by dsimp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerMerge
