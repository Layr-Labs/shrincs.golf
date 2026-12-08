import ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerEdge

/-!
# `M167_2832` BGS Owner Pair-Merge Loop (`SgBgsOwnerMerge.lean`)

Proves the BGS node-merge loop `bbo_p_loop` (`229..262`, matching `Scheme.bgsNodeMergeListM`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerMerge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.SgOutline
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
open ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain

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

private def bboP0PBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 211).take 4
private def bboP0QBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 216).take 8
/-- Virtual block: `211..214`, the outlined `ld6` loads (`jal ra, ld6` at `215`), `216..223`. -/
private def bboP0Blk    : List (BitVec 32) := bboP0PBlk ++ ld6W ++ bboP0QBlk
private def bboPDispBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 225).take 2
private def bboPJmpBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 228).take 1
private def bboPC1Blk   : List (BitVec 32) := (CODE_bgs_build_owner.drop 229).take 1
private def bboPStBlk   : List (BitVec 32) := (CODE_bgs_build_owner.drop 231).take 9

shrincs_block bboP0Sym    := symRun {} bboP0Blk    0x1000#64 24
shrincs_block bboP0PSym := symRun {} bboP0PBlk 0x1000#64 7
shrincs_block bboP0QSym := symRun {} bboP0QBlk 0x1000#64 11
shrincs_block bboPDispSym := symRun {} bboPDispBlk 0x1000#64 6
shrincs_block bboPJmpSym  := symRun {} bboPJmpBlk  0x1000#64 4
shrincs_block bboPC1Sym   := symRun {} bboPC1Blk   0x1000#64 4
shrincs_block bboPStSym   := symRun {} bboPStBlk   0x1000#64 14

private theorem bboIndepP0    : allPcIndep bboP0Blk    = true := rfl
private theorem bboIndepP0P : allPcIndep bboP0PBlk = true := rfl
private theorem bboIndepP0Q : allPcIndep bboP0QBlk = true := rfl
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

/-- Steps of one owner-tree node: the layer-0 owner root (`ri = 0 ∧ d = 0`) has a second hash call. -/
def bboNodeSteps (ri d : Nat) : Nat := if ri = 0 ∧ d = 0 then 95 else 75
/-- Cycles of one owner-tree node. -/
def bboNodeCycles (ri d : Nat) : Nat :=
  if ri = 0 ∧ d = 0 then 94 + 2 * ORACLE_QUERY_RISCV_CYCLES else 75 + ORACLE_QUERY_RISCV_CYCLES

/-- `hash_merge_m`, dispatch on `ri ||| d`, then `hout_nodem` (second call) or `hout_node_c1`. -/
private theorem bbo_p_hash {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner d p : Nat) (l r : Node) (hri : ri < 12) (hd : d < 4)
    (s : MachineState) (hpc : s.pc = SG_PC_hash_merge_m)
    (hra : s.getReg .x1 = SG_PC_bgs_build_owner + 0x384#64)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ri) (h24 : s.getReg .x24 = BitVec.ofNat 64 d)
    (ha0 : s.getReg .x10 = packHdr0 0 KIND_BGS_NODE ri p d 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (ha2 : s.getReg .x12 = nodeLo0 l)
    (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r)
    (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    SimRun image s (bgsNodeHashM pos ri owner d p l r) (if ri = 0 ∧ d = 0 then 57 else 37)
      (fun t mh c =>
        t.pc = SG_PC_bgs_build_owner + 0x39c#64 ∧
        t.getReg .x10 = nodeLo0 (if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh) ∧
        t.getReg .x11 = nodeLo1 (if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh)) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ (if ri = 0 ∧ d = 0 then 57 else 37) ∧
        c.cycles ≤ (if ri = 0 ∧ d = 0 then 58 + 2 * ORACLE_QUERY_RISCV_CYCLES else 39 + ORACLE_QUERY_RISCV_CYCLES)) := by
  set base := SG_PC_bgs_build_owner
  have hhm := hashMergeM_spec_buf hc.hmm s hpc KIND_BGS_NODE ri (bgsWord1 pos 0 owner) p d l r
    ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have hsub1 : ∀ r ∈ hashMergeMClob, r ∈ callerClob := by decide
  have hsub2 : ∀ r ∈ Reg.x1 :: houtNodeC1Clob, r ∈ callerClob := by decide
  by_cases h0 : ri = 0 ∧ d = 0
  · simp only [if_pos h0]
    obtain ⟨rfl, rfl⟩ := h0
    rw [bgsNodeHashM_eq]
    refine (hhm.bind (ideal₂ := fun x => hQuery (wireBgsNodeRep pos 0 owner 0 p 0 x)) (m₂ := 37)
      (P₂ := fun _ _ _ t mh c =>
        t.pc = base + 0x39c#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 mh) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 mh) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 mh)) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 37 ∧ c.cycles ≤ 39 + ORACLE_QUERY_RISCV_CYCLES) (fun s3 x c3 hP3 _ => ?_)).conseq le_rfl ?_
    · obtain ⟨hs3pc', hm0, hm8, hm16, hm24, hs3pr, hs3m, h10, h12, hb0, hb8, _⟩ := hP3
      have hs3pc : s3.pc = base + 0x384#64 := by rw [hs3pc', hra]; decide
      have hs3_8 := (hs3pr .x8 (by decide)).trans h8
      have hs3_24 := (hs3pr .x24 (by decide)).trans h24
      have hblkD := symRun_reloc bboPDispSym bboIndepPDisp (CodeAt.sub hc.bbo 225 2 (by decide)) s3 hs3pc (by trivial)
      set s4 := bboPDispSym.res.st.toState s3 (bboPDispSym.res.pc.eval s3 + ((base + 0x384#64) - 0x1000#64))
      have hs4pr3 : RegsPreserved [.x5] s3 s4 := regsPreserved_of_sym bboPresPDisp s3 _
      have hs4m3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bboMemPDisp s3 _
      have hs4pc : s4.pc = base + 0x38c#64 := by
        rw [SymState.toState_pc]; dsimp only [bboPDispSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_8, hs3_24]; rfl)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x384#64 0x1008#64 0x38c#64 (by decide)
      have hrep := repJal_spec hc.hnm (off := 0xa28#21) s4
        (by rw [CodeAt.fetch_at hc.bbo 227 0x229000ef#32 rfl s4 hs4pc]; rfl) (by rw [hs4pc]; decide)
        ADDR_HBUF (Or.inl rfl) KIND_BGS_NODE 0 (bgsWord1 pos 0 owner) p 0 _ (by decide) x
        ((hs4pr3 .x10 (by decide)).trans h10) ((hs4pr3 .x12 (by decide)).trans h12)
        ((hs4m3 _).trans hb0) ((hs4m3 _).trans hb8)
        ((hs4m3 _).trans hm0) ((hs4m3 _).trans hm8) ((hs4m3 _).trans hm16) ((hs4m3 _).trans hm24)
      refine ((SimRun.steps_then hblkD hrep).then_steps_var (M := 1) (Q := fun t mh c =>
        t.pc = base + 0x39c#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 mh) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 mh) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 mh)) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 37 ∧ c.cycles ≤ 39 + ORACLE_QUERY_RISCV_CYCLES) ?_).conseq
          (by dsimp only [bboPDispSym.res]; decide) (fun _ _ _ h _ => h)
      rintro s4b mh c ⟨c', ⟨hs4bpc', hs4b_10, hs4b_11, hs4b_12, hs4bpr, hs4bm, rfl⟩, _, rfl⟩ _
      have hs4bpc : s4b.pc = base + 0x390#64 := by rw [hs4bpc', hs4pc]; decide
      have hblkJ := symRun_reloc bboPJmpSym bboIndepPJmp (CodeAt.sub hc.bbo 228 1 (by decide)) s4b hs4bpc (by trivial)
      set s5 := bboPJmpSym.res.st.toState s4b (bboPJmpSym.res.pc.eval s4b + ((base + 0x390#64) - 0x1000#64))
      have hs5pr4b : RegsPreserved [] s4b s5 := regsPreserved_of_sym bboPresPJmp s4b _
      have hs5m4b : ∀ a, s5.getMem a = s4b.getMem a := SymState.memEq_of_nil bboMemPJmp s4b _
      refine ⟨_, _, s5, by dsimp only [bboPJmpSym.res]; decide, hblkJ,
        by rw [SymState.toState_pc]; dsimp only [bboPJmpSym.res, E.eval]; exact bv_reloc_off base 0x390#64 0x100c#64 0x39c#64 (by decide),
        (hs5pr4b .x10 (by simp)).trans hs4b_10, (hs5pr4b .x11 (by simp)).trans hs4b_11,
        (hs5pr4b .x12 (by simp)).trans hs4b_12, ?_, ?_,
        by dsimp only [ExecCost.add, bboPDispSym.res, bboPJmpSym.res]; decide,
        by dsimp only [ExecCost.add, bboPDispSym.res, bboPJmpSym.res]; decide⟩
      · intro r hr
        rw [hs5pr4b r (by simp), hs4bpr r (fun h => hr (hsub2 r h)),
          hs4pr3 r (fun h => hr (by simp at h; subst h; decide)), hs3pr r (fun h => hr (hsub1 r h))]
      · intro a ha
        have h1 := ha (0x1000, 0x1060) (by simp [hashBufRange])
        rw [hs5m4b, hs4bm a (fun rg hrg => ?_), hs4m3, hs3m a ha]
        simp only [repRange, List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl
        · change a.toNat < 0x1000 ∨ 0x1000 + 64 ≤ a.toNat; omega
        · change a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat; omega
    · rintro t mh c ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩, _, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, _, rfl⟩ _
      exact ⟨h1, h2, h3, h4, h5, h6, by dsimp only [ExecCost.add]; omega, by dsimp only [ExecCost.add]; omega⟩
  · simp only [if_neg h0]
    rw [bgsNodeHashM_single _ _ _ _ _ _ _ h0]
    refine (hhm.then_steps_var (M := 17) (Q := fun t mh c =>
        t.pc = base + 0x39c#64 ∧
        t.getReg .x10 = nodeLo0 (chainNodeOf mh) ∧
        t.getReg .x11 = nodeLo1 (chainNodeOf mh) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf mh)) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 37 ∧ c.cycles ≤ 39 + ORACLE_QUERY_RISCV_CYCLES) ?_).conseq le_rfl (fun _ _ _ h _ => h)
    rintro s3 mh c ⟨hs3pc', hm0, hm8, hm16, _, hs3pr, hs3m, _, _, _, _, rfl⟩ _
    have hs3pc : s3.pc = base + 0x384#64 := by rw [hs3pc', hra]; decide
    have hs3_8 := (hs3pr .x8 (by decide)).trans h8
    have hs3_24 := (hs3pr .x24 (by decide)).trans h24
    have hblkD := symRun_reloc bboPDispSym bboIndepPDisp (CodeAt.sub hc.bbo 225 2 (by decide)) s3 hs3pc (by trivial)
    set s4 := bboPDispSym.res.st.toState s3 (bboPDispSym.res.pc.eval s3 + ((base + 0x384#64) - 0x1000#64))
    have hs4pr3 : RegsPreserved [.x5] s3 s4 := regsPreserved_of_sym bboPresPDisp s3 _
    have hs4m3 : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty bboMemPDisp s3 _
    have h_or0 : (BitVec.ofNat 64 ri ||| BitVec.ofNat 64 d = 0#64) ↔ (ri = 0 ∧ d = 0) := by
      constructor
      · intro h
        have h1 : (BitVec.ofNat 64 ri ||| BitVec.ofNat 64 d).toNat = 0 := by rw [h]; rfl
        rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
        exact nat_or_zero_fin ⟨ri, hri⟩ ⟨d, hd⟩ h1
      · rintro ⟨rfl, rfl⟩; rfl
    have hne0 : BitVec.ofNat 64 ri ||| BitVec.ofNat 64 d ≠ 0#64 := mt h_or0.mp h0
    have hs4pc : s4.pc = base + 0x394#64 := by
      rw [SymState.toState_pc]; dsimp only [bboPDispSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_8, hs3_24]; simp [hne0])]
      dsimp only [E.eval]; exact bv_reloc_off base 0x384#64 0x1010#64 0x394#64 (by decide)
    have hblkC1 := symRun_reloc bboPC1Sym bboIndepPC1 (CodeAt.sub hc.bbo 229 1 (by decide)) s4 hs4pc (by trivial)
    set s4a := bboPC1Sym.res.st.toState s4 (bboPC1Sym.res.pc.eval s4 + ((base + 0x394#64) - 0x1000#64))
    have hs4apc : s4a.pc = base + 0x398#64 := by
      rw [SymState.toState_pc]; dsimp only [bboPC1Sym.res, E.eval]
      exact bv_reloc_off base 0x394#64 0x1004#64 0x398#64 (by decide)
    have hs4apr : RegsPreserved [.x13] s4 s4a := regsPreserved_of_sym bboPresPC1 s4 _
    have hs4am : MemEqOutside [] s4 s4a := memEqOutside_of_sym_empty bboMemPC1 s4 _
    have hcallR := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 230 0xea1fe0ef#32 rfl s4a hs4apc]; rfl :
      fetch image s4a = some (.base (.JAL .x1 0x1feea0#21)))
    set s4b := (s4a.setReg .x1 (s4a.pc + 4#64)).setPC (s4a.pc + signExtend21 0x1feea0#21)
    have hs4bpc : s4b.pc = SG_PC_hout_node_c1 := by change s4a.pc + signExtend21 0x1feea0#21 = _; rw [hs4apc]; decide
    have hs4b_ra : s4b.getReg .x1 = base + 0x39c#64 := by change s4a.pc + 4#64 = _; rw [hs4apc]; decide
    have hs4b_r : ∀ r : Reg, r ≠ .x1 → s4b.getReg r = s4a.getReg r := fun r hr => by
      change ((s4a.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hs4b_m : ∀ a, s4b.getMem a = s3.getMem a := fun a => by
      change ((s4a.setReg .x1 _).setPC _).getMem a = _
      rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact (hs4am a (by simp)).trans (hs4m3 a (by simp))
    obtain ⟨s5, hstH, hs5pc', hs5_10, hs5_11, hs5_12, hs5pr4b, hs5m4b⟩ :=
      houtNodeChain_spec hc.hnc1 s4b hs4bpc mh
        ((hs4b_r .x13 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
        ((hs4b_m _).trans hm0) ((hs4b_m _).trans hm8) ((hs4b_m _).trans hm16)
    refine ⟨_, _, s5, ?_, ((hblkD.trans hblkC1).trans hcallR).trans hstH, by rw [hs5pc', hs4b_ra]; decide,
      hs5_10, hs5_11, hs5_12, ?_, ?_, ?_, ?_⟩
    · dsimp only [bboPDispSym.res, bboPC1Sym.res]; decide
    · intro r hr
      rw [hs5pr4b r (fun h => hr (hsub2 r (List.mem_cons_of_mem _ h))), hs4b_r r (fun h => hr (by subst h; decide)),
        hs4apr r (fun h => hr (by simp at h; subst h; decide)),
        hs4pr3 r (fun h => hr (by simp at h; subst h; decide)), hs3pr r (fun h => hr (hsub1 r h))]
    · intro a ha; rw [hs5m4b, hs4b_m, hs3m a ha]
    · dsimp only [ExecCost.add, bboPDispSym.res, bboPC1Sym.res]; decide
    · dsimp only [ExecCost.add, bboPDispSym.res, bboPC1Sym.res]; decide

private theorem bbo_p_one {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner d p nextN : Nat) (l r : Node)
    (hri : ri < 12) (hd : d < 4) (hp : p < nextN) (hnextN : nextN ≤ 8)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x34c#64)
    (hl : NodeAt s (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * (2 * p))) l)
    (hr : NodeAt s (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * (2 * p + 1))) r)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 nextN)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 p) :
    SimRun image s
      (do let mh ← bgsNodeHashM pos ri owner d p l r
          pure (if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh))
      (bboNodeSteps ri d)
      (fun t nd c =>
        t.pc = SG_PC_bgs_build_owner + (if p + 1 < nextN then 0x34c#64 else 0x3c0#64) ∧
        t.getReg .x27 = BitVec.ofNat 64 (p + 1) ∧
        RegsPreserved bboJClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s t ∧
        NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p)) nd ∧
        c.steps ≤ bboNodeSteps ri d ∧
        c.cycles ≤ bboNodeCycles ri d) := by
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
  have hoblV : bboP0Sym.res.obligs s :=
    (by dsimp only [Result.obligs, Oblig.all, bboP0Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_6, h27, hp64, bv_edge_add0, bv_edge_add8, bv_edge_add16, bv_edge_add32, bv_edge_add40, bv_edge_add48]
        exact ⟨bgsAccessValid8 (by rw [he_off 48 (by omega)]; omega) (by rw [he_off 48 (by omega)]; omega),
               bgsAccessValid8 (by rw [he_off 40 (by omega)]; omega) (by rw [he_off 40 (by omega)]; omega),
               bgsAccessValid8 (by rw [he_off 32 (by omega)]; omega) (by rw [he_off 32 (by omega)]; omega),
               bgsAccessValid8 (by rw [he_off 16 (by omega)]; omega) (by rw [he_off 16 (by omega)]; omega),
               bgsAccessValid8 (by rw [he_off 8 (by omega)]; omega) (by rw [he_off 8 (by omega)]; omega),
               bgsAccessValid8 (by rw [he0]; omega) (by rw [he0]; omega)⟩)
  set s1 := bboP0Sym.res.st.toState s (base + 0x380#64) with hs1
  have hs1pc : s1.pc = base + 0x380#64 := rfl
  -- the machine runs `211..214`, `jal ra, ld6` (the six loads, `ret`), `216..223`: `s1` up to `ra`
  have hblkP := symRun_reloc bboP0PSym bboIndepP0P (CodeAt.sub hc.bbo 211 4 (by decide)) s hpc (by trivial)
  set sA := bboP0PSym.res.st.toState s (bboP0PSym.res.pc.eval s + ((base + 0x34c#64) - 0x1000#64)) with hsA
  have hsApc : sA.pc = base + BitVec.ofNat 64 (4 * 215) := by
    rw [hsA, SymState.toState_pc]; dsimp only [bboP0PSym.res, E.eval]; exact bv_reloc_off base _ _ _ (by decide)
  have hoblL : ld6WSym.res.obligs ((sA.setReg .x1 (sA.pc + 4#64)).setPC (sA.pc + signExtend21 0x4dc#21)) := by
    have h := hoblV
    dsimp only [Result.obligs, Oblig.all, bboP0Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval] at h
    dsimp only [Result.obligs, Oblig.all, ld6WSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x5), hsA,
      SymState.toState_getReg]
    dsimp only [bboP0PSym.res, RegFile.get, E.eval, BinOp.eval]
    try simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at h
    try simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
    exact h
  have hblkL := ld6_call hc.bbo hc.ld6 215 0x4dc000ef#32 0x4dc#21 rfl rfl sA hsApc (by decide +kernel) hoblL
  set sD := (ld6WSym.res.st.toState ((sA.setReg .x1 (sA.pc + 4#64)).setPC (sA.pc + signExtend21 0x4dc#21))
    (MemPreds.SG_PC_ld6 + BitVec.ofNat 64 (4 * 6))).setPC (base + BitVec.ofNat 64 (4 * (215 + 1))) with hsD
  have hfinV : bboP0QSym.res.st.toState sD (bboP0QSym.res.pc.eval sD + ((base + BitVec.ofNat 64 (4 * 216)) - 0x1000#64)) =
      s1.setReg .x1 (sA.pc + 4#64) := by
    apply ms_ext
    · refine regs_eq_of_getReg _ _ rfl (fun r => ?_)
      cases r <;> (
        try simp only [hsD, hs1, hsA, MachineState.getReg_setPC, SymState.toState_getReg, SymState.toState_getMem,
          MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ Reg.x0),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x2), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x3),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x4), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x5),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x6), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x7),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x8), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x9),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x10), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x11),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x12), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x13),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x14), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x15),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x16), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x17),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x18), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x19),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x20), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x21),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x22), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x23),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x24), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x25),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x26), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x27),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x28), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x29),
          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x30), MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ Reg.x31),
          bboP0Sym.res, bboP0PSym.res, bboP0QSym.res, ld6WSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, memEval,
          BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
        try rfl)
    all_goals first | rfl | (dsimp only [bboP0QSym.res, E.eval]; exact bv_reloc_off base _ _ _ (by decide))
  have hblkQ : Steps image sD bboP0QSym.res.steps bboP0QSym.res.cycles (s1.setReg .x1 (sA.pc + 4#64)) := by
    rw [← hfinV]; exact symRun_reloc bboP0QSym bboIndepP0Q (CodeAt.sub hc.bbo 216 8 (by decide)) sD rfl (by trivial)
  have hblk0 : Steps image s 20 20 (s1.setReg .x1 (sA.pc + 4#64)) :=
    Steps.of_eq ((hblkP.trans hblkL).trans hblkQ) rfl rfl
  have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s1 :=
    regsPreserved_of_sym bboPresP0 s _
  have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bboMemP0 s _
  have hcallM := Steps.of_jal_ra_over (by rw [CodeAt.fetch_at hc.bbo 224 0xf1dfe0ef#32 rfl s1 hs1pc]; rfl :
    fetch image s1 = some (.base (.JAL .x1 0x1fef1c#21))) (sA.pc + 4#64)
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1fef1c#21)
  have hs2pc : s2.pc = SG_PC_hash_merge_m := by change s1.pc + signExtend21 0x1fef1c#21 = _; rw [hs1pc]; decide
  have hs2_ra : s2.getReg .x1 = base + 0x384#64 := by change s1.pc + 4#64 = _; rw [hs1pc]; decide
  have hs2_r : ∀ r : Reg, r ≠ .x1 → s2.getReg r = s1.getReg r := fun r hr => by
    change ((s1.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hhm := bbo_p_hash hc pos ri owner d p l r hri hd s2 hs2pc hs2_ra
    ((hs2_r .x8 (by decide)).trans ((hs1pr .x8 (by decide)).trans h8))
    ((hs2_r .x24 (by decide)).trans ((hs1pr .x24 (by decide)).trans h24))
    ((hs2_r .x10 (by decide)).trans (by
      rw [SymState.toState_getReg]; dsimp only [bboP0Sym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sh_12, sh_16, sh_28, h8, h27, h24]; exact packHdr0_bgsNode ri p d hri (by omega) hd))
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
  have hrun := (SimRun.steps_then (hblk0.trans hcallM) hhm).map
    (fun mh => if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh)
  have hfin := hrun.then_steps_var (M := 9)
    (Q := fun t nd c =>
      t.pc = base + (if p + 1 < nextN then 0x34c#64 else 0x3c0#64) ∧
      t.getReg .x27 = BitVec.ofNat 64 (p + 1) ∧
      RegsPreserved bboJClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s t ∧
      NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p)) nd ∧
      c.steps ≤ bboNodeSteps ri d ∧
      c.cycles ≤ bboNodeCycles ri d)
    (fun s5 nd c3 hP3 _ => by
      obtain ⟨mh, ⟨c3', ⟨hs5pc, hs5_10, hs5_11, hs5_12, hs5pr2, hs5m2, hst3, hcyc3⟩, _, rfl⟩, rfl⟩ := hP3
      have hs5pr : RegsPreserved callerClob s s5 :=
        (hs1pr.sgWeaken (by decide)).sgComp (fun r hr =>
          (hs5pr2 r hr).trans (hs2_r r (fun h => hr (by subst h; decide))))
      have hs5m2' : MemEqOutside hashBufRange s1 s5 := fun a ha => (hs5m2 a ha).trans (by
        change ((s1.setReg .x1 _).setPC _).getMem a = _; rw [MachineState.getMem_setPC, MachineState.getMem_setReg])
      have hs5_22 : s5.getReg .x22 = BitVec.ofNat 64 nextN := (hs5pr .x22 (by decide)).trans h22
      have hs5_27 : s5.getReg .x27 = BitVec.ofNat 64 p     := (hs5pr .x27 (by decide)).trans h27
      have hc0 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p)).toNat = 0x5c200 + 32 * p := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_CUR]; omega
      have hc8 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) + 8#64).toNat = 0x5c200 + 32 * p + 8 := by
        rw [BitVec.toNat_add, hc0]; simp; omega
      have hc16 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p) + 16#64).toNat = 0x5c200 + 32 * p + 16 := by
        rw [BitVec.toNat_add, hc0]; simp; omega
      have hblkSt := symRun_reloc bboPStSym bboIndepPSt (CodeAt.sub hc.bbo 231 9 (by decide)) s5 hs5pc
        (by dsimp only [Result.obligs, Oblig.all, bboPStSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            rw [sh_5, hs5_27, hp32, bv_cur_add0, bv_cur_add8, bv_cur_add16]
            exact ⟨bgsAccessValid8 (by rw [hc16]; omega) (by rw [hc16]; omega),
                   bgsAccessValid8 (by rw [hc8]; omega) (by rw [hc8]; omega),
                   bgsAccessValid8 (by rw [hc0]; omega) (by rw [hc0]; omega)⟩)
      set t := bboPStSym.res.st.toState s5 (bboPStSym.res.pc.eval s5 + ((base + 0x39c#64) - 0x1000#64))
      have hp1 : s5.getReg .x27 + 1#64 = BitVec.ofNat 64 (p + 1) := by
        rw [hs5_27, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have htpc : t.pc = base + (if p + 1 < nextN then 0x34c#64 else 0x3c0#64) := by
        rw [SymState.toState_pc]; dsimp only [bboPStSym.res]
        have hult : BitVec.ult (s5.getReg .x27 + 1#64) (s5.getReg .x22) = true ↔ p + 1 < nextN := by
          rw [hp1, hs5_22, BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
        by_cases hlt : p + 1 < nextN
        · rw [if_pos hlt, sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult.mpr hlt)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x39c#64 0xfb0#64 0x34c#64 (by decide)
        · rw [if_neg hlt, sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hlt))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x39c#64 0x1024#64 0x3c0#64 (by decide)
      have htm5 : MemEqOutside [(0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s5 t := by
        apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboPStSym.res] at hkv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;> (
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_27, hp32]
          first | rw [bv_cur_add16] | rw [bv_cur_add8] | rw [bv_cur_add0]
          intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;>
            (dsimp only at h; (first | rw [hc16] at h | rw [hc8] at h | rw [hc0] at h); omega))
      have htm : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s t := by
        have h1 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s s5 :=
          (sgMemEq_nil_weaken hs1m).trans (hs5m2'.sgWeaken (by
            intro r hr; simp only [hashBufRange, List.mem_singleton] at hr; subst hr
            exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩))
        have h2 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * p + 24)] s5 t :=
          htm5.sgWeaken (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
                            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
        exact h1.trans h2
      have htnd : NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * p)) (if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh) := by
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
      refine ⟨_, _, t, by dsimp only [bboPStSym.res]; decide, hblkSt, htpc,
        by rw [SymState.toState_getReg]; dsimp only [bboPStSym.res, RegFile.get, E.eval, BinOp.eval]; exact hp1,
        (hs5pr.sgWeaken (by decide)).sgComp ((regsPreserved_of_sym bboPresPSt s5 _).sgWeaken (by decide)),
        htm, htnd, ?_, ?_⟩
      · dsimp only [ExecCost.add, bboP0Sym.res, bboPStSym.res, bboNodeSteps] at *; split_ifs at * <;> omega
      · dsimp only [ExecCost.add, bboP0Sym.res, bboPStSym.res, bboNodeCycles] at *; split_ifs at * <;> omega)
  rw [bind_pure_eq_map]
  exact hfin.conseq (by dsimp only [bboP0Sym.res, bboNodeSteps]; split_ifs <;> decide) (fun _ _ _ h _ => h)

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
        s.pc = SG_PC_bgs_build_owner + 0x34c#64 →
        NodeArrayAt s ADDR_BGS_EDGE (2 * nextN) allEdge →
        NodeArrayAt s ADDR_BGS_CUR p acc.reverse →
        s.getReg .x8 = BitVec.ofNat 64 ri →
        s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
        s.getReg .x22 = BitVec.ofNat 64 nextN →
        s.getReg .x24 = BitVec.ofNat 64 d →
        s.getReg .x27 = BitVec.ofNat 64 p →
        SimRun image s (bgsNodeMergeListM pos ri owner d p remList acc)
          (bboNodeSteps ri d * remPairs)
          (fun t res c =>
            t.pc = SG_PC_bgs_build_owner + 0x3c0#64 ∧
            RegsPreserved bboJClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * nextN)] s t ∧
            NodeArrayAt t ADDR_BGS_CUR nextN res ∧
            c.steps ≤ bboNodeSteps ri d * remPairs ∧
            c.cycles ≤ bboNodeCycles ri d * remPairs) := by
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
        (do let nd ← (do let mh ← bgsNodeHashM pos ri owner d p l r
                         pure (if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh))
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
            t.pc = SG_PC_bgs_build_owner + 0x3c0#64 ∧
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
        (m₂ := bboNodeSteps ri d * (r'' + 1))
        (P₂ := fun _ _ _ t res c2 =>
          t.pc = SG_PC_bgs_build_owner + 0x3c0#64 ∧
          RegsPreserved bboJClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * p, 0x5c200 + 32 * nextN)] s t ∧
          NodeArrayAt t ADDR_BGS_CUR nextN res ∧
          c2.steps ≤ bboNodeSteps ri d * (r'' + 1) ∧
          c2.cycles ≤ bboNodeCycles ri d * (r'' + 1))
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
      have hmulS : bboNodeSteps ri d * (r'' + 1 + 1) = bboNodeSteps ri d + bboNodeSteps ri d * (r'' + 1) := by ring
      refine hbind.conseq (by omega) ?_
      rintro t res c ⟨_, nd, c1, c2, ⟨_, _, _, _, _, hst1, hcyc1⟩, _, ⟨htpc, htpr, htm, htcur, hst2, hcyc2⟩, _, rfl⟩ _
      have hmul : bboNodeCycles ri d * (r'' + 1 + 1) = bboNodeCycles ri d + bboNodeCycles ri d * (r'' + 1) := by ring
      exact ⟨htpc, htpr, htm, htcur, by dsimp only [ExecCost.add] at *; omega,
        by dsimp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerMerge
