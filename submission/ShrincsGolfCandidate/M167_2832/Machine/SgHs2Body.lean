import ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof
import ShrincsGolfCandidate.M167_2832.Machine.SgHs2Tail

/-!
# `M167_2832` HT Sign Tree/Leaf Body Shard, compact image (`SgHs2Body.lean`)

Proves `hs_body_l012_spec` (`110..151`) and `hs_body_l3_spec` (`158..174`, `137..151`) for
`CODE_ht_sign2`, matching the subtree / leaf-skip + auth copy + step-1 chain split phase of
`Scheme.signHtLayerM`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHs2Body

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli
open ShrincsGolfCandidate.M167_2832.Machine.SgHs2Code
open ShrincsGolfCandidate.M167_2832.Machine.SgHs2Grind
open ShrincsGolfCandidate.M167_2832.Machine.SgHs2Auth0
open ShrincsGolfCandidate.M167_2832.Machine.SgHs2Tail

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks -/

private def hsL012Pre : List (BitVec 32) := (CODE_ht_sign2.drop 109).take 6
private def hsMidA    : List (BitVec 32) := (CODE_ht_sign2.drop 116).take 1
private def hsMidB    : List (BitVec 32) := (CODE_ht_sign2.drop 118).take 2
private def hsTopA    : List (BitVec 32) := (CODE_ht_sign2.drop 121).take 1
private def hsTopB    : List (BitVec 32) := (CODE_ht_sign2.drop 123).take 6
private def hsTopC    : List (BitVec 32) := (CODE_ht_sign2.drop 129).take 1
private def hsDoL3Arg : List (BitVec 32) := (CODE_ht_sign2.drop 157).take 1

shrincs_block hsL012PreSym := symRun {} hsL012Pre 0x1000#64 9
shrincs_block hsMidASym    := symRun {} hsMidA    0x1000#64 4
shrincs_block hsMidBSym    := symRun {} hsMidB    0x1000#64 5
shrincs_block hsTopASym    := symRun {} hsTopA    0x1000#64 4
shrincs_block hsTopBSym    := symRun {} hsTopB    0x1000#64 9
shrincs_block hsTopCSym    := symRun {} hsTopC    0x1000#64 4
shrincs_block hsDoL3ArgSym := symRun {} hsDoL3Arg 0x1000#64 4

private theorem hsIndepL012Pre : allPcIndep hsL012Pre = true := rfl
private theorem hsIndepMidA    : allPcIndep hsMidA    = true := rfl
private theorem hsIndepMidB    : allPcIndep hsMidB    = true := rfl
private theorem hsIndepTopA    : allPcIndep hsTopA    = true := rfl
private theorem hsIndepTopB    : allPcIndep hsTopB    = true := rfl
private theorem hsIndepTopC    : allPcIndep hsTopC    = true := rfl
private theorem hsIndepDoL3Arg : allPcIndep hsDoL3Arg = true := rfl

private theorem hsPresL012Pre : regFilePreserved [.x5, .x8, .x9, .x10, .x11, .x18] hsL012PreSym.res.st.regs = true := rfl
private theorem hsPresMidA    : regFilePreserved [.x5] hsMidASym.res.st.regs = true := rfl
private theorem hsPresMidB    : regFilePreserved [.x10, .x11] hsMidBSym.res.st.regs = true := rfl
private theorem hsPresTopA    : regFilePreserved [.x5] hsTopASym.res.st.regs = true := rfl
private theorem hsPresTopB    : regFilePreserved [.x5, .x6, .x19] hsTopBSym.res.st.regs = true := rfl
private theorem hsPresTopC    : regFilePreserved [.x6] hsTopCSym.res.st.regs = true := rfl
private theorem hsPresDoL3Arg : regFilePreserved [.x10] hsDoL3ArgSym.res.st.regs = true := rfl

private theorem hsMemL012Pre : hsL012PreSym.res.st.mem = [] := rfl
private theorem hsMemMidA    : hsMidASym.res.st.mem = [] := rfl
private theorem hsMemMidB    : hsMidBSym.res.st.mem = [] := rfl
private theorem hsMemTopA    : hsTopASym.res.st.mem = [] := rfl
private theorem hsMemTopB    : hsTopBSym.res.st.mem = [] := rfl
private theorem hsMemTopC    : hsTopCSym.res.st.mem = [] := rfl
private theorem hsMemDoL3Arg : hsDoL3ArgSym.res.st.mem = [] := rfl

/-! ### Shared Body Predicates, Ranges & Bounds -/

def hsCurPair (s : MachineState) (sp192 : Word) (curL curR : Node) : Prop :=
  (s.getMem (sp192 + 104#64) = nodeLo0 curL ∧ s.getMem (sp192 + 112#64) = nodeLo1 curL ∧
   s.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit curL)) ∧
  (s.getMem (sp192 + 128#64) = nodeLo0 curR ∧ s.getMem (sp192 + 136#64) = nodeLo1 curR ∧
   s.getMem (sp192 + 144#64) = BitVec.ofNat 64 (nodeHiBit curR))

def hsLayerMerkleLen (ly : Nat) : Nat :=
  if ly < 3 then htHeight ly - 1 else 7

/-- Memory footprint written by the subtree/leaf-skip + auth-copy + chain-split body. -/
def hsBodyRange (ly : Nat) (sp192 : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060),
   (0x1600, 0x1780),
   (0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
   (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)),
   (0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)),
   (0x5c600, 0x5cac0),
   (sp192.toNat - 768, sp192.toNat),
   (sp192.toNat + 104, sp192.toNat + 152)]

/-- The compact body also leaves `s3 = x19 = ADDR_SG_AUTH`. -/
def hsBodyClob : List Reg := .x8 :: .x9 :: .x18 :: .x19 :: callerClob

def hsBodyStepBound (ly : Nat) : Nat :=
  match ly with | 0 | 1 => 27000000 | 2 => 18500000 | _ => 26000

def hsBodyCycBound (ly : Nat) : Nat :=
  match ly with | 0 | 1 => 154000000 | 2 => 115000000 | _ => 150000

/-! ### Pure-`Steps` Helpers for `ly < 3` Subtree Dispatch & Top Auth (`110..131`) -/

private theorem hs_l012_pre_step {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (ly : Nat) (hly : ly < 3) (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x1b4#64)
    (hro : RodataAt s) (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    ∃ s1, Steps image s 7 7 s1 ∧
      s1.pc = SG_PC_ht_subtree ∧
      s1.getReg .x1 = SG_PC_ht_sign + 0x1d0#64 ∧
      s1.getReg .x8 = BitVec.ofNat 64 (htHeight ly) ∧
      s1.getReg .x9 = BitVec.ofNat 64 (htHeight ly - 1) ∧
      s1.getReg .x10 = BitVec.ofNat 64 (htHeight ly - 1) ∧
      s1.getReg .x11 = 0#64 ∧
      s1.getReg .x18 = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)) ∧
      RegsPreserved [.x1, .x5, .x8, .x9, .x10, .x11, .x18] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_ht_sign
  have hH_dec : BitVec.ofNat 64 (htHeight ly) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htHeight ly - 1) := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hhalf_eq : 1#64 <<< ((BitVec.ofNat 64 (htHeight ly - 1)).toNat % 64) = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)) := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hmeta0N : (DATA_BASE + BitVec.ofNat 64 (128 * ly)).toNat = RODATA_LO + 128 * ly := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hst := symRun_reloc hsL012PreSym hsIndepL012Pre (CodeAt.sub hc 109 6 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsL012PreSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h27, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hmeta0N]; omega) (by rw [hmeta0N]; omega))
  set s0 := hsL012PreSym.res.st.toState s (hsL012PreSym.res.pc.eval s + ((base + 0x1b4#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x1cc#64 := by
    rw [SymState.toState_pc]; dsimp only [hsL012PreSym.res, E.eval]
    exact bv_reloc_off base 0x1b4#64 0x1018#64 0x1cc#64 (by decide)
  have hjal := sg_jal hc 115 0xbf1ff0ef#32 0x1ffbf0#21 rfl rfl s0 hs0pc
  set s1 := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x1ffbf0#21)
  have hs0pr := regsPreserved_of_sym hsPresL012Pre s (hsL012PreSym.res.pc.eval s + ((base + 0x1b4#64) - 0x1000#64))
  have hmeta0 := (hro.htMeta ly (by omega)).1
  refine ⟨s1, Steps.of_eq (hst.trans hjal) (by dsimp only [hsL012PreSym.res]) (by dsimp only [hsL012PreSym.res]),
    by dsimp only [s1, MachineState.setPC]; rw [hs0pc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0pc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsL012PreSym.res, RegFile.get, E.eval, Addr.eval]; rw [h27]; exact hmeta0,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsL012PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h27, hmeta0]; exact hH_dec,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsL012PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h27, hmeta0]; exact hH_dec,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsL012PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h27, hmeta0, hH_dec]; exact hhalf_eq,
    fun r hr => by
      have hne1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
      have h2 : r ∉ [.x5, .x8, .x9, .x10, .x11, .x18] := fun h => hr (by simp [h])
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs0pr r h2],
    fun a => by dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact SymState.memEq_of_nil hsMemL012Pre s _ a⟩

private theorem hs_l012_mid_step {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (hS3 : CodeAt image (SG_PC_hout_nodem + 0x1b5c#64) SgShared.CODE_st3)
    (lTop : Node) (sp192 : Word)
    (hsp8 : sp192.toNat % 8 = 0) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x1d0#64)
    (hsp : s.getReg .x2 = sp192)
    (h10 : s.getReg .x10 = nodeLo0 lTop) (h11 : s.getReg .x11 = nodeLo1 lTop)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit lTop)) :
    ∃ s1, Steps image s 11 11 s1 ∧
      s1.pc = SG_PC_ht_subtree ∧
      s1.getReg .x1 = SG_PC_ht_sign + 0x1e4#64 ∧
      s1.getReg .x10 = s.getReg .x9 ∧
      s1.getReg .x11 = s.getReg .x18 ∧
      RegsPreserved [.x1, .x5, .x10, .x11, .x29, .x31] s s1 ∧
      MemEqOutside [(sp192.toNat + 104, sp192.toNat + 128)] s s1 ∧
      s1.getMem (sp192 + 104#64) = nodeLo0 lTop ∧
      s1.getMem (sp192 + 112#64) = nodeLo1 lTop ∧
      s1.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit lTop) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hoffN : ∀ off : Nat, off ≤ 160 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hstA := symRun_reloc hsMidASym hsIndepMidA (CodeAt.sub hc 116 1 (by decide)) s hpc (by trivial)
  set s0 := hsMidASym.res.st.toState s (hsMidASym.res.pc.eval s + ((SG_PC_ht_sign + 0x1d0#64) - 0x1000#64))
  have hs0pc : s0.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 117) := by
    rw [SymState.toState_pc]; dsimp only [hsMidASym.res, E.eval]
    exact bv_reloc_off _ 0x1d0#64 _ _ (by decide)
  have hs0pr : RegsPreserved [.x5] s s0 := regsPreserved_of_sym hsPresMidA s _
  have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil hsMemMidA s _
  obtain ⟨t1, hst1, ht1pc, ht1pr, ht1m, ht1nd⟩ :=
    hs2_call_st3 hc hS3 117 0x11c00fef#32 0x11c#21 rfl rfl (by decide) (by decide) s0 hs0pc (sp192 + 104#64) lTop
      (by rw [SymState.toState_getReg]; dsimp only [hsMidASym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp])
      ((hs0pr .x10 (by decide)).trans h10) ((hs0pr .x11 (by decide)).trans h11) ((hs0pr .x12 (by decide)).trans h12)
      (by rw [hoffN 104 (by omega), hms]; omega) (by rw [hoffN 104 (by omega)]; omega)
  rw [hoffN 104 (by omega)] at ht1m
  have ht1pc' : t1.pc = SG_PC_ht_sign + 0x1d8#64 := by rw [ht1pc]
  have hstB := symRun_reloc hsMidBSym hsIndepMidB (CodeAt.sub hc 118 2 (by decide)) t1 ht1pc' (by trivial)
  set s2 := hsMidBSym.res.st.toState t1 (hsMidBSym.res.pc.eval t1 + ((SG_PC_ht_sign + 0x1d8#64) - 0x1000#64))
  have hs2pc : s2.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 120) := by
    rw [SymState.toState_pc]; dsimp only [hsMidBSym.res, E.eval]
    exact bv_reloc_off _ 0x1d8#64 _ _ (by decide)
  have hs2pr : RegsPreserved [.x10, .x11] t1 s2 := regsPreserved_of_sym hsPresMidB t1 _
  have hs2m : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil hsMemMidB t1 _
  have hjal := sg_jal hc 120 0xbddff0ef#32 0x1ffbdc#21 rfl rfl s2 hs2pc
  have hm3 : ∀ a, ((s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1ffbdc#21)).getMem a = t1.getMem a :=
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs2m]
  have e8 : sp192 + 104#64 + 8#64 = sp192 + 112#64 := hs2_add_add _ _ _ _ (by decide)
  have e16 : sp192 + 104#64 + 16#64 = sp192 + 120#64 := hs2_add_add _ _ _ _ (by decide)
  refine ⟨_, Steps.of_eq (((hstA.trans hst1).trans hstB).trans hjal)
      (by dsimp only [hsMidASym.res, hsMidBSym.res]) (by dsimp only [hsMidASym.res, hsMidBSym.res]),
    by dsimp only [MachineState.setPC]; rw [hs2pc]; decide,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs2pc]; decide,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsMidBSym.res, RegFile.get, E.eval]
       exact (ht1pr .x9 (by decide)).trans (hs0pr .x9 (by decide)),
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsMidBSym.res, RegFile.get, E.eval]
       exact (ht1pr .x18 (by decide)).trans (hs0pr .x18 (by decide)),
    fun r hr => by
      have hne1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm,
        hs2pr r (by revert hr; cases r <;> decide), ht1pr r (by revert hr; cases r <;> decide),
        hs0pr r (by revert hr; cases r <;> decide)],
    fun a ha => by rw [hm3, ht1m a (fun r hr => by
      simp at hr; subst hr; have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; omega), hs0m],
    by rw [hm3]; exact ht1nd.1, by rw [hm3, ← e8]; exact ht1nd.2.1, by rw [hm3, ← e16]; exact ht1nd.2.2⟩

private theorem hs_top_auth_store {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (hS3 : CodeAt image (SG_PC_hout_nodem + 0x1b5c#64) SgShared.CODE_st3)
    (ly lf : Nat) (lTop rTop : Node) (sp192 : Word)
    (hly : ly < 3) (hlf : lf < 2 ^ htHeight ly)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x1e4#64)
    (hsp : s.getReg .x2 = sp192)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (htHeight ly - 1))
    (h10 : s.getReg .x10 = nodeLo0 rTop) (h11 : s.getReg .x11 = nodeLo1 rTop)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit rTop))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (hlTop : s.getMem (sp192 + 104#64) = nodeLo0 lTop ∧ s.getMem (sp192 + 112#64) = nodeLo1 lTop ∧
             s.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit lTop)) :
    let h1 := htHeight ly - 1
    let half := 2 ^ h1
    ∃ st t, Steps image s st st t ∧ st ≤ 25 ∧
      t.pc = SG_PC_ht_sign + 0x20c#64 ∧
      RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x19, .x29, .x31] s t ∧
      t.getReg .x19 = ADDR_SG_AUTH ∧
      MemEqOutside [(0x5c600 + 32 * h1, 0x5c600 + 32 * h1 + 24), (sp192.toNat + 128, sp192.toNat + 152)] s t ∧
      NodeAt t (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1)) (if lf < half then rTop else lTop) ∧
      hsCurPair t sp192 lTop rTop := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set h1 := htHeight ly - 1
  set half := 2 ^ h1
  have hh1Lt : h1 < 10 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hhalfLt : half < 1024 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hlfLt : lf < 1024 := lt_of_lt_of_le hlf (by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide)
  have hoffN : ∀ off : Nat, off ≤ 160 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have e112 : sp192 + 104#64 + 8#64 = sp192 + 112#64 := hs2_add_add _ _ _ _ (by decide)
  have e120 : sp192 + 104#64 + 16#64 = sp192 + 120#64 := hs2_add_add _ _ _ _ (by decide)
  have e136 : sp192 + 128#64 + 8#64 = sp192 + 136#64 := hs2_add_add _ _ _ _ (by decide)
  have e144 : sp192 + 128#64 + 16#64 = sp192 + 144#64 := hs2_add_add _ _ _ _ (by decide)
  have hauthN0 : (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1)).toNat = 0x5c600 + 32 * h1 := by
    have h := hts_auth_toNat h1 0 hh1Lt (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  -- `addi t0, sp, 128; jal t6, st3` (`122..123`): `rTop → sp+128`
  have hstA := symRun_reloc hsTopASym hsIndepTopA (CodeAt.sub hc 121 1 (by decide)) s hpc (by trivial)
  set s0 := hsTopASym.res.st.toState s (hsTopASym.res.pc.eval s + ((SG_PC_ht_sign + 0x1e4#64) - 0x1000#64))
  have hs0pc : s0.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 122) := by
    rw [SymState.toState_pc]; dsimp only [hsTopASym.res, E.eval]
    exact bv_reloc_off _ 0x1e4#64 _ _ (by decide)
  have hs0pr : RegsPreserved [.x5] s s0 := regsPreserved_of_sym hsPresTopA s _
  have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil hsMemTopA s _
  obtain ⟨t1, hst1, ht1pc, ht1pr, ht1m, ht1nd⟩ :=
    hs2_call_st3 hc hS3 122 0x10800fef#32 0x108#21 rfl rfl (by decide) (by decide) s0 hs0pc (sp192 + 128#64) rTop
      (by rw [SymState.toState_getReg]; dsimp only [hsTopASym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp])
      ((hs0pr .x10 (by decide)).trans h10) ((hs0pr .x11 (by decide)).trans h11) ((hs0pr .x12 (by decide)).trans h12)
      (by rw [hoffN 128 (by omega), hms]; omega) (by rw [hoffN 128 (by omega)]; omega)
  rw [hoffN 128 (by omega)] at ht1m
  have ht1pc' : t1.pc = SG_PC_ht_sign + 0x1ec#64 := by rw [ht1pc]
  have hm_s_t1 : MemEqOutside [(sp192.toNat + 128, sp192.toNat + 128 + 24)] s t1 :=
    fun a ha => (ht1m a ha).trans (hs0m a)
  have ht1_lTop : NodeAt t1 (sp192 + 104#64) lTop := by
    have hcp : ∀ off : Nat, 104 ≤ off → off ≤ 120 →
        t1.getMem (sp192 + BitVec.ofNat 64 off) = s.getMem (sp192 + BitVec.ofNat 64 off) :=
      fun off ho1 ho2 => hm_s_t1 _ (fun r hr => by simp at hr; subst hr; left; rw [hoffN off (by omega)]; omega)
    refine ⟨(hcp 104 le_rfl (by omega)).trans hlTop.1, ?_, ?_⟩
    · rw [e112]; exact (hcp 112 (by omega) (by omega)).trans hlTop.2.1
    · rw [e120]; exact (hcp 120 (by omega) (by omega)).trans hlTop.2.2
  have ht1_2 : t1.getReg .x2 = sp192 := (ht1pr .x2 (by decide)).trans ((hs0pr .x2 (by decide)).trans hsp)
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 h1 := (ht1pr .x9 (by decide)).trans ((hs0pr .x9 (by decide)).trans h9)
  have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 half := (ht1pr .x18 (by decide)).trans ((hs0pr .x18 (by decide)).trans h18)
  have ht1_22 : t1.getReg .x22 = BitVec.ofNat 64 lf := (ht1pr .x22 (by decide)).trans ((hs0pr .x22 (by decide)).trans h22)
  -- block (`124..129`): `s3 = SG_AUTH; t0 = s3 + (s1 << 5); t1 = sp+128; bltu s6, s2`
  have hstB := symRun_reloc hsTopBSym hsIndepTopB (CodeAt.sub hc 123 6 (by decide)) t1 ht1pc' (by trivial)
  set s2 := hsTopBSym.res.st.toState t1 (hsTopBSym.res.pc.eval t1 + ((SG_PC_ht_sign + 0x1ec#64) - 0x1000#64))
  have hs2pr : RegsPreserved [.x5, .x6, .x19] t1 s2 := regsPreserved_of_sym hsPresTopB t1 _
  have hs2m : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil hsMemTopB t1 _
  have hs2_5 : s2.getReg .x5 = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1) := by
    rw [SymState.toState_getReg]; dsimp only [hsTopBSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sg_sh_5, ht1_9, BitVec.add_comm]; exact hts_auth_addr h1 hh1Lt
  have hs2_6 : s2.getReg .x6 = sp192 + 128#64 := by
    rw [SymState.toState_getReg]; dsimp only [hsTopBSym.res, RegFile.get, E.eval, BinOp.eval]; rw [ht1_2]
  have hs2_19 : s2.getReg .x19 = ADDR_SG_AUTH := by rw [SymState.toState_getReg]; rfl
  have hs2_2 : s2.getReg .x2 = sp192 := (hs2pr .x2 (by decide)).trans ht1_2
  -- the source of the top auth node and the `cp3` call (`131`)
  have hfin : ∀ (s3 : MachineState) (src : Word) (nd : Node) (k : Nat),
      Steps image s k k s3 → k ≤ 15 →
      s3.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 130) →
      RegsPreserved [.x5, .x6, .x19, .x29, .x31] s s3 →
      s3.getReg .x5 = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1) →
      s3.getReg .x6 = src → s3.getReg .x19 = ADDR_SG_AUTH →
      (∀ a, s3.getMem a = t1.getMem a) →
      (src = sp192 + 104#64 ∨ src = sp192 + 128#64) →
      NodeAt t1 src nd →
      ∃ st t, Steps image s st st t ∧ st ≤ 25 ∧
        t.pc = SG_PC_ht_sign + 0x20c#64 ∧
        RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x19, .x29, .x31] s t ∧
        t.getReg .x19 = ADDR_SG_AUTH ∧
        MemEqOutside [(0x5c600 + 32 * h1, 0x5c600 + 32 * h1 + 24), (sp192.toNat + 128, sp192.toNat + 152)] s t ∧
        NodeAt t (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1)) nd ∧
        hsCurPair t sp192 lTop rTop := by
    intro s3 src nd k hst3 hk hs3pc hs3pr hs3_5 hs3_6 hs3_19 hs3m hsrc hnd
    have hsrcN : src.toNat + 24 ≤ MEMORY_BYTES ∧ src.toNat % 8 = 0 ∧ src.toNat + 24 ≤ sp192.toNat + 152 := by
      rcases hsrc with rfl | rfl
      · rw [hoffN 104 (by omega), hms]; omega
      · rw [hoffN 128 (by omega), hms]; omega
    obtain ⟨t, hstC, htpc, htpr, ht19x, _, _, htm, hd0, hd8, hd16⟩ :=
      hs2_call_cp3 hc hS3 130 0x0dc00fef#32 0xdc#21 rfl rfl (by decide) (by decide) s3 hs3pc
        src (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1)) _ _ _ hs3_5 hs3_6
        ((hs3m _).trans hnd.1) ((hs3m _).trans hnd.2.1) ((hs3m _).trans hnd.2.2)
        hsrcN.1 hsrcN.2.1 (by rw [hauthN0, hms]; omega) (by rw [hauthN0]; omega)
    rw [hauthN0] at htm
    have hmt : ∀ off : Nat, 104 ≤ off → off ≤ 144 →
        t.getMem (sp192 + BitVec.ofNat 64 off) = t1.getMem (sp192 + BitVec.ofNat 64 off) :=
      fun off ho1 ho2 => (htm _ (fun r hr => by simp at hr; subst hr; right; rw [hoffN off (by omega)]; omega)).trans (hs3m _)
    have hcur1 : t1.getMem (sp192 + 104#64) = nodeLo0 lTop := ht1_lTop.1
    refine ⟨k + 10, t, hst3.trans hstC, by omega, by rw [htpc], ?_, ?_, ?_, ⟨hd0, hd8, hd16⟩, ?_⟩
    · intro r hr
      rw [htpr r (by revert hr; cases r <;> decide), hs3pr r (by revert hr; cases r <;> decide)]
    · exact (htpr .x19 (by decide)).trans hs3_19
    · intro a ha
      have h0 := ha _ (List.mem_cons_self ..)
      have h1' := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only at h0 h1'
      rw [htm a (fun r hr => by simp at hr; subst hr; dsimp only; omega), hs3m,
        hm_s_t1 a (fun r hr => by simp at hr; subst hr; dsimp only; omega)]
    · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · exact (hmt 104 le_rfl (by omega)).trans ht1_lTop.1
      · rw [hmt 112 (by omega) (by omega), ← e112]; exact ht1_lTop.2.1
      · rw [hmt 120 (by omega) (by omega), ← e120]; exact ht1_lTop.2.2
      · exact (hmt 128 (by omega) (by omega)).trans ht1nd.1
      · rw [hmt 136 (by omega) (by omega), ← e136]; exact ht1nd.2.1
      · rw [hmt 144 (by omega) (by omega), ← e144]; exact ht1nd.2.2
  dsimp only
  by_cases hlt : lf < half
  · rw [if_pos hlt]
    have hs2pc : s2.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 130) := by
      rw [SymState.toState_pc]; dsimp only [hsTopBSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval]; rw [ht1_22, ht1_18]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : lf < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : half < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off _ 0x1ec#64 _ _ (by decide)
    exact hfin s2 (sp192 + 128#64) rTop (1 + 7 + 6)
      (Steps.of_eq ((hstA.trans hst1).trans hstB) (by dsimp only [hsTopASym.res, hsTopBSym.res])
        (by dsimp only [hsTopASym.res, hsTopBSym.res]))
      (by omega) hs2pc
      (fun r hr => by rw [hs2pr r (by revert hr; cases r <;> decide), ht1pr r (by revert hr; cases r <;> decide), hs0pr r (by revert hr; cases r <;> decide)])
      hs2_5 hs2_6 hs2_19 hs2m (Or.inr rfl) ht1nd
  · rw [if_neg hlt]
    have hs2pc : s2.pc = SG_PC_ht_sign + 0x204#64 := by
      rw [SymState.toState_pc]; dsimp only [hsTopBSym.res]
      rw [sgEval_ite_false (by
        dsimp only [CmpOp.eval, E.eval]; rw [ht1_22, ht1_18]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : lf < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : half < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off _ 0x1ec#64 0x1018#64 0x204#64 (by decide)
    have hstC := symRun_reloc hsTopCSym hsIndepTopC (CodeAt.sub hc 129 1 (by decide)) s2 hs2pc (by trivial)
    set s3 := hsTopCSym.res.st.toState s2 (hsTopCSym.res.pc.eval s2 + ((SG_PC_ht_sign + 0x204#64) - 0x1000#64))
    have hs3pc : s3.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 130) := by
      rw [SymState.toState_pc]; dsimp only [hsTopCSym.res, E.eval]
      exact bv_reloc_off _ 0x204#64 _ _ (by decide)
    have hs3pr : RegsPreserved [.x6] s2 s3 := regsPreserved_of_sym hsPresTopC s2 _
    have hs3m : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hsMemTopC s2 _
    exact hfin s3 (sp192 + 104#64) lTop (1 + 7 + 6 + 1)
      (Steps.of_eq (((hstA.trans hst1).trans hstB).trans hstC)
        (by dsimp only [hsTopASym.res, hsTopBSym.res, hsTopCSym.res])
        (by dsimp only [hsTopASym.res, hsTopBSym.res, hsTopCSym.res]))
      (by omega) hs3pc
      (fun r hr => by
        rw [hs3pr r (by revert hr; cases r <;> decide), hs2pr r (by revert hr; cases r <;> decide), ht1pr r (by revert hr; cases r <;> decide),
          hs0pr r (by revert hr; cases r <;> decide)])
      ((hs3pr .x5 (by decide)).trans hs2_5)
      (by rw [SymState.toState_getReg]; dsimp only [hsTopCSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2_2])
      ((hs3pr .x19 (by decide)).trans hs2_19)
      (fun a => (hs3m a).trans (hs2m a)) (Or.inl rfl) ht1_lTop

/-! ### Body Specification for Layers `0..2` (`110..151`) -/

private theorem hs_hts_sub (ly h1 : Nat) (sp192 : Word) (hh1 : h1 ≤ 9) :
    ∀ b, ∀ r ∈ htsRange sp192 h1 b, ∃ r' ∈ hsBodyRange ly sp192, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  have hm0 : (0x1000, 0x1060) ∈ hsBodyRange ly sp192 := List.mem_cons_self ..
  have hm1 : (0x1600, 0x1780) ∈ hsBodyRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hm5 : (0x5c600, 0x5cac0) ∈ hsBodyRange ly sp192 :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have hm6 : (sp192.toNat - 768, sp192.toNat) ∈ hsBodyRange ly sp192 :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  intro b r hr
  cases b <;> simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · exact ⟨_, hm0, le_rfl, le_rfl⟩
    · exact ⟨_, hm1, le_rfl, le_rfl⟩
    · exact ⟨_, hm6, by omega, le_rfl⟩
  · rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hm0, le_rfl, le_rfl⟩
    · exact ⟨_, hm1, le_rfl, le_rfl⟩
    · exact ⟨_, hm5, le_rfl, by omega⟩
    · exact ⟨_, hm5, by decide, le_rfl⟩
    · exact ⟨_, hm6, by omega, le_rfl⟩

theorem hs_body_l012_spec {image : Image} (hc : HtSign2Code image)
    (skSeed : BitVec 128) (ly tree lf : Nat) (wdigs : WotsDigits) (auth0 : Node) (sp192 : Word)
    (hly : ly < 3) (hlf : lf < htN ly)
    (hdigB : ∀ c < htL ly, wotsNat wdigs c ≤ htW ly - 1)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x1b4#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hdigs : WotsDigsInMem s wdigs (htL ly))
    (hs1i : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs))
    (hauth0 : NodeAt s ADDR_AUTH0 auth0)
    (hsp : s.getReg .x2 = sp192) (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (lf ^^^ 1)) (h24 : s.getReg .x24 = BitVec.ofNat 64 (htN ly))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly)) (h26 : s.getReg .x26 = BitVec.ofNat 64 (htW ly - 1))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    let h := htHeight ly
    let half := 2 ^ (h - 1)
    let sib := lf ^^^ 1
    SimRun image s
      (do
        let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs sib auth0 (h - 1) 0
        let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs sib auth0 (h - 1) half
        let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
        let layerChs := (if lf < half then lCh else rCh).getD []
        let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
        pure (s1Nd, restChs, layerAuth.drop 1, lTop, rTop))
      (hsBodyStepBound ly)
      (fun t res c =>
        t.pc = SG_PC_ht_sign + 0x25c#64 ∧
        RegsPreserved hsBodyClob s t ∧
        MemEqOutside (hsBodyRange ly sp192) s t ∧
        NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) res.2.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) res.2.2.1 ∧
        hsCurPair t sp192 res.2.2.2.1 res.2.2.2.2 ∧
        c.steps ≤ hsBodyStepBound ly ∧
        c.cycles ≤ hsBodyCycBound ly) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_ht_sign
  set h := htHeight ly
  set h1 := h - 1
  set half := 2 ^ h1
  set sib := lf ^^^ 1
  have hh1 : h1 ≤ 9 ∧ h1 + 1 = h ∧ half + half = 2 ^ h ∧ 2 ^ h ≤ 1024 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hN_le : htN ly ≤ 2 ^ h := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hlfPow : lf < 2 ^ h := lt_of_lt_of_le hlf hN_le
  have hsib_ne : sib ≠ lf := by
    intro heq
    have hbit := congrArg (fun x => x.testBit 0) heq
    simp [sib, Nat.testBit_xor] at hbit; omega
  have hsib_lt : sib < 1024 := by
    have : lf < 2 ^ 10 := by omega
    exact Nat.xor_lt_two_pow this (by decide : 1 < 2 ^ 10)
  have hsubC : HtSubtreeCode image := ⟨hc.htl, hc.hts, hc.rep⟩
  have hspOff : ∀ off : Nat, off ≤ 160 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hw_hts := hs_hts_sub ly h1 sp192 hh1.1
  have hhts_bnd : 2 * htsStepBound (htW ly - 1) h1 + 600 ≤ hsBodyStepBound ly ∧
      2 * htsCycBound (htW ly - 1) h1 + 600 ≤ hsBodyCycBound ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  obtain ⟨s1, hstPre, hs1pc, hs1_ra, hs1_8, hs1_9, hs1_10, hs1_11, hs1_18, hs1pr, hs1m⟩ :=
    hs_l012_pre_step hc.hs ly hly s hpc hro h27
  have hsubL := htSubtree_spec hsubC skSeed ly tree lf wdigs sib auth0 hly hlf hsib_ne hsib_lt hdigB
    h1 le_rfl 0 sp192 s1 (by omega) hsp8 (by omega) (by omega) hs1pc
    ((hs1pr .x2 (by simp)).trans hsp) hs1_10 hs1_11
    ((hs1pr .x20 (by simp)).trans h20) ((hs1pr .x21 (by simp)).trans h21)
    ((hs1pr .x22 (by simp)).trans h22) ((hs1pr .x23 (by simp)).trans h23)
    ((hs1pr .x24 (by simp)).trans h24) ((hs1pr .x25 (by simp)).trans h25)
    ((hs1pr .x26 (by simp)).trans h26)
    ⟨(hs1m _).trans hsk.1, (hs1m _).trans hsk.2⟩
    (fun c hc' => (hs1m _).trans (hdigs c hc'))
    ⟨(hs1m _).trans hauth0.1, (hs1m _).trans hauth0.2.1, (hs1m _).trans hauth0.2.2⟩
  have hrunL := SimRun.steps_then hstPre hsubL
  have hbindL := hrunL.bind
    (ideal₂ := fun lRes => do
      let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs sib auth0 h1 half
      let layerAuth := (if lf < half then lRes.2.1 else rAuth) ++ [if lf < half then rTop else lRes.1]
      let layerChs := (if lf < half then lRes.2.2 else rCh).getD []
      let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
      pure (s1Nd, restChs, layerAuth.drop 1, lRes.1, rTop))
    (m₂ := htsStepBound (htW ly - 1) h1 + 575)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = base + 0x25c#64 ∧ RegsPreserved hsBodyClob s t ∧
      MemEqOutside (hsBodyRange ly sp192) s t ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) res.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) res.2.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) res.2.2.1 ∧
      hsCurPair t sp192 res.2.2.2.1 res.2.2.2.2 ∧
      c2.steps ≤ htsStepBound (htW ly - 1) h1 + 575 ∧
      c2.cycles ≤ htsCycBound (htW ly - 1) h1 + 575)
    (fun s2 lRes _ hP2 _ => by
      obtain ⟨c2', ⟨hs2pc, hs2_10, hs2_11, hs2_12, hs2In, hs2Out, hs2pr1, hs2m1, _, _⟩, _, rfl⟩ := hP2
      have hs2pc' : s2.pc = base + 0x1d0#64 := by rw [hs2pc, hs1_ra]; decide
      have hs2m_s : MemEqOutside (htsRange sp192 h1 (decide (0 ≤ lf ∧ lf < 0 + half))) s s2 :=
        fun a ha => (hs2m1 a ha).trans (hs1m a)
      obtain ⟨hs2sk, hs2digs, hs2a0⟩ := hts_preserve_inputs hs2m_s (by omega) hly hsk hdigs hauth0
      have hs2_2 : s2.getReg .x2 = sp192 := (hs2pr1 .x2 (by decide)).trans ((hs1pr .x2 (by simp)).trans hsp)
      obtain ⟨s3, hstMid, hs3pc, hs3_ra, hs3_10, hs3_11, hs3pr2, hs3m2, hs3l0, hs3l1, hs3l2⟩ :=
        hs_l012_mid_step hc.hs hc.htl.st3 lRes.1 sp192 hsp8 hspHi s2 hs2pc' hs2_2 hs2_10 hs2_11 hs2_12
      have hs3_r : ∀ r, r ∉ hsBodyClob → s3.getReg r = s.getReg r := fun r hr => by
        have h1' : r ∉ [.x1, .x5, .x10, .x11, .x29, .x31] := by revert hr; cases r <;> decide
        have h2' : r ∉ callerClob := by revert hr; cases r <;> decide
        have h3' : r ∉ [.x1, .x5, .x8, .x9, .x10, .x11, .x18] := by revert hr; cases r <;> decide
        rw [hs3pr2 r h1', hs2pr1 r h2', hs1pr r h3']
      have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 h := (hs3pr2 .x8 (by simp)).trans ((hs2pr1 .x8 (by decide)).trans hs1_8)
      have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 h1 := (hs3pr2 .x9 (by simp)).trans ((hs2pr1 .x9 (by decide)).trans hs1_9)
      have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 half := (hs3pr2 .x18 (by simp)).trans ((hs2pr1 .x18 (by decide)).trans hs1_18)
      have hsubR := htSubtree_spec hsubC skSeed ly tree lf wdigs sib auth0 hly hlf hsib_ne hsib_lt hdigB
        h1 le_rfl half sp192 s3 (by omega) hsp8 (by omega) (by omega) hs3pc
        ((hs3_r .x2 (by decide)).trans hsp)
        (hs3_10.trans ((hs2pr1 .x9 (by decide)).trans hs1_9))
        (hs3_11.trans ((hs2pr1 .x18 (by decide)).trans hs1_18))
        ((hs3_r .x20 (by decide)).trans h20) ((hs3_r .x21 (by decide)).trans h21)
        ((hs3_r .x22 (by decide)).trans h22) ((hs3_r .x23 (by decide)).trans h23)
        ((hs3_r .x24 (by decide)).trans h24) ((hs3_r .x25 (by decide)).trans h25)
        ((hs3_r .x26 (by decide)).trans h26)
        (hs2sk.of_memEqOutside hs3m2 (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega))
        (hs2digs.of_memEqOutside hs3m2 (fun c hc' r hr => by simp at hr; subst hr; left; have hc22 : c < 22 := lt_of_lt_of_le hc' (htL_le_22 ly); rw [hts_wotsDigs_toNat c hc22]; omega))
        (hs2a0.of_memEqOutside hs3m2 (fun r hr => by simp at hr; subst hr; left; simp [ADDR_AUTH0]; omega)
          (fun r hr => by simp at hr; subst hr; left; simp [ADDR_AUTH0]; omega)
          (fun r hr => by simp at hr; subst hr; left; simp [ADDR_AUTH0]; omega))
      have hrunR := SimRun.steps_then hstMid hsubR
      have hbindR := hrunR.bind
        (ideal₂ := fun rRes =>
          let layerAuth := (if lf < half then lRes.2.1 else rRes.2.1) ++ [if lf < half then rRes.1 else lRes.1]
          let layerChs := (if lf < half then lRes.2.2 else rRes.2.2).getD []
          let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
          pure (s1Nd, restChs, layerAuth.drop 1, lRes.1, rRes.1))
        (m₂ := 560)
        (P₂ := fun _ _ _ t res c3 =>
          t.pc = base + 0x25c#64 ∧ RegsPreserved hsBodyClob s t ∧
          MemEqOutside (hsBodyRange ly sp192) s t ∧
          NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) res.1 ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) res.2.1 ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) res.2.2.1 ∧
          hsCurPair t sp192 res.2.2.2.1 res.2.2.2.2 ∧
          c3.steps ≤ 560 ∧ c3.cycles ≤ 560)
        (fun s4 rRes _ hP4 _ => by
          obtain ⟨c4', ⟨hs4pc, hs4_10, hs4_11, hs4_12, hs4In, hs4Out, hs4pr3, hs4m3, _, _⟩, _, rfl⟩ := hP4
          have hs4pc' : s4.pc = base + 0x1e4#64 := by rw [hs4pc, hs3_ra]; decide
          have hs4m_s : MemEqOutside (hsBodyRange ly sp192) s s4 :=
            (hs2m_s.sgWeaken (hw_hts _)).trans
            ((hs3m2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨(sp192.toNat + 104, sp192.toNat + 152), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, by omega⟩)).trans
              (hs4m3.sgWeaken (hw_hts _)))
          have hs4_r : ∀ r, r ∉ hsBodyClob → s4.getReg r = s.getReg r := fun r hr => by
            have hcc : r ∉ callerClob := by revert hr; cases r <;> decide
            rw [hs4pr3 r hcc, hs3_r r hr]
          have hs4_lTop : s4.getMem (sp192 + 104#64) = nodeLo0 lRes.1 ∧
              s4.getMem (sp192 + 112#64) = nodeLo1 lRes.1 ∧
              s4.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit lRes.1) := by
            have hcp : ∀ off : Nat, 104 ≤ off → off ≤ 120 → s4.getMem (sp192 + BitVec.ofNat 64 off) = s3.getMem (sp192 + BitVec.ofNat 64 off) :=
              fun off h1' h2' => hs4m3 _ (fun r hr => by
                rw [hspOff off (by omega)]
                cases hdec : decide (half ≤ lf ∧ lf < half + half) <;>
                  (rw [hdec] at hr; simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr)
                · rcases hr with rfl | rfl | rfl <;> omega
                · rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            exact ⟨(hcp 104 (by omega) (by omega)).trans hs3l0,
                   (hcp 112 (by omega) (by omega)).trans hs3l1,
                   (hcp 120 (by omega) (by omega)).trans hs3l2⟩
          obtain ⟨stT, s5, hstT, hstTLe, hs5pc, hs5pr4, hs5_19, hs5m4, hs5Top, hs5Cur⟩ :=
            hs_top_auth_store hc.hs hc.htl.st3 ly lf lRes.1 rRes.1 sp192 hly hlfPow hsp8 (by omega) hspHi s4 hs4pc'
              ((hs4_r .x2 (by decide)).trans hsp) ((hs4pr3 .x9 (by decide)).trans hs3_9)
              hs4_10 hs4_11 hs4_12 ((hs4pr3 .x18 (by decide)).trans hs3_18)
              ((hs4_r .x22 (by decide)).trans h22) hs4_lTop
          set layerAuth := (if lf < half then lRes.2.1 else rRes.2.1) ++ [if lf < half then rRes.1 else lRes.1]
          set layerChs := (if lf < half then lRes.2.2 else rRes.2.2).getD []
          have hs4_auth_ch : NodeArrayAt s4 ADDR_SG_AUTH h1 (if lf < half then lRes.2.1 else rRes.2.1) ∧
              layerChs.length = htL ly ∧ SgChainsInMem s4 layerChs := by
            by_cases hlt : lf < half
            · rw [if_pos hlt]
              obtain ⟨hA2, chs, hchEq, hchsLen, hC2⟩ := hs2In ⟨Nat.zero_le lf, by omega⟩
              have hnotR : ¬ (half ≤ lf ∧ lf < half + half) := by omega
              have hs4m2 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (sp192.toNat - (64 * h1 + 144), sp192.toNat), (sp192.toNat + 104, sp192.toNat + 128)] s2 s4 := by
                have hdecF : decide (half ≤ lf ∧ lf < half + half) = false := decide_eq_false hnotR
                rw [hdecF] at hs4m3
                exact (hs3m2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, by simp, le_rfl, le_rfl⟩)).trans
                  (hs4m3.sgWeaken (fun r hr => by
                    simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩))
              refine ⟨hA2.of_memEqOutside hs4m2 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl <;> (simp only [ADDR_SG_AUTH, BitVec.toNat_ofNat]; omega)), ?_, ?_⟩
              · simp [layerChs, hlt, hchEq, hchsLen]
              · simp only [layerChs, hlt, ↓reduceIte, hchEq, Option.getD_some]
                intro j hj
                have hj22 : j < 22 := lt_of_lt_of_le (by omega : j < htL ly) (htL_le_22 ly)
                exact (hC2 j hj).of_memEqOutside hs4m2
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
            · rw [if_neg hlt]
              obtain ⟨hA4, chs, hchEq, hchsLen, hC4⟩ := hs4In ⟨by omega, by omega⟩
              refine ⟨hA4, by simp [layerChs, hlt, hchEq, hchsLen], ?_⟩
              simp only [layerChs, hlt, ↓reduceIte, hchEq, Option.getD_some]; exact hC4
          have hs5_auth : NodeArrayAt s5 ADDR_SG_AUTH h layerAuth := by
            rw [← hh1.2.1]
            exact nodeArrayAt_append
              (hs4_auth_ch.1.of_memEqOutside hs5m4 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl <;> (right; simp [ADDR_SG_AUTH]; omega)))
              (nodeArrayAt_singleton hs5Top)
          have hchHi : htChainNarrOff ly + htL ly - 1 ≤ 133 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
          have hmkHi : htMerkleNarrOff ly + hsLayerMerkleLen ly ≤ 170 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
          have hs5_ro : RodataAt s5 :=
            hro.of_memEqOutside (hs4m_s.trans (hs5m4.sgWeaken (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨(0x5c600, 0x5cac0), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, by omega⟩
              · exact ⟨(sp192.toNat + 104, sp192.toNat + 152), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, le_rfl⟩)))
            (fun r hr => by
              simp only [hsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          obtain ⟨stC, s6, hstC, hstCLe, hs6pc, hs6pr5, hs6m5, hs6Mk⟩ :=
            hs2_copy_auth_spec hc.hs hc.htl.st3 ly layerAuth hly
              (by rw [List.length_append, List.length_singleton, hs4_auth_ch.1.1, hh1.2.1]) s5 hs5pc hs5_ro
              ((hs5pr4 .x8 (by simp)).trans ((hs4pr3 .x8 (by decide)).trans hs3_8)) hs5_19
              ((hs5pr4 .x27 (by simp)).trans ((hs4_r .x27 (by decide)).trans h27)) hs5_auth
          have hs6_s1i : s6.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs) := by
            have htn : (ADDR_WOTS_DIGS + 176#64).toNat = 0x1310 := by decide
            rw [hs6m5 _ (fun r hr => by simp at hr; subst hr; left; rw [htn]; omega),
                hs5m4 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (left; rw [htn]; omega)),
                hs4m_s _ (fun r hr => by
                  simp only [hsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [htn]; omega))]
            exact hs1i
          have hs6_chs : SgChainsInMem s6 layerChs := fun j hj =>
            ((hs4_auth_ch.2.2 j hj).of_memEqOutside hs5m4
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))).of_memEqOutside hs6m5
              (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
              (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
              (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          have hs6_ro : RodataAt s6 := hs5_ro.of_memEqOutside hs6m5 (fun r hr => by simp at hr; subst hr; simp only [hsLayerMerkleLen, hly, ↓reduceIte] at hmkHi; omega)
          obtain ⟨stS, t, hstS, hstSLe, htpc, htpr6, htm6, htS1, htChs⟩ :=
            hs2_split_chains_spec hc.hs hc.htl.st3 ly wdigs layerChs (by omega) hs4_auth_ch.2.1 s6 hs6pc hs6_ro hs6_s1i hs6_chs
              ((hs6pr5 .x20 (by simp)).trans ((hs5pr4 .x20 (by simp)).trans ((hs4_r .x20 (by decide)).trans h20)))
              ((hs6pr5 .x25 (by simp)).trans ((hs5pr4 .x25 (by simp)).trans ((hs4_r .x25 (by decide)).trans h25)))
              ((hs6pr5 .x27 (by simp)).trans ((hs5pr4 .x27 (by simp)).trans ((hs4_r .x27 (by decide)).trans h27)))
          have htm_s4 : MemEqOutside (hsBodyRange ly sp192) s4 t := by
            have hw5 : MemEqOutside (hsBodyRange ly sp192) s4 s5 := hs5m4.sgWeaken (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨(0x5c600, 0x5cac0), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, by omega⟩
              · exact ⟨(sp192.toNat + 104, sp192.toNat + 152), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, le_rfl⟩)
            have hw6 : MemEqOutside (hsBodyRange ly sp192) s5 s6 := hs6m5.sgWeaken (fun r hr => by
              simp at hr; subst hr
              exact ⟨(0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)),
                by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, by simp [hsLayerMerkleLen, hly]; omega⟩)
            have hwt : MemEqOutside (hsBodyRange ly sp192) s6 t := htm6.sgWeaken (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩
              · exact ⟨(0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩)
            exact hw5.trans (hw6.trans hwt)
          have htMk : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) (layerAuth.drop 1) := by
            simp only [hsLayerMerkleLen, hly, ↓reduceIte]
            have hdisj : htChainNarrOff ly + htL ly - 1 ≤ htMerkleNarrOff ly := by
              rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
            have hmkLo : 1 + ly + 1 ≤ htMerkleNarrOff ly := by
              rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
            exact hs6Mk.of_memEqOutside htm6 (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; simp only [hsLayerMerkleLen, hly, ↓reduceIte] at hmkHi; omega) (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; simp only [hsLayerMerkleLen, hly, ↓reduceIte] at hmkHi; omega))
          have htCur : hsCurPair t sp192 lRes.1 rRes.1 := by
            have hcp : ∀ off : Nat, 104 ≤ off → off ≤ 144 → t.getMem (sp192 + BitVec.ofNat 64 off) = s5.getMem (sp192 + BitVec.ofNat 64 off) :=
              fun off h1' h2' => by
                simp only [hsLayerMerkleLen, hly, ↓reduceIte] at hmkHi
                rw [htm6 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; rw [hspOff off (by omega)]; omega)),
                    hs6m5 _ (fun r hr => by simp at hr; subst hr; right; rw [hspOff off (by omega)]; omega)]
            exact ⟨⟨(hcp 104 (by omega) (by omega)).trans hs5Cur.1.1, (hcp 112 (by omega) (by omega)).trans hs5Cur.1.2.1, (hcp 120 (by omega) (by omega)).trans hs5Cur.1.2.2⟩,
                   ⟨(hcp 128 (by omega) (by omega)).trans hs5Cur.2.1, (hcp 136 (by omega) (by omega)).trans hs5Cur.2.2.1, (hcp 144 (by omega) (by omega)).trans hs5Cur.2.2.2⟩⟩
          refine (SimRun.of_steps_val ((splitStep1Chain ly wdigs layerChs).1, (splitStep1Chain ly wdigs layerChs).2, layerAuth.drop 1, lRes.1, rRes.1)
            ((hstT.trans hstC).trans hstS)).conseq (by omega) ?_
          rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
          refine ⟨htpc, ?_, hs4m_s.trans htm_s4, htS1, htChs, htMk, htCur, by dsimp only; omega, by dsimp only; omega⟩
          intro r hr
          have h6' : r ∉ [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x29, .x30, .x31] := by revert hr; cases r <;> decide
          have h5' : r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x29, .x30, .x31] := by revert hr; cases r <;> decide
          have h4' : r ∉ [.x5, .x6, .x10, .x11, .x12, .x19, .x29, .x31] := by revert hr; cases r <;> decide
          rw [htpr6 r h6', hs6pr5 r h5', hs5pr4 r h4', hs4_r r hr])
      apply hbindR.conseq (by omega)
      rintro t res c ⟨_, rRes, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
        ⟨htpc, htpr, htm, htS1, htChs, htMk, htCur, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨htpc, htpr, htm, htS1, htChs, htMk, htCur,
        by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩)
  apply hbindL.conseq (by omega)
  rintro t res c ⟨_, lRes, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
    ⟨htpc, htpr, htm, htS1, htChs, htMk, htCur, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨htpc, htpr, htm, htS1, htChs, htMk, htCur,
    by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩

/-! ### Body Specification for Layer `3` (`158..174`, `137..151`) -/

theorem hs_body_l3_spec {image : Image} (hc : HtSign2Code image)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (lf : Nat) (wdigs : WotsDigits) (sp192 : Word)
    (hlf : lf < 512) (hdigB : ∀ c < 22, wotsNat wdigs c ≤ 42)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x274#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hdigs : WotsDigsInMem s wdigs 22)
    (hs1i : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx 3 wdigs))
    (hsp : s.getReg .x2 = sp192) (h20 : s.getReg .x20 = 3#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h25 : s.getReg .x25 = 22#64)
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * 3)) :
    SimRun image s
      (do
        let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
        let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
        pure (s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node)))
      (hsBodyStepBound 3)
      (fun t res c =>
        t.pc = SG_PC_ht_sign + 0x25c#64 ∧
        RegsPreserved hsBodyClob s t ∧
        MemEqOutside (hsBodyRange 3 sp192) s t ∧
        NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 4)) res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff 3)) 21 res.2.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff 3)) 7 res.2.2.1 ∧
        c.steps ≤ hsBodyStepBound 3 ∧
        c.cycles ≤ hsBodyCycBound 3) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_ht_sign
  have hstA := symRun_reloc hsDoL3ArgSym hsIndepDoL3Arg (CodeAt.sub hc.hs 157 1 (by decide)) s hpc (by trivial)
  set s0 := hsDoL3ArgSym.res.st.toState s (hsDoL3ArgSym.res.pc.eval s + ((base + 0x274#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x278#64 := by
    rw [SymState.toState_pc]; dsimp only [hsDoL3ArgSym.res, E.eval]
    exact bv_reloc_off base 0x274#64 0x1004#64 0x278#64 (by decide)
  have hs0pr : RegsPreserved [.x10] s s0 := regsPreserved_of_sym hsPresDoL3Arg s _
  have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil hsMemDoL3Arg s _
  have hjal := sg_jal hc.hs 158 0xc85ff0ef#32 0x1ffc84#21 rfl rfl s0 hs0pc
  set s1 := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x1ffc84#21)
  have hs1pc : s1.pc = SG_PC_ht_leaf_skip := by dsimp only [s1, MachineState.setPC]; rw [hs0pc]; decide
  have hs1_ra : s1.getReg .x1 = base + 0x27c#64 := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0pc]; decide
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0m a]
  have hhlsC : HtLeafSkipCode image := ⟨by simpa [SG_PC_hout_nodem, SG_PC_run_chain] using hc.htl.rc, hc.hls,
    by simpa [SG_PC_hout_nodem, SG_PC_pis_starts] using hc.htl.ps, hc.htl.milli, hc.htl.hh⟩
  have hhls := htLeafSkip_spec hhlsC skSeed lf wdigs hlf hdigB sp192 hsp8 (by omega) (by omega) s1 hs1pc
    (by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0pr .x2 (by simp), hsp])
    (by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
        dsimp only [hsDoL3ArgSym.res, RegFile.get, E.eval]; exact h22)
    ⟨(hs1m _).trans hsk.1, (hs1m _).trans hsk.2⟩ (fun c hc' => (hs1m _).trans (hdigs c hc'))
  have hrunL := SimRun.steps_then (hstA.trans hjal) hhls
  have hbind := hrunL.bind
    (ideal₂ := fun layerChs =>
      let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
      pure (s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node)))
    (m₂ := 500)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = base + 0x25c#64 ∧ RegsPreserved hsBodyClob s t ∧
      MemEqOutside (hsBodyRange 3 sp192) s t ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 4)) res.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff 3)) 21 res.2.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff 3)) 7 res.2.2.1 ∧
      c2.steps ≤ 500 ∧ c2.cycles ≤ 500)
    (fun s2 layerChs _ hP2 _ => by
      obtain ⟨c2', ⟨hs2pc, hchLen, hs2chs, hs2pr1, hs2m1, _, _⟩, _, rfl⟩ := hP2
      have hs2pc' : s2.pc = base + 0x27c#64 := by rw [hs2pc, hs1_ra]; decide
      have hs2m_s : MemEqOutside (hlsRange sp192) s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
      have hs2_r : ∀ r, r ∉ callerClob → s2.getReg r = s.getReg r := fun r hr => by
        have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
        have hne10 : r ≠ .x10 := fun h => hr (h ▸ by decide)
        rw [hs2pr1 r hr]; dsimp only [s1]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs0pr r (by simp [hne10])]
      have hl3_2 : L3HeapInMem s2 l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
        ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hs2m_s
          (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))
          (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))
          (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))⟩⟩
      obtain ⟨s3, hstA3, hs3pc, hs3pr2, hs3m2, hs3Mk⟩ :=
        hs2_l3_auth_spec hc.hs hc.htl.st3 l3Heap lf hlf s2 hs2pc' hl3_2 ((hs2_r .x22 (by decide)).trans h22)
      have hs3_ro : RodataAt s3 :=
        (hro.of_memEqOutside hs2m_s (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)).of_memEqOutside
          hs3m2 (fun r hr => by simp at hr; subst hr; omega)
      have hs3_s1i : s3.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx 3 wdigs) := by
        have htn : (ADDR_WOTS_DIGS + 176#64).toNat = 0x1310 := by decide
        rw [hs3m2 _ (fun r hr => by simp at hr; subst hr; left; rw [htn]; omega),
            hs2m_s _ (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (rw [htn]; omega))]
        exact hs1i
      have hs3_chs : SgChainsInMem s3 layerChs := fun j hj =>
        (hs2chs j hj).of_memEqOutside hs3m2
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
      obtain ⟨stS, t, hstS, hstSLe, htpc, htpr3, htm3, htS1, htChs⟩ :=
        hs2_split_chains_spec hc.hs hc.htl.st3 3 wdigs layerChs (by decide) hchLen s3 hs3pc hs3_ro hs3_s1i hs3_chs
          ((hs3pr2 .x20 (by simp)).trans ((hs2_r .x20 (by decide)).trans h20))
          ((hs3pr2 .x25 (by simp)).trans ((hs2_r .x25 (by decide)).trans h25))
          ((hs3pr2 .x27 (by simp)).trans ((hs2_r .x27 (by decide)).trans h27))
      have htMk : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff 3)) 7 (l3Heap.authMid lf) :=
        hs3Mk.of_memEqOutside htm3 (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, htMerkleNarrOff]; omega) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, htChainNarrOff, htMerkleNarrOff, htL]; omega))
      have htm_s : MemEqOutside (hsBodyRange 3 sp192) s t :=
        (hs2m_s.sgWeaken (fun r hr => by
          simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact ⟨(0x1000, 0x1060), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩
          · exact ⟨(0x5c600, 0x5cac0), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by decide, le_rfl⟩
          · exact ⟨(sp192.toNat - 768, sp192.toNat), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, le_rfl⟩)).trans
        ((hs3m2.sgWeaken (fun r hr => by
          simp at hr; subst hr
          exact ⟨(0x2000 + 32 * htMerkleNarrOff 3, 0x2000 + 32 * (htMerkleNarrOff 3 + hsLayerMerkleLen 3)),
            by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by decide, by decide⟩)).trans
         (htm3.sgWeaken (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨(0x2000 + 32 * (1 + 3), 0x2000 + 32 * (1 + 3) + 24), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩
          · exact ⟨(0x2000 + 32 * htChainNarrOff 3, 0x2000 + 32 * (htChainNarrOff 3 + htL 3 - 1)), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩)))
      refine (SimRun.of_steps_val ((splitStep1Chain 3 wdigs layerChs).1, (splitStep1Chain 3 wdigs layerChs).2, l3Heap.authMid lf, (0 : Node), (0 : Node))
        (hstA3.trans hstS)).conseq (by omega) ?_
      rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
      refine ⟨htpc, ?_, htm_s, htS1, htChs, htMk, by dsimp only; omega, by dsimp only; omega⟩
      intro r hr
      have h3' : r ∉ [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x29, .x30, .x31] := by revert hr; cases r <;> decide
      have h2' : r ∉ [.x5, .x6, .x8, .x9, .x10, .x11, .x12, .x18, .x29, .x31] := by revert hr; cases r <;> decide
      have hcc : r ∉ callerClob := by revert hr; cases r <;> decide
      rw [htpr3 r h3', hs3pr2 r h2', hs2_r r hcc])
  apply hbind.conseq (by change (hsDoL3ArgSym.res.steps + 1 + 24800) + 500 ≤ 26000; dsimp only [hsDoL3ArgSym.res]; omega)
  rintro t res c ⟨_, layerChs, c1, c2, ⟨c1', ⟨_, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
    ⟨htpc, htpr, htm, htS1, htChs, htMk, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨htpc, htpr, htm, htS1, htChs, htMk,
    by change _ ≤ 26000; dsimp only [ExecCost.add, hsDoL3ArgSym.res] at *; omega,
    by change _ ≤ 150000; dsimp only [ExecCost.add, hsDoL3ArgSym.res, ORACLE_QUERY_RISCV_CYCLES] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgHs2Body
