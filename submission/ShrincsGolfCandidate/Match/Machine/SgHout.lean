import ShrincsGolfCandidate.Match.Machine.Hash

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! The signer uses x12 from the hash call as the output pointer.
The low six bits of x7 select the radix, including x7 = 135 in the division tail. -/
namespace SignOut

def reduceCode : List (BitVec 32) := [
  0x00800393#32, 0x08700293#32, 0x00063503#32, 0x00863583#32, 0x01063303#32, 0x02537333#32, 0x007595b3#32, 0x0075d5b3#32, 0x407002b3#32, 0x005312b3#32,
  0x0055e5b3#32, 0x00735633#32, 0x00008067#32
]

private def hCoreBlk : List (BitVec 32) := (reduceCode.drop 1).take 11
shrincs_block hCoreSym := symRun {} hCoreBlk 0x1000#64 20
private theorem hCoreIndep : allPcIndep hCoreBlk = true := rfl
private theorem hCorePres : regFilePreserved houtNodeC1Clob hCoreSym.res.st.regs = true := rfl
private theorem hCoreMemNil : hCoreSym.res.st.mem = [] := rfl

private theorem houtCore_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base reduceCode) (s : MachineState) (hpc : s.pc = base + 4#64)
    (hgp : s.getReg .x12 = ADDR_HOUT)
    (sh : Nat) (hsh : s.getReg .x7 = BitVec.ofNat 64 sh)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = ans.extractLsb' 0 64 ∧
      t.getReg .x11 = (((ans.extractLsb' 64 64) <<< ((BitVec.ofNat 64 sh).toNat % 64)) >>> ((BitVec.ofNat 64 sh).toNat % 64)) |||
        ((rv64_remu (ans.extractLsb' 128 64) 135#64) <<< ((0#64 - BitVec.ofNat 64 sh).toNat % 64)) ∧
      t.getReg .x12 = (rv64_remu (ans.extractLsb' 128 64) 135#64) >>> ((BitVec.ofNat 64 sh).toNat % 64) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + 4#64) hCoreBlk := by
    simpa [hCoreBlk] using CodeAt.sub hcode 1 11 (by decide)
  have hobl : hCoreSym.res.obligsSafe s := by
    simp only [Result.obligsSafe, hCoreSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp]; decide
  have hst := symRun_safe_reloc hCoreSym hCoreIndep hsub s hpc hobl
  set u := hCoreSym.res.st.toState s (hCoreSym.res.pc.eval s + ((base + 4#64) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, hCoreSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := SafeSteps.of_ret hcode 12 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hCorePres s _
  refine ⟨_, SafeSteps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hCoreSym.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT, hm0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hCoreSym.res, RegFile.get,
      E.eval, BinOp.eval, hgp, hsh]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< ((BitVec.ofNat 64 sh).toNat % 64)) >>> ((BitVec.ofNat 64 sh).toNat % 64)) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 135#64) <<< ((0#64 - BitVec.ofNat 64 sh).toNat % 64))) = _
    rw [hm8, hm16]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hCoreSym.res, RegFile.get,
      E.eval, BinOp.eval, hgp, hsh]
    change (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 135#64) >>> ((BitVec.ofNat 64 sh).toNat % 64) = _
    rw [hm16]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hCoreMemNil s _ a

theorem houtCore_spec {image : Image} {base : Word}
    (hcode : CodeAt image base reduceCode) (s : MachineState)
    (hpc : s.pc = base + 4#64) (hgp : s.getReg .x12 = ADDR_HOUT)
    (sh : Nat) (hsh : s.getReg .x7 = BitVec.ofNat 64 sh)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = ans.extractLsb' 0 64 ∧
      t.getReg .x11 = (((ans.extractLsb' 64 64) <<< ((BitVec.ofNat 64 sh).toNat % 64)) >>> ((BitVec.ofNat 64 sh).toNat % 64)) |||
        ((rv64_remu (ans.extractLsb' 128 64) 135#64) <<< ((0#64 - BitVec.ofNat 64 sh).toNat % 64)) ∧
      t.getReg .x12 = (rv64_remu (ans.extractLsb' 128 64) 135#64) >>> ((BitVec.ofNat 64 sh).toNat % 64) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hs, h⟩ := houtCore_spec_safe hcode s hpc hgp sh hsh ans hm0 hm8 hm16
  exact ⟨t, hs.toSteps, h⟩

theorem houtCore_chain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base reduceCode) (s : MachineState) (hpc : s.pc = base + 4#64)
    (hgp : s.getReg .x12 = ADDR_HOUT) (h5 : s.getReg .x7 = 7#64)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, st, p, v0, v1, v2, hr, hm⟩ := houtCore_spec hcode s hpc hgp 7 h5 ans hm0 hm8 hm16
  obtain ⟨hp0, hp1, hp2⟩ := chainNodeOf_parts ans
  have h7 : (BitVec.ofNat 64 7).toNat % 64 = 7 := rfl
  have h57 : (0#64 - BitVec.ofNat 64 7).toNat % 64 = 57 := rfl
  refine ⟨t, st, p, v0.trans hp0.symm, ?_, ?_, hr, hm⟩
  · rw [v1, h7, h57]; exact hp1.symm
  · rw [v2, h7]; exact hp2.symm

private def hnm0Blk : List (BitVec 32) := reduceCode.take 1
shrincs_block hnm0Sym := symRun {} hnm0Blk 0x1000#64 4
private theorem hnm0Indep : allPcIndep hnm0Blk = true := rfl
private theorem hnm0Pres : regFilePreserved houtNodeC1Clob hnm0Sym.res.st.regs = true := rfl
private theorem hnm0MemNil : hnm0Sym.res.st.mem = [] := rfl

theorem houtNodeM_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base reduceCode) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x12 = ADDR_HOUT)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps image s 13 16 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image base hnm0Blk := by simpa [hnm0Blk] using CodeAt.sub hcode 0 1 (by decide)
  have hst0 := symRun_safe_reloc hnm0Sym hnm0Indep hsub0 s hpc (by simp [Result.obligsSafe, hnm0Sym.res, Oblig.allSafe])
  set u := hnm0Sym.res.st.toState s (hnm0Sym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + 4#64 := by
    simp only [hu, SymState.toState_pc, hnm0Sym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs0 : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnm0Pres s _
  have hmem0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil hnm0MemNil s _
  have hu5 : u.getReg .x7 = 8#64 := by simp [hu, hnm0Sym.res, RegFile.get, E.eval]
  obtain ⟨t, st2, tp, v0, v1, v2, hregs2, hmem2⟩ := houtCore_spec_safe hcode u hupc
    (show u.getReg .x12 = ADDR_HOUT from hgp) 8 hu5 ans ((hmem0 _).trans hm0) ((hmem0 _).trans hm8) ((hmem0 _).trans hm16)
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  have h8 : (BitVec.ofNat 64 8).toNat % 64 = 8 := rfl
  have h56 : (0#64 - BitVec.ofNat 64 8).toNat % 64 = 56 := rfl
  have hhi0 : (rv64_remu (ans.extractLsb' 128 64) 135#64) >>> 8 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rv64_remu_toNat _ _ (by decide)]
    have hlt : (ans.extractLsb' 128 64).toNat % (135#64 : Word).toNat < 256 :=
      lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    simpa using Nat.div_eq_of_lt hlt
  refine ⟨t, SafeSteps.of_eq (hst0.trans st2) rfl rfl, ?_, v0.trans hp0.symm, ?_, ?_,
    hregs0.trans hregs2 (fun _ h => h) (fun _ h => h), fun a => (hmem2 a).trans (hmem0 a)⟩
  · rw [tp, hregs0 .x1 (by decide)]
  · rw [v1, h8, h56]; exact hp1.symm
  · rw [v2, h8, hhi0, hp2]

end SignOut
end ShrincsGolfCandidate.S2769.Machine
