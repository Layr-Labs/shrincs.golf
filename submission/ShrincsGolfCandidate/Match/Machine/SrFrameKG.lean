import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SrFrameSG
import ShrincsGolfCandidate.Match.Machine.MsSpecC
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.TreeFrameKG

/-! # Tree search: the frame of `ms_search` in the keygen image (`SrFrameKG.lean`)

Only the tree routine calls the search in keygen, and it reloads `s0 … s9` from its own frame right after the call: nothing
reads the `s7, s9` that the search leaves. The keygen `ms_search` shares its stores and loads with `ht_leaf`:
`addi sp, sp, -144 ; jal t4, KG_save` (`sd s10` then the ten `leafSave` slots, `jr t4`) at the entry, and
`addi t0, sp, 144 ; ld s10, 88(sp)` falling into `KG_restore` (the ten slots, `mv sp, t0`, `ret`) at the exit.
Words 14 to 345 are those of sign, at words 2 to 333 of `CODE_KG_ms_search`, so the proofs of the body hold on the base
`KG_B_ms_search`, 12 words before the entry `KG_PC_ms_search`.

The body is proved against a frame that holds every register of the caller (`Sav`). Here it holds those of `fkK s`: the
caller `s` with `s7, s9` read from their slots, which nobody wrote. The exit gives back what it reloads, and the routine
meets `MsSpecC msKG` (`SrTopEnd`). -/

namespace ShrincsGolfCandidate.S2769.Machine

/-- Where word 0 of `ms_search` would be in the keygen image: the base of the proofs of its body, 12 words before its entry. -/
abbrev KG_B_ms_search : BitVec 64 := KG_PC_ms_search - 48#64

namespace Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem searchAt_kg : SearchAt keygenImage KG_B_ms_search := by
  have h := CodeAt.sub codeAt_KG_ms_search 2 332 (by decide +kernel)
  rw [show (CODE_KG_ms_search.drop 2).take 332 = (CODE_ms_search.drop 14).take 332 from by decide +kernel] at h
  refine ⟨?_⟩
  rw [show ad KG_B_ms_search 14 = KG_PC_ms_search + BitVec.ofNat 64 (4 * 2) from by decide]
  exact h

end Sr

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block kEk := symRun {} ((CODE_KG_save.drop 0).take 11) 0x1000#64 30
shrincs_block kXk := symRun {} ((CODE_KG_ms_search.drop 334).take 2) 0x1000#64 30
shrincs_block kXq := symRun {} ((CODE_KG_restore.drop 0).take 11) 0x1000#64 30

/-- The slots that the shared save block writes for `ms_search`: `s10`, then those of `leafSave`. -/
def kgL : List (Reg × Nat) := [(Reg.x26, 88), (.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x24, 72), (.x27, 96)]

theorem kE_w0 : CODE_KG_ms_search[0]? = some 0xf7010113#32 := by decide +kernel
theorem kE_w1 : CODE_KG_ms_search[1]? = some 0xfcdffeef#32 := by decide +kernel
theorem kE_d0 : decodeInstruction 0xf7010113#32 = some (.base (.ADDI .x2 .x2 0xf70#12)) := rfl
theorem kE_d1 : decodeInstruction 0xfcdffeef#32 = some (.base (.JAL .x29 2097100#21)) := rfl
theorem kE_pc0 : KG_PC_ms_search = KG_PC_ms_search + BitVec.ofNat 64 (4 * 0) := by decide +kernel
theorem kE_pc1 : KG_PC_ms_search + 4#64 = KG_PC_ms_search + BitVec.ofNat 64 (4 * 1) := by decide +kernel
theorem kE_pc2 : KG_PC_ms_search + BitVec.ofNat 64 (4 * 1) + signExtend21 2097100#21 = KG_PC_save + BitVec.ofNat 64 (4 * 0) := by
  decide +kernel
theorem kE_pc3 : KG_PC_ms_search + BitVec.ofNat 64 (4 * 1) + 4#64 = ad KG_B_ms_search 14 := by decide +kernel
theorem kE_pc4 : ad KG_B_ms_search 14 &&& ~~~1#64 = ad KG_B_ms_search 14 := by decide +kernel
theorem kX_pc0 : ad KG_B_ms_search 346 = KG_PC_ms_search + BitVec.ofNat 64 (4 * 334) := by decide +kernel
theorem kX_pc1 : KG_PC_ms_search + BitVec.ofNat 64 (4 * 336) = KG_PC_restore + BitVec.ofNat 64 (4 * 0) := by decide +kernel

/-- The caller as the frame of keygen holds it: `s7, s9` are not saved, so they read as what their slots held. -/
def fkK (s : MachineState) : MachineState := { s with regs := fun r => match r with
    | .x23 => s.getMem (s.getReg .x2 + 18446744073709551536#64)
    | .x25 => s.getMem (s.getReg .x2 + 18446744073709551552#64)
    | r => s.regs r }

/-- The entry in keygen: `addi sp, sp, -144 ; jal t4, KG_save`, the eleven stores, `jr t4`: 14 steps to word 14. -/
theorem tEk (s : MachineState) (F : Nat) (hpc : s.pc = KG_PC_ms_search) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 144))
    (hF8 : F % 8 = 0) (hFhi : F + 144 ≤ MEMORY_BYTES) :
    ∃ t, Stp keygenImage KG_B_ms_search 14 14 [.x2, .x29] s t ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ a, (∀ p ∈ kgL, a ≠ BitVec.ofNat 64 (F + p.2)) → t.getMem a = s.getMem a) ∧
      ∀ p ∈ kgL, t.getMem (BitVec.ofNat 64 (F + p.2)) = s.getReg p.1 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hf0 : fetch keygenImage s = some (.base (.ADDI .x2 .x2 0xf70#12)) := by
    rw [CodeAt.fetch_at codeAt_KG_ms_search 0 0xf7010113#32 kE_w0 s (hpc.trans kE_pc0), kE_d0]
  have st0 := SgSave.sv_addi hf0
  set s1 := (s.setReg .x2 (s.getReg .x2 + signExtend12 0xf70#12)).setPC (s.pc + 4#64) with hs1
  have s1pc : s1.pc = KG_PC_ms_search + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]; try exact kE_pc1
  have s1sp : s1.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact SgSave.sp_sub 144 _ hsp (by decide) (by decide) (by omega)
  have s1r : ∀ r, r ≠ .x2 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have s1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hf1 : fetch keygenImage s1 = some (.base (.JAL .x29 2097100#21)) := by
    rw [CodeAt.fetch_at codeAt_KG_ms_search 1 0xfcdffeef#32 kE_w1 s1 s1pc, kE_d1]
  have st1 := SgSave.sv_jal hf1
  set s2 := (s1.setReg .x29 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 2097100#21) with hs2
  have s2pc : s2.pc = KG_PC_save + BitVec.ofNat 64 (4 * 0) := by
    change s1.pc + signExtend21 2097100#21 = _; rw [s1pc]; exact kE_pc2
  have s2sp : s2.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), s1sp]
  have s2t : s2.getReg .x29 = ad KG_B_ms_search 14 := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), s1pc]; exact kE_pc3
  have s2r : ∀ r, r ≠ .x2 → r ≠ .x29 → s2.getReg r = s.getReg r := fun r hr h29 => by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h29), s1r r hr]
  have s2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, s1m]
  have st2 := symRun_reloc kEk rfl (CodeAt.sub codeAt_KG_save 0 11 (by decide +kernel)) s2 s2pc (by
    simp only [Result.obligs, kEk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, s2sp]
    oblw)
  set s3 := kEk.res.st.toState s2 _ with hs3
  have s3r : ∀ r, s3.getReg r = s2.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s2 _ r (by simp)
  have s3pc : s3.pc = KG_PC_save + BitVec.ofNat 64 (4 * 11) := by
    rw [hs3, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [kEk.res, E.eval])
  have hf3 : fetch keygenImage s3 = some (.base (.JALR .x0 .x29 0#12)) := by
    rw [CodeAt.fetch_at codeAt_KG_save 11 0x000e8067#32 TreeT.kgS_w11 s3 s3pc, TreeT.kgS_d11]
  have st3 := SgSave.sv_jr hf3
  have mo : ∀ a, (∀ p ∈ kgL, a ≠ BitVec.ofNat 64 (F + p.2)) → s3.getMem a = s2.getMem a := fun a ha => by
    rw [hs3, SymState.toState_getMem]
    refine memEval_eq_of_ne s2 _ a (fun kv hkv => ?_)
    simp only [kEk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    simp only [kgL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ha
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, s2sp, bv_ofNat_add, BitVec.add_zero] <;> first | exact ha.1 | exact ha.2.1 | exact ha.2.2.1 | exact ha.2.2.2.1 | exact ha.2.2.2.2.1 | exact ha.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.2.2.2
  have sv : ∀ p ∈ kgL, s3.getMem (BitVec.ofNat 64 (F + p.2)) = s2.getReg p.1 := by
    simp only [kgL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hs3, SymState.toState_getMem, kEk.res, memEval, Addr.eval, E.eval, s2sp, bv_ofNat_add, ↓reduceIte] <;> memw
  clear_value s3 s2 s1
  refine ⟨s3.setPC (s3.getReg .x29 &&& ~~~1#64), ⟨((st0.trans st1).trans st2).trans st3, ?_, fun r hr => ?_⟩, ?_, fun a ha => ?_, fun p hp => ?_⟩
  · show s3.getReg .x29 &&& ~~~1#64 = _
    rw [s3r, s2t]; exact kE_pc4
  · rw [MachineState.getReg_setPC, s3r]
    exact s2r r (fun h => hr (by rw [h]; decide)) (fun h => hr (by rw [h]; decide))
  · rw [MachineState.getReg_setPC, s3r, s2sp]
  · rw [MachineState.getMem_setPC, mo a ha, s2m]
  · rw [MachineState.getMem_setPC, sv p hp]
    simp only [kgL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact s2r _ (by decide) (by decide)

/-- The exit in keygen: `addi t0, sp, 144 ; ld s10, 88(sp)`, the ten loads and `mv sp, t0` of `KG_restore`, `ret`. -/
theorem tXk (u : MachineState) (F : Nat) (hpc : u.pc = ad KG_B_ms_search 346) (hsp : u.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 144 ≤ MEMORY_BYTES) :
    ∃ v, Steps keygenImage u 14 14 v ∧ v.pc = u.getMem (BitVec.ofNat 64 (F + 0)) &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x26, .x27] u v ∧ v.getReg .x2 = BitVec.ofNat 64 (F + 144) ∧
      (∀ p ∈ kgL, v.getReg p.1 = u.getMem (BitVec.ofNat 64 (F + p.2))) ∧ ∀ a, v.getMem a = u.getMem a := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have r1 := symRun_reloc kXk rfl (CodeAt.sub codeAt_KG_ms_search 334 2 (by decide +kernel)) u (hpc.trans kX_pc0) (by
    simp only [Result.obligs, kXk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]
    oblw)
  set w := kXk.res.st.toState u _ with hw
  have wr : RegsPreserved [.x5, .x26] u w := SymState.regsPreserved rfl u _
  have wm : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have w2 : w.getReg .x2 = BitVec.ofNat 64 F := (wr .x2 (by decide)).trans hsp
  have w5 : w.getReg .x5 = BitVec.ofNat 64 (F + 144) := by
    rw [hw, SymState.toState_getReg]; dsimp only [kXk.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 144
  have w26 : w.getReg .x26 = u.getMem (u.getReg .x2 + BitVec.ofNat 64 88) := by
    rw [hw, SymState.toState_getReg]; simp [kXk.res, RegFile.get, E.eval, BinOp.eval]
  rw [hsp, bv_ofNat_add] at w26
  have wp : w.pc = KG_PC_restore + BitVec.ofNat 64 (4 * 0) := by
    rw [hw, SymState.toState_pc]
    exact (bv_reloc_off _ _ _ (BitVec.ofNat 64 (4 * 336)) (by simp only [kXk.res, E.eval]; try decide)).trans kX_pc1
  have r2 := symRun_reloc kXq rfl (CodeAt.sub codeAt_KG_restore 0 11 (by decide +kernel)) w wp (by
    simp only [Result.obligs, kXq.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, w2]
    oblw)
  set v := kXq.res.st.toState w _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27] w v := SymState.regsPreserved rfl w _
  have vm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have vp : v.pc = KG_PC_restore + BitVec.ofNat 64 (4 * 11) := by
    rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [kXq.res, E.eval])
  have r3 := Steps.of_ret codeAt_KG_restore 11 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = w.getMem (w.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = u.getMem (BitVec.ofNat 64 (F + o)) := by
    intro r o h; rw [h, w2, wm, bv_ofNat_add]
  have g1 : v.getReg .x1 = u.getMem (BitVec.ofNat 64 (F + 0)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = u.getMem (BitVec.ofNat 64 (F + 8)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = u.getMem (BitVec.ofNat 64 (F + 16)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = u.getMem (BitVec.ofNat 64 (F + 24)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = u.getMem (BitVec.ofNat 64 (F + 32)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = u.getMem (BitVec.ofNat 64 (F + 40)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = u.getMem (BitVec.ofNat 64 (F + 48)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = u.getMem (BitVec.ofNat 64 (F + 56)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = u.getMem (BitVec.ofNat 64 (F + 72)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g27 : v.getReg .x27 = u.getMem (BitVec.ofNat 64 (F + 96)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval])
  have g26 : v.getReg .x26 = u.getMem (BitVec.ofNat 64 (F + 88)) := (vr .x26 (by decide)).trans w26
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 144) := by
    rw [← w5, hv, SymState.toState_getReg]; simp [kXq.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v w
  refine ⟨_, (r1.trans r2).trans r3, ?_, fun r hr => ?_, ?_, ?_, fun a => ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _
    rw [g1]
  · rw [MachineState.getReg_setPC, vr r (by revert hr; cases r <;> decide), wr r (by revert hr; cases r <;> decide)]
  · rw [MachineState.getReg_setPC, g2]
  · simp only [kgL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC]
    exact ⟨g26, g1, g8, g9, g18, g19, g20, g21, g22, g24, g27⟩
  · rw [MachineState.getMem_setPC, vm, wm]

variable {T : Tab}

theorem kgL_lt : ∀ p ∈ kgL, p.2 < 104 ∧ p.2 ≠ 64 ∧ p.2 ≠ 80 := by decide

/-- **The entry in keygen**: 18 steps to word 18 (`tEk`, then `tEs`), then `entryR`. The frame holds `fkK s`. -/
theorem frameIn_kg : FrameIn fkK keygenImage KG_B_ms_search KG_PC_ms_search 18 := fun T s hT hpc P => by
  obtain ⟨F8, F0, F1⟩ := hT.F
  obtain ⟨b8, b1⟩ := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hi := P.hi
  obtain ⟨t1, h1, p2, o0, sv0⟩ := tEk s T.F hpc P.sp F8 (by omega)
  have q104 : t1.getReg .x2 + 104#64 = BitVec.ofNat 64 (T.F + 104) := by rw [p2]; exact ad8 _ _
  obtain ⟨t, h2, g9, g18, g19, m2⟩ := tEs searchAt_kg t1 h1.pc (by rw [q104]; exact ok (by omega) (by omega))
  have m : ∀ a, a ≠ BitVec.ofNat 64 (T.F + 104) → t.getMem a = t1.getMem a := fun a ha => by rw [m2 a, q104, if_neg ha]
  have o1 : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    simp only at h0
    have n104 : a ≠ BitVec.ofNat 64 (T.F + 104) := fun e => by
      subst e; simp only [BitVec.toNat_ofNat, Nat.reducePow] at h0; omega
    rw [m a n104]
    refine o0 a fun p hp e => ?_
    have := (kgL_lt p hp).1
    subst e; simp only [BitVec.toNat_ofNat, Nat.reducePow] at h0; omega
  have ns : ∀ d, d < 104 → (∀ p ∈ kgL, p.2 ≠ d) → t.getMem (BitVec.ofNat 64 (T.F + d)) = s.getMem (BitVec.ofNat 64 (T.F + d)) := fun d hd hn => by
    rw [m _ (ne' (by omega) (by omega) (by omega))]
    exact o0 _ fun p hp => ne' (by omega) (by have := (kgL_lt p hp).1; omega) (by have := hn p hp; omega)
  have sv : Sav T (fkK s) t := by
    have gt : ∀ d, d < 104 → gm t (T.F + d) = gm t1 (T.F + d) := fun d hd => m _ (ne' (by omega) (by omega) (by omega))
    have k64 : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 (T.F + 64) := spk P.sp (by omega) rfl (by decide)
    have k80 : s.getReg .x2 + 18446744073709551552#64 = BitVec.ofNat 64 (T.F + 80) := spk P.sp (by omega) rfl (by decide)
    refine ⟨?_, ?_⟩
    · show t.getMem _ = _; rw [m2, q104, if_pos rfl, h1.keep .x10, P.a0]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp only [kgL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at sv0
      obtain ⟨l26, l1, l8, l9, l18, l19, l20, l21, l22, l24, l27⟩ := sv0
      refine ⟨(gt 0 (by decide)).trans l1, (gt 8 (by decide)).trans l8, (gt 16 (by decide)).trans l9, (gt 24 (by decide)).trans l18,
        (gt 32 (by decide)).trans l19, (gt 40 (by decide)).trans l20, (gt 48 (by decide)).trans l21, (gt 56 (by decide)).trans l22, ?_,
        (gt 72 (by decide)).trans l24, ?_, (gt 88 (by decide)).trans l26, (gt 96 (by decide)).trans l27⟩
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551536#64)
        rw [k64]; exact ns 64 (by decide) fun p hp => (kgL_lt p hp).2.1
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551552#64)
        rw [k80]; exact ns 80 (by decide) fun p hp => (kgL_lt p hp).2.2
  exact entryR searchAt_kg hT P (h1.trans h2 ([.x2, .x9, .x18, .x19] ++ [.x29])) ((h2.keep .x2).trans p2) (g9.trans (h1.keep .x10)) (g18.trans (h1.keep .x12)) (g19.trans (h1.keep .x11)) o1 sv

theorem clob_splitK : ∀ r ∈ Reg.x2 :: allClob, r ∈ msKG ∨ r ∈ [Reg.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x26, .x27] := by decide

/-- **The exit in keygen**: 14 steps (`tXk`). The caller gets back every register but `s7, s9`. -/
theorem frameOut_kg : FrameOut fkK msKG keygenImage KG_B_ms_search 14 := fun T s u hT hs S hu g hpc => by
  obtain ⟨F8, F0, F1⟩ := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨v, st, vp, vr, v2, vl, vm⟩ := tXk u T.F hpc hu F8 (by omega)
  simp only [kgL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at vl
  obtain ⟨l26, l1, l8, l9, l18, l19, l20, l21, l22, l24, l27⟩ := vl
  refine ⟨v, st, ?_, fun r hr => ?_, vr .x10 (by decide), vm⟩
  · rw [vp]; exact congrArg (· &&& ~~~1#64) (S.2 (0, .x1) (by simp))
  · by_cases hk : r ∈ [Reg.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x26, .x27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [v2, hs]
      · exact absurd (by decide) hr
      · exact l8.trans (S.2 (8, .x8) (by simp))
      · exact l9.trans (S.2 (16, .x9) (by simp))
      · exact l18.trans (S.2 (24, .x18) (by simp))
      · exact absurd (by decide) hr
      · exact absurd (by decide) hr
      · exact absurd (by decide) hr
      · exact absurd (by decide) hr
      · exact absurd (by decide) hr
      · exact l26.trans (S.2 (88, .x26) (by simp))
      · exact l27.trans (S.2 (96, .x27) (by simp))
    · have h5 : r ≠ .x5 := fun h => hr (by rw [h]; decide)
      rw [vr r fun h => (List.mem_cons.1 h).elim h5 hk]
      exact g r fun h => (clob_splitK r h).elim hr hk

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
