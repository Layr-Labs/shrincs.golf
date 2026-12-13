import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed

section E1SrLazyHash

/-! # Tree search, part 3: `ms_hjoin` and `ms_htip` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img (CallAt)

set_option maxRecDepth 8000

shrincs_block hS := symRun {} ((CODE_ms_hjoin.drop 0).take 1) 0x1000#64 1
shrincs_block hJ := symRun {} ((CODE_ms_hjoin.drop 1).take 10) 0x1000#64 10
shrincs_block hR := symRun {} ((CODE_ms_hjoin.drop 13).take 1) 0x1000#64 1
shrincs_block hT' := symRun {} ((CODE_ms_htip.drop 1).take 10) 0x1000#64 10
shrincs_block hU := symRun {} ((CODE_ms_htip.drop 11).take 5) 0x1000#64 5
shrincs_block hV := symRun {} ((CODE_ms_htip.drop 16).take 4) 0x1000#64 4
shrincs_block hW := symRun {} ((CODE_ms_htip.drop 20).take 1) 0x1000#64 1

variable {image : Image} {b : Word} {T : Tab}

private theorem eitherHout {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodem ∨ CodeAt image base SignOut.reduceCode) (s : MachineState) (hpc : s.pc = base)
    (hp : s.getReg .x12 = 0x1040#64) (ans : BitVec 256)
    (hm0 : s.getMem 0x1040#64 = ans.extractLsb' 0 64)
    (hm8 : s.getMem (0x1040#64 + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (0x1040#64 + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps image s 13 16 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a)  := by
  rcases hcode with hh | hh
  · exact houtNodeM_spec_safe hh s hpc ans hm0 hm8 hm16
  · exact SignOut.houtNodeM_spec_safe hh s hpc hp ans hm0 hm8 hm16

theorem call_step_safe {image : Image} {at_ tgt : Word} (hc : CallAt image at_ tgt) (s : MachineState) (hpc : s.pc = at_) :
    ∃ u, SafeSteps image s 1 1 u ∧ u.pc = tgt ∧ u.getReg .x1 &&& ~~~1#64 = at_ + 4#64 ∧ RegsPreserved [.x1] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  obtain ⟨w, off, hcode, hdec, hadd⟩ := hc
  refine ⟨_, SafeSteps.of_jal_ra ((hcode.fetch s hpc).trans hdec), by change s.pc + signExtend21 off = tgt; rw [hpc]; exact hadd,
    by rw [jal_getReg_x1, hpc]; exact bv_ret_align hcode 1, fun r hr => ?_, fun _ => rfl⟩
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; exact hr (by simp))]

theorem adad (b : Word) (i j : Nat) : b + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j) = ad b (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

/-- A call at instruction `j` of a routine at `ad b i`. -/
theorem callAt {code : List (BitVec 32)} {i : Nat} (hc : CodeAt image (ad b i) code) (j k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (code.drop j).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (ho : BitVec.ofNat 64 (4 * (i + j)) + signExtend21 off = BitVec.ofNat 64 (4 * k))
    (hl : j + 1 ≤ code.length) : CallAt image (ad b (i + j)) (ad b k) := by
  refine ⟨w, off, ?_, hd, by rw [BitVec.add_assoc, ho]⟩
  have := CodeAt.sub hc j 1 hl
  rwa [hw, adad] at this

theorem ofN {x k : Nat} : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := (BitVec.ofNat_add _ _).symm

theorem shl_split (n i : Nat) : ((BitVec.ofNat 64 n <<< 17 + BitVec.ofNat 64 i) <<< 16 : Word) = BitVec.ofNat 64 n <<< 33 + BitVec.ofNat 64 i <<< 16 := by
  have sh : ∀ (a k : Nat), (BitVec.ofNat 64 a <<< k : Word) = BitVec.ofNat 64 (2 ^ k * a) := fun a k => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]
  simp only [sh, bv_ofNat_add]
  congr 1; ring

/-- Registers that the hash routines change. -/
def hCl : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- The common tail: call `hash_merge_m`, call `hout_nodem`, return to the saved address. `p`: instruction of the first call. -/
theorem tail_spec (hb : SrAt image b) (hT : TabOK T) {p : Nat} (c1 : CallAt image (ad b p) (ad b 656)) (c2 : CallAt image (ad b (p + 1)) (ad b 643))
    (hc : CodeAt image (ad b (p + 2)) ((CODE_ms_hjoin.drop 13).take 2)) (s : MachineState) (hpc : s.pc = ad b p) {ra : Word} (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F)
    (hra : s.getMem (BitVec.ofNat 64 (T.F + 120)) = ra) {q : Node → Node → Query} {x y : Node} (hq : IsAsk q (s.getReg .x10) (s.getReg .x11))
    (hx : s.getReg .x12 = nodeLo0 x ∧ s.getReg .x13 = nodeLo1 x ∧ s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit x))
    (hy : s.getReg .x15 = nodeLo0 y ∧ s.getReg .x16 = nodeLo1 y ∧ s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit y)) :
    AmtSafe image s (hQuery (q x y)) 39 fun t a _ m => m = 1 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved (.x1 :: hCl) s t ∧ MemEqOutside [(0x1000, 0x1060)] s t := by
  obtain ⟨kind, layer, w, i1, i2, st, h1, h2, h3⟩ := hq
  rw [h3]
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t1, a1, p1, r1, k1, m1⟩ := call_step_safe c1 s hpc
  have g : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => k1 r (by simpa using hr)
  have H := hashMergePacket_safe hb.merge t1 p1 kind layer w i1 i2 st x y ((g _ (by decide)).trans h1) ((g _ (by decide)).trans h2) ((g _ (by decide)).trans hx.1)
    ((g _ (by decide)).trans hx.2.1) ((g _ (by decide)).trans hx.2.2) ((g _ (by decide)).trans hy.1) ((g _ (by decide)).trans hy.2.1) ((g _ (by decide)).trans hy.2.2)
  refine (SafeSimRun.then_steps_var (M := 16) (SafeSimRun.steps_then a1 H) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t2 a c ⟨c', ⟨p2, w0, w8, w16, _, k2, m2, _, _, _, hOut, _, rfl⟩, _, rfl⟩ _
  obtain ⟨t3, a3, p3, r3, k3, m3⟩ := call_step_safe c2 t2 (by rw [p2, r1]; exact adad b p 1)
  obtain ⟨t4, a4, p4, v0, v1, v2, k4, m4⟩ := eitherHout hb.hout t3 p3 ((k3 _ (by decide)).trans hOut) a ((m3 _).trans w0) ((m3 _).trans w8) ((m3 _).trans w16)
  have K4 : RegsPreserved (.x1 :: hCl) s t4 :=
    ((k1.trans k2 (by decide) (by decide) : RegsPreserved (.x1 :: hCl) s t2).trans k3 (fun _ h => h) (by decide)).trans k4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(0x1000, 0x1060)] s t4 := fun z hz => by rw [m4, m3, m2 z hz, m1]
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 T.F := (K4 _ (by decide)).trans hsp
  have sv : t4.getMem (BitVec.ofNat 64 (T.F + 120)) = ra := by
    rw [M4 _ (by intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at Fhi; omega)]; dsimp only; omega), hra]
  have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
  have hc1 : CodeAt image (ad b (p + 2)) ((CODE_ms_hjoin.drop 13).take 1) := by
    have := CodeAt.sub hc 0 1 (by decide)
    rwa [Nat.mul_zero, BitVec.add_zero, List.drop_zero, List.take_take] at this
  have a5 := symRun_safe_reloc hR rfl hc1 t4 (by rw [p4, r3]; exact adad b (p + 1) 1) (by
    simp only [Result.obligsSafe, hR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp4, e120]
    exact safeAccessValid_of_align8 (by omega) (by omega) (by unfold VM_HI; omega))
  generalize hz : hR.res.pc.eval t4 + (ad b (p + 2) - 0x1000#64) = z at a5
  have p5 : z = ad b (p + 2) + 4#64 := hz.symm.trans (by
    have := bv_reloc_off (ad b (p + 2)) 0#64 0x1004#64 4#64 rfl
    rwa [BitVec.add_zero] at this)
  have x1 : (hR.res.st.toState t4 z).getReg .x1 = ra := by
    simp only [SymState.toState_getReg, hR.res, RegFile.get, E.eval, BinOp.eval, sp4, e120, sv]
  have a6 := SafeSteps.of_ret hc 1 rfl (hR.res.st.toState t4 z) p5
  refine ⟨_, _, _, ?_, ((a3.trans a4).trans a5).trans a6, 39, le_rfl, ?_, ?_, rfl, ?_, x1, v0, v1, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [x1]; rfl
  · exact v2.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)])
  · exact (K4.trans (SymState.regsPreserved (st := hR.res.st) (clob := [.x1]) rfl t4 z) (fun _ h => h) (by decide) : RegsPreserved (.x1 :: hCl) s _)
  · exact fun y hy => (SymState.memEq_of_nil (st := hR.res.st) rfl t4 z y).trans (M4 y hy)

/-- A `jal zero` at `pc` that goes to `target`. -/
def JmpAt (image : Image) (pc target : Word) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧ pc + signExtend21 off = target

theorem jmpAt {code : List (BitVec 32)} {i : Nat} (hc : CodeAt image (ad b i) code) (j k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (code.drop j).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x0 off))) (ho : BitVec.ofNat 64 (4 * (i + j)) + signExtend21 off = BitVec.ofNat 64 (4 * k))
    (hl : j + 1 ≤ code.length) : JmpAt image (ad b (i + j)) (ad b k) := by
  refine ⟨w, off, ?_, hd, by rw [BitVec.add_assoc, ho]⟩
  have := CodeAt.sub hc j 1 hl
  rwa [hw, adad] at this

/-- The tail of `ms_htip`: call `hash_merge_m`, restore the return address, jump to `hout_nodem` (which returns to it). -/
theorem tail2_spec (hb : SrAt image b) (hT : TabOK T) {p : Nat} (c1 : CallAt image (ad b p) (ad b 656))
    (hc : CodeAt image (ad b (p + 1)) ((CODE_ms_hjoin.drop 13).take 1)) (hj : JmpAt image (ad b (p + 2)) (ad b 643)) (s : MachineState) (hpc : s.pc = ad b p)
    {ra : Word} (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F)
    (hra : s.getMem (BitVec.ofNat 64 (T.F + 120)) = ra) {q : Node → Node → Query} {x y : Node} (hq : IsAsk q (s.getReg .x10) (s.getReg .x11))
    (hx : s.getReg .x12 = nodeLo0 x ∧ s.getReg .x13 = nodeLo1 x ∧ s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit x))
    (hy : s.getReg .x15 = nodeLo0 y ∧ s.getReg .x16 = nodeLo1 y ∧ s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit y)) :
    AmtSafe image s (hQuery (q x y)) 39 fun t a _ m => m = 1 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved (.x1 :: hCl) s t ∧ MemEqOutside [(0x1000, 0x1060)] s t := by
  obtain ⟨kind, layer, w, i1, i2, st, h1, h2, h3⟩ := hq
  rw [h3]
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t1, a1, p1, r1, k1, m1⟩ := call_step_safe c1 s hpc
  have g : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => k1 r (by simpa using hr)
  have H := hashMergePacket_safe hb.merge t1 p1 kind layer w i1 i2 st x y ((g _ (by decide)).trans h1) ((g _ (by decide)).trans h2) ((g _ (by decide)).trans hx.1)
    ((g _ (by decide)).trans hx.2.1) ((g _ (by decide)).trans hx.2.2) ((g _ (by decide)).trans hy.1) ((g _ (by decide)).trans hy.2.1) ((g _ (by decide)).trans hy.2.2)
  refine (SafeSimRun.then_steps_var (M := 16) (SafeSimRun.steps_then a1 H) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t2 a c ⟨c', ⟨p2, w0, w8, w16, _, k2, m2, _, _, _, hOut, _, rfl⟩, _, rfl⟩ _
  have K2 : RegsPreserved (.x1 :: hCl) s t2 := k1.trans k2 (by decide) (by decide)
  have M2 : MemEqOutside [(0x1000, 0x1060)] s t2 := fun z hz => by rw [m2 z hz, m1]
  have sp2 : t2.getReg .x2 = BitVec.ofNat 64 T.F := (K2 _ (by decide)).trans hsp
  have sv : t2.getMem (BitVec.ofNat 64 (T.F + 120)) = ra := by
    rw [M2 _ (by intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at Fhi; omega)]; dsimp only; omega), hra]
  have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
  have q2 : t2.pc = ad b (p + 1) := by rw [p2, r1]; exact adad b p 1
  have a5 := symRun_safe_reloc hR rfl hc t2 q2 (by
    simp only [Result.obligsSafe, hR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp2, e120]
    exact safeAccessValid_of_align8 (by omega) (by omega) (by unfold VM_HI; omega))
  generalize hz : hR.res.pc.eval t2 + (ad b (p + 1) - 0x1000#64) = z at a5
  have p5 : z = ad b (p + 2) := hz.symm.trans (by
    have := bv_reloc_off (ad b (p + 1)) 0#64 0x1004#64 4#64 rfl
    rw [BitVec.add_zero] at this; exact this.trans (adad b (p + 1) 1))
  have x1 : (hR.res.st.toState t2 z).getReg .x1 = ra := by
    simp only [SymState.toState_getReg, hR.res, RegFile.get, E.eval, BinOp.eval, sp2, e120, sv]
  have K5 : RegsPreserved [.x1] t2 (hR.res.st.toState t2 z) := SymState.regsPreserved (st := hR.res.st) rfl t2 z
  have M5 : ∀ y, (hR.res.st.toState t2 z).getMem y = t2.getMem y := fun y => SymState.memEq_of_nil (st := hR.res.st) rfl t2 z y
  have pc3 : (hR.res.st.toState t2 z).pc = z := rfl
  generalize hR.res.st.toState t2 z = t3 at a5 x1 K5 M5 pc3
  obtain ⟨jw, off, jc, jd, jt⟩ := hj
  have hf : fetch image t3 = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at jc 0 jw rfl t3 (by rw [pc3, p5]; exact (BitVec.add_zero _).symm), jd]
  have a6 : SafeSteps image t3 1 1 (t3.setPC (t3.pc + signExtend21 off)) :=
    SafeSteps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]) trivial (SafeSteps.refl _)
  generalize ht4 : t3.setPC (t3.pc + signExtend21 off) = t4 at a6
  have pc4 : t4.pc = ad b 643 := by rw [← ht4]; change t3.pc + signExtend21 off = _; rw [pc3, p5, jt]
  have r4 : ∀ r, t4.getReg r = t3.getReg r := fun r => by rw [← ht4, MachineState.getReg_setPC]
  have n4 : ∀ y, t4.getMem y = t3.getMem y := fun y => by rw [← ht4, MachineState.getMem_setPC]
  obtain ⟨t5, a7, p7, v0, v1, v2, k7, m7⟩ := eitherHout hb.hout t4 pc4 ((r4 _).trans ((K5 _ (by decide)).trans hOut)) a ((n4 _).trans ((M5 _).trans w0)) ((n4 _).trans ((M5 _).trans w8))
    ((n4 _).trans ((M5 _).trans w16))
  have K4 : RegsPreserved (.x1 :: hCl) s t4 := fun r hr => by
    rw [r4]; exact (K2.trans K5 (fun _ h => h) (by decide) : RegsPreserved (.x1 :: hCl) s t3) r hr
  have y1 : t5.getReg .x1 = ra := (k7 .x1 (by decide)).trans ((r4 _).trans x1)
  refine ⟨_, _, _, ?_, (a5.trans a6).trans a7, 39, le_rfl, ?_, ?_, rfl, ?_, y1, v0, v1, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [p7, r4, x1]
  · exact v2.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)])
  · exact (K4.trans k7 (fun _ h => h) (by decide) : RegsPreserved (.x1 :: hCl) s t5)
  · exact fun y hy => by rw [m7, n4, M5, M2 y hy]

/-- `sd ra,120(sp)`, the first instruction of both routines. -/
theorem save_spec (hT : TabOK T) {p : Nat} (hc : CodeAt image (ad b p) ((CODE_ms_hjoin.drop 0).take 1)) (s : MachineState) (hpc : s.pc = ad b p)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = ad b (p + 1) ∧ (∀ r, t.getReg r = s.getReg r) ∧ t.getMem (BitVec.ofNat 64 (T.F + 120)) = s.getReg .x1 ∧
      MemEqOutside [(T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
  have a := symRun_safe_reloc hS rfl hc s hpc (by
    simp only [Result.obligsSafe, hS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp, e120]
    exact safeAccessValid_of_align8 (by omega) (by omega) (by unfold VM_HI; omega))
  refine ⟨_, a, ?_, fun r => SymState.regsPreserved (st := hS.res.st) (clob := []) rfl s _ r (by simp), ?_, fun z hz => ?_⟩
  · rw [SymState.toState_pc, ← adad]
    have := bv_reloc_off (ad b p) 0#64 0x1004#64 4#64 rfl
    rwa [BitVec.add_zero] at this
  · simp only [SymState.toState_getMem, hS.res, memEval, Addr.eval, E.eval, hsp, e120, if_true]
  · simp only [SymState.toState_getMem, hS.res, memEval, Addr.eval, E.eval, hsp, e120]
    rw [if_neg]
    rintro rfl
    have := hz _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at Fhi; omega)] at this
    dsimp only at this; omega

/-- **`ms_hjoin`** (`askP`): a0, a1 = addresses of the two values. -/
theorem hjoin_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 381) (hE : Env T s) {i : Nat} (hi : T.Nd i) (hd : i.log2 < 10) (hat : AtN T s i)
    {q : Node → Node → Query} (hq : IsAsk q (T.hdJ i) T.x2) {x y : Node} {pa pb : Nat} (h10 : s.getReg .x10 = BitVec.ofNat 64 pa) (h11 : s.getReg .x11 = BitVec.ofNat 64 pb)
    (ha : pa % 8 = 0 ∧ 0x1060 ≤ pa ∧ pa + 16 ≤ 0xfd0000) (hb' : pb % 8 = 0 ∧ 0x1060 ≤ pb ∧ pb + 16 ≤ 0xfd0000) (hx : Val s pa x) (hy : Val s pb y) :
    AmtSafe image s (hQuery (q x y)) 50 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t8, thi⟩ := hT.tb
  have Fhi' := Fhi
  unfold MEMORY_BYTES at Fhi'
  obtain ⟨t1, a1, p1, k1, v1, m1⟩ := save_spec hT (by simpa using CodeAt.sub hb.hjoin 0 1 (by decide)) s hpc hE.sp
  have far : ∀ z, z + 8 ≤ T.F + 120 → t1.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z hz => m1 _ (by
    intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; dsimp only; omega)
  have tabw : t1.getMem (BitVec.ofNat 64 (T.row i + 48)) = T.w i.log2 6 := by
    rw [m1 _ (by
      intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold Tab.row; unfold MEMORY_BYTES at thi; omega)]; dsimp only
      have := (hT.tbo (T.row i + 48) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
      unfold Scr at this; omega)]
    exact hE.tab _ hd 6 (by decide)
  have e1 : ∀ z k, BitVec.ofNat 64 z + BitVec.ofNat 64 k = BitVec.ofNat 64 (z + k) := fun _ _ => ofN
  have x10 := (k1 .x10).trans h10
  have x11 := (k1 .x11).trans h11
  have x9 := (k1 .x9).trans hat.2
  have x8 := (k1 .x8).trans hat.1
  have x18 := (k1 .x18).trans hE.s2
  have htbLo := hT.tbLo
  have a2 := symRun_safe_reloc hJ rfl (CodeAt.sub hb.hjoin 1 10 (by decide)) t1 (by rw [p1, adad]) (by
    simp only [Result.obligsSafe, hJ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x10, x11, x9, e1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact ok (by (try unfold Tab.row); omega) (by (try unfold Tab.row); omega) (by (try unfold Tab.row); omega))
  generalize hz : hJ.res.pc.eval t1 + _ = z at a2
  have p2 : z = ad b 392 := hz.symm.trans ((bv_reloc_off (ad b 381) _ 0x1028#64 44#64 rfl).trans (adad b 381 11))
  have k2 : RegsPreserved hCl t1 (hJ.res.st.toState t1 z) := SymState.regsPreserved (st := hJ.res.st) rfl t1 z
  have m2 := SymState.memEq_of_nil (st := hJ.res.st) rfl t1 z
  have H := tail_spec hb hT (p := 392) (callAt hb.hjoin 11 656 0x420000ef#32 _ rfl rfl (by decide) (by decide)) (callAt hb.hjoin 12 643 0x3e8000ef#32 _ rfl rfl (by decide) (by decide))
    (by have := CodeAt.sub hb.hjoin 13 2 (by decide); rwa [adad] at this) (hJ.res.st.toState t1 z) p2 ((k2 _ (by decide)).trans ((k1 _).trans hE.sp)) ((m2 _).trans v1)
    (q := q) (x := x) (y := y) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x8, x9, x18, e1, tabw, BitVec.add_zero]
      exact hq) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x10, e1, far pa (by omega), far (pa + 8) (by omega), hx.1, hx.2.1, hx.2.2, true_and]) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x11, e1, far pb (by omega), far (pb + 8) (by omega), hy.1, hy.2.1, hy.2.2, true_and])
  refine (AmtSafe.steps (k1 := 11) (a1.trans a2) (by decide) (by decide) (H.mono (K' := 39) le_rfl ?_))
  rintro t a k m _ ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨hm, h1, h3, h4, h5, fun r hr => ?_, fun w hw => ?_⟩
  · by_cases hr1 : r = .x1
    · rw [hr1]; exact h2
    · rw [h6 r (by simp [hr1, hr]), k2 r hr, k1]
  · rw [h7 w (fun r hr => hw r (by simp_all)), m2, m1 w (fun r hr => hw r (by simp_all))]

/-- **`ms_htip`** (`tipP`): nonce `n` in s9. -/
theorem htip_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 396) (hE : Env T s) {i n : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0)
    (hd : i.log2 < 10) (hat : AtN T s i) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) {q : Node → Node → Query} (hq : IsAsk q (T.hdT i n) (T.w1T i)) :
    AmtSafe image s (hQuery (q (T.inp i).1 (T.inp i).2)) 56 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t8, thi⟩ := hT.tb
  obtain ⟨p8, phi⟩ := hT.hp
  have Fhi' := Fhi
  unfold MEMORY_BYTES at Fhi'
  obtain ⟨t1, a1, p1, k1, v1, m1⟩ := save_spec hT (by
    have := CodeAt.sub hb.htip 0 1 (by decide)
    rwa [Nat.mul_zero, BitVec.add_zero, show (CODE_ms_htip.drop 0).take 1 = (CODE_ms_hjoin.drop 0).take 1 from rfl] at this) s hpc hE.sp
  have far : ∀ z, z + 8 ≤ T.F + 120 → t1.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z hz => m1 _ (by
    intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; dsimp only; omega)
  have tabw : t1.getMem (BitVec.ofNat 64 (T.row i + 48)) = T.w i.log2 6 := by
    rw [m1 _ (by
      intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold Tab.row; unfold MEMORY_BYTES at thi; omega)]; dsimp only
      have := (hT.tbo (T.row i + 48) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
      unfold Scr at this; omega)]
    exact hE.tab _ hd 6 (by decide)
  have e1 : ∀ z k, BitVec.ofNat 64 z + BitVec.ofNat 64 k = BitVec.ofNat 64 (z + k) := fun _ _ => ofN
  have e6 : BitVec.ofNat 64 i <<< (6 : Nat) = BitVec.ofNat 64 (64 * i) := by rw [bv_shl_ofNat_eq i 6 (by decide) (by have := hT.tip0; omega)]; congr 1; omega
  have x9 := (k1 .x9).trans hat.2
  have x8 := (k1 .x8).trans hat.1
  have x18 := (k1 .x18).trans hE.s2
  have x19 := (k1 .x19).trans hE.s3
  have x20 := (k1 .x20).trans hE.s4
  have x23 := (k1 .x23).trans hE.s7
  have x25 := (k1 .x25).trans h25
  obtain ⟨⟨l0, l1, l2⟩, r0, r1, r2⟩ := hE.inp i hi hi2
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofN, ← far _ (by omega)] at l1 r1
  rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofN, ← far _ (by omega)] at l2 r2
  rw [← far _ (by omega)] at l0 r0
  simp only [Nat.add_assoc, Nat.reduceAdd] at l0 l1 l2 r0 r1 r2
  have htbLo := hT.tbLo
  have a2 := symRun_safe_reloc hT' rfl (CodeAt.sub hb.htip 1 10 (by decide)) t1 (by rw [p1, adad]) (by
    simp only [Result.obligsSafe, hT'.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, x8, x9, x19, e1]
    have e6' : BitVec.ofNat 64 i <<< ((6#64 : Word).toNat % 64) = BitVec.ofNat 64 (64 * i) := e6
    simp only [e6', e1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ok (by (try unfold Tab.row); omega) (by (try unfold Tab.row); omega) (by (try unfold Tab.row); omega))
  generalize hz : hT'.res.pc.eval t1 + _ = z at a2
  have k2 : RegsPreserved hCl t1 (hT'.res.st.toState t1 z) := SymState.regsPreserved (st := hT'.res.st) rfl t1 z
  have m2 := SymState.memEq_of_nil (st := hT'.res.st) rfl t1 z
  have V : (hT'.res.st.toState t1 z).getReg .x10 = T.w i.log2 6 := by
    simp only [SymState.toState_getReg, hT'.res, RegFile.get, E.eval, BinOp.eval, x9, e1, tabw]
  have X : (hT'.res.st.toState t1 z).getReg .x12 = nodeLo0 (T.inp i).1 ∧ (hT'.res.st.toState t1 z).getReg .x13 = nodeLo1 (T.inp i).1 ∧
      (hT'.res.st.toState t1 z).getReg .x14 = BitVec.ofNat 64 (nodeHiBit (T.inp i).1) := by
    simp only [SymState.toState_getReg, hT'.res, RegFile.get, E.eval, BinOp.eval, x8, x19]
    change t1.getMem (_ + BitVec.ofNat 64 i <<< 6) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _
    rw [e6]; simp only [e1, Nat.add_assoc]; exact ⟨l0, l1, l2⟩
  have Y : (hT'.res.st.toState t1 z).getReg .x15 = nodeLo0 (T.inp i).2 ∧ (hT'.res.st.toState t1 z).getReg .x16 = nodeLo1 (T.inp i).2 ∧
      (hT'.res.st.toState t1 z).getReg .x17 = BitVec.ofNat 64 (nodeHiBit (T.inp i).2) := by
    simp only [SymState.toState_getReg, hT'.res, RegFile.get, E.eval, BinOp.eval, x8, x19]
    change t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _
    rw [e6]; simp only [e1, Nat.add_assoc]; exact ⟨r0, r1, r2⟩
  have P2 : z = ad b (if T.few then 412 else 407) := by
    rw [← hz]
    dsimp only [hT'.res, E.eval]
    simp only [x23]
    cases T.few
    · exact (bv_reloc_off (ad b 396) _ 0x1028#64 44#64 rfl).trans (adad b 396 11)
    · exact (bv_reloc_off (ad b 396) _ 0x103c#64 64#64 rfl).trans (adad b 396 16)
  have pc2 : (hT'.res.st.toState t1 z).pc = z := rfl
  have a2' : SafeSteps image t1 10 10 (hT'.res.st.toState t1 z) := a2
  clear a2 hz
  generalize hT'.res.st.toState t1 z = t2 at *
  -- the two ways to the nonce term
  obtain ⟨t3, k3n, a3, k3le, p3, k3, m3, h6, h10, h11⟩ : ∃ t3 k, SafeSteps image t2 k k t3 ∧ k ≤ 5 ∧ t3.pc = ad b 416 ∧ RegsPreserved [.x6, .x7, .x11] t2 t3 ∧
      (∀ a, t3.getMem a = t2.getMem a) ∧
      t3.getReg .x6 = (if T.few then BitVec.ofNat 64 n <<< 16 else ((BitVec.ofNat 64 n <<< 17) + BitVec.ofNat 64 i) <<< 16) ∧
      t3.getReg .x10 = T.w i.log2 6 ∧ t3.getReg .x11 = T.w1T i := by
    have y8 : t2.getReg .x8 = BitVec.ofNat 64 i := (k2 _ (by decide)).trans x8
    have y18 : t2.getReg .x18 = T.x2 := (k2 _ (by decide)).trans x18
    have y20 : t2.getReg .x20 = BitVec.ofNat 64 T.tip0 := (k2 _ (by decide)).trans x20
    have y25 : t2.getReg .x25 = BitVec.ofNat 64 n := (k2 _ (by decide)).trans x25
    unfold Tab.w1T
    cases hf : T.few
    · rw [hf] at P2
      refine ⟨_, 5, symRun_safe_reloc hU rfl (CodeAt.sub hb.htip 11 5 (by decide)) t2 (by rw [pc2, P2, adad]; rfl) trivial, le_rfl, ?_,
        SymState.regsPreserved (st := hU.res.st) rfl t2 _, SymState.memEq_of_nil (st := hU.res.st) rfl t2 _, ?_, ?_, ?_⟩
      · exact (bv_reloc_off (ad b 396) _ 0x1024#64 80#64 rfl).trans (adad b 396 20)
      · simp only [SymState.toState_getReg, hU.res, RegFile.get, E.eval, BinOp.eval, y8, y25]; rfl
      · exact (SymState.regsPreserved (st := hU.res.st) (clob := [.x6, .x7, .x11]) rfl t2 _ .x10 (by decide)).trans V
      · simp only [SymState.toState_getReg, hU.res, RegFile.get, E.eval, BinOp.eval, y18, BitVec.add_zero]; rfl
    · rw [hf] at P2
      refine ⟨_, 4, symRun_safe_reloc hV rfl (CodeAt.sub hb.htip 16 4 (by decide)) t2 (by rw [pc2, P2, adad]; rfl) trivial, by decide, ?_,
        SymState.regsPreserved (st := hV.res.st) rfl t2 _, SymState.memEq_of_nil (st := hV.res.st) rfl t2 _, ?_, ?_, ?_⟩
      · exact (bv_reloc_off (ad b 396) _ 0x1010#64 80#64 rfl).trans (adad b 396 20)
      · simp only [SymState.toState_getReg, hV.res, RegFile.get, E.eval, BinOp.eval, y25]; rfl
      · exact (SymState.regsPreserved (st := hV.res.st) (clob := [.x6, .x7, .x11]) rfl t2 _ .x10 (by decide)).trans V
      · simp only [SymState.toState_getReg, hV.res, RegFile.get, E.eval, BinOp.eval, y8, y18, y20]; rfl
  -- the header
  have a4 := symRun_safe_reloc hW rfl (CodeAt.sub hb.htip 20 1 (by decide)) t3 (by rw [p3, adad]) trivial
  change SafeSteps image t3 1 1 _ at a4
  have p4 : (hW.res.st.toState t3 (hW.res.pc.eval t3 + (ad b 396 + BitVec.ofNat 64 (4 * 20) - 0x1000#64))).pc = ad b 417 :=
    (bv_reloc_off (ad b 396) _ 0x1004#64 84#64 rfl).trans (adad b 396 21)
  have k4 : RegsPreserved [.x10] t3 _ := SymState.regsPreserved (st := hW.res.st) (clob := [.x10]) rfl t3 (hW.res.pc.eval t3 + (ad b 396 + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
  have m4 := SymState.memEq_of_nil (st := hW.res.st) rfl t3 (hW.res.pc.eval t3 + (ad b 396 + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
  have h10' : (hW.res.st.toState t3 (hW.res.pc.eval t3 + (ad b 396 + BitVec.ofNat 64 (4 * 20) - 0x1000#64))).getReg .x10 = T.hdT i n := by
    simp only [SymState.toState_getReg, hW.res, RegFile.get, E.eval, BinOp.eval, h6, h10]
    unfold Tab.hdT
    cases T.few
    · simp only [if_false, Bool.false_eq_true]
      rw [shl_split]
    · simp only [eq_self_iff_true, if_true]
  generalize hW.res.st.toState t3 _ = t4 at a4 p4 k4 m4 h10'
  have g3 : ∀ r, r ∉ [Reg.x6, .x7, .x11] → t3.getReg r = t2.getReg r := k3
  have g4 : ∀ r, r ≠ .x10 → t4.getReg r = t3.getReg r := fun r hr => k4 r (by simpa using hr)
  have gg : ∀ r, r ∉ [Reg.x6, .x7, .x10, .x11] → t4.getReg r = t2.getReg r := fun r hr =>
    (g4 r (fun h => hr (by simp [h]))).trans (g3 r (fun h => hr (by simp_all)))
  have H := tail2_spec hb hT (p := 417) (callAt hb.htip 21 656 0x3bc000ef#32 _ rfl rfl (by decide) (by decide))
    (by have := CodeAt.sub hb.htip 22 1 (by decide); rwa [adad, show (CODE_ms_htip.drop 22).take 1 = (CODE_ms_hjoin.drop 13).take 1 from rfl] at this)
    (jmpAt hb.htip 23 643 0x3800006f#32 _ rfl rfl (by decide) (by decide)) t4 p4
    ((gg _ (by decide)).trans ((k2 _ (by decide)).trans ((k1 _).trans hE.sp))) ((m4 _).trans ((m3 _).trans ((m2 _).trans v1))) (q := q)
    (by rw [h10', g4 _ (by decide), h11]; exact hq)
    (by rw [gg _ (by decide), gg _ (by decide), gg _ (by decide)]; exact X) (by rw [gg _ (by decide), gg _ (by decide), gg _ (by decide)]; exact Y)
  refine (AmtSafe.steps (k1 := 17) (((a1.trans a2').trans a3).trans a4) (by omega) (by omega) (H.mono (K' := 39) le_rfl ?_))
  rintro t a k m _ ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨hm, h1, h3, h4, h5, fun r hr => ?_, fun w hw => ?_⟩
  · by_cases hr1 : r = .x1
    · rw [hr1]; exact h2
    · rw [h6 r (by simp [hr1, hr]), gg r (fun h => hr ((by decide : ∀ r ∈ [Reg.x6, .x7, .x10, .x11], r ∈ hCl) r h)), k2 r hr, k1]
  · rw [h7 w (fun r hr => hw r (by simp_all)), m4, m3, m2, m1 w (fun r hr => hw r (by simp_all))]

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyHash

section E1SrLazy

/-!
# Tree search, part 4: the lazy phase is `fillP`

`PutS` (`m1_put` to `m1_look` of the parent) and `PairS` (`m1_pair` to `m1_put`) are the two pieces without control flow. `next_spec` is the induction over the tree.

**Changed 01:08:** in `PutS`, `Same` also keeps the state words 1 to 3 of the child. **Changed 01:06:** `PutS` and `PairS` end with one more part, `Keep T s t`. `LazyTop` (SrTop) needs it: `Env` says nothing about x3 and x4, `Same` nothing about addresses
from `MEMORY_BYTES` on.

**Budget.** `rem` is the number of entries that a subtree can still make, `pot` their own cycles: `cT` for a nonce node, `cJ` for a join, as in `bound.py` (169, 206). Of
these, `cP` (`m1_put`, and the `m1_look` that led to the node) are spent by the parent. A failed way down costs at most `fz`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace Z

/-! ### Budget -/

def rem : Tr → PSt → Nat
  | .tip r, .tip es => r - es.length
  | .join _ n tl tr, .join es l r _ _ => (n - es.length) + rem tl l + rem tr r
  | _, _ => 0
def fz : Tr → Nat
  | .tip _ => 6
  | .join _ _ l r => 14 + max (fz l) (fz r)
/-- `m1_put` with its routines, and the `m1_look` before. -/
abbrev cP : Nat := 89 + 8
abbrev cT : Nat := 159
abbrev cJ : Nat := 206
def pot : Tr → PSt → Nat
  | .tip r, .tip es => cT * (r - es.length)
  | .join _ n tl tr, .join es l r _ _ => cJ * (n - es.length) + pot tl l + pot tr r
  | _, _ => 0

/-! ### The two pieces -/

/-- An entry in a0, a1, a2. -/
def ERegs (s : MachineState) (e : PEnt) : Prop :=
  s.getReg .x10 = nodeLo0 e.v ∧ s.getReg .x11 = nodeLo1 e.v ∧ nodeHiBit e.v = 0 ∧ s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri) ∧ e.li < 2 ^ 16 ∧ e.ri < 2 ^ 16

/-- Same memory except scratch and the addresses in `A`. -/
def Same (T : Tab) (A : Nat → Prop) (s t : MachineState) : Prop := ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ A a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

/-- The registers of the caller apart from those that `ms_search` saves, and all memory outside the search. -/
def Keep (T : Tab) (s t : MachineState) : Prop :=
  RegsPreserved S2795.Machine.Specs.allClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)] s t

/-- `m1_put` at the child `i` of `p` that half-step `st` of `p` reads, to `m1_look` at `p`. `es`: entries of `i`, all linked; `ds`: entries of the sibling, all linked. -/
def PutS (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (s : MachineState) (p st n : Nat) (e : PEnt) (es ds : List PEnt), s.pc = ad b 63 → Env T s → 1 ≤ p → p < T.tip0 →
    AtS T s (2 * p + st % 2) es.length → ERegs s e → es.length < T.room (2 * p + st % 2) → es.length = st / 2 → ds.length = (st + 1) / 2 →
    NodeL T s (2 * p + st % 2) es.length es → NodeL T s (2 * p + (st + 1) % 2) ds.length ds →
    s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st →
    ∃ t m k, m ≤ 89 ∧ k ≤ 89 ∧ SafeSteps image s m k t ∧ t.pc = ad b 48 ∧ Env T t ∧ AtS T t p n ∧
      NodeL T t (2 * p + st % 2) (es.length + 1) (es ++ [e]) ∧ t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt T t p (st + 1) (if st % 2 = 0 then newP (T.bt (2 * p)) (es ++ [e]) ds st else newP (T.bt (2 * p)) ds (es ++ [e]) st) ∧
      Same T (fun a => (Own T (2 * p + st % 2) a ∧ ¬ (Tab.sa (2 * p + st % 2) + 8 ≤ a ∧ a < Tab.sa (2 * p + st % 2) + 32)) ∨ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32)) s t ∧ Keep T s t

/-- `m1_pair` at node `i` (not the root) with the pair `p` first, to `m1_put`. -/
def PairS (image : Image) (b : Word) (T : Tab) (c : Ctx) : Prop :=
  ∀ (s : MachineState) (i st n k x : Nat) (p : Nat × Nat) (q : List (Nat × Nat)) (l r : PSt), s.pc = ad b 56 → Env T s → T.Nd i → i < T.tip0 → AtS T s i n →
    IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
    EntsAt s (T.eb (2 * i)) l.es → EntsAt s (T.eb (2 * i + 1)) r.es → l.es.length ≤ T.room (2 * i) → r.es.length ≤ T.room (2 * i + 1) →
    p.1 < l.es.length → p.2 < r.es.length →
    AmtSafe image s (askP c k x l r p) 101 fun t e _ m => m = 1 ∧ t.pc = ad b 63 ∧ Env T t ∧ AtS T t i n ∧ ERegs t e ∧ e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i st q ∧
      Same T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t ∧ Keep T s t

/-! ### Memory of other nodes -/

end Z

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

theorem Own.rangeZ (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : 0x110000 ≤ a ∧ a < srTabHi := by
  have h0 := hT.tip0.2
  rcases h with h | ⟨h, h1 | h1 | h1⟩
  · unfold Tab.sa at h; omega
  · have := hT.eb j h; omega
  · have := hT.lb j h; omega
  · have := hT.ub j h; omega

theorem own_scrZ (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : ¬ Scr T a ∧ a < MEMORY_BYTES := by
  have := Own.rangeZ hT hj h
  have := hT.F
  unfold Scr MEMORY_BYTES; omega

theorem NodeL.frameZ {s t : MachineState} {i rd : Nat} {es : List PEnt} (hi : T.Nd i) (hm : ∀ a, Own T i a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : NodeL T s i rd es) : NodeL T t i rd es := by
  have hr := h.room
  have he : ∀ j < es.length, ∀ z < 24, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)
  have hl : ∀ j < es.length, lw t (T.eb i) j = lw s (T.eb i) j := fun j hj => by unfold lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, fld f t (T.eb i) j = fld f s (T.eb i) j := fun f j hj => by unfold fld; rw [hl j hj]
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.cnt, hr, h.le, fun j hj => ?_, fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · obtain ⟨h1, h2⟩ := h.bk x hx
    refine ⟨(hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)).trans h1, ?_⟩
    have key : ∀ l : List Nat, (∀ j ∈ l, j < es.length) → Chain 32 s (T.eb i) l → Chain 32 t (T.eb i) l := by
      intro l; induction l with
      | nil => exact fun _ _ => trivial
      | cons j l ih => exact fun hl ⟨a, b⟩ => ⟨(hf _ j (hl j List.mem_cons_self)).trans a, ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩
    refine key _ (fun j hj => ?_) h2
    have := List.mem_range.mp (List.mem_of_mem_filter hj)
    exact lt_of_lt_of_le this h.le

theorem Chain.frameZ {s t : MachineState} {f eb n : Nat} (hm : ∀ j < n, t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) :
    ∀ l : List Nat, (∀ j ∈ l, j < n) → Chain f s eb l → Chain f t eb l
  | [], _, _ => trivial
  | j :: l, hl, ⟨a, b⟩ => ⟨by rw [← a]; unfold fld lw; rw [hm j (hl j List.mem_cons_self)], Chain.frameZ hm l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩

/-- The waiting pairs: state words of `i`, and the entries of the child that holds the partners. -/
theorem WaitAt.frameZ {s t : MachineState} {i st : Nat} {q : List (Nat × Nat)} {nl nr : Nat} (h : WaitAt T s i st q) (hq : ∀ p ∈ q, p.1 < nl ∧ p.2 < nr)
    (h1 : ∀ a, Tab.sa i + 8 ≤ a → a < Tab.sa i + 32 → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h2 : ∀ j < nl, t.getMem (BitVec.ofNat 64 (T.eb (2 * i) + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i) + 24 * j + 16)))
    (h3 : ∀ j < nr, t.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * j + 16))) : WaitAt T t i st q := by
  obtain ⟨e, ps, rfl, a, b, d⟩ := h
  refine ⟨e, ps, rfl, (h1 _ (by omega) (by omega)).trans a, (h1 _ (by omega) (by omega)).trans b, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
  · rw [h0] at d ⊢
    exact Chain.frameZ h2 ps (fun j hj => by simpa [h0] using (hq _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).1) d
  · rw [h0] at d ⊢
    exact Chain.frameZ h3 ps (fun j hj => by simpa [h0] using (hq _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).2) d

theorem Sub.reflZ (i : Nat) : Sub i i := ⟨0, by simp⟩
theorem Sub.upZ {i j e : Nat} (he : e < 2) (h : Sub (2 * i + e) j) : Sub i j := by
  obtain ⟨k, h⟩ := h
  exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, h]; omega⟩
theorem Sub.geZ {i j : Nat} (h : Sub i j) : i ≤ j := by obtain ⟨k, rfl⟩ := h; exact Nat.div_le_self _ _
/-- The two children have no node in common, and the node itself is not below its children. -/
theorem Sub.neZ {i j : Nat} (hi : 1 ≤ i) (h : Sub (2 * i) j) (h' : Sub (2 * i + 1) j) : False := by
  obtain ⟨k, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  rcases lt_trichotomy k m with hk | rfl | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show k + d + 1 = k + (d + 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, h] at h'
    have := Nat.div_le_self (2 * i) (2 ^ (d + 1)); omega
  · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show m + d + 1 = m + (d + 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, h', pow_succ'] at h
    have : (2 * i + 1) / (2 * 2 ^ d) ≤ (2 * i + 1) / 2 := Nat.div_le_div_left (by have := Nat.one_le_two_pow (n := d); omega) (by decide)
    omega

/-- Entries of a subtree root. -/
theorem LazyAt.nodeZ {s : MachineState} {t : Tr} {i rd : Nat} {st : PSt} (h : LazyAt T s t i rd st) (hi : i ≠ 1) : NodeL T s i rd st.es := by
  cases t <;> cases st <;> first | exact h.elim | exact h.1 | exact h.1 hi

theorem Fits.ltZ {t : Tr} {i k x : Nat} (h : Fits T c t i k x) : i < 2 * T.tip0 := by
  cases t with
  | tip r => exact h.2.1
  | join b n l r => have := h.2.1; omega

theorem LazyAt.frameZ (hT : TabOK T) {s u : MachineState} : ∀ {t : Tr} {i rd k x : Nat} {st : PSt}, Fits T c t i k x → 1 ≤ i →
    (∀ j, Sub i j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) → LazyAt T s t i rd st → LazyAt T u t i rd st
  | .tip r, i, rd, k, x, .tip es, hF, hi, hm, ⟨h1, h2, h3⟩ => by
      have := hT.tip0.1
      have := hF.1
      exact ⟨h1.frameZ ⟨by omega, hF.2.1⟩ (hm i (Sub.reflZ i) hF.2.1), h2, h3⟩
  | .join b n tl tr, i, rd, k, x, .join es l r st q, hF, hi, hm, ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
      obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
      have g := hm i (Sub.reflZ i) (by omega)
      have n6 := h6.nodeZ (by omega)
      have n7 := h7.nodeZ (by omega)
      refine ⟨fun h => (h1 h).frameZ ⟨by omega, by omega⟩ g, (g _ (Or.inl ⟨by omega, by omega⟩)).trans h2, h3.frameZ h5 (fun a h h' => g a (Or.inl ⟨by omega, by omega⟩)) ?_ ?_, h4, h5, ?_, ?_⟩
      · exact fun j hj => hm (2 * i) (Sub.upZ (e := 0) (by omega) (Sub.reflZ _)) f6.ltZ _ (Or.inr ⟨⟨by omega, f6.ltZ⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
      · exact fun j hj => hm (2 * i + 1) (Sub.upZ (e := 1) (by omega) (Sub.reflZ _)) f7.ltZ _ (Or.inr ⟨⟨by omega, f7.ltZ⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
      · exact LazyAt.frameZ hT f6 (by omega) (fun j hj => hm j (Sub.upZ (e := 0) (by omega) hj)) h6
      · exact LazyAt.frameZ hT f7 (by omega) (fun j hj => hm j (Sub.upZ (e := 1) (by omega) hj)) h7
  | .tip _, _, _, _, _, .join .., _, _, _, h => h.elim
  | .join .., _, _, _, _, .tip _, _, _, _, h => h.elim

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrLazy

section E1SrLazyBlk

/-! # Tree search, part 4: the control blocks `m1_ask`, `m1_look`, `m1_tip` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l1 := symRun {} ((CODE_ms_search.drop 42).take 4) 0x1000#64 9
shrincs_block l2 := symRun {} ((CODE_ms_search.drop 46).take 2) 0x1000#64 9
shrincs_block l3 := symRun {} ((CODE_ms_search.drop 48).take 2) 0x1000#64 9
shrincs_block l4 := symRun {} ((CODE_ms_search.drop 50).take 6) 0x1000#64 9
shrincs_block l5 := symRun {} ((CODE_ms_search.drop 61).take 1) 0x1000#64 9

variable {image : Image} {b : Word} {T : Tab} {c : Ctx} {s : MachineState}

/-- SafeSteps that change only the registers `cl` (none of `Env`) and no memory. -/
theorem Env.keepZ {t : MachineState} (h : Env T s) (hr : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] s t) (hm : ∀ a, t.getMem a = s.getMem a) : Env T t :=
  ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => (hm _).trans (h.tab d hd k hk), fun i h1 h2 => by
      obtain ⟨⟨a, b, c⟩, d, e, f⟩ := h.inp i h1 h2
      exact ⟨⟨(hm _).trans a, (hm _).trans b, (hm _).trans c⟩, (hm _).trans d, (hm _).trans e, (hm _).trans f⟩⟩

/-- `m1_ask`, first part: s8, s9, and the branch at a nonce node. -/
theorem ask_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 42) (hE : Env T s) {i n : Nat} (hi : i < 2 * T.tip0) (hA : AtN T s i)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n) :
    ∃ t, SafeSteps image s 4 4 t ∧ t.pc = ad b (if T.tip0 ≤ i then 61 else 46) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e5 : s.getReg .x22 + s.getReg .x8 <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1]
    change _ + BitVec.ofNat 64 i <<< (5 : Nat) = _
    rw [bv_shl_ofNat_eq i 5 (by decide) (by omega), bv_ofNat_add]; unfold Tab.sa; congr 1; omega
  have a := symRun_safe_reloc l1 rfl (hb.search.sub 42 4 (by decide)) s hpc (by
    simp only [Result.obligsSafe, l1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e5, BitVec.add_zero]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega) (Or.inl (by unfold Tab.sa; omega)))
  have r := SymState.regsPreserved (st := l1.res.st) (clob := [.x5, .x24, .x25]) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l1.res.st) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1, (r _ (by decide)).trans hA.2⟩, ?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]
    dsimp only [l1.res, E.eval, CmpOp.eval]
    refine pcT ?_ rfl rfl
    rw [hE.s4, hA.1, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5]
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5, hn]

/-- `m1_ask`, the limit of a join. -/
theorem cap_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 46) (hE : Env T s) {i n : Nat} (hi : T.Nd i) (hi' : i < T.tip0) (hA : AtS T s i n) (hn : n ≤ T.room i) :
    ∃ t, SafeSteps image s 2 2 t ∧ t.pc = ad b (if T.cap i ≤ n then 116 else 48) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e2 : s.getReg .x9 + 16#64 = BitVec.ofNat 64 (T.row i + 8 * 2) := by rw [hA.1.2]; exact bv_ofNat_add _ _
  obtain ⟨w2, _, w2''⟩ := hT.cap i hi
  have w := (rowW hT hE hi (k := 2) (by omega)).trans w2
  have a := symRun_safe_reloc l2 rfl (hb.search.sub 46 2 (by decide)) s hpc (by
    simp only [Result.obligsSafe, l2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e2]
    exact rowOk hT hi (by omega))
  have r := SymState.regsPreserved (st := l2.res.st) (clob := [.x6]) rfl s (l2.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l2.res.st) rfl s (l2.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l2.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcT ?_ rfl rfl
  have : T.room i = 2 * T.cap i := if_pos hi'
  rw [e2, w, hA.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega

/-- `m1_tip`, the limit of a nonce node. -/
theorem tip_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 61) (hE : Env T s) {i n : Nat} (hA : AtS T s i n) (hn : n ≤ T.R) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = ad b (if T.R ≤ n then 116 else 62) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := hT.R
  have a := symRun_safe_reloc l5 rfl (hb.search.sub 61 1 (by decide)) s hpc trivial
  have r := SymState.regsPreserved (st := l5.res.st) (clob := []) rfl s (l5.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l5.res.st) rfl s (l5.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l5.res, E.eval, CmpOp.eval]
  refine pcT ?_ rfl rfl
  rw [hE.s5, hA.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega

/-- `m1_look`: does a pair wait? -/
theorem look_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 48) (hE : Env T s) {i n h : Nat} (hi : i < 2 * T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 h) (hh : h < 2 ^ 64) :
    ∃ t, SafeSteps image s 2 2 t ∧ t.pc = ad b (if h = 0 then 50 else 56) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (Tab.sa i + 24) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_safe_reloc l3 rfl (hb.search.sub 48 2 (by decide)) s hpc (by
    simp only [Result.obligsSafe, l3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega) (Or.inl (by unfold Tab.sa; omega)))
  have r := SymState.regsPreserved (st := l3.res.st) (clob := [.x7]) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l3.res.st) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l3.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcF ?_ rfl rfl
  rw [e2, hw, cN, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]; rfl

/-- `m1_look`, the way down: left and right child in turn. -/
theorem down_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 50) (hE : Env T s) {i n st : Nat} (h1 : 1 ≤ i) (hi : i < T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) :
    ∃ t, SafeSteps image s 6 6 t ∧ t.pc = ad b 42 ∧ Env T t ∧ AtN T t (2 * i + st % 2) ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_safe_reloc l4 rfl (hb.search.sub 50 6 (by decide)) s hpc (by
    simp only [Result.obligsSafe, l4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega) (Or.inl (by unfold Tab.sa; omega)))
  have r := SymState.regsPreserved (st := l4.res.st) (clob := [.x5, .x8, .x9]) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l4.res.st) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]; exact bv_reloc_off b _ 0xfe0#64 _ rfl
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, e2, hw, hA.1.1]
    change BitVec.ofNat 64 i <<< (1 : Nat) + (BitVec.ofNat 64 st &&& 1#64) = _
    rw [bv_shl_ofNat_eq i 1 (by decide) (by omega), show BitVec.ofNat 64 st &&& 1#64 = BitVec.ofNat 64 (st % 2) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega, bv_ofNat_add]
    congr 1; omega
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, hA.1.2]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
    unfold Tab.row
    rw [show (2 * i + st % 2).log2 = i.log2 + 1 from by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega]
    congr 1

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyBlk

section E1SrLazyTree

/-!
# Tree search, part 4: the induction over the tree

`NextOK`: from `m1_ask` at a node, `nextP` ends at `m1_put` with the new entry in registers, or at `m2_start`. `FillOK`: from `m1_look` at a join, `fillP` ends at `m1_pair`
or at `m2_start`. An entry costs at most `cJ` own cycles; `cP` of them are spent by the parent. A failed way down costs at most `fz`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Pure part -/

/-- Entries that a subtree has, and that it can have in the lazy phase. -/
def have' : PSt → Nat
  | .tip es => es.length
  | .join es l r _ _ => es.length + have' l + have' r
def most : Tr → Nat
  | .tip r => r
  | .join _ n l r => n + most l + most r
def push (e : PEnt) : PSt → PSt
  | .tip es => .tip (es ++ [e])
  | .join es l r s q => .join (es ++ [e]) l r s q
/-- The indices of a new entry. -/
def EOk (e : PEnt) : PSt → Prop
  | .tip _ => e.li = 0 ∧ e.ri = 0
  | .join _ l r _ _ => e.li < l.es.length ∧ e.ri < r.es.length

theorem push_es (e : PEnt) (st : PSt) : (push e st).es = st.es ++ [e] := by cases st <;> rfl
theorem push_have (e : PEnt) (st : PSt) : have' (push e st) = have' st + 1 := by cases st <;> simp [push, have']; omega

theorem Even.capZ {t : Tr} {st : PSt} (h : Even t st) : st.es.length ≤ t.cap := by cases t <;> cases st <;> first | exact h.elim | exact h | exact h.1
theorem Even.mostZ : ∀ {t : Tr} {st : PSt}, Even t st → have' st ≤ most t
  | .tip _, .tip _, h => h
  | .join .., .join .., h => by
      have h1 := Even.mostZ h.2.2.2.1
      have h2 := Even.mostZ h.2.2.2.2
      have := h.1
      simp only [have', most]; omega
  | .tip _, .join .., h => h.elim
  | .join .., .tip _, h => h.elim

/-- A full list makes no entry. -/
theorem next_full {t : Tr} {k x : Nat} {st : PSt} (h : Even t st) (hf : t.cap ≤ st.es.length) : nextP c t k x st = pure (false, st) := by
  cases t <;> cases st
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]
  · exact h.elim
  · exact h.elim
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]

/-! ### Memory -/

/-- The memory of the subtree of `i`. -/
def SubO (T : Tab) (i a : Nat) : Prop := ∃ j, Sub i j ∧ j < 2 * T.tip0 ∧ Own T j a

theorem Same.trans {A : Nat → Prop} {s t u : MachineState} (h : Same T A s t) (h' : Same T A t u) : Same T A s u := fun a ha h1 h2 => (h' a ha h1 h2).trans (h a ha h1 h2)
theorem Same.mono {A B : Nat → Prop} {s t : MachineState} (h : Same T A s t) (hA : ∀ a, A a → B a) : Same T B s t := fun a ha h1 h2 => h a ha h1 fun h3 => h2 (hA a h3)
theorem Same.of_eq {A : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : Same T A s t := fun _ _ _ _ => h _
theorem Same.own (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (h : Same T A s t) {j : Nat} (hj : j < 2 * T.tip0) {a : Nat} (ho : Own T j a) (hA : ¬ A a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h a (own_scrZ hT hj ho).2 (own_scrZ hT hj ho).1 hA

theorem Keep.trans {s t u : MachineState} (h : Keep T s t) (h' : Keep T t u) : Keep T s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) (fun _ h => h), fun a ha => (h'.2 a ha).trans (h.2 a ha)⟩
theorem Keep.of_eq {s t : MachineState} (h : RegsPreserved allClob s t) (h' : ∀ a, t.getMem a = s.getMem a) : Keep T s t := ⟨h, fun a _ => h' a⟩

/-- A node that is not in the subtree of `i` has no address there. -/
theorem SubO.not (hT : TabOK T) {i j a : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 2 * T.tip0) (ho : Own T j a) (h : ¬ Sub i j) : ¬ SubO T i a := fun ⟨k, h1, h2, h3⟩ =>
  h (hT.sep k j a (hi.trans h1.geZ) h2 hj hj' h3 ho ▸ h1)

/-! ### The statements -/

structure Inv (T : Tab) (i : Nat) (s u : MachineState) : Prop where
  env : Env T u
  keep : Keep T s u
  same : Same T (SubO T i) s u

def NextPost (b : Word) (T : Tab) (t : Tr) (i : Nat) (st : PSt) (s u : MachineState) (y : Bool × PSt) (κ m : Nat) : Prop :=
  Inv T i s u ∧ Even t y.2 ∧ m + have' st = have' y.2 ∧
  if y.1 = true then κ + cP ≤ cJ * m ∧ ∃ st0 e, y.2 = push e st0 ∧ st0.es.length = st.es.length ∧ st.es.length < t.cap ∧ u.pc = ad b 63 ∧ AtS T u i st.es.length ∧ ERegs u e ∧
    EOk e st0 ∧ LazyAt T u t i st.es.length st0
  else κ ≤ cJ * m + fz t ∧ u.pc = ad b 116 ∧ y.2.es.length = st.es.length ∧ LazyAt T u t i st.es.length y.2

def NextOK (image : Image) (b : Word) (T : Tab) (c : Ctx) (t : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (st : PSt), s.pc = ad b 42 → Env T s → AtN T s i → LazyAt T s t i st.es.length st → Even t st →
    AmtSafe image s (nextP c t k x st) (cJ * (most t - have' st) + fz t) (NextPost b T t i st s)

/-- The program is at the join `i`; s9 is the number of its entries, but not at the root. -/
def AtJ (T : Tab) (s : MachineState) (i n : Nat) : Prop := ∃ n', AtS T s i n' ∧ (i ≠ 1 → n' = n)

/-- State of the loop of `fillP`. -/
structure HalfOK (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s : MachineState) : Prop where
  lazy : LazyAt T s (.join β n tl tr) i rd (.join es h.l h.r h.s h.q)
  ll : h.l.es.length = (h.s + 1) / 2
  lr : h.r.es.length = h.s / 2
  el : Even tl h.l
  er : Even tr h.r

def FillPost (b : Word) (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s u : MachineState) (y : Bool × HalfP) (κ m : Nat) : Prop :=
  Inv T i s u ∧ HalfOK T β n tl tr i rd es y.2 u ∧ m + have' h.l + have' h.r = have' y.2.l + have' y.2.r ∧
  if y.1 = true then κ ≤ cJ * m + 2 ∧ u.pc = ad b 56 ∧ y.2.q ≠ [] ∧ AtJ T u i es.length
  else κ ≤ cJ * m + 8 + max (fz tl) (fz tr) ∧ u.pc = ad b 116 ∧ y.2.q = []

def FillOK (image : Image) (b : Word) (T : Tab) (c : Ctx) (β n : Nat) (tl tr : Tr) (i k x rd : Nat) (es : List PEnt) (fuel : Nat) (h : HalfP) : Prop :=
  ∀ s : MachineState, s.pc = ad b 48 → Env T s → AtJ T s i es.length → HalfOK T β n tl tr i rd es h s →
    AmtSafe image s (fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) fuel h)
      (cJ * (most tl + most tr - (have' h.l + have' h.r)) + 8 + max (fz tl) (fz tr)) (FillPost b T β n tl tr i rd es h s)

/-! ### One entry goes to the parent -/

/-- The child after `m1_put`. -/
theorem lazy_push (hT : TabOK T) {u v : MachineState} {t : Tr} {i k x : Nat} {st0 : PSt} {e : PEnt} (hF : Fits T c t i k x) (hi : 2 ≤ i)
    (h : LazyAt T u t i st0.es.length st0) (he : EOk e st0) (hc : st0.es.length < t.cap) (hN : NodeL T v i (st0.es.length + 1) (st0.es ++ [e]))
    (hw : ∀ a, Tab.sa i + 8 ≤ a → a < Tab.sa i + 32 → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a))
    (hm : ∀ j, Sub i j → j ≠ i → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a)) :
    LazyAt T v t i (st0.es.length + 1) (push e st0) := by
  cases t with
  | tip r =>
    cases st0 with
    | join => exact h.elim
    | tip es =>
      refine ⟨hN, by simpa [PSt.es, Tr.cap] using hc, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact h.2.2 y hy
      · rw [List.mem_singleton.mp hy]; exact he
  | join β n tl tr =>
    cases st0 with
    | tip => exact h.elim
    | join es l r st q =>
      obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
      obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
      have sl : ∀ j, Sub (2 * i) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 0) (by omega) hj, by have := hj.geZ; omega⟩
      have sr : ∀ j, Sub (2 * i + 1) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 1) (by omega) hj, by have := hj.geZ; omega⟩
      have n6 := h6.nodeZ (by omega)
      have n7 := h7.nodeZ (by omega)
      refine ⟨fun _ => hN, (hw _ (by omega) (by omega)).trans h2, h3.frameZ h5 hw ?_ ?_, fun y hy => ?_, h5, ?_, ?_⟩
      · exact fun j hj => hm (2 * i) (sl _ (Sub.reflZ _)).1 (by omega) f6.ltZ _ (Or.inr ⟨⟨by omega, f6.ltZ⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
      · exact fun j hj => hm (2 * i + 1) (sr _ (Sub.reflZ _)).1 (by omega) f7.ltZ _ (Or.inr ⟨⟨by omega, f7.ltZ⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
      · rcases List.mem_append.mp hy with hy | hy
        · exact h4 y hy
        · rw [List.mem_singleton.mp hy]; exact he
      · exact LazyAt.frameZ hT f6 (by omega) (fun j hj => hm j (sl j hj).1 (sl j hj).2) h6
      · exact LazyAt.frameZ hT f7 (by omega) (fun j hj => hm j (sr j hj).1 (sr j hj).2) h7

theorem cap_room (hT : TabOK T) {t : Tr} {i k x : Nat} (hF : Fits T c t i k x) (hi : 2 ≤ i) : t.cap ≤ T.room i := by
  cases t with
  | tip r => rw [Tab.room, if_neg (by have := hF.1; omega)]; exact hF.2.2.1.le
  | join β n l r => rw [Tab.room, if_pos hF.2.1]; have := (hF.2.2.1 (by omega)).1; simp only [Tr.cap]; omega

/-! ### The loop -/

/-- `NodeL` does not depend on the state words 1 to 3. -/
theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.NodeL.frameW (hT : TabOK T) {s t : MachineState} {i rd : Nat} {es : List PEnt} (hi : T.Nd i)
    (hm : ∀ a, Own T i a → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (h : NodeL T s i rd es) : NodeL T t i rd es := by
  have hr := h.room
  have h0 := hT.tip0.2
  have hi2 := hi.2
  have g1 := hT.eb i hi
  have g2 := hT.lb i hi
  have he : ∀ j < es.length, ∀ z < 24, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩) (by unfold Tab.sa; omega)
  have hl : ∀ j < es.length, lw t (T.eb i) j = lw s (T.eb i) j := fun j hj => by unfold lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, fld f t (T.eb i) j = fld f s (T.eb i) j := fun f j hj => by unfold fld; rw [hl j hj]
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩) (by omega)).trans h.cnt, hr, h.le, fun j hj => ?_, fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · obtain ⟨h1, h2⟩ := h.bk x hx
    exact ⟨(hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩) (by unfold Tab.sa; omega)).trans h1, Chain.frameZ (fun j hj => he j hj 16 (by omega)) _
      (fun j hj => lt_of_lt_of_le (List.mem_range.mp (List.mem_of_mem_filter hj)) h.le) h2⟩

/-- One turn of `fillP`. -/
theorem fill_step (hb : SrAt image b) (hT : TabOK T) (hPut : PutS image b T) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : Fits T c (.join β n tl tr) i k x)
    (hL : NextOK image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) (fuel : Nat) (h : HalfP)
    (hIH : ∀ h' : HalfP, h'.s = h.s + 1 → FillOK image b T c β n tl tr i k x rd es fuel h') : FillOK image b T c β n tl tr i k x rd es (fuel + 1) h := by
  intro s hpc hE ⟨n', hA, hn'⟩ H
  obtain ⟨z1, z2, ⟨e0', ps, w0, w1, w2, w3⟩, z4, z5, z6, z7⟩ := H.lazy
  obtain ⟨i1, i2, _, f4, _, fl, fr⟩ := hF
  have hll := H.ll
  have hlr := H.lr
  have ml := Even.mostZ H.el
  have mr := Even.mostZ H.er
  have il := fl.ltZ
  have ir := fr.ltZ
  have zl : LazyAt T s tl (2 * i) h.l.es.length h.l := by rwa [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega] at z6
  have zr : LazyAt T s tr (2 * i + 1) h.r.es.length h.r := by rwa [show min (h.s / 2) h.r.es.length = h.r.es.length by omega] at z7
  have rl := (zl.nodeZ (by omega)).room
  have rr := (zr.nodeZ (by omega)).room
  have cl := (hT.cap (2 * i) ⟨by omega, il⟩).2.2
  have cr := (hT.cap (2 * i + 1) ⟨by omega, ir⟩).2.2
  set B := cJ * (most tl + most tr - (have' h.l + have' h.r)) with hB
  have hh : hd1 ps < 2 ^ 64 := by
    cases ps with
    | nil => decide
    | cons j ps =>
      have := z5 _ (by rw [w0]; exact List.mem_cons_self)
      simp only [hd1]
      split_ifs at this <;> dsimp only at this <;> omega
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := look_blk hb hT hpc hE (by omega) hA w2 hh
  cases ps with
  | cons j ps =>
    have hq : h.q ≠ [] := by rw [w0]; simp
    rw [fillP, if_pos (by simpa using hq)]
    refine (AmtSafe.steps (k1 := 2) (K := 0) a1 le_rfl le_rfl (AmtSafe.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨⟨E1, Keep.of_eq K1 M1, Same.of_eq M1⟩, ⟨LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨i1, i2, by assumption, f4, by assumption, fl, fr⟩ i1 (fun _ _ _ _ _ => M1 _) H.lazy, hll, hlr, H.el, H.er⟩, by dsimp only; omega, ?_⟩
    simp only [if_true]
    exact ⟨by omega, by rw [p1, if_neg (by simp [hd1])], hq, n', A1, hn'⟩
  | nil =>
    have hq : h.q = [] := w0
    obtain ⟨t2, a2, p2, E2, A2, K2', M2'⟩ := down_blk hb hT (by rw [p1]; rfl) E1 i1 i2 A1 ((M1 _).trans z2)
    have M2 : ∀ a, t2.getMem a = s.getMem a := fun a => (M2' a).trans (M1 a)
    have K2 : Keep T s t2 := (Keep.of_eq K1 M1).trans (Keep.of_eq K2' M2')
    rw [fillP, if_neg (by simp [hq])]
    rcases Nat.mod_two_eq_zero_or_one h.s with hs | hs
    · -- left child
      have e0 : h.s % 2 = 0 := by omega
      have e1 : (h.s + 1) % 2 = 1 := by omega
      rw [e0] at A2
      simp only [e0, if_true]
      have F2 : LazyAt T t2 tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) (fun j _ _ a _ => M2 _) zl
      have G := hL t2 h.l p2 E2 A2 F2 H.el
      refine (AmtSafe.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega) (AmtSafe.bind G (by dsimp only [B, cJ]; omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        (I.same.own hT h3 ho (SubO.not hT (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i + 1) j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
        nS j (fun h => Sub.neZ i1 h hj) ((by omega : 1 ≤ 2 * i + 1).trans hj.geZ)
      have Yu : LazyAt T u tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) nO zr
      have Iu : Inv T i s u := ⟨I.env, K2.trans I.keep, (Same.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 0) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine AmtSafe.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_, fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) l'.es.length = h.l.es.length by omega]; exact v6, by rw [show min (h.s / 2) h.r.es.length = h.r.es.length by omega]; exact Yu⟩, v5.trans H.ll, H.lr, v1, H.er⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by dsimp only [cJ] at v3 ⊢; omega, v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have P := hPut u i h.s n2 e st0.es h.r.es v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, if_true] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := P v8 v9 (lt_of_lt_of_le v6 (cap_room hT fl (by omega))) (by omega) (by omega) (v11.nodeZ (by omega)) (Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : LazyAt T v tl (2 * i) (st0.es.length + 1) (push e st0) := lazy_push hT fl (by omega) v11 v10 v6 N3 (fun a h1 h2 =>
            S3.own hT (j := 2 * i) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i).trans h1.geZ) h3)
        have Yv : LazyAt T v tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact absurd h4.geZ (by omega)) ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hp := push_have e st0
        have mst := Even.mostZ v1
        have Iv : Inv T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i, Sub.upZ (e := 0) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨push e st0, h.r, h.s + 1, newP β (push e st0).es h.r.es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [push_es, ← f4]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega, fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv, by rw [show min ((h.s + 1) / 2) h.r.es.length = h.r.es.length by omega]; exact Yv⟩, by dsimp only; omega, by dsimp only; omega, v1, H.er⟩
        refine (AmtSafe.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by dsimp only [cJ, cP, B] at v3 ⊢; omega) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by dsimp only [cJ, cP] at v3 j4 ⊢; omega, j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by dsimp only [cJ, cP] at v3 j4 ⊢; omega, j4.2⟩
    · -- right child
      have e0 : h.s % 2 = 1 := by omega
      have e1 : (h.s + 1) % 2 = 0 := by omega
      rw [e0] at A2
      simp only [e0, one_ne_zero, if_false]
      have F2 : LazyAt T t2 tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) (fun j _ _ a _ => M2 _) zr
      have G := hR t2 h.r p2 E2 A2 F2 H.er
      refine (AmtSafe.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega) (AmtSafe.bind G (by dsimp only [B, cJ]; omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i + 1) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        (I.same.own hT h3 ho (SubO.not hT (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i) j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
        nS j (fun h => Sub.neZ i1 hj h) ((by omega : 1 ≤ 2 * i).trans hj.geZ)
      have Yu : LazyAt T u tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) nO zl
      have Iu : Inv T i s u := ⟨I.env, K2.trans I.keep, (Same.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 1) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine AmtSafe.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_, fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yu, by rw [show min (h.s / 2) l'.es.length = h.r.es.length by omega]; exact v6⟩, H.ll, v5.trans H.lr, H.el, v1⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by dsimp only [cJ] at v3 ⊢; omega, v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have P := hPut u i h.s n2 e st0.es h.l.es v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, one_ne_zero, if_false] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := P v8 v9 (lt_of_lt_of_le v6 (cap_room hT fr (by omega))) (by omega) (by omega) (v11.nodeZ (by omega)) (Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i + 1 → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i + 1) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : LazyAt T v tr (2 * i + 1) (st0.es.length + 1) (push e st0) := lazy_push hT fr (by omega) v11 v10 v6 N3 (fun a h1 h2 =>
            S3.own hT (j := 2 * i + 1) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h3)
        have Yv : LazyAt T v tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact Sub.neZ i1 h4 (Sub.reflZ _)) ((by omega : 1 ≤ 2 * i).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i + 1) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hp := push_have e st0
        have mst := Even.mostZ v1
        have Iv : Inv T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i + 1, Sub.upZ (e := 1) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨h.l, push e st0, h.s + 1, newP β h.l.es (push e st0).es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [push_es, ← f4]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega, fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yv, by rw [show min ((h.s + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv⟩, by dsimp only; omega, by dsimp only; omega, H.el, v1⟩
        refine (AmtSafe.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by dsimp only [cJ, cP, B] at v3 ⊢; omega) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by dsimp only [cJ, cP] at v3 j4 ⊢; omega, j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by dsimp only [cJ, cP] at v3 j4 ⊢; omega, j4.2⟩

theorem fill_ok (hb : SrAt image b) (hT : TabOK T) (hPut : PutS image b T) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : Fits T c (.join β n tl tr) i k x)
    (hL : NextOK image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    ∀ (fuel : Nat) (h : HalfP), tl.cap + tr.cap ≤ fuel + h.s → FillOK image b T c β n tl tr i k x rd es fuel h
  | 0, h, hs => by
      intro s hpc hE hA H
      have hcap : tl.cap = tr.cap := hF.2.2.2.2.1
      have h1 := Even.capZ H.el
      have h2 := Even.capZ H.er
      have h3 := H.ll
      have h4 := H.lr
      have e : fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 0 h = fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 1 h := by
        rw [fillP, fillP]
        cases hq : h.q with
        | cons p q => simp
        | nil =>
          rw [if_neg (by simp), if_pos (by omega), next_full H.el (by omega)]
          simp [← hq]
      rw [e]
      refine fill_step hb hT hPut hF hL hR 0 h (fun h' hs' s' _ _ _ H' => ?_) s hpc hE hA H
      have h1 := Even.capZ H'.el
      have h2 := Even.capZ H'.er
      have h3 := H'.ll
      have h4 := H'.lr
      omega
  | fuel + 1, h, hs => fill_step hb hT hPut hF hL hR fuel h fun h' hs' => fill_ok hb hT hPut hF hL hR fuel h' (by omega)

/-! ### A nonce node -/

theorem env_same (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (hm : Same T A s t) (hA : ∀ a, A a → 0x110000 ≤ a ∧ a < srTabHi) (h : Env T s)
    (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r) : Env T t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => ?_, fun i h1 h2 => ?_⟩
  · have h0 := hT.tb
    have h3 := hT.tbo (T.tb + 64 * d + 8 * k) (by omega) (by omega)
    exact (hm _ (by omega) h3.1 (fun h => by have := hA _ h; omega)).trans (h.tab d hd k hk)
  · have g1 := hT.hp
    have g2 := hT.hpo
    have g3 := hT.F
    have key : ∀ x < 64, t.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) = s.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) := fun x hx =>
      hm _ (by omega) (by unfold Scr; omega) (fun h => by have := hA _ h; omega)
    obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := h.inp i h1 h2
    have e8 : ∀ x, BitVec.ofNat 64 x + 8#64 = BitVec.ofNat 64 (x + 8) := fun x => ad8 x 8
    have e16 : ∀ x, BitVec.ofNat 64 x + 16#64 = BitVec.ofNat 64 (x + 16) := fun x => ad8 x 16
    rw [e8] at a1 b1; rw [e16] at a2 b2
    refine ⟨⟨(key 0 (by omega)).trans a0, ?_, ?_⟩, (key 32 (by omega)).trans b0, ?_, ?_⟩
    · rw [e8]; exact (key 8 (by omega)).trans a1
    · rw [e16]; exact (key 16 (by omega)).trans a2
    · rw [e8]; exact (key 40 (by omega)).trans b1
    · rw [e16]; exact (key 48 (by omega)).trans b2

theorem next_tip (hb : SrAt image b) (hT : TabOK T) {r i k x : Nat} (hF : Fits T c (.tip r) i k x) : NextOK image b T c (.tip r) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | join => exact hZ.elim
  | tip es =>
  obtain ⟨f1, f2, rfl, f4, f5⟩ := hF
  have g0 := hT.tip0
  have hN := hZ.1
  have hl : es.length ≤ T.R := hV
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk hb hT hpc hE f2 hA hN.cnt
  rw [if_pos f1] at p1
  obtain ⟨t2, a2, p2, E2, A2, K2, M2⟩ := tip_blk hb hT p1 E1 A1 hl
  have I2 : Inv T i s t2 := ⟨E2, (Keep.of_eq K1 M1).trans (Keep.of_eq K2 M2), Same.of_eq fun a => (M2 a).trans (M1 a)⟩
  have Z2 : LazyAt T t2 (.tip T.R) i es.length (.tip es) := LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega) (fun _ _ _ _ _ => (M2 _).trans (M1 _)) hZ
  rw [nextP]
  by_cases hlt : es.length < T.R
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    simp only [tipP, bind_assoc, pure_bind, f4]
    obtain ⟨t3, a3, p3, r3, K3, M3⟩ := call_step_safe (callAt (i := 39) hb.search.body 23 396 0x538000ef#32 _ rfl rfl (by decide) (by decide)) t2 (by rw [p2])
    have k3 : ∀ r, r ≠ .x1 → t3.getReg r = t2.getReg r := fun r hr => K3 r (by simpa using hr)
    have E3 : Env T t3 := Env.keepZ E2 (K3.mono (by decide)) M3
    have H := htip_spec hb hT t3 p3 E3 f1 f2 ((Nat.log2_lt (by omega)).mpr (by omega)) ⟨(k3 _ (by decide)).trans A2.1.1, (k3 _ (by decide)).trans A2.1.2⟩ ((k3 _ (by decide)).trans A2.2.2) (f5 _ hlt)
    refine (AmtSafe.steps (k1 := 6) (K := 56) ((a1.trans a2).trans a3) (by omega) (by omega) (AmtSafe.bind H le_rfl ?_)).mono (by simp only [most, have', cJ]; omega) (fun _ _ _ _ _ h => h)
    rintro u a κ m hκ ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    have kr : ∀ r, r ∉ hCl → r ≠ .x1 → u.getReg r = t2.getReg r := fun r hr h1 => (h5 r hr).trans (k3 r h1)
    have hF' := hT.F
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have S : Same T (fun _ => False) t2 u := fun a ha hs _ => by
      rw [h6 _ (fun r hr => by
        rw [tn (by omega)]; unfold Scr at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> dsimp only <;> omega), M3]
    have Eu : Env T u := env_same hT S (fun _ h => h.elim) E2 (fun r hr => kr r ((by decide : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ hCl) r hr)
      ((by decide : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ≠ .x1) r hr))
    have Ku : Keep T t2 u := ⟨K3.trans h5 (by decide) (by decide), fun a ha => by
      rw [h6 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have q1 := ha (0x1000, 0x1060) (by simp)
        have q2 := ha (T.F + 112, T.F + 144) (by simp)
        rcases hr with rfl | rfl <;> dsimp only at q1 q2 ⊢ <;> omega), M3]⟩
    refine AmtSafe.pure ⟨⟨Eu, I2.keep.trans Ku, I2.same.trans (S.mono fun _ h => h.elim)⟩, by simpa [Even] using hlt, by simp [have']; omega, ?_⟩
    simp only [if_true]
    refine ⟨by dsimp only [cP, cJ]; omega, .tip es, ⟨merkleNodeOf a, 0, 0⟩, rfl, rfl, hlt, ?_, ?_, ?_, ⟨rfl, rfl⟩, ?_⟩
    · rw [h1, r3]; exact adad b 62 1
    · exact ⟨⟨(kr _ (by decide) (by decide)).trans A2.1.1, (kr _ (by decide) (by decide)).trans A2.1.2⟩, (kr _ (by decide) (by decide)).trans A2.2.1, (kr _ (by decide) (by decide)).trans A2.2.2⟩
    · exact ⟨h2, h3, merkle_hiBit_zero (inMerkle_merkleNodeOf a), h4, Nat.two_pow_pos 16, Nat.two_pow_pos 16⟩
    · exact LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega) (fun j _ h2 a ho => S.own hT h2 ho id) Z2
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (AmtSafe.steps (k1 := 5) (K := 0) (a1.trans a2) (by omega) (by omega) (AmtSafe.pure ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨I2, hV, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [fz]; omega, p2, trivial, Z2⟩

/-! ### A join, and the induction -/

theorem next_join (hb : SrAt image b) (hT : TabOK T) (hPut : PutS image b T) (hPair : PairS image b T c) {β n : Nat} {tl tr : Tr} {i k x : Nat} (hF : Fits T c (.join β n tl tr) i k x) (hi : 2 ≤ i)
    (hL : NextOK image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) : NextOK image b T c (.join β n tl tr) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | tip => exact hZ.elim
  | join es l r hs q =>
  have hF' := hF
  obtain ⟨_, f2, f3, _, _, fl, fr⟩ := hF
  obtain ⟨f3, f3'⟩ := f3 (by omega)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hV
  have hN := hZ.1 (by omega)
  have ml := Even.mostZ v4
  have mr := Even.mostZ v5
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk hb hT hpc hE (by omega) hA hN.cnt
  rw [if_neg (by omega)] at p1
  obtain ⟨t2, a2, p2, E2, A2, K2, M2⟩ := cap_blk hb hT p1 E1 ⟨hi, by omega⟩ f2 A1 hN.room
  have I2 : Inv T i s t2 := ⟨E2, (Keep.of_eq K1 M1).trans (Keep.of_eq K2 M2), Same.of_eq fun a => (M2 a).trans (M1 a)⟩
  have Z2 : LazyAt T t2 (.join β n tl tr) i es.length (.join es l r hs q) := LazyAt.frameZ hT hF' (by omega) (fun _ _ _ _ _ => (M2 _).trans (M1 _)) hZ
  rw [nextP]
  by_cases hlt : es.length < n
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    have G := fill_ok hb hT hPut hF' hL hR (rd := es.length) (es := es) (tl.cap + tr.cap) ⟨l, r, hs, q⟩ (by omega) t2 p2 E2 ⟨_, A2, fun _ => rfl⟩ ⟨Z2, v2, v3, v4, v5⟩
    dsimp only at G
    refine (AmtSafe.steps (k1 := 6) (K := cJ * (most (.join β n tl tr) - have' (.join es l r hs q)) + 8 + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega)
      (AmtSafe.bind G (by simp only [most, have', cJ]; omega) ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    rintro u ⟨ok, h⟩ κ m hκ ⟨I, H, u1, u2⟩
    dsimp only at H u1 u2 ⊢
    have Iu : Inv T i s u := ⟨I.env, I2.keep.trans I.keep, I2.same.trans I.same⟩
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at u2 ⊢
      refine AmtSafe.pure ⟨Iu, ⟨v1, H.ll, H.lr, H.el, H.er⟩, by simp only [have']; omega, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      exact ⟨by simp only [fz, cJ] at u2 ⊢; omega, u2.2.1, rfl, H.lazy⟩
    | true =>
      simp only [if_true] at u2
      obtain ⟨u2, u3, u4, n', u5, u6⟩ := u2
      obtain rfl := u6 (by omega)
      obtain ⟨hl, hr, hs', hq⟩ := h
      cases hq with
      | nil => exact absurd rfl u4
      | cons p q' =>
      dsimp only at H u1 ⊢
      obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := H.lazy
      have n6 := z6.nodeZ (by omega)
      have n7 := z7.nodeZ (by omega)
      have zp := z5 p List.mem_cons_self
      have P := hPair u i hs' es.length k x p q' hl hr u3 I.env ⟨hi, by omega⟩ f2 u5 f3' z2 z3 n6.ents n7.ents n6.room n7.room zp.1 zp.2
      have ml' := Even.mostZ H.el
      have mr' := Even.mostZ H.er
      dsimp only at ml' mr'
      refine AmtSafe.bind P (by simp only [most, have', cJ] at u2 ⊢; omega) ?_
      rintro w e κ' m' hκ' ⟨rfl, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩
      have oth : ∀ j, j ≠ i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        w8.own hT h3 ho fun h4 => h1 (hT.sep j i a h2 h3 (by omega) (by omega) ho (Or.inl ⟨by omega, by omega⟩))
      refine AmtSafe.pure ⟨⟨w2, Iu.keep.trans w9, Iu.same.trans (w8.mono fun a h => ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩,
        ⟨by simpa using hlt, H.ll, H.lr, H.el, H.er⟩, by simp only [have', List.length_append, List.length_singleton]; omega, ?_⟩
      simp only [if_true]
      refine ⟨by simp only [cJ, cP] at u2 ⊢; omega, .join es hl hr hs' q', e, rfl, rfl, hlt, w1, w3, w4, ⟨by rw [w5]; exact zp.1, by rw [w6]; exact zp.2⟩, ?_⟩
      refine ⟨fun h1 => NodeL.frameW hT ⟨hi, by omega⟩ (fun a ho h2 => w8.own hT (by omega) ho fun h3 => h2 ⟨by omega, h3.2⟩) (z1 h1), ?_, w7, z4,
        fun y hy => z5 y (List.mem_cons_of_mem _ hy), ?_, ?_⟩
      · exact (w8.own hT (j := i) (by omega) (Or.inl ⟨by omega, by omega⟩) (by omega)).trans z2
      · exact LazyAt.frameZ hT fl (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z6
      · exact LazyAt.frameZ hT fr (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z7
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (AmtSafe.steps (k1 := 6) (K := 0) (a1.trans a2) (by omega) (by omega) (AmtSafe.pure ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨I2, ⟨v1, v2, v3, v4, v5⟩, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [fz]; omega, p2, trivial, Z2⟩

/-- **The lazy phase below the root.** -/
theorem next_spec (hb : SrAt image b) (hT : TabOK T) (hPut : PutS image b T) (hPair : PairS image b T c) : ∀ (t : Tr) (i k x : Nat), Fits T c t i k x → 2 ≤ i → NextOK image b T c t i k x
  | .tip _, _, _, _, hF, _ => next_tip hb hT hF
  | .join _ _ tl tr, i, k, x, hF, hi => next_join hb hT hPut hPair hF hi (next_spec hb hT hPut hPair tl _ _ _ hF.2.2.2.2.2.1 (by omega))
      (next_spec hb hT hPut hPair tr _ _ _ hF.2.2.2.2.2.2 (by omega))

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyTree
