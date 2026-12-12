import ShrincsGolfCandidate.Match.Machine.TreeLeafChain
import ShrincsGolfCandidate.Match.Machine.HtVerDbl

section
-- (merged from ShrincsGolfCandidate/Match/Machine/TreeLeafDbl.lean)
/-! # `ht_leaf`: the tail stub of the doubled leaves (cold VM calling native `hout_nodem`) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Bit `l` of the mask is `dblN l`, for any flags. -/
theorem mask_bit {l : Nat} (hl : l < 4) :
    (BitVec.ofNat 64 13 >>> ((BitVec.ofNat 64 l).toNat % 64)) &&& 1#64 = BitVec.ofNat 64 (dblN l) := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Registers the stub may change. -/
def dblClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x17, .x28]

theorem decode_jr_t3 : decodeInstruction 0x000e0067#32 = some (.base (.JALR .x0 .x28 0#12)) := rfl

/-- `jalr zero, 0(t3)` (safe). -/
theorem safeSteps_jr_t3 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x000e0067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    SafeSteps image s 1 1 (s.setPC (s.getReg .x28 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_jr_t3]
  have hs : ordinaryStep s (.base (.JALR .x0 .x28 0#12)) = some (s.setPC (s.getReg .x28 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact SafeSteps.step hf hs (by simp [SafeInstr, memAccess]) (SafeSteps.refl _)

theorem safeLeafJmp_step {image : Image} {pc target : Word} (h : LeafJmpAt image pc target) (s : MachineState) (hpc : s.pc = pc) :
    SafeSteps image s 1 1 (s.setPC target) := by
  obtain ⟨w, off, hc, hd, ht⟩ := h
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; exact (BitVec.add_zero pc).symm), hd]
  have e := SafeSteps.of_j hf
  rwa [hpc, ht] at e

def dbA : List (BitVec 32) := dblC0
def dbB : List (BitVec 32) := (dblC1.drop 0).take 22
def dbC : List (BitVec 32) := (dblC1.drop 23).take 1
def dbD : List (BitVec 32) := (dblC2.drop 0).take 5
shrincs_block dbAS := symRun {} dbA 0x1000#64 30
shrincs_block dbBS := symRun { noAlias := true } dbB 0x1000#64 60
shrincs_block dbCS := symRun {} dbC 0x1000#64 30
shrincs_block dbDS := symRun {} dbD 0x1000#64 30

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T)
include hT

/-- **The leaf stub** (cold VM calling native `hout_nodem`), entered by `jal ra` with the first answer at `ADDR_HOUT` and the leaf block (64 bytes) at `a0`. -/
theorem dbl_spec (hhout_lt : T.hout_nodem.toNat < SG_PC_COLD_BASE.toNat)
    (s : MachineState) (hpc : s.pc = T.dbl) {l tree lf A : Nat} {a : BitVec 256} (hl : l < 4) (hlf : lf < 4096)
    (hgp : s.getReg .x3 = 0x1000#64) (h8 : s.getReg .x8 = BitVec.ofNat 64 l) (h9 : s.getReg .x9 = BitVec.ofNat 64 tree) (h18 : s.getReg .x18 = BitVec.ofNat 64 lf)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (hA1 : 0x1600 ≤ A) (hA2 : A + 64 ≤ 0x1780) (hA3 : A % 8 = 0) (hA : HoutAt s a) :
    HybridSimRun s (leafFinM l tree lf a) 1090 (fun t nd c => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      RegsPreserved dblClob s t ∧ MemEqOutside [(0x1000, 0x1060), (A, A + 64)] s t ∧ Cost c (190 + 900 * dblN l) (dblN l)) := by
  obtain ⟨rfl, _⟩ := hT.field.isSG
  have hid : ∀ r ∈ dblClob, r ∈ dblClob := fun _ h => h
  have hret_al : PC_SG_VM_NATIVE_RET &&& ~~~1#64 = PC_SG_VM_NATIVE_RET := by decide
  have hb : CodeAt coldSignImage (T.dbl + 0x0#64) dbA := by simpa only [dbA, BitVec.add_zero] using hT.dbl_s0
  have s1 := symRun_safe_reloc dbAS rfl hb s (by rw [hpc]; exact (BitVec.add_zero _).symm)
    (by simp [Result.obligsSafe, dbAS.res, Oblig.allSafe])
  have v5 : (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))).getReg .x5 = BitVec.ofNat 64 (dblN l) := by
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8]
    exact mask_bit hl
  have r1 : RegsPreserved dblClob s (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 : ∀ x, (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have c1 : dbAS.res.steps = 4 ∧ dbAS.res.cycles = 4 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at s1
  cases hd : DBL l
  · -- a single leaf: tail-jump into native `hout_nodem`
    have h0 : dblN l = 0 := dblN_single hd
    have e := v5; rw [h0] at e
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8] at e
    have p1 := bv_reloc_off T.dbl 0x0#64 (dbAS.res.pc.eval s) 0x10#64 (by
      simp only [dbAS.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h8, e]; decide)
    generalize hu : dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64)) = u at *
    have pu : u.pc = T.dbl + 0x10#64 := by rw [← hu, SymState.toState_pc, p1]
    have s2 := safeLeafJmp_step hT.dbl_j0 u pu
    have hcall : HybridSimRun (u.setPC T.hout_nodem) (pure ()) (16 + 24) (fun t _ c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 (leafNodeOf l a) ∧ InLeaf l (leafNodeOf l a) ∧
        RegsPreserved dblClob s t ∧ MemEqOutside [(0x1000, 0x1060), (A, A + 64)] s t ∧ c = ⟨37, 40, 0, 0⟩) := by
      refine FieldRun.hyb_of_native_steps (k_nat := 16) (cyc_nat := 16) hhout_lt fun h_nat hp_n h1_n _ h3_n _ _ hmem_n => ?_
      obtain ⟨y, s3, yp, y10, y11, y12, yr, ym⟩ := houtNodeM_spec hT.hout_nodem h_nat hp_n
        (h3_n.trans ((MachineState.getReg_setPC ..).trans ((r1 .x3 (by decide)).trans hgp))) a
        ((hmem_n _ (Or.inl (by decide))).trans ((MachineState.getMem_setPC ..).trans ((m1 _).trans (by simpa using hA 0 (by decide)))))
        ((hmem_n _ (Or.inl (by decide))).trans ((MachineState.getMem_setPC ..).trans ((m1 _).trans (hA 1 (by decide)))))
        ((hmem_n _ (Or.inl (by decide))).trans ((MachineState.getMem_setPC ..).trans ((m1 _).trans (hA 2 (by decide)))))
      refine ⟨y, 13, 16, by decide, le_rfl, s3, by rw [yp, h1_n, hret_al], yr.mono (by decide), fun x _ => ym x,
        by rw [guestAfterNative_pc, MachineState.getReg_setPC, ← hu]; rfl,
        by rw [leafNodeOf_single hd]; exact ⟨(guestAfterNative_getReg_out _ y (by decide)).trans y10,
          (guestAfterNative_getReg_out _ y (by decide)).trans y11,
          (guestAfterNative_getReg_out _ y (by decide)).trans y12⟩,
        inLeaf_leafNodeOf l a,
        (r1.trans (fun r _ => MachineState.getReg_setPC ..) hid hid).trans (guestAfterNative_regsPreserved _ y dblClob (by decide)) hid hid,
        fun x _ => (guestAfterNative_memEqOutside _ h_nat y [] hmem_n (fun b _ => ym b) x (by simp)).trans ((MachineState.getMem_setPC ..).trans (m1 x)),
        rfl⟩
    have hmap := hcall.map (fun _ => leafNodeOf l a)
    rw [show leafFinM l tree lf a = pure (leafNodeOf l a) by simp [leafFinM, hd]]
    simp only [map_pure] at hmap
    refine HybridSimRun.steps_run (s1.trans s2) (hmap.conseq le_rfl ?_) (by omega)
    rintro t nd c ⟨_, ⟨q1, q2, q3, q4, q5, rfl⟩, rfl⟩ _
    exact ⟨q1, q2, q3, q4, q5, by simp [Cost, ExecCost.add, h0]⟩
  · -- a doubled leaf: second hash + native `hout_nodem` + bitmask
    have h0 : dblN l = 1 := by simp [dblN, hd]
    have e := v5; rw [h0] at e
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8] at e
    have p1 := bv_reloc_off T.dbl 0x0#64 (dbAS.res.pc.eval s) 0x14#64 (by
      simp only [dbAS.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h8, e]; decide)
    have q10 : (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))).getReg .x10 = BitVec.ofNat 64 A :=
      (show _ = s.getReg .x10 from rfl).trans h10
    generalize hu : dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64)) = u at *
    have pu : u.pc = T.dbl + 0x14#64 := by rw [← hu, SymState.toState_pc, p1]
    have u8 := (r1 .x8 (by decide)).trans h8
    have u9 := (r1 .x9 (by decide)).trans h9
    have u18 := (r1 .x18 (by decide)).trans h18
    have u1 : u.getReg .x1 = s.getReg .x1 := by rw [← hu]; rfl
    have hAu : ∀ i < 4, u.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) = a.extractLsb' (64 * i) 64 := fun i hi => (m1 _).trans (hA i hi)
    have hAneW : ∀ x y : Word, (BitVec.ofNat 64 A + x = BitVec.ofNat 64 A + y) = (x = y) := fun x y =>
      propext ⟨fun h => by
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)] at this
        have := x.isLt; have := y.isLt; omega, fun h => by rw [h]⟩
    have hAc : ∀ i c, i < 64 → c < 0x1100 → (BitVec.ofNat 64 c = BitVec.ofNat 64 A + BitVec.ofNat 64 i) = False := fun i c hi hc =>
      propext ⟨fun h => by
        rw [bv_ofNat_add] at h
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        omega, False.elim⟩
    have w0 : u.getMem 4160#64 = a.extractLsb' 0 64 := by rw [show (4160#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 0) from by decide]; exact hAu 0 (by decide)
    have w1 : u.getMem 4168#64 = a.extractLsb' 64 64 := by rw [show (4168#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 1) from by decide]; exact hAu 1 (by decide)
    have w2 : u.getMem 4176#64 = a.extractLsb' 128 64 := by rw [show (4176#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 2) from by decide]; exact hAu 2 (by decide)
    have w3 : u.getMem 4184#64 = a.extractLsb' 192 64 := by rw [show (4184#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 3) from by decide]; exact hAu 3 (by decide)
    have s3 := symRun_safe_reloc dbBS rfl (piece (off' := 0x14#64) hT.dbl_s1 0 22 (by decide) rfl) u pu (by
      simp only [Result.obligsSafe, dbBS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, q10, and_true]
      simp only [bv_ofNat_add]
      oblwSafe)
    have c3 : dbBS.res.steps = 22 ∧ dbBS.res.cycles = 22 := ⟨rfl, rfl⟩
    rw [c3.1, c3.2] at s3
    have p3 := bv_reloc_off T.dbl 0x14#64 (dbBS.res.pc.eval u) 0x6c#64 (by simp [dbBS.res, E.eval])
    generalize hv : dbBS.res.st.toState u (dbBS.res.pc.eval u + (T.dbl + 0x14#64 - 0x1000#64)) = v at *
    have v5 : v.getReg .x5 = 0#64 := by rw [← hv]; rfl
    have v10 : v.getReg .x10 = BitVec.ofNat 64 A := by rw [← hv]; exact (show _ = u.getReg .x10 from rfl).trans q10
    have v11 : v.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by rw [← hv]; rfl
    have v12 : v.getReg .x12 = ADDR_HOUT := by rw [← hv]; rfl
    have v1 : v.getReg .x1 = s.getReg .x1 := by rw [← hv]; exact (show _ = u.getReg .x1 from rfl).trans u1
    have r3 : RegsPreserved dblClob u v := by rw [← hv]; exact SymState.regsPreserved rfl u _
    have m3 : MemEqOutside [(A, A + 64)] u v := fun x hx => by
      have h := hx (A, A + 64) (by simp)
      rw [← hv]
      apply memEval_eq_of_ne
      simp only [dbBS.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval, q10, List.forall_mem_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega)
    have hq : hashInput v = wireLeaf2 l tree lf a := by
      unfold wireLeaf2 wireRep
      apply hashInput_eq_mkQuery _ (BitVec.ofNat 64 A) 1 (by decide) _ v10 v11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      intro j hj
      rw [← hv]
      interval_cases j <;> simp only [SymState.toState_getMem, dbBS.res, memEval, Addr.eval, E.eval, BinOp.eval, u8, u9, q10, u18, w0, w1, w2, w3,
        Nat.reduceMul, hAc] <;> simp (config := { decide := true }) only [hAneW, ↓reduceIte]
      exact HtVer.hdr_rep l lf (by omega) (by omega)
    have pv : v.pc = (T.dbl + 0x14#64) + BitVec.ofNat 64 (4 * 22) := by rw [← hv, SymState.toState_pc, p3, BitVec.add_assoc]; rfl
    have hf : fetch coldSignImage v = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hT.dbl_s1 22 0x00000073#32 rfl v pv, decode_ecall]
    have hav := hashArgumentsValid_of v (BitVec.ofNat 64 A) ADDR_HOUT 1 v10 v11 v12 le_rfl (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hA3)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
    have hsafe : SafeHash v :=
      ⟨Or.inl (by rw [v10, v11]; dsimp only [VM_LO]; natw; omega),
       Or.inl (by rw [v12]; decide)⟩
    rw [show leafFinM l tree lf a = hQuery (wireLeaf2 l tree lf a) >>= fun a2 => pure (leafNodeOf l a2) by simp [leafFinM, hd]]
    refine HybridSimRun.steps_run (s1.trans s3) (m := 28 + 280)
      ((HybridSimRun.of_hash hf v5 hav hsafe hq).bind_flat (m₂ := 280) (fun w a2 c hw _ => ?_)) (by omega)
    obtain ⟨rfl, rfl⟩ := hw
    have hwo := writeHash_getMem_words v a2; rw [v12] at hwo
    have s4 := symRun_safe_reloc dbCS rfl (piece (off' := 0x70#64) hT.dbl_s1 23 1 (by decide) rfl) (writeHash v a2) (by rw [writeHash_pc, pv, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      (by simp [Result.obligsSafe, dbCS.res, Oblig.allSafe])
    have p4 := bv_reloc_off T.dbl 0x70#64 (dbCS.res.pc.eval (writeHash v a2)) 0x74#64 (by simp [dbCS.res, E.eval])
    generalize hw4 : dbCS.res.st.toState (writeHash v a2) (dbCS.res.pc.eval (writeHash v a2) + (T.dbl + 0x70#64 - 0x1000#64)) = w4 at *
    have t28 : w4.getReg .x28 = s.getReg .x1 := by
      rw [← hw4]; exact (show _ = (writeHash v a2).getReg .x1 from rfl).trans ((writeHash_getReg _ _ _).trans v1)
    have r4 : RegsPreserved dblClob (writeHash v a2) w4 := by rw [← hw4]; exact SymState.regsPreserved rfl _ _
    have m4 : ∀ x, w4.getMem x = (writeHash v a2).getMem x := by rw [← hw4]; exact SymState.memEq_of_nil rfl _ _
    have c4 : dbCS.res.steps = 1 ∧ dbCS.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [c4.1, c4.2] at s4
    obtain ⟨w5, s5, p5, ra5, r5, m5⟩ := safeCall_step hT.dbl_c1 w4 (by rw [← hw4, SymState.toState_pc, p4])
    have hcall : HybridSimRun w5 (pure ()) (16 + 24) (fun y _ cy =>
        y.pc = T.dbl + 0x78#64 ∧ y.getReg .x10 = nodeLo0 (merkleNodeOf a2) ∧
        y.getReg .x11 = nodeLo1 (merkleNodeOf a2) ∧ y.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf a2)) ∧
        RegsPreserved nativeOutRegs w5 y ∧ (∀ x, y.getMem x = w5.getMem x) ∧ cy = ⟨37, 40, 0, 0⟩) := by
      refine FieldRun.hyb_of_native_steps (k_nat := 16) (cyc_nat := 16) (p5 ▸ hhout_lt) fun h_nat hp_n h1_n _ h3_n _ _ hmem_n => ?_
      obtain ⟨y, s6, yp, y10, y11, y12, yr, ym⟩ := houtNodeM_spec hT.hout_nodem h_nat (hp_n.trans p5)
        (h3_n.trans ((r5 .x3 (by decide)).trans ((r4 .x3 (by decide)).trans ((writeHash_getReg _ _ _).trans ((r3 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)))))) a2
        ((hmem_n _ (Or.inl (by decide))).trans ((m5 _).trans ((m4 _).trans (by simpa using hwo.1))))
        ((hmem_n _ (Or.inl (by decide))).trans ((m5 _).trans ((m4 _).trans hwo.2.1)))
        ((hmem_n _ (Or.inl (by decide))).trans ((m5 _).trans ((m4 _).trans hwo.2.2.1)))
      refine ⟨y, 13, 16, by decide, le_rfl, s6, by rw [yp, h1_n, hret_al], yr.mono (by decide), fun x _ => ym x,
        by rw [guestAfterNative_pc, ra5, BitVec.add_assoc]; rfl,
        (guestAfterNative_getReg_out w5 y (by decide)).trans y10,
        (guestAfterNative_getReg_out w5 y (by decide)).trans y11,
        (guestAfterNative_getReg_out w5 y (by decide)).trans y12,
        guestAfterNative_regsPreserved w5 y nativeOutRegs (fun _ h => h),
        fun x => guestAfterNative_memEqOutside w5 h_nat y [] hmem_n (fun b _ => ym b) x (by simp),
        rfl⟩
    have hmap := hcall.map (fun _ => leafNodeOf l a2)
    simp only [map_pure] at hmap
    refine HybridSimRun.steps_run (s4.trans s5) (m := 40 + 28 * 6) (hmap.then_steps_var (M := 6) ?_) (by omega)
    rintro y _ cy ⟨_, ⟨yp, y10, y11, y12, yr, ym, rfl⟩, rfl⟩ _
    have y28 : y.getReg .x28 = s.getReg .x1 := (yr .x28 (by decide)).trans ((r5 .x28 (by decide)).trans t28)
    have s7 := symRun_safe_reloc dbDS rfl (piece (off' := 0x78#64) hT.dbl_s2 0 5 (by decide) rfl) y yp
      (by simp [Result.obligsSafe, dbDS.res, Oblig.allSafe])
    have p7 := bv_reloc_off T.dbl 0x78#64 (dbDS.res.pc.eval y) 0x8c#64 (by simp [dbDS.res, E.eval])
    generalize hw7 : dbDS.res.st.toState y (dbDS.res.pc.eval y + (T.dbl + 0x78#64 - 0x1000#64)) = w7 at *
    have c7 : dbDS.res.steps = 5 ∧ dbDS.res.cycles = 5 := ⟨rfl, rfl⟩
    rw [c7.1, c7.2] at s7
    have s8 := safeSteps_jr_t3 hT.dbl_s2 5 rfl w7 (by rw [← hw7, SymState.toState_pc, p7, BitVec.add_assoc]; rfl)
    have z28 : w7.getReg .x28 = s.getReg .x1 := by rw [← hw7]; exact (show _ = y.getReg .x28 from rfl).trans y28
    obtain ⟨k0, k1, k2⟩ := HtVer.leaf_words hd a2
    have n10 : w7.getReg .x10 = nodeLo0 (leafNodeOf l a2) := by rw [← hw7]; exact ((show _ = y.getReg .x10 from rfl).trans y10).trans k0.symm
    have n11 : w7.getReg .x11 = nodeLo1 (leafNodeOf l a2) := by rw [← hw7, k1, ← y11]; rfl
    have n12 : w7.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (leafNodeOf l a2)) := by rw [← hw7, k2, ← y12]; rfl
    have r7 : RegsPreserved dblClob y w7 := by rw [← hw7]; exact SymState.regsPreserved rfl _ _
    have m7 : ∀ x, w7.getMem x = y.getMem x := by rw [← hw7]; exact SymState.memEq_of_nil rfl _ _
    refine ⟨6, 6, _, le_rfl, s7.trans s8, ?_, ⟨?_, ?_, ?_⟩, inLeaf_leafNodeOf l a2, ?_, ?_, ?_⟩
    · show w7.getReg .x28 &&& ~~~1#64 = _; rw [z28]
    · rw [MachineState.getReg_setPC]; exact n10
    · rw [MachineState.getReg_setPC]; exact n11
    · rw [MachineState.getReg_setPC]; exact n12
    · intro r hr
      rw [MachineState.getReg_setPC]
      exact ((((r1.trans r3 hid hid).trans (fun r _ => writeHash_getReg _ _ _) hid hid).trans r4 hid hid).trans
        (r5.mono (by decide) : RegsPreserved dblClob w4 w5) hid hid |>.trans (yr.mono (by decide)) hid hid |>.trans r7 hid hid) r hr
    · intro x hx
      rw [MachineState.getMem_setPC, m7, ym, m5, m4]
      have h0' := hx (0x1000, 0x1060) (by simp)
      rw [writeHash_getMem_ne _ _ _ (by rw [v12]; rintro rfl; revert h0'; decide) (by rw [v12]; rintro rfl; revert h0'; decide)
        (by rw [v12]; rintro rfl; revert h0'; decide) (by rw [v12]; rintro rfl; revert h0'; decide)]
      rw [m3 x (fun r hr => hx r (by simp at hr; simp [hr])), m1]
    · have hb' : (wireLeaf2 l tree lf a).blocks = 1 := by simp [wireLeaf2]
      simp only [Cost, ExecCost.add, hb', h0]
      omega

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
end


/-! # Lane T1: the chain loop of `ht_leaf` and the leaf hash (cold VM) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

theorem getD_snoc {α : Type} (xs : List α) (a d : α) (j : Nat) (hj : j < xs.length + 1) :
    (xs ++ [a]).getD j d = if j < xs.length then xs.getD j d else a := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · obtain rfl : j = xs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-- Where the opened values go. -/
def saveR (sv L : Nat) : Nat × Nat := if sv = 0 then (0, 0) else (sv, sv + 32 * L)

/-- Before chain `i`: `s` is the state at the entry of `ht_leaf`, `xs` the chains that are done. -/
structure LeafInv (T : TreeEnt) (F l tree lf sv : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = T.ht_leaf + if i < htL l then 0x70#64 else 0x110#64
  regs : LeafRegs t F l tree lf sv cb i
  len : xs.length = i
  hi : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved (leafAll ++ [.x23, .x25, .x26]) s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s t
  saved : Saved leafSave F s t
  saved2 : Saved (lxL T.lx) F s t
  ends : ∀ j < i, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64
  opened : sv ≠ 0 → ∀ j < i, NodeAt t (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2
  pair : foldA l < i → PairBlk t l tree ((xs.map Prod.fst).take (foldA l))

/-- What chain `i` needs. -/
theorem LeafInv.pre {T : TreeEnt} {F l tree lf sv : Nat} {cb : Word} {s : MachineState} {i : Nat} {xs : List (Node × Node)} {t : MachineState} (hl : l < 4)
    (I : LeafInv T F l tree lf sv cb s i xs t) : FoldPre t l tree i ((xs.map Prod.fst).take (foldA l)) := fun hi => by
  obtain ⟨hL1, hL2, -, -, hA, hM⟩ := htL_bd hl
  have hlen := I.len
  refine ⟨by rw [List.length_take, List.length_map]; omega, ?_⟩
  split_ifs with h
  · have e : (xs.map Prod.fst).take (foldA l) = xs.map Prod.fst := List.take_of_length_le (by rw [List.length_map]; omega)
    rw [e]
    refine ⟨fun j hj => ?_, I.hi⟩
    by_cases h1 : j < i
    · have g : (xs.map Prod.fst).getD j 0 = (xs.getD j 0).1 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      rw [g]; exact I.ends j h1
    · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), show nodeLo0 0 = 0#64 from rfl, show nodeLo1 0 = 0#64 from rfl]
      have : htL l % 21 ≤ 1 := by omega
      exact ⟨I.zero _ (by omega) (by omega) (by omega), I.zero _ (by omega) (by omega) (by omega)⟩
  · exact I.pair (by omega)

theorem leafLoop_step {image : Image} {T : TreeEnt} (hT : TreeAt image T) (hrf_lt : T.run_fold.toNat < SG_PC_COLD_BASE.toNat)
    {F l tree lf sv : Nat} {cb : Word} (cs ds : List Nat) (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l))
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l) (I : LeafInv T F l tree lf sv cb s i xs t) (es : List Node)
    (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) {r a b : Nat} (hR : Rt l i r a b) :
    HybridSimRun t (oneChainM l tree lf cs ds es i) (1810 + 2 * r + a * (htW l - 1)) (fun u y c => LeafInv T F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧
      Cost c (2030 + 2 * r + b * (htW l - 1)) (htW l - 1)) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have pre : FoldPre t l tree i es := fun h => by rw [hes h]; exact I.pre hl h
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hFlo20 : 0x200020 ≤ F := by dsimp only [VM_HI] at hFlo; omega
  have hb : cb.toNat = 0x4100 ∨ cb.toNat = 0x4300 ∨ cb.toNat = 0x4700 := by rcases hcb with rfl | rfl | rfl <;> decide
  have sR : sv = 0 ∧ saveR sv (htL l) = (0, 0) ∧ slotR sv i = (0, 0) ∨
      0x2000 ≤ sv ∧ saveR sv (htL l) = (sv, sv + 32 * htL l) ∧ slotR sv i = (sv + 32 * i, sv + 32 * i + 32) := by
    by_cases h0 : sv = 0
    · left; simp [saveR, slotR, h0]
    · right; simp [saveR, slotR, h0, (hw h0).1]
  have run := oneChain_spec hT hrf_lt cs ds es hR t (by rw [I.pc, if_pos hi]) I.regs hl hlf hi hF8 hFlo hFhi hsv8 hsv hcb
    (coef_keep I.mem hcs hcb (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
                                 rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)) (hds i)
    (fun h0 => ⟨(hw h0).1, wdigs_keep I.mem (hw h0).2 hL2 (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)⟩) pre
  refine (run.then_steps_var (M := 8) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1, n1, r1, m1, o1, oP, c1⟩ _
  obtain ⟨v, st, p2, r2, m2, x27, x24, g0, g1⟩ := lfH_spec hT u p1 (I.regs.keep r1) hi hL2
  refine ⟨8, 8, v, le_rfl, st, ?_, ?_⟩
  · have R := I.regs.keep r1
    have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
    have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat) → (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) →
        (a.toNat < F + 104 ∨ F + 128 ≤ a.toNat) → (sv = 0 ∨ a.toNat < sv + 32 * i ∨ sv + 32 * i + 32 ≤ a.toNat) → v.getMem a = t.getMem a := by
      intro a h1 h6 h2 h3 h4 h5
      rw [m2 a (by simp only [List.forall_mem_singleton]; exact h2), m1 a]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rcases sR with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> omega
    have hlen := I.len
    refine ⟨p2, ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r3, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9, (k _ (by decide)).trans R.r18,
      (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20, (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, (k _ (by decide)).trans R.r23, x27⟩,
      by simp [hlen], ?_, (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide), fun a ha => ?_, fun p hp => ?_, fun p hp => ?_, fun j hj => ?_,
      fun n h1 h2 h3 => ?_, fun h0 j hj => ?_, fun h => ?_⟩
    · rw [x24, r1 .x24 (by decide), I.hi, n1.2.2, List.map_append, List.map_singleton, ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega),
        List.length_map, hlen]
    · have ha' := ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
      rw [M a (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] at ha' <;> omega), I.mem a ha]
    · have h104 : p.2 ≤ 96 := by revert p; decide
      rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega), I.saved p hp]
    · have h104 : p.2 ≤ 96 := (lxL_ok _ p hp).2.2
      rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega), I.saved2 p hp]
    · rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega),
          M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
        exact I.ends j h
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans n1.1, g1.trans n1.2.1⟩
    · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.zero n (by omega) h2 h3
    · have hlo := (hw h0).1
      rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · obtain ⟨o0, o8, o16⟩ := I.opened h0 j h
        refine ⟨?_, ?_, ?_⟩ <;> rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
      · obtain rfl : j = i := by omega
        exact (o1 h0).of_memEqOutside m2 (by simp only [List.forall_mem_singleton]; natw; omega) (by simp only [List.forall_mem_singleton]; natw; omega)
          (by simp only [List.forall_mem_singleton]; natw; omega)
    · have e : (((xs ++ [y]).map Prod.fst).take (foldA l)) = es := by
        rw [hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]
      rw [e]
      exact pairKeep hl (oP (by omega)) m2 (by simp only [List.forall_mem_singleton]; omega)
  · unfold Cost at c1 ⊢; simp only [ExecCost.add, Nat.add_zero]; omega

/-- Leaf hash and exit, after all chains (cold VM). -/
theorem leafTail_spec {image : Image} {T : TreeEnt} (hT : TreeAt image T) (hhout_lt : T.hout_nodem.toNat < SG_PC_COLD_BASE.toNat)
    {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv : sv + 704 ≤ 0x3600)
    (hw : sv ≠ 0 → 0x2000 ≤ sv) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (xs : List (Node × Node)) (t : MachineState)
    (I : LeafInv T F l tree lf sv cb s (htL l) xs t) :
    HybridSimRun t (hQuery (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst)) >>= Scheme.Fold.leafFinM l tree lf) 2140 (fun u nd c =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s u ∧ NodeRegs u .x10 .x11 .x12 nd ∧
      InLeaf l nd ∧ (sv ≠ 0 → ∀ j < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2) ∧ Cost c 2140 (1 + dblN l)) := by
  obtain ⟨rfl, _⟩ := hT.field.isSG
  obtain ⟨hL1, hL2, hW1, hW2, hA, _⟩ := htL_bd hl
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hFlo20 : 0x200020 ≤ F := by dsimp only [VM_HI] at hFlo; omega
  have hlen := I.len
  have hld : ((xs.drop (foldA l)).map Prod.fst).length = 3 := by rw [List.length_map, List.length_drop]; omega
  have hhm : hiMaskOf ((xs.drop (foldA l)).map Prod.fst) < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
  have h24 : t.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 (hiMaskOf ((xs.drop (foldA l)).map Prod.fst)) := by
    have e := hiMaskOf_append ((xs.take (foldA l)).map Prod.fst) ((xs.drop (foldA l)).map Prod.fst)
    have hlt := hiMaskOf_lt_pow ((xs.take (foldA l)).map Prod.fst)
    have hall := hiMaskOf_lt_pow (xs.map Prod.fst)
    rw [← List.map_append, List.take_append_drop] at e
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)] at e hlt
    rw [List.length_map] at hall
    have h64 : hiMaskOf (xs.map Prod.fst) < 2 ^ 64 := hall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [I.hi, show htL l - 3 = foldA l by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, e,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hQ := lfQ_spec hT t (by rw [I.pc, if_neg (by omega)]) I.regs hl hlf _ hhm h24
  rw [← pure_bind () (fun _ => hQuery (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst)) >>= Fold.leafFinM l tree lf)]
  refine (hQ.bind_flat (m₂ := 30 + 1630) (fun t1 _ cQ ⟨p1, r1, m1, x5, x10, x11, x12, g0, g8, kQ⟩ _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  have hf : fetch coldSignImage t1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hT.ht_leaf_s6 8 0x00000073#32 rfl t1 (by rw [p1, BitVec.add_assoc]; rfl), decode_ecall]
  have hv : hashArgumentsValid t1 = true := by
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> exact hashArgumentsValid_of t1 _ ADDR_HOUT 1 x10 x11 x12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash t1 :=
    ⟨Or.inl (by rw [x10, x11]; dsimp only [VM_LO]; natw; omega),
     Or.inl (by rw [x12]; decide)⟩
  have hq : hashInput t1 = wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst) := by
    unfold wireFoldLeaf wireCircuit
    apply hashInput_eq_mkQuery t1 (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) 1 (by decide) _ x10 x11 (by natw; omega) (by natw; omega)
    intro j hj
    rw [← BitVec.ofNat_add]
    by_cases hj0 : j = 0
    · subst hj0; exact g0
    by_cases hj1 : j = 1
    · subst hj1
      rw [show 0x15d0 + 16 * htL l + 8 * 1 = 0x15d8 + 16 * htL l by omega]; exact g8
    simp only [hj0, hj1, if_false]
    rw [m1 _ (by simp only [List.forall_mem_singleton]; natw; omega)]
    unfold nodesPayloadWord
    have hge : ((xs.drop (foldA l)).map Prod.fst)[(j - 2) / 2]? = some (xs.getD (foldA l + (j - 2) / 2) 0).1 := by
      rw [List.getElem?_map, List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hge]; dsimp only
    have e := I.ends (foldA l + (j - 2) / 2) (by omega)
    split_ifs with hp
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1610 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.1
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1618 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.2
  refine ((HybridSimRun.of_hash hf x5 hv hsafe hq).bind_flat (m₂ := 1630) (fun w ans c hw' _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨rfl, rfl⟩ := hw'
  have hwo := writeHash_getMem_words t1 ans; rw [x12] at hwo
  have m2 : MemEqOutside [(0x1040, 0x1060)] t1 (writeHash t1 ans) := fun a ha => by
    simp only [List.forall_mem_singleton] at ha
    apply writeHash_getMem_ne <;> rw [x12] <;> rintro rfl <;> revert ha <;> decide
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := safeCall_step hT.ht_leaf_c4 (writeHash t1 ans) (by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl)
  have R3 : RegsPreserved (.x24 :: callerClob) t t3 :=
    (r1.trans (writeHash_regsPreserved [] t1 ans) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  have hAt : HoutAt t3 ans := fun i hi => by
    rw [m3]
    interval_cases i
    · simpa using hwo.1
    · exact hwo.2.1
    · exact hwo.2.2.1
    · exact hwo.2.2.2
  have q10 : t3.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := (r3 .x10 (by decide)).trans ((writeHash_getReg _ _ _).trans x10)
  have D := dbl_spec hT hhout_lt t3 p3 hl hlf ((R3 _ (by decide)).trans I.regs.r3) ((R3 _ (by decide)).trans I.regs.r8) ((R3 _ (by decide)).trans I.regs.r9) ((R3 _ (by decide)).trans I.regs.r18) q10
    (by omega) (by omega) (by omega) hAt
  refine HybridSimRun.steps_run a3 (m := 1090 + 28 * 17) (D.then_steps_var (M := 17) ?_) (by omega)
  rintro t4 nd c4 ⟨p4, v4, i4, r4, m4, k4⟩ _
  have R4 : RegsPreserved (.x24 :: callerClob) t t4 := R3.trans r4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(0x1000, 0x1060), (0x15d0 + 16 * htL l, 0x15d0 + 16 * htL l + 64)] t t4 := fun a ha => by
    have h1 := ha _ List.mem_cons_self
    have h2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only at h1 h2
    rw [m4 a ha, m3, m2 a (by simp only [List.forall_mem_singleton]; omega), m1 a (by simp only [List.forall_mem_singleton]; omega)]
  have sv4 : Saved leafSave F s t4 := I.saved.keep M4 (by decide) (by omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega) (by decide)
  have sx4 : Saved (lxL T.lx) F s t4 := I.saved2.keep M4 (fun p hp => by have := (lxL_ok _ p hp).2.2; omega) (by omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega) (fun p hp => by have := (lxL_ok _ p hp).2.2; omega)
  obtain ⟨t5, k5, hk5, a5, p5, r5, m5, v5, s5⟩ := hT.lepi t4 F (by rw [p4, ra3, BitVec.add_assoc]; rfl) ((R4 _ (by decide)).trans I.regs.r2) hF8 (by omega) hFhi
  have S5 : ∀ p ∈ leafSave ++ lxL T.lx, t5.getReg p.1 = s.getReg p.1 := fun p hp => by
    rw [s5 p hp]
    rcases List.mem_append.mp hp with h1 | h2
    · exact sv4 p h1
    · exact sx4 p h2
  refine ⟨k5, k5, t5, hk5, a5, ?_, ?_, fun a ha => ?_, ⟨?_, ?_, ?_⟩, i4, fun h0 j hj => ?_, ?_⟩
  · rw [p5, S5 (.x1, 0) (by rw [hT.lx_true]; decide)]
  · have hlx := hT.lx_true
    have sub1 : ∀ r ∈ Reg.x2 :: Reg.x5 :: (leafSave ++ lxL T.lx).map Prod.fst, r ∈ leafAll ++ [.x23, .x25, .x26] := by rw [hlx]; decide
    have sub2 : ∀ r ∈ leafAll ++ [.x23, .x25, .x26], r ∈ callerClob ∨ r = .x2 ∨ r ∈ (leafSave ++ lxL T.lx).map Prod.fst := by rw [hlx]; decide
    have R5 : ∀ r, r ∉ leafAll ++ [.x23, .x25, .x26] → t5.getReg r = s.getReg r := fun r hr =>
      ((r5 r (fun h => hr (sub1 r h))).trans (R4 r (fun h => hr ((by decide : ∀ r ∈ Reg.x24 :: callerClob, r ∈ leafAll ++ [.x23, .x25, .x26]) r h)))).trans (I.keep r hr)
    intro r hr
    by_cases h2 : r = .x2
    · subst h2; exact v5.trans hsp.symm
    by_cases h3 : r ∈ (leafSave ++ lxL T.lx).map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h3
      exact S5 p hp
    · refine R5 r fun h => ?_
      rcases sub2 r h with h | h | h
      exacts [hr h, h2 h, h3 h]
  · have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [m5, M4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem a ha]
  · exact (r5 _ (by rw [hT.lx_true]; decide)).trans v4.1
  · exact (r5 _ (by rw [hT.lx_true]; decide)).trans v4.2.1
  · exact (r5 _ (by rw [hT.lx_true]; decide)).trans v4.2.2
  · have := hw h0
    refine (I.opened h0 j hj).of_memEqOutside (fun a ha => (m5 a).trans (M4 a ha)) ?_ ?_ ?_ <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;> natw <;> omega
  · have hd := HtVer.dblN_le l
    unfold Cost at kQ k4 ⊢
    simp only [ExecCost.add, wireFoldLeaf, wireCircuit, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES] at kQ k4 ⊢
    omega

end ShrincsGolfCandidate.S2769.Machine.TreeT
