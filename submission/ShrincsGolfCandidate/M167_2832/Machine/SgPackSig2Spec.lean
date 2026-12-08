import ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2Horner

/-!
# `M167_2832` Compact `pack_sig`: Top-Level Specification (`SgPackSig2Spec.lean`)

Prologue (`0..1`, shared millicode save), init (`2..11`), node loop (`12..32`), fields (`33..58`),
Horner over the 161-byte small field (`59..87`), epilogue (`88..89`, shared millicode restore).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def ps2FrameSaved (s0 s : MachineState) (sp80 : Word) : Prop :=
  s.getMem sp80 = s0.getReg .x1 ∧ s.getMem (sp80 + 8#64) = s0.getReg .x8 ∧
  s.getMem (sp80 + 16#64) = s0.getReg .x9 ∧ s.getMem (sp80 + 24#64) = s0.getReg .x18 ∧
  s.getMem (sp80 + 32#64) = s0.getReg .x19 ∧ s.getMem (sp80 + 40#64) = s0.getReg .x20 ∧
  s.getMem (sp80 + 48#64) = s0.getReg .x21 ∧ s.getMem (sp80 + 56#64) = s0.getReg .x22 ∧
  s.getMem (sp80 + 64#64) = s0.getReg .x23

/-- Registers the body may change before the epilogue restores the saved ones. -/
def ps2SaveClob : List Reg := .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: .x21 :: .x22 :: .x23 :: callerClob

/-- Prologue (`0..1`): `addi sp, sp, -80 ; jal t0, save[4]`. -/
theorem ps2_prologue {image : Image} (hc : CodeAt image SG_PC_pack_sig CODE_pack_sig2)
    (hm : CodeAt image SG_PC_milli CODE_milli)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100080 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (hsp : s.getReg .x2 = sp) :
    ∃ s1, Steps image s 12 12 s1 ∧
      s1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 2) ∧
      s1.getReg .x2 = sp + 0xffffffffffffffb0#64 ∧
      RegsPreserved [.x2, .x5] s s1 ∧
      MemEqOutside [(sp.toNat - 80, sp.toNat)] s s1 ∧
      ps2FrameSaved s s1 (sp + 0xffffffffffffffb0#64) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hse : signExtend12 0xfb0#12 = 0xffffffffffffffb0#64 := rfl
  have hoffN : ∀ off : Nat, off ≤ 80 → (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 80 + off :=
    fun off ho => hts_sp_off sp 80 0xffffffffffffffb0#64 (by omega) (by omega) (by decide) off ho
  have hspN : (sp + 0xffffffffffffffb0#64).toNat = sp.toNat - 80 := by
    have h := hoffN 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  obtain ⟨t, hst, htpc, ht2, _, htr, htslot, htm⟩ :=
    milli_pro hm hc 4 (by decide) 0xfb0#12 0x308#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)
      s hpc
      (by rw [hsp, hse, hspN]; omega) (by rw [hsp, hse, hspN]; omega)
  have hsl : ∀ i, 4 ≤ i → i < 13 →
      t.getMem (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (milliReg i) :=
    fun i hi hi' => by have h := htslot i hi hi'; rwa [hsp, hse] at h
  refine ⟨t, hst, htpc, by rw [ht2, hsp, hse],
    fun r hr => htr r (fun h => hr (by simp [h])) (fun h => hr (by simp [h])), ?_, ?_⟩
  · intro a ha
    refine htm a (fun i hi hi' heq => ?_)
    have h0 := ha _ (List.mem_cons_self ..)
    rw [heq, hsp, hse, milli_slot_toNat (sp + 0xffffffffffffffb0#64) (96 - 8 * i) (by rw [hspN]; omega), hspN] at h0
    dsimp only at h0; omega
  · refine ⟨?_, hsl 11 (by decide) (by decide), hsl 10 (by decide) (by decide), hsl 9 (by decide) (by decide),
      hsl 8 (by decide) (by decide), hsl 7 (by decide) (by decide), hsl 6 (by decide) (by decide),
      hsl 5 (by decide) (by decide), hsl 4 (by decide) (by decide)⟩
    have h := hsl 12 (by decide) (by decide)
    rwa [show BitVec.ofNat 64 (96 - 8 * 12) = 0#64 from rfl, BitVec.add_zero] at h

/-- Epilogue (`88..89`): `addi t0, x0, 80 ; jal x0, restore[4]`. -/
theorem ps2_epilogue {image : Image} (hc : CodeAt image SG_PC_pack_sig CODE_pack_sig2)
    (hm : CodeAt image SG_PC_milli CODE_milli)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100080 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s0 s : MachineState) (hsp0 : s0.getReg .x2 = sp) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 88))
    (hsp : s.getReg .x2 = sp + 0xffffffffffffffb0#64)
    (hfr : ps2FrameSaved s0 s (sp + 0xffffffffffffffb0#64))
    (hpr : RegsPreserved (.x2 :: ps2SaveClob) s0 s) :
    ∃ t, Steps image s 13 13 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s0 t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hoffN : ∀ off : Nat, off ≤ 80 → (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 80 + off :=
    fun off ho => hts_sp_off sp 80 0xffffffffffffffb0#64 (by omega) (by omega) (by decide) off ho
  have hspN : (sp + 0xffffffffffffffb0#64).toNat = sp.toNat - 80 := by
    have h := hoffN 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  obtain ⟨t, hst, htpc, ht2, _, htld, htpres, htm⟩ :=
    milli_epi hm hc 4 (by decide) 88 0x050#12 0x1e0#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s
      hpc (by rw [hsp, hspN]; omega) (by rw [hsp, hspN]; omega)
  have hsl : ∀ i, 4 ≤ i → i < 13 →
      t.getReg (milliReg i) = s.getMem (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 (96 - 8 * i)) :=
    fun i hi hi' => by have h := htld i hi hi'; rwa [hsp] at h
  refine ⟨t, hst, ?_, ?_, htm⟩
  · rw [htpc, hsp]; exact congrArg (· &&& ~~~1#64) hfr.1
  · intro r hr
    by_cases hsav : r ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsav
      rcases hsav with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hsl 11 (by decide) (by decide)).trans hfr.2.1
      · exact (hsl 10 (by decide) (by decide)).trans hfr.2.2.1
      · exact (hsl 9 (by decide) (by decide)).trans hfr.2.2.2.1
      · exact (hsl 8 (by decide) (by decide)).trans hfr.2.2.2.2.1
      · exact (hsl 7 (by decide) (by decide)).trans hfr.2.2.2.2.2.1
      · exact (hsl 6 (by decide) (by decide)).trans hfr.2.2.2.2.2.2.1
      · exact (hsl 5 (by decide) (by decide)).trans hfr.2.2.2.2.2.2.2.1
      · exact (hsl 4 (by decide) (by decide)).trans hfr.2.2.2.2.2.2.2.2
    · by_cases h2 : r = .x2
      · subst h2
        rw [ht2, hsp, hsp0, BitVec.add_assoc,
          show (0xffffffffffffffb0#64 + signExtend12 0x050#12 : Word) = 0#64 from rfl, BitVec.add_zero]
      · have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
        have hnm : ∀ i < 13, 4 ≤ i → r ≠ milliReg i := by revert hr hsav h2; cases r <;> decide
        have h1 : r ∉ (.x2 :: ps2SaveClob) := by revert hr hsav h2; cases r <;> decide
        rw [htpres r h2 h5 (fun i hi hi' => hnm i hi' hi), hpr r h1]

/-- Init (`2..11`): cursor, node / digit pointers, counters and the bits-field address. -/
theorem ps2_init {image : Image} (hc : PackSig2Code image) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 2)) :
    ∃ u, Steps image s 10 10 u ∧
      u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 12) ∧
      u.getReg .x10 = BitVec.ofNat 64 (0x50 + 15 * 0) ∧
      u.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * 0) ∧
      u.getReg .x18 = BitVec.ofNat 64 (0x1a58 + 8 * 0) ∧
      u.getReg .x9 = BitVec.ofNat 64 0 ∧ u.getReg .x8 = BitVec.ofNat 64 7 ∧
      u.getReg .x21 = BitVec.ofNat 64 133 ∧ u.getReg .x22 = BitVec.ofNat 64 170 ∧
      u.getReg .x23 = BitVec.ofNat 64 0xa92 ∧ u.getReg .x19 = BitVec.ofNat 64 0x1a00 ∧
      RegsPreserved [.x8, .x9, .x10, .x18, .x19, .x20, .x21, .x22, .x23] s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have hst := symRun_reloc psISym psIndepI (CodeAt.sub hc.ps 2 10 (by decide)) s hpc
    (by simp [Result.obligs, psISym.res, Oblig.all])
  set u := psISym.res.st.toState s
    (psISym.res.pc.eval s + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hu
  have hS : psISym.res.steps = 10 := by simp [psISym.res]
  have hC : psISym.res.cycles = 10 := by simp [psISym.res]
  refine ⟨u, Steps.of_eq hst hS hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    regsPreserved_of_sym psPresI s _, SymState.memEq_of_nil psMemI s _⟩
  · rw [hu, SymState.toState_pc]; dsimp only [psISym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  all_goals
    rw [hu, SymState.toState_getReg]; dsimp only [psISym.res, RegFile.get, E.eval, BinOp.eval]
    all_goals (first | rfl | decide)

def packSig2Range (sp : Word) : List (Nat × Nat) :=
  [(0x50, 0xb60), (0x1800, 0x1960), (0x1a00, 0x1fb0), (sp.toNat - 80, sp.toNat)]

theorem ps2_readBuffer {t : MachineState} {p : ParsedSig} (hsig : SigRange t p 0 2803) :
    readBuffer t 0x50 2803 = encodeSig p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 0x50 2803 i hi, hsig (i / 8) (by omega) (by omega), BitVec.getLsbD_extractLsb']
  simp [Nat.mod_lt i (by decide : 0 < 8), show 8 * (i / 8) + i % 8 = i by omega]

/-- Unconditional `pack_sig` specification: always runs in `≤ 225000` steps / `≤ 315000` cycles,
    and writes `encodeSig p` whenever `Encodable p`. -/
theorem packSig2_spec_cond {image : Image} (hc : PackSig2Code image) (p : ParsedSig)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100080 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (hsp : s.getReg .x2 = sp)
    (hro : RodataAt s) (hpm : ParsedSigInMem s p) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 225000 ∧ cyc ≤ 315000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (packSig2Range sp) s t ∧
      (Encodable p → readBuffer t 0x50 2803 = encodeSig p) := by
  have hroLo : RODATA_LO = 0xfff700 := rfl
  -- 1. Prologue
  obtain ⟨s1, hst1, hs1pc, hs1_2, hs1pr, hs1m, hs1fr⟩ := ps2_prologue hc.ps hc.milli sp hsp8 hspLo hspHi s hpc hsp
  have hs1ro : RodataAt s1 := hro.of_memEqOutside hs1m (fun r hr => by simp at hr; subst hr; omega)
  have hs1pm : ParsedSigInMem s1 p := hpm.of_memEqOutside hs1m
    (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega)
    (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega)
  -- 2. Init
  obtain ⟨u, hstI, hupc, hu10, hu20, hu18, hu9, hu8, hu21, hu22, hu23, hu19, hupr, hum⟩ := ps2_init hc s1 hs1pc
  have hupm : ParsedSigInMem u p := hs1pm.of_memEqOutside (rs := []) (fun a _ => hum a)
    (by simp) (by simp) (by simp) (by simp)
  have huro : RodataAt u := hs1ro.of_memEqOutside (ranges := []) (fun a _ => hum a) (by simp)
  -- 3. Node loop
  obtain ⟨st2, s2, hst2, hst2le, hs2pc, hs2m, hs2_10, hs2pr, hs2sig, hs2mid, hs2dig, hs2t5⟩ :=
    ps2_node_loop hc p u hupm 170 0 u (by decide) (by decide) hupc (fun a _ => rfl)
      hu10 hu20 hu18 hu9 hu8 hu21 hu22 hu23
      (by intro k _ h2; omega) (by intro k h1 h2; omega)
      (fun _ j hj => absurd hj (by omega)) (by unfold T5Inv; intro h; simp at h)
  have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 0x1a00 := (hs2pr .x19 (by decide)).trans hu19
  have hs2_23 : s2.getReg .x23 = BitVec.ofNat 64 0xa92 := (hs2pr .x23 (by decide)).trans hu23
  -- 4. Fields
  obtain ⟨st3, s3, hst3, hst3le, hs3pc, hs3m, hs3pr, hs3sig, hs3dig⟩ :=
    ps2_fields hc p u hupm s2 hs2pc hs2m hs2_10 hs2_19 hs2sig hs2mid hs2dig hs2t5
  have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 0x1a00 := (hs3pr .x19 (by decide)).trans hs2_19
  have hs3_23 : s3.getReg .x23 = BitVec.ofNat 64 0xa92 := (hs3pr .x23 (by decide)).trans hs2_23
  have hs3ro : RodataAt s3 := huro.of_memEqOutside hs3m (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; omega))
  -- 5. Horner over the small field
  obtain ⟨st4, cyc4, s4, hst4, hst4le, hcyc4le, hs4pc, hs4pr, hs4m, hs4low, hs4sig⟩ :=
    ps2_horner hc p s3 hs3pc hs3_19 hs3_23 (fun i hi => hs3ro.smallHead i hi) hs3dig
  -- 6. Frame & epilogue
  have hm14 : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s1 s4 := fun a ha =>
    (hs4m a (fun rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ha _ (List.mem_cons_self ..))).trans ((hs3m a ha).trans (hum a))
  have hsp80_off : ∀ off : Nat, off ≤ 64 → (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 80 + off :=
    fun off ho => hts_sp_off sp 80 0xffffffffffffffb0#64 (by omega) (by omega) (by decide) off (by omega)
  have hsp80_0 : (sp + 0xffffffffffffffb0#64).toNat = sp.toNat - 80 := by
    have h := hsp80_off 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hfr_m : ∀ off : Nat, off ≤ 64 → s4.getMem (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off) =
      s1.getMem (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off) := fun off ho =>
    hm14 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hsp80_off off ho]; omega))
  have hs4fr : ps2FrameSaved s s4 (sp + 0xffffffffffffffb0#64) :=
    ⟨(hm14 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hsp80_0]; omega))).trans hs1fr.1,
     (hfr_m 8 (by omega)).trans hs1fr.2.1, (hfr_m 16 (by omega)).trans hs1fr.2.2.1,
     (hfr_m 24 (by omega)).trans hs1fr.2.2.2.1, (hfr_m 32 (by omega)).trans hs1fr.2.2.2.2.1,
     (hfr_m 40 (by omega)).trans hs1fr.2.2.2.2.2.1, (hfr_m 48 (by omega)).trans hs1fr.2.2.2.2.2.2.1,
     (hfr_m 56 (by omega)).trans hs1fr.2.2.2.2.2.2.2.1, (hfr_m 64 (by omega)).trans hs1fr.2.2.2.2.2.2.2.2⟩
  have hs4pr_all : RegsPreserved (.x2 :: ps2SaveClob) s s4 :=
    ((((hs1pr.sgWeaken (by decide)).sgComp (hupr.sgWeaken (by decide))).sgComp
      (hs2pr.sgWeaken (by decide))).sgComp (hs3pr.sgWeaken (by decide))).sgComp (hs4pr.sgWeaken (by decide))
  have hs4_2 : s4.getReg .x2 = sp + 0xffffffffffffffb0#64 :=
    (hs4pr .x2 (by decide)).trans ((hs3pr .x2 (by decide)).trans ((hs2pr .x2 (by decide)).trans
      ((hupr .x2 (by decide)).trans hs1_2)))
  obtain ⟨t, hst5, htpc, htpr, htm5⟩ :=
    ps2_epilogue hc.ps hc.milli sp hsp8 hspLo hspHi s s4 hsp hs4pc hs4_2 hs4fr hs4pr_all
  have hmAll : MemEqOutside (packSig2Range sp) s t := fun a ha =>
    (htm5 a).trans ((hm14 a (fun rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ha _ (List.mem_cons_self ..)
      · exact ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))).trans
      (hs1m a (fun rng hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
  refine ⟨_, _, t, (((((hst1.trans hstI).trans hst2).trans hst3).trans hst4).trans hst5), by omega, by omega,
    htpc, htpr, hmAll, fun hp => ps2_readBuffer ?_⟩
  intro k hk1 hk2
  have hkN : (BitVec.ofNat 64 (0x50 + k)).toNat = 0x50 + k := bv_ofNat_toNat_of_lt (by omega)
  have hb5 : t.getByte (BitVec.ofNat 64 (0x50 + k)) = s4.getByte (BitVec.ofNat 64 (0x50 + k)) := by
    unfold MachineState.getByte; rw [htm5]
  rw [hb5]
  by_cases hk : k < 2642
  · rw [hs4low _ (by rw [hkN]; omega)]; exact hs3sig k (by omega) hk
  · exact hs4sig hp k (by omega) hk2

theorem codeAt_SG_pack_sig2 : CodeAt signImage SG_PC_pack_sig CODE_pack_sig2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1841).take 98 = CODE_pack_sig2 := by decide +kernel
  exact h ▸ List.take_prefix 98 (signImage.code.drop 1841)

theorem PackSig2Code.signImage : PackSig2Code Images.signImage :=
  ⟨codeAt_SG_store_le_bytes, codeAt_SG_pack_sig2, SgMilli.codeAt_SG_milli⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2
