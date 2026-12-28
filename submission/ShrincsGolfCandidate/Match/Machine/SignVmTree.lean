import ShrincsGolfCandidate.Match.Machine.SignVmAtt
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.SignVmTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.SignVmAtt
open ShrincsGolfCandidate.S2769.Machine.Survive
open Ntt.Pass (w ptr)
open CosetNTT.Clip (D)
open CosetNTT (size cosets)
open TreeT (StartsAt)
open Fold91 (split_code)
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
section PrfVm
open TreeField
private def prfStoreCode := prfLoopCode.take 1
private def prfNextCode := prfLoopCode.drop 2
shrincs_block vprfStore := symRun {} prfStoreCode 0x1000#64 1
shrincs_block vprfNext := symRun {} prfNextCode 0x1000#64 4
theorem prf_setup_safe {im : Image} {entry : Word} (hc : CodeAt im entry prfSetupCode)
    {l : Fin 4} {tree : Fin (2 ^ 64)} {seed : BitVec 128} (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    ∃ t, SafeSteps im s 17 17 t ∧ t.pc = entry + 68#64 ∧ RegsPreserved prfSetupClob s t ∧
      PrfLoopRegs t l 0 (prfCalls l) ∧ FieldRun.PrfBuf t seed tree ∧
      MemEqOutside [(0x1008, 0x1040)] s t := by
  have hsf := symRun_safe_reloc prfSetupBlock rfl hc s hpc (by
    simp only [obligsSafe, prfSetupBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  obtain ⟨t, hst, hpost⟩ := prf_setup hc s hpc hh ht hn hlo hhi
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem prf_turn_vm {hostIm guestIm : Image} {retPC enterPC entry : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : CodeAt guestIm entry prfLoopCode)
    {l : Fin 4} {tree : Fin (2 ^ 64)} {seed : BitVec 128} {i remaining : Nat}
    (hi : i + (remaining + 1) ≤ 315) (s : MachineState) (hpc : s.pc = entry)
    (hr : PrfLoopRegs s l i (remaining + 1)) (hb : FieldRun.PrfBuf s seed tree) :
    VmRun E s (hQuery (htCoefQuery l tree i seed)) (30 * 5 + 23) fun t a cost =>
      t.pc = (if remaining = 0 then entry + 24#64 else entry) ∧
      RegsPreserved prfLoopClob s t ∧ PrfLoopRegs t l (i + 1) remaining ∧
      PrfAnswers t i [a] ∧ MemEqOutside (prfLoopFrame i 1) s t ∧
      cost.cycles ≤ ORACLE_QUERY_RISCV_CYCLES + 173 ∧ cost.blocks = 1 ∧ cost.calls = 1 := by
  have hc1 : CodeAt guestIm entry prfStoreCode := by
    have h := CodeAt.sub hc 0 1 (by decide)
    change CodeAt guestIm (entry + 0#64) prfStoreCode at h
    simpa only [BitVec.add_zero] using h
  have hstore : SafeSteps guestIm s 1 1 (vprfStore.res.st.toState s (vprfStore.res.pc.eval s + (entry - 0x1000#64))) :=
    symRun_safe_reloc vprfStore rfl hc1 s hpc (by
      simp only [obligsSafe, vprfStore.res, obligAllSafe, obligHoldsSafe, Addr.eval, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, hr.source]; try decide)
  let written := vprfStore.res.st.toState s (vprfStore.res.pc.eval s + (entry - 0x1000#64))
  have wp : written.pc = entry + 4#64 := bv_reloc_eq _ _ _ rfl
  have wr (r : Reg) : written.getReg r = s.getReg r := SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have wm (a : Word) (ha : a ≠ 0x1000#64) : written.getMem a = s.getMem a := by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hk; have e : kv = _ := List.mem_singleton.mp hk; subst kv
    simpa only [Addr.eval, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, hr.source, BitVec.add_zero] using ha
  have wh : written.getMem 0x1000#64 = prfHeader l i := by
    have h := FieldRun.read_reg vprfStore.res.st s (vprfStore.res.pc.eval s + (entry - 0x1000#64))
      .x10 0#64 (v := .reg .x8) rfl
    simpa only [hr.source, BitVec.add_zero, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, hr.header] using h
  have hfetch : fetch guestIm written = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 1 0x00000073#32 rfl written wp).trans decode_ecall
  have hva : hashArgumentsValid written = true :=
    hashArgumentsValid_of written 0x1000#64 (BitVec.ofNat 64 (rawBase + 32 * i)) 1
      ((wr _).trans hr.source) ((wr _).trans hr.bytes) ((wr _).trans hr.dest)
      le_rfl (by decide) (by decide) (by rw [FieldRun.wof]; simp only [rawBase]; omega)
      (by rw [FieldRun.wof]; simp only [rawBase, MEMORY_BYTES]; omega)
  have hsafe : SafeHash written := by
    unfold SafeHash; rw [(wr _).trans hr.source, (wr _).trans hr.bytes, (wr _).trans hr.dest]
    constructor
    · left; decide
    · left; rw [bv_ofNat_toNat_of_lt (by unfold rawBase; omega)]; unfold rawBase VM_LO; omega
  have hq : hashInput written = htCoefQuery l tree i seed := by
    unfold htCoefQuery ShrincsGolfCandidate.S2769.wireHtCall ShrincsGolfCandidate.S2795.Wire.wirePrfHt
      ShrincsGolfCandidate.S2795.Wire.wirePrf
    apply hashInput_eq_mkQuery written 0x1000#64 1 le_rfl _
      ((wr _).trans hr.source) ((wr _).trans hr.bytes) (by decide) (by decide)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
    intro j hj; interval_cases j
    · exact wh.trans (prfHeader_eq l (i := i) (by omega))
    · exact (wm _ (by decide)).trans b1
    · exact (wm _ (by decide)).trans b2
    · exact (wm _ (by decide)).trans b3
    · exact (wm _ (by decide)).trans b4
    · exact (wm _ (by decide)).trans b5
    · exact (wm _ (by decide)).trans b6
    · exact (wm _ (by decide)).trans b7
  have hqb : (htCoefQuery l tree i seed).blocks = 1 := by
    unfold htCoefQuery ShrincsGolfCandidate.S2769.wireHtCall ShrincsGolfCandidate.S2795.Wire.wirePrfHt
      ShrincsGolfCandidate.S2795.Wire.wirePrf
    exact ShrincsGolfCandidate.S2795.Wire.mkQuery_blocks 1 (by decide) _
  have hpre := VmRun.steps_then hstore (VmRun.of_hash (E := E) hfetch (by rw [wr, hr.service]) hva hsafe hq)
  refine (VmRun.then_steps_var (M := 4) hpre ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro _ a c ⟨c0, c1, _, hc0c, hc0b, hc0cl, ⟨rfl, _, hc1c, hc1b, hc1cl⟩, _, rfl⟩ _
  let hashed := writeHash written a
  have hp : hashed.pc = entry + 8#64 := by rw [writeHash_pc, wp, BitVec.add_assoc]; rfl
  have zr (r : Reg) : hashed.getReg r = s.getReg r := (writeHash_getReg written a r).trans (wr r)
  have zwords := writeHash_getMem_words written a
  have zout := writeHash_getMem_ne written a
  rw [wr, hr.dest] at zwords zout
  have hc2 : CodeAt guestIm (entry + 8#64) prfNextCode := CodeAt.sub hc 2 4 (by decide)
  have hnext := symRun_safe_reloc vprfNext rfl hc2 hashed hp trivial
  let nextPC := vprfNext.res.pc.eval hashed + (entry + 8#64 - 0x1000#64)
  let next := vprfNext.res.st.toState hashed nextPC
  have nr : RegsPreserved prfLoopClob hashed next := SymState.regsPreserved rfl hashed nextPC
  have nm := SymState.memEq_of_nil (st := vprfNext.res.st) rfl hashed nextPC
  have decrement : BitVec.ofNat 64 (remaining + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 remaining := by
    rw [← bv_ofNat_add, BitVec.add_assoc]; exact BitVec.add_zero _
  have hzero : (BitVec.ofNat 64 remaining = 0#64) ↔ remaining = 0 := by
    constructor
    · intro h; have e := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at e; exact e
    · rintro rfl; rfl
  refine ⟨4, 4, next, le_rfl, hnext, fun c2 _ hc2c hc2b hc2cl => ?_⟩
  refine ⟨?_, fun r hreg => (nr r hreg).trans (zr r), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [next, nextPC, SymState.toState_pc, vprfNext.res, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne, zr, hr.left, decrement]
    by_cases hz : remaining = 0
    · have h : BitVec.ofNat 64 remaining = 0#64 := hzero.mpr hz
      rw [if_neg (fun hn => hn h), if_pos hz]; exact bv_reloc_off entry 8#64 4112#64 24#64 rfl
    · have h : BitVec.ofNat 64 remaining ≠ 0#64 := fun e => hz (hzero.mp e)
      rw [if_pos h, if_neg hz]; simpa only [BitVec.add_zero] using bv_reloc_off entry 8#64 4088#64 0#64 rfl
  · refine ⟨(nr _ (by decide)).trans ((zr _).trans hr.service), (nr _ (by decide)).trans ((zr _).trans hr.source),
      (nr _ (by decide)).trans ((zr _).trans hr.bytes), ?_, ?_, (nr _ (by decide)).trans ((zr _).trans hr.stride), ?_⟩
    · simp only [next, SymState.toState_getReg, vprfNext.res, RegFile.get, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, BinOp.eval, zr, hr.dest]
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]; congr 1
    · simpa only [next, SymState.toState_getReg, vprfNext.res, RegFile.get, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, BinOp.eval, zr, hr.header, hr.stride] using prfHeader_succ l i
    · simpa only [next, SymState.toState_getReg, vprfNext.res, RegFile.get, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, BinOp.eval, zr, hr.left] using decrement
  · intro j hj k hk
    obtain rfl : j = 0 := by simpa using hj
    rw [nm, Nat.add_zero, ← bv_ofNat_add]
    interval_cases k
    · exact (congrArg hashed.getMem (BitVec.add_zero _)).trans zwords.1
    · exact zwords.2.1
    · exact zwords.2.2.1
    · exact zwords.2.2.2
  · intro x hx
    have hh := hx _ List.mem_cons_self
    have hd := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hne (k : Nat) (hk : k < 32) : x ≠ BitVec.ofNat 64 (rawBase + 32 * i) + BitVec.ofNat 64 k := by
      rintro rfl; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by simp only [rawBase]; omega)] at hd; simp only at hd; omega
    rw [nm, zout x (by simpa only [BitVec.add_zero] using hne 0 (by decide))
      (hne 8 (by decide)) (hne 16 (by decide)) (hne 24 (by decide)), wm]
    rintro rfl; exact absurd hh (by decide)
  · simp only [ExecCost.add, hqb, Nat.mul_one] at hc1c ⊢; omega
  · simp only [ExecCost.add, hc0b, hc1b, hc2b, hqb]
  · simp only [ExecCost.add, hc0cl, hc1cl, hc2cl]
private theorem prfFrame_sub' {a : Word} {i n j m : Nat}
    (hi : i ≤ j) (hn : j + m ≤ i + n)
    (ha : ∀ r ∈ prfLoopFrame i n, a.toNat < r.1 ∨ r.2 ≤ a.toNat) :
    ∀ r ∈ prfLoopFrame j m, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  have hh := ha _ List.mem_cons_self
  have hd := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact hh
  · simp only at hd ⊢; omega
private theorem prfFrame_buf' {s t : MachineState} {i n : Nat}
    (h : MemEqOutside (prfLoopFrame i n) s t) {tree : Nat} {seed : BitVec 128}
    (hb : FieldRun.PrfBuf s seed tree) : FieldRun.PrfBuf t seed tree := by
  have hm (a : Word) (ha : 0x1008 ≤ a.toNat) (hb' : a.toNat < rawBase) :
      t.getMem a = s.getMem a := h a (by
        simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl)
        · exact Or.inr ha
        · exact Or.inl (by dsimp only; omega))
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  exact ⟨(hm _ (by decide) (by decide)).trans b1, (hm _ (by decide) (by decide)).trans b2,
    (hm _ (by decide) (by decide)).trans b3, (hm _ (by decide) (by decide)).trans b4,
    (hm _ (by decide) (by decide)).trans b5, (hm _ (by decide) (by decide)).trans b6,
    (hm _ (by decide) (by decide)).trans b7⟩
theorem prf_loop_vm {hostIm guestIm : Image} {retPC enterPC entry : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : CodeAt guestIm entry prfLoopCode)
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128) :
    ∀ remaining i, i + (remaining + 1) ≤ 315 → ∀ s : MachineState, s.pc = entry →
      PrfLoopRegs s l i (remaining + 1) → FieldRun.PrfBuf s seed tree →
      VmRun E s (seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1) i)
        ((30 * 5 + 23) * (remaining + 1)) fun t as cost =>
          t.pc = entry + 24#64 ∧ RegsPreserved prfLoopClob s t ∧
          PrfLoopRegs t l (i + (remaining + 1)) 0 ∧ as.length = remaining + 1 ∧
          PrfAnswers t i as ∧ MemEqOutside (prfLoopFrame i (remaining + 1)) s t ∧
          cost.cycles ≤ (ORACLE_QUERY_RISCV_CYCLES + 173) * (remaining + 1) ∧
          cost.blocks = remaining + 1 ∧ cost.calls = remaining + 1 := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hi s hpc hr hb
    rw [show seqM (fun j => hQuery (htCoefQuery l tree j seed)) 1 i =
        (fun a => [a]) <$> hQuery (htCoefQuery l tree i seed) by simp [seqM]]
    refine (VmRun.map (fun a => [a]) (prf_turn_vm E hc hi s hpc hr hb)).conseq (by omega) ?_
    rintro t _ c ⟨a, ⟨hp, hreg, hcur, ha, hf, hcy, hbl, hcl⟩, rfl⟩ _
    exact ⟨hp, hreg, hcur, rfl, ha, hf, by omega, hbl, hcl⟩
  | succ remaining ih =>
    intro i hi s hpc hr hb
    have hturn := prf_turn_vm E hc hi s hpc hr hb
    have eq : seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1 + 1) i =
        (hQuery (htCoefQuery l tree i seed) >>= fun a => (fun as => a :: as) <$>
          seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1) (i + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [eq]
    refine (VmRun.bind hturn fun t a _ ⟨hp, hreg, hcur, ha, hf, hcy1, hbl1, hcl1⟩ _ =>
      VmRun.map (fun as => a :: as) (ih (i + 1) (by omega) t (by simpa using hp) hcur (prfFrame_buf' hf hb))).conseq (by omega) ?_
    rintro u _ c ⟨t, a, c1, c2, ⟨_, hreg1, _, ha1, hf1, hcy1, hbl1, hcl1⟩, _,
      ⟨as, ⟨hp2, hreg2, hcur2, hlen2, ha2, hf2, hcy2, hbl2, hcl2⟩, rfl⟩, _, rfl⟩ _
    refine ⟨hp2, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
      by rwa [show i + (remaining + 1 + 1) = i + 1 + (remaining + 1) by omega],
      by rw [List.length_cons, hlen2], ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj k hk
      cases j with
      | zero =>
        rw [hf2]
        · exact ha1 0 Nat.zero_lt_one k hk
        · intro r hr; simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [bv_ofNat_toNat_of_lt (by simp only [rawBase]; omega)]
          rcases hr with rfl | rfl
          · exact Or.inr (by simp only [rawBase]; omega)
          · exact Or.inl (by dsimp only; omega)
      | succ j =>
        simpa only [List.getD_cons_succ, Nat.add_right_comm i 1 j, Nat.add_assoc] using ha2 j (by simpa using hj) k hk
    · intro x hx
      exact (hf2 x (prfFrame_sub' (by omega) (by omega) hx)).trans (hf1 x (prfFrame_sub' (by omega) (by omega) hx))
    · simp only [ExecCost.add]; rw [Nat.mul_add, Nat.mul_one]; omega
    · simp only [ExecCost.add, hbl1, hbl2]; omega
    · simp only [ExecCost.add, hcl1, hcl2]; omega
theorem prf_run_vm {hostIm guestIm : Image} {retPC enterPC entry : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : CodeAt guestIm entry prfCode)
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128)
    (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    VmRun E s (PairedVerify.NewRow.htCoefM seed l tree) (30 * 17 + (30 * 5 + 23) * prfCalls l) fun t cs cost =>
      t.pc = entry + 92#64 ∧ RegsPreserved (prfSetupClob ++ prfLoopClob) s t ∧
      (∃ as, as.length = prfCalls l ∧ PrfAnswers t 0 as ∧
        cs = ShrincsGolfCandidate.S2769.coefsOf (PairedVerify.NewRow.count l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(0x1000, 0x1040), (rawBase, rawBase + 32 * prfCalls l)] s t ∧
      cost.cycles ≤ 510 + (ORACLE_QUERY_RISCV_CYCLES + 173) * prfCalls l ∧
      cost.blocks = prfCalls l ∧ cost.calls = prfCalls l := by
  have hs : CodeAt guestIm entry prfSetupCode := by
    have h := CodeAt.sub hc 0 17 (by decide); change CodeAt guestIm (entry + 0#64) prfSetupCode at h; simpa only [BitVec.add_zero] using h
  have hl : CodeAt guestIm (entry + 68#64) prfLoopCode := CodeAt.sub hc 17 6 (by decide)
  obtain ⟨mid, step, pc, reg, r, buf, mem⟩ := prf_setup_safe hs s hpc hh ht hn hlo hhi
  obtain ⟨rem, hrem⟩ : ∃ n, prfCalls l = n + 1 := ⟨prfCalls l - 1, by fin_cases l <;> decide⟩
  have hloop := prf_loop_vm E hl l tree seed rem 0 (by rw [← hrem]; fin_cases l <;> decide) mid pc (hrem ▸ r) buf
  rw [PairedVerify.NewRow.htCoefM_eq, ← prfCalls_eq, hrem]
  have hm := VmRun.map (fun as => ShrincsGolfCandidate.S2769.coefsOf (PairedVerify.NewRow.count l) (ShrincsGolfCandidate.S2795.joinAns as)) hloop
  rw [map_eq_bind_pure_comp] at hm
  refine VmRun.conseq (VmRun.steps_then step hm) le_rfl ?_
  rintro t cs cost ⟨c0, c1, _, hc0c, hc0b, hc0cl, ⟨as, ⟨hp, hreg, _, hlen, hans, hfr, hcy, hbl, hcl⟩, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [hp, BitVec.add_assoc]; rfl,
    reg.trans hreg (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    ⟨as, hrem ▸ hlen, hans, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hb := ha _ List.mem_cons_self
    have hd := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hfr, mem]
    · intro r hr; rcases List.mem_singleton.mp hr with rfl; simp only at hb ⊢; omega
    · simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
      rintro r (rfl | rfl)
      · simp only at hb ⊢; omega
      · exact hd
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, hc0b, hbl, Nat.zero_add]
  · simp only [ExecCost.add, hc0cl, hcl, Nat.zero_add]
end PrfVm
section ConvertVm
open TreeField
def convNativeCode : List (BitVec 32) := conversionDigitCode ++ [0x00008067#32]
theorem convNativeCode_len : convNativeCode.length = 52 := rfl
theorem short_setup_safe {im : Image} (l : Fin 4)
    (hc : CodeAt im (sharedEntry l) (shortHead l)) (hm : CodeAt im 0x1484 shortInit)
    (s : MachineState) (hs : s.pc = sharedEntry l) :
    ∃ t, SafeSteps im s 10 10 t ∧ t.pc = 0x149c ∧
      ConversionRegs t (8 * prfCalls l) 0 (coefficients l) ∧
      RegsPreserved [.x20, .x21, .x22, .x23, .x24, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · have a := symRun_safe_sound cfgHead0 hc s hs trivial
    have b := symRun_safe_sound fixedInit hm (cfgHead0.res.toState s) rfl trivial
    refine ⟨_, a.trans b, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun r hr => by cases r <;> first | rfl | simp at hr, fun _ => rfl⟩
  · have a := symRun_safe_sound cfgHead1 hc s hs trivial
    have b := symRun_safe_sound fixedInit hm (cfgHead1.res.toState s) rfl trivial
    refine ⟨_, a.trans b, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun r hr => by cases r <;> first | rfl | simp at hr, fun _ => rfl⟩
  · have a := symRun_safe_sound cfgHead2 hc s hs trivial
    have b := symRun_safe_sound fixedInit hm (cfgHead2.res.toState s) rfl trivial
    refine ⟨_, a.trans b, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun r hr => by cases r <;> first | rfl | simp at hr, fun _ => rfl⟩
  · have a := symRun_safe_sound cfgHead3 hc s hs trivial
    have b := symRun_safe_sound fixedInit hm (cfgHead3.res.toState s) rfl trivial
    refine ⟨_, a.trans b, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun r hr => by cases r <;> first | rfl | simp at hr, fun _ => rfl⟩
theorem conv_native_bridge {hostIm : Image} {retPC convPC : Word}
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hconv : CodeAt hostIm convPC convNativeCode)
    (l : Fin 4) (g : MachineState) (ws : List Nat) (hlen : ws.length = 8 * prfCalls l)
    (hr : ConversionRegs g ws.length 0 (coefficients l)) (hw : ConversionWords g 0 ws) :
    let visits := conversionVisits (coefficients l) ws.length
    NativeBridge hostIm retPC convPC g (pure ()) (14 * coefficients l + 37 * visits + 1)
      (fun g' _ c =>
        g'.pc = g.pc + 4#64 ∧ RegsPreserved conversionClob g g' ∧
        CoefficientsAt g' 0 (ShrincsGolfCandidate.S2769.coefsOf (coefficients l) (wordValue ws)) ∧
        MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] g g' ∧
        c.cycles = 14 * coefficients l + 46 * visits + 1 ∧ c.blocks = 0 ∧ c.calls = 0) := by
  intro visits
  have hpos : 0 < coefficients l := by fin_cases l <;> decide
  obtain ⟨n, hn⟩ : ∃ n, coefficients l = n + 1 := ⟨coefficients l - 1, by omega⟩
  have hraw : ws.length ≤ (coefBase - rawBase) / 4 := by rw [hlen]; fin_cases l <;> decide
  have hwidth : 4 * (n + 1) ≤ ws.length := by rw [← hn, hlen]; fin_cases l <;> decide
  have hcoef : coefBase + 24 * (0 + (n + 1)) ≤ workBase := by rw [← hn]; fin_cases l <;> decide
  have hwords_lt : ∀ w ∈ ws, w < 2 ^ 32 := by
    intro w hm; obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hm
    rw [← eq, ← List.getD_eq_getElem _ _ hj, ← hw j hj]; exact (g.getWord32 _).isLt
  obtain ⟨hdig, hret_c⟩ := split_code hconv
  have hconv_len : conversionDigitCode.length = 51 := rfl
  rw [Fold91.next, hconv_len] at hret_c
  apply NativeBridge.of_steps
  intro h hpc hra hregs hmem
  have hr_h : ConversionRegs h ws.length 0 (n + 1) := by
    rw [← hn]
    exact ⟨(hregs .x20 (by decide) (by decide)).trans hr.base,
      (hregs .x21 (by decide) (by decide)).trans hr.stop,
      (hregs .x22 (by decide) (by decide)).trans hr.dest,
      (hregs .x23 (by decide) (by decide)).trans hr.count_eq,
      (hregs .x24 (by decide) (by decide)).trans hr.correction_eq,
      (hregs .x25 (by decide) (by decide)).trans hr.divisor⟩
  have hw_h : ConversionWords h 0 ws := by
    intro j hj
    have hlt_a : rawBase + 4 * j < VM_LO := by simp only [rawBase, coefBase, VM_LO] at hraw ⊢; omega
    have halign_lt : (alignToDword (BitVec.ofNat 64 (rawBase + 4 * j))).toNat < VM_LO := by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold VM_LO at hlt_a; omega)]; unfold VM_LO at hlt_a ⊢; omega
    have hget : h.getWord32 (BitVec.ofNat 64 (rawBase + 4 * j)) = g.getWord32 (BitVec.ofNat 64 (rawBase + 4 * j)) := by
      unfold MachineState.getWord32; rw [hmem _ (Or.inl halign_lt)]
    have h0 := hw j hj
    rw [Nat.zero_add] at h0 ⊢
    change (h.getWord32 (BitVec.ofNat 64 (rawBase + 4 * j))).toNat = ws.getD j 0
    rw [hget]; exact h0
  obtain ⟨h1, hs1, hp1, hrg1, hc1, hf1⟩ := conversion_digits hdig h hpc ws 0 n hraw hwidth hcoef hr_h hw_h
  have hret_step := Steps.of_ret hret_c 0 rfl h1 (by simpa [BitVec.add_zero] using hp1)
  have htot := hs1.trans hret_step
  have hpvm : PreservesVM h (h1.setPC (h1.getReg .x1 &&& ~~~1#64)) := by
    apply PreservesVM.of_memEqOutside hf1
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> left <;> dsimp only <;> simp only [rawBase, coefBase, workBase, VM_LO] at hcoef ⊢ <;> omega
  have heq_steps : 14 * (n + 1) + 37 * conversionVisits (n + 1) ws.length + 1 = 14 * coefficients l + 37 * visits + 1 := by
    rw [← hn]
  have heq_cyc : 14 * (n + 1) + 46 * conversionVisits (n + 1) ws.length + 1 = 14 * coefficients l + 46 * visits + 1 := by
    rw [← hn]
  have hrg_tot : RegsPreserved conversionClob h (h1.setPC (h1.getReg .x1 &&& ~~~1#64)) :=
    fun r hr => MachineState.getReg_setPC.trans (hrg1 r (fun hmem => hr (List.mem_append_right _ hmem)))
  have hf_tot : MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] h (h1.setPC (h1.getReg .x1 &&& ~~~1#64)) := by
    intro a ha; apply hf1; simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← hn] using ha
  refine ⟨_, htot.of_eq heq_steps heq_cyc,
    by change h1.getReg .x1 &&& ~~~1#64 = retPC; rw [hrg1 .x1 (by decide), hra, hret_even],
    hpvm, rfl, mkGuestState_regsPreserved hregs hrg_tot, ?_, mkGuestState_memEqOutside hmem hf_tot, rfl, rfl, rfl⟩
  rw [conversionCoefficients_eq _ _ hwords_lt hwidth, ← hn] at hc1
  intro j hj
  have hcl : (ShrincsGolfCandidate.S2769.coefsOf (coefficients l) (wordValue ws)).length = coefficients l := by
    rw [CosetNTT.coefsOf_eq, List.length_ofFn]
  have hj' : j < coefficients l := hcl ▸ hj
  have hhi_j : coefBase + 24 * j + 24 ≤ workBase := by omega
  have hmk (off : Nat) (hoff : off ≤ 16) :
      (mkGuestState g (h1.setPC (h1.getReg .x1 &&& ~~~1#64))).getMem (BitVec.ofNat 64 (coefBase + 24 * j + off)) =
        h1.getMem (BitVec.ofNat 64 (coefBase + 24 * j + off)) := by
    refine (mkGuestState_getMem_safe g _ (Or.inl ?_)).trans rfl
    rw [bv_ofNat_toNat_of_lt (by simp only [coefBase, workBase] at hhi_j ⊢; omega)]
    simp only [coefBase, workBase, VM_LO] at hhi_j ⊢; omega
  have hcj := hc1 j hj
  rw [Nat.zero_add] at hcj ⊢
  have hmk0 := hmk 0 (by decide)
  rw [Nat.add_zero] at hmk0
  exact ⟨hmk0.trans hcj.1, (hmk 8 (by decide)).trans hcj.2.1, (hmk 16 (by decide)).trans hcj.2.2⟩
theorem convert_shared_vm {hostIm guestIm : Image} {retPC enterPC convPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hconv : CodeAt hostIm convPC convNativeCode)
    (hconv_ok : 0 < convPC.toNat ∧ convPC.toNat < 0x8000 ∧ convPC.toNat % 4 = 0)
    (l : Fin 4) {s : MachineState} {as : List (BitVec 256)}
    (hc : CodeAt guestIm (sharedEntry l) (shortHead l))
    (hm : CodeAt guestIm 0x1484 shortInit)
    (hbridge : CodeAt guestIm 0x149c [callNativeWord convPC, 0x00008067#32])
    (hpc : s.pc = sharedEntry l) (ha : PrfAnswers s 0 as) (hlen : as.length = prfCalls l) :
    VmRun E s (pure ()) (30 * 10 + (conversionSteps l + 1 + 90) + 30 * 1) fun t _ c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (ShrincsGolfCandidate.S2769.coefsOf (PairedVerify.NewRow.count l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t ∧
      c.cycles ≤ conversionCycles l + 421 ∧ c.blocks = 0 ∧ c.calls = 0 := by
  let ws := List.ofFn fun i : Fin (8 * as.length) => conversionWord s i
  have hw : ConversionWords s 0 ws := fun i hi => by
    have him : i < 8 * as.length := by simpa [ws] using hi
    simp only [Nat.zero_add, ws, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  have hwlen : ws.length = 8 * prfCalls l := by simp [ws, hlen]
  obtain ⟨u, su, up, ur, urg, um⟩ := short_setup_safe l hc hm s hpc
  have uw : ConversionWords u 0 ws := fun j hj => by
    simpa only [conversionWord, MachineState.getWord32, um] using hw j hj
  rw [← hwlen] at ur
  have hcn : CallNativeAt guestIm u.pc convPC :=
    ⟨up ▸ (split_code hbridge).1, hconv_ok.1, hconv_ok.2.1, hconv_ok.2.2⟩
  have hbr := conv_native_bridge hret_even hconv l u ws hwlen ur uw
  have hpre := VmRun.steps_then su (VmRun.of_native (E := E) hcn hbr)
  refine (VmRun.then_steps_var (M := 1) hpre ?_).conseq ?_ (fun _ _ _ z _ => z)
  · rintro v _ c ⟨c0, c1, _, hc0c, hc0b, hc0cl, ⟨cn, ⟨hpv, hrgv, hcoefv, hfrv, hcyv, hblv, hclv⟩, _, hc1c, hc1b, hc1cl⟩, _, rfl⟩ _
    have hpv' : v.pc = 0x149c + 4#64 := hpv.trans (congrArg (· + 4#64) up)
    have hret_g := SafeSteps.of_ret hbridge 1 rfl v hpv'
    refine ⟨1, 1, v.setPC (v.getReg .x1 &&& ~~~1#64), le_rfl, hret_g, fun c2 _ hc2c hc2b hc2cl => ?_⟩
    have hnum : wordValue ws = ShrincsGolfCandidate.S2795.joinAns as :=
      ha.conversion_input (hlen ▸ (by fin_cases l <;> decide : prfCalls l ≤ 315))
    have hcoef_eq : coefficients l = PairedVerify.NewRow.count l := by fin_cases l <;> decide
    rw [hnum, hcoef_eq] at hcoefv
    have hrg_all : RegsPreserved conversionClob s (v.setPC (v.getReg .x1 &&& ~~~1#64)) :=
      fun r hr => MachineState.getReg_setPC.trans
        ((hrgv r hr).trans (urg r (by revert hr; cases r <;> decide)))
    refine ⟨by change v.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64; rw [hrgv .x1 (by decide), urg .x1 (by decide)],
      hrg_all, hcoefv, fun a ha => (hfrv a ha).trans (um a), ?_,
      by simp only [ExecCost.add, hc0b, hc1b, hc2b, hblv],
      by simp only [ExecCost.add, hc0cl, hc1cl, hc2cl, hclv]⟩
    have hcc : conversionCycles l = 10 + 14 * coefficients l + 46 * conversionVisits (coefficients l) ws.length := by
      simp only [conversionCycles, hwlen]
    simp only [ExecCost.add] at hc1c ⊢; omega
  · have hcs : conversionSteps l = 10 + 14 * coefficients l + 37 * conversionVisits (coefficients l) ws.length := by
      simp only [conversionSteps, hwlen]
    omega
end ConvertVm
section StartsVm
open Starts
theorem scatter_turn_safe {im : Image} {entry : Word} {s : MachineState}
    (hc : CodeAt im entry TreeT.Scatter.code) (pc : s.pc = entry)
    {src dst stop : Nat} (a : s.getReg .x6 = w src) (b : s.getReg .x28 = w dst)
    (e : s.getReg .x5 = w stop) (sa : src % 8 = 0) (da : dst % 8 = 0)
    (sb : src + 24 ≤ stop) (eb : stop ≤ dst) (db : dst + 24 ≤ VM_LO) :
    ∃ t, SafeSteps im s 9 9 t ∧ t.pc = (if src + 24 = stop then entry + 36 else entry) ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst, dst + 24)] s t ∧
      t.getReg .x6 = w (src + 24) ∧ t.getReg .x28 = w (dst + 24) ∧
      Ntt.cell t (w dst) = Ntt.cell s (w src) := by
  have hmem_hi : dst + 24 ≤ MEMORY_BYTES := by simp only [VM_LO, MEMORY_BYTES] at db ⊢; omega
  have hacc {p i : Nat} (al : p % 8 = 0) (ia : i % 8 = 0) (bd : p + i + 8 ≤ VM_LO) :
      safeAccessValid (w p + w i) 8 = true := by
    rw [w, w, bv_ofNat_add]
    exact safeAccessValid_of_align8 (by omega) (by simp only [VM_LO, MEMORY_BYTES] at bd ⊢; omega)
      (Or.inl (by unfold VM_LO at bd ⊢; omega))
  have hsf := symRun_safe_reloc TreeT.Scatter.copyBlock rfl hc s pc (by
    simp only [obligsSafe, TreeT.Scatter.copyBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, a, b]
    repeat' first | apply And.intro | apply hacc <;> first | assumption | decide | omega)
  obtain ⟨t, hst, hpost⟩ := TreeT.Scatter.turn hc pc a b e sa da sb eb hmem_hi
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem scatter_loop_safe {im : Image} {entry : Word} {s : MachineState}
    (hc : CodeAt im entry TreeT.Scatter.code) (n : Nat) (pc : s.pc = entry)
    {src dst : Nat} (a : s.getReg .x6 = w src) (b : s.getReg .x28 = w dst)
    (e : s.getReg .x5 = w (src + 24 * (n + 1))) (sa : src % 8 = 0) (da : dst % 8 = 0)
    (sep : src + 24 * (n + 1) ≤ dst) (db : dst + 24 * (n + 1) ≤ VM_LO) :
    ∃ t, SafeSteps im s (9 * (n + 1)) (9 * (n + 1)) t ∧ t.pc = entry + 36 ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst, dst + 24 * (n + 1))] s t ∧
      ∀ i < n + 1, Ntt.cell t (w (dst + 24 * i)) = Ntt.cell s (w (src + 24 * i)) := by
  induction n generalizing s src dst with
  | zero =>
    obtain ⟨t, run, tp, r, m, _, _, out⟩ := scatter_turn_safe hc pc a b e sa da (by omega) sep db
    exact ⟨t, run, by simpa using tp, r, m, fun i hi => by rw [show i = 0 by omega]; exact out⟩
  | succ n ih =>
    obtain ⟨u, su, up, ur, um, ua, ub, out⟩ := scatter_turn_safe hc pc a b e sa da (by omega) sep (by omega)
    rw [if_neg (by omega)] at up
    have ue : u.getReg .x5 = w (src + 24 + 24 * (n + 1)) := by
      rw [ur _ (by decide), e, show src + 24 + 24 * (n + 1) = src + 24 * (n + 1 + 1) by omega]
    obtain ⟨t, ut, tp, tr, tm, copy⟩ := ih up ua ub ue (by omega) (by omega) (by omega) (by omega)
    refine ⟨t, (su.trans ut).of_eq (by omega) (by omega), tp, ur.trans tr (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro p h; simp only [List.forall_mem_singleton] at h
      rw [tm p, um p] <;> simp only [List.forall_mem_singleton] <;> omega
    · rintro (_ | i) hi
      · exact (Ntt.cell_preserved (a := dst) (by simp only [VM_LO, MEMORY_BYTES] at db ⊢; omega) tm (by simp)).trans out
      · rw [show dst + 24 * (i + 1) = dst + 24 + 24 * i by omega,
            show src + 24 * (i + 1) = src + 24 + 24 * i by omega, copy i (by omega)]
        apply Ntt.cell_preserved (by simp only [VM_LO, MEMORY_BYTES] at db ⊢; omega) um
        simp only [List.forall_mem_singleton]; omega
def argsVm (l : Fin 4) : List (BitVec 32) :=
  (Starts.args l).take 6 ++ [callNativeWord 0x1004#64]
theorem argsVm_len (l : Fin 4) : (argsVm l).length = 7 := by fin_cases l <;> rfl
def blockVm (l : Fin 4) : List (BitVec 32) :=
  Starts.launch l ++ (Starts.convert l ++ (Starts.resetCode ++
    (argsVm l ++ (Starts.cursors l ++ (TreeT.Scatter.code ++ Starts.advance l)))))
theorem blockVm_len (l : Fin 4) : (blockVm l).length = 32 := by fin_cases l <;> rfl
def driversVm (exit : Fin 3 → BitVec 32) (rest : List (BitVec 32)) : List (BitVec 32) :=
  blockVm 0 ++ ([exit 0] ++ (blockVm 1 ++ ([exit 1] ++ (blockVm 2 ++ ([exit 2] ++
    (blockVm 3 ++ ([callNativeWord 0x30c0#64] ++ rest)))))))
shrincs_block vargs0 := symRun {} ((Starts.args 0).take 6) 0x000037c8#64 6
shrincs_block vargs1 := symRun {} ((Starts.args 1).take 6) 0x0000384c#64 6
shrincs_block vargs2 := symRun {} ((Starts.args 2).take 6) 0x000038d0#64 6
shrincs_block vargs3 := symRun {} ((Starts.args 3).take 6) 0x00003954#64 6
structure PlacedVm (guestIm hostIm : Image) (convPC : Word) (l : Fin 4) : Prop where
  core : CodeAt hostIm 0x1004 Ntt.code
  convNat : CodeAt hostIm convPC convNativeCode
  convOk : 0 < convPC.toNat ∧ convPC.toNat < 0x8000 ∧ convPC.toNat % 4 = 0
  prf : CodeAt guestIm Link.coefPrfEntry TreeField.prfCode
  ret : CodeAt guestIm (Link.coefPrfEntry + 92) [0x00008067#32]
  conv : CodeAt guestIm (TreeField.sharedEntry l) (TreeField.shortHead l)
  fixed : CodeAt guestIm 0x1484 TreeField.shortInit
  convBridge : CodeAt guestIm 0x149c [callNativeWord convPC, 0x00008067#32]
  start : CodeAt guestIm (Starts.pc l) (Starts.launch l)
  call : CodeAt guestIm (Starts.pc l 16) (Starts.convert l)
  reset : CodeAt guestIm (Starts.pc l 20) Starts.resetCode
  arg : CodeAt guestIm (Starts.pc l 28) (argsVm l)
  copy : CodeAt guestIm (Starts.pc l 56) (Starts.cursors l)
  move : CodeAt guestIm (Starts.pc l 80) TreeT.Scatter.code
  next : CodeAt guestIm (Starts.pc l 116) (Starts.advance l)
private theorem nodeAt_eq_of_lt {s t : MachineState} {a : Nat} {nd : ShrincsGolfCandidate.S2795.Node}
    (ha : a + 24 ≤ VM_LO) (h : NodeAt s (w a) nd)
    (hm : ∀ z : Word, z.toNat < VM_LO → t.getMem z = s.getMem z) : NodeAt t (w a) nd := by
  have h0 : (w a).toNat < VM_LO := by rw [w, bv_ofNat_toNat_of_lt (by unfold VM_LO at ha; omega)]; omega
  have h8 : (w a + 8#64).toNat < VM_LO := by
    rw [w, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by unfold VM_LO at ha; omega)]; omega
  have h16 : (w a + 16#64).toNat < VM_LO := by
    rw [w, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by unfold VM_LO at ha; omega)]; omega
  exact ⟨(hm _ h0).trans h.1, (hm _ h8).trans h.2.1, (hm _ h16).trans h.2.2⟩
theorem ntt_native_bridge {hostIm : Image} {retPC : Word}
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hcore : CodeAt hostIm 0x1004 Ntt.code)
    {l : Fin 4} {ro X j : Nat} (hj : j < cosets l)
    (addr : Keygen.Table ro) (hro_hi : VM_HI ≤ ro)
    (g : MachineState)
    (hbase : g.getReg .x8 = w ro)
    (hdata : DataAt Ntt.data ro g)
    (hlen : g.getReg .x10 = w (size l)) (hcnt : g.getReg .x11 = w (D l))
    (hcos : g.getReg .x12 = w j) (htab : g.getReg .x13 = w (ro + Ntt.twiddleOffset))
    (hinp : ∀ i, Ntt.Prep.Input (l := l) (ShrincsGolfCandidate.S2795.Red.Gen.digits CosetNTT.P (D l) X) j i g) :
    NativeBridge hostIm retPC 0x1004#64 g (pure ()) (Ntt.transformCycles l j)
      (fun g' _ c =>
        g'.pc = g.pc + 4#64 ∧ RegsPreserved Ntt.transformRegs g g' ∧
        MemEqOutside (Ntt.Prep.frame l) g g' ∧
        (∀ i, Ntt.Prep.Input (l := l) (ShrincsGolfCandidate.S2795.Red.Gen.digits CosetNTT.P (D l) X) (j + 1) i g') ∧
        (∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = ⟨j, hj⟩ →
          NodeAt g' (w (ptr (CosetNTT.place x).2)) (startOf l (ShrincsGolfCandidate.S2769.coefsOf (D l) X) x.1 x.2)) ∧
        c.cycles ≤ Ntt.transformCycles l j ∧ c.blocks = 0 ∧ c.calls = 0) := by
  intro h hpc hra hregs hmem
  have hlo (a : Word) (ha : a.toNat < VM_LO) : h.getMem a = g.getMem a := hmem a (Or.inl ha)
  have hhi (a : Word) (ha : VM_HI ≤ a.toNat) : h.getMem a = g.getMem a := hmem a (Or.inr ha)
  have hload : Ntt.Prep.Loaded ro h := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound (fun i hi => by
      have hge : VM_HI ≤ (BitVec.ofNat 64 (ro + 8 * i)).toNat := by
        have hb := addr.bound; unfold MEMORY_BYTES at hb
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      exact (hhi _ hge).trans (hdata i (by rwa [Ntt.data_length])))
  have cell_eq_of_lt {s t : MachineState} {a : Nat}
      (ha : a + 24 ≤ VM_LO)
      (hm : ∀ z : Word, z.toNat < VM_LO → t.getMem z = s.getMem z) : Ntt.cell t (w a) = Ntt.cell s (w a) := by
    have h0 : (w a).toNat < VM_LO := by rw [w, bv_ofNat_toNat_of_lt (by unfold VM_LO at ha; omega)]; omega
    have h8 : (w a + 8#64).toNat < VM_LO := by
      rw [w, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by unfold VM_LO at ha; omega)]; omega
    have h16 : (w a + 16#64).toNat < VM_LO := by
      rw [w, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by unfold VM_LO at ha; omega)]; omega
    simp only [Ntt.cell, hm _ h0, hm _ h8, hm _ h16]
  have hinp_h : ∀ i, Ntt.Prep.Input (l := l) (ShrincsGolfCandidate.S2795.Red.Gen.digits CosetNTT.P (D l) X) j i h := by
    intro i; apply (hinp i).keep; intro hi
    have hdc := (Ntt.Prep.dBound l).1
    exact cell_eq_of_lt (by unfold Ntt.Prep.coef TreeField.coefBase VM_LO; omega) hlo
  obtain ⟨h', hst, hp', hrg', hfr', hinp', hcur'⟩ :=
    Ntt.transform_start_run hcore (l := l) X ⟨j, hj⟩ hpc
      ((hregs .x8 (by decide) (by decide)).trans hbase) hload
      ((hregs .x10 (by decide) (by decide)).trans hlen)
      ((hregs .x11 (by decide) (by decide)).trans hcnt)
      ((hregs .x12 (by decide) (by decide)).trans hcos)
      ((hregs .x13 (by decide) (by decide)).trans htab) hinp_h
  have hsteps_le : ∀ {k cyc : Nat} {s t : MachineState}, Steps hostIm s k cyc t → k ≤ cyc := by
    intro k cyc s t hr; induction hr with
    | refl => exact le_rfl
    | @step _ _ _ i _ _ _ _ _ ih =>
      have : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
      omega
  have hpvm : PreservesVM h h' := by
    apply PreservesVM.of_memEqOutside hfr'
    intro r hr; have hsz := Ntt.Pass.size_bound l; have hdc := (Ntt.Prep.dBound l).1
    simp only [Ntt.Prep.frame, Ntt.Prep.coef, TreeField.coefBase, Ntt.Pass.slab, ptr,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> left <;> dsimp only <;> unfold VM_LO <;> omega
  refine (SimRun.of_steps_val () hst).conseq (hsteps_le hst) ?_
  rintro u _ _ ⟨hu, rfl, rfl⟩ _
  subst u
  refine ⟨by rw [hp', hra, hret_even], hpvm, mkGuestState g h', rfl,
    mkGuestState_getReg_x1 g h', fun _ h0 h1 => mkGuestState_getReg_ne g h' h0 h1,
    fun _ ha => mkGuestState_getMem_safe g h' ha, rfl,
    mkGuestState_regsPreserved hregs hrg',
    mkGuestState_memEqOutside hmem hfr', ?_, ?_, le_rfl, rfl, rfl⟩
  · intro i; apply (hinp' i).keep; intro hi
    have hdc := (Ntt.Prep.dBound l).1
    exact cell_eq_of_lt (by unfold Ntt.Prep.coef TreeField.coefBase VM_LO; omega)
      (fun z hz => mkGuestState_getMem_safe g h' (Or.inl hz))
  · intro x hx
    have hsz := Ntt.Pass.size_bound l
    have hlt2 := (CosetNTT.place x).2.isLt
    exact nodeAt_eq_of_lt (by unfold ptr VM_LO; omega) (hcur' x hx)
      (fun z hz => mkGuestState_getMem_safe g h' (Or.inl hz))
def cosetExtra (l : Fin 4) : Nat := 30 * (6 + 6 + 9 * size l + 3) + 90
def elapsedVm (l : Fin 4) : Nat → Nat
  | 0 => 0
  | n + 1 => elapsedVm l n + ((if n = 0 then (![347783, 774629, 347133, 348358] : Fin 4 → Nat) l
      else (![389705, 860528, 385493, 393431] : Fin 4 → Nat) l) + cosetExtra l)
theorem coset_run_vm {hostIm guestIm : Image} {retPC enterPC convPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    {l : Fin 4} {ro X j : Nat} {sp : Word} {s : MachineState}
    (hc : PlacedVm guestIm hostIm convPC l) (addr : Keygen.Table ro) (hro_hi : VM_HI ≤ ro)
    (hj : j < cosets l) (h : Starts.State l ro X j sp s) :
    VmRun E s (pure ()) (Ntt.transformCycles l j + cosetExtra l) fun t _ c =>
      MemEqOutside Starts.frame s t ∧ Starts.State l ro X (j + 1) sp t ∧
      c.cycles ≤ Ntt.transformCycles l j + cosetExtra l ∧ c.blocks = 0 ∧ c.calls = 0 := by
  have hp28 : s.pc = Starts.pc l 28 := h.pos.trans (if_neg (by omega))
  have harg_pre : CodeAt guestIm (Starts.pc l 28) ((Starts.args l).take 6) := by
    have hsub := CodeAt.sub hc.arg 0 6 (by rw [argsVm_len]; decide)
    have heq : (argsVm l).take 6 = (Starts.args l).take 6 := by fin_cases l <;> rfl
    rw [show Starts.pc l 28 + BitVec.ofNat 64 (4 * 0) = Starts.pc l 28 by simp, List.drop_zero, heq] at hsub
    exact hsub
  have harg_call : CodeAt guestIm (Starts.pc l 52) [callNativeWord 0x1004#64] := by
    have hsub := CodeAt.sub hc.arg 6 1 (by rw [argsVm_len])
    have heq : ((argsVm l).drop 6).take 1 = [callNativeWord 0x1004#64] := by fin_cases l <;> rfl
    have hpc_eq : Starts.pc l 28 + BitVec.ofNat 64 (4 * 6) = Starts.pc l 52 := by fin_cases l <;> rfl
    rw [heq, hpc_eq] at hsub; exact hsub
  have heq_tw : s.getReg .x8 + w Ntt.twiddleOffset = w (ro + Ntt.twiddleOffset) := by
    rw [h.base, w, w, bv_ofNat_add]
  obtain ⟨a, sa, ap, len, cnt, cos, tab, ar, am⟩ :
      ∃ a, SafeSteps guestIm s 6 6 a ∧ a.pc = Starts.pc l 52 ∧
        a.getReg .x10 = w (size l) ∧ a.getReg .x11 = w (D l) ∧ a.getReg .x12 = w j ∧
        a.getReg .x13 = w (ro + Ntt.twiddleOffset) ∧
        RegsPreserved [.x10, .x11, .x12, .x13] s a ∧ ∀ q, a.getMem q = s.getMem q := by
    fin_cases l
    · exact ⟨_, symRun_safe_sound vargs0 harg_pre s hp28 trivial, rfl, rfl, rfl, h.idx, heq_tw, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_, symRun_safe_sound vargs1 harg_pre s hp28 trivial, rfl, rfl, rfl, h.idx, heq_tw, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_, symRun_safe_sound vargs2 harg_pre s hp28 trivial, rfl, rfl, rfl, h.idx, heq_tw, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_, symRun_safe_sound vargs3 harg_pre s hp28 trivial, rfl, rfl, rfl, h.idx, heq_tw, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have hcn : CallNativeAt guestIm a.pc 0x1004#64 := ⟨ap ▸ harg_call, by decide, by decide, by decide⟩
  have hbr := ntt_native_bridge hret_even hc.core hj addr hro_hi a ((ar _ (by decide)).trans h.base)
    (fun k hk => (am _).trans (h.data k hk)) len cnt cos tab (fun i => (h.input i).same am)
  have hpre := VmRun.steps_then sa (VmRun.of_native (E := E) hcn hbr)
  refine (VmRun.then_steps_var (M := 6 + 9 * size l + 3) hpre ?_).conseq (by unfold cosetExtra; omega) (fun _ _ _ z _ => z)
  rintro b _ c ⟨c0, c1, _, hc0c, hc0b, hc0cl, ⟨cn, ⟨bp, br, bm, binp, bcur, hc_ntt, hb_ntt, hcl_ntt⟩, _, hc1c, hc1b, hc1cl⟩, _, rfl⟩ _
  have bp56 : b.pc = Starts.pc l 56 := by
    rw [bp, ap]; fin_cases l <;> rfl
  have bj : b.getReg .x7 = w j := (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  have hcopy_eq : b.getReg .x7 * w (24 * size l) + w 0x50000 = w (Starts.dst l j) := by
    rw [bj, w, w, w, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; unfold Starts.dst; ac_rfl
  obtain ⟨u, bu, up, src, stop, out, ur, um⟩ :
      ∃ u, SafeSteps guestIm b 6 9 u ∧ u.pc = Starts.pc l 80 ∧ u.getReg .x6 = w 0x48000 ∧
        u.getReg .x5 = w (ptr (size l)) ∧ u.getReg .x28 = w (Starts.dst l j) ∧
        RegsPreserved [.x5, .x6, .x28, .x29] b u ∧ ∀ q, u.getMem q = b.getMem q := by
    fin_cases l
    · exact ⟨_, symRun_safe_sound Starts.cursors0 hc.copy b bp56 trivial, rfl, rfl, rfl, hcopy_eq, SymState.regsPreserved rfl b _, SymState.memEq_of_nil rfl b _⟩
    · exact ⟨_, symRun_safe_sound Starts.cursors1 hc.copy b bp56 trivial, rfl, rfl, rfl, hcopy_eq, SymState.regsPreserved rfl b _, SymState.memEq_of_nil rfl b _⟩
    · exact ⟨_, symRun_safe_sound Starts.cursors2 hc.copy b bp56 trivial, rfl, rfl, rfl, hcopy_eq, SymState.regsPreserved rfl b _, SymState.memEq_of_nil rfl b _⟩
    · exact ⟨_, symRun_safe_sound Starts.cursors3 hc.copy b bp56 trivial, rfl, rfl, rfl, hcopy_eq, SymState.regsPreserved rfl b _, SymState.memEq_of_nil rfl b _⟩
  have hpos_sz : 0 < size l := by fin_cases l <;> decide
  have hlim := Starts.room hj
  have hsz := Ntt.Pass.size_bound l
  have heq_sz : size l - 1 + 1 = size l := by omega
  obtain ⟨v, uv, vp, vr, vm, copied⟩ := scatter_loop_safe hc.move (size l - 1) up src out
    (by rw [heq_sz]; exact stop) (by decide) (by unfold Starts.dst; omega)
    (by unfold Starts.dst; omega) (by unfold Starts.dst at hlim ⊢; unfold VM_LO; omega)
  rw [heq_sz] at uv vm copied
  rw [show Starts.pc l 80 + 36 = Starts.pc l 116 by fin_cases l <;> rfl] at vp
  have hvj : v.getReg .x7 = w j := (vr _ (by decide)).trans ((ur _ (by decide)).trans bj)
  have hadd1 : v.getReg .x7 + 1#64 = w (j + 1) := by change v.getReg .x7 + w 1 = _; rw [hvj, w, w, bv_ofNat_add]
  have hbd_c : cosets l ≤ 22 := by fin_cases l <;> decide
  have hatEnd : v.getReg .x7 + 1#64 = w (cosets l) ↔ j + 1 = cosets l := by
    rw [hadd1, ← BitVec.toNat_inj, w, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨t, vt, tp, tj, tr, tm⟩ :
      ∃ t, SafeSteps guestIm v 3 3 t ∧ t.pc = Starts.resume l (j + 1) ∧ t.getReg .x7 = w (j + 1) ∧
        RegsPreserved [.x5, .x7] v t ∧ ∀ q, t.getMem q = v.getMem q := by
    fin_cases l
    · refine ⟨_, symRun_safe_sound Starts.advance0 hc.next v vp trivial, ?_, hadd1, SymState.regsPreserved rfl v _, SymState.memEq_of_nil rfl v _⟩
      rw [Result.toState, SymState.toState_pc]; simp only [Starts.advance0.res, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne, ne_eq, ite_not]
      unfold Starts.resume; exact if_congr hatEnd rfl rfl
    · refine ⟨_, symRun_safe_sound Starts.advance1 hc.next v vp trivial, ?_, hadd1, SymState.regsPreserved rfl v _, SymState.memEq_of_nil rfl v _⟩
      rw [Result.toState, SymState.toState_pc]; simp only [Starts.advance1.res, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne, ne_eq, ite_not]
      unfold Starts.resume; exact if_congr hatEnd rfl rfl
    · refine ⟨_, symRun_safe_sound Starts.advance2 hc.next v vp trivial, ?_, hadd1, SymState.regsPreserved rfl v _, SymState.memEq_of_nil rfl v _⟩
      rw [Result.toState, SymState.toState_pc]; simp only [Starts.advance2.res, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne, ne_eq, ite_not]
      unfold Starts.resume; exact if_congr hatEnd rfl rfl
    · refine ⟨_, symRun_safe_sound Starts.advance3 hc.next v vp trivial, ?_, hadd1, SymState.regsPreserved rfl v _, SymState.memEq_of_nil rfl v _⟩
      rw [Result.toState, SymState.toState_pc]; simp only [Starts.advance3.res, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne, ne_eq, ite_not]
      unfold Starts.resume; exact if_congr hatEnd rfl rfl
  refine ⟨6 + 9 * size l + 3, 9 + 9 * size l + 3, t, le_rfl, (bu.trans uv).trans vt, fun c2 _ hc2c hc2b hc2cl => ?_⟩
  have mt : MemEqOutside [(Starts.dst l j, Starts.dst l j + 24 * size l)] b t :=
    fun p hp => (tm p).trans ((vm p hp).trans (um p))
  have hdc := (Ntt.Prep.dBound l).1
  have sub : MemEqOutside [(0x44000, 0x4e000)] s b := fun p hp =>
    (bm p (by simp only [Ntt.Prep.frame, Ntt.Prep.coef, TreeField.coefBase, Ntt.Pass.slab, ptr,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hp ⊢; omega)).trans (am _)
  have fr : MemEqOutside Starts.frame s t := fun p hp =>
    (mt p (by simp only [Starts.frame, Starts.dst, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hp ⊢; unfold Starts.dst at hlim; omega)).trans
      (sub p (by simp only [Starts.frame, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hp ⊢; omega))
  have keep2 : t.getReg .x2 = s.getReg .x2 := by rw [tr, vr, ur, br, ar] <;> decide
  have keep8 : t.getReg .x8 = s.getReg .x8 := by rw [tr, vr, ur, br, ar] <;> decide
  refine ⟨fr, ⟨tp, keep2.trans h.stack, tj, keep8.trans h.base, ?_, ?_, ?_⟩, ?_,
    by simp only [ExecCost.add, hc0b, hc1b, hc2b, hb_ntt],
    by simp only [ExecCost.add, hc0cl, hc1cl, hc2cl, hcl_ntt]⟩
  · exact addr.keep h.data fun p hp => fr p (by have := addr.above; simp [Starts.frame]; omega)
  · intro i; apply (binp i).keep; intro hi
    apply Ntt.cell_preserved (by unfold Ntt.Prep.coef TreeField.coefBase MEMORY_BYTES; omega) mt
    simp only [List.forall_mem_singleton, Ntt.Prep.coef, TreeField.coefBase, Starts.dst]; omega
  · have hprod : size l * j ≤ 1024 * 22 := Nat.mul_le_mul hsz (by omega)
    have hprev : StartsAt l X j b := by
      intro x hx
      have hlow : CosetNTT.ix x < size l * j := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hpos_sz).mp hx
      have old := h.starts x hx
      have hm (p : Word) (hp : 0x50000 ≤ p.toNat) : b.getMem p = s.getMem p := sub p (by simp; omega)
      unfold NodeAt; rw [hm, hm, hm] <;> first | exact old | (simp only [bv_ofNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    apply StartsAt.append (l := l) (s := b) ⟨j, hj⟩ hprev _ bcur
    · intro i hi
      change Ntt.cell t (w (0x50000 + 24 * (size l * j + i))) = _
      rw [show 0x50000 + 24 * (size l * j + i) = Starts.dst l j + 24 * i by unfold Starts.dst; omega]
      have c := copied i hi; simp only [Ntt.cell, tm, um] at c ⊢; exact c
    · intro a ha hb; change a < Starts.dst l j at hb; apply mt
      simp only [List.forall_mem_singleton, Starts.dst] at hb ⊢; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · unfold cosetExtra; simp only [ExecCost.add] at hc1c ⊢; omega
theorem cosets_run_vm {hostIm guestIm : Image} {retPC enterPC convPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    {l : Fin 4} {ro X : Nat} {sp : Word} {s : MachineState}
    (hc : PlacedVm guestIm hostIm convPC l) (addr : Keygen.Table ro) (hro_hi : VM_HI ≤ ro)
    (init : Starts.State l ro X 0 sp s) (n : Nat) (hn : n ≤ cosets l) :
    VmRun E s (pure ()) (elapsedVm l n) fun t _ c =>
      MemEqOutside Starts.frame s t ∧ Starts.State l ro X n sp t ∧
      c.cycles ≤ elapsedVm l n ∧ c.blocks = 0 ∧ c.calls = 0 := by
  induction n with
  | zero =>
    refine (VmRun.of_steps_val () (SafeSteps.refl s)).conseq (Nat.zero_le _) ?_
    rintro _ _ c ⟨rfl, _, _, hc0, hb, hcl⟩ _
    exact ⟨fun _ _ => rfl, init, hc0, hb, hcl⟩
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 : ∀ t (_ : Unit) (c1 : ExecCost),
        (MemEqOutside Starts.frame s t ∧ Starts.State l ro X n sp t ∧ c1.cycles ≤ elapsedVm l n ∧ c1.blocks = 0 ∧ c1.calls = 0) →
        c1.steps ≤ elapsedVm l n →
        VmRun E t (pure ()) (Ntt.transformCycles l n + cosetExtra l) fun u _ c2 =>
          MemEqOutside Starts.frame s u ∧ Starts.State l ro X (n + 1) sp u ∧
          c1.cycles + c2.cycles ≤ elapsedVm l (n + 1) ∧ c2.blocks = 0 ∧ c2.calls = 0 := by
      rintro t _ c1 ⟨hfr1, hst1, hcy1, _, _⟩ _
      refine (coset_run_vm E hret_even hc addr hro_hi hn hst1).conseq le_rfl ?_
      rintro u _ c2 ⟨hfr2, hst2, hcy2, hb2, hcl2⟩ _
      refine ⟨fun p hp => (hfr2 p hp).trans (hfr1 p hp), hst2, ?_, hb2, hcl2⟩
      rw [Ntt.transform_cycles] at hcy2; rw [elapsedVm]; omega
    have hbd : elapsedVm l n + (Ntt.transformCycles l n + cosetExtra l) = elapsedVm l (n + 1) := by
      rw [Ntt.transform_cycles, elapsedVm]
    have hbind := VmRun.bind h1 h2
    rw [pure_bind, hbd] at hbind
    refine hbind.conseq le_rfl ?_
    rintro u _ c ⟨_, _, c1, c2, ⟨_, _, _, hb1, hcl1⟩, _, ⟨hfr, hst, hcy, hb2, hcl2⟩, _, rfl⟩ _
    exact ⟨hfr, hst, hcy, by simp only [ExecCost.add, hb1, hb2], by simp only [ExecCost.add, hcl1, hcl2]⟩
def startsStepsVm (l : Fin 4) : Nat :=
  30 * 4 + (30 * 17 + (30 * 5 + 23) * TreeField.prfCalls l) + 30 * 2 +
  (30 * 10 + (TreeField.conversionSteps l + 1 + 90) + 30 * 1) + 30 * 2 + elapsedVm l (cosets l)
def startsCyclesVm (l : Fin 4) : Nat :=
  120 + (510 + (ORACLE_QUERY_RISCV_CYCLES + 173) * TreeField.prfCalls l) + 60 +
  (TreeField.conversionCycles l + 421) + 60 + elapsedVm l (cosets l)
theorem starts_run_vm {hostIm guestIm : Image} {retPC enterPC convPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    {l : Fin 4} {ro : Nat} {s : MachineState}
    (hc : PlacedVm guestIm hostIm convPC l) (addr : Keygen.Table ro) (hro_hi : VM_HI ≤ ro)
    (d : DataAt Ntt.data ro s) (hp : s.pc = Starts.pc l) (base : s.getReg .x3 = w ro)
    (tree : Fin (2 ^ 64)) (tr : s.getReg .x18 = w tree)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    VmRun E s (PairedVerify.NewRow.coefsM seed l tree) (startsStepsVm l) fun t cs c =>
      t.pc = Starts.pc l 128 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside Starts.frame s t ∧
      Matrix l cs t ∧ c.cycles ≤ startsCyclesVm l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l := by
  obtain ⟨a, sa, ap, ra, header, count, ar, am⟩ :
      ∃ a, SafeSteps guestIm s 4 4 a ∧ a.pc = Link.coefPrfEntry ∧ a.getReg .x1 = Starts.pc l 16 ∧
        a.getReg .x8 = TreeField.prfHeader l 0 ∧ a.getReg .x19 = w (TreeField.prfCalls l) ∧
        RegsPreserved [.x1, .x8, .x19] s a ∧ ∀ q, a.getMem q = s.getMem q := by
    fin_cases l
    · exact ⟨_, symRun_safe_sound Starts.launch0 hc.start s hp trivial, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_, symRun_safe_sound Starts.launch1 hc.start s hp trivial, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_, symRun_safe_sound Starts.launch2 hc.start s hp trivial, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_, symRun_safe_sound Starts.launch3 hc.start s hp trivial, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have hprf := prf_run_vm E hc.prf l tree seed a ap header
    ((ar _ (by decide)).trans tr) count ((am _).trans lo) ((am _).trans hi)
  have hphase1 := VmRun.steps_then sa hprf
  rw [← bind_pure (PairedVerify.NewRow.coefsM seed l tree)]
  refine VmRun.conseq (VmRun.bind (m₂ := 30 * 2 + (30 * 10 + (TreeField.conversionSteps l + 1 + 90) + 30 * 1) + 30 * 2 + elapsedVm l (cosets l))
    (P₂ := fun _ _ _ t cs' c =>
      t.pc = Starts.pc l 128 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside Starts.frame s t ∧
      Matrix l cs' t ∧ c.cycles ≤ 60 + (TreeField.conversionCycles l + 421) + 60 + elapsedVm l (cosets l) ∧
      c.blocks = 0 ∧ c.calls = 0) hphase1 ?_)
    (by unfold startsStepsVm; omega) ?_
  · rintro b cs c1 ⟨c1a, c1b, _, hc1ac, hc1ab, hc1acl, ⟨bp, br, ⟨as, hlen, hans, hcs⟩, bm, hcy1b, hbl1b, hcl1b⟩, _, rfl⟩ _
    have hret1 := SafeSteps.of_ret hc.ret 0 rfl b (by simpa using bp)
    rw [br _ (by decide), ra, show Starts.pc l 16 &&& ~~~1#64 = Starts.pc l 16 by fin_cases l <;> rfl] at hret1
    obtain ⟨a2, sa2, ap2, ra2, ar2, am2⟩ :
        ∃ a2, SafeSteps guestIm (b.setPC (Starts.pc l 16)) 1 1 a2 ∧ a2.pc = TreeField.sharedEntry l ∧
          a2.getReg .x1 = Starts.pc l 20 ∧ RegsPreserved [.x1] (b.setPC (Starts.pc l 16)) a2 ∧
          ∀ q, a2.getMem q = (b.setPC (Starts.pc l 16)).getMem q := by
      fin_cases l
      · exact ⟨_, symRun_safe_sound Starts.convert0 hc.call _ rfl trivial, rfl, rfl, SymState.regsPreserved rfl _ _, SymState.memEq_of_nil rfl _ _⟩
      · exact ⟨_, symRun_safe_sound Starts.convert1 hc.call _ rfl trivial, rfl, rfl, SymState.regsPreserved rfl _ _, SymState.memEq_of_nil rfl _ _⟩
      · exact ⟨_, symRun_safe_sound Starts.convert2 hc.call _ rfl trivial, rfl, rfl, SymState.regsPreserved rfl _ _, SymState.memEq_of_nil rfl _ _⟩
      · exact ⟨_, symRun_safe_sound Starts.convert3 hc.call _ rfl trivial, rfl, rfl, SymState.regsPreserved rfl _ _, SymState.memEq_of_nil rfl _ _⟩
    have hans2 : TreeField.PrfAnswers a2 0 as := fun j hj k hk => by simp only [am2]; exact hans j hj k hk
    have hconv_vm := convert_shared_vm E hret_even hc.convNat hc.convOk l hc.conv hc.fixed hc.convBridge ap2 hans2 hlen
    have hmid := VmRun.steps_then (hret1.trans sa2) hconv_vm
    have hphase2 := VmRun.bind hmid (m₂ := 30 * 2 + elapsedVm l (cosets l))
      (P₂ := fun _ _ c2 t _ c3 =>
        t.pc = Starts.pc l 128 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside Starts.frame s t ∧
        Matrix l cs t ∧ c2.cycles + c3.cycles ≤ 60 + (TreeField.conversionCycles l + 421) + 60 + elapsedVm l (cosets l) ∧
        c2.blocks = 0 ∧ c2.calls = 0 ∧ c3.blocks = 0 ∧ c3.calls = 0)
      (fun u _ c2 ⟨c2a, c2b, _, hc2ac, hc2ab, hc2acl, ⟨hu_pc, hu_reg, hu_coef, hu_fr, hcy2b, hbl2b, hcl2b⟩, _, hc2_eq⟩ _ => by
        subst hc2_eq
        have hup : u.pc = Starts.pc l 20 := by
          rw [hu_pc, ra2]; fin_cases l <;> rfl
        have hfr_sb : MemEqOutside Starts.frame s b := fun p hp =>
          (bm p (by have hcap : TreeField.prfCalls l ≤ 315 := by fin_cases l <;> decide
                    simp [Starts.frame, TreeField.rawBase] at hp ⊢; omega)).trans (am _)
        have hfr_su : MemEqOutside Starts.frame s u := fun p hp =>
          (hu_fr p (by have hcap : TreeField.coefficients l ≤ 627 := by fin_cases l <;> decide
                       simp [Starts.frame, TreeField.rawBase, TreeField.coefBase] at hp ⊢; omega)).trans
            ((am2 _).trans (hfr_sb p hp))
        have hd_u := addr.keep d (t := u) fun p hp => hfr_su p (by have := addr.above; simp [Starts.frame]; omega)
        have hx3 : u.getReg .x3 = w ro := (hu_reg .x3 (by decide)).trans ((ar2 .x3 (by decide)).trans ((br .x3 (by decide)).trans ((ar .x3 (by decide)).trans base)))
        have hx2 : u.getReg .x2 = s.getReg .x2 := (hu_reg .x2 (by decide)).trans ((ar2 .x2 (by decide)).trans ((br .x2 (by decide)).trans (ar .x2 (by decide))))
        have hreset : SafeSteps guestIm u 2 2 (Starts.resetBlock.res.st.toState u (Starts.resetBlock.res.pc.eval u + (Starts.pc l 20 - 0x1000#64))) :=
          symRun_safe_reloc Starts.resetBlock rfl hc.reset u hup trivial
        let rpc := Starts.resetBlock.res.pc.eval u + (Starts.pc l 20 - 0x1000#64)
        let v := Starts.resetBlock.res.st.toState u rpc
        have hvm := SymState.memEq_of_nil (st := Starts.resetBlock.res.st) rfl u rpc
        have hinit : Starts.State l ro (ShrincsGolfCandidate.S2795.joinAns as) 0 (s.getReg .x2) v := by
          refine ⟨by fin_cases l <;> rfl, hx2, rfl, hx3, fun i hi => (hvm _).trans (hd_u i hi), ?_, StartsAt.empty⟩
          intro i hi; rw [if_pos rfl]
          have hceq : PairedVerify.NewRow.count l = D l := by fin_cases l <;> rfl
          rw [hceq, CosetNTT.coefsOf_eq] at hu_coef
          have h := hu_coef i (by rw [List.length_ofFn]; exact hi)
          rw [Nat.zero_add, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn] at h
          exact ⟨(hvm _).trans h.1, (hvm _).trans h.2.1, (hvm _).trans h.2.2⟩
        have hcos := cosets_run_vm E hret_even hc addr hro_hi hinit (cosets l) le_rfl
        refine (VmRun.steps_then hreset hcos).conseq le_rfl ?_
        rintro t _ c3 ⟨c3a, c3b, _, hc3ac, hc3ab, hc3acl, ⟨hfr3, hst3, hcy3b, hbl3b, hcl3b⟩, _, rfl⟩ _
        have hceq : PairedVerify.NewRow.count l = D l := by fin_cases l <;> rfl
        refine ⟨hst3.pos.trans (if_pos rfl), hst3.stack,
          fun p hp => (hfr3 p hp).trans ((hvm p).trans (hfr_su p hp)),
          by rw [hcs, hceq]; exact Starts.matrix hst3.starts,
          by simp only [ExecCost.add]; omega,
          by simp only [ExecCost.add, hc2ab, hbl2b],
          by simp only [ExecCost.add, hc2acl, hcl2b],
          by simp only [ExecCost.add, hc3ab, hbl3b],
          by simp only [ExecCost.add, hc3acl, hcl3b]⟩)
    rw [pure_bind] at hphase2
    have hmap := VmRun.map (fun _ => cs) hphase2
    rw [map_pure] at hmap
    refine hmap.conseq (by omega) ?_
    rintro t _ c ⟨_, ⟨_, _, c2, c3, _, _, ⟨h1, h2, h3, h4, h5, hb2, hc2, hb3, hc3⟩, _, rfl⟩, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, by simp only [ExecCost.add, hb2, hb3], by simp only [ExecCost.add, hc2, hc3]⟩
  · rintro t cs c ⟨_, _, c1, c2, ⟨c1a, c1b, _, hc1ac, hc1ab, hc1acl, ⟨_, _, _, _, hcy1b, hbl1b, hcl1b⟩, _, rfl⟩, _,
      ⟨h1, h2, h3, h4, hcy2, hbl2, hcl2⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, by unfold startsCyclesVm; simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add, hc1ab, hbl1b, hbl2, Nat.zero_add, Nat.add_zero],
      by simp only [ExecCost.add, hc1acl, hcl1b, hcl2, Nat.zero_add, Nat.add_zero]⟩
theorem starts_lower_vm {hostIm guestIm : Image} {retPC enterPC convPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    {p : Parts} (fit : p.Fits)
    (hc : ∀ l : Fin 3, PlacedVm guestIm hostIm convPC (Loop.Winner.layer l)) :
    StartsLowerVm E p (fun l => startsStepsVm (Loop.Winner.layer l)) (fun l => startsCyclesVm (Loop.Winner.layer l)) := by
  intro l sk msg s tree inp hp base tr
  have hro_hi : VM_HI ≤ dataBase p.runtime := by rw [p.base_addr fit]; decide
  have hlo : s.getMem 16 = (skSeedOf sk).extractLsb' 0 64 :=
    (inp.2.1 2 (by decide)).trans (S2795.Machine.RodInit.seed_lo sk)
  have hhi : s.getMem 24 = (skSeedOf sk).extractLsb' 64 64 :=
    (inp.2.1 3 (by decide)).trans (S2795.Machine.RodInit.seed_hi sk)
  have hrun := starts_run_vm E hret_even (hc l) (p.layout fit).1 hro_hi
    (p.data_at fit inp.1).1 hp base tree tr (skSeedOf sk) hlo hhi
  refine hrun.conseq le_rfl ?_
  rintro t cs c ⟨hpos, hsp, hfr, hmat, hcy, hbl, hcl⟩ _
  exact ⟨hpos, hsp, hfr, Release.inputs fit inp (fun q hq => hfr q (by simp [Starts.frame]; omega)), hmat, hcy, hbl, hcl⟩
theorem top_scatter_vm {hostIm guestIm : Image} {retPC enterPC convPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    {ro : Nat} {s : MachineState}
    (hc : PlacedVm guestIm hostIm convPC 3) (hexit : CallNativeAt guestIm (Starts.pc 3 128) 0x30c0#64)
    (addr : Keygen.Table ro) (hro_hi : VM_HI ≤ ro)
    (d : DataAt Ntt.data ro s) (tables : Survive.RodataAt s)
    (book : DataAt (Sr.Packed.Setup.book 3) (Sr.UO.Retry.Lower.addr 3) s)
    (hp : s.pc = Starts.pc 3) (base : s.getReg .x3 = w ro) (tr : s.getReg .x18 = 0)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    ∀ h : MachineState, E.Match h s →
    SimRun hostIm h (PairedVerify.NewRow.coefsM seed 3 0) (startsStepsVm 3 + 52) fun a cs c =>
      a.pc = 0x30c0#64 ∧ a.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside (SFit.treeFrame 3 false ++ [(VM_LO, VM_HI)]) s a ∧
      Fold91.Trace.TopLoop.Starts cs a ∧
      Survive.RodataAt a ∧ DataAt (Sr.Packed.Setup.book 3) (Sr.UO.Retry.Lower.addr 3) a ∧
      E.Saved a ∧
      c.cycles ≤ startsCyclesVm 3 + 52 ∧ c.blocks ≤ TreeField.prfCalls 3 := by
  intro h hm
  have hrun := starts_run_vm E hret_even hc addr hro_hi d hp base 0 tr seed lo hi h hm
  refine SimRun.then_steps_var (M := 52) hrun ?_
  rintro h1 cs c ⟨g1, hm1, hpos, hsp, hfr, hmat, hcy, hbl, _⟩ _
  have hcall : CallNativeAt guestIm g1.pc 0x30c0#64 := hpos ▸ hexit
  obtain ⟨a, k, hk, hst, ha_pc, _, ha_regs, ha_mem, ha_saved⟩ := E.exit hcall hm1
  refine ⟨k, k, a, hk, hst, ha_pc, (ha_regs .x2 (by decide) (by decide)).trans hsp, ?_, ?_, ?_, ?_, ha_saved,
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  · intro p out
    have hsaf : SafeWord p := out (VM_LO, VM_HI) (by simp)
    have h1 := out (0x1000, 0x1060) (by simp [SFit.treeFrame])
    have h2 := out (0x40000, 0x100000) (by simp [SFit.treeFrame])
    refine (ha_mem p hsaf).trans (hfr p ?_)
    intro r hr; simp only [Starts.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only at h1 h2 ⊢ <;> omega
  · intro i hi c' hc'
    have cell := hmat i hi c' hc'
    have hlt : Fold91.Trace.TopLoop.src i + 24 * c' + 24 ≤ VM_LO := by
      change 0x50000 + 528 * i + 24 * c' + 24 ≤ VM_LO
      have : htN 3 = 412 := rfl; have : htL 3 = 22 := rfl; unfold VM_LO; omega
    have hsafe3 : ∀ off, off ≤ 16 → SafeWord (w (Fold91.Trace.TopLoop.src i + 24 * c') + w off) := fun off hoff =>
      Or.inl (by rw [w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold VM_LO at hlt; omega)]; omega)
    have hsrc : Fold91.Trace.TopLoop.src i = TreeT.leafSrc 3 i := by
      change 0x50000 + 528 * i = 0x50000 + 24 * (i * 22); omega
    rw [hsrc] at hsafe3 ⊢
    exact ⟨(ha_mem _ (by simpa [w, Fold91.Trace.W] using hsafe3 0 (by decide))).trans cell.1,
           (ha_mem _ (by simpa [w, Fold91.Trace.W] using hsafe3 8 (by decide))).trans cell.2.1,
           (ha_mem _ (by simpa [w, Fold91.Trace.W] using hsafe3 16 (by decide))).trans cell.2.2⟩
  · intro i hi; rw [verifyData_length] at hi
    have hge : VM_HI ≤ (BitVec.ofNat 64 (RO_FOLD_ODD + 8 * i)).toNat := by
      rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]; unfold RO_FOLD_ODD VM_HI; omega
    refine (ha_mem _ (Or.inr hge)).trans ((hfr _ ?_).trans (tables i (by rwa [verifyData_length])))
    simp only [Starts.frame, RO_FOLD_ODD, bv_ofNat_toNat_of_lt (by omega : 0xff3c90 + 8 * i < 2 ^ 64)]
    simp; omega
  · intro i hi
    change 8 * i < 864 at hi
    have hge : VM_HI ≤ (BitVec.ofNat 64 (Sr.UO.Retry.Lower.addr 3 + 8 * i)).toNat := by
      rw [show Sr.UO.Retry.Lower.addr 3 = 0xff3250 from rfl, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega
    refine (ha_mem _ (Or.inr hge)).trans ((hfr _ ?_).trans (book i hi))
    rw [show Sr.UO.Retry.Lower.addr 3 = 0xff3250 from rfl, bv_ofNat_toNat_of_lt (by omega)]
    simp [Starts.frame]; omega
end StartsVm
end ShrincsGolfCandidate.S2769.Machine.SignVmTree
