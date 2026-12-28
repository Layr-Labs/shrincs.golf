import ShrincsGolfCandidate.Match.Machine.FtsSignAll
import ShrincsGolfCandidate.Match.Machine.SignVmSafe
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.SignVmFts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.Mid
open ShrincsGolfCandidate.S2769.Machine.Mid.Sign
open ShrincsGolfCandidate.S2769.Machine.FtsSignP
  (getMem_frame node_frame frame_of_eq frame_sub cost_add cost_steps cost_mono
   gSlot eEnd eEnd_eq eEnd_le eEnd_succ uLog_mem nCap nOwners_cap)
open ShrincsGolfCandidate.S2769.PairedVerify (Item signRounds)
private abbrev DigMem := ShrincsGolfCandidate.S2769.Machine.Mid.DigMem
private abbrev OwnerDigs := ShrincsGolfCandidate.S2769.Machine.Mid.OwnerDigs
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
section HashMergeVm
private def vhmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 18
shrincs_block vhmmSym := symRun {} vhmmBlk 0x1000#64 24
private theorem vhmmPres : regFilePreserved hashMergeMClob vhmmSym.res.st.regs = true := rfl
theorem hashMergeM_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (eng : VmEngine hostIm guestIm retPC enterPC) {base : Word}
    (hcode : CodeAt guestIm base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (kind layer word1 idx1 idx2 : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l)
    (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r)
    (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]
    VmRun eng s (hQuery q) (30 * 18 + 23 + 30)
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 593 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES + 593 ∧
        c.blocks = 1 ∧ c.calls = 1) := by
  intro q
  have hsub : CodeAt guestIm base vhmmBlk := by simpa [vhmmBlk] using CodeAt.sub hcode 0 18 (by decide)
  have hst1 := symRun_safe_reloc vhmmSym rfl hsub s hpc (by simp [obligsSafe, vhmmSym.res, obligAllSafe])
  set u := vhmmSym.res.st.toState s (vhmmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu, SymState.toState_pc, vhmmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved vhmmPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [vhmmSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hf_ec : fetch guestIm u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 18 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, vhmmSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, vhmmSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, vhmmSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, vhmmSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash u := by unfold SafeHash; rw [hu10, hu11, hu12]; decide
  have hq : hashInput u = q := by
    unfold q wireCircuit
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        hu, SymState.toState_getMem, vhmmSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, ha0, ha4, ha7]
      exact packHdr0_or_pair_hi kind layer idx1 idx2 l r
    · simp [hu, SymState.toState_getMem, vhmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1]
    · simp [hu, SymState.toState_getMem, vhmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha2, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, vhmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha3, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, vhmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha5, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, vhmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, vhmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, vhmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
  have hqb : q.blocks = 1 := by simp [q, wireCircuit, mkQuery_blocks]
  have hvst : vhmmSym.res.steps = 18 := rfl
  have hvcy : vhmmSym.res.cycles = 18 := rfl
  have hpre := VmRun.steps_then hst1 (VmRun.of_hash (E := eng) hf_ec hu5 hv hsafe hq)
  refine VmRun.then_steps_var (M := 1) hpre ?_
  rintro t ans c ⟨c0, c1, h0s, h0c, h0b, h0cl, ⟨rfl, h1s, h1c, h1b, h1cl⟩, _, rfl⟩ _
  have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 19) := by
    rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
  refine ⟨1, 1, _, le_rfl, SafeSteps.of_ret hcode 19 (by decide) (writeHash u ans) hpc2, fun c2 h2s h2c h2b h2cl => ?_⟩
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp only [ExecCost.add, hvst] at h0s ⊢; omega
  · simp only [ExecCost.add, hvcy, hqb, Nat.mul_one] at h0c h1c ⊢; omega
  · simp only [ExecCost.add, h0b, h1b, h2b, hqb]
  · simp only [ExecCost.add, h0cl, h1cl, h2cl]
end HashMergeVm
section ControllerVm
def controllerVm (ownerPC : Word) : List (BitVec 32) :=
  controller.take 77 ++ [callNativeWord ownerPC] ++ controller.drop 78
theorem controllerVm_length (ownerPC : Word) : (controllerVm ownerPC).length = 86 := by
  simp [controllerVm, controller_length]
abbrev AtVm (im : Image) (ownerPC : Word) : Prop :=
  CodeAt im 0x54bc (controllerVm ownerPC)
theorem AtVm.sub_lo {im : Image} {ownerPC : Word} (h : AtVm im ownerPC) (i n : Nat) (hn : i + n ≤ 77) :
    CodeAt im (pc i) (cut i n) := by
  have hsub := CodeAt.sub h i n (by rw [controllerVm_length]; omega)
  have heq : ((controllerVm ownerPC).drop i).take n = cut i n := by
    unfold controllerVm cut
    rw [List.append_assoc, List.drop_append, List.take_append_of_le_length (by simp [controller_length]; omega),
      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rwa [heq] at hsub
theorem AtVm.sub_hi {im : Image} {ownerPC : Word} (h : AtVm im ownerPC) (i n : Nat) (hlo : 78 ≤ i) (hn : i + n ≤ 86) :
    CodeAt im (pc i) (cut i n) := by
  have hsub := CodeAt.sub h i n (by rw [controllerVm_length]; omega)
  have heq : ((controllerVm ownerPC).drop i).take n = cut i n := by
    unfold controllerVm cut
    have hlen : (controller.take 77 ++ [callNativeWord ownerPC]).length = 78 := by simp [controller_length]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlen]; omega), List.nil_append, hlen, List.drop_drop,
      show 78 + (i - 78) = i by omega]
  rwa [heq] at hsub
theorem AtVm.call_at {im : Image} {ownerPC : Word} (h : AtVm im ownerPC)
    (hpos : 0 < ownerPC.toNat) (hlt : ownerPC.toNat < 0x8000) (hal : ownerPC.toNat % 4 = 0) :
    CallNativeAt im (pc 77) ownerPC := by
  refine ⟨?_, hpos, hlt, hal⟩
  have hsub := CodeAt.sub h 77 1 (by rw [controllerVm_length]; decide)
  have heq : ((controllerVm ownerPC).drop 77).take 1 = [callNativeWord ownerPC] := by
    unfold controllerVm
    have hlen : (controller.take 77).length = 77 := by simp [controller_length]
    rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      hlen, Nat.sub_self, List.drop_zero]
    rfl
  rwa [heq] at hsub
private def vbO2 : List (BitVec 32) := cut 74 3
private def vbO3 : List (BitVec 32) := cut 75 2
shrincs_block vmBO2 := symRun {} vbO2 (pc 74) 3
shrincs_block vmBO3 := symRun {} vbO3 (pc 75) 2
theorem start_run_safe {im : Image} {ownerPC : Word} (hc : AtVm im ownerPC) {s : MachineState} (hp : s.pc = 0x54bc) :
    ∃ t, SafeSteps im s 4 4 t ∧ t.pc = pc 4 ∧ t.getReg .x2 = 0xfa0000 ∧
      t.getReg .x8 = 0xa0000 ∧ t.getReg .x9 = 0xa8000 ∧ t.getReg .x22 = 14 ∧ t.mem = s.mem :=
  ⟨_, symRun_safe_sound initial (hc.sub_lo 0 4 (by decide)) s hp trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem read_run_safe {im : Image} {ownerPC : Word} (hc : AtVm im ownerPC) {s : MachineState} {gd : Item} {r : Nat}
    (hp : s.pc = pc 4) (hr : r < 15) (h22 : s.getReg .x22 = W r) (dg : DigMem s gd) :
    ∃ t, SafeSteps im s 15 15 t ∧ t.pc = (if 1 < r then pc 43 else pc 19) ∧
      t.getReg .x18 = W (gd.owner r) ∧ t.getReg .x19 = W (gd.ch.leaf r) ∧
      t.getReg .x24 = W (Mid.index gd r) ∧ t.getReg .x20 = 0 ∧
      t.getReg .x21 = 512 ∧ t.getReg .x23 = 6 ∧ t.getReg .x25 = W (Survive.RO_F_ROUNDS + 8 * r) ∧
      t.getReg .x27 = 0 ∧ RegsPreserved [.x5,.x6,.x18,.x19,.x20,.x21,.x23,.x24,.x25,.x27] s t ∧
      t.mem = s.mem := by
  have shift : s.getReg .x22 <<< 3 = W (8 * r) := by
    rw [h22, bv_shl_ofNat_eq r 3 (by decide) (by omega), Nat.mul_comm]; rfl
  have valid (k : Nat) (hk : k ≤ 5376) (ha : k % 8 = 0) :
      safeAccessValid (W (8 * r) + W k) 8 = true := by
    rw [bv_ofNat_add]
    exact safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))
  refine ⟨_, symRun_safe_sound readRound (hc.sub_lo 4 15 (by decide)) s hp ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, rfl,
    SymState.regsPreserved rfl s _, rfl⟩
  all_goals simp only [obligsSafe, readRound.res, Result.toState_getReg, Result.toState_pc,
    obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, shift]
  · exact ⟨valid 5376 (by decide) (by decide), valid 5248 (by decide) (by decide), valid 5120 (by decide) (by decide)⟩
  · simp only [h22, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega : r < 2^64), decide_eq_true_eq]; rfl
  · rw [BitVec.add_comm]; exact dg.owners r hr
  · rw [BitVec.add_comm]; exact dg.leaves r hr
  · rw [BitVec.add_comm]; exact dg.words ⟨r, hr⟩
  · rw [BitVec.add_comm]; exact bv_ofNat_add Survive.RO_F_ROUNDS (8 * r)
theorem roundPre_safe {im : Image} {ownerPC : Word} (hc : AtVm im ownerPC) {s : MachineState} {gd : Item}
    {r src dst : Nat} (hp : s.pc = pc 4) (hr : r < 15) (dg : DigMem s gd)
    (sp : s.getReg .x2 = 0xfa0000) (a : s.getReg .x8 = W src) (b : s.getReg .x9 = W dst)
    (h22 : s.getReg .x22 = W r) :
    ∃ t k, k ≤ 28 ∧ SafeSteps im s k k t ∧ t.pc = 0x5614 ∧ t.getReg .x1 = pc 51 ∧
      t.getReg .x20 = 0 ∧ Args t gd r src (roundDst r dst) ∧ t.mem = s.mem := by
  obtain ⟨v, run, pos, own, leaf, rank, zero, num, shift, cap, limit, regs, mem⟩ := read_run_safe hc hp hr h22 dg
  have v2 := (regs _ (by decide)).trans sp
  have v8 := (regs _ (by decide)).trans a
  have v9 := (regs _ (by decide)).trans b
  have vr := (regs _ (by decide)).trans h22
  have finish : ∀ u k, k ≤ 27 → SafeSteps im s k k u → u.pc = pc 50 →
      u.getReg .x20 = 0 → Args u gd r src (roundDst r dst) → u.mem = s.mem →
      ∃ t k, k ≤ 28 ∧ SafeSteps im s k k t ∧ t.pc = 0x5614 ∧ t.getReg .x1 = pc 51 ∧
        t.getReg .x20 = 0 ∧ Args t gd r src (roundDst r dst) ∧ t.mem = s.mem :=
    fun u k hk st pp z env m => ⟨_, k + 1, by omega, st.trans (symRun_safe_sound prepare
      (hc.sub_lo 50 1 (by decide)) u pp trivial), rfl, rfl, z, env.keep (SymState.regsPreserved rfl u _), m⟩
  by_cases late : 1 < r
  · rw [if_pos late] at pos
    have test := symRun_safe_sound later (hc.sub_lo 43 2 (by decide)) v pos trivial
    let u := later.res.toState v
    have pu : u.pc = if r = 14 then pc 45 else pc 48 := by
      change (if (14#64 != v.getReg .x22) then pc 48 else pc 45) = _
      rw [vr]
      have hne : (14#64 != W r) = !(decide (r = 14)) := by
        by_cases h14 : r = 14
        · subst h14; rfl
        · simp only [h14, decide_false, Bool.not_false, bne_iff_ne, ne_eq, W]
          intro eq; have := congrArg BitVec.toNat eq
          rw [show (14#64 : Word).toNat = 14 from rfl, bv_ofNat_toNat_of_lt (by omega)] at this
          exact h14 this.symm
      rw [hne]; by_cases h14 : r = 14 <;> simp [h14]
    have hn : nOwners gd.pos.U r = 512 := by simp [nOwners, show r ≠ 0 by omega, show r ≠ 1 by omega]
    have cp : Survive.roundCap gd.pos.U 96 r = Survive.RO_F_ROUNDS + 8 * r := if_neg (by omega)
    have cut0 : splitAtOwner gd.pos.U r = 0 := if_neg (by omega)
    have sh : ownerShift r = 6 := if_neg (by omega)
    have dd : roundDst r dst = dst := if_neg (by omega)
    by_cases h : r = 14
    · rw [if_pos h] at pu
      refine finish _ _ (by decide) ((run.trans test).trans
        (symRun_safe_sound last (hc.sub_lo 45 3 (by decide)) u pu trivial)) rfl zero
        ⟨v2, v8, by rw [dd]; exact v9, own, leaf, by rw [hn]; exact num, vr, by rw [sh]; exact shift,
          rank, by rw [cp]; exact cap, ?_, by rw [cut0]; exact limit⟩ mem
      rw [h]; rfl
    · rw [if_neg h] at pu
      refine finish _ _ (by decide) ((run.trans test).trans
        (symRun_safe_sound mid (hc.sub_lo 48 2 (by decide)) u pu trivial)) rfl zero
        ⟨v2, v8, by rw [dd]; exact v9, own, leaf, by rw [hn]; exact num, vr, by rw [sh]; exact shift,
          rank, by rw [cp]; exact cap, ?_, by rw [cut0]; exact limit⟩ mem
      simp only [ptr, if_neg (show r ≠ 0 by omega), if_neg (show r ≠ 1 by omega), if_neg h]; rfl
  rw [if_neg late] at pos
  have test := symRun_safe_sound readU (hc.sub_lo 19 3 (by decide)) v pos (by simp [obligsSafe, readU.res, obligAllSafe])
  let u := readU.res.toState v
  have log : u.getReg .x5 = W gd.pos.uLog := (congrFun mem _).trans dg.uLog
  have pu : u.pc = if r = 0 then pc 22 else pc 29 := by
    change (if (v.getReg .x22 != 0#64) then pc 29 else pc 22) = _
    rw [vr]; rcases (show r = 0 ∨ r = 1 by omega) with e | e <;> rw [e] <;> rfl
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · rw [if_pos rfl] at pu
    refine finish _ _ (by decide) ((run.trans test).trans
      (symRun_safe_sound first (hc.sub_lo 22 7 (by decide)) u pu trivial)) rfl zero
      ⟨v2, v8, rfl, own, leaf, ?_, vr, rfl, rank, cap, rfl, limit⟩ mem
    change 1#64 <<< ((u.getReg .x5).toNat % 64) = W gd.pos.U
    rw [log, HTPos.U]; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> rfl
  rw [if_neg (by decide)] at pu
  have test' := symRun_safe_sound narrow (hc.sub_lo 29 2 (by decide)) u pu trivial
  let y := narrow.res.toState u
  have py : y.pc = if gd.pos.uLog = 4 then pc 31 else pc 38 := by
    change (if (u.getReg .x5 != 4#64) then pc 38 else pc 31) = _
    rw [log]; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> rfl
  by_cases h : gd.pos.uLog = 4
  · rw [if_pos h] at py
    refine finish _ _ (by decide) (((run.trans test).trans test').trans
      (symRun_safe_sound raw (hc.sub_lo 31 7 (by decide)) y py trivial)) rfl zero
      ⟨v2, v8, v9, own, leaf, ?_, vr, shift, rank, ?_, ?_, ?_⟩ mem
    all_goals rw [HTPos.U, h]; rfl
  · rw [if_neg h] at py
    refine finish _ _ (by decide) (((run.trans test).trans test').trans
      (symRun_safe_sound wide (hc.sub_lo 38 5 (by decide)) y py trivial)) rfl zero
      ⟨v2, v8, v9, own, leaf, ?_, vr, shift, rank, ?_, ?_, ?_⟩ mem
    all_goals rw [HTPos.U]; rcases uLog_mem gd.pos with e | e | e <;> first | contradiction | (rw [e]; first | exact num | exact limit | rfl)
theorem dispatch_safe {im : Image} {ownerPC : Word} (hc : AtVm im ownerPC) {s : MachineState} {gd : Item}
    {r src dst i : Nat} (hp : s.pc = pc 51) (a : Args s gd r src dst)
    (ow : s.getReg .x20 = W i) (hi : i < nOwners gd.pos.U r) :
    ∃ t k, k ≤ 7 ∧ SafeSteps im s k k t ∧ t.pc = pc 58 ∧
      t.getReg .x5 = W (Mid.ptr gd.pos.U i r) ∧ t.getReg .x15 = W (Survive.roundCap gd.pos.U i r) ∧
      RegsPreserved callerClob s t ∧ t.mem = s.mem := by
  let u := testOwner.res.toState s
  have st := symRun_safe_sound testOwner (hc.sub_lo 51 3 (by decide)) s hp trivial
  have reg : RegsPreserved callerClob s u := SymState.regsPreserved rfl s _
  have bound : i < 512 := lt_of_lt_of_le hi ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split <;> decide))
  have small : splitAtOwner gd.pos.U r < 2^64 := by unfold splitAtOwner; split <;> decide
  have pu : u.pc = if i < splitAtOwner gd.pos.U r then pc 54 else pc 58 := by
    change (if !(s.getReg .x20).ult (s.getReg .x27) then pc 58 else pc 54) = _
    rw [ow, a.h27, Dig.bv_ult_nat (by omega) small]
    by_cases h : i < splitAtOwner gd.pos.U r <;> simp [h]
  obtain ⟨b, c⟩ := rank_choice hi
  split_ifs at pu b c
  · exact ⟨_, 7, le_rfl, st.trans (symRun_safe_sound synthetic (hc.sub_lo 54 4 (by decide)) u pu trivial),
      rfl, congrArg W b, congrArg W c, reg.trans (SymState.regsPreserved (clob := callerClob) rfl u _) (by decide) (by decide), rfl⟩
  · exact ⟨_, 3, by decide, st, pu, a.h26.trans (congrArg W b), a.h25.trans (congrArg W c), reg, rfl⟩
theorem load_run_safe {im : Image} {ownerPC : Word} (hc : AtVm im ownerPC) {s : MachineState} {gd : Item}
    {r i : Nat} (hp : s.pc = pc 58) (hr : r < 15) (ro : BookMem s)
    (base : s.getReg .x5 = W (Mid.ptr gd.pos.U i r)) (rank : s.getReg .x24 = W (Mid.index gd r)) :
    ∃ t, SafeSteps im s 6 6 t ∧ t.pc = pc 64 ∧ RegsPreserved [.x5,.x6,.x7,.x28,.x29] s t ∧
      t.mem = s.mem ∧ t.getReg .x6 = W ((Mid.ownerDigits gd r i).getD 0 0) ∧
      t.getReg .x7 = W ((Mid.ownerDigits gd r i).getD 1 0) ∧
      t.getReg .x28 = W ((Mid.ownerDigits gd r i).getD 2 0) ∧
      t.getReg .x29 = W ((Mid.ownerDigits gd r i).getD 3 0) := by
  let k := Mid.index gd r
  have bound : k < Mid.width r := Mid.index_lt gd r
  have lim : k < 512 := lt_of_lt_of_le bound (Mid.width_le _)
  have addr : s.getReg .x5 + (s.getReg .x24 <<< 2) = W (Mid.ptr gd.pos.U i r + 4 * k) := by
    rw [base, rank, bv_shl_ofNat_eq k 2 (by decide) (by omega), bv_ofNat_add, Nat.mul_comm k]; rfl
  have val (j : Nat) (hj : j < 4) :
      (s.getByte (W (Mid.ptr gd.pos.U i r + 4 * k) + W j)).zeroExtend 64 =
        W ((Mid.ownerDigits gd r i).getD j 0) := by
    rw [bv_ofNat_add, Nat.add_assoc, ← Mid.index_owner]
    exact ro.load gd.pos.U i r k j hr bound hj
  have ok (j : Nat) (hj : j < 4) :
      safeAccessValid (W (Mid.ptr gd.pos.U i r + 4 * k) + W j) 1 = true := by
    have hpb := Mid.ptr_bounds gd.pos.U i r
    have hlo : VM_HI ≤ Mid.ptr gd.pos.U i r := by
      unfold Mid.ptr; split_ifs <;> decide
    have room := hpb.2
    unfold MEMORY_BYTES at room
    rw [bv_ofNat_add]
    exact safeAccessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by omega) (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  let u := loadRank.res.toState s
  have st := symRun_safe_sound loadRank (hc.sub_lo 58 2 (by decide)) s hp trivial
  have u5 : u.getReg .x5 = W (Mid.ptr gd.pos.U i r + 4 * k) := addr
  let digit (j : Nat) := W ((Mid.ownerDigits gd r i).getD j 0)
  have read (j : Nat) (hj : j < 4) (v : MachineState) (rd : Reg)
      (hf : fetch im v = some (.base (.LBU rd .x5 (BitVec.ofNat 12 j))))
      (ptr : v.getReg .x5 = u.getReg .x5) (m : v.mem = s.mem) :
      SafeSteps im v 1 1 ((v.setReg rd (digit j)).setPC (v.pc + 4)) := by
    have e : signExtend12 (BitVec.ofNat 12 j) = W j := by interval_cases j <;> rfl
    have h := SafeSteps.of_lbu hf (by rw [ptr, u5, e]; exact ok j hj)
    have b : ∀ a, v.getByte a = s.getByte a := by intro q; simp only [MachineState.getByte, MachineState.getMem, m]
    rw [ptr, u5, e, b, val j hj] at h; exact h
  have hc4 := hc.sub_lo 60 4 (by decide)
  let x := (u.setReg .x6 (digit 0)).setPC (u.pc + 4)
  let y := (x.setReg .x7 (digit 1)).setPC (x.pc + 4)
  let z := (y.setReg .x28 (digit 2)).setPC (y.pc + 4)
  have r0 := read 0 (by decide) u .x6 ((CodeAt.fetch_at hc4 0 _ rfl u rfl).trans rfl) rfl rfl
  have r1 := read 1 (by decide) x .x7 ((CodeAt.fetch_at hc4 1 _ rfl x rfl).trans rfl) rfl rfl
  have r2 := read 2 (by decide) y .x28 ((CodeAt.fetch_at hc4 2 _ rfl y rfl).trans rfl) rfl rfl
  have r3 := read 3 (by decide) z .x29 ((CodeAt.fetch_at hc4 3 _ rfl z rfl).trans rfl) rfl rfl
  refine ⟨_, (((st.trans r0).trans r1).trans r2).trans r3, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro reg hr'; cases reg <;> first | rfl | exact absurd (by decide) hr'
theorem save_run_safe {im : Image} {ownerPC : Word} (hc : AtVm im ownerPC) {s : MachineState} {gd : Item}
    {r i : Nat} (hp : s.pc = pc 64) (hr : r < 15)
    (a : s.getReg .x6 = W ((Mid.ownerDigits gd r i).getD 0 0))
    (b : s.getReg .x7 = W ((Mid.ownerDigits gd r i).getD 1 0))
    (c : s.getReg .x28 = W ((Mid.ownerDigits gd r i).getD 2 0))
    (d : s.getReg .x29 = W ((Mid.ownerDigits gd r i).getD 3 0)) :
    ∃ t, SafeSteps im s 5 5 t ∧ t.pc = pc 69 ∧ RegsPreserved [.x5] s t ∧
      MemEqOutside [(0x1240, 0x1260)] s t ∧ OwnerDigs t gd r i := by
  refine ⟨_, symRun_safe_sound saveRank (hc.sub_lo 64 5 (by decide)) s hp
    (by simp [obligsSafe, saveRank.res, obligAllSafe]), rfl, SymState.regsPreserved rfl s _, ?_, ?_⟩
  · intro j hj
    have h : j.toNat < 0x1240 ∨ 0x1260 ≤ j.toNat := hj _ List.mem_cons_self
    change (if j = 4696 then s.getReg .x29 else if j = 4688 then s.getReg .x28 else
      if j = 4680 then s.getReg .x7 else if j = 4672 then s.getReg .x6 else s.getMem j) = _
    have ne (k : Word) (hk : 4672 ≤ k.toNat ∧ k.toNat < 4704) : j ≠ k := by rintro rfl; omega
    rw [if_neg (ne 4696 (by decide)), if_neg (ne 4688 (by decide)),
      if_neg (ne 4680 (by decide)), if_neg (ne 4672 (by decide))]
  · intro j hj
    have len : (CodeW.capsAt gd.pos.U i r).length ≤ 4 := by unfold CodeW.capsAt CodeW.caps; split_ifs <;> decide
    have : j < 4 := lt_of_lt_of_le hj ((PairedVerify.atOwner_spec gd.pos.U i gd.c hr).1.le.trans len)
    interval_cases j; exacts [a, b, c, d]
theorem lookup_safe {im : Image} {ownerPC : Word} (hc : AtVm im ownerPC) {s : MachineState} {gd : Item}
    {r src dst i : Nat} (hp : s.pc = pc 51) (a : Args s gd r src dst)
    (ow : s.getReg .x20 = W i) (hi : i < nOwners gd.pos.U r) (hr : r < 15) (ro : BookMem s) :
    ∃ t k, k ≤ 18 ∧ SafeSteps im s k k t ∧ t.pc = pc 69 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(0x1240, 0x1260)] s t ∧
      OwnerDigs t gd r i ∧ t.getReg .x15 = W (Survive.roundCap gd.pos.U i r) := by
  obtain ⟨u, n, hn, st, pu, base, cap, ru, mu⟩ := dispatch_safe hc hp a ow hi
  obtain ⟨v, ld, pv, rv, mv, d0, d1, d2, d3⟩ := load_run_safe hc pu hr
    ⟨fun j hj => (congrFun mu _).trans (ro.edge j hj), fun j hj => (congrFun mu _).trans (ro.mid j hj)⟩
    base ((ru _ (by decide)).trans a.h24)
  obtain ⟨t, wr, pt, rt, mt, out⟩ := save_run_safe hc pv hr d0 d1 d2 d3
  exact ⟨t, n + 6 + 5, by omega, (st.trans ld).trans wr, pt,
    (ru.trans rv (c := callerClob) (by decide) (by decide)).trans rt (by decide) (by decide),
    fun j hj => (mt j hj).trans (congrFun (mv.trans mu) _), out,
    (rt _ (by decide)).trans ((rv _ (by decide)).trans cap)⟩
theorem callOw_safe {im : Image} {ownerPC : Word} (hc : AtVm im ownerPC)
    {s : MachineState} {seed : List Node} {gd : Item} {r src dst i : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)}
    (h : OwEnv s seed gd r src dst tops mg) (hr : r < 15) (hpc : s.pc = pc 69)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 i) (_hi : i < 512) :
    ∃ t k, k ≤ 8 ∧ SafeSteps im s k k t ∧ t.pc = pc 77 ∧
      t.getReg .x10 = BitVec.ofNat 64 r ∧ t.getReg .x11 = BitVec.ofNat 64 i ∧
      t.getReg .x12 = BitVec.ofNat 64 src ∧
      t.getReg .x13 = (if decide (i = gd.owner r) then BitVec.ofNat 64 (gd.ch.leaf r) else -1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (ownerBase dst r i) ∧ t.getReg .x15 = s.getReg .x15 ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hw : gd.owner r < 512 := lt_of_lt_of_le (owner_lt gd hr) ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide))
  have s1 := symRun_safe_sound bO1 (hc.sub_lo 69 5 (by decide)) s hpc trivial
  have r1 : RegsPreserved [.x10,.x11,.x12,.x13] s (bO1.res.toState s) := SymState.regsPreserved rfl s _
  have p1 : (bO1.res.toState s).pc = if i = gd.owner r then pc 74 else pc 75 := by
    change (if s.getReg .x20 != s.getReg .x18 then pc 75 else pc 74) = _
    rw [h20, h.args.h18]
    by_cases c : i = gd.owner r
    · rw [if_pos c, c, if_neg (by simp)]
    · rw [if_neg c, if_pos]
      rw [bne_iff_ne]; intro e
      have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact c this
  have a1 : (bO1.res.toState s).getReg .x10 = BitVec.ofNat 64 r ∧ (bO1.res.toState s).getReg .x11 = BitVec.ofNat 64 i ∧
    (bO1.res.toState s).getReg .x12 = BitVec.ofNat 64 src ∧ (bO1.res.toState s).getReg .x13 = -1 := ⟨h.args.h22, h20, h.args.h8, rfl⟩
  have m1 : ∀ a, (bO1.res.toState s).getMem a = s.getMem a := fun _ => rfl
  generalize bO1.res.toState s = t at *
  obtain ⟨a10, a11, a12, a13⟩ := a1
  have hd := dst_arith r i dst
  have q9 := (r1 .x9 (by decide)).trans h.args.h9
  have q20 := (r1 .x20 (by decide)).trans h20
  have q23 := (r1 .x23 (by decide)).trans h.args.h23
  have q19 := (r1 .x19 (by decide)).trans h.args.h19
  unfold W at q9 q23
  by_cases c : i = gd.owner r
  · rw [if_pos c] at p1
    refine ⟨_, 8, le_rfl, s1.trans (symRun_safe_sound vmBO2 (hc.sub_lo 74 3 (by decide)) t p1 trivial),
      rfl, a10, a11, a12, ?_, ?_, r1 .x15 (by decide),
      r1.trans (SymState.regsPreserved (clob := callerClob) rfl t _) (by decide) (by decide), m1⟩
    · rw [if_pos (decide_eq_true c)]; exact q19
    · rw [← hd, ← q9, ← q20, ← q23]; rfl
  · rw [if_neg c] at p1
    refine ⟨_, 7, by decide, s1.trans (symRun_safe_sound vmBO3 (hc.sub_lo 75 2 (by decide)) t p1 trivial),
      rfl, a10, a11, a12, ?_, ?_, r1 .x15 (by decide),
      r1.trans (SymState.regsPreserved (clob := callerClob) rfl t _) (by decide) (by decide), m1⟩
    · rw [if_neg (by simpa using c)]; exact a13
    · rw [← hd, ← q9, ← q20, ← q23]; rfl
def OwnerNative (hostIm : Image) (retPC ownerPC : Word) : Prop :=
  ∀ {h : MachineState} {seed : List Node} {gd : Item} {r src dst i : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)},
    OwEnv h seed gd r src dst tops mg → r < 15 → i < nOwners gd.pos.U r → buffers r src dst →
    h.pc = ownerPC → h.getReg .x1 = retPC →
    h.getReg .x10 = W r → h.getReg .x11 = W i → h.getReg .x12 = W src →
    h.getReg .x13 = (if decide (i = gd.owner r) then W (gd.ch.leaf r) else -1) →
    h.getReg .x14 = W (ownerBase dst r i) → h.getReg .x15 = W (Survive.roundCap gd.pos.U i r) →
    OwnerDigs h gd r i →
    SimRun hostIm h (buildOwner seed gd r tops mg i) 11000 (fun h' o c =>
      h'.pc = retPC ∧ RegsPreserved callerClob h h' ∧
      MemEqOutside (owR (decide (i = gd.owner r)) r (ownerBase dst r i)
        (ownerBase dst r (i + 1)) (h.getReg .x2).toNat) h h' ∧
      OwnOut h' gd r dst i o ∧ OwnerDigs h' gd r i ∧ Cost c 11000 (ownB r))
def RowRunVm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (rowKVm : Nat → Nat) : Prop :=
  ∀ {s : MachineState} {seed : BitVec 128} {gd : Item} {r src dst : Nat} {tops : List (Node × Node)},
    r < 15 → buffers r src dst → s.pc = 0x5614 → s.getReg .x1 = pc 51 →
    s.getReg .x20 = 0 → Args s gd r src dst → BookMem s → DigMem s gd →
    SkSeedInMem s seed → (r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops) →
    VmRun E s (prepareM seed gd r tops) (rowKVm r) (fun u p c =>
      u.pc = pc 51 ∧ u.getReg .x20 = 0 ∧ OwEnv u p.1 gd r src dst tops p.2 ∧
      MemEqOutside [(0x1000,0x1060),(0xb0000,0xf0000),(0x40000,0x60000),stk s 144] s u ∧
      Cost c (rowKVm r) (rowB r))
private theorem owR_disj_vm {a : Bool} {r lo hi : Nat} (hr : r < 15) (hhi : hi ≤ 0xf0000) :
    ∀ rng ∈ owR a r lo hi 0xfa0000, rng.2 ≤ VM_LO ∨ VM_HI ≤ rng.1 := by
  have := off_le r hr; have := gSlot_le r; have := wL_le a r; have := wG_le a r
  have hes : edgeStart r ≤ 46 := by unfold edgeStart; split <;> omega
  intro rng hrng
  simp only [owR, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (left; dsimp only; unfold VM_LO; (try unfold slotA); omega)
private theorem owEnv_transfer {s h : MachineState} {seed : List Node} {gd : Item}
    {r src dst : Nat} {tops : List (Node × Node)} {mg : List (List Node)}
    (hr : r < 15) (hbuf : buffers r src dst) (henv : OwEnv s seed gd r src dst tops mg)
    (hregs : ∀ reg : Reg, reg ≠ .x0 → reg ≠ .x1 → h.getReg reg = s.getReg reg)
    (hmem : ∀ a : Word, SafeWord a → h.getMem a = s.getMem a) :
    OwEnv h seed gd r src dst tops mg := by
  have hm_out : MemEqOutside [(VM_LO, VM_HI)] s h := fun a ha =>
    hmem a (ha (VM_LO, VM_HI) (List.mem_cons_self ..))
  have hsrc : src = 0xa0000 ∨ src = 0xa8000 := hbuf.1
  have hlen : mg.length ≤ 1024 := by rw [henv.len]; unfold smGroups nOwners; split_ifs <;> omega
  refine ⟨henv.len, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l u i hi j hj
    exact node_frame hm_out (by omega)
      (fun rng hrng => by rw [List.mem_singleton.1 hrng]; left; unfold VM_LO; omega)
      (henv.row l u i hi j hj)
  · exact ro_frame hm_out
      (fun n hn rng hrng => by rw [List.mem_singleton.1 hrng]; right; unfold Mid.bookBase VM_HI at *; omega)
      henv.ro
  · exact dig_frame hm_out
      (fun n _ _ _ rng hrng => by rw [List.mem_singleton.1 hrng]; left; unfold VM_LO; omega)
      henv.dig
  · intro eq i hi
    obtain ⟨⟨a, b⟩, hb⟩ := henv.sd eq i hi
    rw [bv_ofNat_add] at b
    refine ⟨⟨(getMem_frame hm_out (n := 0x50000 + 16 * i) (by omega)
      (fun rng hrng => by rw [List.mem_singleton.1 hrng]; left; unfold VM_LO; omega)).trans a, ?_⟩, hb⟩
    rw [bv_ofNat_add]
    exact (getMem_frame hm_out (n := 0x50000 + 16 * i + 8) (by omega)
      (fun rng hrng => by rw [List.mem_singleton.1 hrng]; left; unfold VM_LO; omega)).trans b
  · refine ⟨(hregs .x2 (by decide) (by decide)).trans henv.args.sp,
      (hregs .x8 (by decide) (by decide)).trans henv.args.h8,
      (hregs .x9 (by decide) (by decide)).trans henv.args.h9,
      (hregs .x18 (by decide) (by decide)).trans henv.args.h18,
      (hregs .x19 (by decide) (by decide)).trans henv.args.h19,
      (hregs .x21 (by decide) (by decide)).trans henv.args.h21,
      (hregs .x22 (by decide) (by decide)).trans henv.args.h22,
      (hregs .x23 (by decide) (by decide)).trans henv.args.h23,
      (hregs .x24 (by decide) (by decide)).trans henv.args.h24,
      (hregs .x25 (by decide) (by decide)).trans henv.args.h25,
      (hregs .x26 (by decide) (by decide)).trans henv.args.h26,
      (hregs .x27 (by decide) (by decide)).trans henv.args.h27⟩
  · refine henv.tp.imp id fun ⟨hl, ht⟩ => ⟨hl, tops_frame hm_out (by omega)
      (by rw [hl]; exact (nOwners_cap gd.pos (r + 1)).1)
      (fun n _ hn' rng hrng => by rw [List.mem_singleton.1 hrng]; left; unfold VM_LO; omega) ht⟩
theorem ownStep_vm {hostIm guestIm : Image} {retPC enterPC ownerPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : AtVm guestIm ownerPC) (hpos : 0 < ownerPC.toNat) (hlt : ownerPC.toNat < 0x8000) (hal : ownerPC.toNat % 4 = 0)
    (hO : OwnerNative hostIm retPC ownerPC)
    {s : MachineState} {seed : List Node} {gd : Item} {r src dst i : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)}
    (h : OwEnv s seed gd r src dst tops mg) (hr : r < 15) (hbuf : buffers r src dst)
    (hpc : s.pc = pc 51) (h20 : s.getReg .x20 = W i) (hi : i < nOwners gd.pos.U r) :
    VmRun E s (buildOwner seed gd r tops mg i) 11930 (fun t o c =>
      t.pc = (if i + 1 < nOwners gd.pos.U r then pc 51 else pc 80) ∧ t.getReg .x20 = W (i + 1) ∧
      RegsPreserved (.x20 :: callerClob) s t ∧
      MemEqOutside (owR (decide (i = gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + 1)) (s.getReg .x2).toNat) s t ∧
      OwnOut t gd r dst i o ∧ (r = 0 → OwnerDigs t gd 0 (gd.owner 0)) ∧ Cost c 11930 (ownB r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  obtain ⟨v, n, bn, ld, pv, rv, mv, dg, cap⟩ := lookup_safe hc hpc h.args h20 hi hr h.ro
  have lift : ∀ {t}, RegsPreserved callerClob s t → MemEqOutside [(0x1240, 0x1260)] s t →
      OwEnv t seed gd r src dst tops mg := fun {t} rg mm =>
    h.next (a := false) (lo := dst) (hi := dst) hr hbuf le_rfl (by omega) (rg.mono (by decide))
      (fun z hz => mm z fun b hb => hz b (by simp [owR, List.mem_singleton.1 hb]))
  have v20 := (rv _ (by decide)).trans h20
  obtain ⟨u, k, hk, su, pu, u10, u11, u12, u13, u14, u15, ru, mu⟩ :=
    callOw_safe hc (lift rv mv) hr pv v20 (by omega)
  have rg := rv.trans ru (c := callerClob) (by decide) (by decide)
  have mm : MemEqOutside [(0x1240, 0x1260)] s u := fun z hz => (mu z).trans (mv z hz)
  have huEnv := lift rg mm
  have huDigs : OwnerDigs u gd r i := fun j hj => (mu _).trans (dg j hj)
  have hdst : dst = 0xa0000 ∨ dst = 0xa8000 ∨ dst = 0xc0000 := by unfold buffers at hbuf; split_ifs at hbuf <;> omega
  have hhi_ow : ownerBase dst r (i + 1) ≤ 0xf0000 := by
    have := owner_room_at (gd := gd) (dst := dst) (r := r) (i := i + 1) (by omega); omega
  have hbr : NativeBridge hostIm retPC ownerPC u (buildOwner seed gd r tops mg i) 11000 (fun t o c =>
      t.pc = pc 78 ∧ RegsPreserved callerClob u t ∧
      MemEqOutside (owR (decide (i = gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + 1)) (u.getReg .x2).toNat) u t ∧
      OwnOut t gd r dst i o ∧ OwnerDigs t gd r i ∧ Cost c 11000 (ownB r)) := by
    intro hm hpc_m hra_m hregs_m hmem_m
    have hmEnv := owEnv_transfer hr hbuf huEnv hregs_m hmem_m
    have hmDigs : OwnerDigs hm gd r i := fun j hj => by
      have hdl : (Mid.ownerDigits gd r i).length ≤ 4 := by
        rw [Mid.ownerDigits, (PairedVerify.atOwner_spec gd.pos.U i gd.c hr).1]
        unfold CodeW.capsAt CodeW.caps; split_ifs <;> decide
      exact (hmem_m _ (Or.inl (by
        simp only [BitVec.toNat_add, S2795.Machine.Img.ADDR_BGS_DIGS, VM_LO, BitVec.toNat_ofNat]; omega))).trans (huDigs j hj)
    have hsim := hO hmEnv hr hi hbuf hpc_m hra_m
      ((hregs_m .x10 (by decide) (by decide)).trans u10) ((hregs_m .x11 (by decide) (by decide)).trans u11)
      ((hregs_m .x12 (by decide) (by decide)).trans u12) ((hregs_m .x13 (by decide) (by decide)).trans u13)
      ((hregs_m .x14 (by decide) (by decide)).trans u14) ((hregs_m .x15 (by decide) (by decide)).trans (u15.trans cap)) hmDigs
    refine hsim.conseq le_rfl ?_
    rintro h' o c ⟨hret, hreg', hmem', hout', hdig', hcost'⟩ _
    have hm2 : (hm.getReg .x2).toNat = 0xfa0000 := by rw [hmEnv.args.sp]; rfl
    have hu2 : (u.getReg .x2).toNat = 0xfa0000 := by rw [huEnv.args.sp]; rfl
    rw [hm2] at hmem'
    have hpvm : PreservesVM hm h' := PreservesVM.of_memEqOutside hmem' (owR_disj_vm hr hhi_ow)
    let g' : MachineState :=
      { pc := u.pc + 4#64
        regs := fun r => if r = .x1 then u.getReg .x1 else h'.getReg r
        mem := fun a => if safeWordBool a then h'.getMem a else u.getMem a }
    have hg_reg : ∀ reg : Reg, reg ≠ .x0 → reg ≠ .x1 → g'.getReg reg = h'.getReg reg := fun reg _ h1 => by
      simp [g', MachineState.getReg, h1]
    have hg_mem : ∀ a : Word, SafeWord a → g'.getMem a = h'.getMem a := fun a ha => by
      simp [g', MachineState.getMem, safeWordBool_iff.mpr ha]
    have hg_lt : ∀ n : Nat, n < VM_LO → g'.getMem (W n) = h'.getMem (W n) := fun n hn =>
      hg_mem (W n) (Or.inl (by rw [W, bv_ofNat_toNat_of_lt (by unfold VM_LO at hn; omega)]; exact hn))
    refine ⟨hret, hpvm, g', rfl, by simp [g', MachineState.getReg], hg_reg, hg_mem, ?_, ?_, ?_, ?_, ?_, hcost'⟩
    · change u.pc + 4#64 = pc 78; rw [pu]; rfl
    · intro reg hreg
      by_cases h0 : reg = .x0
      · subst h0; simp [MachineState.getReg]
      by_cases h1 : reg = .x1
      · subst h1; simp [g', MachineState.getReg]
      rw [hg_reg reg h0 h1, hreg' reg hreg, hregs_m reg h0 h1]
    · intro a ha; rw [hu2] at ha
      by_cases hsa : SafeWord a
      · rw [hg_mem a hsa, hmem' a ha, hmem_m a hsa]
      · have hsb : safeWordBool a = false := by
          cases hb : safeWordBool a
          · rfl
          · exact absurd (safeWordBool_iff.mp hb) hsa
        simp [g', MachineState.getMem, hsb]
    · have hg_out : MemEqOutside [(VM_LO, VM_HI)] h' g' := fun a ha =>
        hg_mem a (ha (VM_LO, VM_HI) (List.mem_cons_self ..))
      have hvm : VM_LO = 0xfa4000 := rfl
      refine ⟨hout'.1, fun j hj => ?_, fun heq => ?_, hout'.2.2.2⟩
      · have hroom : ownerBase dst r i + 64 * j + 56 < VM_LO := by
          have := hout'.1; unfold ownerBase ownerPairs at *
          have hhi' := hhi_ow; unfold ownerBase at hhi'; split_ifs at * <;> omega
        exact ⟨node_frame hg_out (by omega)
            (fun rng hrng => by rw [List.mem_singleton.1 hrng]; left; omega) (hout'.2.1 j hj).1,
          node_frame hg_out (by omega)
            (fun rng hrng => by rw [List.mem_singleton.1 hrng]; left; omega) (hout'.2.1 j hj).2⟩
      · obtain ⟨hr14, hedg⟩ := hout'.2.2.1 heq
        refine ⟨fun h14 => node_frame hg_out (by decide)
            (fun rng hrng => by rw [List.mem_singleton.1 hrng]; left; unfold slotA VM_LO; decide) (hr14 h14),
          fun d hd => ?_⟩
        have := edgeCount_eq r; have := off_le r hr
        have hes : edgeStart r ≤ 46 := by unfold edgeStart; split <;> omega
        exact node_frame hg_out (by unfold slotA; omega)
          (fun rng hrng => by rw [List.mem_singleton.1 hrng]; left; unfold slotA VM_LO; omega) (hedg d hd)
    · intro j hj
      have hdl : (Mid.ownerDigits gd r i).length ≤ 4 := by
        rw [Mid.ownerDigits, (PairedVerify.atOwner_spec gd.pos.U i gd.c hr).1]
        unfold CodeW.capsAt CodeW.caps; split_ifs <;> decide
      exact (hg_mem _ (Or.inl (by
        simp only [BitVec.toNat_add, S2795.Machine.Img.ADDR_BGS_DIGS, VM_LO, BitVec.toNat_ofNat]; omega))).trans (hdig' j hj)
  have hcall := VmRun.of_native (E := E) (pu ▸ hc.call_at hpos hlt hal) hbr
  have hpre := VmRun.steps_then (ld.trans su) hcall
  refine VmRun.conseq (m₁ := 30 * (n + k) + (11000 + 90) + 30 * 2)
    (VmRun.then_steps_var (M := 2) hpre ?_) (by omega) (fun _ _ _ a _ => a)
  rintro t o c ⟨c0, c1, h0s, h0c, h0b, h0cl, ⟨c_nat, ⟨pt, rt, mt, out, digs, bill⟩, h1s, h1c, h1b, h1cl⟩, _, rfl⟩ _
  have keep := rg.trans rt (c := callerClob) (by decide) (by decide)
  have t20 := (keep _ (by decide)).trans h20
  have t21 := (keep _ (by decide)).trans h.args.h21
  rw [rg _ (by decide)] at mt
  refine ⟨2, 2, _, le_rfl, symRun_safe_sound returnOwner (hc.sub_hi 78 2 (by decide) (by decide)) t pt trivial,
    fun c_tail hts htc htb _ => ?_⟩
  refine ⟨?_, ?_, keep.trans (SymState.regsPreserved (clob := .x20 :: callerClob) rfl t _) (by decide) (by decide),
    ?_, ?_, ?_, ?_⟩
  · change (if (t.getReg .x20 + 1#64).ult (t.getReg .x21) then pc 51 else pc 80) = _
    rw [t20, t21, bv_ofNat_add i 1, Dig.bv_ult_nat (by omega) (by omega)]; simp only [decide_eq_true_eq]
  · change t.getReg .x20 + 1#64 = _; rw [t20, bv_ofNat_add i 1]
  · intro z hz; exact (mt z hz).trans (mm z fun b hb => hz b (by simp [owR, List.mem_singleton.1 hb]))
  · exact ⟨out.1, out.2.1, fun e => ⟨(out.2.2.1 e).1, (out.2.2.1 e).2⟩, out.2.2.2⟩
  · intro eq; subst r; exact digs
  · simp only [Cost, ExecCost.add, h0b, h1b, htb, Nat.zero_add, Nat.add_zero] at bill ⊢
    omega
theorem ownLoop_vm {hostIm guestIm : Image} {retPC enterPC ownerPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : AtVm guestIm ownerPC) (hpos : 0 < ownerPC.toNat) (hlt : ownerPC.toNat < 0x8000) (hal : ownerPC.toNat % 4 = 0)
    (hO : OwnerNative hostIm retPC ownerPC)
    {seed : List Node} {gd : Item} {r src dst : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)} (hr : r < 15) (hbuf : buffers r src dst) :
    ∀ (m i : Nat) (s : MachineState), i + (m + 1) = nOwners gd.pos.U r → OwEnv s seed gd r src dst tops mg →
    s.pc = pc 51 → s.getReg .x20 = BitVec.ofNat 64 i →
    VmRun E s (seqM (buildOwner seed gd r tops mg) (m + 1) i) ((m + 1) * 11930) (fun t os c =>
      t.pc = pc 80 ∧ RegsPreserved (.x20 :: callerClob) s t ∧
      MemEqOutside (owR (decide (i ≤ gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + (m + 1))) (s.getReg .x2).toNat) s t ∧
      os.length = m + 1 ∧ (∀ j < m + 1, OwnOut t gd r dst (i + j) (os.getD j ([], 0, []))) ∧
      (r = 0 → OwnerDigs t gd 0 (gd.owner 0)) ∧ Cost c ((m + 1) * 11930) ((m + 1) * ownB r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  intro m; induction m with
  | zero =>
    intro i s hi h hpc h20
    have h1 := (ownStep_vm E hc hpos hlt hal hO h hr hbuf hpc h20 (by omega)).map (fun o => [o])
    have e : seqM (buildOwner seed gd r tops mg) (0 + 1) i =
        (fun o => [o]) <$> buildOwner seed gd r tops mg i := by
      simp only [seqM, pure_bind, map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h1.conseq (by omega) ?_
    rintro t os c ⟨o, ⟨p1, _, r1, m1, o1, d1, c1⟩, rfl⟩ _
    rw [if_neg (by omega)] at p1
    have ho := owner_lt gd hr
    rw [show decide (i = gd.owner r) = decide (i ≤ gd.owner r) from decide_eq_decide.2 (by omega)] at m1
    refine ⟨p1, r1, m1, rfl, fun j hj => ?_, d1, cost_mono c1 (by omega) (by omega)⟩
    obtain rfl : j = 0 := by omega
    simpa using o1
  | succ m ih =>
    intro i s hi h hpc h20
    have h1 := ownStep_vm E hc hpos hlt hal hO h hr hbuf hpc h20 (by omega)
    have e : seqM (buildOwner seed gd r tops mg) (m + 1 + 1) i =
        buildOwner seed gd r tops mg i >>= fun o =>
          (fun os => o :: os) <$> seqM (buildOwner seed gd r tops mg) (m + 1) (i + 1) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    have h2 := h1.bind (ideal₂ := fun o => (fun os => o :: os) <$> seqM (buildOwner seed gd r tops mg) (m + 1) (i + 1))
      (m₂ := (m + 1) * 11930) (fun t o c ht _ => (ih (i + 1) t (by omega)
        (h.next hr hbuf (Nat.le_add_right _ _) (owner_room_at (gd := gd) (by omega)) ht.2.2.1 ht.2.2.2.1)
        (ht.1.trans (if_pos (by omega))) ht.2.1).map (fun os => o :: os))
    refine h2.conseq (by rw [Nat.succ_mul (m + 1)]; omega) ?_
    rintro v l c ⟨t, o, c1, c2, ⟨_, _, r1, m1, o1, _, k1⟩, _, ⟨os, ⟨p2, r2, m2, l2, o2, d2, k2⟩, rfl⟩, _, rfl⟩ _
    have g2 := r1 .x2 (by decide)
    have e2 : (s.getReg .x2).toNat = 0xfa0000 := by rw [h.args.sp]; rfl
    have hdst : dst = 0xa0000 ∨ dst = 0xa8000 ∨ dst = 0xc0000 := by unfold buffers at hbuf; split_ifs at hbuf <;> omega
    have dlo : dst ≤ ownerBase dst r (i + 1) := Nat.le_add_right _ _
    rw [g2] at m2
    have hio : i + 1 + (m + 1) = i + (m + 1 + 1) := by omega
    refine ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, by rw [List.length_cons, l2], fun j hj => ?_, d2,
      cost_mono (cost_add k1 k2) (by omega) (by rw [Nat.succ_mul (m + 1)]; omega)⟩
    · have wide : ∀ (a : Bool) lo hi, (a = true → i ≤ gd.owner r) → ownerBase dst r i ≤ lo → hi ≤ ownerBase dst r (i + (m + 1 + 1)) → ∀ n : Nat,
          (∀ x ∈ owR (decide (i ≤ gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + (m + 1 + 1))) (s.getReg .x2).toNat, n < x.1 ∨ x.2 ≤ n) →
          ∀ x ∈ owR a r lo hi (s.getReg .x2).toNat, n < x.1 ∨ x.2 ≤ n := fun a lo hi ha h1 h2 n hn => by
        simp only [owR, List.forall_mem_cons] at hn
        obtain ⟨q1, qd, q2, q3, q4, q5, q6, q7, _⟩ := hn
        refine owR_out (w := 0) q1 qd q2 q3 (by omega) q5 ?_ ?_
        · cases a with | false => exact lt_or_ge _ _ | true => rw [decide_eq_true (ha rfl)] at q6; exact q6
        · cases a with | false => exact lt_or_ge _ _ | true => rw [decide_eq_true (ha rfl)] at q7; exact q7
      rw [hio] at m2
      exact (frame_sub m1 (wide _ _ _ (fun c => (of_decide_eq_true c).le) le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))).trans
        (frame_sub m2 (wide _ _ _ (fun c => Nat.le_of_succ_le (of_decide_eq_true c)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) le_rfl))
    · rcases j with _ | j
      · obtain ⟨q1, q2, q3, q4⟩ := o1
        have ho := off_le r hr; have hg := gSlot_le r
        have out : ∀ n, dst ≤ n → n + 16 < ownerBase dst r (i + 1) → ∀ x ∈ owR (decide (i + 1 ≤ gd.owner r)) r (ownerBase dst r (i + 1)) (ownerBase dst r (i + 1 + (m + 1)))
            (s.getReg .x2).toNat, n + 16 < x.1 ∨ x.2 ≤ n := fun n a b => by
          have := owner_room_at (gd := gd) (dst := dst) (r := r) (i := i + 1) (by omega)
          exact owR_far hr (by omega) (by omega) (by omega) (Or.inl b) (by omega)
        rw [Nat.add_zero]
        refine ⟨q1, fun j hj => ?_, fun c => ?_, q4⟩
        · have hb := owner_room_at (gd := gd) (dst := dst) (r := r) (i := i + 1) (by omega)
          have a : dst ≤ ownerBase dst r i := Nat.le_add_right _ _
          have b : ownerBase dst r (i + 1) = ownerBase dst r i + 64 * ownerPairs r := by unfold ownerBase; rw [Nat.mul_succ, Nat.add_assoc]
          change j < o.1.length at hj; have hj₀ := hj; rw [q1] at hj
          refine ⟨node_frame m2 ?_ (out _ ?_ ?_) (q2 j hj₀).1, node_frame m2 ?_ (out _ ?_ ?_) (q2 j hj₀).2⟩ <;> omega
        have hcnt := edgeCount_eq r
        rw [decide_eq_false (by omega)] at m2
        have slot : ∀ j < 47, ∀ x ∈ owR false r (ownerBase dst r (i + 1)) (ownerBase dst r (i + 1 + (m + 1))) (s.getReg .x2).toNat,
            slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj =>
          owR_out (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega) (Or.inl (by unfold slotA; omega))
            (by unfold slotA; omega) (by simp only [wL, slotA, Bool.false_eq_true, if_false]; omega) (by simp only [wG, slotA, Bool.false_eq_true, if_false]; omega)
        exact ⟨fun c' => node_frame m2 (by decide) (slot 0 (by decide)) ((q3 c).1 c'),
          fun d hd => node_frame m2 (by unfold slotA; omega) (slot _ (by omega)) ((q3 c).2 d hd)⟩
      · have := o2 j (by omega); rw [show i + (j + 1) = i + 1 + j by omega]; exact this
def rdKVm (rowKVm : Nat → Nat) (r : Nat) : Nat := nCap r * 11930 + 990 + rowKVm r
def rKVm (rowKVm : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => rdKVm rowKVm r + rKVm rowKVm r
theorem passBindVm {hostIm guestIm : Image} {retPC enterPC : Word}
    {E : VmEngine hostIm guestIm retPC enterPC} {s : MachineState} {α β : Type}
    {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h : VmRun E s p m₁ P)
    (hf : ∀ t a c, P t a c → VmRun E t (f a) m₂ (fun u b c' => Q u b (c.add c')))
    (hm : m₁ + m₂ ≤ m) : VmRun E s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
attribute [local irreducible] seqM ftsMergeRowM
theorem oneRound_vm {hostIm guestIm : Image} {retPC enterPC ownerPC : Word}
    (eng : VmEngine hostIm guestIm retPC enterPC) {rowKVm : Nat → Nat}
    (hc : AtVm guestIm ownerPC) (hpos : 0 < ownerPC.toNat) (hlt : ownerPC.toNat < 0x8000) (hal : ownerPC.toNat % 4 = 0)
    (hO : OwnerNative hostIm retPC ownerPC) (hP : RowRunVm eng rowKVm)
    {s : MachineState} {seed : BitVec 128} {gd : Item} {r src dst : Nat}
    {tops : List (Node × Node)} (h : RdEnv s seed gd r src dst tops) (hr : r < 15) (hbuf : Bufs src dst) :
    VmRun eng s (buildRound seed gd r tops) (rdKVm rowKVm r)
      (fun t os c => t.pc = (if r = 0 then pc 85 else Mid.Sign.pc 4) ∧
        (r ≠ 0 → t.getReg .x22 = BitVec.ofNat 64 (r - 1)) ∧
        t.getReg .x8 = BitVec.ofNat 64 (roundDst r dst) ∧ t.getReg .x9 = BitVec.ofNat 64 src ∧
        t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧
        t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside (rdR (eEnd r) (eEnd (r + 1)) (gSlot r) (s.getReg .x2).toNat) s t ∧
        os.length = nOwners gd.pos.U r ∧
        (∀ j < nOwners gd.pos.U r, OwnOut t gd r (roundDst r dst) j (os.getD j ([], 0, []))) ∧
        (r = 0 → OwnerDigs t gd 0 (gd.owner 0)) ∧ Cost c (rdKVm rowKVm r) (nCap r * ownB r + rowB r)) := by
  obtain ⟨hn, hn0⟩ := nOwners_cap gd.pos r
  obtain ⟨v, k, hk, sv, pv, ra, z, args, mv⟩ := roundPre_safe hc h.pc hr h.dig h.sp h.h8 h.h9 h.h22
  have eq : ∀ a, v.getMem a = s.getMem a := congrFun mv
  have hb : buffers r src (roundDst r dst) := by
    have hs : src = 0xa0000 ∨ src = 0xa8000 := by unfold Bufs at hbuf; omega
    unfold buffers roundDst; split_ifs <;> simp [hs]; exact hbuf
  have hdst : 0xa0000 ≤ roundDst r dst ∧ roundDst r dst + 0x8000 ≤ 0xf0000 := by
    unfold Bufs at hbuf; unfold roundDst; split <;> omega
  have vtp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt v src tops := by
    refine h.tp.imp id fun ⟨a, b⟩ => ⟨a, tops_frame (frame_of_eq eq) (by unfold Bufs at hbuf; omega) ?_ (by simp) b⟩
    rw [a]; exact (nOwners_cap gd.pos (r + 1)).1.trans (by unfold nCap; split <;> decide)
  have pass := hP hr hb pv ra z args ⟨fun j hj => (eq _).trans (h.ro.edge j hj), fun j hj => (eq _).trans (h.ro.mid j hj)⟩
    (dig_frame (frame_of_eq eq) (by simp) h.dig) (seed_frame (frame_of_eq eq) (by simp) h.sd) vtp
  unfold buildRound
  refine passBindVm (VmRun.steps_then sv pass) (m₂ := nOwners gd.pos.U r * 11930 + 30 * 5) ?_
    (by unfold rdKVm; have := Nat.mul_le_mul_right 11930 hn; omega)
  rintro u ⟨seeds, mg⟩ c ⟨c0, c1, h0s, h0c, h0b, h0cl, ⟨pu, u20, hu, mpu, cc⟩, _, rfl⟩
  have u2 := hu.args.sp.trans h.sp.symm
  have mu : MemEqOutside [(0x1000,0x1060),(0xb0000,0xf0000),(0x40000,0x60000),stk s 144] s u := by
    simp only [stk, args.sp, h.sp] at mpu ⊢; exact fun a ha => (mpu a ha).trans (eq a)
  obtain ⟨m, hm⟩ : ∃ m, nOwners gd.pos.U r = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn0).symm⟩
  have h1 := ownLoop_vm eng hc hpos hlt hal hO hr hb m 0 u (by omega) hu pu u20
  rw [← hm, Nat.zero_add] at h1
  have hB := Nat.mul_le_mul_right (ownB r) hn
  refine VmRun.then_steps_var (M := 5) h1 ?_
  rintro t os c ⟨pt, rt, mt, hl, ho, fd, hcost⟩ _
  rw [u2] at mt
  have t22 := (rt _ (by decide)).trans hu.args.h22
  refine ⟨5, 5, _, le_rfl, symRun_safe_sound swapRound (hc.sub_hi 80 5 (by decide) (by decide)) t pt trivial,
    fun c_tail hts htc htb _ => ?_⟩
  refine ⟨?_, fun h0 => ?_, (rt .x9 (by decide)).trans hu.args.h9, (rt .x8 (by decide)).trans hu.args.h8,
    (rt .x18 (by decide)).trans hu.args.h18, (rt .x21 (by decide)).trans hu.args.h21,
    (rt .x2 (by decide)).trans u2, ?_, hl,
    fun j hj => by have := ho j hj; rw [Nat.zero_add] at this; exact this, fd, ?_⟩
  · simp only [Result.toState_pc, swapRound.res, E.eval, BinOp.eval]; exact (bge_val hr t22).1
  · exact (bge_val hr t22).2 h0
  · refine fun a ha => (frame_sub mt (fun n hn => ?_) a ha).trans (frame_sub mu (fun n hn => ?_) a ha)
    · simp only [rdR, List.forall_mem_cons] at hn
      obtain ⟨q1, q1', q2, q3, q4, qd, q5, q6, q7, _⟩ := hn
      rw [eEnd_eq r hr, eEnd_succ r hr, eEnd_eq r hr, ← Nat.add_assoc] at q6
      have w1 := wL_le (decide (0 ≤ gd.owner r)) r; have w2 := wG_le (decide (0 ≤ gd.owner r)) r
      refine owR_out (w := 0) q1 q1' q2 q3 ?_ q5 ?_ ?_
      · have hb := owner_room_at (gd := gd) (dst := roundDst r dst) (r := r) le_rfl
        simp only [ownerBase, Nat.mul_zero, Nat.add_zero] at hb ⊢; omega
      · have e := edgeCount_eq r
        have : wL (decide (0 ≤ gd.owner r)) r = edgeCount r (roundL r) := by simp [wL]
        have : ftsEdgeOff r ≤ edgeStart r := by by_cases h : r = 0 <;> simp [edgeStart, h]; decide
        unfold slotA at *; omega
      · unfold slotA at *; omega
    · simp only [rdR, List.forall_mem_cons] at hn; obtain ⟨q1, q1', _, _, q4, qd, q5, _⟩ := hn; simp [stk]; omega
  · have hmul : nOwners gd.pos.U r * 11930 ≤ nCap r * 11930 := Nat.mul_le_mul_right 11930 hn
    simp only [Cost, ExecCost.add, h0b, htb, Nat.zero_add, Nat.add_zero, rdKVm, Nat.mul_add] at cc hcost ⊢
    omega
theorem allRounds_vm {hostIm guestIm : Image} {retPC enterPC ownerPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) {rowKVm : Nat → Nat}
    (hc : AtVm guestIm ownerPC) (hpos : 0 < ownerPC.toNat) (hlt : ownerPC.toNat < 0x8000) (hal : ownerPC.toNat % 4 = 0)
    (hO : OwnerNative hostIm retPC ownerPC) (hP : RowRunVm E rowKVm)
    {seed : BitVec 128} {gd : Item} :
    ∀ (r : Nat), r < 15 → ∀ (s : MachineState) (src dst : Nat) (tops : List (Node × Node)),
    RdEnv s seed gd r src dst tops → Bufs src dst →
    VmRun E s (signRounds seed gd (r + 1) tops) (rKVm rowKVm (r + 1))
      (fun t o c => RdOut s t gd 0xc0000 (r + 1) o ∧ Cost c (rKVm rowKVm (r + 1)) (rB (r + 1))) := by
  intro r; induction r with
  | zero =>
    intro hr s src dst tops h hbuf
    have h1 := (oneRound_vm E hc hpos hlt hal hO hP h hr hbuf).map
      (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node))
    have e : signRounds seed gd (0 + 1) tops = (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node)) <$> buildRound seed gd 0 tops := by
      simp only [signRounds, map_eq_bind_pure_comp, buildRound, prepareM, if_neg (by decide : ¬ (0:Nat) = 14), bind_assoc, pure_bind]; rfl
    rw [e]
    refine h1.conseq (by simp only [rKVm]; omega) ?_
    rintro t o c ⟨os, ⟨p1, _, a8, _, a18, a21, r1, m1, l1, o1, fd, c1⟩, rfl⟩ _
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    have g3 := (g3 rfl).2
    obtain ⟨len, ts⟩ := tops_flat (s := t) (dst := 0xc0000) (r := 0) os fun i hi => by
      rw [l1] at hi; exact ⟨(o1 i hi).1, (o1 i hi).2.1⟩
    rw [l1] at len
    exact ⟨⟨p1, a8, ts, len, a18, a21, r1, m1, fun c => absurd c (by decide), fd rfl, g4, g3⟩,
      cost_mono c1 (by simp only [rKVm]; omega) (by simp only [rB]; omega)⟩
  | succ r ih =>
    intro hr s src dst tops h hbuf
    have h1 := oneRound_vm E hc hpos hlt hal hO hP h hr hbuf
    let fin := fun (os : List OwnerOut) (x : List (Node × Node) × Node × List Node) =>
      ((x.1, if r + 1 = 14 then (os.getD (gd.owner (r + 1)) ([], 0, [])).2.1 else x.2.1, x.2.2 ++ (os.getD (gd.owner (r + 1)) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node)
    have e : signRounds seed gd (r + 1 + 1) tops = buildRound seed gd (r + 1) tops >>= fun os => fin os <$> signRounds seed gd (r + 1) (os.flatMap Prod.fst) := by
      rw [signRounds, buildRound, prepareM]
      by_cases he : r + 1 = 14
      · simp only [fin, Function.comp_def, if_pos he, bind_assoc, pure_bind, map_eq_bind_pure_comp]; rfl
      · simp only [fin, Function.comp_def, if_neg he, bind_assoc, pure_bind, map_eq_bind_pure_comp]; rfl
    rw [e]
    have e2 : (s.getReg .x2).toNat = 0xfa0000 := by rw [h.sp]; rfl
    have hb1 := eEnd_le (r + 1 + 1) (by omega); have hb2 := eEnd_succ (r + 1) hr
    have low : 3 ≤ eEnd (r + 1) := by
      rw [eEnd]
      have : 3 ≤ roundL r := by unfold roundL; split_ifs <;> omega
      omega
    have hg := gSlot_le (r + 1)
    have h2 := h1.bind (ideal₂ := fun os => fin os <$> signRounds seed gd (r + 1) (os.flatMap Prod.fst))
      (m₂ := rKVm rowKVm (r + 1)) (fun t os c ht _ => by
        obtain ⟨p1, a22, a8, a9, _, _, r1, m1, l1, o1, _, _⟩ := ht
        have far : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1240 ∨ 0x1260 ≤ n → n + w < 0x2000 ∨ 0xf0000 ≤ n → n + w < (s.getReg .x2).toNat - 144 ∨ (s.getReg .x2).toNat ≤ n →
            ∀ x ∈ rdR (eEnd (r + 1)) (eEnd (r + 1 + 1)) (gSlot (r + 1)) (s.getReg .x2).toNat, n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d => by
          refine rdR_out a b ?_ ?_ ?_ ?_ d ?_ ?_ <;> (try unfold slotA) <;> omega
        obtain ⟨len, ts⟩ := tops_flat (s := t) (dst := dst) (r := r + 1) os fun i hi => by
          rw [l1] at hi; exact ⟨(o1 i hi).1, (o1 i hi).2.1⟩
        rw [l1, ownerPairs, if_neg (by omega), one_mul] at len
        refine (ih (by omega) t dst src (os.flatMap Prod.fst) ⟨p1, ?_, ?_, ?_, Or.inr ⟨len, ts⟩, ?_, a8, a9, a22 (by omega)⟩ hbuf.swap).map (fin os)
        · exact ro_frame m1 (fun n hn => far n 0 (by unfold Mid.bookBase at hn; omega) (by unfold Mid.bookBase at hn; omega) (by unfold Mid.bookBase at hn; omega) (by unfold Mid.bookBase at hn; omega)) h.ro
        · exact dig_frame m1 (fun n a b c => far n 0 (by omega) (by omega) (by omega) (by omega)) h.dig
        · exact seed_frame m1 (far 0x10 8 (by omega) (by omega) (by omega) (by omega)) h.sd
        · exact r1.trans h.sp)
    refine h2.conseq (by simp only [rKVm]; omega) ?_
    rintro v o c ⟨t, os, c1, c2, ⟨_, _, _, _, _, _, r1, m1, l1, o1, _, k1⟩, _, ⟨x, ⟨⟨p2, b8, b2, l2, a18, a21, r2, m2, _, fd, n2, d2⟩, k2⟩, rfl⟩, _, rfl⟩ _
    rw [r1] at m2
    have hg0 : gSlot (r + 1 - 1) = 0 := if_neg (by omega)
    rw [hg0] at m2
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr); obtain ⟨g3, g5⟩ := g3 rfl
    have slot : ∀ j < 47, j = 0 ∨ 1 + eEnd (r + 1) ≤ j → ∀ x ∈ rdR 0 (eEnd (r + 1)) 0 (s.getReg .x2).toNat, slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj hj' => by
      refine rdR_out ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> unfold slotA <;> omega
    simp only [edgeCount, edgeStart, if_neg (show r + 1 ≠ 0 by omega), Nat.sub_zero] at g4 g5
    refine ⟨⟨p2, b8, b2, l2, a18, a21, r2.trans r1, ?_, fun c => ?_, fd, ?_, fun i hi => ?_⟩,
      cost_mono (cost_add k1 k2) (by simp only [rKVm]; omega) (by simp only [rB]; omega)⟩
    · refine (frame_sub m1 fun n hn => ?_).trans (frame_sub m2 fun n hn => ?_) <;>
      · simp only [rdR, List.forall_mem_cons] at hn; obtain ⟨q1, q1', q2, q3, q4, qd, q5, q6, q7, _⟩ := hn
        refine rdR_out (w := 0) q1 q1' q2 q3 q4 qd q5 ?_ ?_ <;> simp only [Nat.add_sub_cancel] at q7 <;> unfold slotA at * <;> omega
    · have c' : r + 1 = 14 := by omega
      change NodeAt v _ (if r + 1 = 14 then _ else _); rw [if_pos c']
      exact node_frame m2 (by decide) (slot 0 (by decide) (Or.inl rfl)) (g3 c')
    · change (x.2.2 ++ _).length = _; rw [List.length_append, n2, g4, hb2]; omega
    · change NodeAt v _ ((x.2.2 ++ _).getD i 0)
      by_cases c : i < eEnd (r + 1) - 3
      · rw [getD_app_l (by rw [n2]; exact c)]; exact d2 i c
      · rw [getD_app_r (by rw [n2]; omega), n2]
        have := g5 (i - (eEnd (r + 1) - 3)) (by omega)
        rw [← eEnd_eq (r + 1) hr, show 1 + eEnd (r + 1) + (i - (eEnd (r + 1) - 3)) = 4 + i by omega] at this
        exact node_frame m2 (by unfold slotA; omega) (slot (4 + i) (by omega) (Or.inr (by omega))) this
theorem rounds_run_vm {hostIm guestIm : Image} {retPC enterPC ownerPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) {rowKVm : Nat → Nat}
    (hc : AtVm guestIm ownerPC) (hpos : 0 < ownerPC.toNat) (hlt : ownerPC.toNat < 0x8000) (hal : ownerPC.toNat % 4 = 0)
    (hO : OwnerNative hostIm retPC ownerPC) (hP : RowRunVm E rowKVm)
    {s : MachineState} {seed : BitVec 128} {gd : Item} (hp : s.pc = 0x54bc)
    (ro : BookMem s) (dig : DigMem s gd) (sd : SkSeedInMem s seed) :
    VmRun E s (signRounds seed gd ROUNDS []) (120 + rKVm rowKVm 15 + 30) fun t o c =>
      Ready s t gd o ∧ c.blocks ≤ 858175 ∧ c.cycles ≤ 150 + rKVm rowKVm 15 + ORACLE_QUERY_RISCV_CYCLES * 858175 := by
  obtain ⟨v, start, pv, sp, a, b, rr, m⟩ := start_run_safe hc hp
  have eq : ∀ j, v.getMem j = s.getMem j := congrFun m
  have pass := allRounds_vm E hc hpos hlt hal hO hP (seed := seed) (gd := gd) 14 (by decide)
    v 0xa0000 0xa8000 [] ⟨pv, ⟨fun i hi => (eq _).trans (ro.edge i hi), fun i hi => (eq _).trans (ro.mid i hi)⟩,
      dig_frame (frame_of_eq eq) (by simp) dig, seed_frame (frame_of_eq eq) (by simp) sd,
      Or.inl rfl, sp, a, b, rr⟩ (Or.inl ⟨rfl, rfl⟩)
  refine VmRun.then_steps_var (M := 1) (VmRun.steps_then start pass) ?_
  rintro t o c ⟨c0, c1, h0s, h0c, h0b, _, ⟨⟨pt, base, tops, len, ow, cnt, st, fr, g, d, sz, ed⟩, cy, bl⟩, _, rfl⟩ _
  rw [sp] at fr st; rw [charges.2.1] at bl
  refine ⟨1, 1, _, le_rfl, symRun_safe_sound search (hc.sub_hi 85 1 (by decide) (by decide)) t pt trivial,
    fun c_tail hts htc htb _ => ?_⟩
  refine ⟨⟨rfl, st, base, ow, cnt, fun i hi => (fr i hi).trans (eq i), tops, len, g rfl, d, sz, ed⟩, ?_, ?_⟩
  · simp only [ExecCost.add, h0b, htb, Nat.zero_add, Nat.add_zero]; exact bl
  · have := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES bl
    simp only [ExecCost.add, h0b, htb, Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at cy ⊢; omega
end ControllerVm
end ShrincsGolfCandidate.S2769.Machine.SignVmFts
