import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterDigestSetup
import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterRank

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Requests Digits Simplex Spec
open Rv Base Images AutoLayout SignGlue CommonSub
open SignStart (stack)
open KeygenMerkleAnswer (AnswerAt)

open private toNat_rank from ShrincsGolfCandidate.F139_2846.Machine.SignDigestRank
open private append_nat from ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterRank

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

shrincs_block hitBranch := symRun {} sign_block_1458 0x1458#64 3

private def hitInit (l : Fin 4) : SymState := { SymState.init with regs :=
  { RegFile.init with
    r2 := .c stack
    r8 := .c 0x1180#64
    r13 := .c (word (16 * l.val))
    r23 := .c (word l.val) } }

shrincs_block hit0 := symRunAux {} sign_block_1460 0x1460#64 16 (hitInit 0)
shrincs_block hit1 := symRunAux {} sign_block_1460 0x1460#64 16 (hitInit 1)
shrincs_block hit2 := symRunAux {} sign_block_1460 0x1460#64 16 (hitInit 2)
shrincs_block hit3 := symRunAux {} sign_block_1460 0x1460#64 16 (hitInit 3)
shrincs_block unrankBlock := symRun {} sign_block_149c 0x149c#64 9

private def hitResult (l : Fin 4) : Result := ![hit0.res, hit1.res, hit2.res, hit3.res] l

private theorem hit_cert (l : Fin 4) :
    symRunAux {} sign_block_1460 0x1460#64 16 (hitInit l) = some (hitResult l) := by
  fin_cases l
  · exact hit0
  · exact hit1
  · exact hit2
  · exact hit3

abbrev hitClobbers :=
  [Reg.x1, .x2, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x22, .x23]
abbrev hitFrame : List (Nat × Nat) := [(0xfff5e8, 0xfff5f0), (0x2f70, 0x2f80)]

private theorem counter_address (l : Fin 4) :
    WireSlots.counterAddr l = word (0x2f70 + 4 * l.val) := bv_ofNat_add _ _

private theorem hit_counter (s : MachineState) (l i : Fin 4) (j : Nat)
    (hj : s.getReg .x21 = word j) :
    ((hitResult l).toState s).getWord32 (WireSlots.counterAddr i) =
      if i = l then BitVec.ofNat 32 j else s.getWord32 (WireSlots.counterAddr i) := by
  have hTrunc : (word j).truncate 32 = BitVec.ofNat 32 j := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 by decide)]
  rw [counter_address i]
  fin_cases l <;> fin_cases i <;>
    simp (config := {decide := true}) [hitResult, hit0.res, hit1.res, hit2.res, hit3.res,
      Result.toState_getMem, MachineState.getWord32, memEval, Addr.eval, E.eval, BinOp.eval,
      StoreKind.merge, extract32_store, hj, hTrunc] <;> rfl

private theorem hit_stores (s : MachineState) (l : Fin 4) :
    MemEqOutside hitFrame s ((hitResult l).toState s) := by
  apply SymState.memEqOutside s
  intro kv hk p hp he
  have h : ∀ kv ∈ (hitResult l).st.mem, kv.1.base.isNone ∧
      (kv.1.off = stepSlot ∨ kv.1.off = 0x2f70#64 ∨ kv.1.off = 0x2f78#64) := by
    fin_cases l <;> decide
  obtain ⟨hb, ha⟩ := h kv hk
  have hn := Option.isNone_iff_eq_none.mp hb
  have he' : p = kv.1.off := by simpa [Addr.eval, hn] using he
  rw [he'] at hp
  rcases ha with ha | ha | ha
  · rw [ha] at hp
    exact (hp (0xfff5e8, 0xfff5f0) (by simp [hitFrame])).elim (by decide) (by decide)
  · rw [ha] at hp
    exact (hp (0x2f70, 0x2f80) (by simp [hitFrame])).elim (by decide) (by decide)
  · rw [ha] at hp
    exact (hp (0x2f70, 0x2f80) (by simp [hitFrame])).elim (by decide) (by decide)

/-- Store the accepted counter, reduce the raw digest rank, and enter unranking. -/
theorem hit (s : MachineState) (l : Fin 4) (pos j n : Nat) (digest : BitVec 256)
    (hp : s.pc = 0x1458#64) (hj : j < n) (hn : n ≤ 7_067_620)
    (hsp : s.getReg .x2 = stack) (h8 : s.getReg .x8 = 0x1180#64)
    (h23 : s.getReg .x23 = word l.val) (h22 : s.getReg .x22 = leafWord pos l)
    (hJ : s.getReg .x21 = word j) (hN : s.getReg .x14 = word n)
    (hStep : s.getReg .x7 = word (step l)) (h13 : s.getReg .x13 = word (16 * l.val)) (ha : AnswerAt s digest)
    (hv : wotsValidAns l digest = true) (hr : RodataAt signImage s) :
    ∃ k t, k ≤ 304 ∧ Steps signImage s k k t ∧
      t.getReg .x1 = 0x14bc#64 ∧ UnrankArgs t l (wotsRank l digest) ∧
      t.getReg .x9 = leafWord pos l ∧ t.getReg .x22 = 0x3000#64 ∧
      t.getReg .x23 = word l.val ∧ t.getReg .x8 = 0x1180#64 ∧ t.getMem stepSlot = word (step l) ∧
      RegsPreserved hitClobbers s t ∧ MemEqOutside hitFrame s t ∧
      (∀ i : Fin 4, t.getWord32 (WireSlots.counterAddr i) =
        if i = l then BitVec.ofNat 32 j else s.getWord32 (WireSlots.counterAddr i)) := by
  let u := hitBranch.res.toState s
  have hsu := symRun_sound hitBranch codeAt_sign_block_1458 s hp (by simp [Result.obligs, hitBranch.res, Oblig.all])
  have hjN : word j ≠ word n := by
    intro he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  have hup : u.pc = 0x1460#64 := by
    change (if BinOp.eval (.w .add) (s.getReg .x21) 0#64 == s.getReg .x14
      then 0x1564#64 else 0x1460#64) = _
    rw [hJ, hN, show BinOp.eval (.w .add) (word j) 0#64 = word j from by
      change (((word j).truncate 32 + 0#32).signExtend 64) = _
      rw [BitVec.add_zero]
      exact word_sign_extend j (by omega)]
    simp [hjN]
  have huReg : RegsPreserved [.x10] s u :=
    SymState.regsPreserved (st := hitBranch.res.st) rfl s _
  have huMem : u.mem = s.mem := rfl
  have he : (hitInit l).toState u 0x1460#64 = u := by
    refine MachineState.ext' ?_ rfl rfl hup.symm rfl rfl rfl rfl
    funext a
    cases a <;> first | rfl | exact hsp.symm | exact h8.symm | exact h13.symm | exact h23.symm
  let r := hitResult l
  let v := r.toState u
  have huv := (symRunAux_sound {} signImage u sign_block_1460 0x1460#64 16 (hitInit l)
    r (hit_cert l) codeAt_sign_block_1460
    (by fin_cases l <;> simp [r, hitResult, hit0.res, hit1.res, hit2.res, hit3.res])).1
  rw [he] at huv
  have hrc : r.steps = 15 ∧ r.cycles = 15 := by fin_cases l <;> decide
  rw [hrc.1, hrc.2] at huv
  have htab := tables s hr l
  have hmod : (v.getReg .x13 ++ v.getReg .x12).toNat = layerCount l := by
    have hlo : v.getReg .x12 = s.getMem (modulusAddr l) := by fin_cases l <;> rfl
    have hhi : v.getReg .x13 = s.getMem (modulusAddr l + 8#64) := by fin_cases l <;> rfl
    rw [hlo, hhi, htab.modulusLo, htab.modulusHi, append_nat]
    exact limbs _ (by fin_cases l <;> decide)
  have hlo : v.getReg .x10 = digest.extractLsb' 0 64 :=
    (show v.getReg .x10 = s.getMem 0x1180#64 from by fin_cases l <;> rfl).trans ha.1
  have hhi : v.getReg .x11 = digest.extractLsb' 64 64 :=
    (show v.getReg .x11 = s.getMem 0x1188#64 from by fin_cases l <;> rfl).trans ha.2.1
  have hVal : (v.getReg .x11 ++ v.getReg .x10).toNat = lo128 digest := by
    rw [hlo, hhi, append_nat, toNat_rank]
  obtain ⟨k, w, hk, hvw, hwp, hRank, hwReg, hwMem⟩ :=
    SignHtOuterRank.reduce_accepted_rank_spec v l digest (by fin_cases l <;> rfl) hv hmod hVal
  have hvRa : v.getReg .x1 = 0x149c#64 := by fin_cases l <;> rfl
  have hwp' : w.pc = 0x149c#64 := by
    rw [hwp, hvRa]
    decide
  let t := unrankBlock.res.toState w
  have hwt := symRun_sound unrankBlock codeAt_sign_block_149c w hwp'
    (by simp [Result.obligs, unrankBlock.res, Oblig.all])
  have htReg : RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14] w t :=
    SymState.regsPreserved (st := unrankBlock.res.st) rfl w _
  have hvReg : RegsPreserved hitClobbers s v :=
    (huReg.mono (by intro a h; exact reg_mem_of_subset (by decide) h)).trans
      (SymState.regsPreserved (st := r.st) (by fin_cases l <;> decide) u _) (fun _ x => x) (fun _ x => x)
  have hAll := (hvReg.trans hwReg (fun _ x => x) (fun _ h => reg_mem_of_subset (by decide) h)).trans
    htReg (fun _ x => x) (fun _ h => reg_mem_of_subset (by decide) h)
  have hmem : t.mem = v.mem := hwMem
  have htSp : t.getReg .x2 = stack :=
    ((htReg _ (by decide)).trans (hwReg _ (by decide))).trans (by fin_cases l <;> rfl)
  have htL : t.getReg .x23 = word l.val :=
    ((htReg _ (by decide)).trans (hwReg _ (by decide))).trans (by fin_cases l <;> rfl)
  have ht8 : t.getReg .x8 = 0x1180#64 :=
    ((htReg _ (by decide)).trans (hwReg _ (by decide))).trans (by fin_cases l <;> rfl)
  refine ⟨2 + 15 + k + 8, t, by omega, ((hsu.trans huv).trans hvw).trans hwt, rfl,
    ⟨rfl, htSp, htL, hRank, ?_⟩, ?_, ?_, htL, ht8, ?_, hAll, ?_, ?_⟩
  · change w.getReg .x2 + 85#64 = _
    change w.getReg .x2 = stack at htSp
    rw [htSp]
    rfl
  · exact ((htReg _ (by decide)).trans (hwReg _ (by decide))).trans
      ((show v.getReg .x9 = s.getReg .x22 from by fin_cases l <;> rfl).trans h22)
  · exact ((htReg _ (by decide)).trans (hwReg _ (by decide))).trans (by fin_cases l <;> rfl)
  · rw [show t.getMem stepSlot = v.getMem stepSlot by simp only [MachineState.getMem, hmem]]
    exact (show v.getMem stepSlot = s.getReg .x7 from by fin_cases l <;> rfl).trans hStep
  · intro p hp
    simpa only [MachineState.getMem, hmem, huMem] using hit_stores u l p hp
  · intro i
    simpa only [MachineState.getWord32, MachineState.getMem, hmem, huMem] using hit_counter u l i j hJ

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
