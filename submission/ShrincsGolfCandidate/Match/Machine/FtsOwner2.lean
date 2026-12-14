import ShrincsGolfCandidate.Match.Machine.FtsOwner1

/-! # `bgs_build_owner` in `SgVm` + native `NAT_CODE_bbo_hot` (`FtsOwner2.lean`)

1. Native climb (`NAT_CODE_bbo_hot`, `85w`) + `hyb_bbo_hot` bridge (`idx 1834`).
2. Custom guest VM `VM_CODE_bbo` (`134w` @ `0x2a8c`): entry, round 14 (PRF + 4 guard chains via `hyb_run_chain`),
   rounds 0..1 (leaf merge loop via `hyb_hash_merge_m` + `hyb_hout_c7`), rounds 2..13 row lookup loop, tail + epilogue.
3. Top-level `buildOwner_spec : OwnerSpec ownK ownB`. -/

set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

variable {s t : MachineState}

/-! ### Part 1: Native `climb` & `NAT_CODE_bbo_hot` (`85w`) -/

hot_block bboProl 0 6
hot_block iB 6 2
hot_block kA 8 4
hot_block kC 13 2
hot_block kD 15 3
hot_block kE 17 1
hot_block mA 55 2
hot_block qA 76 2
hot_block bboMc 78 7
shrincs_block natBboRet := symRun { noAlias := true } NAT_CODE_nat_bbo_ret NAT_PC_nat_bbo_ret 20

theorem getByte_nat {A d : Nat} (hA : A % 8 = 0) (hd : d < 8) (h : A + d < 2 ^ 64) : s.getByte (BitVec.ofNat 64 (A + d)) = extractByte (s.getMem (BitVec.ofNat 64 A)) d := by
  have h1 : alignToDword (BitVec.ofNat 64 (A + d)) = BitVec.ofNat 64 A := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega)]; omega
  have h2 : byteOffset (BitVec.ofNat 64 (A + d)) = d := by rw [byteOffset_eq, bv_ofNat_toNat_of_lt h]; omega
  rw [MachineState.getByte, h1, h2]

theorem xor1_nat {a : Nat} (ha : a < 2 ^ 63) : BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (lt_trans (Nat.xor_lt_two_pow ha (by decide)) (by decide))]; rfl

theorem level_start {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcH 8) (c : Ctx o s) (hd : d < roundL o.r)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) :
    ∃ t k c, k ≤ c ∧ c ≤ 10 ∧ Steps emuSignImage s k c t ∧ t.pc = pcH 18 ∧ t.getReg .x24 = BitVec.ofNat 64 d ∧ t.getReg .x25 = BitVec.ofNat 64 (cap o.r d) ∧
      t.getReg .x26 = (if o.act then BitVec.ofNat 64 (o.sib d) else -1) ∧ t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x5, .x24, .x25, .x26, .x27] [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8; have h6 := ok.lf
  have h16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) h2
  have hx24 : BitVec.ofNat 64 (roundL o.r) - BitVec.ofNat 64 (roundL o.r - 1 - d) + 18446744073709551615#64 = BitVec.ofNat 64 d := by
    rw [bv_ofNat_sub (by omega) (by omega), show roundL o.r - (roundL o.r - 1 - d) = d + 1 by omega]; exact bv_add_neg_one (by omega)
  have s1 := hblk kA (by decide) hpc (by ev [kA.res, c.x2, bv_ofNat_add]; exact av8 (by omega) (by omega))
  have f1 : Fr [.x5, .x24, .x25, .x26, .x27] [] s (kA.res.toState s) := frR rfl rfl _
  have a5 : (kA.res.toState s).getReg .x5 = BitVec.ofNat 64 (0xfffd38 + 8 * o.r + d) := by
    ev [kA.res, c.x2, c.x21, h23, bv_ofNat_add, c.rowP]
    rw [BitVec.add_assoc, hx24, bv_ofNat_add]
  have a24 : (kA.res.toState s).getReg .x24 = BitVec.ofNat 64 d := by ev [kA.res, c.x21, h23, hx24]
  have p1 : (kA.res.toState s).pc = pcH 12 := rfl
  generalize kA.res.toState s = t1 at *
  have ha5 : t1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd38 + 8 * o.r + d) := by rw [a5]; exact BitVec.add_zero _
  have s2 := Steps.of_lbu (image := emuSignImage) (s := t1) (rd := .x25) (rs1 := .x5) (off := 0#12)
    (by rw [CodeAt.fetch_at codeAt_NAT_bbo_hot 12 0x0002cc83#32 rfl t1 (p1.trans (by decide))]; rfl) (by rw [ha5]; exact av1 (by omega))
  have hcap : (t1.getByte (t1.getReg .x5 + signExtend12 0#12)).zeroExtend 64 = BitVec.ofNat 64 (cap o.r d) := by
    rw [ha5, getByte_nat (by omega) (by omega) (by omega), f1.2 _ (by simp), c.row]; exact (row_facts o.r ok.r).1 d hd
  rw [hcap] at s2
  have f2 : Fr [.x5, .x24, .x25, .x26, .x27] [] t1 ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) :=
    ⟨fun r hr => MachineState.getReg_setPC.trans (setReg_regsPreserved (by decide) _ _ r hr), fun _ _ => rfl⟩
  have b24 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x24 = BitVec.ofNat 64 d := a24
  have b25 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x25 = BitVec.ofNat 64 (cap o.r d) := rfl
  have p2 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).pc = pcH 13 := by change t1.pc + 4#64 = _; rw [p1]; rfl
  generalize ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) = t2 at *
  have f12 := f1.trans f2
  have s3 := hblk kC (by decide) p2 trivial
  have f3 : Fr [.x5, .x24, .x25, .x26, .x27] [] t2 (kC.res.toState t2) := frR rfl rfl _
  have h19 : t2.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1 := (f12.1 _ (by decide)).trans c.x19
  have p3 : (kC.res.toState t2).pc = if o.act then pcH 15 else pcH 17 := by
    ev [kC.res, h19]
    cases o.act
    · rfl
    · have : ∀ n < 16, (BitVec.ofNat 64 n).slt 0#64 = false := by decide
      simp only [if_true]; rw [this _ (by omega)]; rfl
  cases hact : o.act
  · simp only [hact, Bool.false_eq_true, if_false] at p3 ⊢
    have s4 := hblk kE (by decide) p3 trivial
    exact ⟨kE.res.toState (kC.res.toState t2), 8, 8, le_rfl, by decide, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, b24, b25, rfl, rfl,
      (f12.trans f3).trans (frR rfl rfl _)⟩
  · simp only [hact, if_true] at p3 h19 ⊢
    have s4 := hblk kD (by decide) p3 trivial
    have b23 : t2.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := (f12.1 _ (by decide)).trans h23
    refine ⟨kD.res.toState (kC.res.toState t2), 10, 10, le_rfl, le_rfl, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, b24, b25, ?_, rfl,
      (f12.trans f3).trans (frR rfl rfl _)⟩
    have e1 : (kC.res.toState t2).getReg .x19 = BitVec.ofNat 64 o.lf := h19
    have e2 : (kC.res.toState t2).getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := b23
    rw [Result.toState_getReg]
    simp only [kD.res, RegFile.get, E.eval, BinOp.eval, e1, e2]
    have hdv : o.lf / 2 ^ (roundL o.r - 1 - d) ≤ o.lf := Nat.div_le_self _ _
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shr_nat _ (by omega), xor1_nat (by omega)]; rfl

theorem mid_run {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcH 55) (hd : d < roundL o.r) (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) :
    ∃ t, Steps emuSignImage s 2 2 t ∧ t.pc = pcH 57 ∧ t.getReg .x22 = BitVec.ofNat 64 (2 ^ d) ∧
      t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x22, .x27] [] s t := by
  have h2 := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨mA.res.toState s, hblk mA (by decide) hpc trivial, rfl, ?_, rfl, frR rfl rfl _⟩
  ev [mA.res, h22]; rw [shr_nat _ (by omega), pow_succ]; simp

/-- Level 0: load the top pair into `(a2..a4)` and `(a5..a7)` and jump to `pcH 78` (`bbo_mC`). -/
theorem mC_run {a nd : Node} (hpc : s.pc = pcH 57)
    (h24 : s.getReg .x24 = 0#64) (h27 : s.getReg .x27 = 0#64) (ha : Nd s 0x5c400 a) (hn : Nd s 0x5c420 nd) :
    ∃ t, Steps emuSignImage s 13 13 t ∧ t.pc = pcH 78 ∧ NodeRegs t .x12 .x13 .x14 a ∧ NodeRegs t .x15 .x16 .x17 nd ∧
      Fr cClob [] s t := by
  have run := hblk pA (by decide) hpc trivial
  let u := pA.res.toState s
  have loads := searchStep ownerLoad (by decide) (s := u) rfl (by
    ev [u, ownerLoad.res, pA.res, h27]
    repeat' apply And.intro
    all_goals exact av8 (by decide) (by decide))
  let v := ownerLoad.res.toState u
  have test := hblk pTest (by decide) (s := v) (by ev [v, u, ownerLoad.res, pA.res]; decide) trivial
  let z := pTest.res.toState v
  have go : z.pc = pcH 78 := by ev [z, pTest.res, v, ownerLoad.res, u, pA.res, h24, beq_iff_eq, if_true]; rfl
  have fa : Fr cClob [] s u := frR rfl rfl _
  have fb : Fr cClob [] u v := frR rfl rfl _
  have ft : Fr cClob [] v z := frR rfl rfl _
  refine ⟨z, (run.trans loads).trans test, go, ?_, ?_, (fa.trans fb).trans ft⟩
  · refine ⟨?_, ?_, ?_⟩ <;> ev [z, pTest.res, v, ownerLoad.res, u, pA.res, h27, Result.toState_getMem, memEval]
    exacts [ha.1, ha.2.1, ha.2.2]
  · refine ⟨?_, ?_, ?_⟩ <;> ev [z, pTest.res, v, ownerLoad.res, u, pA.res, h27, Result.toState_getMem, memEval]
    exacts [hn.1, hn.2.1, hn.2.2]

theorem qA_run {n : Nat} (hpc : s.pc = pcH 76) (h23 : s.getReg .x23 = BitVec.ofNat 64 n) :
    ∃ t, Steps emuSignImage s 2 2 t ∧ t.pc = pcH 8 ∧ t.getReg .x23 = BitVec.ofNat 64 (n + 1) ∧ Fr [.x23] [] s t :=
  ⟨qA.res.toState s, hblk qA (by decide) hpc trivial, rfl, by ev [qA.res, h23, bv_ofNat_add], frR rfl rfl _⟩

/-- Cost of `d` levels of `climb`. -/
def climbK (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 10 + ((2 ^ (d + 1) * (58 + 23 * cap r d) + 52) + (4 + (2 ^ d * 72 + (12 + climbK r d))))
def climbB (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * cap r d + ((if d = 0 then 0 else 2 ^ d) + climbB r d)

/-- What `d` levels of `climb` may write. -/
def climbW (o : Own) (d : Nat) : List (Nat × Nat) :=
  [hbR, (0x5c200, 0x5c600), (o.F + 128, o.F + 136), if o.act then (o.slot 0, o.slot 0 + 32 * d) else hbR]

/-- State arriving at `pcH 78` (`bbo_mC`). -/
structure TopAt (o : Own) (s t : MachineState) (d : Nat) (x : List Node × List Node) : Prop where
  pc : t.pc = pcH 78
  fr : Fr cClob (climbW o d) s t
  left : NodeRegs t .x12 .x13 .x14 (x.1.getD 0 0)
  right : NodeRegs t .x15 .x16 .x17 (x.1.getD 1 0)
  len : x.2.length = d
  eds : o.act → ∀ e < d, Nd t (o.slot e) (x.2.getD e 0)

theorem slot_eq (o : Own) (d : Nat) : o.slot d = o.slot 0 + 32 * d := by unfold Own.slot slotA; omega

theorem getD_fst (ch : List (Node × Node)) (j : Nat) : (ch.map Prod.fst).getD j 0 = (ch.getD j 0).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ch[j]? <;> rfl

theorem subW1 (o : Own) (d : Nat) : Sub (endR :: edR o d) (climbW o (d + 1)) := by
  intro r hr
  simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(0x5c200, 0x5c600), by simp [climbW], by simp, by simp⟩
  · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨(o.F + 128, o.F + 136), by simp [climbW], le_rfl, le_rfl⟩
  · have := slot_eq o d
    cases h : o.act
    · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
    · exact ⟨(o.slot 0, o.slot 0 + 32 * (d + 1)), by simp [climbW, h], by simp only [if_true]; omega, by simp only [if_true]; omega⟩

theorem subW2 (o : Own) (d : Nat) : Sub (climbW o d) (climbW o (d + 1)) := by
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨(o.F + 128, o.F + 136), by simp [climbW], le_rfl, le_rfl⟩
  · cases h : o.act
    · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
    · exact ⟨(o.slot 0, o.slot 0 + 32 * (d + 1)), by simp [climbW, h], by simp, by simp only [if_true]; omega⟩

theorem slot_out {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : ∀ r ∈ climbW o d, o.slot d + 24 ≤ r.1 ∨ r.2 ≤ o.slot d := by
  have h1 := ok.slot_le hd; have h2 := slot_eq o d; have h3 := ok.F0
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · right; simp only; omega
  · left; simp only; omega
  · left; simp only; omega
  · right; split <;> simp only <;> omega

theorem climb_step {o : Own} (ok : o.Ok) (d : Nat)
    (ih : ∀ e, d = e + 1 → ∀ (cur : List Node) (s : MachineState), s.pc = pcH 8 → Ctx o s →
      s.getReg .x22 = BitVec.ofNat 64 (2 ^ d) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - d) → (Arr s 0x5c200 (2 ^ d) fun j => cur.getD j 0) →
      Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds d cur) (climbK o.r d) (climbB o.r d) fun t x => TopAt o s t d x)
    (cur : List Node) (hd : d < roundL o.r) (hpc : s.pc = pcH 8) (c : Ctx o s)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x := by
  have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1
  have hL := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  have hW1 := subW1 o d
  have hW0 : Sub [] (climbW o (d + 1)) := by simp [Sub]
  have hW3 : Sub [hbR, (0x5c200, 0x5c400)] (climbW o (d + 1)) := by simp [Sub, climbW]
  have hcw : Sub (endR :: edR o d) (cWr o) := by
    intro r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], by simp, by simp⟩
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 128, o.F + 136), by simp [cWr], le_rfl, le_rfl⟩
    · split
      · exact ⟨(0x2000, 0x2600), by simp [cWr], by simp only; omega, by simp only; omega⟩
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a24, a25, a26, a27, f1⟩ := level_start ok hpc c hd h23
  have C1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  rw [ftsClimbM]
  refine (Run.steps s1 hk1 (Run.bind (chains_run ok p1 C1 hd ((f1.1 _ (by decide)).trans h22) a24 a25 a26 a27 (hcur.frame f1.2 (by omega) (by simp)))
    (K' := 4 + (2 ^ d * 72 + (12 + climbK o.r d))) (B' := (if d = 0 then 0 else 2 ^ d) + climbB o.r d) fun t2 ch h2 => ?_)).mono (by rw [climbK]; omega) le_rfl fun _ _ h => h
  obtain ⟨_, p2, f2, e2, ed2⟩ := h2
  have C2 : Ctx o t2 := C1.frame ok f2 (by decide) hcw
  obtain ⟨t3, s3, p3, b22, b27, f3⟩ := mid_run ok p2 hd (by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact h22)
  have C3 : Ctx o t3 := C2.frame ok f3 (by decide) (by simp [Sub])
  have F3 : Fr cClob (climbW o (d + 1)) s t3 := ((f1.weaken (by decide) hW0).trans (f2.weaken (by decide) hW1)).trans (f3.weaken (by decide) hW0)
  have ed3 : o.act → Nd t3 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => (ed2 h).frame f3.2 (by omega) (by simp)
  have e3 : Arr t3 0x5c400 (2 ^ (d + 1)) fun j => (ch.map Prod.fst).getD j 0 := fun j hj => by
    simp only [getD_fst]; exact (e2.frame f3.2 (by omega) (by simp)) j hj
  refine (Run.steps s3 le_rfl ?_).mono (K := 2 + (2 ^ d * 72 + (12 + climbK o.r d))) (by omega) le_rfl fun _ _ h => h
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · obtain ⟨t4, s4, p4, nL, nR, f4⟩ := mC_run p3
      (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24) b27 (e3 0 (by decide)) (e3 1 (by decide))
    simp only [if_true, pure_bind, ftsClimbM, List.nil_append]
    refine (Run.steps s4 le_rfl (Run.ret ⟨p4, F3.trans (f4.weaken (fun _ h => h) hW0), nL, nR, rfl, fun ha e he => ?_⟩)).mono
      (by omega) (Nat.zero_le _) fun _ _ h => h
    obtain rfl : e = 0 := by omega
    exact (ed3 ha).frame f4.2 (by omega) (by simp)
  · have h0 : d ≠ 0 := by omega
    simp only [if_neg h0]
    refine (Run.bind (nodes_run ok p3 C3 hd hpos b22 (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24) b27 e3) (K' := 12 + climbK o.r d) (B' := climbB o.r d)
      fun t4 nxt h4 => ?_).mono le_rfl (by omega) fun _ _ h => h
    obtain ⟨_, p4, f4, e4⟩ := h4
    have C4 : Ctx o t4 := C3.frame ok f4 (by decide) (by simp [Sub, cWr])
    obtain ⟨t5, s5, p5, a23, f5⟩ := qA_run p4 (by rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h23)
    rw [show roundL o.r - 1 - d + 1 = roundL o.r - d by omega] at a23
    have C5 : Ctx o t5 := C4.frame ok f5 (by decide) (by simp [Sub])
    have F5 : Fr cClob (climbW o (d + 1)) s t5 := (F3.trans (f4.weaken (by decide) hW3)).trans (f5.weaken (by decide) hW0)
    have ed5 : o.act → Nd t5 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => ((ed3 h).frame f4.2 (by omega) (by simp; omega)).frame f5.2 (by omega) (by simp)
    have e5 := e4.frame f5.2 (by omega) (by simp)
    refine (Run.steps s5 le_rfl (Run.bind (ih (d - 1) (by omega) nxt t5 p5 C5 (by rw [f5.1 _ (by decide), f4.1 _ (by decide)]; exact b22) a23 e5) (K' := 0) (B' := 0)
      fun t6 x h6 => Run.ret ?_)).mono (by omega) le_rfl fun _ _ h => h
    refine ⟨h6.pc, F5.trans (h6.fr.weaken (fun _ h => h) (subW2 o d)), h6.left, h6.right, by simp [h6.len], fun ha e he => ?_⟩
    simp only [getD_push, h6.len]
    rcases (show e < d ∨ e = d by omega) with h | rfl
    · rw [if_pos h]; exact h6.eds ha e h
    · rw [if_neg (by omega), if_pos rfl]
      exact (ed5 ha).frame h6.fr.2 (by omega) (slot_out ok hd)

theorem climb_run {o : Own} (ok : o.Ok) : ∀ (d : Nat) (cur : List Node) (s : MachineState), d < roundL o.r → s.pc = pcH 8 → Ctx o s →
    s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) → (Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) →
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x
  | 0, cur, _, hd, hpc, c, h22, h23, hcur => climb_step ok 0 (fun e he => by omega) cur hd hpc c h22 h23 hcur
  | d + 1, cur, _, hd, hpc, c, h22, h23, hcur => climb_step ok (d + 1) (fun e he cur s hpc c h22 h23 hcur => by
      refine climb_run ok d cur s (by omega) hpc c h22 ?_ hcur
      rw [h23]; congr 1; omega) cur hd hpc c h22 h23 hcur

/-! ### `bbo_prol`, `end_hot_run`, `nat_bbo_hot_run` (`SimRun emuSignImage`) -/

theorem sub_neg8 (F : Nat) (hF : 16 ≤ F) (hFhi : F < 2 ^ 64) :
    BitVec.ofNat 64 F + 18446744073709551608#64 = BitVec.ofNat 64 (F - 8) ∧
    BitVec.ofNat 64 F + 18446744073709551600#64 = BitVec.ofNat 64 (F - 16) := by
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hFhi, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    change (F + 18446744073709551608) % 18446744073709551616 = F - 8; omega
  · rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hFhi, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    change (F + 18446744073709551600) % 18446744073709551616 = F - 16; omega

/-- `bbo_mC` (`hot[78..85]`) + `nat_bbo_ret` (`0x190c`, `4w`) = `11` steps: writes both top nodes, restores `x1` & `x8`, returns. -/
theorem end_hot_run {u : MachineState} {F dst : Nat} {ndL ndR : Node} {ra0 s00 : Word}
    (hpc : u.pc = pcH 78) (hF8 : F % 8 = 0) (hF0 : 0x200000 ≤ F) (hF1 : F + 144 ≤ 0x1000000)
    (hd8 : dst % 8 = 0) (hd0 : 0xa0000 ≤ dst) (hd1 : dst + 64 ≤ 0xb0000)
    (h2 : u.getReg .x2 = BitVec.ofNat 64 F)
    (hout : u.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 dst)
    (hra : u.getMem (BitVec.ofNat 64 (F - 8)) = ra0)
    (hs0 : u.getMem (BitVec.ofNat 64 (F - 16)) = s00)
    (hL : NodeRegs u .x12 .x13 .x14 ndL) (hR : NodeRegs u .x15 .x16 .x17 ndR) :
    ∃ t, Steps emuSignImage u 11 11 t ∧ t.pc = ra0 &&& ~~~1#64 ∧
      t.getReg .x8 = s00 ∧ t.getReg .x9 = u.getReg .x9 ∧ t.getReg .x20 = u.getReg .x20 ∧
      Nd t dst ndL ∧ Nd t (dst + 32) ndR ∧ MemEqOutside [(dst, dst + 64)] u t := by
  obtain ⟨hn8, hn16⟩ := sub_neg8 F (by omega) (by omega)
  have st1 := hblk bboMc (by decide) hpc (by
    ev [bboMc.res, h2, hout, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  set v := bboMc.res.toState u with hv
  have hvpc : v.pc = NAT_PC_nat_bbo_ret := rfl
  have hvr : RegsPreserved [.x5, .x6, .x7, .x29] u v := SymState.regsPreserved rfl u _
  have hv2 : v.getReg .x2 = BitVec.ofNat 64 F := (hvr .x2 (by decide)).trans h2
  have hv29 : v.getReg .x29 = BitVec.ofNat 64 dst := by ev [hv, bboMc.res, h2, hout, bv_ofNat_add]
  have hv14 : v.getReg .x14 = BitVec.ofNat 64 (nodeHiBit ndL) := (hvr .x14 (by decide)).trans hL.2.2
  have hv9 : v.getReg .x9 = u.getReg .x9 := hvr .x9 (by decide)
  have hv20 : v.getReg .x20 = u.getReg .x20 := hvr .x20 (by decide)
  have hv_mem : ∀ a, v.getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then nodeLo1 ndL
      else if a = BitVec.ofNat 64 dst then nodeLo0 ndL
      else if a = BitVec.ofNat 64 (dst + 48) then BitVec.ofNat 64 (nodeHiBit ndR)
      else if a = BitVec.ofNat 64 (dst + 40) then nodeLo1 ndR
      else if a = BitVec.ofNat 64 (dst + 32) then nodeLo0 ndR
      else u.getMem a := fun a => by
    simp only [hv, Result.toState_getMem, bboMc.res, memEval, Addr.eval, E.eval, BinOp.eval, RegFile.get,
      h2, hout, bv_ofNat_add, BitVec.add_zero, hL.1, hL.2.1, hR.1, hR.2.1, hR.2.2]
  clear_value v
  have hne_dst : ∀ k < 64, ∀ a : Nat, 0x100000 ≤ a → a < 0x1000000 → BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (dst + k) := fun k hk a ha1 ha2 heq => by
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have hv_ra : v.getMem (BitVec.ofNat 64 (F - 8)) = ra0 := by
    rw [hv_mem, if_neg (hne_dst 8 (by decide) _ (by omega) (by omega)),
        if_neg (by simpa using hne_dst 0 (by decide) _ (by omega) (by omega)),
        if_neg (hne_dst 48 (by decide) _ (by omega) (by omega)),
        if_neg (hne_dst 40 (by decide) _ (by omega) (by omega)),
        if_neg (hne_dst 32 (by decide) _ (by omega) (by omega))]
    exact hra
  have hv_s0 : v.getMem (BitVec.ofNat 64 (F - 16)) = s00 := by
    rw [hv_mem, if_neg (hne_dst 8 (by decide) _ (by omega) (by omega)),
        if_neg (by simpa using hne_dst 0 (by decide) _ (by omega) (by omega)),
        if_neg (hne_dst 48 (by decide) _ (by omega) (by omega)),
        if_neg (hne_dst 40 (by decide) _ (by omega) (by omega)),
        if_neg (hne_dst 32 (by decide) _ (by omega) (by omega))]
    exact hs0
  have st2 := symRun_sound natBboRet codeAt_NAT_nat_bbo_ret v hvpc (by
    ev [natBboRet.res, hv2, hv29, hn8, hn16, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | exact av8 (by omega) (by omega) | (rw [ne_eq, ofNat_inj (by omega) (by omega)]; omega))
  set t := natBboRet.res.toState v with ht
  have htr : RegsPreserved [.x1, .x8] v t := SymState.regsPreserved rfl v _
  have ht_pc : t.pc = ra0 &&& ~~~1#64 := by ev [ht, natBboRet.res, hv2, hn8, hv_ra]; rfl
  have ht_8 : t.getReg .x8 = s00 := by ev [ht, natBboRet.res, hv2, hn16, hv_s0]
  have ht_9 : t.getReg .x9 = u.getReg .x9 := (htr .x9 (by decide)).trans hv9
  have ht_20 : t.getReg .x20 = u.getReg .x20 := (htr .x20 (by decide)).trans hv20
  have ht_mem : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (dst + 16) then BitVec.ofNat 64 (nodeHiBit ndL) else v.getMem a := fun a => by
    simp only [ht, Result.toState_getMem, natBboRet.res, memEval, Addr.eval, E.eval, BinOp.eval, RegFile.get, hv29, hv14, bv_ofNat_add]
  clear_value t
  have hne : ∀ a b : Nat, a < 64 → b < 64 → a ≠ b → BitVec.ofNat 64 (dst + a) ≠ BitVec.ofNat 64 (dst + b) := fun a b ha hb hneq heq => by
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  refine ⟨t, st1.trans st2, ht_pc, ht_8, ht_9, ht_20, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
  · rw [ht_mem, if_neg (by simpa using hne 0 16 (by decide) (by decide) (by decide)), hv_mem,
        if_neg (by simpa using hne 0 8 (by decide) (by decide) (by decide)), if_pos rfl]
  · rw [ht_mem, if_neg (hne 8 16 (by decide) (by decide) (by decide)), hv_mem, if_pos rfl]
  · rw [ht_mem, if_pos rfl]
  · rw [ht_mem, if_neg (hne 32 16 (by decide) (by decide) (by decide)), hv_mem,
        if_neg (hne 32 8 (by decide) (by decide) (by decide)), if_neg (by simpa using hne 32 0 (by decide) (by decide) (by decide)),
        if_neg (hne 32 48 (by decide) (by decide) (by decide)), if_neg (hne 32 40 (by decide) (by decide) (by decide)), if_pos rfl]
  · rw [ht_mem, if_neg (hne 40 16 (by decide) (by decide) (by decide)), hv_mem,
        if_neg (hne 40 8 (by decide) (by decide) (by decide)), if_neg (by simpa using hne 40 0 (by decide) (by decide) (by decide)),
        if_neg (hne 40 48 (by decide) (by decide) (by decide)), if_pos rfl]
  · rw [ht_mem, if_neg (hne 48 16 (by decide) (by decide) (by decide)), hv_mem,
        if_neg (hne 48 8 (by decide) (by decide) (by decide)), if_neg (by simpa using hne 48 0 (by decide) (by decide) (by decide)), if_pos rfl]
  · have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hna : ∀ k < 64, a ≠ BitVec.ofNat 64 (dst + k) := fun k hk eq => by
      rw [eq, bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    rw [ht_mem, if_neg (hna 16 (by decide)), hv_mem,
        if_neg (hna 8 (by decide)), if_neg (by simpa using hna 0 (by decide)),
        if_neg (hna 48 (by decide)), if_neg (hna 40 (by decide)), if_neg (hna 32 (by decide))]

/-- Memory ranges written by `NAT_CODE_bbo_hot`. -/
def hotW (o : Own) : List (Nat × Nat) :=
  [hbR, (0x5c200, 0x5c600), (o.dst, o.dst + 64), (o.F - 16, o.F), (o.F + 128, o.F + 136)] ++
    if o.act then [(o.slot 0, o.slot 0 + 32 * roundL o.r)] else []

/-- Own native steps/cycles of `NAT_CODE_bbo_hot` for round `r`. -/
def hotK (r : Nat) : Nat :=
  19 + climbK r (roundL r)

/-- Complete native spec of `NAT_CODE_bbo_hot` (`85w` @ `NAT_PC_bbo_hot`). -/
theorem nat_bbo_hot_run {o : Own} {cur : List Node}
    (ok : o.Ok) (hpc : s.pc = NAT_PC_bbo_hot)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 o.F)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 o.r)
    (h12 : s.getReg .x12 = if o.act then BitVec.ofNat 64 o.lf else -1)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (roundL o.r))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (2 ^ roundL o.r))
    (hout : s.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst)
    (hrowP : s.getMem (BitVec.ofNat 64 (o.F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * o.r))
    (hword1 : s.getMem (BitVec.ofNat 64 (o.F + 120)) = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow))
    (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r)
    (hdig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0))
    (hpre : Arr s 0x5c200 (2 ^ roundL o.r) fun j => cur.getD j 0) :
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (roundL o.r) cur) (hotK o.r) (climbB o.r (roundL o.r)) (fun t x =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x20 = s.getReg .x20 ∧
      MemEqOutside (hotW o) s t ∧
      Nd t o.dst (x.1.getD 0 0) ∧ Nd t (o.dst + 32) (x.1.getD 1 0) ∧
      x.2.length = roundL o.r ∧ (o.act → ∀ d < roundL o.r, Nd t (o.slot d) (x.2.getD d 0))) := by
  have h1 := ok.r; have hF8 := ok.F8; have hF0 := ok.F0; have hF1 := ok.F1
  have hd8 := ok.d8; have hd0 := ok.d0; have hd1 := ok.d1
  have hL := shape o.r ok.r
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  obtain ⟨hn8, hn16⟩ := sub_neg8 o.F (by omega) (by omega)
  have hsp1 : s.pc = pcH 0 := by rw [hpc]; unfold pcH; simp
  have stP := hblk bboProl (by decide) hsp1 (by
    ev [bboProl.res, h2, hn8, hn16]
    exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega)⟩)
  set t1 := bboProl.res.toState s with ht1
  have hm1_eq : ∀ a, t1.getMem a =
      if a = BitVec.ofNat 64 (o.F - 16) then s.getReg .x8
      else if a = BitVec.ofNat 64 (o.F - 8) then s.getReg .x1
      else s.getMem a := fun a => by
    simp only [ht1, Result.toState_getMem, bboProl.res, memEval, Addr.eval, E.eval, BinOp.eval, RegFile.get, h2, hn8, hn16]
  have hm1_out : MemEqOutside [(o.F - 16, o.F)] s t1 := fun a ha => by
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hne : ∀ k, k = 8 ∨ k = 16 → a ≠ BitVec.ofNat 64 (o.F - k) := fun k hk eq => by
      rw [eq, bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    rw [hm1_eq, if_neg (hne 16 (Or.inr rfl)), if_neg (hne 8 (Or.inl rfl))]
  have ht1_ra : t1.getMem (BitVec.ofNat 64 (o.F - 8)) = s.getReg .x1 := by
    rw [hm1_eq, if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_pos rfl]
  have ht1_s0 : t1.getMem (BitVec.ofNat 64 (o.F - 16)) = s.getReg .x8 := by rw [hm1_eq, if_pos rfl]
  have ht1_ctx : Ctx o t1 := by
    have hkeep : ∀ a, a < 2 ^ 64 → (a < o.F - 16 ∨ o.F ≤ a) → t1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h =>
      mem_nat hm1_out ha (by simp only [List.mem_singleton, forall_eq]; omega)
    exact ⟨h2, h10, h12, h14,
      (hkeep _ (by omega) (Or.inr (by omega))).trans hout,
      (hkeep _ (by omega) (Or.inr (by omega))).trans hrowP,
      (hkeep _ (by omega) (Or.inr (by omega))).trans hword1,
      (hkeep _ (by omega) (Or.inr (by omega))).trans hrow,
      fun d hd => (hkeep _ (by omega) (Or.inl (by omega))).trans (hdig d hd)⟩
  have ht1_9 : t1.getReg .x9 = s.getReg .x9 := rfl
  have ht1_20 : t1.getReg .x20 = s.getReg .x20 := rfl
  have ht1_25 : t1.getReg .x25 = BitVec.ofNat 64 (2 ^ roundL o.r) := h16
  have harr1 : Arr t1 0x5c200 (2 ^ roundL o.r) (fun j => cur.getD j 0) :=
    hpre.frame hm1_out (by have := Nat.pow_le_pow_right (n := 2) (by decide) hL.1; omega)
      (by simp only [List.mem_singleton, forall_eq]; have := Nat.pow_le_pow_right (n := 2) (by decide) hL.1; omega)
  have st3 := hblk iB (by decide) (s := t1) rfl trivial
  set t3 := iB.res.toState t1 with ht3
  have f13 : Fr [.x22, .x23] [] t1 t3 := frR rfl rfl _
  have C3 : Ctx o t3 := ht1_ctx.frame ok f13 (by decide) (by simp [Sub])
  obtain ⟨d, hd⟩ : ∃ d, roundL o.r = d + 1 := ⟨roundL o.r - 1, by omega⟩
  have hcl := climb_run ok d cur t3 (by omega) rfl C3
    (by rw [← hd]; exact ht1_25) (by rw [show roundL o.r - 1 - d = 0 by omega]; rfl)
    (by rw [← hd]; exact harr1)
  rw [← hd] at hcl
  exact (Run.steps stP le_rfl (Run.steps st3 le_rfl (Run.andThen (c := 11) hcl (fun t4 x h4 => by
    have h4_2 : t4.getReg .x2 = BitVec.ofNat 64 o.F := (h4.fr.1 .x2 (by decide)).trans C3.x2
    have hcl_out : ∀ a, o.F - 16 ≤ a → a < o.F + 128 → ∀ r ∈ climbW o (roundL o.r), a < r.1 ∨ r.2 ≤ a := fun a ha1 ha2 r hr => by
      simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · right; simp [hbR]; omega
      · right; omega
      · left; omega
      · split_ifs
        · right; unfold Own.slot slotA; have := hL.2.2.2.1; omega
        · right; simp [hbR]; omega
    have h4_out : t4.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst :=
      (mem_nat h4.fr.2 (by omega) (hcl_out _ (by omega) (by omega))).trans C3.out
    have h4_save : ∀ a, o.F - 16 ≤ a → a < o.F → t4.getMem (BitVec.ofNat 64 a) = t1.getMem (BitVec.ofNat 64 a) := fun a ha1 ha2 =>
      mem_nat h4.fr.2 (by omega) (hcl_out _ ha1 (by omega))
    obtain ⟨t5, st5, p5, r8, r9, r20, nL, nR, m45⟩ := end_hot_run h4.pc hF8 hF0 (by omega) hd8 hd0 hd1 h4_2 h4_out
      ((h4_save _ (by omega) (by omega)).trans ht1_ra) ((h4_save _ (by omega) (by omega)).trans ht1_s0) h4.left h4.right
    have hsub1 : Sub [(o.F - 16, o.F)] (hotW o) := by
      simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨(o.F - 16, o.F), by simp [hotW], le_rfl, le_rfl⟩
    have hsub3 : Sub (climbW o (roundL o.r)) (hotW o) := by
      intro r hr
      simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨hbR, by simp [hotW], le_rfl, le_rfl⟩
      · exact ⟨(0x5c200, 0x5c600), by simp [hotW], le_rfl, le_rfl⟩
      · exact ⟨(o.F + 128, o.F + 136), by simp [hotW], le_rfl, le_rfl⟩
      · by_cases hact : o.act
        · simp only [hact, if_true]; exact ⟨(o.slot 0, o.slot 0 + 32 * roundL o.r), by simp [hotW, hact], le_rfl, le_rfl⟩
        · simp only [hact, Bool.false_eq_true, if_false]; exact ⟨hbR, by simp [hotW], le_rfl, le_rfl⟩
    have hsub4 : Sub [(o.dst, o.dst + 64)] (hotW o) := by
      simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨(o.dst, o.dst + 64), by simp [hotW], le_rfl, le_rfl⟩
    have hm_all : MemEqOutside (hotW o) s t5 :=
      ((hm1_out.mono fun a ha r hr => by obtain ⟨r', h1, h2, h3⟩ := hsub1 r hr; have := ha r' h1; omega).trans
        (h4.fr.2.mono fun a ha r hr => by obtain ⟨r', h1, h2, h3⟩ := hsub3 r hr; have := ha r' h1; omega)).trans
        (m45.mono fun a ha r hr => by obtain ⟨r', h1, h2, h3⟩ := hsub4 r hr; have := ha r' h1; omega)
    refine ⟨t5, 11, le_rfl, st5, p5, r8, r9.trans ((h4.fr.1 .x9 (by decide)).trans ht1_9),
      r20.trans ((h4.fr.1 .x20 (by decide)).trans ht1_20), hm_all, nL, nR, h4.len, fun ha d hd' => ?_⟩
    have hsl := ok.slot_le hd'
    exact (h4.eds ha d hd').frame m45 (by omega) (by simp only [List.mem_singleton, forall_eq]; omega))))).mono
    (by unfold hotK; simp only [bboProl.res, iB.res]; omega) le_rfl fun _ _ h => h

/-! ### Part 2: `HybRun` bridge for `NAT_CODE_bbo_hot` (`idx = 1834`, `0x2ca8#64`) -/

theorem hyb_bbo_hot {o : Own} {cur : List Node}
    (g : MachineState) (ok : o.Ok) (hFvm : VM_HI + 16 ≤ o.F) (hpc : g.pc = 0x2ca8#64)
    (h2 : g.getReg .x2 = BitVec.ofNat 64 o.F)
    (h10 : g.getReg .x10 = BitVec.ofNat 64 o.r)
    (h12 : g.getReg .x12 = if o.act then BitVec.ofNat 64 o.lf else -1)
    (h14 : g.getReg .x14 = BitVec.ofNat 64 (roundL o.r))
    (h16 : g.getReg .x16 = BitVec.ofNat 64 (2 ^ roundL o.r))
    (hout : g.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst)
    (hrowP : g.getMem (BitVec.ofNat 64 (o.F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * o.r))
    (hword1 : g.getMem (BitVec.ofNat 64 (o.F + 120)) = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow))
    (hrow : g.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r)
    (hdig : ∀ d < (caps o.r).length, g.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0))
    (hpre : Arr g 0x5c200 (2 ^ roundL o.r) fun j => cur.getD j 0) :
    HybRun g (ftsClimbM o.pos o.r o.ow o.lf o.ds (roundL o.r) cur) (42 + hotK o.r + 18) (fun t x c =>
      Ret g t callerClob (hotW o) ∧
      Nd t o.dst (x.1.getD 0 0) ∧ Nd t (o.dst + 32) (x.1.getD 1 0) ∧
      x.2.length = roundL o.r ∧ (o.act → ∀ d < roundL o.r, Nd t (o.slot d) (x.2.getD d 0)) ∧
      Cost c (hotK o.r + 60) (climbB o.r (roundL o.r))) :=
  HybRun.of_nat_sim (idx := 1834) (npc := NAT_PC_bbo_hot) (m := hotK o.r)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have h1 := ok.r; have hF0 := ok.F0; have hF1 := ok.F1; have hd0 := ok.d0; have hd1 := ok.d1
      have hL := shape o.r ok.r
      have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
      have hsf : ∀ a : Word, SafeWord a → h_nat.getMem a = g.getMem a := fun a ha => h_nat_mem_safe' hm0 hmem ha
      have hsf_hi : ∀ a : Nat, VM_HI ≤ a → a < MEMORY_BYTES → SafeWord (BitVec.ofNat 64 a) := fun a h1 h2 =>
        Or.inr (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at h2; omega)]; exact h1)
      have hsf_lo : ∀ a : Nat, a + 8 ≤ VM_LO → SafeWord (BitVec.ofNat 64 a) := fun a h =>
        Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at h; omega)]; omega)
      have hnd_lift : ∀ {a : Nat} {nd : Node}, a + 24 ≤ VM_LO → Nd g a nd → Nd h_nat a nd := fun {a nd} hlo hn =>
        ⟨(hsf _ (hsf_lo a (by omega))).trans hn.1,
         (hsf _ (hsf_lo (a + 8) (by omega))).trans hn.2.1,
         (hsf _ (hsf_lo (a + 16) (by omega))).trans hn.2.2⟩
      have hrun := nat_bbo_hot_run (s := h_nat) (o := o) (cur := cur) ok hnpc
        ((hregs .x2 (by decide)).trans h2) ((hregs .x10 (by decide)).trans h10)
        ((hregs .x12 (by decide)).trans h12) ((hregs .x14 (by decide)).trans h14)
        ((hregs .x16 (by decide)).trans h16)
        ((hsf _ (hsf_hi _ (by omega) (by unfold MEMORY_BYTES; omega))).trans hout)
        ((hsf _ (hsf_hi _ (by omega) (by unfold MEMORY_BYTES; omega))).trans hrowP)
        ((hsf _ (hsf_hi _ (by omega) (by unfold MEMORY_BYTES; omega))).trans hword1)
        ((hsf _ (hsf_hi _ (by unfold VM_HI; omega) (by unfold MEMORY_BYTES; omega))).trans hrow)
        (fun d hd => (hsf _ (hsf_lo _ (by unfold VM_LO; omega))).trans (hdig d hd))
        (fun j hj => hnd_lift (by have := Nat.pow_le_pow_right (n := 2) (by decide) hL.1; unfold VM_LO; omega) (hpre j hj))
      refine hrun.conseq le_rfl fun h_ret x k ⟨⟨hp, r8, r9, r20, hrm, nL, nR, hlen, heds⟩, hkc, hkb⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hp.trans (by rw [hx1]; decide)
      have hvm := memEqOutside_vm_safe' hrm (fun rng hr => by
        rcases List.mem_append.mp hr with hr | hr
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · left; unfold hbR VM_LO; decide
          · left; unfold VM_LO; decide
          · left; unfold VM_LO; omega
          · right; omega
          · right; omega
        · split_ifs at hr
          · rw [List.mem_singleton] at hr; subst hr
            left; unfold Own.slot slotA VM_LO; have := hL.2.2.2.1; omega
          · exact absurd hr List.not_mem_nil)
      have hnd_post : ∀ {a : Nat} {nd : Node}, a + 24 ≤ VM_LO → Nd h_ret a nd → Nd (natPostGuest g h_ret) a nd := fun {a nd} hlo hn =>
        ⟨(natPostGuest_getMem_safe (hsf_lo a (by omega))).trans hn.1,
         (natPostGuest_getMem_safe (hsf_lo (a + 8) (by omega))).trans hn.2.1,
         (natPostGuest_getMem_safe (hsf_lo (a + 16) (by omega))).trans hn.2.2⟩
      have hret_g : Ret g (natPostGuest g h_ret) callerClob (hotW o) := by
        refine ⟨natPostGuest_pc g h_ret, fun r hr => ?_, fun a ha => ?_⟩
        · exact natPostGuest_getReg_keep (by intro hcl; exact hr (by revert hcl; cases r <;> decide))
        · by_cases hsa : SafeWord a
          · rw [natPostGuest_getMem_safe hsa, hrm a ha, hmem a, hm0.memH a hsa]
          · exact natPostGuest_getMem_unsafe hsa
      refine ⟨hpc_ret, r8.trans hs0, r9.trans hs1, r20.trans hs4, hvm, fun ke hke =>
        ⟨hret_g, hnd_post (by unfold VM_LO; omega) nL, hnd_post (by unfold VM_LO; omega) nR, hlen,
         fun ha d hd => hnd_post (by have := (ok.slot_le hd).2.2; unfold VM_LO; omega) (heds ha d hd),
         ⟨by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero]; omega,
          by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero]; exact hkb⟩⟩⟩

/-! ### Part 3: Custom Guest VM `VM_CODE_bbo` (`134w` @ `0x2a8c#64`) -/

/-- `HybRun` with a single bound `K` on host steps and non-oracle host cycles, and at most `B` compressions. -/
def HRun (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (K B : Nat) (P : MachineState → α → Prop) : Prop :=
  HybRun s p K (fun t a c => P t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B)

theorem HRun.mono {α : Type} {p : OracleComp HashSpec α} {K K' B B' : Nat} {P Q : MachineState → α → Prop}
    (h : HRun s p K B P) (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) :
    HRun s p K' B' Q :=
  HybRun.conseq h hK fun t a c hc _ => ⟨hP t a hc.1, by omega, by omega⟩

theorem HRun.ret {α : Type} {a : α} {P : MachineState → α → Prop} (h : P s a) : HRun s (pure a) 0 0 P :=
  (HybRun.ret a).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨h, Nat.zero_le _, le_rfl⟩

theorem HRun.vmSteps {α : Type} {p : OracleComp HashSpec α} {K B k : Nat} {P : MachineState → α → Prop}
    (hs : VmSteps s k k t) (h : HRun t p K B P) : HRun s p (24 * k + K) B P :=
  (HybRun.vm_steps_then hs h).conseq le_rfl fun u a c hc _ => by
    obtain ⟨c0, c', _, hc0c, hc0b, _, ⟨h1, h2, h3⟩, _, rfl⟩ := hc
    exact ⟨h1, by simp only [ExecCost.add, hc0b, Nat.zero_add]; omega, by simp only [ExecCost.add, hc0b, Nat.zero_add]; omega⟩

theorem HRun.bind {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {K K' B B' : Nat}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : HRun s p K B P) (h' : ∀ t a, P t a → HRun t (f a) K' B' Q) : HRun s (p >>= f) (K + K') (B + B') Q :=
  (HybRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K' ∧ c.blocks ≤ B')
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩

theorem HRun.andThen {α : Type} {p : OracleComp HashSpec α} {K B k : Nat} {P Q : MachineState → α → Prop}
    (h : HRun s p K B P) (h' : ∀ t a, P t a → ∃ u, VmSteps t k k u ∧ Q u a) : HRun s p (K + 24 * k) B Q := by
  have h2 : HRun s (p >>= pure) (K + (24 * k + 0)) (B + 0) Q := HRun.bind h fun t a ha => by
    obtain ⟨u, hs, hq⟩ := h' t a ha
    exact HRun.vmSteps hs (HRun.ret hq)
  simpa only [bind_pure, Nat.add_zero] using h2

theorem HRun.seq {α : Type} {f : Nat → OracleComp HashSpec α} {n K B : Nat} (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i < n → as.length = i → Inv i as u → HRun u (f i) K B fun t a => Inv (i + 1) (as ++ [a]) t) (h0 : Inv 0 [] s) :
    HRun s (seqM f n 0) (n * K) (n * B) fun t as => as.length = n ∧ Inv n as t := by
  have key : ∀ m i as u, i + m = n → as.length = i → Inv i as u →
      HRun u (seqM f m i) (m * K) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
    intro m
    induction m with
    | zero => intro i as u hi hl hI; obtain rfl : i = n := by omega
              simp only [Nat.zero_mul]; exact HRun.ret (by simpa using ⟨hl, hI⟩)
    | succ m ih =>
      intro i as u hi hl hI
      have h1 := HRun.bind (h i as u (by omega) hl hI) (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs)) (K' := m * K) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
          have h2 := HRun.bind (ih (i + 1) (as ++ [a]) t (by omega) (by simp [hl]) ha) (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs hb => HRun.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  simpa using key n 0 [] s (by omega) rfl h0

theorem HRun.ghost {X α : Type} [Inhabited X] {p : OracleComp HashSpec X} {g : X → OracleComp HashSpec α} {K B : Nat}
    {P : MachineState → α → Prop} (h : HRun s (p >>= g) K B P) :
    HRun s (p >>= fun x => g x >>= fun a => pure (a, x)) K B (fun t b => P t b.1) :=
  fun h0 hm => run_ghost (h h0 hm)

theorem HRun.chain_full {pos r ow d j e : Nat} {nd : Node} {K B : Nat} {P : MachineState → Node → Prop} (he : e ≤ cap r d)
    (h : HRun s (ftsChainM pos r ow d j 0 (cap r d) nd) K B P) : HRun s (ftsChainSaveM pos r ow d j e nd) K B fun t b => P t b.1 := by
  have e1 := chain_add pos r ow d j (cap r d - e) 0 e nd
  rw [Nat.sub_add_cancel he, Nat.zero_add] at e1
  rw [e1] at h
  exact HRun.ghost h

/-! ### Guest VM block helpers for `VM_CODE_bbo` (`134w` @ `0x2a8c#64`) -/

abbrev pcV (i : Nat) : Word := 0x2a8c#64 + BitVec.ofNat 64 (4 * i)

macro "vm_bbo_block " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun { noAlias := true } ((VM_CODE_bbo.drop $i).take $k) (pcV $i) 40)

theorem vblk {cfg : Config} {f i k : Nat} {r : Result}
    (hr : symRun cfg ((VM_CODE_bbo.drop i).take k) (pcV i) f = some r)
    (hk : i + k ≤ 134) (hpc : s.pc = pcV i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg ((VM_CODE_bbo.drop i).take k) (pcV i) f SymState.init = true := by decide) :
    VmSteps s r.steps r.cycles (r.toState s) := by
  have hlen : VM_CODE_bbo.length = 134 := by decide
  exact symRun_vm_sound hr (vmCodeAt_bbo.sub i k (by omega)) s hpc ho hcs

theorem saf8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) (hs : a + 8 ≤ VM_LO ∨ VM_HI ≤ a) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  safeAccessValid_of_nat _ 8
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hhi)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
    (by unfold SafeWord; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

theorem saf1 {a : Nat} (hhi : a + 1 ≤ 0x1000000) (hs : a + 1 ≤ VM_LO ∨ VM_HI ≤ a) :
    safeAccessValid (BitVec.ofNat 64 a) 1 = true :=
  safeAccessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hhi) (Nat.mod_one _)
    (by unfold SafeWord; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

open Lean.Parser.Tactic in
macro "evV " "[" xs:simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_pc, Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $xs,*])

vm_bbo_block vEnt0 0 2
vm_bbo_block vEnt1 2 18
vm_bbo_block vPrfA 20 18
vm_bbo_block vPrfB 39 4
vm_bbo_block vPrfC 44 1
vm_bbo_block vGHead 45 17
vm_bbo_block vGOpen1 62 4
vm_bbo_block vGOpen2 66 9
vm_bbo_block vGFull 74 1
vm_bbo_block vGCallSt 75 1
vm_bbo_block vGNext 76 2
vm_bbo_block vGDone 78 1
vm_bbo_block vR013 79 7
vm_bbo_block vR213Pre 86 4
vm_bbo_block vR213Step 90 7
vm_bbo_block vR213Next 97 1
vm_bbo_block vR213Done 98 1
vm_bbo_block vR01Pre 99 15
vm_bbo_block vR01Hout 114 1
vm_bbo_block vR01St 115 1
vm_bbo_block vR01Next 116 1
vm_bbo_block vTailPre 117 5
vm_bbo_block vTailJmp 122 1
vm_bbo_block vTailRet 123 3
vm_bbo_block vOwnSt 126 8

/-! ### Saved guest registers (`ra, s0..s8`) -/

def vmSavedL : List (Nat × Reg) :=
  [(0, .x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24)]

def VmSaved (s : MachineState) (F : Nat) (t : MachineState) : Prop :=
  ∀ q ∈ vmSavedL, t.getMem (BitVec.ofNat 64 (F + q.1)) = s.getReg q.2

theorem wrap144 {F n : Nat} (h : 18446744073709551472 ≤ n) (h' : n < 18446744073709551616) :
    BitVec.ofNat 64 (F + 144) + BitVec.ofNat 64 n = BitVec.ofNat 64 (F + (n - 18446744073709551472)) := by
  apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-! ### `vm_ownerStore` (`vm[126..134]`, `8w`) -/

theorem vm_ownerStore_run {j : Nat} {nd : Node} {R : Word}
    (hpc : s.pc = pcV 126) (hj : j < 16)
    (hnd : NodeRegs s .x10 .x11 .x12 nd) (h24 : s.getReg .x24 = BitVec.ofNat 64 j)
    (hR : s.getReg .x1 &&& ~~~1#64 = R) :
    ∃ t, VmSteps s 8 8 t ∧ t.pc = R ∧ t.getReg .x24 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c200 + 32 * j) nd ∧ Fr [.x5, .x6, .x24] [(0x5c200 + 32 * j, 0x5c200 + 32 * j + 24)] s t := by
  have st := vblk vOwnSt (by decide) hpc (by
    evV [vOwnSt.res, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact saf8 (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)))
  have hm := store3 (s := s) (t := vOwnSt.res.toState s) (a := 0x5c200 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by evV [h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by evV [h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by evV [h24, shl_nat, bv_ofNat_add]; congr 1; omega) hnd.1 hnd.2.1 hnd.2.2
  refine ⟨vOwnSt.res.toState s, st, hR, by evV [vOwnSt.res, h24, bv_ofNat_add], hm.1, SymState.regsPreserved rfl s _, hm.2⟩

/-! ### `vm_entry_run` (`vm[0..2]` + `vm_saveTen` + `vm[2..20]`, `31w`) -/

theorem vm_entry_run {o : Own} {src : Nat} (ok : o.Ok) (hFvm : VM_HI + 16 ≤ o.F) (how : o.ow < 512) (hpos_lt : o.pos < 2 ^ 40)
    (hpc : s.pc = pcV 0) (h2 : s.getReg .x2 = BitVec.ofNat 64 (o.F + 144))
    (h10 : s.getReg .x10 = BitVec.ofNat 64 o.r) (h11 : s.getReg .x11 = BitVec.ofNat 64 o.ow)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 src) (h13 : s.getReg .x13 = if o.act then BitVec.ofNat 64 o.lf else -1)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 o.dst)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 o.pos)
    (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r) :
    ∃ t, VmSteps s 31 31 t ∧ t.pc = (if o.r = 14 then pcV 20 else pcV 79) ∧
      t.getReg .x2 = BitVec.ofNat 64 o.F ∧
      t.getReg .x8 = BitVec.ofNat 64 o.r ∧ t.getReg .x9 = BitVec.ofNat 64 o.ow ∧
      t.getReg .x18 = BitVec.ofNat 64 src ∧ t.getReg .x19 = (if o.act then BitVec.ofNat 64 o.lf else -1) ∧
      t.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      (o.r ≠ 14 → t.getReg .x21 = BitVec.ofNat 64 (roundL o.r)) ∧
      t.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst ∧
      t.getMem (BitVec.ofNat 64 (o.F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * o.r) ∧
      t.getMem (BitVec.ofNat 64 (o.F + 120)) = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      VmSaved s o.F t ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21] s t ∧
      MemEqOutside [(o.F, o.F + 128)] s t := by
  have h1 := ok.r; have hF8 := ok.F8; have hF0 := ok.F0; have hF1 := ok.F1
  have st0 := vblk vEnt0 (by decide) hpc trivial
  set u := vEnt0.res.toState s with hu
  have hupc : u.pc = 0x42b8#64 := rfl
  have hu5 : u.getReg .x5 &&& ~~~1#64 = pcV 2 := by evV [hu, vEnt0.res]; decide
  have hu2 : u.getReg .x2 = BitVec.ofNat 64 o.F := by
    evV [hu, vEnt0.res, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, Nat.add_zero]
  have hur : RegsPreserved [.x2, .x5] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  clear_value u
  obtain ⟨v, st1, hvpc, hvr, hvm, hvS⟩ :=
    vm_saveTen_run (s := u) (q := o.F) hupc hF8 (by omega) (by unfold MEMORY_BYTES; omega) hu2
  have hvpc' : v.pc = pcV 2 := hvpc.trans hu5
  have hv2 : v.getReg .x2 = BitVec.ofNat 64 o.F := (hvr .x2 (by simp)).trans hu2
  have hv10 : v.getReg .x10 = BitVec.ofNat 64 o.r := (hvr .x10 (by simp)).trans ((hur .x10 (by decide)).trans h10)
  have hv11 : v.getReg .x11 = BitVec.ofNat 64 o.ow := (hvr .x11 (by simp)).trans ((hur .x11 (by decide)).trans h11)
  have hv12 : v.getReg .x12 = BitVec.ofNat 64 src := (hvr .x12 (by simp)).trans ((hur .x12 (by decide)).trans h12)
  have hv13 : v.getReg .x13 = (if o.act then BitVec.ofNat 64 o.lf else -1) := (hvr .x13 (by simp)).trans ((hur .x13 (by decide)).trans h13)
  have hv14 : v.getReg .x14 = BitVec.ofNat 64 o.dst := (hvr .x14 (by simp)).trans ((hur .x14 (by decide)).trans h14)
  have hvpos : v.getMem 0x10e0#64 = BitVec.ofNat 64 o.pos :=
    (hvm _ (by simp only [List.mem_singleton, forall_eq]; rw [show (0x10e0#64 : Word).toNat = 0x10e0 from rfl]; omega)).trans ((hum _).trans hpos)
  have hvrow : v.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r :=
    (mem_nat hvm (by omega) (by simp only [List.mem_singleton, forall_eq]; omega)).trans ((hum _).trans hrow)
  have hA : o.r * 8 + 0xfffd38 = 0xfffd38 + 8 * o.r := by omega
  have hw : BitVec.ofNat 64 o.pos ||| BitVec.ofNat 64 o.ow <<< 48 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) := by
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; unfold bgsWord1; omega
  have hw' : BitVec.ofNat 64 o.pos ||| BitVec.ofNat 64 (o.ow * 281474976710656) = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) := by
    rw [show (281474976710656 : Nat) = 2 ^ 48 by decide, ← shl_nat]; exact hw
  have hal4 : alignToDword (BitVec.ofNat 64 (0xfffd38 + 8 * o.r + 4)) = BitVec.ofNat 64 (0xfffd38 + 8 * o.r) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have st2 := vblk vEnt1 (by decide) hvpc' (by
    evV [vEnt1.res, hv2, hv10, shl_nat, bv_ofNat_add, hA, hal4]
    repeat' apply And.intro
    all_goals first
      | omega
      | (rw [ne_eq, ofNat_inj (by omega) (by omega)]; omega)
      | (apply saf1; omega; right; unfold VM_HI; omega)
      | (apply saf8; omega; omega; right; omega))
  set t := vEnt1.res.toState v with ht
  have htm : ∀ a, t.getMem a =
      if a = BitVec.ofNat 64 (o.F + 112) then BitVec.ofNat 64 (0xfffd38 + 8 * o.r)
      else if a = BitVec.ofNat 64 (o.F + 120) then BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow)
      else if a = BitVec.ofNat 64 (o.F + 104) then BitVec.ofNat 64 o.dst
      else v.getMem a := fun a => by
    simp only [ht, Result.toState_getMem, vEnt1.res, memEval, Addr.eval, E.eval, BinOp.eval, RegFile.get,
      hv2, hv10, hv11, hv14, hvpos, shl_nat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, bv_ofNat_add, hA, hw']
  have hne : ∀ a b : Nat, a < 128 → b < 128 → a ≠ b → BitVec.ofNat 64 (o.F + a) ≠ BitVec.ofNat 64 (o.F + b) := fun a b ha hb hneq eq => by
    have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have ht2r : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21] v t := SymState.regsPreserved rfl v _
  refine ⟨t, (st0.trans st1).trans st2, ?_, hv2, hv10, hv11, hv12, hv13,
    by evV [ht, vEnt1.res, hv11, hvpos, hw],
    fun h14 => by evV [ht, vEnt1.res, hv10, shl_nat, bv_ofNat_add, hA, hvrow]; exact (row_facts o.r ok.r).2.1 h14,
    by rw [htm, if_neg (hne 104 112 (by decide) (by decide) (by decide)), if_neg (hne 104 120 (by decide) (by decide) (by decide)), if_pos rfl],
    by rw [htm, if_pos rfl],
    by rw [htm, if_neg (hne 120 112 (by decide) (by decide) (by decide)), if_pos rfl],
    ?_, ?_, ?_⟩
  · evV [ht, vEnt1.res, hv10]
    by_cases h : o.r = 14
    · rw [h]; rfl
    · rw [if_neg h, if_pos (by simpa using fun e => h ((ofNat_inj (a := o.r) (b := 14) (by omega) (by omega)).mp e))]; rfl
  · intro q hq
    have hq80 : q.1 < 80 := by revert q hq; decide
    rw [htm, if_neg (hne q.1 112 (by omega) (by decide) (by omega)),
        if_neg (hne q.1 120 (by omega) (by decide) (by omega)),
        if_neg (hne q.1 104 (by omega) (by decide) (by omega))]
    simp only [vmSavedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hvS.1.trans (hur .x1 (by decide))
    · exact hvS.2.1.trans (hur .x8 (by decide))
    · exact hvS.2.2.1.trans (hur .x9 (by decide))
    · exact hvS.2.2.2.1.trans (hur .x18 (by decide))
    · exact hvS.2.2.2.2.1.trans (hur .x19 (by decide))
    · exact hvS.2.2.2.2.2.1.trans (hur .x20 (by decide))
    · exact hvS.2.2.2.2.2.2.1.trans (hur .x21 (by decide))
    · exact hvS.2.2.2.2.2.2.2.1.trans (hur .x22 (by decide))
    · exact hvS.2.2.2.2.2.2.2.2.1.trans (hur .x23 (by decide))
    · exact hvS.2.2.2.2.2.2.2.2.2.trans (hur .x24 (by decide))
  · exact (hur.trans hvr (c := [.x2, .x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21]) (by decide) (by decide)).trans
      ht2r (fun _ h => h) (by decide)
  · intro a ha
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hna : ∀ k < 128, a ≠ BitVec.ofNat 64 (o.F + k) := fun k hk eq => by
      rw [eq, bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    rw [htm, if_neg (hna 112 (by decide)), if_neg (hna 120 (by decide)), if_neg (hna 104 (by decide)),
        hvm a (by simp only [List.mem_singleton, forall_eq]; omega), hum]

/-! ### Round 14 in `VM_CODE_bbo` (`vm[20..80]`) -/

/-- PRF packet in `0x1000..0x1040`. -/
structure PrfBuf (s : MachineState) (w k : Nat) (seed : BitVec 128) : Prop where
  w0 : s.getMem 0x1000#64 = packHdr0 TAG_PRF 1 14 k 0 0 0
  w1 : s.getMem 0x1008#64 = BitVec.ofNat 64 w
  w2 : s.getMem 0x1010#64 = seed.extractLsb' 0 64
  w3 : s.getMem 0x1018#64 = seed.extractLsb' 64 64
  z : s.getMem 0x1020#64 = 0#64 ∧ s.getMem 0x1028#64 = 0#64 ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

def Seeds (s : MachineState) (sd : List (BitVec 128)) : Prop :=
  ∀ x < 4, s.getMem (BitVec.ofNat 64 (0x4500 + 16 * x)) = nodeLo0 (seedNode (sd.getD x 0)) ∧
           s.getMem (BitVec.ofNat 64 (0x4508 + 16 * x)) = nodeLo1 (seedNode (sd.getD x 0))

abbrev prfR : Nat × Nat := (0x4500, 0x4540)

theorem hash_frame (a : BitVec 256) {D : Nat} (h12 : s.getReg .x12 = BitVec.ofNat 64 D) (hD : D + 32 < 2 ^ 64) :
    Fr [] [(D, D + 32)] s (writeHash s a) :=
  ⟨writeHash_regsPreserved _ _ _, fun x hx => by
    have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 32 → x ≠ BitVec.ofNat 64 (D + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    exact writeHash_getMem_ne s a x (by rw [h12]; exact hn 0 (by decide)) (by rw [h12, bv_ofNat_add]; exact hn 8 (by decide))
      (by rw [h12, bv_ofNat_add]; exact hn 16 (by decide)) (by rw [h12, bv_ofNat_add]; exact hn 24 (by decide))⟩

theorem vm_prf_hash {off k pos ow : Nat} {seed : BitVec 128} {D : BitVec 64}
    (hpc : s.pc = pcV off) (hoff : VM_CODE_bbo[off]? = some 0x00000073#32)
    (hb : PrfBuf s (bgsWord1 pos 0 ow) k seed) (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = D)
    (hD : D.toNat % 8 = 0 ∧ D.toNat + 32 ≤ VM_LO) :
    HRun s (hQuery (wireBgsPrf pos 14 ow k seed)) 26 1 fun t a => t = writeHash s a := by
  obtain ⟨u, h1, h2, h3, hu, hok⟩ := vmCodeAt_bbo.ecall_at off hoff
  unfold pcV at hpc; rw [← hpc] at h1 h2 h3 hu hok
  have hq : hashInput s = wireBgsPrf pos 14 ow k seed := by
    apply hashInput_eq_mkQuery s 0x1000#64 1 le_rfl _ h10 h11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hb.w0, hb.w1, hb.w2, hb.w3, hb.z.1, hb.z.2.1, hb.z.2.2.1, hb.z.2.2.2]
  have hv : hashArgumentsValid s = true :=
    hashArgumentsValid_of s 0x1000#64 D 1 h10 h11 h12 le_rfl (by decide) (by decide) hD.1 (by unfold VM_LO at hD; unfold MEMORY_BYTES; omega)
  have hsf : SafeHash s := ⟨by rw [h10, h11]; left; unfold VM_LO; decide, by rw [h12]; left; exact hD.2⟩
  refine (HybRun.of_vm_hash ⟨h1, h2, h3⟩ hu hok h5 hv hsf hq).conseq le_rfl ?_
  rintro t a c ⟨rfl, _, hc, hbl, _⟩ _
  have hbl1 : (wireBgsPrf pos 14 ow k seed).blocks = 1 := mkQuery_blocks 1 le_rfl _
  exact ⟨rfl, by rw [hbl]; omega, by rw [hbl, hbl1]⟩

theorem vm_prf_run {o : Own} {seed : BitVec 128} {β : Type} {k : List (BitVec 128) → OracleComp HashSpec β} {K B : Nat} {Q : MachineState → β → Prop}
    (hpc : s.pc = pcV 20) (h8 : s.getReg .x8 = 14#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow))
    (hseed : SkSeedInMem s seed)
    (h : ∀ t sd, t.pc = pcV 45 → t.getReg .x21 = 2#64 → t.getReg .x24 = 0#64 →
      Fr (.x21 :: .x24 :: callerClob) [hbR, prfR] s t → Seeds t sd → HRun t (k sd) K B Q) :
    HRun s (do
      let a0 ← hQuery (wireBgsPrf o.pos 14 o.ow 0 seed)
      let a1 ← hQuery (wireBgsPrf o.pos 14 o.ow 1 seed)
      k [a0.extractLsb' 0 128, a0.extractLsb' 128 128, a1.extractLsb' 0 128, a1.extractLsb' 128 128]) (604 + K) (2 + B) Q := by
  have s1 := vblk vPrfA (by decide) hpc (by evV [vPrfA.res])
  have m1 : ∀ x, (vPrfA.res.toState s).getMem x = memEval s vPrfA.res.st.mem x := fun _ => rfl
  have b1 : PrfBuf (vPrfA.res.toState s) (bgsWord1 o.pos 0 o.ow) 0 seed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [m1] <;> simp [vPrfA.res, memEval, Addr.eval, E.eval, h8, h20, hseed.1, hseed.2]
    decide
  have f1 : Fr (.x21 :: .x24 :: callerClob) [hbR, prfR] s (vPrfA.res.toState s) := by
    refine ⟨SymState.regsPreserved rfl s _, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
    have h0 := ha hbR (by simp)
    simp only [vPrfA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Addr.eval]; rintro rfl; revert h0; decide)
  have p1 : (vPrfA.res.toState s).pc = pcV 38 := rfl
  have r5 : (vPrfA.res.toState s).getReg .x5 = 0#64 := rfl
  have r6 : (vPrfA.res.toState s).getReg .x6 = 57601#64 := by evV [vPrfA.res, h8]; decide
  have r10 : (vPrfA.res.toState s).getReg .x10 = 0x1000#64 := rfl
  have r11 : (vPrfA.res.toState s).getReg .x11 = 64#64 := rfl
  have r12 : (vPrfA.res.toState s).getReg .x12 = 0x4500#64 := rfl
  have r21 : (vPrfA.res.toState s).getReg .x21 = 2#64 := rfl
  refine (HRun.vmSteps s1 (K := 26 + (24 * 4 + (26 + (24 * 1 + K)))) ?_).mono (by simp only [vPrfA.res]; omega) le_rfl fun _ _ h => h
  generalize vPrfA.res.toState s = t1 at *
  refine (HRun.bind (vm_prf_hash p1 (by decide) b1 r5 r10 r11 r12 (by unfold VM_LO; decide)) (K' := 24 * 4 + (26 + (24 * 1 + K))) (B' := 1 + B) fun t2 a0 h2 => ?_).mono le_rfl (by omega) fun _ _ h => h
  have f2 : Fr [] [(0x4500, 0x4500 + 32)] t1 t2 := h2 ▸ hash_frame a0 r12 (by decide)
  have w2 := writeHash_getMem_words t1 a0
  rw [← h2, r12] at w2
  have p2 : t2.pc = pcV 39 := by rw [h2, writeHash_pc, p1]; decide
  clear h2
  have q6 : t2.getReg .x6 = 57601#64 := (f2.1 _ (by decide)).trans r6
  have q10 : t2.getReg .x10 = 0x1000#64 := (f2.1 _ (by decide)).trans r10
  have q12 : t2.getReg .x12 = 0x4500#64 := (f2.1 _ (by decide)).trans r12
  have q21 : t2.getReg .x21 = 2#64 := (f2.1 _ (by decide)).trans r21
  have s3 := vblk vPrfB (by decide) p2 (by evV [vPrfB.res, q10]; decide)
  have m3 : ∀ x, (vPrfB.res.toState t2).getMem x = if x = 0x1000#64 then packHdr0 TAG_PRF 1 14 1 0 0 0 else t2.getMem x := fun x => by
    rw [Result.toState_getMem]; simp only [vPrfB.res, memEval, Addr.eval, E.eval, BinOp.eval, q10, q6]; rfl
  have hz : ∀ x : BitVec 64, x ≠ 0x1000#64 → x.toNat < 0x4500 → (vPrfB.res.toState t2).getMem x = t1.getMem x := fun x hx h => by
    rw [m3, if_neg hx]; exact f2.2 _ (by simp; left; exact h)
  have b3 : PrfBuf (vPrfB.res.toState t2) (bgsWord1 o.pos 0 o.ow) 1 seed :=
    ⟨by rw [m3, if_pos rfl], (hz _ (by decide) (by decide)).trans b1.w1, (hz _ (by decide) (by decide)).trans b1.w2, (hz _ (by decide) (by decide)).trans b1.w3,
      (hz _ (by decide) (by decide)).trans b1.z.1, (hz _ (by decide) (by decide)).trans b1.z.2.1, (hz _ (by decide) (by decide)).trans b1.z.2.2.1,
      (hz _ (by decide) (by decide)).trans b1.z.2.2.2⟩
  have f3 : Fr (.x21 :: .x24 :: callerClob) [hbR, prfR] t2 (vPrfB.res.toState t2) := ⟨SymState.regsPreserved rfl t2 _, fun x hx => by
    rw [m3, if_neg]; rintro rfl; have := hx hbR (by simp); revert this; decide⟩
  have u12 : (vPrfB.res.toState t2).getReg .x12 = 0x4520#64 := by evV [vPrfB.res, q12]; decide
  have u5 : (vPrfB.res.toState t2).getReg .x5 = 0#64 := (f2.1 _ (by decide)).trans r5
  have u10 : (vPrfB.res.toState t2).getReg .x10 = 0x1000#64 := q10
  have u11 : (vPrfB.res.toState t2).getReg .x11 = 64#64 := (f2.1 _ (by decide)).trans r11
  have u21 : (vPrfB.res.toState t2).getReg .x21 = 2#64 := q21
  have p3 : (vPrfB.res.toState t2).pc = pcV 43 := rfl
  have w3 : ∀ x : BitVec 64, 0x4500 ≤ x.toNat → (vPrfB.res.toState t2).getMem x = t2.getMem x := fun x hx => by
    rw [m3, if_neg]; rintro rfl; revert hx; decide
  refine HRun.vmSteps s3 ?_
  generalize vPrfB.res.toState t2 = t3 at *
  refine HRun.bind (vm_prf_hash p3 (by decide) b3 u5 u10 u11 u12 (by unfold VM_LO; decide)) fun t4 a1 h4 => ?_
  have f4 : Fr [] [(0x4520, 0x4520 + 32)] t3 t4 := h4 ▸ hash_frame a1 u12 (by decide)
  have w4 := writeHash_getMem_words t3 a1
  rw [← h4, u12] at w4
  have p4 : t4.pc = pcV 44 := by rw [h4, writeHash_pc, p3]; decide
  clear h4
  refine HRun.vmSteps (vblk vPrfC (by decide) p4 trivial) (h _ _ rfl ((f4.1 .x21 (by decide)).trans u21) rfl ?_ ?_)
  · refine (((f1.trans (f2.weaken (by simp) ?_)).trans f3).trans (f4.weaken (by simp) ?_)).trans (frR rfl rfl _) <;> simp [Sub]
  · have hlow : ∀ x : BitVec 64, 0x4500 ≤ x.toNat → x.toNat < 0x4520 → t4.getMem x = t2.getMem x := fun x h1 h2 =>
      (f4.2 _ (by simp; left; exact h2)).trans (w3 x h1)
    have l0 := seedNode_extract256_lo a0; have l1 := seedNode_extract256_hi a0
    have l2 := seedNode_extract256_lo a1; have l3 := seedNode_extract256_hi a1
    intro x hx
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨(hlow _ (by decide) (by decide)).trans (w2.1.trans l0.1.symm), (hlow _ (by decide) (by decide)).trans (w2.2.1.trans l0.2.1.symm)⟩
    · exact ⟨(hlow _ (by decide) (by decide)).trans (w2.2.2.1.trans l1.1.symm), (hlow _ (by decide) (by decide)).trans (w2.2.2.2.trans l1.2.1.symm)⟩
    · exact ⟨w4.1.trans l2.1.symm, w4.2.1.trans l2.2.1.symm⟩
    · exact ⟨w4.2.2.1.trans l3.1.symm, w4.2.2.2.trans l3.2.1.symm⟩

private theorem gBits : ∀ j < 4, ∀ b ≤ 19,
    let v := packHdr0 0 KIND_BGS_GUARD 14 j 2 b 0
    v >>> 33 = BitVec.ofNat 64 b ∧ v ||| (BitVec.ofNat 64 b <<< 33) = v := by
  intro j hj b hb
  dsimp only
  rw [← packHdr0_or_step _ _ _ _ b (by omega)]
  constructor
  · let a := packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0
    have ha : a.toNat < 2 ^ 33 := by unfold a; clear * - hj; revert j; decide +kernel
    have eq : a ||| (BitVec.ofNat 64 b <<< 33) = BitVec.ofNat 64 (a.toNat + b * 2 ^ 33) := by
      simpa using bv_or_shift_eq_add (b := b) ha (by decide) (by omega)
    rw [eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · rw [BitVec.or_assoc, BitVec.or_self]

theorem seed_hi (x : BitVec 128) : BitVec.ofNat 64 (nodeHiBit (seedNode x)) = 0#64 := by rw [(seedNode_parts x).2.2]

private theorem hyb_guard_chain {pos ow j st n : Nat} {nd : Node} {R : Word}
    (hpc : s.pc = 0x2ca4#64) (hR : s.getReg .x1 &&& ~~~1#64 = R) (hj : j < 4) (hb : st + n ≤ 19)
    (hnd : NodeRegs s .x10 .x11 .x12 nd)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 j 2 st 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 st) (h16 : s.getReg .x16 = BitVec.ofNat 64 n)
    (h17 : s.getReg .x17 = 1#64) :
    HRun s (ftsChainM pos 14 ow 2 j st n nd) (88 + 23 * n) n (fun t x =>
      t.pc = R ∧ NodeRegs t .x10 .x11 .x12 x ∧
      (st = 0 → t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 j 2 n 0) ∧ Fr callerClob [hbR] s t) := by
  rw [← chainIdeal_eq_ftsChainM]
  refine (hyb_run_chain s hpc KIND_BGS_GUARD 14 j 2 (bgsWord1 pos 0 ow) st n true nd (by omega)
    hnd.1 hnd.2.1 hnd.2.2 (by rw [h13, h15]; exact (gBits j hj st (by omega)).2) (fun hz => by subst st; exact h13)
    h14 h15 h16 h17).conseq (by omega) ?_
  rintro t x c ⟨⟨hp, hr, hm⟩, hnd', h13', hc⟩ _
  exact ⟨⟨hp.trans hR, hnd', h13', hr, hm⟩, by have := hc.1; omega, hc.2⟩

def gVmClob : List Reg := .x22 :: .x24 :: callerClob
def gVmR (o : Own) : List (Nat × Nat) := [hbR, curR, if o.act then (0x2000, 0x2000 + 24) else hbR]

theorem vm_guards_run {o : Own} (ok : o.Ok) (hr : o.r = 14) {sd : List (BitVec 128)}
    (hpc : s.pc = pcV 45) (h8 : s.getReg .x8 = 14#64)
    (h19 : s.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow))
    (h21 : s.getReg .x21 = 2#64) (h24 : s.getReg .x24 = 0#64)
    (hdig2 : s.getMem 0x1250#64 = BitVec.ofNat 64 (o.ds.getD 2 0)) (hs : Seeds s sd) :
    HRun s (seqM (fun x => ftsChainSaveM o.pos 14 o.ow 2 x (o.ds.getD 2 0) (seedNode (sd.getD x 0))) 4 0) (4 * 1600) (4 * 19)
      (fun t as => as.length = 4 ∧ t.pc = pcV 78 ∧ t.getReg .x22 = 4#64 ∧
        Fr gVmClob (gVmR o) s t ∧ (Arr t 0x5c200 4 fun j => (as.getD j 0).1) ∧
        (o.act → Nd t 0x2000 (as.getD o.lf 0).2)) := by
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have he : o.ds.getD 2 0 ≤ 19 := by have h := ok.ds 2; rwa [hr] at h
  have hiff : ∀ j < 4, BitVec.ofNat 64 j = (if o.act then BitVec.ofNat 64 o.lf else -1) ↔ o.act = true ∧ j = o.lf := fun j hj => by
    cases o.act
    · simp only [Bool.false_eq_true, if_false, false_and, iff_false]
      rw [show (-1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ofNat_inj (by omega) (by omega)]; omega
    · simp only [if_true, true_and]; exact ofNat_inj (by omega) (by omega)
  refine (HRun.seq (fun i as u => u.pc = (if i < 4 then pcV 45 else pcV 78) ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧
    (i = 0 ∨ u.getReg .x22 = 4#64) ∧ Fr gVmClob (gVmR o) s u ∧
    (Arr u 0x5c200 i fun j => (as.getD j 0).1) ∧ (o.act → o.lf < i → Nd u 0x2000 (as.getD o.lf 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, _, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    have hu8 : u.getReg .x8 = 14#64 := (hf.1 .x8 (by decide)).trans h8
    have hu19 : u.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1 := (hf.1 .x19 (by decide)).trans h19
    have hu20 : u.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) := (hf.1 .x20 (by decide)).trans h20
    have hu21 : u.getReg .x21 = 2#64 := (hf.1 .x21 (by decide)).trans h21
    have hudig2 : u.getMem 0x1250#64 = BitVec.ofNat 64 (o.ds.getD 2 0) :=
      (hf.2 _ (by cases h : o.act <;> simp [gVmR, hbR, curR, h])).trans hdig2
    have husd : Seeds u sd := fun x hx => by
      have key : ∀ a, 0x4500 ≤ a → a < 0x4540 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a h1 h2 =>
        mem_nat hf.2 (by omega) (by cases h : o.act <;> simp [gVmR, hbR, curR, h] <;> omega)
      exact ⟨(key _ (by omega) (by omega)).trans (hs x hx).1, (key _ (by omega) (by omega)).trans (hs x hx).2⟩
    have stH := vblk vGHead (by decide) hupc (by
      evV [vGHead.res, hu24, shl_nat, bv_ofNat_add]
      exact ⟨saf8 (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)),
             saf8 (by omega) (by omega) (Or.inl (by unfold VM_LO; omega))⟩)
    set t1 := vGHead.res.toState u with ht1
    have ft1 : Fr callerClob [] u t1 := frR rfl rfl _
    have hn1 : NodeRegs t1 .x10 .x11 .x12 (seedNode (sd.getD i 0)) := by
      refine ⟨?_, ?_, (seed_hi _).symm⟩ <;> evV [ht1, vGHead.res, hu24, shl_nat, bv_ofNat_add]
      · rw [← (husd i hi).1]; congr 2; omega
      · rw [← (husd i hi).2]; congr 2; omega
    have ha13 : t1.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 i 2 0 0 := by
      evV [ht1, vGHead.res, hu8, hu21, hu24]; clear * - hi; revert i; decide +kernel
    have ha14 : t1.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) := hu20
    have ha15 : t1.getReg .x15 = 0#64 := rfl
    have ha16 : t1.getReg .x16 = 19#64 := rfl
    have ha17 : t1.getReg .x17 = 1#64 := rfl
    have hp1 : t1.pc = if o.act = true ∧ i = o.lf then pcV 62 else pcV 74 := by
      evV [ht1, vGHead.res, hu24, hu19]
      by_cases ho : o.act = true ∧ i = o.lf
      · rw [if_pos ho, if_neg (by simpa [bne_iff_ne] using (hiff i hi).mpr ho)]; rfl
      · rw [if_neg ho, if_pos (by rw [bne_iff_ne]; intro eq; exact ho ((hiff i hi).mp eq))]; rfl
    have ht1_dig2 : t1.getMem 0x1250#64 = BitVec.ofNat 64 (o.ds.getD 2 0) :=
      (ft1.2 _ (by simp)).trans hudig2
    have hbody : HRun t1 (ftsChainSaveM o.pos 14 o.ow 2 i (o.ds.getD 2 0) (seedNode (sd.getD i 0))) 925 19
        (fun t b => t.pc = pcV 75 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧
          Fr (.x22 :: callerClob) (if o.act ∧ i = o.lf then [hbR, (0x2000, 0x2000 + 24)] else [hbR]) t1 t ∧
          (o.act → i = o.lf → Nd t 0x2000 b.2)) := by
      by_cases hopen : o.act = true ∧ i = o.lf
      · rw [if_pos hopen] at hp1; rw [if_pos hopen]
        have stO1 := vblk vGOpen1 (by decide) hp1 (by evV [vGOpen1.res])
        set t2 := vGOpen1.res.toState t1 with ht2
        have ft2 : Fr (.x22 :: callerClob) [] t1 t2 := frR rfl rfl _
        have hn2 : NodeRegs t2 .x10 .x11 .x12 (seedNode (sd.getD i 0)) := hn1
        have ha16_2 : t2.getReg .x16 = BitVec.ofNat 64 (19 - o.ds.getD 2 0) := by
          evV [ht2, vGOpen1.res, ha16, ht1_dig2]; exact bv_ofNat_sub he (by omega)
        have hs6_2 : t2.getReg .x22 = BitVec.ofNat 64 (o.ds.getD 2 0) := by evV [ht2, vGOpen1.res, ht1_dig2]
        have hch1 := hyb_guard_chain (s := t2) (pos := o.pos) (ow := o.ow) (j := i) (st := 0) (n := 19 - o.ds.getD 2 0) (R := pcV 66)
          rfl (by evV [ht2, vGOpen1.res]; decide) hi (by omega) hn2 ha13 ha14 ha15 ha16_2 ha17
        unfold ftsChainSaveM; rw [show cap 14 2 = 19 from rfl]
        refine (HRun.vmSteps stO1 (HRun.bind hch1 (K' := 24 * 9 + (88 + 23 * o.ds.getD 2 0)) (B' := o.ds.getD 2 0) fun t3 mid h3 => ?_)).mono
          (by simp only [vGOpen1.res]; omega) (by omega) fun _ _ h => h
        obtain ⟨p3, n3, h13_3, f3⟩ := h3
        have stO2 := vblk vGOpen2 (by decide) p3 (by evV [vGOpen2.res])
        set t4 := vGOpen2.res.toState t3 with ht4
        have hm4 := store3 (s := t3) (t := t4) (a := 0x2000) (nd := mid) (fun _ => rfl) (by decide)
          (by evV [vGOpen2.res]) (by evV [vGOpen2.res]) (by evV [vGOpen2.res]) n3.1 n3.2.1 n3.2.2
        have ft4 : Fr callerClob [(0x2000, 0x2000 + 24)] t3 t4 := ⟨SymState.regsPreserved rfl t3 _, hm4.2⟩
        have hn4 : NodeRegs t4 .x10 .x11 .x12 mid := n3
        have h13_4 : t4.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 i 2 (19 - o.ds.getD 2 0) 0 := h13_3 rfl
        have h14_4 : t4.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) := by
          change t3.getReg .x20 = _; rw [f3.1 .x20 (by decide), ft2.1 .x20 (by decide), ft1.1 .x20 (by decide)]; exact hu20
        have h15_4 : t4.getReg .x15 = BitVec.ofNat 64 (19 - o.ds.getD 2 0) := by
          change t3.getReg .x13 >>> 33 = _; rw [h13_3 rfl]; exact (gBits i hi (19 - o.ds.getD 2 0) (by omega)).1
        have h16_4 : t4.getReg .x16 = BitVec.ofNat 64 (o.ds.getD 2 0) := by
          change t3.getReg .x22 = _; rw [f3.1 .x22 (by decide)]; exact hs6_2
        have hch2 := hyb_guard_chain (s := t4) (pos := o.pos) (ow := o.ow) (j := i) (st := 19 - o.ds.getD 2 0) (n := o.ds.getD 2 0) (R := pcV 75)
          rfl (by evV [ht4, vGOpen2.res]; decide) hi (by omega) hn4 h13_4 h14_4 h15_4 h16_4 rfl
        refine (HRun.vmSteps stO2 (HRun.bind hch2 (K' := 0) (B' := 0) fun t5 fin h5 => HRun.ret (a := (fin, mid)) ?_)).mono
          (K' := 24 * 9 + (88 + 23 * o.ds.getD 2 0)) (by simp only [vGOpen2.res]; omega) (by omega) fun _ _ h => h
        obtain ⟨p5, n5, _, f5⟩ := h5
        have hcl : ∀ r ∈ callerClob, r ∈ Reg.x22 :: callerClob := by decide
        refine ⟨p5, n5, (((ft2.weaken (fun _ h => h) (by simp [Sub])).trans (f3.weaken hcl (by simp [Sub]))).trans
          (ft4.weaken hcl (by simp [Sub]))).trans (f5.weaken hcl (by simp [Sub])),
          fun _ _ => hm4.1.frame f5.2 (by decide) (by simp)⟩
      · rw [if_neg hopen] at hp1; rw [if_neg hopen]
        have stF := vblk vGFull (by decide) hp1 trivial
        set t2 := vGFull.res.toState t1 with ht2
        have ft2 : Fr callerClob [] t1 t2 := frR rfl rfl _
        have hch := hyb_guard_chain (s := t2) (pos := o.pos) (ow := o.ow) (j := i) (st := 0) (n := 19) (R := pcV 75)
          rfl (by evV [ht2, vGFull.res]; decide) hi (by decide) hn1 ha13 ha14 ha15 ha16 ha17
        refine (HRun.vmSteps stF (HRun.chain_full he hch)).mono (by simp only [vGFull.res]; omega) le_rfl fun t5 b h5 => ?_
        obtain ⟨p5, n5, _, f5⟩ := h5
        exact ⟨p5, n5, (ft2.weaken (by decide) (by simp [Sub])).trans (f5.weaken (by decide) (Sub.refl _)), fun h h' => absurd ⟨h, h'⟩ hopen⟩
    refine (HRun.vmSteps stH (HRun.andThen (k := 11) hbody fun t5 b h5 => ?_)).mono (by simp only [vGHead.res]; omega) le_rfl fun _ _ h => h
    obtain ⟨p5, n5, f5, e5⟩ := h5
    have stC := vblk vGCallSt (by decide) p5 trivial
    set t6 := vGCallSt.res.toState t5 with ht6
    have ft6 : Fr gVmClob [] t5 t6 := frR rfl rfl _
    have hu24_6 : t6.getReg .x24 = BitVec.ofNat 64 i := by
      change t5.getReg .x24 = _; rw [f5.1 .x24 (by decide), ft1.1 .x24 (by decide)]; exact hu24
    obtain ⟨t7, stS, p7, q24, N7, f7⟩ := vm_ownerStore_run (s := t6) (j := i) (nd := b.1) (R := pcV 76)
      rfl (by omega) n5 hu24_6 (by evV [ht6, vGCallSt.res]; decide)
    have stN := vblk vGNext (by decide) p7 trivial
    set t8 := vGNext.res.toState t7 with ht8
    have ft8 : Fr gVmClob [] t7 t8 := frR rfl rfl _
    have hf_step : Fr gVmClob (gVmR o) u t8 := by
      have s1 : Sub (if o.act ∧ i = o.lf then [hbR, (0x2000, 0x2000 + 24)] else [hbR]) (gVmR o) := by
        split_ifs with h <;> simp [Sub, gVmR, h]
      have s2 : Sub [(0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] (gVmR o) := by
        simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨curR, by simp [gVmR], by simp [curR], by simp [curR]; omega⟩
      exact ((((ft1.weaken (by decide) (by simp [Sub])).trans (f5.weaken (by decide) s1)).trans
        (ft6.weaken (fun _ h => h) (by simp [Sub]))).trans (f7.weaken (by decide) s2)).trans (ft8.weaken (fun _ h => h) (by simp [Sub]))
    refine ⟨t8, ((stC.trans stS).trans stN).of_eq rfl rfl, ?_, q24, Or.inr rfl, hf.trans hf_step, ?_, fun ha hs' => ?_⟩
    · evV [ht8, vGNext.res, q24, ult_nat (show i + 1 < 2 ^ 64 by omega) (show 4 < 2 ^ 64 by omega), decide_eq_true_eq]; rfl
    · have harr1 : Arr t6 0x5c200 i fun j => (as.getD j 0).1 := harr.frame f5.2 (by omega) (by
        intro r hr; split_ifs at hr with h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> right <;> simp [hbR]
        · simp only [List.mem_singleton] at hr; subst hr; right; simp [hbR])
      exact harr1.push hl (by omega) N7 f7.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)], 0x2000 + 24 ≤ r.1 ∨ r.2 ≤ 0x2000 := by simp; omega
      rw [getD_push]
      rcases (show o.lf < i ∨ i = o.lf by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f5.2 (by decide) ?_).frame f7.2 (by decide) hend
        rw [if_neg (by omega)]; simp [hbR]
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e5 ha h).frame f7.2 (by decide) hend
  · exact ⟨by rw [if_pos (by decide)]; exact hpc, h24, Or.inl rfl, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, hx22, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, hx22.resolve_left (by decide), h3, h4, fun h => h5 h hlf⟩

/-! ### Middle-round row lookup loop in `VM_CODE_bbo` (`vm[90..98]`, `8 × 16 = 128` VM steps) -/

theorem vm_r213_step_run {r ow bc x : Nat} {nd : Node}
    (hr : r < 14) (hm : 2 ≤ r) (how : ow < 512) (hx : x < 8) (ht : bc + x < 512)
    (hpc : s.pc = pcV 90)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (0xb0000 + 32 * smLane ow))
    (h22 : s.getReg .x22 = 8#64)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 bc)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 x)
    (mem : Nd s (0xb0000 + 256 * (bc + x) + 32 * smLane ow) nd) :
    ∃ t, VmSteps s 16 16 t ∧ t.pc = (if x + 1 < 8 then pcV 90 else pcV 98) ∧
      t.getReg .x24 = BitVec.ofNat 64 (x + 1) ∧ Nd t (0x5c200 + 32 * x) nd ∧
      Fr (.x24 :: callerClob) [(0x5c200 + 32 * x, 0x5c200 + 32 * x + 24)] s t := by
  have hsl : smLane ow < 8 := by unfold smLane; omega
  have ha := vblk vR213Step (by decide) hpc (by
    evV [vR213Step.res, h18, h23, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact saf8 (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)))
  set u := vR213Step.res.toState s with hu
  have hnd_u : NodeRegs u .x10 .x11 .x12 nd := by
    refine ⟨?_, ?_, ?_⟩ <;> evV [hu, vR213Step.res, h18, h23, h24, shl_nat, bv_ofNat_add]
    · exact mem.w0 (by omega)
    · exact mem.w1 (by omega)
    · exact mem.w2 (by omega)
  have fu : Fr callerClob [] s u := frR rfl rfl _
  obtain ⟨v, hb, hvp, hv24, hnd_v, fv⟩ := vm_ownerStore_run (s := u) (j := x) (nd := nd) (R := pcV 97)
    rfl (by omega) hnd_u ((fu.1 .x24 (by decide)).trans h24) (by evV [hu, vR213Step.res]; decide)
  have hst := vblk vR213Next (by decide) hvp trivial
  set t := vR213Next.res.toState v with ht'
  have hv22 : v.getReg .x22 = 8#64 := (fv.1 .x22 (by decide)).trans ((fu.1 .x22 (by decide)).trans h22)
  have f_all : Fr (.x24 :: callerClob) [(0x5c200 + 32 * x, 0x5c200 + 32 * x + 24)] s t :=
    ((fu.weaken (by decide) (by simp [Sub])).trans (fv.weaken (by decide) (Sub.refl _))).trans (frR rfl rfl _)
  refine ⟨t, ((ha.trans hb).trans hst).of_eq rfl rfl, ?_, hv24, hnd_v, f_all⟩
  evV [ht', vR213Next.res, hv24, hv22, ult_nat (show x + 1 < 2 ^ 64 by omega) (show 8 < 2 ^ 64 by omega), decide_eq_true_eq]; rfl

theorem vm_r213_loop_run {r ow bc : Nat} {mg : List (List Node)} (hr : r < 14) (hm : 2 ≤ r) (how : ow < 512)
    (hch : ∀ x < 8, child r ow x = bc + x) (row : RowAt s r mg)
    (hpc : s.pc = pcV 90)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (0xb0000 + 32 * smLane ow))
    (h22 : s.getReg .x22 = 8#64)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 bc)
    (h24 : s.getReg .x24 = 0#64) :
    ∃ t, VmSteps s 128 128 t ∧ t.pc = pcV 98 ∧
      Fr (.x24 :: callerClob) [curR] s t ∧
      Arr t 0x5c200 8 fun j => (mg.getD (child r ow j) []).getD (smLane ow) 0 := by
  let f := fun x => (mg.getD (child r ow x) []).getD (smLane ow) 0
  have loop : ∀ i ≤ 8, ∃ t, VmSteps s (i * 16) (i * 16) t ∧ t.pc = (if i < 8 then pcV 90 else pcV 98) ∧
      t.getReg .x24 = BitVec.ofNat 64 i ∧ Fr (.x24 :: callerClob) [curR] s t ∧ Arr t 0x5c200 i f := by
    intro i
    induction i with
    | zero => intro _; exact ⟨s, VmSteps.refl s, by rw [if_pos (by decide)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, su, pu, u24, fu, au⟩ := ih (by omega)
      rw [if_pos (by omega)] at pu
      have hti : bc + i < 512 := by rw [← hch i hi]; exact Nat.mod_lt _ (by decide)
      have a := nd_iff.mp (row hm hr (bc + i) hti (smLane ow) (by unfold smLane; omega))
      have mem : Nd u (0xb0000 + 256 * (bc + i) + 32 * smLane ow) (f i) := by
        unfold f; rw [hch i hi]; exact a.frame fu.2 (by unfold smLane; omega) (by simp [curR]; omega)
      obtain ⟨w, sw, pw, w24, nw, fw⟩ := vm_r213_step_run hr hm how hi hti pu
        ((fu.1 .x18 (by decide)).trans h18) ((fu.1 .x22 (by decide)).trans h22)
        ((fu.1 .x23 (by decide)).trans h23) u24 mem
      refine ⟨w, (su.trans sw).of_eq (by omega) (by omega), pw, w24, fu.trans (fw.weaken (fun _ h => h) ?_), ?_⟩
      · intro r' hr'; rw [List.mem_singleton] at hr'; subst r'
        exact ⟨curR, by simp, by simp, by simp only; omega⟩
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
        · exact (au j h).frame fw.2 (by omega) (by simp; omega)
        · exact nw
  obtain ⟨u, su, pu, _, fu, arr⟩ := loop 8 le_rfl
  rw [if_neg (lt_irrefl _)] at pu
  exact ⟨u, su, pu, fu, arr⟩

/-! ### Rounds 0..1 leaf merge loop in `VM_CODE_bbo` (`vm[99..117]`) -/

theorem vm_r01_loop_run {r ow L pos src bc : Nat} {tops : List (Node × Node)}
    (hpc : s.pc = pcV 99) (hr : r < 2) (hL : L ≤ 4)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h18 : s.getReg .x18 = BitVec.ofNat 64 src)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ L)) (h23 : s.getReg .x23 = BitVec.ofNat 64 bc)
    (h24 : s.getReg .x24 = 0#64)
    (hs8 : src % 8 = 0) (hs : src + 64 * (bc + 16) ≤ VM_LO) (hlo : 0x5c400 ≤ src)
    (hch : ∀ x < 2 ^ L, child r ow x = bc + x)
    (ht : ∀ x < 2 ^ L, Nd s (src + 64 * (bc + x)) (tops.getD (bc + x) 0).1 ∧ Nd s (src + 64 * (bc + x) + 32) (tops.getD (bc + x) 0).2) :
    HRun s (seqM (fun x => do
        let t := tops.getD (child r ow x) 0
        let ans ← hQuery (wireBgsMerge pos r ow x t.1 t.2)
        pure (chainNodeOf ans, (0 : Node))) (2 ^ L) 0) (2 ^ L * 785) (2 ^ L * 1)
      (fun t as => as.length = 2 ^ L ∧ t.pc = pcV 117 ∧ Fr (.x24 :: callerClob) [hbR, curR] s t ∧
        Arr t 0x5c200 (2 ^ L) fun j => (as.getD j 0).1) := by
  have hL16 : 2 ^ L ≤ 16 := Nat.pow_le_pow_right (by decide) hL
  have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  refine (HRun.seq (fun i as u => u.pc = (if i < 2 ^ L then pcV 99 else pcV 117) ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧
    Fr (.x24 :: callerClob) [hbR, curR] s u ∧ Arr u 0x5c200 i fun j => (as.getD j 0).1) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, hf, harr⟩
    rw [if_pos hi] at hupc
    have hu8 : u.getReg .x8 = BitVec.ofNat 64 r := (hf.1 .x8 (by decide)).trans h8
    have hu18 : u.getReg .x18 = BitVec.ofNat 64 src := (hf.1 .x18 (by decide)).trans h18
    have hu20 : u.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := (hf.1 .x20 (by decide)).trans h20
    have hu22 : u.getReg .x22 = BitVec.ofNat 64 (2 ^ L) := (hf.1 .x22 (by decide)).trans h22
    have hu23 : u.getReg .x23 = BitVec.ofNat 64 bc := (hf.1 .x23 (by decide)).trans h23
    have hfr : ∀ a, 0x5c400 ≤ a → ∀ rng ∈ [hbR, curR], a + 24 ≤ rng.1 ∨ rng.2 ≤ a := by
      intro a ha rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> right <;> simp only [hbR, curR] <;> omega
    have ha_u : Nd u (src + 64 * (bc + i)) (tops.getD (bc + i) 0).1 := (ht i hi).1.frame hf.2 (by unfold VM_LO at hs; omega) (hfr _ (by omega))
    have hb_u : Nd u (src + 64 * (bc + i) + 32) (tops.getD (bc + i) 0).2 := (ht i hi).2.frame hf.2 (by unfold VM_LO at hs; omega) (hfr _ (by omega))
    have st1 := vblk vR01Pre (by decide) hupc (by
      evV [vR01Pre.res, hu18, hu23, hu24, shl_nat, bv_ofNat_add]
      repeat' apply And.intro
      all_goals exact saf8 (by omega) (by unfold VM_LO at hs; omega) (Or.inl (by omega)))
    set t1 := vR01Pre.res.toState u with ht1
    have f1 : Fr callerClob [] u t1 := frR rfl rfl _
    have h10_1 : t1.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r i 0 0 0 := by
      have hd : BitVec.ofNat 64 r <<< 12 + 1024#64 = BitVec.ofNat 64 (4 * 256) ||| BitVec.ofNat 64 r <<< 12 := by
        clear * - hr; revert r; decide +kernel
      evV [ht1, vR01Pre.res, hu8, hu24, hd]; exact hdr0 (k := 4) (j := i) (by decide) (by omega) (by omega)
    have h11_1 : t1.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := hu20
    have hnA : NodeRegs t1 .x12 .x13 .x14 (tops.getD (bc + i) 0).1 := by
      refine ⟨?_, ?_, ?_⟩ <;> evV [ht1, vR01Pre.res, hu18, hu23, hu24, shl_nat, bv_ofNat_add]
      · exact ha_u.w0 (by omega)
      · exact ha_u.w1 (by omega)
      · exact ha_u.w2 (by omega)
    have hnB : NodeRegs t1 .x15 .x16 .x17 (tops.getD (bc + i) 0).2 := by
      refine ⟨?_, ?_, ?_⟩ <;> evV [ht1, vR01Pre.res, hu18, hu23, hu24, shl_nat, bv_ofNat_add]
      · exact hb_u.w0 (by omega)
      · exact hb_u.w1 (by omega)
      · exact hb_u.w2 (by omega)
    have hmg : HRun t1 (hQuery (wireBgsMerge pos r ow i (tops.getD (bc + i) 0).1 (tops.getD (bc + i) 0).2)) 80 1
        (fun t2 ans => t2.pc = pcV 114 ∧ HoutAt t2 ans ∧ t2.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] t1 t2) := by
      refine (hyb_hash_merge_m t1 rfl KIND_BGS_LEAF r (bgsWord1 pos 0 ow) i 0 _ _ h10_1 h11_1 hnA hnB).conseq le_rfl ?_
      rintro t2 ans c ⟨⟨hp2, hr2, hm2⟩, w0, w1, w2, w3, hx12, hc2⟩ _
      refine ⟨⟨hp2.trans (by evV [ht1, vR01Pre.res]; decide), fun k hk => ?_, hx12, hr2, hm2⟩, by have := hc2.1; omega, hc2.2⟩
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      exacts [w0, w1, w2, w3]
    simp only [hch i hi]
    refine (HRun.vmSteps st1 (HRun.bind hmg (K' := 24 * 1 + (74 + 24 * 10)) (B' := 0) fun t2 ans h2 => ?_)).mono
      (by simp only [vR01Pre.res]; omega) (by omega) fun _ _ h => h
    obtain ⟨p2, hout2, xp2, f2⟩ := h2
    have stH := vblk vR01Hout (by decide) p2 trivial
    set t3 := vR01Hout.res.toState t2 with ht3
    have f3 : Fr callerClob [] t2 t3 := frR rfl rfl _
    have hhc7 : HRun t3 (pure (chainNodeOf ans, (0 : Node))) 74 0
        (fun t4 p => p = (chainNodeOf ans, (0 : Node)) ∧ t4.pc = pcV 115 ∧ NodeRegs t4 .x10 .x11 .x12 (chainNodeOf ans) ∧ Fr callerClob [] t3 t4) := by
      refine ((hyb_hout_c7 t3 rfl xp2 ans (hout2 0 (by decide)) (hout2 1 (by decide)) (hout2 2 (by decide))).map
        (fun _ => (chainNodeOf ans, (0 : Node)))).conseq le_rfl ?_
      rintro t4 p c ⟨_, ⟨⟨hp4, hr4, hm4⟩, hnd4, hc4⟩, rfl⟩ _
      exact ⟨⟨rfl, hp4.trans (by evV [ht3, vR01Hout.res]; decide), hnd4, hr4, hm4⟩, by have := hc4.1; omega, hc4.2⟩
    refine (HRun.vmSteps stH (HRun.andThen (k := 10) hhc7 fun t4 p h4 => ?_)).mono (by simp only [vR01Hout.res]; omega) le_rfl fun _ _ h => h
    obtain ⟨rfl, p4, n4, f4⟩ := h4
    have f14 : Fr callerClob [hbR] u t4 :=
      (((f1.weaken (fun _ h => h) (by simp [Sub])).trans f2).trans (f3.weaken (fun _ h => h) (by simp [Sub]))).trans
        (f4.weaken (fun _ h => h) (by simp [Sub]))
    have stS0 := vblk vR01St (by decide) p4 trivial
    set t5 := vR01St.res.toState t4 with ht5
    have f5 : Fr callerClob [] t4 t5 := frR rfl rfl _
    obtain ⟨t6, stS1, p6, q24, N6, f6⟩ := vm_ownerStore_run (s := t5) (j := i) (nd := chainNodeOf ans) (R := pcV 116)
      rfl (by omega) n4 ((f14.1 .x24 (by decide)).trans hu24) (by evV [ht5, vR01St.res]; decide)
    have stN := vblk vR01Next (by decide) p6 trivial
    set t7 := vR01Next.res.toState t6 with ht7
    have f7 : Fr [] [] t6 t7 := frR rfl rfl _
    have hu22_6 : t6.getReg .x22 = BitVec.ofNat 64 (2 ^ L) :=
      (f6.1 .x22 (by decide)).trans ((f5.1 .x22 (by decide)).trans ((f14.1 .x22 (by decide)).trans hu22))
    have f_all : Fr (.x24 :: callerClob) [hbR, curR] u t7 :=
      (((f14.weaken (by decide) (by simp [Sub])).trans (f5.weaken (by decide) (by simp [Sub]))).trans
        (f6.weaken (by decide) (by simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨curR, by simp, by simp [curR], by simp [curR]; omega⟩))).trans
        (f7.weaken (by simp) (by simp [Sub]))
    refine ⟨t7, ((stS0.trans stS1).trans stN).of_eq rfl rfl, ?_, q24, hf.trans f_all, ?_⟩
    · evV [ht7, vR01Next.res, q24, hu22_6, ult_nat (show i + 1 < 2 ^ 64 by omega) (show 2 ^ L < 2 ^ 64 by omega), decide_eq_true_eq]; rfl
    · have harr1 : Arr t5 0x5c200 i fun j => (as.getD j 0).1 := harr.frame f14.2 (by omega) (by simp [hbR])
      exact harr1.push hl (by omega) N6 f6.2 (by simp)
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4⟩
    exact ⟨hl, by simpa using h1, h3, h4⟩

/-! ### Part 4: Full `VM_CODE_bbo` + `NAT_CODE_bbo_hot` Composition → `buildOwner_spec` -/

theorem child_eq {r ow x : Nat} (hr : r < 14) (hx : x < 2 ^ roundL r) : child r ow x = ow * 2 ^ roundL r % 512 + x := by
  unfold child
  rcases (show roundL r = 4 ∨ roundL r = 3 by unfold roundL; split_ifs <;> simp) with h | h <;> rw [h] at hx ⊢ <;> omega

def vmLeafB (r : Nat) : Nat := if r = 14 then 78 else if 2 ≤ r then 0 else 2 ^ roundL r
def vmLeafK (r : Nat) : Nat := if r = 14 then 7060 else if r ≤ 1 then 12800 else 3360

theorem cost_all : ∀ r < 15, 744 + (vmLeafK r + (120 + (hotK r + 60) + 336)) ≤ ownK r ∧ vmLeafB r + climbB r (roundL r) ≤ ownB r := by
  decide +kernel

/-- Everything that `bgs_build_owner` writes (`stk s 160` = `(o.F - 16, o.F + 144)`). -/
def ownW (o : Own) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (o.dst, o.dst + 64), (o.F - 16, o.F + 144)] ++
    if o.act then [(o.slot 0, o.slot 0 + 32 * roundL o.r), if o.r = 14 then (0x2000, 0x2020) else (0, 0)] else []

structure Done (o : Own) (s t : MachineState) (x : (Node × Node) × Node × List Node) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved callerClob s t
  mem : MemEqOutside (ownW o) s t
  left : Nd t o.dst x.1.1
  right : Nd t (o.dst + 32) x.1.2
  guard : o.act → o.r = 14 → Nd t 0x2000 x.2.1
  eds : o.act → ∀ d < roundL o.r, Nd t (o.slot d) (x.2.2.getD d 0)

theorem memW {rs : List (Nat × Nat)} {o : Own} (h : MemEqOutside rs s t) (hs : Sub rs (ownW o)) : MemEqOutside (ownW o) s t :=
  h.mono fun a ha r hr => by obtain ⟨r', h1, h2, h3⟩ := hs r hr; have := ha r' h1; omega

/-- Shared tail from `pcV 117` (`call_bbo_hot`) through `hyb_bbo_hot` and VM epilogue (`vm_leafReload` + `ld s7; sp+=144; ret`). -/
theorem vm_tail_run {s0 : MachineState} {o : Own} {cur : List Node}
    (ok : o.Ok) (hFvm : VM_HI + 16 ≤ o.F)
    (hpc : s.pc = pcV 117)
    (hsp0 : s0.getReg .x2 = BitVec.ofNat 64 (o.F + 144))
    (hkeep : RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31] s0 s)
    (hsv : VmSaved s0 o.F s)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 o.F)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 o.r)
    (h19 : s.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (roundL o.r))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ roundL o.r))
    (hout : s.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst)
    (hrowP : s.getMem (BitVec.ofNat 64 (o.F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * o.r))
    (hword1 : s.getMem (BitVec.ofNat 64 (o.F + 120)) = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow))
    (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r)
    (hdig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0))
    (hpre : Arr s 0x5c200 (2 ^ roundL o.r) fun j => cur.getD j 0) :
    HRun s (ftsClimbM o.pos o.r o.ow o.lf o.ds (roundL o.r) cur) (120 + (hotK o.r + 60) + 336) (climbB o.r (roundL o.r)) (fun t x =>
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s0 t ∧ MemEqOutside (hotW o) s t ∧
      Nd t o.dst (x.1.getD 0 0) ∧ Nd t (o.dst + 32) (x.1.getD 1 0) ∧
      x.2.length = roundL o.r ∧ (o.act → ∀ d < roundL o.r, Nd t (o.slot d) (x.2.getD d 0))) := by
  have hF8 := ok.F8; have hF0 := ok.F0; have hF1 := ok.F1
  have st1 := vblk vTailPre (by decide) hpc trivial
  set t1 := vTailPre.res.toState s with ht1
  have f1 : Fr callerClob [] s t1 := frR rfl rfl _
  have hhot : HRun t1 (ftsClimbM o.pos o.r o.ow o.lf o.ds (roundL o.r) cur) (hotK o.r + 60) (climbB o.r (roundL o.r))
      (fun t2 x => t2.pc = pcV 122 ∧ RegsPreserved callerClob t1 t2 ∧ MemEqOutside (hotW o) t1 t2 ∧
        Nd t2 o.dst (x.1.getD 0 0) ∧ Nd t2 (o.dst + 32) (x.1.getD 1 0) ∧
        x.2.length = roundL o.r ∧ (o.act → ∀ d < roundL o.r, Nd t2 (o.slot d) (x.2.getD d 0))) := by
    refine (hyb_bbo_hot t1 ok hFvm rfl h2 h8 h19 h21 h22 hout hrowP hword1 hrow hdig hpre).conseq (by omega) ?_
    rintro t2 x c ⟨⟨hp2, hr2, hm2⟩, nL, nR, hlen, heds, hc⟩ _
    exact ⟨⟨hp2.trans (by evV [ht1, vTailPre.res]; decide), hr2, hm2, nL, nR, hlen, heds⟩, by have := hc.1; omega, hc.2⟩
  refine (HRun.vmSteps st1 (HRun.andThen (k := 14) hhot fun t2 x h2' => ?_)).mono (by simp only [vTailPre.res]; omega) le_rfl fun _ _ h => h
  obtain ⟨p2, r2, m2, nL, nR, hlen, heds⟩ := h2'
  have stJ := vblk vTailJmp (by decide) p2 trivial
  set t3 := vTailJmp.res.toState t2 with ht3
  have r3 : RegsPreserved [.x5] t2 t3 := SymState.regsPreserved rfl t2 _
  have ht3_2 : t3.getReg .x2 = BitVec.ofNat 64 o.F := (r2 .x2 (by decide)).trans h2
  have hkeep_sv : ∀ k < 80, t3.getMem (BitVec.ofNat 64 (o.F + k)) = s.getMem (BitVec.ofNat 64 (o.F + k)) := fun k hk =>
    mem_nat m2 (by omega) fun rng hrng => by
      rcases List.mem_append.mp hrng with hrng | hrng
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl | rfl <;> simp only [hbR] <;> have := ok.d1 <;> omega
      · split_ifs at hrng
        · rw [List.mem_singleton] at hrng; subst hrng; right; unfold Own.slot slotA; have := (shape o.r ok.r).2.2.2.1; omega
        · exact absurd hrng List.not_mem_nil
  have hS3 : t3.getMem (BitVec.ofNat 64 o.F) = s0.getReg .x1 ∧
      t3.getMem (BitVec.ofNat 64 (o.F + 8)) = s0.getReg .x8 ∧
      t3.getMem (BitVec.ofNat 64 (o.F + 16)) = s0.getReg .x9 ∧
      t3.getMem (BitVec.ofNat 64 (o.F + 24)) = s0.getReg .x18 ∧
      t3.getMem (BitVec.ofNat 64 (o.F + 32)) = s0.getReg .x19 ∧
      t3.getMem (BitVec.ofNat 64 (o.F + 40)) = s0.getReg .x20 ∧
      t3.getMem (BitVec.ofNat 64 (o.F + 48)) = s0.getReg .x21 ∧
      t3.getMem (BitVec.ofNat 64 (o.F + 56)) = s0.getReg .x22 ∧
      t3.getMem (BitVec.ofNat 64 (o.F + 72)) = s0.getReg .x24 :=
    ⟨(hkeep_sv 0 (by decide)).trans (hsv (0, .x1) (by decide)),
     (hkeep_sv 8 (by decide)).trans (hsv (8, .x8) (by decide)),
     (hkeep_sv 16 (by decide)).trans (hsv (16, .x9) (by decide)),
     (hkeep_sv 24 (by decide)).trans (hsv (24, .x18) (by decide)),
     (hkeep_sv 32 (by decide)).trans (hsv (32, .x19) (by decide)),
     (hkeep_sv 40 (by decide)).trans (hsv (40, .x20) (by decide)),
     (hkeep_sv 48 (by decide)).trans (hsv (48, .x21) (by decide)),
     (hkeep_sv 56 (by decide)).trans (hsv (56, .x22) (by decide)),
     (hkeep_sv 72 (by decide)).trans (hsv (72, .x24) (by decide))⟩
  obtain ⟨t4, stR, p4, r4, hv4, hm4⟩ :=
    vm_leafReload_run (s0 := s0) (s := t3) (q := o.F) rfl hF8 (by omega) (by unfold MEMORY_BYTES; omega) ht3_2 hS3
  have p4' : t4.pc = pcV 123 := p4.trans (by evV [ht3, vTailJmp.res]; decide)
  have ht4_2 : t4.getReg .x2 = BitVec.ofNat 64 o.F := (r4 .x2 (by decide)).trans ht3_2
  have stRet := vblk vTailRet (by decide) p4' (by
    evV [vTailRet.res, ht4_2, bv_ofNat_add]
    exact saf8 (by omega) (by omega) (Or.inr (by omega)))
  set t5 := vTailRet.res.toState t4 with ht5
  have r5 : RegsPreserved [.x2, .x23] t4 t5 := SymState.regsPreserved rfl t4 _
  have hm25 : ∀ a, t5.getMem a = t2.getMem a := fun a => hm4 a
  have hnd25 : ∀ {a nd}, Nd t2 a nd → Nd t5 a nd := fun hn => ⟨(hm25 _).trans hn.1, (hm25 _).trans hn.2.1, (hm25 _).trans hn.2.2⟩
  refine ⟨t5, ((stJ.trans stR).trans stRet).of_eq rfl rfl, ?_, ?_,
    fun a ha => (hm25 a).trans ((m2 a ha).trans (f1.2 a (by simp))),
    hnd25 nL, hnd25 nR, hlen, fun ha d hd => hnd25 (heds ha d hd)⟩
  · change t4.getReg .x1 &&& ~~~1#64 = _; rw [hv4 .x1 (by decide)]
  · intro r hr
    by_cases h9 : r ∈ [Reg.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24]
    · rw [r5 r (by revert h9; cases r <;> decide)]; exact hv4 r h9
    · by_cases h2' : r = .x2
      · subst h2'; change t4.getReg .x2 + 144#64 = _; rw [ht4_2, bv_ofNat_add, hsp0]
      · by_cases h23' : r = .x23
        · subst h23'; change t4.getMem (t4.getReg .x2 + 64#64) = _
          rw [ht4_2, bv_ofNat_add, hm4, hkeep_sv 64 (by decide)]; exact hsv (64, .x23) (by decide)
        · rw [r5 r (by simp [h2', h23']), r4 r (by revert h9; cases r <;> decide),
              r3 r (by revert hr; cases r <;> decide), r2 r hr, f1.1 r hr,
              hkeep r (by revert hr h9 h2' h23'; cases r <;> decide)]

/-- Full hybrid proof of `VM_CODE_bbo` + `NAT_CODE_bbo_hot`. -/
theorem owner_run {o : Own} {mg : List (List Node)} (row : RowAt s o.r mg) (ok : o.Ok) (hFvm : VM_HI + 16 ≤ o.F)
    {src : Nat} {tops : List (Node × Node)} {seed : BitVec 128}
    (hpc : s.pc = 0x2a8c#64) (how : o.ow < 512) (hp : o.pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (o.F + 144)) (h10 : s.getReg .x10 = BitVec.ofNat 64 o.r)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 o.ow) (h12 : s.getReg .x12 = BitVec.ofNat 64 src)
    (h13 : s.getReg .x13 = if o.act then BitVec.ofNat 64 o.lf else -1) (h14 : s.getReg .x14 = BitVec.ofNat 64 o.dst)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 o.pos) (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r)
    (hdig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0))
    (hseed : SkSeedInMem s seed) (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000)
    (ht : o.r ≠ 14 → ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧
      Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    HRun s (ftsOwnerM seed o.pos o.r tops mg o.lf o.ds o.ow) (ownK o.r) (ownB o.r) (Done o s) := by
  have h1 := ok.r; have hF8 := ok.F8; have hF0 := ok.F0; have hF1 := ok.F1
  have hd8 := ok.d8; have hd0 := ok.d0; have hd1 := ok.d1
  have hL := shape o.r ok.r
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have hcost := cost_all o.r h1
  obtain ⟨t1, st1, p1, a2, a8, a9, a18, a19, a20, a21, out1, rp1, w1, sv1, r1, m1⟩ :=
    vm_entry_run ok hFvm how hp hpc h2 h10 h11 h12 h13 h14 hpos hrow
  have hsub_ent : Sub [(o.F, o.F + 128)] (ownW o) := by
    simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨(o.F - 16, o.F + 144), by simp [ownW], by omega, by omega⟩
  have hsub_hot : Sub (hotW o) (ownW o) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
      · exact ⟨(0x5c200, 0x5c600), by simp [ownW], le_rfl, le_rfl⟩
      · exact ⟨(o.dst, o.dst + 64), by simp [ownW], le_rfl, le_rfl⟩
      · exact ⟨(o.F - 16, o.F + 144), by simp [ownW], le_rfl, by omega⟩
      · exact ⟨(o.F - 16, o.F + 144), by simp [ownW], by omega, by omega⟩
    · split_ifs at hr with hact
      · rw [List.mem_singleton] at hr; subst hr; exact ⟨(o.slot 0, o.slot 0 + 32 * roundL o.r), by simp [ownW, hact], le_rfl, le_rfl⟩
      · exact absurd hr List.not_mem_nil
  have key1 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffa70 ≤ a) → t1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h =>
    mem_nat m1 (by omega) (by simp only [List.mem_singleton, forall_eq]; omega)
  have hrow1 : t1.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r := (key1 _ (by omega) (Or.inr (by omega))).trans hrow
  have hdig1 : ∀ d < (caps o.r).length, t1.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0) := fun d hd =>
    (key1 _ (by omega) (Or.inl (by omega))).trans (hdig d hd)
  have hleaves : HRun t1 (ftsLeavesM seed o.pos o.r o.ow tops mg (o.ds.getD 2 0)) (vmLeafK o.r) (vmLeafB o.r) (fun t2 lv =>
      t2.pc = pcV 117 ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31] s t2 ∧
      MemEqOutside (ownW o) t1 t2 ∧
      VmSaved s o.F t2 ∧
      t2.getReg .x2 = BitVec.ofNat 64 o.F ∧
      t2.getReg .x8 = BitVec.ofNat 64 o.r ∧
      t2.getReg .x19 = (if o.act then BitVec.ofNat 64 o.lf else -1) ∧
      t2.getReg .x21 = BitVec.ofNat 64 (roundL o.r) ∧
      t2.getReg .x22 = BitVec.ofNat 64 (2 ^ roundL o.r) ∧
      t2.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst ∧
      t2.getMem (BitVec.ofNat 64 (o.F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * o.r) ∧
      t2.getMem (BitVec.ofNat 64 (o.F + 120)) = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t2.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r ∧
      (∀ d < (caps o.r).length, t2.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)) ∧
      Arr t2 0x5c200 (2 ^ roundL o.r) (fun j => (lv.map Prod.fst).getD j 0) ∧
      (o.act → o.r = 14 → Nd t2 0x2000 (lv.getD o.lf 0).2)) := by
    unfold ftsLeavesM
    by_cases hr14 : o.r = 14
    · rw [if_pos hr14] at p1 ⊢
      have hrl14 : roundL o.r = 2 := hL.2.2.1 hr14
      have hseed1 : SkSeedInMem t1 seed := ⟨(key1 0x10 (by decide) (Or.inl (by decide))).trans hseed.1,
        (key1 0x18 (by decide) (Or.inl (by decide))).trans hseed.2⟩
      have h14_sub : Sub [hbR, prfR] (ownW o) := by simp [Sub, ownW, hbR, prfR]
      have hg_sub : Sub (gVmR o) (ownW o) := by
        intro r hr; simp only [gVmR, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
        · exact ⟨(0x5c200, 0x5c600), by simp [ownW], by simp [curR], by simp [curR]⟩
        · split_ifs at * with hact
          · exact ⟨(0x2000, 0x2020), by simp [ownW, hact, hr14], le_rfl, by simp⟩
          · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
      refine (vm_prf_run (k := fun sd => seqM (fun x => ftsChainSaveM o.pos 14 o.ow 2 x (o.ds.getD 2 0) (seedNode (sd.getD x 0))) 4 0)
        (K := 4 * 1600 + 24) (B := 4 * 19) p1 (by rw [a8, hr14]) a20 hseed1 fun t2 sd p2 b21 b24 f2 hsd => ?_).mono
        (K' := vmLeafK o.r) (B' := vmLeafB o.r)
        (by rw [vmLeafK, if_pos hr14]; decide) (by rw [vmLeafB, if_pos hr14]) fun _ _ h => h
      have hdig2 : t2.getMem 0x1250#64 = BitVec.ofNat 64 (o.ds.getD 2 0) :=
        (f2.2 _ (by simp [hbR, prfR])).trans (hdig1 2 (by rw [hr14]; decide))
      have hgr := vm_guards_run ok hr14 p2 ((f2.1 .x8 (by decide)).trans (by rw [a8, hr14]))
        ((f2.1 .x19 (by decide)).trans a19) ((f2.1 .x20 (by decide)).trans a20) b21 b24 hdig2 hsd
      refine HRun.andThen (k := 1) hgr fun t3 lv h3 => ?_
      obtain ⟨_, p3, b22, f3, arr3, g3⟩ := h3
      have stD := vblk vGDone (by decide) p3 trivial
      set t4 := vGDone.res.toState t3 with ht4
      have f4 : Fr [] [] t3 t4 := frR rfl rfl _
      have hm14 : MemEqOutside (ownW o) t1 t4 := (memW f2.2 h14_sub).trans (memW f3.2 hg_sub)
      have hkeep_lo : ∀ a, a < 2 ^ 64 → (0x1060 ≤ a ∧ a < 0x2000 ∨ 0x200000 ≤ a) →
          t4.getMem (BitVec.ofNat 64 a) = t1.getMem (BitVec.ofNat 64 a) := fun a ha h =>
        (mem_nat f3.2 ha (by cases h' : o.act <;> simp [gVmR, hbR, curR, h'] <;> omega)).trans
          (mem_nat f2.2 ha (by simp [hbR, prfR]; omega))
      refine ⟨t4, stD, rfl, ?_, hm14, ?_, ?_, ?_, ?_, ?_, ?_,
        (hkeep_lo _ (by omega) (Or.inr (by omega))).trans out1,
        (hkeep_lo _ (by omega) (Or.inr (by omega))).trans rp1,
        (hkeep_lo _ (by omega) (Or.inr (by omega))).trans w1,
        (hkeep_lo _ (by omega) (Or.inr (by omega))).trans hrow1,
        fun d hd => (hkeep_lo _ (by omega) (Or.inl (by omega))).trans (hdig1 d hd),
        fun j hj => by rw [hrl14] at hj; simp only [getD_fst]; exact arr3 j hj,
        fun ha _ => g3 ha⟩
      · exact (((r1.trans f2.1 (by decide) (by decide)).trans f3.1 (fun _ h => h) (by decide)).trans f4.1 (fun _ h => h) (by decide))
      · intro q hq; have hq80 : q.1 < 80 := by revert q hq; decide
        exact (hkeep_lo _ (by omega) (Or.inr (by omega))).trans (sv1 q hq)
      · exact (f4.1 .x2 (by decide)).trans ((f3.1 .x2 (by decide)).trans ((f2.1 .x2 (by decide)).trans a2))
      · exact (f4.1 .x8 (by decide)).trans ((f3.1 .x8 (by decide)).trans ((f2.1 .x8 (by decide)).trans a8))
      · exact (f4.1 .x19 (by decide)).trans ((f3.1 .x19 (by decide)).trans ((f2.1 .x19 (by decide)).trans a19))
      · rw [hrl14]; exact (f4.1 .x21 (by decide)).trans ((f3.1 .x21 (by decide)).trans b21)
      · rw [hrl14]; exact (f4.1 .x22 (by decide)).trans b22
    · rw [if_neg hr14] at p1 ⊢
      have hr14' : o.r < 14 := by omega
      have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL.1
      have hrm : roundL o.r % 18446744073709551616 % 64 = roundL o.r := by omega
      have stR := vblk vR013 (by decide) p1 trivial
      set t2 := vR013.res.toState t1 with ht2
      have f12 : Fr [.x6, .x22, .x23, .x24] [] t1 t2 := frR rfl rfl _
      have b23 : t2.getReg .x23 = BitVec.ofNat 64 (o.ow * 2 ^ roundL o.r % 512) := by
        evV [ht2, vR013.res, a9, a21 hr14, shl_nat, hrm]
        have hmul : o.ow * 2 ^ roundL o.r ≤ 512 * 2 ^ 4 := Nat.mul_le_mul how.le hL16
        have h := VfCommonHelpers.bv_and_mask_eq (BitVec.ofNat 64 (o.ow * 2 ^ roundL o.r)) 9 (by decide)
        rw [bv_ofNat_toNat_of_lt (by omega)] at h; exact h
      have b22 : t2.getReg .x22 = BitVec.ofNat 64 (2 ^ roundL o.r) := by
        evV [ht2, vR013.res, a21 hr14, shl_nat, hrm, Nat.one_mul]
      have b24 : t2.getReg .x24 = 0#64 := rfl
      have p2 : t2.pc = if o.r < 2 then pcV 99 else pcV 86 := by
        evV [ht2, vR013.res, a8, ult_nat (show o.r < 2 ^ 64 by omega) (show 2 < 2 ^ 64 by omega)]
        by_cases h2' : o.r < 2 <;> simp [h2'] <;> rfl
      have b2_2 : t2.getReg .x2 = BitVec.ofNat 64 o.F := (f12.1 .x2 (by decide)).trans a2
      have b2_8 : t2.getReg .x8 = BitVec.ofNat 64 o.r := (f12.1 .x8 (by decide)).trans a8
      have b2_9 : t2.getReg .x9 = BitVec.ofNat 64 o.ow := (f12.1 .x9 (by decide)).trans a9
      have b2_18 : t2.getReg .x18 = BitVec.ofNat 64 src := (f12.1 .x18 (by decide)).trans a18
      have b2_19 : t2.getReg .x19 = (if o.act then BitVec.ofNat 64 o.lf else -1) := (f12.1 .x19 (by decide)).trans a19
      have b2_20 : t2.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) := (f12.1 .x20 (by decide)).trans a20
      have b2_21 : t2.getReg .x21 = BitVec.ofNat 64 (roundL o.r) := (f12.1 .x21 (by decide)).trans (a21 hr14)
      have m12_eq : ∀ a, t2.getMem a = t1.getMem a := fun _ => rfl
      clear_value t2
      by_cases hm : 2 ≤ o.r
      · rw [if_pos hm]
        rw [if_neg (by omega)] at p2
        have hrl3 : roundL o.r = 3 := by unfold roundL; split_ifs <;> omega
        have hpow8 : 2 ^ roundL o.r = 8 := by rw [hrl3]; rfl
        have stM := vblk vR213Pre (by decide) p2 trivial
        set t3 := vR213Pre.res.toState t2 with ht3
        have f23 : Fr [.x5, .x18] [] t2 t3 := frR rfl rfl _
        have h18_3 : t3.getReg .x18 = BitVec.ofNat 64 (0xb0000 + 32 * smLane o.ow) := by
          evV [ht3, vR213Pre.res, b2_9, shr_nat 6 (show o.ow < 2 ^ 64 by omega), shl_nat, bv_ofNat_add]
          unfold smLane; congr 1; omega
        have m23_eq : ∀ a, t3.getMem a = t2.getMem a := fun _ => rfl
        have hpc3 : t3.pc = pcV 90 := rfl
        clear_value t3
        have hrow3 : RowAt t3 o.r mg := fun hl hh i hi j hj =>
          nd_iff.mpr ((nd_iff.mp (row hl hh i hi j hj)).frame (fun a ha => (m23_eq a).trans ((m12_eq a).trans (m1 a ha))) (by omega)
            (by simp only [List.mem_singleton, forall_eq]; omega))
        have hch3 : ∀ x < 8, child o.r o.ow x = o.ow * 8 % 512 + x := fun x hx => by
          have := child_eq (ow := o.ow) hr14' (by rw [hpow8]; exact hx); rwa [hpow8] at this
        obtain ⟨t4, stLp, p4, f34, arr4⟩ := vm_r213_loop_run hr14' hm how hch3 hrow3 hpc3 h18_3
          (by rw [f23.1 .x22 (by decide), b22, hpow8])
          (by rw [f23.1 .x23 (by decide), b23, hpow8])
          (by rw [f23.1 .x24 (by decide), b24])
        have stDn := vblk vR213Done (by decide) p4 trivial
        set t5 := vR213Done.res.toState t4 with ht5
        have f45 : Fr [] [] t4 t5 := frR rfl rfl _
        have hsub_cur : Sub [curR] (ownW o) := by
          simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨(0x5c200, 0x5c600), by simp [ownW], by simp [curR], by simp [curR]⟩
        have hm15 : MemEqOutside (ownW o) t1 t5 := fun a ha => (memW f34.2 hsub_cur a ha).trans ((m23_eq a).trans (m12_eq a))
        have hkeep_lo : ∀ a, a < 2 ^ 64 → (a < 0x5c200 ∨ 0x5c400 ≤ a) →
            t5.getMem (BitVec.ofNat 64 a) = t1.getMem (BitVec.ofNat 64 a) := fun a ha h =>
          (mem_nat f34.2 ha (by simp [curR]; omega)).trans ((m23_eq _).trans (m12_eq _))
        refine (HRun.vmSteps (((stR.trans stM).trans stLp).trans stDn)
          (HRun.ret (a := (List.range (2 ^ roundL o.r)).map fun x => ((mg.getD (child o.r o.ow x) []).getD (smLane o.ow) 0, (0 : Node)))
            ⟨rfl, (((r1.trans f12.1 (by decide) (by decide)).trans f23.1 (fun _ h => h) (by decide)).trans
                f34.1 (fun _ h => h) (by decide)).trans f45.1 (fun _ h => h) (by decide),
             hm15,
             fun q hq => by
               have hq80 : q.1 < 80 := by revert q hq; decide
               exact (hkeep_lo _ (by omega) (Or.inr (by omega))).trans (sv1 q hq),
             (f45.1 .x2 (by decide)).trans ((f34.1 .x2 (by decide)).trans ((f23.1 .x2 (by decide)).trans b2_2)),
             (f45.1 .x8 (by decide)).trans ((f34.1 .x8 (by decide)).trans ((f23.1 .x8 (by decide)).trans b2_8)),
             (f45.1 .x19 (by decide)).trans ((f34.1 .x19 (by decide)).trans ((f23.1 .x19 (by decide)).trans b2_19)),
             (f45.1 .x21 (by decide)).trans ((f34.1 .x21 (by decide)).trans ((f23.1 .x21 (by decide)).trans b2_21)),
             (f45.1 .x22 (by decide)).trans ((f34.1 .x22 (by decide)).trans ((f23.1 .x22 (by decide)).trans b22)),
             (hkeep_lo _ (by omega) (Or.inr (by omega))).trans out1,
             (hkeep_lo _ (by omega) (Or.inr (by omega))).trans rp1,
             (hkeep_lo _ (by omega) (Or.inr (by omega))).trans w1,
             (hkeep_lo _ (by omega) (Or.inr (by omega))).trans hrow1,
             fun d hd => (hkeep_lo _ (by omega) (Or.inl (by omega))).trans (hdig1 d hd),
             fun j hj => by
               rw [hpow8] at hj
               dsimp only
               rw [getD_fst, ← List.getElem_eq_getD (h := by simp [hrl3]; omega), List.getElem_map, List.getElem_range]
               exact arr4 j hj,
             fun _ h => absurd h hr14⟩)).mono
          (by rw [vmLeafK, if_neg hr14, if_neg (by omega)]; simp only [vR013.res, vR213Pre.res, vR213Done.res]; omega)
          (by rw [vmLeafB, if_neg hr14, if_pos hm]) fun _ _ h => h
      · rw [if_neg hm]; rw [if_pos (by omega)] at p2
        have hbc : ∀ x < 2 ^ roundL o.r, child o.r o.ow x = o.ow * 2 ^ roundL o.r % 512 + x := fun x hx => child_eq hr14' hx
        have hT : ∀ x < 2 ^ roundL o.r, Nd t2 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x)) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).1 ∧
            Nd t2 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x) + 32) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).2 := fun x hx => by
          have h := ht hr14 x hx; rw [hbc x hx] at h
          have hchlt : o.ow * 2 ^ roundL o.r % 512 + x < 512 := by rw [← hbc x hx]; exact Nat.mod_lt _ (by decide)
          have hm12 : MemEqOutside [(o.F, o.F + 128)] s t2 := fun a ha => (m12_eq a).trans (m1 a ha)
          exact ⟨h.1.frame hm12 (by omega) (by simp only [List.mem_singleton, forall_eq]; omega),
                 h.2.frame hm12 (by omega) (by simp only [List.mem_singleton, forall_eq]; omega)⟩
        have hlp := vm_r01_loop_run (r := o.r) (ow := o.ow) (L := roundL o.r) (pos := o.pos) (src := src) (bc := o.ow * 2 ^ roundL o.r % 512) (tops := tops)
          p2 (by omega) hL.1 b2_8 b2_18 b2_20 b22 b23 b24 hs8 (by unfold VM_LO; omega) (by omega) hbc hT
        refine (HRun.vmSteps stR hlp).mono
          (by rw [vmLeafK, if_neg hr14, if_pos (by omega)]; simp only [vR013.res]; omega)
          (by rw [vmLeafB, if_neg hr14, if_neg hm]; omega) fun t3 lv h3 => ?_
        obtain ⟨_, p3, f3, arr3⟩ := h3
        have hkeep_lo : ∀ a, a < 2 ^ 64 → (0x1060 ≤ a ∧ a < 0x2000 ∨ 0x200000 ≤ a) →
            t3.getMem (BitVec.ofNat 64 a) = t1.getMem (BitVec.ofNat 64 a) := fun a ha h =>
          (mem_nat f3.2 ha (by simp [hbR, curR]; omega)).trans (m12_eq _)
        have hsub_r01 : Sub [hbR, curR] (ownW o) := by
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
          · exact ⟨(0x5c200, 0x5c600), by simp [ownW], by simp [curR], by simp [curR]⟩
        have hm13 : MemEqOutside (ownW o) t1 t3 := fun a ha => (memW f3.2 hsub_r01 a ha).trans (m12_eq a)
        exact ⟨p3,
          (r1.trans f12.1 (by decide) (by decide)).trans f3.1 (fun _ h => h) (by decide),
          hm13,
          fun q hq => by
            have hq80 : q.1 < 80 := by revert q hq; decide
            exact (hkeep_lo _ (by omega) (Or.inr (by omega))).trans (sv1 q hq),
          (f3.1 .x2 (by decide)).trans b2_2,
          (f3.1 .x8 (by decide)).trans b2_8,
          (f3.1 .x19 (by decide)).trans b2_19,
          (f3.1 .x21 (by decide)).trans b2_21,
          (f3.1 .x22 (by decide)).trans b22,
          (hkeep_lo _ (by omega) (Or.inr (by omega))).trans out1,
          (hkeep_lo _ (by omega) (Or.inr (by omega))).trans rp1,
          (hkeep_lo _ (by omega) (Or.inr (by omega))).trans w1,
          (hkeep_lo _ (by omega) (Or.inr (by omega))).trans hrow1,
          fun d hd => (hkeep_lo _ (by omega) (Or.inl (by omega))).trans (hdig1 d hd),
          fun j hj => by simp only [getD_fst]; exact arr3 j hj,
          fun _ h => absurd h hr14⟩
  unfold ftsOwnerM
  refine (HRun.vmSteps st1 (HRun.bind hleaves (K' := 120 + (hotK o.r + 60) + 336) (B' := climbB o.r (roundL o.r)) fun t2 lv h2' => ?_)).mono
    (by omega) hcost.2 fun _ _ h => h
  obtain ⟨p2, rk2, m12, sv2, b2, b8, b19, b21, b22, out2, rp2, w2, row2, dig2, pre2, guard2⟩ := h2'
  have htail := vm_tail_run (s0 := s) (s := t2) (o := o) (cur := lv.map Prod.fst)
    ok hFvm p2 h2 rk2 sv2 b2 b8 b19 b21 b22 out2 rp2 w2 row2 dig2 pre2
  refine (HRun.bind htail (K' := 0) (B' := 0) fun t3 x h3 => HRun.ret ?_).mono (by omega) (by omega) fun _ _ h => h
  obtain ⟨p3, r3, m23, nL, nR, _, heds⟩ := h3
  refine ⟨p3, r3, (memW m1 hsub_ent).trans (m12.trans (memW m23 hsub_hot)), nL, nR, fun ha h14 => ?_, heds⟩
  exact (guard2 ha h14).frame m23 (by decide) fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [hbR] <;> omega
    · rw [if_pos ha, List.mem_singleton] at hr; subst hr; left; unfold Own.slot slotA; omega

theorem caps_len_eq : ∀ r < 15, (S2795.caps r).length = (CodeW.caps r).length := by decide

/-- **`bgs_build_owner`**, as `FtsOwnerSpec.lean` states it (`VM_CODE_bbo` + `NAT_CODE_bbo_hot`). -/
theorem buildOwner_spec : OwnerSpec ownK ownB := by
  intro s hpc seed gd r ow src dst tops mg act hr how hro hgd hseed hds hbuf htops hmg hsp hvm_sp hhi ha0 ha1 ha2 ha3 ha4
  have hposl : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt; have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt; have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  have hr2 : RODATA_LO = 0xfffa70 := rfl
  obtain ⟨hs8, hs0, -⟩ := hsp
  have hU : gd.pos.U ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide)
  have hU0 : 1 ≤ gd.pos.U := Nat.one_le_two_pow
  have hn : nOwners gd.pos.U r ≤ 512 ∧ (r = 0 → nOwners gd.pos.U r ≤ 64) := by unfold nOwners; split_ifs <;> omega
  have hw : r < 15 → ∀ d, (gd.ch.digits r).getD d 0 ≤ cap r d := fun hr d => by
    rw [CodeW.Choice.digits, dif_pos hr]
    have hk : (gd.ch.wd ⟨r, hr⟩).val < (CodeW.words r).length := by rw [CodeW.words_length r hr]; exact (gd.ch.wd ⟨r, hr⟩).isLt
    obtain ⟨_, _, h⟩ := CodeW.words_spec r hr (CodeW.digitsOf r (gd.ch.wd ⟨r, hr⟩).val) (by rw [CodeW.digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    by_cases hd : d < (CodeW.digitsOf r (gd.ch.wd ⟨r, hr⟩).val).length
    · exact h d hd
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have hd1 : 64 * ow + 64 ≤ 0x8000 ∧ 64 * ow % 8 = 0 := by omega
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 144 := ⟨(s.getReg .x2).toNat - 144, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144) := by rw [← hF]; simp
  let o : Own := ⟨r, ow, gd.pos.nat, F, dst + 64 * ow, gd.ch.leaf r, act, gd.ch.digits r⟩
  have ok : o.Ok := {
    r := hr, F8 := by change F % 8 = 0; omega, F0 := by change _ ≤ F; unfold VM_HI at hvm_sp; omega, F1 := by change F + 144 ≤ _; omega
    d8 := by change (dst + _) % 8 = 0; omega, d0 := by change _ ≤ dst + _; omega, d1 := by change dst + _ + 64 ≤ _; omega
    lf := by change gd.ch.leaf r < 2 ^ roundL r; rw [CodeW.Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt, ds := hw hr }
  have hrun := owner_run (o := o) (src := src) (tops := tops) (seed := seed) hmg ok (by change VM_HI + 16 ≤ F; omega) hpc (lt_of_lt_of_le how hn.1) hposl h2 ha0 ha1 ha2 ha3 ha4
    hgd.pos (by have h := hro (89 + r) (by omega); rw [show RODATA_LO + 8 * (89 + r) = 0xfffd38 + 8 * r by omega] at h; exact h)
    (fun d hd => by have h := hds d (by rw [caps_len_eq r hr]; exact hd); rw [bv_ofNat_add] at h; exact h) hseed (by omega) (by omega) (by omega) (by
      intro hr14 x hx
      change r ≠ 14 at hr14; change x < 2 ^ roundL r at hx
      obtain ⟨hl, ht⟩ := htops.resolve_left hr14
      have hc : child r ow x < tops.length := by
        rw [hl, nOwners, if_neg (by omega)]
        have h5 : child r ow x < 512 := Nat.mod_lt _ (by decide)
        split_ifs with h
        · obtain rfl : r = 0 := by omega
          rw [nOwners, if_pos rfl] at how
          have hx : x < 16 := hx
          have h6 : child 0 ow x ≤ ow * 16 + x := Nat.mod_le _ _
          omega
        · exact h5
      exact ⟨nd_iff.mp (ht _ hc).1, nd_iff.mp (ht _ hc).2⟩)
  refine HybRun.conseq hrun le_rfl ?_
  rintro t x c ⟨h, hcy, hbl⟩ _
  refine ⟨⟨h.pc, h.regs, h.mem.mono fun a ha => ?_⟩, nd_iff.mpr h.left, nd_iff.mpr h.right,
    fun ha => ⟨fun h14 => nd_iff.mpr (h.guard ha h14), fun d hd => nd_iff.mpr (h.eds ha d hd)⟩, hcy, hbl⟩
  have hE : ownW o = [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (dst + 64 * ow, dst + 64 * (ow + 1)), stk s 160] ++
      if act then edgeRange r else [] := by
    have e1 : stk s 160 = (F - 16, F + 144) := Prod.ext (by simp only [stk, hF]; omega) (by simp only [stk, hF])
    have e2 : dst + 64 * (ow + 1) = dst + 64 * ow + 64 := by rw [Nat.mul_succ, Nat.add_assoc]
    have e3 : slotA (1 + ftsEdgeOff r + roundL r) = slotA (1 + ftsEdgeOff r + 0) + 32 * roundL r := by unfold slotA; omega
    rw [e1, e2, edgeRange, e3]; rfl
  rw [hE]; exact ha

end ShrincsGolfCandidate.S2769.Machine.FtsOwn
