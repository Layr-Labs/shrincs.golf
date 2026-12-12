import ShrincsGolfCandidate.Match.Machine.HtSignSib
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.HtSignPath
import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.SgSave
import ShrincsGolfCandidate.Match.Machine.HtSignTreeR
import ShrincsGolfCandidate.Match.Machine.HtSignBlk
import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.KeygenTree
import ShrincsGolfCandidate.Match.TopP
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.Iface

section HtSignCtr_sec
/-! # round 0 of `ht_sign` (2,760): the message call of the accepted pair once more (hybrid VM) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNatWrap

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block c1 := symRun {} (hsC 110 9) (hsP 110) 60
shrincs_block c2 := symRun {} (hsC 129 2) (hsP 129) 60
shrincs_block b9 := symRun {} (hsC 137 3) (hsP 137) 60

/-- Words 110 to 124 (via `hdr_go`): the input of the message call of layer 0, counter 0, landing at native `hdrPad + hash64_go`. -/
theorem c1_run {s : MachineState} {tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 110) (hgp : s.getReg .x3 = 0x1000#64) (hlf : lf < 1024)
    (hF8 : F % 8 = 0) (hFlo : 0xe10000 ≤ F) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg)
    (ka : InMerkle msg.1) (kb : InMerkle msg.2) :
    ∃ t, ColdSteps s 16 16 t ∧ t.pc = SG_PC_hash_merge_m + 40#64 ∧ t.getReg .x1 = hsP 129 ∧
      (∀ j < 6, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tree else if j = 2 then nodeLo0 msg.1 else if j = 3 then nodeLo1 msg.1 else if j = 4 then nodeLo0 msg.2 else if j = 5 then nodeLo1 msg.2 else 0) ∧
      RegsPreserved [.x1, .x6, .x7, .x29, .x30] s t ∧ MemEqOutside [(0x1000, 0x1030)] s t := by
  have ew : TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49 = 4 + 0 * 2 ^ 8 + lf * 2 ^ 12 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have hvl : VM_LO = 0xe00000 := rfl; have hvh : VM_HI = 0xe10000 := rfl
  have s1 : ColdSteps s 9 9 (c1.res.toState s) := hs_steps_cold 110 9 c1 (by decide) s hpc (by
    ev [c1.res, hgp, h2]
    repeat' first | exact accSf0 (by decide) (by decide) (Or.inl (by omega)) | exact accSf0 (by omega) (by omega) (Or.inr (by omega)) | refine ⟨?_, ?_⟩)
  have p1 : (c1.res.toState s).pc = SG_PC_hs_again + 44#64 := by simp only [Result.toState_pc, c1.res, E.eval]; decide
  have u1 : (c1.res.toState s).getReg .x1 = hsP 129 := by simp only [Result.toState_getReg, RegFile.get, c1.res, E.eval]; decide
  have r1 : RegsPreserved [.x1, .x6, .x7, .x29, .x30] s (c1.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1010, 0x1030)] s (c1.res.toState s) := memOne (by decide) fun x hx => by
    have k : ∀ n : Nat, 0x1010 ≤ n → n < 0x1030 → x ≠ BitVec.ofNat 64 n := hx
    ev [c1.res, hgp, h2]; simp [k]
  have w2 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 2)) = nodeLo0 msg.1 := by ev [c1.res, hgp, h2, hm.a0, ADDR_HBUF]; simp
  have w3 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 3)) = nodeLo1 msg.1 := by ev [c1.res, hgp, h2, hm.a1, ADDR_HBUF]; simp
  have w4 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 4)) = nodeLo0 msg.2 := by ev [c1.res, hgp, h2, hm.b0, ADDR_HBUF]; simp
  have w5 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 5)) = nodeLo1 msg.2 := by ev [c1.res, hgp, h2, hm.b1, ADDR_HBUF]; simp
  obtain ⟨t, s2, p2, o0, o1, r2, m2⟩ := hdrGo_run p1 ((r1 .x3 (by decide)).trans hgp) (by decide) hlf
    ((r1 _ (by decide)).trans h20) ((r1 _ (by decide)).trans h21) ((r1 _ (by decide)).trans h22)
  refine ⟨t, s1.trans s2, p2, (r2 _ (by decide)).trans u1, fun j hj => ?_, r1.trans r2 (fun _ h => h) (by decide), fun x hx => ?_⟩
  · rw [ew]
    interval_cases j
    · exact o0
    · exact o1
    · rw [m2 _ (by rng; decide)]; exact w2
    · rw [m2 _ (by rng; decide)]; exact w3
    · rw [m2 _ (by rng; decide)]; exact w4
    · rw [m2 _ (by rng; decide)]; exact w5
  · rngat hx; rw [m2 x (by rng; omega), m1 x (by rng; omega)]

theorem b9_run {s : MachineState} (hpc : s.pc = hsP 137) (hgp : s.getReg .x3 = 0x1000#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = hsP 140 ∧ t.getMem (BitVec.ofNat 64 0x1070) = s.getReg .x18 ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078)] s t := by
  have e4 := shlN (a := 0) (k := 3) (by decide) (by decide)
  have hvl : VM_LO = 0xe00000 := rfl
  refine ⟨_, hs_steps_cold 137 3 b9 (by decide) s hpc ?_, by simp only [Result.toState_pc, b9.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [b9.res, hgp, h20, sh3, e4, Nat.zero_mul, Nat.zero_add]
  · exact accSf0 (by decide) (by decide) (Or.inl (by omega))
  · exact if_pos trivial
  · rw [if_neg (ha _ (by decide) (by decide))]

/-- **Round 0**: the call, then the counter 0 to `ADDR_CTRS`. -/
theorem ag0_spec : Ag0Spec := by
  intro s gd msg F up ds hF hpc hgp hfm ka kb sb hwd hlt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlf := leaf_lt gd.pos (l := 0) (by decide)
  obtain ⟨u, s1, p1, u1, hw, r1, m1⟩ := c1_run hpc hgp hlf hf8 (by omega) (by omega) sb.lr.x2 sb.lr.x20 sb.lr.x21 sb.lr.x22 hfm ka kb
  let ws : Nat → Word := fun j => if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (gd.pos.leafAt 0 % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49)
    else if j = 1 then BitVec.ofNat 64 (htTree 0 gd.pos.nat) else if j = 2 then nodeLo0 msg.1 else if j = 3 then nodeLo1 msg.1 else if j = 4 then nodeLo0 msg.2 else if j = 5 then nodeLo1 msg.2 else 0
  have hh := hyb_hdrPad_hash64_go u p1 ((r1 .x3 (by decide)).trans hgp) ws hw rfl rfl
  have hq : mkQuery 1 le_rfl ws = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2 := rfl
  rw [hq] at hh
  unfold againS0
  refine hsrun s1 (m := 300) (hsbind (m₂ := 200) hh ?_ (by decide)) (by decide)
  rintro z ans c1 ⟨⟨hzp, hzr, hwo⟩, _, _, _, _, hc1c, hc1b, _⟩
  rw [u1, ret_hsP (by decide)] at hzp
  have s2 : ColdSteps z 2 2 (c2.res.toState z) := hs_steps_cold 129 2 c2 (by decide) z hzp (by simp [Result.obligsSafe, c2.res, Oblig.allSafe])
  have p2 : (c2.res.toState z).pc = hsP 137 := by simp only [Result.toState_pc, c2.res, E.eval]; decide
  have v18 : (c2.res.toState z).getReg .x18 = 0#64 := rfl
  have r2 : RegsPreserved [.x18] z (c2.res.toState z) := SymState.regsPreserved rfl z _
  have m2 : ∀ x, (c2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  generalize c2.res.toState z = w at *
  have R1 : RegsPreserved pClob s w := (r1.trans hzr (c := pClob) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)
  obtain ⟨t, s3, p3, c3, r3, m3⟩ := b9_run p2 ((R1 .x3 (by decide)).trans hgp) (sb.lr.keep R1).x20
  have R : RegsPreserved pClob s t := R1.trans r3 (fun _ h => h) (by decide)
  have M : MemEqOutside ag0R s t := fun x hx => by
    unfold ag0R at hx; rngat hx
    rw [m3 x (by rng; omega), m2, hwo x (by rng; omega), m1 x (by rng; omega)]
  refine hsdone (s2.trans s3) (fun c2 _ hc2c hc2b _ c0 _ hc0c hc0b _ => ?_) (by decide)
  refine ⟨p3, sb.lr.keep R, ⟨?_, ?_, hlt⟩, R.mono (by decide), M, ?_⟩
  · rw [ctr_addr, show 0x1070 + 8 * 0 = 0x1070 from rfl, c3, v18]
  · exact wdigs_frame M hwd (by decide) (by unfold ag0R; rng; omega)
  · refine ⟨by simp only [ExecCost.add] at *; rw [hc0b, hc1b, hc2b]; omega, by simp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.S2769.Machine.HtS
end HtSignCtr_sec

section HtSignTop3_sec
/-! # layer 3 is opened, words 231 to 242 of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNatWrap

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block d0 := symRun {} (hsC 163 3) (hsP 163) 60
shrincs_block d1 := symRun {} (hsC 166 3) (hsP 166) 60
shrincs_block d2 := symRun {} (hsC 169 4) (hsP 169) 60
shrincs_block d3 := symRun {} (hsC 173 1) (hsP 173) 60

theorem d0_run {s : MachineState} (hpc : s.pc = hsP 163) (h6 : s.getReg .x6 = BitVec.ofNat 64 0x4420) : ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = hsP 166 ∧ t.getReg .x14 = ADDR_COEF_B ∧
    t.getReg .x20 = BitVec.ofNat 64 3 ∧ RegsPreserved [.x1, .x14, .x20] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 163 3 d0 (by decide) s hpc (by simp [Result.obligsSafe, d0.res, Oblig.allSafe]), by simp only [Result.toState_pc, d0.res, E.eval], rfl,
    (by show s.getReg .x6 + 18446744073709551328#64 = _; rw [h6]; rfl), rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem d1_run {s : MachineState} (hpc : s.pc = hsP 166) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) 3) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_ht_open3 ∧ t.getReg .x1 = hsP 169 ∧ t.getReg .x10 = s.getReg .x22 ∧ t.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3)) ∧
      RegsPreserved [.x1, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.chn
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps_cold 166 3 d1 (by decide) s hpc ?_, by simp only [Result.toState_pc, d1.res, E.eval], rfl, rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have hvh : VM_HI = 0xe10000 := rfl; ev [d1.res, h27]; exact accSf0 (by omega) (by omega) (Or.inr (by omega))
  · ev [d1.res, h27, m3]

theorem d2_run {s : MachineState} (hpc : s.pc = hsP 169) : ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_hs_path ∧ t.getReg .x1 = hsP 173 ∧ t.getReg .x10 = BitVec.ofNat 64 3 ∧
    t.getReg .x11 = s.getReg .x25 ∧ t.getReg .x12 = s.getReg .x23 ∧ RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 169 4 d2 (by decide) s hpc (by simp [Result.obligsSafe, d2.res, Oblig.allSafe]), by simp only [Result.toState_pc, d2.res, E.eval], rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem d3_run {s : MachineState} (hpc : s.pc = hsP 173) : ∃ t, ColdSteps s 1 1 t ∧ t.pc = hsP 174 ∧ t.getReg .x10 = -1 ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 173 1 d3 (by decide) s hpc (by simp [Result.obligsSafe, d3.res, Oblig.allSafe]), by simp only [Result.toState_pc, d3.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem digs_lt {l : Nat} {ds : List Nat} (hl : l < 4) (h : WotsOK l ds) (c : Nat) : ds.getD c 0 < htW l := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge c ds.length with hc | hc
  · rw [List.getElem?_eq_getElem hc]; exact h.2.1 _ (List.getElem_mem hc)
  · rw [List.getElem?_eq_none hc]; interval_cases l <;> decide

theorem top_spec : TopSpec := by
  intro s seed t3 gd F pre ds hF hpc hgp h6 henv hr hw hnd
  have hl4 : 3 < 4 := by decide
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨o1, o2, o3⟩ := off_nums hl4
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn gd.pos hl4
  have e37 : pEnd gd.pos 3 = 37 := (pos_nums gd.pos hl4).2.2.2.2.2.2.2.2.1 rfl
  have hlfN := (pos_nums gd.pos hl4).1
  have hsb := (sib_ok 3 hl4 _ hlfN).1
  have ht0 : htTree 3 gd.pos.nat = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (posNat_lt gd.pos) (by decide))
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨t1, s1, p1, v1, v14, v20, r1, m1⟩ := d0_run hpc h6
  have E1 := henv.same m1
  have M1 : MemEqOutside [] s t1 := fun a _ => m1 a
  have lr1 : LR t1 F 3 3 (topH 3) gd.pos := ⟨(r1 _ (by decide)).trans hr.x2, v20, (r1 _ (by decide)).trans hr.x21, (r1 _ (by decide)).trans hr.x22, (r1 _ (by decide)).trans hr.x23,
    (r1 _ (by decide)).trans hr.x25, (r1 _ (by decide)).trans hr.x27⟩
  have hco := coef_run (i := 166) (by decide) hF hl4 (cbuf (Or.inr rfl)) lr1 E1 p1 ((r1 .x3 (by decide)).trans hgp) v1 v14
  rw [ht0] at hco
  rw [signTopM]
  refine hsrun s1 (m := 200000) (hsbind (m₂ := 84000) hco ?_ (by decide)) (by decide)
  rintro t2 co c2 ⟨p2, r2, m2, hco2, k2⟩
  rw [show ADDR_COEF_B.toNat = 0x4300 from rfl, coR] at m2
  have E2 := E1.frame m2 (by rng; unfold Free; simp only; omega)
  have lr2 := lr1.keep (r2.mono (by decide))
  obtain ⟨t4, s4, p4, v1', v10, v11, r4, m4⟩ := d1_run p2 lr2.x27 (E2.mt hl4)
  have M4 : MemEqOutside [] t2 t4 := fun a _ => m4 a
  have lr4 := lr2.keep (r4.mono (by decide))
  have x2 : (t4.getReg .x2).toNat = F := by rw [lr4.x2, eF]
  have hop := open_run t4 p4 ((r4 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))) (gd.pos.leafAt 3) co ds hlfN (coefB_frame M4 hco2 (by simp)) hw.got.lt
    (wdigs_frame M4 (wdigs_frame m2 (wdigs_frame M1 hw.got.wd (by decide) (by simp)) (by decide) (by rng; omega)) (by decide) (by simp))
    (by unfold StackMS MEMORY_BYTES; rw [x2]; omega) (v10.trans lr2.x22) v11
  refine hsrun s4 (m := 82000) (hsbind (m₂ := 5000) hop ?_ (by decide)) (by decide)
  rintro t5 ⟨_, ch⟩ c5 ⟨⟨p5, r5, m5⟩, hch, k5⟩
  rw [v1', ret_hsP (by decide)] at p5
  simp only [stk, x2] at m5
  have E5 := (E2.same m4).frame m5 (by rng; unfold Free; simp only; omega)
  have lr5 := lr4.keep (r5.mono (by decide))
  obtain ⟨t6, s6, p6, v1'', w10, w11, w12, r6, m6⟩ := d2_run p5
  have lr6 := lr5.keep (r6.mono (by decide))
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (slotA (1 + htChainOff 3), slotA 133), (0x4000, 0x40a0), (0x4300, 0x4428), (F - 304, F)] s t6 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m6, m5 a (by rng; omega), m4, m2 a (by rng; omega), m1]
  obtain ⟨t7, k, hk, s7, p7, P⟩ := path_run (H := 0x50000) (gp := gd.pos) hF hl4 (by decide) (by decide) (by decide) p6 lr6.x2 w10 (w11.trans lr5.x25) (w12.trans lr5.x23)
    (hw.pt.frame M5 (by omega) (by rng; omega)) (E5.same m6).top.pair
  rw [v1'', ret_hsP (by decide)] at p7
  obtain ⟨t8, s8, p8, z10, r8, m8⟩ := d3_run p7
  have m7 := P.mem
  rw [e37] at m7
  have M7 : MemEqOutside [(0x1a20 + 8 * 3, 0x1a20 + 8 * 3 + 8), (mnodeA (laySlot gd.pos 3), mnodeA 37), (F + 160, F + 168)] t6 t8 := fun a ha => (m8 a).trans (m7 a ha)
  have M8 : MemEqOutside [] t7 t8 := fun a _ => m8 a
  have M : MemEqOutside (topR gd.pos F) s t8 := fun a ha => by
    unfold topR at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [M7 a (by rng; omega), M5 a (by rng; omega)]
  have M' := M
  unfold topR at M'
  have R : RegsPreserved allClob s t8 := (((((r1.trans r2 (c := allClob) (by decide) (by decide)).trans r4 (c := allClob) (fun _ h => h) (by decide)).trans r5 (c := allClob) (fun _ h => h) (by decide)).trans r6
    (c := allClob) (fun _ h => h) (by decide)).trans P.regs (c := allClob) (fun _ h => h) (by decide)).trans r8 (fun _ h => h) (by decide)
  refine hsdone ((s6.trans s7).trans s8) (fun c6 _ hc6c hc6b _ c4 _ hc4c hc4b _ c1 _ hc1c hc1b _ => ?_) (by omega)
  have K := cost_add (⟨by omega, by omega⟩ : Cost c1 (30 * 3) 0) (cost_add k2 (cost_add (⟨by omega, by omega⟩ : Cost c4 (30 * 3) 0) (cost_add k5 (⟨by omega, by omega⟩ : Cost c6 (30 * (4 + k + 1)) 0))))
  refine ⟨p8, z10, ⟨?_, ?_, ?_, fun c hc => ?_, fun j hj => ?_⟩, R, M, cost_mono K (by omega) (by omega)⟩
  · rw [← hw.got.ctr, ctr_addr]; exact fr M' (by decide) (by rng; omega)
  · rw [NonceAt, non_addr, m8, P.non, authPath]
  · rw [← hnd]; exact w2_frame hl4 M' hw.rem (by rng; omega)
  · have e : slotA (1 + htChainOff 3 + c) = slotA (1 + htChainOff 3) + 32 * c := by unfold slotA; ring
    exact node_frame M7 (node_frame (rs := []) (fun a _ => m6 a) (hch c hc) (by omega) (by simp)) (by omega) (by rng; omega)
  · have hj' : j < nP gd.pos 3 := hj
    have e : mnodeA (laySlot gd.pos 3 + j) + 32 ≤ mnodeA (pEnd gd.pos 3) := by unfold mnodeA pEnd; omega
    have := node_frame M8 (P.path j hj) (by omega) (by simp)
    rw [authPath]; exact this

end ShrincsGolfCandidate.S2769.Machine.HtS
end HtSignTop3_sec

section HtSignGate_sec
/-!
# Entry and exit of `ht_sign`: `EntrySpec` and `ExitSpec`
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.TR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNatWrap

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Tools -/

macro "evr" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all,
    Oblig.holds, Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem hs_stepsA (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r) (hin : hsIdx i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign (hsIdx i) n hin) s hpc ho

/-! ### Entry and exit -/

shrincs_block c0 := symRun { noAlias := true } (hsC 2 13) (hsP 2) 60
shrincs_block c20 := symRun {} (hsC 174 2) (hsP 174) 60
shrincs_block c21 := symRun {} CODE_restore SG_PC_restore 60

theorem spk (F k : Nat) : BitVec.ofNat 64 (F + 224) + BitVec.ofNat 64 (18446744073709551392 + k) = BitVec.ofNat 64 (F + k) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add (n := 64) 18446744073709551392 k, BitVec.ofNat_add (n := 64) F k, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 224),
    show BitVec.ofNat 64 224 + BitVec.ofNat 64 18446744073709551392 = 0#64 by decide, BitVec.zero_add]

theorem entry_run {s : MachineState} {F : Nat} {msg : Node × Node} (hpc : s.pc = SG_PC_ht_sign) (hgp : s.getReg .x3 = 0x1000#64) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 224))
    {d : Nat} (hd : d ≤ 6) (hu : s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d) (hF0 : 0xe10000 ≤ F)
    (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    ∃ t, ColdSteps s 29 29 t ∧ t.pc = hsP 15 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 0 ∧ Sv s t F ∧ FM t F msg ∧ PT t F d ∧
      RegsPreserved [.x2, .x5, .x6, .x20, .x29] s t ∧ MemEqOutside [(F, F + 168)] s t := by
  -- words 0, 1: `addi sp, sp, -224; jal t4, save`: the shared save block stores `s11 .. s0, ra` (`SgSave`).
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hvh : VM_HI = 0xe10000 := rfl
  obtain ⟨u, su, pu, u2, ur, us, um⟩ := pro_spec_cold (CodeAt.sub codeAt_SG_ht_sign 0 2 (by decide +kernel))
    (hs_cold_all 0 (by decide)) (hs_cold_all 1 (by decide)) 0 (by decide)
    0xf20#12 0xaf4#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 224 _ h2 (by decide) (by decide) (by omega)) hF8 (by rw [hms]; omega)
    (fun i _ hi => Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  have uR : ∀ r, r ≠ .x2 → r ≠ .x29 → u.getReg r = s.getReg r := ur
  have g0 : u.getMem (BitVec.ofNat 64 F) = s.getReg .x1 := by
    have h := SgSave.slot_at us 12 0 (by decide) (by decide) rfl; rw [Nat.add_zero] at h; exact h
  have g1 : u.getMem (BitVec.ofNat 64 (F + 8)) = s.getReg .x8 := SgSave.slot_at us 11 8 (by decide) (by decide) rfl
  have g2 : u.getMem (BitVec.ofNat 64 (F + 16)) = s.getReg .x9 := SgSave.slot_at us 10 16 (by decide) (by decide) rfl
  have g3 : u.getMem (BitVec.ofNat 64 (F + 24)) = s.getReg .x18 := SgSave.slot_at us 9 24 (by decide) (by decide) rfl
  have g4 : u.getMem (BitVec.ofNat 64 (F + 32)) = s.getReg .x19 := SgSave.slot_at us 8 32 (by decide) (by decide) rfl
  have g5 : u.getMem (BitVec.ofNat 64 (F + 40)) = s.getReg .x20 := SgSave.slot_at us 7 40 (by decide) (by decide) rfl
  have g6 : u.getMem (BitVec.ofNat 64 (F + 48)) = s.getReg .x21 := SgSave.slot_at us 6 48 (by decide) (by decide) rfl
  have g7 : u.getMem (BitVec.ofNat 64 (F + 56)) = s.getReg .x22 := SgSave.slot_at us 5 56 (by decide) (by decide) rfl
  have g8 : u.getMem (BitVec.ofNat 64 (F + 64)) = s.getReg .x23 := SgSave.slot_at us 4 64 (by decide) (by decide) rfl
  have g9 : u.getMem (BitVec.ofNat 64 (F + 72)) = s.getReg .x24 := SgSave.slot_at us 3 72 (by decide) (by decide) rfl
  have g10 : u.getMem (BitVec.ofNat 64 (F + 80)) = s.getReg .x25 := SgSave.slot_at us 2 80 (by decide) (by decide) rfl
  have g11 : u.getMem (BitVec.ofNat 64 (F + 88)) = s.getReg .x26 := SgSave.slot_at us 1 88 (by decide) (by decide) rfl
  have g12 : u.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x27 := SgSave.slot_at us 0 96 (by decide) (by decide) rfl
  have uo : MemEqOutside [(F, F + 104)] s u := SgSave.save_out (by omega) um 104 (by decide)
  have u10 := uR .x10 (by decide) (by decide); have u11 := uR .x11 (by decide) (by decide); have u12 := uR .x12 (by decide) (by decide)
  have u13 := uR .x13 (by decide) (by decide); have u14 := uR .x14 (by decide) (by decide); have u15 := uR .x15 (by decide) (by decide)
  have ac : ∀ k : Nat, k % 8 = 0 → k < 184 → safeAccessValid (BitVec.ofNat 64 (F + k)) 8 = true := fun k h1 h2 => accSf0 (by omega) (by omega) (Or.inr (by omega))
  have hi64 : F + 168 < 2 ^ 64 := by omega
  have q : ∀ i j : Nat, i < 200 → j < 200 → (BitVec.ofNat 64 (F + i) = BitVec.ofNat 64 (F + j) ↔ i = j) := fun i j hi hj =>
    ⟨fun h => by by_contra hne; exact ofNat_ne (by omega) (by omega) (by omega) h, fun h => by rw [h]⟩
  have q0 : ∀ j : Nat, 0 < j → j < 200 → (BitVec.ofNat 64 F = BitVec.ofNat 64 (F + j)) = False := fun j h0 hj => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have z : ∀ k : Nat, k < 200 → (4376#64 = BitVec.ofNat 64 (F + k)) = False := fun k hk => eq_false (ofNat_ne (a := 4376) (by decide) (by omega) (by omega))
  have z' : ∀ k : Nat, k < 200 → (BitVec.ofNat 64 (F + k) = 4376#64) = False := fun k hk => eq_false (ofNat_ne (b := 4376) (by omega) (by decide) (by omega))
  have az : safeAccessValid 4376#64 8 = true := by decide
  have hu' : u.getMem 4376#64 = BitVec.ofNat 64 d := by
    rw [uo _ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; rw [show (4376#64 : Word).toNat = 4376 from rfl]; omega]; exact hu
  have u3 := (uR .x3 (by decide) (by decide)).trans hgp
  have st := hs_steps_coldA 2 13 c0 (by decide) u (pu.trans (by decide)) (by
    simp only [Result.obligsSafe, c0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, u2, u3, bv_ofNat_add, Nat.reduceAdd]
    simp [ac, z, z', az])
  refine ⟨_, PSteps.of_eq (su.trans st) rfl rfl, by simp only [Result.toState_pc, c0.res, E.eval]; decide, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, c0.res, RegFile.get, E.eval, BinOp.eval, u2]
  · intro i hi
    interval_cases i <;>
      simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, bv_ofNat_add,
        Nat.mul_zero, Nat.add_zero, BitVec.add_zero, Nat.reduceMul, Nat.reduceAdd] <;> simp [q, q0, svR, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]
  · constructor <;>
      simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, bv_ofNat_add, Nat.reduceAdd] <;>
      simp [q, u10, u11, u12, u13, u14, u15, hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2]
  · rw [PT]
    simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, u3, bv_ofNat_add, Nat.reduceAdd, hu']
    interval_cases d <;> simp [mnodeA]
  · have rsu : RegsPreserved [.x2, .x29] s u := fun r hr => uR r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
    have rut : RegsPreserved [.x5, .x6, .x20] u (c0.res.toState u) := SymState.regsPreserved rfl u _
    exact rsu.trans rut (by decide) (by decide)
  · intro a ha
    have ha' := ha _ List.mem_cons_self; simp only at ha'
    have k : ∀ n : Nat, n < 168 → a ≠ BitVec.ofNat 64 (F + n) := fun n hn e => by
      rw [e, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega
    have k0 : a ≠ BitVec.ofNat 64 F := by simpa using k 0 (by decide)
    have : (c0.res.toState u).getMem a = u.getMem a := by
      simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, bv_ofNat_add, Nat.reduceAdd]
      simp [k, k0]
    rw [this, uo a fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; rcases ha' with h | h <;> [left; right] <;> omega]

set_option maxHeartbeats 800000 in
theorem exit_run {s0 s : MachineState} {F : Nat} (hpc : s.pc = hsP 174) (hF8 : F % 8 = 0) (hF0 : 0xe10000 ≤ F) (hF : F + 224 ≤ 2 ^ 24) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 224))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hs : Sv s0 s F) (hr : RegsPreserved (.x2 :: allClob) s0 s) :
    ∃ t, ColdSteps s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, st, pt, v5, r1, m1⟩ : ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_restore ∧ t.getReg .x5 = BitVec.ofNat 64 (F + 224) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    ⟨_, hs_steps_cold 174 2 c20 (by decide) s hpc (by simp [Result.obligsSafe, c20.res, Oblig.allSafe]), by simp only [Result.toState_pc, c20.res, E.eval], by evr [c20.res, h2],
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have h2' : t.getReg .x2 = BitVec.ofNat 64 F := (r1 _ (by decide)).trans h2
  have hs' : Sv s0 t F := fun i hi => (m1 _).trans (hs i hi)
  have g := fun i hi => hs' i hi
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide); have g4 := g 4 (by decide); have g5 := g 5 (by decide)
  have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide); have g9 := g 9 (by decide); have g10 := g 10 (by decide); have g11 := g 11 (by decide)
  have g12 := g 12 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have hvh : VM_HI = 0xe10000 := rfl
  have su := symRun_cold_sound c21 codeAt_SG_restore t pt (by
    evr [c21.res, h2']
    repeat' first | trivial | exact accSf0 (by omega) (by omega) (Or.inr (by omega)) | refine ⟨?_, ?_⟩) (hcs := by decide +kernel) (hcold := by decide +kernel)
  have hp : RegsPreserved (.x2 :: .x5 :: svR) t (c21.res.toState t) := SymState.regsPreserved rfl t _
  refine ⟨_, st.trans su, ?_, (hp _ (by decide)).trans (r1 _ (by decide)), ?_, fun a => (SymState.memEq_of_nil rfl t _ a).trans (m1 a)⟩
  · evr [c21.res, h2', g0]; rfl
  · intro r hrc
    by_cases hm : r ∈ Reg.x2 :: svR
    · simp only [svR, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · evr [c21.res, v5, h0]
      · exact absurd (by decide) hrc
      all_goals evr [c21.res, h2', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]; rfl
    · have h5 : r ≠ .x5 := by rintro rfl; exact hrc (by decide)
      have hn : r ∉ Reg.x2 :: .x5 :: svR := by simp only [List.mem_cons, not_or] at hm ⊢; exact ⟨hm.1, h5, hm.2⟩
      rw [hp r hn, r1 r (by simpa using h5), hr r ?_]
      revert hrc hm; cases r <;> decide

end TR

theorem entrySpec : EntrySpec := fun _ _ _ _ hF hpc hgp h2 hd hu hL hR => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.entry_run hpc hgp hF.f8 (by omega) h2 hd hu (by omega) hL hR

theorem exitSpec : ExitSpec := fun _ _ _ hF hpc h0 h2 hs hr => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.exit_run hpc hF.f8 (by omega) (by omega) h0 h2 hs hr

end ShrincsGolfCandidate.S2769.Machine.HtS
end HtSignGate_sec

section HtSignAgain_sec
/-!
# The end of a tree round: word 109 of `ht_sign` and `hs_again` (hybrid VM)
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.TR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNatWrap

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- The repeated call, after a success. -/
def askTop (tr lf l : Nat) : Nat ⊕ (LayerOut × List Nat) → OracleComp HashSpec (Nat ⊕ (LayerOut × List Nat))
  | .inl k => pure (.inl k)
  | .inr x => do
    let _ ← hQuery (wireHWots (l + 1) tr lf 0 x.1.top.1 x.1.top.2)
    pure (.inr x)

/-- The repeated call is the last one of the tree. -/
theorem signTree_again (U : WordFn) (seed : BitVec 128) (p : HTPos) (l ctr : Nat) (pre up : Pre) (ds : List Nat) : signTreeS (againU U) seed p l ctr pre up ds =
    signTreeS U seed p l ctr pre up ds >>= askTop (htTree (l + 1) p.nat) (p.leafAt (l + 1)) l := by
  simp only [signTreeS, htTreeU, againU, bind_assoc]
  refine bind_congr fun lv => bind_congr fun r => ?_
  rcases r with _ | ⟨q, a⟩
  · simp only [pure_bind, askTop]
  · simp only [pure_bind, bind_assoc, askTop, nodesOf, upCtx, if_true]

shrincs_block a0 := symRun {} (hsC 109 1) (hsP 109) 60
shrincs_block a1 := symRun { noAlias := true } (CODE_hs_again.take 10) SG_PC_hs_again 60
shrincs_block a2 := symRun {} ((CODE_hs_again.drop 10).take 1) (SG_PC_hs_again + 40#64) 60

/-- The block of the call (`CODE_hs_again[0..9]` + `hdr_go`). -/
theorem a1_run {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = SG_PC_hs_again) (hgp : s.getReg .x3 = 0x1000#64) (hl : l < 3) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    ∃ t, ColdSteps s 17 17 t ∧ t.pc = SG_PC_hash_merge_m + 40#64 ∧ t.getReg .x1 = SG_PC_hs_again + 40#64 ∧
      (∀ j < 6, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tr else if j = 2 then nodeLo0 a else if j = 3 then nodeLo1 a else if j = 4 then nodeLo0 b else if j = 5 then nodeLo1 b else 0) ∧
      RegsPreserved [.x1, .x6, .x7] s t ∧ MemEqOutside [(0x1000, 0x1030)] s t := by
  obtain ⟨a0', a1', _⟩ := ha
  obtain ⟨b0', b1', _⟩ := hb
  simp only [bv_ofNat_add, Nat.reduceAdd] at a0' a1' b0' b1'
  have ew : TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49 = 4 + (l + 1) * 2 ^ 8 + lf * 2 ^ 12 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : l + 1 < 16), Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have hc : CodeAt signImage SG_PC_hs_again (CODE_hs_again.take 10) := by have := CodeAt.sub codeAt_SG_hs_again 0 10 (by decide); simpa using this
  have s1 : ColdSteps s 10 10 (a1.res.toState s) := symRun_cold_sound a1 hc s hpc (by ev [a1.res, hgp]; decide)
  have p1 : (a1.res.toState s).pc = SG_PC_hs_again + 44#64 := by simp only [Result.toState_pc, a1.res, E.eval]; decide
  have u1 : (a1.res.toState s).getReg .x1 = SG_PC_hs_again + 40#64 := by simp only [Result.toState_getReg, RegFile.get, a1.res, E.eval]; decide
  have r1 : RegsPreserved [.x1, .x6, .x7] s (a1.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1010, 0x1030)] s (a1.res.toState s) := memOne (by decide) fun x hx => by
    have k : ∀ n : Nat, 0x1010 ≤ n → n < 0x1030 → x ≠ BitVec.ofNat 64 n := hx
    ev [a1.res, hgp]; simp [k]
  have w2 : (a1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 2)) = nodeLo0 a := by ev [a1.res, hgp, ADDR_HBUF]; simp [a0']
  have w3 : (a1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 3)) = nodeLo1 a := by ev [a1.res, hgp, ADDR_HBUF]; simp [a1']
  have w4 : (a1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 4)) = nodeLo0 b := by ev [a1.res, hgp, ADDR_HBUF]; simp [b0']
  have w5 : (a1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 5)) = nodeLo1 b := by ev [a1.res, hgp, ADDR_HBUF]; simp [b1']
  obtain ⟨t, s2, p2, o0, o1, r2, m2⟩ := hdrGo_run p1 ((r1 .x3 (by decide)).trans hgp) (by omega) hlf
    ((r1 _ (by decide)).trans h20) ((r1 _ (by decide)).trans h21) ((r1 _ (by decide)).trans h22)
  refine ⟨t, s1.trans s2, p2, (r2 _ (by decide)).trans u1, fun j hj => ?_, r1.trans r2 (fun _ h => h) (by decide), fun x hx => ?_⟩
  · rw [ew]
    interval_cases j
    · exact o0
    · exact o1
    · rw [m2 _ (by rng; decide)]; exact w2
    · rw [m2 _ (by rng; decide)]; exact w3
    · rw [m2 _ (by rng; decide)]; exact w4
    · rw [m2 _ (by rng; decide)]; exact w5
  · rngat hx; rw [m2 x (by rng; omega), m1 x (by rng; omega)]

/-- Word 109 and `hs_again`. -/
theorem again_run {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = hsP 109) (hgp : s.getReg .x3 = 0x1000#64) (hl : l < 3) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    HybRun s (hQuery (wireHWots (l + 1) tr lf 0 a b)) 1000 (fun t _ c => t.pc = hsP 140 ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 1000 1) := by
  have s0 : ColdSteps s 1 1 (a0.res.toState s) := hs_steps_cold 109 1 a0 (by decide) s hpc (by simp [Result.obligsSafe, a0.res, Oblig.allSafe])
  have r0 : RegsPreserved [] s (a0.res.toState s) := SymState.regsPreserved rfl s _
  have m0 : ∀ x, (a0.res.toState s).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have p0 : (a0.res.toState s).pc = SG_PC_hs_again := by simp only [Result.toState_pc, a0.res, E.eval]
  generalize a0.res.toState s = s' at *
  have M0 : MemEqOutside [] s s' := fun x _ => m0 x
  obtain ⟨u, s1, p1, u1, hw, r1, m1⟩ := a1_run p0 ((r0 _ (by simp)).trans hgp) hl hlf ((r0 _ (by simp)).trans h20) ((r0 _ (by simp)).trans h21) ((r0 _ (by simp)).trans h22)
    (node_frame M0 ha (by decide) (by simp)) (node_frame M0 hb (by decide) (by simp)) ka kb
  let ws : Nat → Word := fun j => if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49)
    else if j = 1 then BitVec.ofNat 64 tr else if j = 2 then nodeLo0 a else if j = 3 then nodeLo1 a else if j = 4 then nodeLo0 b else if j = 5 then nodeLo1 b else 0
  have hh := hyb_hdrPad_hash64_go u p1 ((r1 .x3 (by decide)).trans ((r0 _ (by simp)).trans hgp)) ws hw rfl rfl
  have hq : mkQuery 1 le_rfl ws = wireHWots (l + 1) tr lf 0 a b := rfl
  rw [hq] at hh
  have hBind := hh.bind (ideal₂ := fun ans => pure ans) (m₂ := 30)
    (P₂ := fun _ _ c1 t _ c2 => ∀ c0 : ExecCost, c0.steps ≤ 29 * 18 → c0.cycles ≤ 30 * 18 → c0.blocks = 0 → c0.calls = 0 →
      t.pc = hsP 140 ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12] s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost (c0.add (c1.add c2)) 1000 1) (by
    rintro z ans c1 ⟨⟨hzp, hzr, hwo⟩, _, _, _, _, hc1c, hc1b, _⟩ _
    rw [u1, show (SG_PC_hs_again + 40#64) &&& ~~~1#64 = SG_PC_hs_again + 40#64 by decide] at hzp
    have s2 := symRun_cold_sound a2 (CodeAt.sub codeAt_SG_hs_again 10 1 (by decide)) z hzp (by simp [Result.obligsSafe, a2.res, Oblig.allSafe])
    have r3 : RegsPreserved [] z (a2.res.toState z) := SymState.regsPreserved rfl z _
    have m3 : ∀ x, (a2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
    have ha2 : a2.res.steps = 1 := rfl
    refine hsdone s2 (fun c2 _ hc2c hc2b _ c0 _ hc0c hc0b _ => ?_) (by decide)
    refine ⟨by simp only [Result.toState_pc, a2.res, E.eval]; decide, fun r hr => ?_, fun x hx => ?_,
      ⟨by simp only [ExecCost.add, ha2] at *; rw [hc0b, hc1b, hc2b]; omega, by simp only [ExecCost.add] at *; omega⟩⟩
    · rw [r3 r (by simp), hzr r (by revert hr; cases r <;> decide), r1 r (by revert hr; cases r <;> decide), r0 r (by simp)]
    · rngat hx; rw [m3, hwo x (by rng; omega), m1 x (by rng; omega), m0])
  rw [bind_pure] at hBind
  exact hsrun (s0.trans s1) (hBind.conseq le_rfl (by rintro t ans _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)) (by decide)

/-- **One tree of `ht_sign` (hybrid VM).** -/
theorem tree_round (hT : HtTreeUHyb) : TreeRSpec := by
  intro s seed t3 gd F l ctr pre up ds hF hl hpc hgp env wt sb h8
  obtain ⟨hlo, hhi, _⟩ := hF.num
  have hlu : gd.pos.leafAt (l + 1) < 1024 := lt_of_lt_of_le (pos_nums gd.pos (l := l + 1) (by omega)).1 ((by decide : ∀ k < 4, htN k ≤ 1024) _ (by omega))
  have hLu : htL (l + 1) ≤ 22 := by interval_cases l <;> decide
  obtain ⟨o1, o2, o3⟩ := off_nums (l := l) (by omega)
  obtain ⟨_, _, _, _, h37, _, _, hnext, _, _⟩ := pos_nums gd.pos (l := l) (by omega)
  have hmA : ∀ j, mnodeA j = 0x30a0 + 32 * j := fun _ => rfl
  rw [signTree_again]
  have hm := mid_run hT s seed t3 gd F l ctr pre up ds hF hl hpc hgp env wt sb h8
  refine hsbind (m₂ := 1100) hm ?_ (by omega)
  rintro t1 res c1 ⟨r1, m1, k1, hres⟩
  cases res with
  | inl k =>
    obtain ⟨rfl, p1, v10⟩ := hres
    refine hsdone (PSteps.refl _) (fun c0 _ hc0c hc0b _ => ⟨r1, m1, cost_mono (cost_add k1 (⟨by omega, by omega⟩ : Cost c0 0 0)) (by omega) (by omega), rfl, p1, v10⟩) (by decide)
  | inr x =>
    obtain ⟨o, d⟩ := x
    obtain ⟨p1, lr1, got1, lm1, pt1, ⟨ha, hb⟩, ka, kb⟩ := hres
    unfold askTop
    have hA := again_run p1 ((r1 .x3 (by decide)).trans hgp) hl hlu lr1.x20 lr1.x21 lr1.x22 ha hb ka kb
    refine hsbind (m₂ := 0) hA ?_ (by decide)
    rintro t2 _ c2 ⟨p2, r2, m2, k2⟩
    have r2' : RegsPreserved allClob t1 t2 := r2.mono (by decide)
    have M : MemEqOutside (treeR gd.pos l F) s t2 := fun a ha => by
      unfold treeR uMem at ha; simp only [List.cons_append, List.nil_append, ADDR_UB] at ha
      rngat ha
      rw [m2 a (by rng; omega), m1 a (by unfold treeR uMem; simp only [List.cons_append, List.nil_append, ADDR_UB]; rng; omega)]
    refine hsdone (PSteps.refl _) (fun c0 _ hc0c hc0b _ => ?_) (by decide)
    refine ⟨r1.trans r2' (fun _ h => h) (fun _ h => h), M, cost_mono (cost_add k1 (cost_add k2 (⟨by omega, by omega⟩ : Cost c0 0 0))) (by omega) (by omega),
      p2, LR.keep lr1 r2 (by decide), ⟨?_, wdigs_frame m2 got1.wd hLu (by rng; omega), got1.lt⟩, ?_, pt1.frame m2 (by omega) (by rng; omega)⟩
    · rw [← got1.ctr, ctr_addr]; exact fr m2 (by omega) (by rng; omega)
    · refine ⟨?_, ?_, w2_frame (by omega) m2 lm1.rem (by rng; omega), fun c hc => ?_, fun j hj => ?_⟩
      · rw [← lm1.ctr, ctr_addr]; exact fr m2 (by omega) (by rng; omega)
      · have := lm1.nonce; rw [NonceAt, non_addr] at this ⊢; exact (fr m2 (by omega) (by rng; omega)).trans this
      · have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
        exact node_frame m2 (lm1.chains c hc) (by omega) (by rng; omega)
      · have hj' : j < nP gd.pos l := hj
        have hnx : laySlot gd.pos (l + 1) = laySlot gd.pos l + nP gd.pos l := hnext hl
        have e : mnodeA (laySlot gd.pos l + j) + 32 ≤ mnodeA 37 := by unfold mnodeA; omega
        exact node_frame m2 (lm1.path j hj) (by rw [hmA]; omega) (by rng; rw [hmA]; omega)

end ShrincsGolfCandidate.S2769.Machine.HtS.TR
end HtSignAgain_sec

section HtSignKeep_sec
/-! # `hs_keep`: the layer whose word is known waits for its tree -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNatWrap

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block k0 := symRun { noAlias := true } (hsC 140 9) (hsP 140) 60
shrincs_block k1 := symRun {} (hsC 149 4) (hsP 149) 60
shrincs_block k2 := symRun {} (hsC 153 3) (hsP 153) 60
shrincs_block k3 := symRun {} (hsC 156 4) (hsP 156) 60
shrincs_block k4 := symRun {} (hsC 160 3) (hsP 160) 60

theorem k0_run {s : MachineState} {F : Nat} {nd : Node} (hpc : s.pc = hsP 140) (hgp : s.getReg .x3 = 0x1000#64) (hF : Fr F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hn : NodeAt s (BitVec.ofNat 64 (F + 168)) nd) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = hsP 149 ∧ NodeAt t ADDR_AUTH0 nd ∧ t.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * 0) ∧ t.getReg .x6 = BitVec.ofNat 64 0x4420 ∧
      RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1360, 0x1378)] s t := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨n0, n1, n2⟩ := hn
  simp only [bv_ofNat_add, Nat.add_assoc, Nat.reduceAdd] at n0 n1 n2
  have q : ∀ i j : Nat, i < 2 ^ 21 → j < 200 → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps_coldA 140 9 k0 (by decide) s hpc ?_, by simp only [Result.toState_pc, k0.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, rfl, rfl,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · have hvh : VM_HI = 0xe10000 := rfl; ev [k0.res, hgp, h2]
    repeat' first | exact (q _ _ (by decide) (by decide)) | exact (q _ _ (by decide) (by decide)).symm | exact accSf0 (by omega) (by omega) (Or.inr (by omega)) | decide | refine ⟨?_, ?_⟩
  · ev [k0.res, hgp, h2, n0, n1, n2]; first | rfl | simp [ADDR_AUTH0]
  · ev [k0.res, hgp, h2, n0, n1, n2]; first | rfl | simp [ADDR_AUTH0]
  · ev [k0.res, hgp, h2, n0, n1, n2]; first | rfl | simp [ADDR_AUTH0]
  · ev [k0.res, hgp, h2]
    exact ((if_neg (ha 4976 (by decide) (by decide))).trans ((if_neg (ha 4968 (by decide) (by decide))).trans (if_neg (ha 4960 (by decide) (by decide)))))

theorem k1_run {s : MachineState} {i : Nat} (hpc : s.pc = hsP 149) (hi : i < 36) (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * i)) (h6 : s.getReg .x6 = BitVec.ofNat 64 0x4420) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = (if i + 1 < 36 then hsP 149 else hsP 153) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * (i + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0x4300 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0x4700 + 8 * i)) ∧ RegsPreserved [.x5, .x7] s t ∧ MemEqOutside [(0x4300 + 8 * i, 0x4300 + 8 * i + 8)] s t := by
  have a1 : 0x4300 + 8 * i + 1024 = 0x4700 + 8 * i := by omega
  refine ⟨_, hs_steps_cold 149 4 k1 (by decide) s hpc ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [k1.res, h5, h6, a1]
  · have hvl : VM_LO = 0xe00000 := rfl; exact ⟨accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega))⟩
  · rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [decide_eq_true_eq]
    by_cases h : i + 1 < 36
    · rw [if_pos h, if_pos (by omega)]; decide
    · rw [if_neg h, if_neg (by omega)]; decide
  · rw [show 0x4300 + 8 * i + 8 = 0x4300 + 8 * (i + 1) by omega]
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem copyC_run : ∀ (r i : Nat) (s : MachineState), i + (r + 1) = 36 → s.pc = hsP 149 → s.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * i) → s.getReg .x6 = BitVec.ofNat 64 0x4420 →
    ∃ t, ColdSteps s (4 * (r + 1)) (4 * (r + 1)) t ∧ t.pc = hsP 153 ∧ t.getReg .x5 = BitVec.ofNat 64 0x4420 ∧
      (∀ j, i ≤ j → j < 36 → t.getMem (BitVec.ofNat 64 (0x4300 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x4700 + 8 * j))) ∧ RegsPreserved [.x5, .x7] s t ∧
      MemEqOutside [(0x4300 + 8 * i, 0x4420)] s t := by
  intro r
  induction r with
  | zero =>
    intro i s hi hpc h5 h6
    obtain rfl : i = 35 := by omega
    obtain ⟨t, st, p, v5, w, r1, m1⟩ := k1_run hpc (by decide) h5 h6
    exact ⟨t, st, p, v5, fun j h1 h2 => by obtain rfl : j = 35 := by omega
                                           exact w, r1, m1⟩
  | succ r ih =>
    intro i s hi hpc h5 h6
    obtain ⟨t, st, p, v5, w, r1, m1⟩ := k1_run hpc (by omega) h5 h6
    rw [if_pos (by omega)] at p
    obtain ⟨u, su, pu, v5', w', r2, m2⟩ := ih (i + 1) t (by omega) p v5 ((r1 _ (by decide)).trans h6)
    refine ⟨u, PSteps.of_eq (st.trans su) (by ring) (by ring), pu, v5', fun j h1 h2 => ?_, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h
      · rw [fr m2 (by omega) (by rng; omega), w]
      · rw [w' j h h2, fr m1 (by omega) (by rng; omega)]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m2 a (by rng; omega), m1 a (by rng; omega)]

/-- The pointer to the last coefficient moves with them. -/
theorem k2_run {s : MachineState} (hpc : s.pc = hsP 153) (h5 : s.getReg .x5 = BitVec.ofNat 64 0x4420) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = hsP 156 ∧ t.getMem (BitVec.ofNat 64 0x4420) = s.getMem (BitVec.ofNat 64 0x4820) + 18446744073709550592#64 ∧
      RegsPreserved [.x7] s t ∧ MemEqOutside [(0x4420, 0x4428)] s t := by
  refine ⟨_, hs_steps_cold 153 3 k2 (by decide) s hpc ?_, by simp only [Result.toState_pc, k2.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [k2.res, h5, Nat.reduceAdd]
  · have hvl : VM_LO = 0xe00000 := rfl; exact ⟨accSf0 (by decide) (by decide) (Or.inl (by omega)), accSf0 (by decide) (by decide) (Or.inl (by omega))⟩
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem k3_run {s : MachineState} {F : Nat} (hpc : s.pc = hsP 156) (hF : Fr F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = hsP 160 ∧ t.getMem (BitVec.ofNat 64 (F + 192)) = s.getReg .x21 ∧ t.getMem (BitVec.ofNat 64 (F + 200)) = s.getReg .x22 ∧
      t.getMem (BitVec.ofNat 64 (F + 208)) = s.getReg .x23 ∧ t.getMem (BitVec.ofNat 64 (F + 216)) = s.getReg .x27 ∧ RegsPreserved [] s t ∧ MemEqOutside [(F + 192, F + 224)] s t := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have q : ∀ i j : Nat, i < 224 → j < 224 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps_cold 156 4 k3 (by decide) s hpc ?_, by simp only [Result.toState_pc, k3.res, E.eval]; decide, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [k3.res, h2]
  · have hvh : VM_HI = 0xe10000 := rfl; exact ⟨accSf0 (by omega) (by omega) (Or.inr (by omega)), accSf0 (by omega) (by omega) (Or.inr (by omega)), accSf0 (by omega) (by omega) (Or.inr (by omega)), accSf0 (by omega) (by omega) (Or.inr (by omega))⟩
  · simp [q]
  · simp [q]
  · simp [q]
  · simp
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem k4_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 160) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = (if l < 3 then hsP 15 else hsP 163) ∧ t.getReg .x20 = BitVec.ofNat 64 (l + 1) ∧ RegsPreserved [.x5, .x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps_cold 160 3 k4 (by decide) s hpc (by simp [Result.obligsSafe, k4.res, Oblig.allSafe]), ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [k4.res, h20]
  interval_cases l <;> decide

/-- Coefficients at `0x4300` after the copy. -/
theorem coef_copy {s t : MachineState} {cs : List Nat} (h : CoefAt s 0x4700#64 cs) (hm : ∀ j < 36, t.getMem (BitVec.ofNat 64 (0x4300 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x4700 + 8 * j)))
    (hl : t.getMem (BitVec.ofNat 64 0x4420) = s.getMem (BitVec.ofNat 64 0x4820) + 18446744073709550592#64) : CoefAt t ADDR_COEF_B cs := by
  have h9 := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := h.mem i hi
    have e : (0x4700#64 : Word) = BitVec.ofNat 64 0x4700 := rfl
    have e' : (ADDR_COEF_B : Word) = BitVec.ofNat 64 0x4300 := rfl
    have e8 : (8#64 : Word) = BitVec.ofNat 64 8 := rfl
    have e16 : (16#64 : Word) = BitVec.ofNat 64 16 := rfl
    rw [e, bv_ofNat_add] at a b c
    rw [e8, bv_ofNat_add] at b
    rw [e16, bv_ofNat_add] at c
    have k0 := hm (4 * i) (by omega); have k1 := hm (4 * i + 1) (by omega); have k2 := hm (4 * i + 2) (by omega)
    rw [show 0x4300 + 8 * (4 * i) = 0x4300 + 32 * i by omega, show 0x4700 + 8 * (4 * i) = 0x4700 + 32 * i by omega] at k0
    rw [show 0x4300 + 8 * (4 * i + 1) = 0x4300 + 32 * i + 8 by omega, show 0x4700 + 8 * (4 * i + 1) = 0x4700 + 32 * i + 8 by omega] at k1
    rw [show 0x4300 + 8 * (4 * i + 2) = 0x4300 + 32 * i + 16 by omega, show 0x4700 + 8 * (4 * i + 2) = 0x4700 + 32 * i + 16 by omega] at k2
    rw [e', bv_ofNat_add]
    exact ⟨k0.trans a, by rw [e8, bv_ofNat_add]; exact k1.trans b, by rw [e16, bv_ofNat_add]; exact k2.trans c⟩
  · have := h.last
    change s.getMem (BitVec.ofNat 64 0x4820) = _ at this
    change t.getMem (BitVec.ofNat 64 0x4420) = _
    rw [hl, this, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (32 * (cs.length - 1)))]; rfl

theorem keep_run : KeepSpec := by
  intro s p F l ctr up ds hF hl hpc hgp hs hg hpt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hL : htL l ≤ 22 := by interval_cases l <;> decide
  obtain ⟨t0, s0, p0, n0, v5, v6, r0, m0⟩ := k0_run hpc hgp hF hs.lr.x2 hs.nd
  obtain ⟨t1, s1, p1, w5, c1, r1, m1⟩ := copyC_run 35 0 t0 (by decide) p0 v5 v6
  obtain ⟨t2, s2, p2, c2, r2, m2⟩ := k2_run p1 w5
  have R2 : RegsPreserved [.x5, .x6, .x7] s t2 := (r0.trans r1 (c := [.x5, .x6, .x7]) (by decide) (by decide)).trans r2 (by decide) (by decide)
  obtain ⟨t3, s3, p3, f0, f1, f2, f3, r3, m3⟩ := k3_run p2 hF ((R2 _ (by decide)).trans hs.lr.x2)
  have R3 : RegsPreserved [.x5, .x6, .x7] s t3 := R2.trans r3 (by decide) (by decide)
  obtain ⟨t4, s4, p4, v20, r4, m4⟩ := k4_run p3 hl ((R3 _ (by decide)).trans hs.lr.x20)
  have R4 : RegsPreserved [.x5, .x6, .x7, .x20] s t4 := R3.trans r4 (by decide) (by decide)
  have M14 : MemEqOutside [(0x4300, 0x4428), (F + 192, F + 224)] t0 t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4, m3 a (by rng; omega), m2 a (by rng; omega), m1 a (by rng; omega)]
  have M : MemEqOutside (keepR F) s t4 := fun a ha => by
    unfold keepR at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [M14 a (by rng; omega), m0 a (by rng; omega)]
  have M' := M
  unfold keepR at M'
  refine ⟨t4, _, ?_, (((s0.trans s1).trans s2).trans s3).trans s4, p4, ?_, ⟨⟨?_, wdigs_frame M' hg.wd hL (by rng; omega), hg.lt⟩, hs.lf, hs.mer, node_frame (a := 0x1360) M14 n0 (by decide) (by rng; omega),
    fun h3 => ?_, w2_frame hl M' hs.rem (by rng; omega), hpt.frame M' (by omega) (by rng; omega), ?_, ?_, ?_, ?_⟩, R4.mono (by decide), M,
    ((r4 .x6 (by decide)).trans ((r3 .x6 (by decide)).trans ((r2 .x6 (by decide)).trans (r1 .x6 (by decide))))).trans v6⟩
  · decide
  · exact ⟨(R4 _ (by decide)).trans hs.lr.x2, v20, (R4 _ (by decide)).trans hs.lr.x21, (R4 _ (by decide)).trans hs.lr.x22, (R4 _ (by decide)).trans hs.lr.x23, (R4 _ (by decide)).trans hs.lr.x25,
      (R4 _ (by decide)).trans hs.lr.x27⟩
  · rw [← hg.ctr, ctr_addr]; exact fr M' (by omega) (by rng; omega)
  · refine coef_copy (coef_frame (a := 0x4700) m0 (hs.co h3) (by decide) (by rng; omega)) (fun j hj => ?_) ?_
    · rw [m4, fr m3 (by omega) (by rng; omega), fr m2 (by omega) (by rng; omega), c1 j (Nat.zero_le _) hj]
    · rw [m4, fr m3 (by omega) (by rng; omega), c2, fr m1 (by omega) (by rng; omega)]
  · rw [m4, f0, R2 _ (by decide), hs.lr.x21]
  · rw [m4, f1, R2 _ (by decide), hs.lr.x22]
  · rw [m4, f2, R2 _ (by decide), hs.lr.x23]
  · rw [m4, f3, R2 _ (by decide), hs.lr.x27]

end ShrincsGolfCandidate.S2769.Machine.HtS
end HtSignKeep_sec


section KeygenTop_sec
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace KeygenTopP

abbrev PK (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)
theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 26)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg ((CODE_kg_start.drop k).take len) (PK k) fuel SymState.init = true := by decide) :
    SafeSteps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_safe_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho hcs

shrincs_block k1 := symRun {} ((CODE_kg_start.drop 1).take 1) (PK 1) 10
shrincs_block k2 := symRun {} ((CODE_kg_start.drop 2).take 7) (PK 2) 20
shrincs_block k9 := symRun {} ((CODE_kg_start.drop 9).take 5) (PK 9) 20
shrincs_block k14 := symRun {} ((CODE_kg_start.drop 14).take 5) (PK 14) 20
shrincs_block k19 := symRun ⟨true⟩ ((CODE_kg_start.drop 19).take 7) (PK 19) 30

private theorem fit_inMerkle {t : Tr} {v : VT} (h : Fit t v) : InMerkle v.val := by
  cases t <;> cases v <;> first | exact h.1 | exact False.elim h

theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PK k) (d : PK k &&& ~~~1#64 = PK k) : t.pc = PK k := by
  rw [h, hx, d]

/-- The public key in two words. -/
theorem read_pk (t : MachineState) (ans : BitVec 256) (h0 : t.getMem 32#64 = ans.extractLsb' 0 64) (h1 : t.getMem 40#64 = ans.extractLsb' 64 64) :
    readBuffer t 32 16 = pkRootOf ans := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 32 16 i hi]
  have hb := getByte_aligned_eq t 32#64 (by decide) (i / 64) (i % 64 / 8) (by omega) (by simp; omega)
  rw [show (32#64 : Word).toNat + (8 * (i / 64) + i % 64 / 8) = 32 + i / 8 by simp; omega] at hb
  rw [hb, extractByte_getLsbD, show i % 64 / 8 * 8 + i % 8 = i % 64 by omega]
  have hw : t.getMem (32#64 + BitVec.ofNat 64 (8 * (i / 64))) = ans.extractLsb' (64 * (i / 64)) 64 := by
    rcases (show i / 64 = 0 ∨ i / 64 = 1 by omega) with h | h <;> rw [h]
    exacts [h0, h1]
  rw [hw, BitVec.getLsbD_extractLsb', pkRootOf, BitVec.getLsbD_extractLsb']
  simp only [show i % 8 < 8 by omega, show i % 64 < 64 by omega, show i < 128 by omega, decide_true, Bool.true_and, Nat.zero_add,
    show 64 * (i / 64) + i % 64 = i by omega]

/-- The two children of the root in `x12..x17`, or zeros after a failed search. -/
theorem top_run (t : MachineState) (hpc : t.pc = PK 2) (top : Option (VT × VT))
    (h : match top with | none => t.getReg .x10 = 0#64 | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) :
    let pr := (top.map nodesOf).getD (0, 0)
    ∃ u n, n ≤ 12 ∧ SafeSteps keygenImage t n n u ∧ u.pc = PK 14 ∧ u.getReg .x3 = t.getReg .x3 ∧
      NodeRegs u .x12 .x13 .x14 pr.1 ∧ NodeRegs u .x15 .x16 .x17 pr.2 := by
  have s1 := blk k2 (by decide) t hpc trivial
  cases top with
  | none =>
    have p1 : (k2.res.toState t).pc = PK 14 := by
      change (if (t.getReg .x10 == 0#64) = true then _ else _) = _
      rw [h]; rfl
    exact ⟨_, 7, by decide, s1, p1, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  | some p =>
    have p1 : (k2.res.toState t).pc = PK 9 := by
      change (if (t.getReg .x10 == 0#64) = true then _ else _) = _
      rw [h.1]; rfl
    have s2 := blk k9 (by decide) (k2.res.toState t) p1 (by
      simp only [Result.obligsSafe, k9.res, Oblig.allSafe])
    have v : ∀ (x : VT) i, VTAt t ADDR_L3_HEAP x i → NodeAt t (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * i)) x.val := by
      intro x i hx
      cases x with
      | low _ _ => exact hx.1
      | up _ _ _ => exact hx.1
    have n0 := v _ _ h.2.left
    have n1 := v _ _ h.2.right
    have hfit := h.2.fit
    have hhi1 : nodeHiBit p.1.val = 0 := merkle_hiBit_zero (fit_inMerkle hfit.1)
    have hhi2 : nodeHiBit p.2.val = 0 := merkle_hiBit_zero (fit_inMerkle hfit.2)
    have m2 : ∀ a, (k2.res.toState t).getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    refine ⟨_, 12, le_rfl, s1.trans s2, rfl, rfl, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simp only [Result.toState, SymState.toState_getReg, k9.res, RegFile.get, E.eval]; exact n0.1
    · simp only [Result.toState, SymState.toState_getReg, k9.res, RegFile.get, E.eval]; exact n0.2.1
    · simp only [Result.toState, SymState.toState_getReg, k9.res, k2.res, RegFile.get, E.eval]
      change 0#64 = BitVec.ofNat 64 (nodeHiBit p.1.val); rw [hhi1]
    · simp only [Result.toState, SymState.toState_getReg, k9.res, RegFile.get, E.eval]; exact n1.1
    · simp only [Result.toState, SymState.toState_getReg, k9.res, RegFile.get, E.eval]; exact n1.2.1
    · simp only [Result.toState, SymState.toState_getReg, k9.res, k2.res, RegFile.get, E.eval]
      change 0#64 = BitVec.ofNat 64 (nodeHiBit p.2.val); rw [hhi2]

/-- SafeSteps of the whole program. -/
def KG_STEPS : Nat := trCyc 3 + msCyc 3 + trBl 3 + 2100

/-- The whole program: the tree, the root hash, the public key. -/
theorem all_run_safe (sk : SecretKey) :
    SafeSimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 1)) := by
  obtain ⟨s, hs0, h1, h2, hgp, hseed, htab, hzr⟩ := keygen_start sk
  have hs := hs0.trans (blk k1 (by decide) s h1 trivial)
  set u := k1.res.toState s
  have hT := KgTree.kg_htTree_spec u (skSeedOf sk) rfl hgp h2 hseed htab hzr
  unfold keygenIdealS
  refine SafeSimRun.steps_run (m := trCyc 3 + msCyc 3 + trBl 3 + 50) hs ?_ (by unfold KG_STEPS; simp only [k1.res]; omega)
  refine SafeSimRun.bind_flat hT ?_
  rintro t ⟨nds, mids, top⟩ c ⟨t1, tgp, hc, htop⟩ _
  obtain ⟨t', n, hn, st, p', x3', n0, n1⟩ := top_run t (rpc 2 t1 rfl (by decide)) top htop
  dsimp only
  generalize (top.map nodesOf).getD (0, 0) = p at n0 n1 ⊢
  have hs' := blk k14 (by decide) t' p' trivial
  set v := k14.res.toState t'
  have vgp : v.getReg .x3 = 0x1000#64 := x3'.trans tgp
  have hM := S2769.Machine.hashMergeM_spec_buf_safe codeAt_KG_hash_merge_m v rfl vgp KIND_H_HT 3 0 0 8 p.1 p.2
    (show (8 <<< 28 ||| 12800#64 : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide) rfl
    n0.1 n0.2.1 n0.2.2 n1.1 n1.2.1 n1.2.2
  refine SafeSimRun.steps_run (m := 24) (st.trans hs') (SafeSimRun.bind_flat hM (m₂ := 6) (ideal₂ := fun ans => pure (pkRootOf ans)) ?_) (by simp only [k14.res]; omega)
  rintro w ans c' ⟨w1, w2, w3, -, -, wr, -, -, -, -, -, rfl⟩ _
  have wgp : w.getReg .x3 = 0x1000#64 := (wr .x3 (by decide)).trans vgp
  have hb := blk k19 (by decide) w (rpc 19 w1 rfl (by decide)) (by
    simp only [Result.obligsSafe, k19.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, wgp]; decide)
  refine (SafeSimRun.of_steps_val (pkRootOf ans) hb).conseq (by decide) ?_
  rintro x pk c'' ⟨rfl, rfl, rfl⟩ _
  refine ⟨?_, rfl, rfl, read_pk _ ans ?_ ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_KG_kg_start 25 _ rfl (k19.res.toState w) rfl, decode_ecall]
  · simp only [Result.toState_getMem, memEval, k19.res, Addr.eval, E.eval, wgp]; exact w2
  · simp only [Result.toState_getMem, memEval, k19.res, Addr.eval, E.eval, wgp]; exact w3
  · obtain ⟨c1, c2⟩ := hc
    simp only [Cost, ExecCost.add, k1.res, k14.res, k19.res, ORACLE_QUERY_RISCV_CYCLES] at c1 c2 ⊢
    constructor <;> omega

theorem all_run (sk : SecretKey) :
    SimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 1)) :=
  (all_run_safe sk).toSimRun

end KeygenTopP

theorem kg_limit : KeygenTopP.KG_STEPS < CYCLE_LIMIT ∧ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 1) + (trCyc 3 + msCyc 3 + 2300) + 1000 < CYCLE_LIMIT := by decide +kernel

/-- **The keygen program**: output, compressions and cycles. -/
theorem keygen_sim (sk : SecretKey) : ExecSim
    (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧ e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission69 .keygen sk)) (keygenIdealS searchP sk) :=
  (KeygenTopP.all_run sk).halt kg_limit.1 fun t pk c ⟨h1, h2, h3, h4, h5⟩ _ => by
    refine ⟨h1, h2, ?_, h4, rfl, ?_⟩
    · rw [h3]; rfl
    · have hl := kg_limit.2
      have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES h5.2
      have := h5.1
      change c.cycles + 1 < CYCLE_LIMIT
      exact (fun (a b b2 S L : Nat) (h1 : a ≤ b + S) (h2 : b ≤ b2) (h3 : b2 + S + 1000 < L) => (by omega : a + 1 < L)) _ _ _ _ _ this hb hl

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- `ProgOkP` for keygen. -/
theorem keygen_ok_of : ProgOkP layout69 images69 .keygen := by
  intro h sk
  have ho := eval_run_output submission69 .keygen sk h
  have hb := eval_run_compressions submission69 .keygen sk h
  have hy := eval_run_cycles submission69 .keygen sk h
  have hc := hashCalls_run submission69 .keygen sk h
  obtain ⟨h1, h2, h3, h4⟩ := (keygen_sim sk).eval h
  refine ⟨?_, (hb.trans h3).trans (Base.compBlocks_map h _ _).symm, (hc.trans ((keygen_sim sk).hashCalls_eq h)).trans (Base.hashCalls_map h _ _).symm, hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]; exact congrArg some h2

end

end ShrincsGolfCandidate.S2769.Machine

end KeygenTop_sec
