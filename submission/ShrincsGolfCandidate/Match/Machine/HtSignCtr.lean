import ShrincsGolfCandidate.Match.Machine.HtSignSib

/-! # round 0 of `ht_sign` (2,760): the message call of the accepted pair once more, words 130 to 151 and 202 to 206 -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.GpRun

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block c1 := symRun {} (hsC 113 18) (hsP 113) 60
shrincs_block c2 := symRun {} (hsC 132 2) (hsP 132) 60
shrincs_block b9 := symRunGP3 {} GP3 (hsC 177 4) (hsP 177) 60

theorem hs_stepsGP3_ctr {cfg : Config} (i n : Nat) {r : Result} (h : symRunGP3 cfg GP3 (hsC i n) (hsP i) 60 = some r)
    (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState) (hpc : s.pc = hsP i) (hgp : Gp3Ok GP3 s) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRunGP3_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc hgp ho

/-- Words 130 to 148: the input of the message call of layer 0, counter 0. The program leaves out the high bits of the pair, which are 0. -/
theorem c1_run {s : MachineState} {tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 113) (hlf : lf < 1024) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg)
    (ka : InMerkle msg.1) (kb : InMerkle msg.2) :
    ∃ t, Steps signImage s 18 18 t ∧ t.pc = hsP 131 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      (∀ j < 8, t.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tree else if j = 2 then nodeLo0 msg.1 else if j = 3 then nodeLo1 msg.1 else if j = 4 then nodeLo0 msg.2 else if j = 5 then nodeLo1 msg.2 else 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x29, .x30] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have ew : TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49 = lf * 2 ^ 12 + 4 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have eo : BitVec.ofNat 64 lf <<< 12 ||| 4#64 = BitVec.ofNat 64 (lf * 4096 + 4) := by
    rw [BitVec.or_comm, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega
  refine ⟨_, hs_steps 113 18 c1 (by decide) s hpc ?_, by simp only [Result.toState_pc, c1.res, E.eval]; decide, rfl, rfl, rfl, rfl, fun j hj => ?_, SymState.regsPreserved rfl s _,
    memOne (by decide) fun x hx => ?_⟩
  · ev [c1.res, h2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · rw [ew]
    interval_cases j <;> ev [c1.res, h2, h21, h22, sh4, hm.a0, hm.a1, hm.b0, hm.b1] <;> first | exact eo | simp
  · have k : ∀ n : Nat, 0x1000 ≤ n → n < 0x1040 → x ≠ BitVec.ofNat 64 n := hx
    ev [c1.res, h2, h21, h22]
    simp [k]

theorem b9_run {s : MachineState} (hpc : s.pc = hsP 177) (hgp : Gp3Ok GP3 s) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) (h12 : s.getReg .x12 = 0x1040#64) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 181 ∧ t.getMem (BitVec.ofNat 64 0x1070) = s.getReg .x18 ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078)] s t := by
  have e4 := shlN (a := 0) (k := 3) (by decide) (by decide)
  refine ⟨_, hs_stepsGP3_ctr 177 4 b9 (by decide) s hpc hgp ?_, by simp only [Result.toState_pc, b9.res, E.eval]; decide, ?_, SymState.regsPreservedGP3 rfl s _ hgp, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [b9.res, h20, h12, sh3, e4, Nat.zero_mul, Nat.zero_add]
  · exact accN0 (by decide) (by decide)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by decide) (by decide))]

/-- **Round 0**: the call, then the counter 0 to `ADDR_CTRS`. -/
theorem ag0_spec : Ag0Spec := by
  intro s gd msg F up ds hF hpc hgp hfm ka kb sb hwd hlt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlf := leaf_lt gd.pos (l := 0) (by decide)
  obtain ⟨u, s1, p1, v5, v10, v11, v12, hw, r1, m1⟩ := c1_run hpc hlf hf8 (by omega) sb.lr.x2 sb.lr.x21 sb.lr.x22 hfm ka kb
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_ht_sign 131 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2 := by
    unfold wireHWots
    exact hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide) hw
  have q := ((SimRun.of_hash hf v5 hva hq).map fun _ => ())
  rw [map_eq_bind_pure_comp] at q
  unfold againS0
  refine srun (m := 8) s1 ?_ (by omega)
  refine (q.then_steps_var (M := 7) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro _ _ _ ⟨ans, ⟨rfl, rfl⟩, rfl⟩ _
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash u ans).pc = hsP 132 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  have s2 : Steps signImage z 2 2 (c2.res.toState z) := hs_steps 132 2 c2 (by decide) z hzp (by simp [Result.obligs, c2.res, Oblig.all])
  have p2 : (c2.res.toState z).pc = hsP 177 := by simp only [Result.toState_pc, c2.res, E.eval]; decide
  have v18 : (c2.res.toState z).getReg .x18 = 0#64 := rfl
  have r2 : RegsPreserved [.x18] z (c2.res.toState z) := SymState.regsPreserved rfl z _
  have m2 : ∀ x, (c2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  generalize c2.res.toState z = w at *
  have rz : RegsPreserved [] u z := fun r _ => hzr r
  have R1 : RegsPreserved pClob s w := (r1.trans rz (c := pClob) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)
  have gp1 : Gp3Ok GP3 z := (hzr .x3).trans ((r1 _ (by decide)).trans hgp)
  have gp2 : Gp3Ok GP3 w := (r2 _ (by decide)).trans gp1
  obtain ⟨t, s3, p3, c3, r3, m3⟩ := b9_run p2 gp2 (sb.lr.keep R1).x20 ((r2 .x12 (by decide)).trans ((hzr .x12).trans v12))
  have R : RegsPreserved pClob s t := R1.trans r3 (fun _ h => h) (by decide)
  have M : MemEqOutside ag0R s t := fun x hx => by
    unfold ag0R at hx; rngat hx
    rw [m3 x (by rng; omega), m2, hwo x (by rng; omega), m1 x (by rng; omega)]
  refine ⟨6, 6, t, by omega, s2.trans s3, p3, sb.lr.keep R, ⟨?_, ?_, hlt⟩, R.mono (by decide), M, ?_⟩
  · rw [ctr_addr, show 0x1070 + 8 * 0 = 0x1070 from rfl, c3, v18]
  · exact wdigs_frame M hwd (by decide) (by unfold ag0R; rng; omega)
  · have : (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2).blocks = 1 := mkQuery_blocks _ _ _
    simp only [Cost, ExecCost.add, this]; omega

end ShrincsGolfCandidate.S2769.Machine.HtS
