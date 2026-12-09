import ShrincsGolfCandidate.Match.Machine.HtSignSib

/-! # the counter search of layer 0, words 130 to 206 of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block b7a := symRun {} (hsC 130 24) (hsP 130) 60
shrincs_block b7b := symRun {} (hsC 154 4) (hsP 154) 60
shrincs_block b9 := symRun {} (hsC 202 5) (hsP 202) 60

/-- Fixed part of the hash input. -/
theorem b7a_run {s : MachineState} {l tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 130) (hl : l < 4) (hlf : lf < 1024) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg) :
    ∃ t, Steps signImage s 24 24 t ∧ t.pc = hsP 154 ∧ t.getReg .x9 = BitVec.ofNat 64 (wHdr l lf msg.1 msg.2) ∧ t.getReg .x18 = 0#64 ∧ TailAt t tree msg.1 msg.2 ∧
      RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x18, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  refine ⟨_, hs_steps 130 24 b7a (by decide) s hpc ?_, by simp only [Result.toState_pc, b7a.res, E.eval]; decide, ?_, rfl, ?_,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · ev [b7a.res, h2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · ev [b7a.res, h2, h20, h22, hm.a2, hm.b2]
    have ha := hib_lt msg.1; have hb := hib_lt msg.2
    change BitVec.ofNat 64 4 ||| BitVec.ofNat 64 l <<< 8 ||| BitVec.ofNat 64 lf <<< 12 ||| BitVec.ofNat 64 (nodeHiBit msg.1) <<< 48 ||| BitVec.ofNat 64 (nodeHiBit msg.2) <<< 49 = _
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega),
      bv_or_shift_eq_add (by omega) (by decide) (by omega)]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ev [b7a.res, h2, h21, hm.a0, hm.a1, hm.b0, hm.b1]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · exact ((if_neg (ha 4152 (by decide) (by decide))).trans ((if_neg (ha 4144 (by decide) (by decide))).trans ((if_neg (ha 4136 (by decide) (by decide))).trans ((if_neg (ha 4128 (by decide) (by decide))).trans ((if_neg (ha 4120 (by decide) (by decide))).trans ((if_neg (ha 4112 (by decide) (by decide))).trans (if_neg (ha 4104 (by decide) (by decide)))))))))

theorem b7b_run {s : MachineState} {l F : Nat} (hpc : s.pc = hsP 154) (hl : l < 4) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 158 ∧ t.getReg .x19 = BitVec.ofNat 64 (if l = 0 then htMaxCtr 0 else mTop (l - 1)) ∧ t.getReg .x26 = 13#64 ∧
      t.getMem (BitVec.ofNat 64 (F + 152)) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) ∧ RegsPreserved [.x5, .x19, .x26] s t ∧ MemEqOutside [(F + 152, F + 160)] s t := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.cap; have m4 := mv.lim
  simp only [bv_ofNat_add] at m3 m4
  refine ⟨_, hs_steps 154 4 b7b (by decide) s hpc ?_, by simp only [Result.toState_pc, b7b.res, E.eval]; decide, ?_, rfl, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b7b.res, h27, h2, m3, m4]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem b9_run {s : MachineState} (hpc : s.pc = hsP 202) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = hsP 207 ∧ t.getMem (BitVec.ofNat 64 0x1070) = s.getReg .x18 ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078)] s t := by
  have e4 := shlN (a := 0) (k := 3) (by decide) (by decide)
  refine ⟨_, hs_steps 202 5 b9 (by decide) s hpc ?_, by simp only [Result.toState_pc, b9.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [b9.res, h20, sh3, e4, Nat.zero_mul, Nat.zero_add]
  · exact accN0 (by decide) (by decide)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by decide) (by decide))]

theorem ctr_spec : CtrSpec := by
  intro s seed t3 gd msg F up hF hpc henv hfm hs h8
  have hR : RODATA_LO = 0xfffa70 := rfl
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hRM : RO_MS ≤ RODATA_LO := by decide
  have hf8 := hF.f8
  have hlf := leaf_lt gd.pos (l := 0) (by decide)
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have htg : (auth0Strip 0 up.nd).2 < 2 ^ 64 := by
    have := cT_bd (l := 0) (by decide); have := Nat.mod_lt up.nd.toNat this.1; unfold auth0Strip; dsimp only; omega
  obtain ⟨t1, s1, p1, v9, v18, tl, r1, m1⟩ := b7a_run hpc (by decide) hlf hf8 (by omega) hs.lr.x2 hs.lr.x20 hs.lr.x21 hs.lr.x22 hfm
  have E1 := henv.frame m1 (by rng; unfold Free; simp only; omega)
  have lr1 := hs.lr.keep (r1.mono (by decide))
  obtain ⟨t2, s2, p2, v19, v26, lim, r2, m2⟩ := b7b_run p1 (by decide) hf8 (by omega) lr1.x2 lr1.x27 (E1.mt (by decide))
  have E2 := E1.frame m2 (by rng; unfold Free; simp only; omega)
  have lr2 := lr1.keep (r2.mono (by decide))
  have geo : Geo 0 (BitVec.ofNat 64 F) (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) := ⟨by decide, by decide, by rw [eF]; exact hf8, by rw [eF]; omega, by rw [eF]; omega⟩
  have gi : GI t2 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 up.nd).2 msg.1 msg.2 (BitVec.ofNat 64 F) (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) := by
    refine ⟨lr2.x2, ?_, ?_, v19, lr2.x20, lr2.x27, ?_, ?_, E2.dp 0 (by decide), meta_of_ro E2.ro (by decide)⟩
    · rw [r2 _ (by decide), r1 _ (by decide), h8]
    · rw [r2 _ (by decide), v9]
    · rw [show (152#64 : Word) = BitVec.ofNat 64 152 from rfl, bv_ofNat_add]; exact lim
    · obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := tl
      have k : ∀ n : Nat, n < 0x1040 → t2.getMem (BitVec.ofNat 64 n) = t1.getMem (BitVec.ofNat 64 n) := fun n hn => fr m2 (by omega) (by rng; omega)
      exact ⟨(k _ (by decide)).trans q0, (k _ (by decide)).trans q1, (k _ (by decide)).trans q2, (k _ (by decide)).trans q3, (k _ (by decide)).trans q4, (k _ (by decide)).trans q5,
        (k _ (by decide)).trans q6⟩
  have run := search_run geo hlf htg t2 p2 gi ((r2 _ (by decide)).trans v18) v26
  have e : ctrM gd.pos up.nd msg = srch 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 up.nd).2 msg.1 msg.2 (htMaxCtr 0) 0 SKIP_K := rfl
  rw [e]
  clear e
  obtain ⟨N, hN⟩ : ∃ N, N = htMaxCtr 0 := ⟨_, rfl⟩
  rw [← hN] at run ⊢
  clear hN
  refine srun (s1.trans s2) (m := N * 48 + 192005) (SimRun.then_steps_var (M := 5) run ?_) (by clear * -; omega)
  rintro u res c ⟨r3, m3, gr, hc⟩ _
  unfold gR at m3
  rw [eF] at m3
  have R3 : RegsPreserved pClob s u := (r1.trans r2 (c := pClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  have M3 : MemEqOutside (ctrR F) s u := fun a ha => by
    unfold ctrR at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m3 a (by rng; omega), m2 a (by rng; omega), m1 a (by rng; omega)]
  have idp : ∀ r ∈ pClob, r ∈ allClob := by decide
  cases res with
  | none =>
    exact ⟨0, 0, u, by decide, Steps.refl _, R3.mono idp, M3, cost_mono (cost_pre (cost_add hc (cost_st 0 0))) (by clear * -; omega) (by clear * -; omega), gr⟩
  | some x =>
    obtain ⟨ctr, ds⟩ := x
    obtain ⟨pu, _, v18', wd, ok⟩ := gr
    obtain ⟨t4, s4, p4, c4, r4, m4⟩ := b9_run pu (hs.lr.keep R3).x20
    have R4 : RegsPreserved pClob s t4 := R3.trans r4 (fun _ h => h) (by decide)
    refine ⟨5, 5, t4, le_rfl, s4, R4.mono idp, M3.trans (m4.mono ?_), cost_mono (cost_pre (cost_add hc (cost_st 5 5))) (by clear * -; omega) (by clear * -; omega), p4, hs.lr.keep R4, ⟨?_, ?_, ok⟩⟩
    · intro a ha; unfold ctrR at ha; rngat ha; omega
    · rw [ctr_addr]; exact c4.trans v18'
    · exact wdigs_frame m4 wd (by decide) (by rng; omega)

end ShrincsGolfCandidate.S2769.Machine.HtS
