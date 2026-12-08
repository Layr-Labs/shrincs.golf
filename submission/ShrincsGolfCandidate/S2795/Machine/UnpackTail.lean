import ShrincsGolfCandidate.S2795.Machine.UnpackSlots

/-! # Lane U: counters, salt, bit words (59 to 99), carried remainders (149 to 170), epilogue -/

namespace ShrincsGolfCandidate.S2795.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 59 to 99 -/

shrincs_block eA := symRun {} ((CODE_unpack_sig.drop 59).take 4) (PU 59) 29
shrincs_block eB := symRun {} ((CODE_unpack_sig.drop 63).take 2) (PU 63) 29
shrincs_block eC := symRun {} ((CODE_unpack_sig.drop 65).take 2) (PU 65) 29
shrincs_block eD := symRun {} ((CODE_unpack_sig.drop 67).take 2) (PU 67) 29
shrincs_block eE := symRun {} ((CODE_unpack_sig.drop 69).take 6) (PU 69) 29
shrincs_block eF := symRun {} ((CODE_unpack_sig.drop 75).take 6) (PU 75) 29
shrincs_block eG := symRun {} ((CODE_unpack_sig.drop 81).take 10) (PU 81) 29
shrincs_block eH := symRun {} ((CODE_unpack_sig.drop 91).take 4) (PU 91) 29
shrincs_block eI := symRun {} ((CODE_unpack_sig.drop 95).take 5) (PU 95) 29

/-- Digits, constants and frame between the loops. -/
structure MidI (s0 : MachineState) (sp : Nat) (sig : Sig) (N : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s3 : t.getReg .x19 = 0x1a00#64
  digs : Digs t N 180

theorem MidI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s t : MachineState} (h : MidI s0 sp sig N s)
    {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t) (hrs : ∀ r ∈ rs, 0x1060 ≤ r.1 ∧ r.2 ≤ 0x10e0) : MidI s0 sp sig N t where
  fr := h.fr.next hsp hr hc.1 hm fun r hr => .inl (hrs r hr)
  s3 := (hr _ hc.2).trans h.s3
  digs := h.digs.keep le_rfl hm fun r hr => by have := hrs r hr; omega

/-- Digit `i` loaded at a fixed offset from `s3`. -/
theorem MidI.at {s0 : MachineState} {sp : Nat} {sig : Sig} {N : Nat} {t : MachineState} (h : MidI s0 sp sig N t) (i : Nat) (hi : i < 180) :
    t.getMem (t.getReg .x19 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (dig N i) := by
  rw [h.s3, show (0x1a00#64 : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, h.digs i hi]

/-- Copy of the four counters. -/
theorem ctr_copy {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hpc : s.pc = PU 59) : ∃ t, Go 10 s t ∧ t.pc = PU 69 ∧ MidI s0 sp sig N t ∧ ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l) := by
  have v0 : s.getMem (s.getReg .x19) = BitVec.ofNat 64 (dig N 0) := by simpa using h.at 0 (by decide)
  have g1 := go_sym eA 4 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, eA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, and_true]; decide)
  have m1 : ∀ x, (eA.res.toState s).getMem x = if x = BitVec.ofNat 64 0x1070 then BitVec.ofNat 64 (dig N 0) else s.getMem x := fun x => by
    rw [← v0]; simp only [Result.toState_getMem, eA.res, memEval, Addr.eval, E.eval]; rfl
  have i1 := h.next hsp (SymState.regsPreserved (clob := [.x5, .x6]) (by decide) s _) (by decide) (store_frame m1 (by decide)) (by simp)
  have r1 : (eA.res.toState s).getReg .x5 = 0x1070#64 := rfl
  have p1 : (eA.res.toState s).pc = PU 63 := rfl
  change MidI s0 sp sig N (eA.res.toState s) at i1
  generalize eA.res.toState s = t1 at *
  have v1 := i1.at 1 (by decide)
  have g2 := go_sym eB 2 (by decide) (by decide) t1 p1 (by
    simp only [Result.obligs, eB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i1.s3, r1, and_true]; decide)
  have m2 : ∀ x, (eB.res.toState t1).getMem x = if x = BitVec.ofNat 64 0x1078 then BitVec.ofNat 64 (dig N 1) else t1.getMem x := fun x => by
    rw [← v1]; simp only [Result.toState_getMem, eB.res, memEval, Addr.eval, E.eval, BinOp.eval, r1]; rfl
  have i2 := i1.next hsp (SymState.regsPreserved (clob := [.x6]) (by decide) t1 _) (by decide) (store_frame m2 (by decide)) (by simp)
  have r2 : (eB.res.toState t1).getReg .x5 = 0x1070#64 := r1
  have p2 : (eB.res.toState t1).pc = PU 65 := rfl
  change MidI s0 sp sig N (eB.res.toState t1) at i2
  generalize eB.res.toState t1 = t2 at *
  have v2 := i2.at 2 (by decide)
  have g3 := go_sym eC 2 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, eC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i2.s3, r2, and_true]; decide)
  have m3 : ∀ x, (eC.res.toState t2).getMem x = if x = BitVec.ofNat 64 0x1080 then BitVec.ofNat 64 (dig N 2) else t2.getMem x := fun x => by
    rw [← v2]; simp only [Result.toState_getMem, eC.res, memEval, Addr.eval, E.eval, BinOp.eval, r2]; rfl
  have i3 := i2.next hsp (SymState.regsPreserved (clob := [.x6]) (by decide) t2 _) (by decide) (store_frame m3 (by decide)) (by simp)
  have r3 : (eC.res.toState t2).getReg .x5 = 0x1070#64 := r2
  have p3 : (eC.res.toState t2).pc = PU 67 := rfl
  change MidI s0 sp sig N (eC.res.toState t2) at i3
  generalize eC.res.toState t2 = t3 at *
  have v3 := i3.at 3 (by decide)
  have g4 := go_sym eD 2 (by decide) (by decide) t3 p3 (by
    simp only [Result.obligs, eD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i3.s3, r3, and_true]; decide)
  have m4 : ∀ x, (eD.res.toState t3).getMem x = if x = BitVec.ofNat 64 0x1088 then BitVec.ofNat 64 (dig N 3) else t3.getMem x := fun x => by
    rw [← v3]; simp only [Result.toState_getMem, eD.res, memEval, Addr.eval, E.eval, BinOp.eval, r3]; rfl
  have i4 := i3.next hsp (SymState.regsPreserved (clob := [.x6]) (by decide) t3 _) (by decide) (store_frame m4 (by decide)) (by simp)
  refine ⟨_, ((g1.trans g2).trans g3).trans g4, rfl, i4, fun l hl => ?_⟩
  rw [m4, m3, m2, m1]
  interval_cases l <;> rfl

/-- One `load_le_bytes` call seen from the caller. -/
theorem MidI.llb {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s : MachineState} (h : MidI s0 sp sig N s)
    (hpc : s.pc = VF_PC_load_le_bytes) (p n k : Nat) (hn : 1 ≤ n ∧ n ≤ 8) (hj : 80 ≤ p ∧ p + n ≤ 2869) (h1 : s.getReg .x1 = PU k) (hk : PU k &&& ~~~1#64 = PU k)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 p) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t, Go 53 s t ∧ t.pc = PU k ∧ t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) n) ∧ MidI s0 sp sig N t ∧ RegsPreserved loadLeBytesClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, g, p1, v, k1, m⟩ := call_llb s hpc sig h.fr.raw p n hn.1 hn.2 hj h10 h11
  exact ⟨t, g.mono (by omega), by rw [p1, h1, hk], v, h.next hsp k1 (by decide) (rs := []) (fun a _ => m a) (by simp), k1, m⟩

theorem mid_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hpc : s.pc = PU 59) : ∃ t, Go 253 s t ∧ ChainI s0 sp sig N 0 t := by
  obtain ⟨t0, g0, p0, i0, hc⟩ := ctr_copy hsp s h hpc
  -- first 8 bytes of the salt
  have v9 := i0.at 9 (by decide)
  have g1 := go_sym eE 6 (by decide) (by decide) t0 p0 (by
    simp only [Result.obligs, eE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i0.s3, and_true]; decide)
  have k1 : RegsPreserved [.x1, .x8, .x10, .x11, .x21] t0 (eE.res.toState t0) := SymState.regsPreserved (by decide) t0 _
  have m1 : ∀ a, (eE.res.toState t0).getMem a = t0.getMem a := fun a => rfl
  have i1 := i0.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have a21 : (eE.res.toState t0).getReg .x21 = BitVec.ofNat 64 (dig N 9) := v9
  have a8 : (eE.res.toState t0).getReg .x8 = 2680#64 := rfl
  obtain ⟨t2, g2, p2, v2, i2, k2, m2⟩ := i1.llb hsp rfl 2680 8 75 (by decide) (by decide) rfl (by decide) rfl rfl
  generalize eE.res.toState t0 = t1 at *
  have b21 := (k2 .x21 (by decide)).trans a21
  have b8 := (k2 .x8 (by decide)).trans a8
  -- next 3 bytes
  have g3 := go_sym eF 6 (by decide) (by decide) t2 p2 (by simp [Result.obligs, eF.res, Oblig.all])
  have k3 : RegsPreserved [.x1, .x5, .x10, .x11] t2 (eF.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ x, (eF.res.toState t2).getMem x = if x = BitVec.ofNat 64 0x1060 then BitVec.ofNat 64 (byt sig 2600 8) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, eF.res, memEval, Addr.eval, E.eval, v2]
  have i3 := i2.next hsp k3 (by decide) (store_frame m3 (by decide)) (by simp)
  have c10 : (eF.res.toState t2).getReg .x10 = BitVec.ofNat 64 2688 := by
    simp only [Result.toState_getReg, eF.res, RegFile.get, E.eval, BinOp.eval, b8]; rfl
  obtain ⟨t4, g4, p4, v4, i4, k4, m4⟩ := i3.llb hsp rfl 2688 3 81 (by decide) (by decide) rfl (by decide) c10 rfl
  have c21 := (k4 .x21 (by decide)).trans ((k3 .x21 (by decide)).trans b21)
  have c8 := (k4 .x8 (by decide)).trans ((k3 .x8 (by decide)).trans b8)
  clear c10
  generalize eF.res.toState t2 = t3 at *
  -- top 8 bits of the salt
  have v10 := i4.at 10 (by decide)
  have hD := dig_lt N (i := 10) (by decide)
  have hD' : smallRad.getD 10 0 = 256 := by decide +kernel
  have hB := byt_lt sig 2608 3
  have e1 : BitVec.ofNat 64 (byt sig 2608 3) ||| (BitVec.ofNat 64 (dig N 10) &&& 255#64) <<< 24 = BitVec.ofNat 64 (byt sig 2608 3 + dig N 10 * 2 ^ 24) := by
    rw [show (255#64 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, bv_and_mask_eq _ 8 (by decide), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      or_glue hB (by decide)]
  have g5 := go_sym eG 10 (by decide) (by decide) t4 p4 (by
    simp only [Result.obligs, eG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i4.s3, and_true]; decide)
  have k5 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] t4 (eG.res.toState t4) := SymState.regsPreserved (by decide) t4 _
  have m5 : ∀ x, (eG.res.toState t4).getMem x = if x = BitVec.ofNat 64 0x1068 then BitVec.ofNat 64 (byt sig 2608 3 + dig N 10 * 2 ^ 24) else t4.getMem x := fun x => by
    rw [← e1, ← v10]
    simp only [Result.toState_getMem, eG.res, memEval, Addr.eval, E.eval, BinOp.eval, v4]; rfl
  have i5 := i4.next hsp k5 (by decide) (store_frame m5 (by decide)) (by simp)
  have d10 : (eG.res.toState t4).getReg .x10 = BitVec.ofNat 64 2691 := by
    simp only [Result.toState_getReg, eG.res, RegFile.get, E.eval, BinOp.eval, c8]; rfl
  obtain ⟨t6, g6, p6, v6, i6, k6, m6⟩ := i5.llb hsp rfl 2691 8 91 (by decide) (by decide) rfl (by decide) d10 rfl
  have d21 := (k6 .x21 (by decide)).trans ((k5 .x21 (by decide)).trans c21)
  have d8 := (k6 .x8 (by decide)).trans ((k5 .x8 (by decide)).trans c8)
  clear d10
  generalize eG.res.toState t4 = t5 at *
  -- the two words of bits
  have g7 := go_sym eH 4 (by decide) (by decide) t6 p6 (by simp [Result.obligs, eH.res, Oblig.all])
  have k7 : RegsPreserved [.x1, .x10, .x11, .x22] t6 (eH.res.toState t6) := SymState.regsPreserved (by decide) t6 _
  have m7 : ∀ a, (eH.res.toState t6).getMem a = t6.getMem a := fun a => rfl
  have i7 := i6.next hsp k7 (by decide) (rs := []) (fun a _ => m7 a) (by simp)
  have e10 : (eH.res.toState t6).getReg .x10 = BitVec.ofNat 64 2699 := by
    simp only [Result.toState_getReg, eH.res, RegFile.get, E.eval, BinOp.eval, d8]; rfl
  have e22 : (eH.res.toState t6).getReg .x22 = BitVec.ofNat 64 (byt sig 2611 8) := by
    simp only [Result.toState_getReg, eH.res, RegFile.get, E.eval, BinOp.eval, v6]
  obtain ⟨t8, g8, p8, v8, i8, k8, m8⟩ := i7.llb hsp rfl 2699 8 95 (by decide) (by decide) rfl (by decide) e10 rfl
  have e21 := (k8 .x21 (by decide)).trans ((k7 .x21 (by decide)).trans d21)
  have f22 := (k8 .x22 (by decide)).trans e22
  clear e10 e22
  generalize eH.res.toState t6 = t7 at *
  have g9 := go_sym eI 5 (by decide) (by decide) t8 p8 (by simp [Result.obligs, eI.res, Oblig.all])
  have k9 : RegsPreserved [.x8, .x9, .x18, .x20, .x23] t8 (eI.res.toState t8) := SymState.regsPreserved (by decide) t8 _
  have m9 : ∀ a, (eI.res.toState t8).getMem a = t8.getMem a := fun a => rfl
  have i9 := i8.next hsp k9 (by decide) (rs := []) (fun a _ => m9 a) (by simp)
  have hm : ∀ x, (eI.res.toState t8).getMem x = if x = BitVec.ofNat 64 0x1068 then BitVec.ofNat 64 (byt sig 2608 3 + dig N 10 * 2 ^ 24) else
      if x = BitVec.ofNat 64 0x1060 then BitVec.ofNat 64 (byt sig 2600 8) else t0.getMem x := fun x => by
    rw [m9, m8, m7, m6, m5, m4, m3, m2, m1]
  refine ⟨_, ((((((((g0.trans g1).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8 |>.trans g9).mono (by decide),
    ⟨i9.fr, rfl, i9.s3, rfl, i9.digs, fun i hi => absurd hi (by omega), ⟨?_, ?_, fun l hl => ?_⟩⟩, rfl, rfl, rfl, (k9 _ (by decide)).trans e21,
    (k9 _ (by decide)).trans f22, ?_⟩
  · rw [hm, if_neg (by decide), if_pos rfl]
  · rw [hm, if_pos rfl]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), hc l hl]
  · simp only [Result.toState_getReg, eI.res, RegFile.get, E.eval, BinOp.eval, v8]

/-! ### Carried remainders: 149 to 170 -/

shrincs_block rA := symRun {} ((CODE_unpack_sig.drop 149).take 4) (PU 149) 29
shrincs_block rB := symRun {} ((CODE_unpack_sig.drop 153).take 3) (PU 153) 29
shrincs_block rC := symRun {} ((CODE_unpack_sig.drop 156).take 4) (PU 156) 29
shrincs_block rD := symRun {} ((CODE_unpack_sig.drop 160).take 11) (PU 160) 29

/-- Remainders `0 .. k - 1` are in memory. -/
def Cars (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ c < k,
  t.getMem (BitVec.ofNat 64 (0x1090 + 16 * c)) = BitVec.ofNat 64 (byt sig (2535 + 13 * c) 8) ∧
  t.getMem (BitVec.ofNat 64 (0x1090 + 16 * c + 8)) = BitVec.ofNat 64 (byt sig (2535 + 13 * c + 8) 5 + dig N (4 + c) * 2 ^ 40)

structure CarI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends MidI s0 sp sig N t where
  slots : Slots t sig N 169
  hd : Hd t sig N
  pc : t.pc = PU (if k < 5 then 153 else 171)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2615 + 13 * k)
  s1 : t.getReg .x9 = BitVec.ofNat 64 k
  s2 : t.getReg .x18 = 5#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x1090 + 16 * k)
  cars : Cars t sig N k

theorem car_start {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : NodeI s0 sp sig N 36 s) : ∃ t, Go 4 s t ∧ CarI s0 sp sig N 0 t := by
  have g := go_sym rA 4 (by decide) (by decide) s h.pc (by simp [Result.obligs, rA.res, Oblig.all])
  have k1 : RegsPreserved [.x9, .x18, .x20] s (rA.res.toState s) := SymState.regsPreserved (by decide) s _
  exact ⟨_, g, ⟨h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), h.s3, h.digs⟩, h.slots, ⟨h.hd.r0, h.hd.r1, h.hd.ctr⟩, rfl, h.s0, rfl, rfl, rfl,
    fun c hc => absurd hc (by omega)⟩

theorem car_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 5) (s : MachineState)
    (h : CarI s0 sp sig N k s) : ∃ t, Go 124 s t ∧ CarI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym rB 3 (by decide) (by decide) s hpc (by simp [Result.obligs, rB.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x10, .x11] s (rB.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (rB.res.toState s).getMem a = s.getMem a := fun a => rfl
  have i1 := h.toMidI.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  obtain ⟨t2, g2, p2, v2, i2, k2, m2⟩ := i1.llb hsp rfl (2615 + 13 * k) 8 156 (by decide) (by omega) rfl (by decide) h.s0 rfl
  generalize rB.res.toState s = t1 at *
  rw [show 2615 + 13 * k - 80 = 2535 + 13 * k by omega] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have b8 := (k12 .x8 (by decide)).trans h.s0
  have b20 := (k12 .x20 (by decide)).trans h.s4
  have g3 := go_sym rC 4 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, rC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, b20, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have k3 : RegsPreserved [.x1, .x10, .x11] t2 (rC.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ x, (rC.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1090 + 16 * k) then BitVec.ofNat 64 (byt sig (2535 + 13 * k) 8) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, rC.res, memEval, Addr.eval, E.eval, b20, v2, BitVec.add_zero]
  have i3 := i2.next hsp k3 (by decide) (store_frame m3 (by omega)) (by simp only [List.mem_singleton, forall_eq]; omega)
  have c10 : (rC.res.toState t2).getReg .x10 = BitVec.ofNat 64 (2615 + 13 * k + 8) := by
    simp only [Result.toState_getReg, rC.res, RegFile.get, E.eval, BinOp.eval, b8, bv_ofNat_add]
  obtain ⟨t4, g4, p4, v4, i4, k4, m4⟩ := i3.llb hsp rfl (2615 + 13 * k + 8) 5 160 (by decide) (by omega) rfl (by decide) c10 rfl
  clear c10
  generalize rC.res.toState t2 = t3 at *
  rw [show 2615 + 13 * k + 8 - 80 = 2535 + 13 * k + 8 by omega] at v4
  have k14 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t4 := (k12.trans k3 (fun _ h => h) (by decide)).trans k4 (fun _ h => h) (by decide)
  have h8 := (k14 .x8 (by decide)).trans h.s0
  have h9 := (k14 .x9 (by decide)).trans h.s1
  have h18 := (k14 .x18 (by decide)).trans h.s2
  have h20 := (k14 .x20 (by decide)).trans h.s4
  have a1 : t4.getReg .x19 + (t4.getReg .x9 + 4#64) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (0x1a00 + 8 * (4 + k)) := by
    rw [h9, i4.s3, bv_ofNat_add, shl3, bv_ofNat_add, Nat.add_comm k 4]
  have hd := i4.digs (4 + k) (by omega)
  have g5 := go_sym rD 11 (by decide) (by decide) t4 p4 (by
    simp only [Result.obligs, rD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, a1, h20, bv_ofNat_add, BitVec.add_zero, and_true]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have e2 : BitVec.ofNat 64 (byt sig (2535 + 13 * k + 8) 5) ||| BitVec.ofNat 64 (dig N (4 + k)) <<< 40 =
      BitVec.ofNat 64 (byt sig (2535 + 13 * k + 8) 5 + dig N (4 + k) * 2 ^ 40) := or_glue (byt_lt sig _ 5) (by decide)
  have m5 : ∀ x, (rD.res.toState t4).getMem x = if x = BitVec.ofNat 64 (0x1090 + 16 * k + 8) then
      BitVec.ofNat 64 (byt sig (2535 + 13 * k + 8) 5 + dig N (4 + k) * 2 ^ 40) else t4.getMem x := fun x => by
    rw [← e2]
    simp only [Result.toState_getMem, rD.res, memEval, Addr.eval, E.eval, BinOp.eval, a1, h20, hd, v4, bv_ofNat_add]
    rfl
  have k5 : RegsPreserved [.x7, .x8, .x9, .x10, .x20, .x28] t4 (rD.res.toState t4) := SymState.regsPreserved (by decide) t4 _
  have i5 := i4.next hsp k5 (by decide) (store_frame m5 (by omega)) (by simp only [List.mem_singleton, forall_eq]; omega)
  have hm : ∀ x, (rD.res.toState t4).getMem x = if x = BitVec.ofNat 64 (0x1090 + 16 * k + 8) then
      BitVec.ofNat 64 (byt sig (2535 + 13 * k + 8) 5 + dig N (4 + k) * 2 ^ 40) else
      if x = BitVec.ofNat 64 (0x1090 + 16 * k) then BitVec.ofNat 64 (byt sig (2535 + 13 * k) 8) else s.getMem x := fun x => by
    rw [m5, m4, m3, m2, m1]
  have hf : MemEqOutside [(0x1090 + 16 * k, 0x1090 + 16 * k + 16)] s (rD.res.toState t4) := fun x hx => by
    have := hx _ List.mem_cons_self
    have hne : ∀ j < 16, x ≠ BitVec.ofNat 64 (0x1090 + 16 * k + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  have hu : (BitVec.ofNat 64 (k + 1)).ult 5#64 = decide (k + 1 < 5) := onat_ult (by omega) (by decide)
  refine ⟨_, ((((g1.trans g2).trans g3).trans g4).trans g5).mono (by decide), i5, h.slots.keep le_rfl hf (by simp only [List.mem_singleton, forall_eq]; omega),
    h.hd.keep hf (by simp only [List.mem_singleton, forall_eq]; omega), ?_, ?_, ?_, (k5 _ (by decide)).trans h18, ?_, fun c hc => ?_⟩
  · simp only [Result.toState_pc, rD.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 5 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, rD.res, RegFile.get, E.eval, BinOp.eval, h8, bv_ofNat_add]; congr 1
  · simp only [Result.toState_getReg, rD.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]
  · simp only [Result.toState_getReg, rD.res, RegFile.get, E.eval, BinOp.eval, h20, bv_ofNat_add]; congr 1
  · rw [hm, hm]
    by_cases hck : c = k
    · subst hck
      exact ⟨by rw [if_neg (by rw [onat_inj] <;> omega), if_pos rfl], by rw [if_pos rfl]⟩
    · rw [if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
      exact h.cars c (by omega)

/-! ### Test and epilogue -/

shrincs_block zA := symRun {} ((CODE_unpack_sig.drop 56).take 3) (PU 56) 29
shrincs_block zB := symRun {} ((CODE_unpack_sig.drop 171).take 2) (PU 171) 29
shrincs_block zC := symRun {} ((CODE_unpack_sig.drop 173).take 1) (PU 173) 29
shrincs_block zD := symRun {} ((CODE_unpack_sig.drop 174).take 3) (PU 174) 29

/-- The test reads limb 0, which is 0 exactly when the number is below the product of the radices. -/
theorem test_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState) (h : TriI s0 sp sig (smallN sig) 56 s) :
    ∃ t, Go 3 s t ∧ t.pc = PU (if smallN sig < smallRad.prod then 59 else 173) ∧ MidI s0 sp sig (smallN sig) t := by
  have g := go_sym zA 3 (by decide) (by decide) s h.pc (by simp [Result.obligs, zA.res, Oblig.all])
  have k1 : RegsPreserved [.x5, .x6] s (zA.res.toState s) := SymState.regsPreserved (by decide) s _
  have hl : s.getMem 0x1800#64 = BitVec.ofNat 64 (smallN sig / preRad 180 % 2 ^ 32) := by simpa using h.limbs.2 0 (by decide)
  refine ⟨_, g, ?_, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), (k1 _ (by decide)).trans h.s3, h.digs⟩
  simp only [Result.toState_pc, zA.res, E.eval, CmpOp.eval, hl]
  have hz : (BitVec.ofNat 64 (smallN sig / preRad 180 % 2 ^ 32) = 0#64) ↔ smallN sig < smallRad.prod := by
    rw [← reject_iff (smallN_lt sig)]
    exact onat_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  by_cases hc : smallN sig < smallRad.prod
  · rw [if_pos hc, hz.2 hc]; rfl
  · rw [if_neg hc, if_pos (by simpa [bne_iff_ne] using fun e => hc (hz.1 e))]

/-- Epilogue. -/
theorem ret_run {s : MachineState} (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) {sig : Sig} (t : MachineState)
    (h : Fr s ((s.getReg .x2).toNat - 80) sig t) (hpc : t.pc = PU 174) :
    ∃ u, Go 3 t u ∧ u.getReg .x10 = t.getReg .x10 ∧ (∀ a, u.getMem a = t.getMem a) ∧
      Ret s u allClob [(0x1060, 0x10e0), (0x1800, 0x1fa0), (0x2000, 0x3520), stk s 80] := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xfffb20 := hhi
  have g := go_sym zD 3 (by decide) (by decide) t hpc (by
    simp only [Result.obligs, zD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.spv, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  refine ⟨_, g, rfl, fun a => rfl, ?_, fun r hr => ?_, fun a ha => ?_⟩
  · simp only [Result.toState_pc, zD.res, E.eval, BinOp.eval, h.spv, h.ra]; rfl
  · have e2 : (zD.res.toState t).getReg .x2 = s.getReg .x2 := by
      simp only [Result.toState_getReg, zD.res, RegFile.get, E.eval, BinOp.eval, h.spv]
      exact bv_sub_add_cancel_nat (by omega)
    cases r <;> first | exact absurd (by decide) hr | exact e2 | exact h.gp | exact h.tp | rfl
  · refine h.mem a fun r hr => ?_
    simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · have := ha (stk s 80) (by simp)
      simp only [stk] at this
      show _ < (s.getReg .x2).toNat - 80 ∨ (s.getReg .x2).toNat - 80 + 80 ≤ _; omega

end ShrincsGolfCandidate.S2795.Machine.UnpackU
