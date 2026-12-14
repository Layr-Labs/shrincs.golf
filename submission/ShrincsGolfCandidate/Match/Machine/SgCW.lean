import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.DigCw

/-! Guest VM signer decoder for the separate group and digit-sum fields (`CODE_SG_unrank_cw` at `SG_PC_unrank_cw`). -/

namespace ShrincsGolfCandidate.S2769.Machine.SgCW

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun

set_option maxRecDepth 8000

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.Dig (rob rob_lt ro_byte bv_ult_nat)
open ShrincsGolfCandidate.S2769.Machine.Dig.InlineV (cwIn cwOut cwRun_spec)

private theorem codeAt_SG_cw22 : CodeAt signImage SG_PC_unrank_cw NAT_CODE_cw := by
  have h : CODE_SG_unrank_cw.take 22 = NAT_CODE_cw := by decide +kernel
  have hsub := codeAt_SG_unrank_cw.piece 0 22 (by decide)
  rw [BitVec.add_zero] at hsub
  simpa [h] using hsub

private theorem cw_cold_all : ∀ j < 22, ColdPC (SG_PC_unrank_cw + BitVec.ofNat 64 (4 * j)) :=
  coldRangeBool_spec (pc := SG_PC_unrank_cw) (n := 22) (by decide +kernel)

private theorem lbu_ro_cold {p : Word} {code : List (BitVec 32)} (hc : CodeAt signImage p code)
    (idx : Nat) {w : BitVec 32} (hw : code[idx]? = some w)
    {rd rs : Reg} {off : BitVec 12} (hd : decodeInstruction w = some (.base (.LBU rd rs off)))
    (hrd : rd ≠ .x0) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx))
    (hp : ColdPC (p + BitVec.ofNat 64 (4 * idx)))
    (hro : RodataAt s) {a : Nat} (ha : a < 1424)
    (hA : s.getReg rs + signExtend12 off = BitVec.ofNat 64 (RODATA_LO + a)) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [rd] s t ∧
      t.getReg rd = BitVec.ofNat 64 (rob a) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have hf : fetch signImage s = some (.base (.LBU rd rs off)) :=
    (CodeAt.fetch_at hc idx w hw s hpc).trans hd
  have hav : accessValid (s.getReg rs + signExtend12 off) 1 = true :=
    accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega)
  have hsf : SafeInstr s (.base (.LBU rd rs off)) := by
    change SafeWord (s.getReg rs + signExtend12 off)
    rw [hA]; exact Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hs : ordinaryStep s (.base (.LBU rd rs off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hav, execInstrBr]
  rw [hA, ro_byte hro ha] at hs
  refine ⟨_, PSteps.step hf hs hsf (hpc ▸ hp) (PSteps.refl _), ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1; exact bv_ofNat_add _ 4
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s rd r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq hrd
  · simp

private theorem plain_block_cold {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat}
    (hc : CodeAt signImage p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res)
    (hind : allPcIndep sub = true) (hobl : res.st.obl = []) (hmem : res.st.mem = [])
    (hcs : symRunConstSafe {} sub 0x1000#64 fuel SymState.init = true)
    (hP : ∀ j < sub.length, ColdPC ((p + BitVec.ofNat 64 (4 * idx)) + BitVec.ofNat 64 (4 * j)))
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, ColdSteps s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧
      t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_psteps_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) hP s hpc
      (by rw [Result.obligsSafe, hobl]; trivial) hcs,
    fun r => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩

private def CODE_cw_body := NAT_CODE_cw_body.drop 3
private def cwB : List (BitVec 32) := (NAT_CODE_cw_body.drop 3).take 3
private def cwC : List (BitVec 32) := (CODE_cw_body.drop 3).take 1
private def cwH : List (BitVec 32) := (CODE_cw_body.drop 5).take 1
private def cwI : List (BitVec 32) := (CODE_cw_body.drop 6).take 4
private def cwJ : List (BitVec 32) := (CODE_cw_body.drop 10).take 5
shrincs_block cwSymB := symRun {} cwB 0x1000#64 30
shrincs_block cwSymC := symRun {} cwC 0x1000#64 30
shrincs_block cwSymH := symRun {} cwH 0x1000#64 30
shrincs_block cwSymI := symRun {} cwI 0x1000#64 30
shrincs_block cwSymJ := symRun {} cwJ 0x1000#64 30
private theorem cwIndB : allPcIndep cwB = true := rfl
private theorem cwIndC : allPcIndep cwC = true := rfl
private theorem cwIndH : allPcIndep cwH = true := rfl
private theorem cwIndI : allPcIndep cwI = true := rfl
private theorem cwIndJ : allPcIndep cwJ = true := rfl
private theorem cw_addr (a : Nat) :
    BitVec.ofNat 64 (0x1000000 + a) + signExtend12 0xdb0#12 =
    BitVec.ofNat 64 (RODATA_LO + (832 + a)) := by
  rw [Nat.add_comm 0x1000000, ← bv_ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 0x1000000 + signExtend12 0xdb0#12 = BitVec.ofNat 64 (RODATA_LO + 832) from rfl,
    bv_ofNat_add, Nat.add_comm a, Nat.add_assoc]

/-- The inner loop (words 4..9 of `CODE_cw_body`, i.e., `SG_PC_unrank_cw + 4 * 10 .. 4 * 15`). -/
theorem cw_in_cold {p : Word} (hc : CodeAt signImage p CODE_cw_body)
    (hP : ∀ j < 15, ColdPC (p + BitVec.ofNat 64 (4 * j))) (q e : Nat) (he : e < 256) :
    ∀ f k d k' d' st, k < 256 → cwIn q e f k d = some (k', d', st) → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 4) → RodataAt s →
      s.getReg .x30 = BitVec.ofNat 64 (0x1000000 + (32 * q + (e - d))) → s.getReg .x29 = BitVec.ofNat 64 d →
      s.getReg .x11 = BitVec.ofNat 64 k →
      ∃ t, ColdSteps s st st t ∧ t.pc = p + BitVec.ofNat 64 (4 * 10) ∧ RegsPreserved [.x11, .x29, .x30, .x31] s t ∧
        t.getReg .x11 = BitVec.ofNat 64 k' ∧ t.getReg .x29 = BitVec.ofNat 64 d' ∧
        t.getReg .x30 = BitVec.ofNat 64 (0x1000000 + (32 * q + (e - d'))) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hPoff : ∀ i n, i + n ≤ 15 → ∀ j < n, ColdPC ((p + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 (4 * j)) := by
    intro i n hin j hj
    rw [BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]
    exact hP (i + j) (by omega)
  intro f
  induction f with
  | zero => intro k d k' d' st _ h; simp [cwIn] at h
  | succ f ih =>
    intro k d k' d' st hk256 h s hpc hro h30 h29 h11
    rw [cwIn] at h
    by_cases hg : d ≤ e ∧ 832 + 32 * q + (e - d) < 1424
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    obtain ⟨t2, s2, p2, r2, e31, m2⟩ := lbu_ro_cold hc 4 rfl (rd := .x31) (rs := .x30)
      (off := 0xdb0#12) rfl (by decide) s hpc (hP 4 (by decide)) hro hg.2 (by
        rw [h30, cw_addr, Nat.add_assoc 832])
    obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block_cold hc 5 1 rfl (by decide) cwSymH cwIndH rfl rfl (by decide) (hPoff 5 1 (by decide)) t2 p2
    replace r3 : RegsPreserved [] t2 t3 := r3 _ rfl
    have hC := rob_lt (832 + 32 * q + (e - d))
    generalize rob (832 + 32 * q + (e - d)) = C at *
    have r13 : RegsPreserved [.x31] s t3 := r2.trans r3 (fun _ h => h) (by decide)
    have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if k < C then 10 else 6) := by
      rw [p3]
      simp only [cwSymH.res, E.eval, CmpOp.eval, e31, (r2 .x11 (by decide)).trans h11, bv_ult_nat (by omega : k < 2 ^ 64) (by omega : C < 2 ^ 64), decide_eq_true_eq]
      split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
    have mm : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m2 m)
    split_ifs at h with hlt
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [if_pos hlt] at p3'
      exact ⟨t3, s2.trans s3, p3', r13.mono (by decide), (r13 _ (by decide)).trans h11, (r13 _ (by decide)).trans h29, (r13 _ (by decide)).trans h30, mm⟩
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨k1, d1, st1⟩, h, hx⟩ := h
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      rw [if_neg hlt] at p3'
      have hd1 : d + 1 ≤ e := by
        cases f with
        | zero => simp [cwIn] at h
        | succ f' =>
          rw [cwIn] at h
          by_contra hc'; rw [if_neg (fun h' => hc' h'.1)] at h; cases h
      obtain ⟨t4, s4, v4, p4, r4, m4⟩ := plain_block_cold hc 6 4 rfl (by decide) cwSymI cwIndI rfl rfl (by decide) (hPoff 6 4 (by decide)) t3 p3'
      replace r4 : RegsPreserved [.x11, .x29, .x30] t3 t4 := r4 _ rfl
      have f29 : t4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 .x29 (by decide), h29]; exact bv_ofNat_add _ 1
      have f11 : t4.getReg .x11 = BitVec.ofNat 64 (k - C) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 .x11 (by decide), h11, r3 .x31 (by decide), e31, bv_ofNat_sub (by omega) (by omega)]
      have f30 : t4.getReg .x30 = BitVec.ofNat 64 (0x1000000 + (32 * q + (e - (d + 1)))) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 .x30 (by decide), h30]
        rw [show 0x1000000 + (32 * q + (e - d)) = 0x1000000 + (32 * q + (e - (d + 1))) + 1 by omega]
        exact bv_add_neg_one (by omega)
      have p4' : t4.pc = p + BitVec.ofNat 64 (4 * 4) := p4.trans (bv_reloc_off p _ _ _ (by simp [cwSymI.res, E.eval]))
      obtain ⟨t5, s5, p5, r5, e11, e29', e30', m5⟩ := ih _ _ _ _ _ (by omega) h t4 p4' (fun i hi => (m4 _).trans ((mm _).trans (hro i hi))) f30 f29 f11
      exact ⟨t5, (((s2.trans s3).trans s4).trans s5).of_eq (by simp only [cwSymH.res, cwSymI.res]; omega) (by simp only [cwSymH.res, cwSymI.res]; omega),
        p5, (r13.trans r4 (by decide) (by decide)).trans r5 (fun _ h => h) (fun _ h => h), e11, e29', e30', fun m => (m5 m).trans ((m4 m).trans (mm m))⟩

/-- Registers at the head of the outer loop (word 3). -/
structure CwSt (t : MachineState) (n q i e k : Nat) : Prop where
  x11 : t.getReg .x11 = BitVec.ofNat 64 k
  x13 : t.getReg .x13 = BitVec.ofNat 64 (n - i)
  x30 : t.getReg .x30 = BitVec.ofNat 64 (0x1000000 + (32 * (q + i) + e))
  x12 : t.getReg .x12 = BitVec.ofNat 64 (0x1240 + 8 * i)

def cwClob : List Reg := [.x11, .x13, .x14, .x16, .x12, .x29, .x30, .x31]

/-- One turn of the outer loop. -/
theorem cw_turn_cold {p : Word} (hc : CodeAt signImage p CODE_cw_body)
    (hP : ∀ j < 15, ColdPC (p + BitVec.ofNat 64 (4 * j)))
    (n q i e k k' d st f : Nat) (hn : n < 256) (_hq : q < 256) (hi : i < 4) (hin_lt : i < n) (he : e < 256)
    (hk : k < 256) (hin : cwIn (q + i) e f k 0 = some (k', d, st)) (_hd : d ≤ e) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 3))
    (hro : RodataAt s) (hS : CwSt s n q i e k) :
    ∃ t N, N ≤ st + 8 ∧ ColdSteps s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i + 1 < n then 3 else 15) ∧ RegsPreserved cwClob s t ∧ CwSt t n q (i + 1) (e - d) k' ∧
      t.getMem (BitVec.ofNat 64 (0x1240 + 8 * i)) = BitVec.ofNat 64 d ∧ ∀ m, m ≠ BitVec.ofNat 64 (0x1240 + 8 * i) → t.getMem m = s.getMem m := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hPoff : ∀ i' n', i' + n' ≤ 15 → ∀ j < n', ColdPC ((p + BitVec.ofNat 64 (4 * i')) + BitVec.ofNat 64 (4 * j)) := by
    intro i' n' hin' j hj
    rw [BitVec.add_assoc, bv_ofNat_add, show 4 * i' + 4 * j = 4 * (i' + j) by omega]
    exact hP (i' + j) (by omega)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block_cold hc 3 1 rfl (by decide) cwSymC cwIndC rfl rfl (by decide) (hPoff 3 1 (by decide)) s hpc
  replace r1 : RegsPreserved [.x29] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 4) := p1.trans (bv_reloc_off p _ _ _ (by simp [cwSymC.res, E.eval]))
  have e30 : t1.getReg .x30 = BitVec.ofNat 64 (0x1000000 + (32 * (q + i) + (e - 0))) := by
    rw [v1]; exact hS.x30
  obtain ⟨t6, s6, p6, r6, f11, f29, f30, m6⟩ := cw_in_cold hc hP (q + i) e he f k 0 k' d st hk hin t1 p1 (fun j hj => (m1 _).trans (hro j hj)) e30 (v1 _) ((r1 _ (by decide)).trans hS.x11)
  have r16 : RegsPreserved [.x11, .x29, .x30, .x31] s t6 := r1.trans r6 (by decide) (by decide)
  have hA : t6.getReg .x12 = BitVec.ofNat 64 (0x1240 + 8 * i) := (r16 _ (by decide)).trans hS.x12
  have s7 := symRun_psteps_reloc cwSymJ cwIndJ (CodeAt.sub hc 10 5 (by decide)) (hPoff 10 5 (by decide)) t6 p6 (by
    simp only [Result.obligsSafe, cwSymJ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hA, BitVec.add_zero]
    exact safeAccessValid_of_align8 (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)))
  set u := cwSymJ.res.st.toState t6 (cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 10) - 0x1000#64)) with hu
  have m7 : ∀ m, u.getMem m = if m = BitVec.ofNat 64 (0x1240 + 8 * i) then BitVec.ofNat 64 d else t6.getMem m := fun m => by
    rw [hu, ← hA, ← f29, SymState.toState_getMem]
    simp only [cwSymJ.res, memEval, Addr.eval, E.eval, BitVec.add_zero]
  have r7 : RegsPreserved [.x13, .x30, .x12] t6 u := SymState.regsPreserved rfl t6 _
  have r17 : RegsPreserved cwClob s u := r16.trans r7 (by decide) (by decide)
  have e13 : t6.getReg .x13 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - (i + 1)) := by
    rw [r16 _ (by decide), hS.x13, show n - i = n - (i + 1) + 1 by omega]
    exact bv_add_neg_one (by omega)
  refine ⟨u, _, ?_, (s1.trans s6).trans s7, ?_, r17, ⟨(r7 _ (by decide)).trans f11, ?_, ?_, ?_⟩, ?_, fun m hm => ?_⟩
  · simp only [cwSymC.res, cwSymJ.res]; omega
  · simp only [hu, SymState.toState_pc, cwSymJ.res, E.eval, BinOp.eval, CmpOp.eval, e13]
    by_cases hlt : i + 1 < n
    · have hne : (BitVec.ofNat 64 (n - (i + 1)) != 0#64) = true := by
        rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_pos hlt, if_pos hne]; exact bv_reloc_off p _ _ _ (by decide)
    · have hze : n - (i + 1) = 0 := by omega
      rw [if_neg hlt, hze]; exact bv_reloc_off p _ _ _ (by decide)
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval]; exact e13
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval]
    rw [f30, bv_ofNat_add]; congr 1; omega
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval, hA, bv_ofNat_add]; congr 1
  · rw [m7, if_pos rfl]
  · rw [m7, if_neg hm, m6, m1]

/-- The outer loop. -/
theorem cw_out_cold {p : Word} (hc : CodeAt signImage p CODE_cw_body)
    (hP : ∀ j < 15, ColdPC (p + BitVec.ofNat 64 (4 * j))) (r n q : Nat) (hn : n < 256) (hq : q < 256) :
    ∀ f i e k ds st, cwOut r n q f i e k = some (ds, st) → i < n → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 3) → RodataAt s → CwSt s n q i e k →
      ∃ t N, N ≤ st ∧ ColdSteps s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * 15) ∧ RegsPreserved cwClob s t ∧ n ≤ 4 ∧
        (∀ j, i ≤ j → j < n → t.getMem (BitVec.ofNat 64 (0x1240 + 8 * j)) = BitVec.ofNat 64 (ds.getD (j - i) 0)) ∧ MemEqOutside [(0x1240 + 8 * i, 0x1260)] s t := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro i e k ds st h; simp [cwOut] at h
  | succ f ih =>
    intro i e k ds st h hin s hpc hro hS
    rw [cwOut] at h
    by_cases hg : i < 4 ∧ e < 256 ∧ k < 256
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    split at h
    · cases h
    · rename_i k' d st1 h1
      by_cases hd : d ≤ e
      swap
      · rw [if_neg hd] at h; cases h
      rw [if_pos hd] at h
      split_ifs at h with hn1
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨ds2, st2⟩, h, hx⟩ := h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn_cold hc hP n q i e k k' d st1 _ hn hq hg.1 hin hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_pos hn1] at p1
        have hro1 : RodataAt t := fun j hj => (m1 _ (adr_ne (by omega) (by omega) (by omega))).trans (hro j hj)
        obtain ⟨u, N2, hN2, s2, p2, r2, n4, w2, m2⟩ := ih (i + 1) _ _ _ _ h hn1 t p1 hro1 S1
        refine ⟨u, N + N2, by omega, s1.trans s2, p2, r1.trans r2 (fun _ h => h) (fun _ h => h), n4, fun j h1 h2 => ?_, fun m hm => ?_⟩
        · by_cases hj : j = i
          · subst hj
            rw [m2, w1, Nat.sub_self]; · rfl
            intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
          · rw [w2 j (by omega) h2, show j - i = j - (i + 1) + 1 by omega, List.getD_cons_succ]
        · have h0 := hm _ (List.mem_singleton_self _)
          simp only at h0
          rw [m2, m1]
          · rintro rfl
            rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
          · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn_cold hc hP n q i e k k' d st1 _ hn hq hg.1 hin hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_neg hn1] at p1
        refine ⟨t, N, hN, s1, p1, r1, by omega, fun j h1 h2 => ?_, fun m hm => m1 m ?_⟩
        · obtain rfl : j = i := by omega
          rw [w1, Nat.sub_self]; rfl
        · rintro rfl
          have h0 := hm _ (List.mem_singleton_self _)
          rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega

private theorem rnd_byte (a : Nat) (x : BitVec 12) (b : Nat)
    (h : BitVec.ofNat 64 0x1000000 + signExtend12 x = BitVec.ofNat 64 (RODATA_LO + 712 + b)) :
    BitVec.ofNat 64 (0x1000000 + a) + signExtend12 x =
      BitVec.ofNat 64 (RODATA_LO + (712 + a + b)) := by
  rw [Nat.add_comm 0x1000000, ← bv_ofNat_add, BitVec.add_assoc, h, bv_ofNat_add]
  congr 1
  omega

def CwFalls (next : Word) (s t : MachineState) (clob : List Reg) (rs : List (Nat × Nat)) : Prop :=
  t.pc = next ∧ RegsPreserved clob s t ∧ MemEqOutside rs s t

theorem cwBody_cold {p : Word} (hc : CodeAt signImage p NAT_CODE_cw_body)
    (hP : ∀ j < 18, ColdPC (p + BitVec.ofNat 64 (4 * j))) (s : MachineState) (hpc : s.pc = p) (htp : s.getReg .x7 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x5 = BitVec.ofNat 64 (0x1000000 + 8 * r)) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 290 ∧ cyc ≤ 290 ∧ ColdSteps s n cyc t ∧ CwFalls (p + BitVec.ofNat 64 (4 * 18)) s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (CodeW.plainDigitsOf r k) := by
  have hPoff : ∀ i' n', i' + n' ≤ 18 → ∀ j < n', ColdPC ((p + BitVec.ofNat 64 (4 * i')) + BitVec.ofNat 64 (4 * j)) := by
    intro i' n' hin' j hj
    rw [BitVec.add_assoc, bv_ofNat_add, show 4 * i' + 4 * j = 4 * (i' + j) by omega]
    exact hP (i' + j) (by omega)
  obtain ⟨hn, st, hst, hrun⟩ := cwRun_spec r k hr hk
  obtain ⟨t1, s1, p1, r1, e13, m1⟩ := lbu_ro_cold hc 0 rfl (rd := .x13) (rs := .x5) (off := 0xd3c#12)
    rfl (by decide) s (hpc.trans (BitVec.add_zero p).symm) (hP 0 (by decide)) hro (a := 712 + 8 * r + 4) (by omega)
    (by rw [ha0]; exact rnd_byte _ _ 4 rfl)
  obtain ⟨t2, s2, p2, r2, e14, m2⟩ := lbu_ro_cold hc 1 rfl (rd := .x14) (rs := .x5) (off := 0xd3d#12)
    rfl (by decide) t1 p1 (hP 1 (by decide)) (fun i hi => (m1 _).trans (hro i hi)) (a := 712 + 8 * r + 5) (by omega)
    (by rw [r1 _ (by decide), ha0]; exact rnd_byte _ _ 5 rfl)
  have g2 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  obtain ⟨tq, sq, pq, rq, eq, mq⟩ := lbu_ro_cold hc 2 rfl (rd := .x15) (rs := .x5) (off := 0xd3e#12)
    rfl (by decide) t2 p2 (hP 2 (by decide)) (fun i hi => (g2 _).trans (hro i hi)) (a := 712 + 8 * r + 6) (by omega)
    (by rw [r2 _ (by decide), r1 _ (by decide), ha0]; exact rnd_byte _ _ 6 rfl)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block_cold hc 3 3 rfl (by decide) cwSymB cwIndB rfl rfl (by decide) (hPoff 3 3 (by decide)) tq pq
  replace r3 : RegsPreserved [.x15, .x30] tq t3 := r3 _ rfl
  replace p3 : t3.pc = p + BitVec.ofNat 64 (4 * 6) := p3.trans (bv_reloc_off p _ _ _ (by simp [cwSymB.res, E.eval]))
  have r03 : RegsPreserved [.x13, .x14, .x15, .x30] s t3 :=
    ((r1.trans r2 (c := [.x13, .x14, .x15, .x30]) (by decide) (by decide)).trans rq (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  let q := rob (712 + 8 * r + 6)
  have hS : CwSt t3 (rob (712 + 8 * r + 4)) q 0 (rob (712 + 8 * r + 5)) k := by
    refine ⟨(r03 _ (by decide)).trans ha1, by rw [r3 _ (by decide), rq _ (by decide), r2 _ (by decide), e13, Nat.sub_zero], ?_, (r03 _ (by decide)).trans ha2⟩
    rw [v3]
    simp only [cwSymB.res, RegFile.get, E.eval, BinOp.eval]
    rw [rq .x7 (by decide), r2 .x7 (by decide), r1 .x7 (by decide), htp, rq .x14 (by decide), e14, eq]
    have hq : q < 256 := rob_lt _
    rw [show (5#64 : Word).toNat % 64 = 5 from rfl, bv_shl_ofNat_eq q 5 (by decide) (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [wadd, wof, Nat.add_zero]
    omega
  have hpos : 0 < (CodeW.caps r).length := by unfold CodeW.caps; split_ifs <;> simp
  have hc' : CodeAt signImage (p + BitVec.ofNat 64 (4 * 3)) CODE_cw_body := CodeAt.sub hc 3 15 (by decide)
  obtain ⟨t6, N, hN, s6, p6, r6, hn4, w6, m6⟩ := cw_out_cold hc' (hPoff 3 15 (by decide)) r (rob (712 + 8 * r + 4)) q (rob_lt _) (rob_lt _) 4 0 _ k _ st hrun (by omega) t3
    (by rw [p3, BitVec.add_assoc]; rfl) (fun i hi => (m3 _).trans ((mq _).trans ((g2 _).trans (hro i hi)))) hS
  rw [BitVec.add_assoc] at p6
  have r07 : RegsPreserved leafClob s t6 := r03.trans r6 (by decide) (by decide)
  refine ⟨_, _, _, ?_, ?_, ((((s1.trans s2).trans sq).trans s3).trans s6), ⟨p6, r07, fun m hm => ?_⟩, fun d hd => ?_⟩
  · simp only [cwSymB.res]; omega
  · simp only [cwSymB.res]; omega
  · exact (m6 m hm).trans ((m3 m).trans ((mq m).trans (g2 m)))
  · have h := w6 d (by omega) (by have := CodeW.caps_length_s2795 r; omega)
    rw [← bv_ofNat_add, Nat.sub_zero] at h
    exact h

private def cwHead := NAT_CODE_cw.take 3
shrincs_block cwStart := symRun {} cwHead 0x1000#64 6
private theorem cwIndStart : allPcIndep cwHead = true := rfl

theorem unrankCw_cold (s : MachineState) (hpc : s.pc = SG_PC_unrank_cw) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ ColdSteps s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (CodeW.plainDigitsOf r k) := by
  have hc := codeAt_SG_cw22
  have hPoff : ∀ i' n', i' + n' ≤ 22 → ∀ j < n', ColdPC ((SG_PC_unrank_cw + BitVec.ofNat 64 (4 * i')) + BitVec.ofNat 64 (4 * j)) := by
    intro i' n' hin' j hj
    rw [BitVec.add_assoc, bv_ofNat_add, show 4 * i' + 4 * j = 4 * (i' + j) by omega]
    exact cw_cold_all (i' + j) (by omega)
  obtain ⟨u, st0, v0, p0, r0, m0⟩ := plain_block_cold hc 0 3 rfl (by decide) cwStart cwIndStart rfl rfl (by decide) (hPoff 0 3 (by decide)) s (hpc.trans (BitVec.add_zero SG_PC_unrank_cw).symm)
  replace r0 : RegsPreserved [.x5, .x7] s u := r0 _ rfl
  replace p0 : u.pc = SG_PC_unrank_cw + BitVec.ofNat 64 (4 * 3) := p0.trans (bv_reloc_off SG_PC_unrank_cw _ _ _ (by simp [cwStart.res, E.eval]))
  have e5 : u.getReg .x5 = BitVec.ofNat 64 (0x1000000 + 8 * r) := by
    rw [v0]; simp only [cwStart.res, RegFile.get, E.eval, BinOp.eval, ha0]
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shl_ofNat_eq _ 3 (by decide) (by omega)]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hc' : CodeAt signImage (SG_PC_unrank_cw + BitVec.ofNat 64 (4 * 3)) NAT_CODE_cw_body := CodeAt.sub hc 3 18 (by decide)
  obtain ⟨v, n, c, hn, hc1, st1, ⟨p1, r1, m1⟩, digs⟩ :=
    cwBody_cold hc' (hPoff 3 18 (by decide)) u p0 (by rw [v0]; rfl) r k hr hk (fun i hi => (m0 _).trans (hro i hi)) e5
      ((r0 _ (by decide)).trans ha1) ((r0 _ (by decide)).trans ha2)
  have p2 : v.pc = SG_PC_unrank_cw + BitVec.ofNat 64 (4 * 21) := by rw [p1, BitVec.add_assoc]; rfl
  have st2 := PSteps.of_ret hc 21 rfl v p2 (p2 ▸ cw_cold_all 21 (by decide))
  have r2 : RegsPreserved leafClob s v := r0.trans r1 (by decide) (fun _ h => h)
  refine ⟨_, _, _, ?_, ?_, (st0.trans st1).trans st2,
    ⟨?_, fun r hr => MachineState.getReg_setPC.trans (r2 r hr), fun m hm => (m1 m hm).trans (m0 m)⟩,
    fun d hd => digs d hd⟩
  · simp only [cwStart.res]; omega
  · simp only [cwStart.res]; omega
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [r2 _ (by decide)]

end ShrincsGolfCandidate.S2769.Machine.SgCW
