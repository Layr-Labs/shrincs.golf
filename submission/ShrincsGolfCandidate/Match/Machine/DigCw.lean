import ShrincsGolfCandidate.Match.Machine.DigCwModel
import ShrincsGolfCandidate.S2795.Machine.FieldRunCoef

/-! # Lane D, part 2: `unrank_cw` runs as its model -/

namespace ShrincsGolfCandidate.S2769.Machine.Dig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun

set_option maxRecDepth 8000

theorem rob_lt (a : Nat) : rob a < 256 := Nat.mod_lt _ (by decide)

/-- A byte of the data section. -/
theorem ro_byte {s : MachineState} (h : RodataAt s) {a : Nat} (ha : a < 1424) : (s.getByte (BitVec.ofNat 64 (RODATA_LO + a))).zeroExtend 64 = BitVec.ofNat 64 (rob a) := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have e1 : (BitVec.ofNat 64 RODATA_LO).toNat = RODATA_LO := by rw [wof]; omega
  have h1 := getByte_aligned_eq s (BitVec.ofNat 64 RODATA_LO) (by omega) (a / 8) (a % 8) (Nat.mod_lt _ (by decide)) (by omega)
  rw [e1, Nat.div_add_mod, bv_ofNat_add, h _ (by omega)] at h1
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (lt_trans (rob_lt a) (by decide)), BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rob, Nat.mul_comm (a % 8) 8]
  omega

/-- `lbu` from the data section. -/
theorem lbu_ro {image : Image} {p : Word} {code : List (BitVec 32)} (hc : CodeAt image p code) (idx : Nat) {w : BitVec 32} (hw : code[idx]? = some w)
    {rd rs : Reg} {off : BitVec 12} (hd : decodeInstruction w = some (.base (.LBU rd rs off))) (hrd : rd ≠ .x0) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx))
    (hro : RodataAt s) {a : Nat} (ha : a < 1424) (hA : s.getReg rs + signExtend12 off = BitVec.ofNat 64 (RODATA_LO + a)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [rd] s t ∧ t.getReg rd = BitVec.ofNat 64 (rob a) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have st := Steps.of_lbu ((CodeAt.fetch_at hc idx w hw s hpc).trans hd) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, ro_byte hro ha] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1; exact bv_ofNat_add _ 4
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s rd r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq hrd
  · simp

/-- A byte of the data section (verifier version, excluding `roWords[65]` and `roWords[71]`). -/
theorem ro_byte_vf {s : MachineState} (h : VfRodataAt s) {a : Nat} (ha : a < 1424) (hlo : 576 ≤ a) :
    (s.getByte (BitVec.ofNat 64 (RODATA_LO + a))).zeroExtend 64 = BitVec.ofNat 64 (rob a) := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have e1 : (BitVec.ofNat 64 RODATA_LO).toNat = RODATA_LO := by rw [wof]; omega
  have h1 := getByte_aligned_eq s (BitVec.ofNat 64 RODATA_LO) (by omega) (a / 8) (a % 8) (Nat.mod_lt _ (by decide)) (by omega)
  rw [e1, Nat.div_add_mod, bv_ofNat_add, h _ (by omega) (by omega) (by omega)] at h1
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (lt_trans (rob_lt a) (by decide)), BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rob, Nat.mul_comm (a % 8) 8]
  omega

/-- `lbu` from the verifier data section (`a ≥ 576`). -/
theorem lbu_ro_vf {image : Image} {p : Word} {code : List (BitVec 32)} (hc : CodeAt image p code) (idx : Nat) {w : BitVec 32} (hw : code[idx]? = some w)
    {rd rs : Reg} {off : BitVec 12} (hd : decodeInstruction w = some (.base (.LBU rd rs off))) (hrd : rd ≠ .x0) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx))
    (hro : VfRodataAt s) {a : Nat} (ha : a < 1424) (hlo : 576 ≤ a) (hA : s.getReg rs + signExtend12 off = BitVec.ofNat 64 (RODATA_LO + a)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [rd] s t ∧ t.getReg rd = BitVec.ofNat 64 (rob a) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have st := Steps.of_lbu ((CodeAt.fetch_at hc idx w hw s hpc).trans hd) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, ro_byte_vf hro ha hlo] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1; exact bv_ofNat_add _ 4
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s rd r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq hrd
  · simp

private def cwA : List (BitVec 32) := CODE_unrank_cw.take 4
private def cwB : List (BitVec 32) := (CODE_unrank_cw.drop 7).take 3
private def cwC : List (BitVec 32) := (CODE_unrank_cw.drop 10).take 1
private def cwD : List (BitVec 32) := (CODE_unrank_cw.drop 12).take 1
private def cwE : List (BitVec 32) := (CODE_unrank_cw.drop 13).take 1
private def cwF : List (BitVec 32) := (CODE_unrank_cw.drop 14).take 4
private def cwG : List (BitVec 32) := (CODE_unrank_cw.drop 18).take 2
private def cwH : List (BitVec 32) := (CODE_unrank_cw.drop 21).take 1
private def cwI : List (BitVec 32) := (CODE_unrank_cw.drop 22).take 3
private def cwJ : List (BitVec 32) := (CODE_unrank_cw.drop 25).take 6
shrincs_block cwSymA := symRun {} cwA 0x1000#64 30
shrincs_block cwSymB := symRun {} cwB 0x1000#64 30
shrincs_block cwSymC := symRun {} cwC 0x1000#64 30
shrincs_block cwSymD := symRun {} cwD 0x1000#64 30
shrincs_block cwSymE := symRun {} cwE 0x1000#64 30
shrincs_block cwSymF := symRun {} cwF 0x1000#64 30
shrincs_block cwSymG := symRun {} cwG 0x1000#64 30
shrincs_block cwSymH := symRun {} cwH 0x1000#64 30
shrincs_block cwSymI := symRun {} cwI 0x1000#64 30
shrincs_block cwSymJ := symRun {} cwJ 0x1000#64 30
private theorem cwIndA : allPcIndep cwA = true := rfl
private theorem cwIndB : allPcIndep cwB = true := rfl
private theorem cwIndC : allPcIndep cwC = true := rfl
private theorem cwIndD : allPcIndep cwD = true := rfl
private theorem cwIndE : allPcIndep cwE = true := rfl
private theorem cwIndF : allPcIndep cwF = true := rfl
private theorem cwIndG : allPcIndep cwG = true := rfl
private theorem cwIndH : allPcIndep cwH = true := rfl
private theorem cwIndI : allPcIndep cwI = true := rfl
private theorem cwIndJ : allPcIndep cwJ = true := rfl

/-- A block without obligations, stores and branches: only the values matter. -/
theorem plain_block {image : Image} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat} (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true) (hobl : res.st.obl = []) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) s hpc (by rw [Result.obligs, hobl]; trivial), fun r => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _,    SymState.memEq_of_nil hmem s _⟩

theorem bv_ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

/-- The inner loop. -/
theorem cw_in {image : Image} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (q e lim : Nat) (he : e < 256) (hl : lim < 256) :
    ∀ f k d k' d' st, k < 256 → cwIn q e lim f k d = some (k', d', st) → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 18) → RodataAt s →
      s.getReg .x7 = BitVec.ofNat 64 lim → s.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q)) → s.getReg .x29 = BitVec.ofNat 64 d →
      s.getReg .x14 = BitVec.ofNat 64 e → s.getReg .x11 = BitVec.ofNat 64 k →
      ∃ t, Steps image s st st t ∧ t.pc = p + BitVec.ofNat 64 (4 * 25) ∧ RegsPreserved [.x11, .x29, .x30, .x31] s t ∧
        t.getReg .x11 = BitVec.ofNat 64 k' ∧ t.getReg .x29 = BitVec.ofNat 64 d' ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro k d k' d' st _ h; simp [cwIn] at h
  | succ f ih =>
    intro k d k' d' st hk256 h s hpc hro h7 h28 h29 h14 h11
    rw [cwIn] at h
    by_cases hg : d ≤ e ∧ 832 + 32 * q + (e - d) < 1424
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 18 2 rfl (by decide) cwSymG cwIndG rfl rfl s hpc
    replace r1 : RegsPreserved [.x30] s t1 := r1 _ rfl
    have e30 : t1.getReg .x30 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q + (e - d))) := by
      rw [v1]; simp only [cwSymG.res, RegFile.get, E.eval, BinOp.eval, h28, h29, h14]
      rw [bv_ofNat_sub hg.1 (by omega), bv_ofNat_add, Nat.add_assoc]
    replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 20) := p1.trans (bv_reloc_off p _ _ _ (by simp [cwSymG.res, E.eval]))
    obtain ⟨t2, s2, p2, r2, e31, m2⟩ := lbu_ro hc 20 rfl (rd := .x31) (rs := .x30) (off := 0#12) rfl (by decide) t1 p1 (fun i hi => (m1 _).trans (hro i hi)) hg.2 ((BitVec.add_zero _).trans e30)
    obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 21 1 rfl (by decide) cwSymH cwIndH rfl rfl t2 p2
    replace r3 : RegsPreserved [] t2 t3 := r3 _ rfl
    have hC := rob_lt (832 + 32 * q + (e - d))
    generalize rob (832 + 32 * q + (e - d)) = C at *
    have r13 : RegsPreserved [.x30, .x31] s t3 := (r1.trans r2 (c := [.x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
    have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if k < C then 25 else 22) := by
      rw [p3]
      simp only [cwSymH.res, E.eval, CmpOp.eval, e31, (r2 .x11 (by decide)).trans ((r1 .x11 (by decide)).trans h11), bv_ult_nat (by omega : k < 2 ^ 64) (by omega : C < 2 ^ 64), decide_eq_true_eq]
      split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
    have mm : ∀ m, t3.getMem m = s.getMem m := fun m => ((m3 m).trans (m2 m)).trans (m1 m)
    split_ifs at h with hlt hle
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [if_pos hlt] at p3'
      exact ⟨t3, (s1.trans s2).trans s3, p3', r13.mono (by decide), (r13 _ (by decide)).trans h11, (r13 _ (by decide)).trans h29, mm⟩
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨k1, d1, st1⟩, h, hx⟩ := h
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      rw [if_neg hlt] at p3'
      obtain ⟨t4, s4, v4, p4, r4, m4⟩ := plain_block hc 22 3 rfl (by decide) cwSymI cwIndI rfl rfl t3 p3'
      replace r4 : RegsPreserved [.x11, .x29] t3 t4 := r4 _ rfl
      have e29 : t3.getReg .x29 + 1#64 = BitVec.ofNat 64 (d + 1) := by rw [r13 _ (by decide), h29]; exact bv_ofNat_add _ 1
      have f29 : t4.getReg .x29 = BitVec.ofNat 64 (d + 1) := (v4 _).trans e29
      have f11 : t4.getReg .x11 = BitVec.ofNat 64 (k - C) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 _ (by decide), h11, r3 _ (by decide), e31, bv_ofNat_sub (by omega) (by omega)]
      have p4' : t4.pc = p + BitVec.ofNat 64 (4 * 18) := by
        rw [p4]
        simp only [cwSymI.res, E.eval, BinOp.eval, CmpOp.eval, e29, (r13 .x7 (by decide)).trans h7, bv_ult_nat (by omega : lim < 2 ^ 64) (by omega : d + 1 < 2 ^ 64)]
        rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl]
        exact bv_reloc_off p _ _ _ (by decide)
      obtain ⟨t5, s5, p5, r5, e11, e29', m5⟩ := ih _ _ _ _ _ (by omega) h t4 p4' (fun i hi => (m4 _).trans ((mm _).trans (hro i hi)))
        (by rw [r4 _ (by decide), r13 _ (by decide), h7]) (by rw [r4 _ (by decide), r13 _ (by decide), h28]) f29 (by rw [r4 _ (by decide), r13 _ (by decide), h14]) f11
      exact ⟨t5, ((((s1.trans s2).trans s3).trans s4).trans s5).of_eq (by simp only [cwSymG.res, cwSymH.res, cwSymI.res]; omega) (by simp only [cwSymG.res, cwSymH.res, cwSymI.res]; omega),
        p5, (r13.trans r4 (by decide) (by decide)).trans r5 (fun _ h => h) (fun _ h => h), e11, e29', fun m => (m5 m).trans ((m4 m).trans (mm m))⟩

/-- Registers at the head of the outer loop. -/
structure CwSt (t : MachineState) (r n q i e k : Nat) : Prop where
  x5 : t.getReg .x5 = BitVec.ofNat 64 (RODATA_LO + (712 + 8 * r))
  x11 : t.getReg .x11 = BitVec.ofNat 64 k
  x12 : t.getReg .x12 = BitVec.ofNat 64 0x1240
  x13 : t.getReg .x13 = BitVec.ofNat 64 n
  x14 : t.getReg .x14 = BitVec.ofNat 64 e
  x15 : t.getReg .x15 = BitVec.ofNat 64 q
  x16 : t.getReg .x16 = BitVec.ofNat 64 (RODATA_LO + 832)
  x17 : t.getReg .x17 = BitVec.ofNat 64 i

def cwClob : List Reg := [.x6, .x7, .x11, .x14, .x17, .x28, .x29, .x30, .x31]

/-- One turn of the outer loop. -/
theorem cw_turn {image : Image} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (r n q i e k k' d st f : Nat) (hr : r < 15) (hn : n < 256) (hq : q < 256) (hi : i < 4) (he : e < 256)
    (hk : k < 256) (hin : cwIn (q + i) e (min (rob (712 + 8 * r + i)) e) f k 0 = some (k', d, st)) (hd : d ≤ e) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 10))
    (hro : RodataAt s) (hS : CwSt s r n q i e k) :
    ∃ t N, N ≤ st + 14 ∧ Steps image s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i + 1 < n then 10 else 31) ∧ RegsPreserved cwClob s t ∧ CwSt t r n q (i + 1) (e - d) k' ∧
      t.getMem (BitVec.ofNat 64 (0x1240 + 8 * i)) = BitVec.ofNat 64 d ∧ ∀ m, m ≠ BitVec.ofNat 64 (0x1240 + 8 * i) → t.getMem m = s.getMem m := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 10 1 rfl (by decide) cwSymC cwIndC rfl rfl s hpc
  replace r1 : RegsPreserved [.x6] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 11) := p1.trans (bv_reloc_off p _ _ _ (by simp [cwSymC.res, E.eval]))
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (RODATA_LO + (712 + 8 * r + i)) := by
    rw [v1]; simp only [cwSymC.res, RegFile.get, E.eval, BinOp.eval, hS.x5, hS.x17]
    rw [bv_ofNat_add, Nat.add_assoc]
  obtain ⟨t2, s2, p2, r2, e7, m2⟩ := lbu_ro hc 11 rfl (rd := .x7) (rs := .x6) (off := 0#12) rfl (by decide) t1 p1 (fun i hi => (m1 _).trans (hro i hi)) (by omega) ((BitVec.add_zero _).trans e6)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 12 1 rfl (by decide) cwSymD cwIndD rfl rfl t2 p2
  replace r3 : RegsPreserved [] t2 t3 := r3 _ rfl
  have hC := rob_lt (712 + 8 * r + i)
  generalize rob (712 + 8 * r + i) = C at *
  have r13 : RegsPreserved [.x6, .x7] s t3 := (r1.trans r2 (c := [.x6, .x7]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  have mm : ∀ m, t3.getMem m = s.getMem m := fun m => ((m3 m).trans (m2 m)).trans (m1 m)
  have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if C < e then 14 else 13) := by
    rw [p3]
    simp only [cwSymD.res, E.eval, CmpOp.eval, e7, (r2 .x14 (by decide)).trans ((r1 .x14 (by decide)).trans hS.x14), bv_ult_nat (by omega : C < 2 ^ 64) (by omega : e < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  -- the cap of this digit
  obtain ⟨t4, n4, hn4, s4, p4, r4, e7', m4⟩ : ∃ t4 n4, n4 ≤ 1 ∧ Steps image t3 n4 n4 t4 ∧ t4.pc = p + BitVec.ofNat 64 (4 * 14) ∧ RegsPreserved [.x7] t3 t4 ∧
      t4.getReg .x7 = BitVec.ofNat 64 (min C e) ∧ ∀ m, t4.getMem m = t3.getMem m := by
    by_cases h : C < e
    · rw [if_pos h] at p3'
      exact ⟨t3, 0, by omega, Steps.refl _, p3', fun _ _ => rfl, by rw [min_eq_left h.le, r3 _ (by decide), e7], fun _ => rfl⟩
    · rw [if_neg h] at p3'
      obtain ⟨t4, s4, v4, p4, r4, m4⟩ := plain_block hc 13 1 rfl (by decide) cwSymE cwIndE rfl rfl t3 p3'
      exact ⟨t4, 1, le_rfl, s4, p4.trans (bv_reloc_off p _ _ _ (by simp [cwSymE.res, E.eval])), r4 _ rfl,
        by rw [v4, min_eq_right (by omega), ← hS.x14, ← r13 .x14 (by decide)]; rfl, m4⟩
  have r14 : RegsPreserved [.x6, .x7] s t4 := r13.trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := plain_block hc 14 4 rfl (by decide) cwSymF cwIndF rfl rfl t4 p4
  replace r5 : RegsPreserved [.x28, .x29] t4 t5 := r5 _ rfl
  replace p5 : t5.pc = p + BitVec.ofNat 64 (4 * 18) := p5.trans (bv_reloc_off p _ _ _ (by simp [cwSymF.res, E.eval]))
  have r15 : RegsPreserved [.x6, .x7, .x28, .x29] s t5 := r14.trans r5 (by decide) (by decide)
  have e28 : t5.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * (q + i))) := by
    rw [v5]; simp only [cwSymF.res, RegFile.get, E.eval, BinOp.eval]
    rw [r14 _ (by decide), r14 _ (by decide), r14 _ (by decide), hS.x15, hS.x16, hS.x17, bv_ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl,
      bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]
    congr 1; omega
  obtain ⟨t6, s6, p6, r6, f11, f29, m6⟩ := cw_in hc (q + i) e _ he (by omega) f k 0 k' d st hk hin t5 p5 (fun i hi => (m5 _).trans ((m4 _).trans ((mm _).trans (hro i hi))))
    ((r5 _ (by decide)).trans e7') e28 (v5 _) ((r15 _ (by decide)).trans hS.x14) ((r15 _ (by decide)).trans hS.x11)
  have r16 : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x30, .x31] s t6 := r15.trans r6 (by decide) (by decide)
  have eA : t6.getReg .x12 + t6.getReg .x17 <<< 3 = BitVec.ofNat 64 (0x1240 + 8 * i) := by
    rw [r16 _ (by decide), r16 _ (by decide), hS.x12, hS.x17, bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  have s7 := symRun_reloc cwSymJ cwIndJ (CodeAt.sub hc 25 6 (by decide)) t6 p6 (by
    simp only [Result.obligs, cwSymJ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, eA]
    simp only [BitVec.add_zero]
    lane_acc)
  have m7 : ∀ m, (cwSymJ.res.st.toState t6 (cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 25) - 0x1000#64))).getMem m =
      if m = BitVec.ofNat 64 (0x1240 + 8 * i) then BitVec.ofNat 64 d else t6.getMem m := fun m => by
    rw [← eA, ← f29, SymState.toState_getMem]
    simp only [cwSymJ.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  have r7 : RegsPreserved [.x14, .x17, .x30] t6 (cwSymJ.res.st.toState t6 (cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 25) - 0x1000#64))) := SymState.regsPreserved rfl t6 _
  have e17 : t6.getReg .x17 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [r16 _ (by decide), hS.x17]; exact bv_ofNat_add _ 1
  have r17 : RegsPreserved cwClob s (cwSymJ.res.st.toState t6 (cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 25) - 0x1000#64))) := r16.trans r7 (by decide) (by decide)
  refine ⟨_, _, ?_, ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7), ?_, r17,
    ⟨(r17 _ (by decide)).trans hS.x5, (r7 _ (by decide)).trans f11, (r17 _ (by decide)).trans hS.x12, (r17 _ (by decide)).trans hS.x13, ?_,
      (r17 _ (by decide)).trans hS.x15, (r17 _ (by decide)).trans hS.x16, ?_⟩, ?_, fun m hm => ?_⟩
  · simp only [cwSymC.res, cwSymD.res, cwSymF.res, cwSymJ.res]; omega
  · simp only [SymState.toState_pc, cwSymJ.res, E.eval, BinOp.eval, CmpOp.eval, e17, (r16 .x13 (by decide)).trans hS.x13, bv_ult_nat (by omega : i + 1 < 2 ^ 64) (by omega : n < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  · simp only [SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval]
    rw [r16 _ (by decide), hS.x14, f29, bv_ofNat_sub hd (by omega)]
  · rw [SymState.toState_getReg]; exact e17
  · rw [m7, if_pos rfl]
  · rw [m7, if_neg hm, m6, m5, m4, mm]

/-- The outer loop. -/
theorem cw_out {image : Image} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (r n q : Nat) (hr : r < 15) (hn : n < 256) (hq : q < 256) :
    ∀ f i e k ds st, cwOut r n q f i e k = some (ds, st) → i < n → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 10) → RodataAt s → CwSt s r n q i e k →
      ∃ t N, N ≤ st ∧ Steps image s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * 31) ∧ RegsPreserved cwClob s t ∧ n ≤ 4 ∧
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
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn hc r n q i e k k' d st1 _ hr hn hq hg.1 hg.2.1 hg.2.2 h1 hd s hpc hro hS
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
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn hc r n q i e k k' d st1 _ hr hn hq hg.1 hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_neg hn1] at p1
        refine ⟨t, N, hN, s1, p1, r1, by omega, fun j h1 h2 => ?_, fun m hm => m1 m ?_⟩
        · obtain rfl : j = i := by omega
          rw [w1, Nat.sub_self]; rfl
        · rintro rfl
          have h0 := hm _ (List.mem_singleton_self _)
          rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega

theorem cwRun_spec (r k : Nat) (hr : r < 15) (hk : k < CodeW.plainN r) : rob (712 + 8 * r + 4) = (S2795.caps r).length ∧ ∃ st ≤ 280, cwRun r k = some (CodeW.plainDigitsOf r k, st) := by
  have h := cwCheck_all r hr
  rw [cwCheck, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have h2 := congrArg (fun l => l[k]?) h.2
  have hl : k < (CodeW.plainWords r).length := by rw [CodeW.plainWords_length r hr]; exact hk
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, List.getElem?_eq_getElem hl, Option.some.injEq] at h2
  have e : CodeW.plainDigitsOf r k = (CodeW.plainWords r)[k] := by rw [CodeW.plainDigitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  rw [e]
  revert h2
  rcases cwRun r k with _ | ⟨ds, st⟩
  · simp
  · simp only
    split_ifs with h4
    · intro h5; exact ⟨st, h4, by rw [Option.some.inj h5]⟩
    · simp

theorem unrankCw_run {image : Image} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (s : MachineState) (hpc : s.pc = p) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ Steps image s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (CodeW.plainDigitsOf r k) := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  obtain ⟨hn, st, hst, hrun⟩ := cwRun_spec r k hr hk
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 0 4 rfl (by decide) cwSymA cwIndA rfl rfl s (hpc.trans (BitVec.add_zero p).symm)
  replace r1 : RegsPreserved [.x5, .x6] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 4) := p1.trans (bv_reloc_off p _ _ _ (by simp [cwSymA.res, E.eval]))
  have e5 : t1.getReg .x5 = BitVec.ofNat 64 (RODATA_LO + (712 + 8 * r)) := by
    rw [v1]; simp only [cwSymA.res, RegFile.get, E.eval, BinOp.eval, ha0]
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shl_ofNat_eq _ 3 (by decide) (by omega)]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  obtain ⟨t2, s2, p2, r2, e13, m2⟩ := lbu_ro hc 4 rfl (rd := .x13) (rs := .x5) (off := 4#12) rfl (by decide) t1 p1 (fun i hi => (m1 _).trans (hro i hi)) (a := 712 + 8 * r + 4) (by omega)
    (by rw [e5]; exact bv_ofNat_add _ 4)
  have g2 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  obtain ⟨t3, s3, p3, r3, e14, m3⟩ := lbu_ro hc 5 rfl (rd := .x14) (rs := .x5) (off := 5#12) rfl (by decide) t2 p2 (fun i hi => (g2 _).trans (hro i hi)) (a := 712 + 8 * r + 5) (by omega)
    (by rw [r2 _ (by decide), e5]; exact bv_ofNat_add _ 5)
  have g3 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (g2 m)
  obtain ⟨t4, s4, p4, r4, e15, m4⟩ := lbu_ro hc 6 rfl (rd := .x15) (rs := .x5) (off := 6#12) rfl (by decide) t3 p3 (fun i hi => (g3 _).trans (hro i hi)) (a := 712 + 8 * r + 6) (by omega)
    (by rw [r3 _ (by decide), r2 _ (by decide), e5]; exact bv_ofNat_add _ 6)
  have g4 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (g3 m)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := plain_block hc 7 3 rfl (by decide) cwSymB cwIndB rfl rfl t4 p4
  replace r5 : RegsPreserved [.x16, .x17] t4 t5 := r5 _ rfl
  replace p5 : t5.pc = p + BitVec.ofNat 64 (4 * 10) := p5.trans (bv_reloc_off p _ _ _ (by simp [cwSymB.res, E.eval]))
  have r04 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t5 :=
    (((r1.trans r2 (c := [.x5, .x6, .x13, .x14, .x15, .x16, .x17]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5
      (fun _ h => h) (by decide)
  have hS : CwSt t5 r (rob (712 + 8 * r + 4)) (rob (712 + 8 * r + 6)) 0 (rob (712 + 8 * r + 5)) k :=
    ⟨by rw [r5 _ (by decide), r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e5], (r04 _ (by decide)).trans ha1, (r04 _ (by decide)).trans ha2,
      by rw [r5 _ (by decide), r4 _ (by decide), r3 _ (by decide), e13], by rw [r5 _ (by decide), r4 _ (by decide), e14], by rw [r5 _ (by decide), e15], v5 _, v5 _⟩
  have hpos : 0 < (S2795.caps r).length := by unfold S2795.caps; split_ifs <;> simp
  obtain ⟨t6, N, hN, s6, p6, r6, hn4, w6, m6⟩ := cw_out hc r _ _ hr (rob_lt _) (rob_lt _) 4 0 _ k _ st hrun (by omega) t5 p5 (fun i hi => (m5 _).trans ((g4 _).trans (hro i hi))) hS
  have s7 := Steps.of_ret hc 31 rfl t6 p6
  have r07 : RegsPreserved leafClob s t6 := r04.trans r6 (by decide) (by decide)
  refine ⟨_, _, _, ?_, ?_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7, ⟨?_, fun r hr => MachineState.getReg_setPC.trans (r07 r hr), fun m hm => ?_⟩, fun d hd => ?_⟩
  · simp only [cwSymA.res, cwSymB.res]; omega
  · simp only [cwSymA.res, cwSymB.res]; omega
  · change t6.getReg .x1 &&& ~~~1#64 = _
    rw [r07 _ (by decide)]
  · exact (m6 m hm).trans ((m5 m).trans (g4 m))
  · have h := w6 d (by omega) (by omega)
    rw [← bv_ofNat_add, Nat.sub_zero] at h
    exact h

end ShrincsGolfCandidate.S2769.Machine.Dig
