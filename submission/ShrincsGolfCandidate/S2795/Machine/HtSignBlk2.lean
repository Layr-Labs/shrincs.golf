import ShrincsGolfCandidate.S2795.Machine.HtSignBlk

/-! # Lane S3: the straight-line blocks of `ht_sign`, second part -/

namespace ShrincsGolfCandidate.S2795.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Store of the sibling leaf. -/
theorem b6_run {s : MachineState} {nd : Node} (hpc : s.pc = hsP 66) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = hsP 71 ∧ NodeAt t ADDR_AUTH0 nd ∧ RegsPreserved [.x5] s t ∧ MemEqOutside [(0x1360, 0x1378)] s t := by
  refine ⟨_, hs_steps 66 5 b6 (by decide) s hpc (by simp [Result.obligs, b6.res, Oblig.all]), by simp only [Result.toState_pc, b6.res, E.eval]; decide, ⟨?_, ?_, ?_⟩,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · exact hn.1
  · exact hn.2.1
  · exact hn.2.2
  · exact ((if_neg (ha 4976 (by decide) (by decide))).trans ((if_neg (ha 4968 (by decide) (by decide))).trans (if_neg (ha 4960 (by decide) (by decide)))))

theorem b6a_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 71) (hl : l < 4) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_divmod_128_64 ∧ t.getReg .x1 = hsP 73 ∧ t.getReg .x12 = BitVec.ofNat 64 (htCarryT l) ∧
      RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775968 := rfl
  have m3 := mv.T
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps 71 2 b6a (by decide) s hpc ?_, by simp only [Result.toState_pc, b6a.res, E.eval], rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b6a.res, h27]; exact accN0 (by omega) (by omega)
  · ev [b6a.res, h27, m3]

/-- Store of the quotient. -/
theorem b7_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 73) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = hsP 80 ∧ t.getReg .x8 = s.getReg .x12 ∧ t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l + 8)) = s.getReg .x11 ∧ RegsPreserved [.x5, .x6, .x8] s t ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16)] s t := by
  have e4 := shlN (a := l) (k := 4) (by decide) (by omega)
  have a0 : l * 2 ^ 4 + 4256 = 0x10a0 + 16 * l := by omega
  have a1 : l * 2 ^ 4 + 4264 = 0x10a0 + 16 * l + 8 := by omega
  refine ⟨_, hs_steps 73 7 b7 (by decide) s hpc ?_, by simp only [Result.toState_pc, b7.res, E.eval]; decide, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b7.res, h20, sh4, e4, a0, a1]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

/-- The two nodes that the layer signs, in the frame. -/
structure FM (s : MachineState) (F : Nat) (msg : Node × Node) : Prop where
  a0 : s.getMem (BitVec.ofNat 64 (F + 104)) = nodeLo0 msg.1
  a1 : s.getMem (BitVec.ofNat 64 (F + 112)) = nodeLo1 msg.1
  a2 : s.getMem (BitVec.ofNat 64 (F + 120)) = BitVec.ofNat 64 (nodeHiBit msg.1)
  b0 : s.getMem (BitVec.ofNat 64 (F + 128)) = nodeLo0 msg.2
  b1 : s.getMem (BitVec.ofNat 64 (F + 136)) = nodeLo1 msg.2
  b2 : s.getMem (BitVec.ofNat 64 (F + 144)) = BitVec.ofNat 64 (nodeHiBit msg.2)

theorem FM.frame {rs : List (Nat × Nat)} {s t : MachineState} {F : Nat} {msg : Node × Node} (h : FM s F msg) (hm : MemEqOutside rs s t) (hF : F + 160 < 2 ^ 64)
    (hr : ∀ rng ∈ rs, rng.2 ≤ F + 104 ∨ F + 152 ≤ rng.1) : FM t F msg := by
  have k : ∀ n : Nat, 104 ≤ n → n < 152 → t.getMem (BitVec.ofNat 64 (F + n)) = s.getMem (BitVec.ofNat 64 (F + n)) := fun n h1 h2 => fr hm (by omega) fun r hrm => by have := hr r hrm; omega
  exact ⟨(k _ (by decide) (by decide)).trans h.a0, (k _ (by decide) (by decide)).trans h.a1, (k _ (by decide) (by decide)).trans h.a2,
    (k _ (by decide) (by decide)).trans h.b0, (k _ (by decide) (by decide)).trans h.b1, (k _ (by decide) (by decide)).trans h.b2⟩

/-- Fixed part of the hash input. -/
theorem b7a_run {s : MachineState} {l tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 80) (hl : l < 4) (hlf : lf < 1024) (hF8 : F % 8 = 0) (hF : F + 192 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg) :
    ∃ t, Steps signImage s 23 23 t ∧ t.pc = hsP 103 ∧ t.getReg .x9 = BitVec.ofNat 64 (wHdr l lf msg.1 msg.2) ∧ t.getReg .x18 = 0#64 ∧ TailAt t tree msg.1 msg.2 ∧
      RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x18, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  refine ⟨_, hs_steps 80 23 b7a (by decide) s hpc ?_, by simp only [Result.toState_pc, b7a.res, E.eval]; decide, ?_, rfl, ?_,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · ev [b7a.res, h2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · ev [b7a.res, h2, h20, h22, hm.a2, hm.b2]
    have ha := hib_lt msg.1; have hb := hib_lt msg.2
    change (BitVec.ofNat 64 l <<< 8 ||| BitVec.ofNat 64 4) ||| BitVec.ofNat 64 lf <<< 12 ||| BitVec.ofNat 64 (nodeHiBit msg.1) <<< 48 ||| BitVec.ofNat 64 (nodeHiBit msg.2) <<< 49 = _
    rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 8) (BitVec.ofNat 64 4)]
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

theorem b7b_run {s : MachineState} {l F : Nat} (hpc : s.pc = hsP 103) (hl : l < 4) (hF8 : F % 8 = 0) (hF : F + 192 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 107 ∧ t.getReg .x19 = BitVec.ofNat 64 (htMaxCtr l) ∧ t.getReg .x26 = 13#64 ∧
      t.getMem (BitVec.ofNat 64 (F + 152)) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) ∧ RegsPreserved [.x5, .x19, .x26] s t ∧ MemEqOutside [(F + 152, F + 160)] s t := by
  have hR : RODATA_LO = 16775968 := rfl
  have m3 := mv.cap; have m4 := mv.lim
  simp only [bv_ofNat_add] at m3 m4
  refine ⟨_, hs_steps 103 4 b7b (by decide) s hpc ?_, by simp only [Result.toState_pc, b7b.res, E.eval]; decide, ?_, rfl, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b7b.res, h27, h2, m3, m4]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

/-! ### After the search -/

theorem b9_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 151) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = (if l = 3 then hsP 178 else hsP 158) ∧ t.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = s.getReg .x18 ∧
      RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070 + 8 * l, 0x1070 + 8 * l + 8)] s t := by
  have e4 := shlN (a := l) (k := 3) (by decide) (by omega)
  have a0 : l * 2 ^ 3 + 4208 = 0x1070 + 8 * l := by omega
  refine ⟨_, hs_steps 151 7 b9 (by decide) s hpc ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b9.res, h20, sh3, e4, a0, beq_iff_eq]
  · exact accN0 (by omega) (by omega)
  · by_cases h : l = 3
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (ofNat_ne (by omega) (by decide) h)]
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem b10_run {s : MachineState} {lf : Nat} (hpc : s.pc = hsP 158) (hlf : lf < 1024) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = SG_PC_ht_tree ∧ t.getReg .x1 = hsP 165 ∧ t.getReg .x10 = s.getReg .x20 ∧ t.getReg .x11 = s.getReg .x21 ∧ t.getReg .x12 = s.getReg .x25 ∧
      t.getReg .x13 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x14 = BitVec.ofNat 64 lf ∧ t.getReg .x15 = s.getReg .x27 ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 158 7 b10 (by decide) s hpc (by simp [Result.obligs, b10.res, Oblig.all]), by simp only [Result.toState_pc, b10.res, E.eval], rfl, rfl, rfl, rfl,
    by ev [b10.res, h22]; exact xor1N (by omega), rfl |>.trans h22, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem hs_steps' (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho

/-- The children of the root become the next message. -/
theorem b11_run {s : MachineState} {F : Nat} {x y : Node} (hpc : s.pc = hsP 165) (hF8 : F % 8 = 0) (hlo : 0x200000 ≤ F) (hF : F + 192 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h25 : s.getReg .x25 = 0x100000#64) (hx : NodeAt s (BitVec.ofNat 64 0x100040) x) (hy : NodeAt s (BitVec.ofNat 64 0x100060) y) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = hsP 182 ∧ FM t F (x, y) ∧ RegsPreserved [.x5] s t ∧ MemEqOutside [(F + 104, F + 152)] s t := by
  obtain ⟨x0, x1, x2⟩ := hx
  obtain ⟨y0, y1, y2⟩ := hy
  simp only [bv_ofNat_add, Nat.reduceAdd] at x0 x1 x2 y0 y1 y2
  have h25' : s.getReg .x25 = BitVec.ofNat 64 1048576 := h25
  have q : ∀ i j : Nat, i < 2 ^ 21 → j < 200 → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj => ofNat_ne (by omega) (by omega) (by omega)
  have q2 : ∀ i j : Nat, i < 200 → j < 200 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps' 165 13 b11 (by decide) s hpc ?_, by simp only [Result.toState_pc, b11.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  · ev [b11.res, h2, h25', Nat.reduceAdd]
    refine ⟨accN0 (by omega) (by omega), ?_⟩
    repeat' first | exact q _ _ (by decide) (by decide) | exact accN0 (by omega) (by omega) | refine ⟨?_, ?_⟩
  · constructor <;> ev [b11.res, h2, h25', Nat.reduceAdd, x0, x1, x2, y0, y1, y2]
    all_goals simp [q2]
  · ev [b11.res, h2]
    rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)),
      if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem b13_run {s : MachineState} (hpc : s.pc = hsP 179) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) 3) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_ht_open3 ∧ t.getReg .x1 = hsP 182 ∧ t.getReg .x10 = s.getReg .x22 ∧ t.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3)) ∧
      RegsPreserved [.x1, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775968 := rfl
  have m3 := mv.chn
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps 179 3 b13 (by decide) s hpc ?_, by simp only [Result.toState_pc, b13.res, E.eval], rfl, rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b13.res, h27]; exact accN0 (by omega) (by omega)
  · ev [b13.res, h27, m3]

end ShrincsGolfCandidate.S2795.Machine.HtS
