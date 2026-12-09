import ShrincsGolfCandidate.Match.Machine.TreeLeafField

/-! # Lane F, part 1: calls of `mulmod`, and `poly_at` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- Not `rfl` lemmas on purpose: with those, `simp` leaves casts that the kernel checks very slowly for large numbers. -/
theorem wadd (a b : Word) : (a + b).toNat = (a.toNat + b.toNat) % 18446744073709551616 := by rw [BitVec.toNat_add]
theorem wof (k : Nat) : (BitVec.ofNat 64 k).toNat = k % 18446744073709551616 := by rw [BitVec.toNat_ofNat]

/-- Two addresses differ; an 8-byte access is valid. -/
macro "lane_ne" : tactic => `(tactic| (intro h; replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega))
macro "lane_acc" : tactic => `(tactic| (apply accessValid_of_nat <;> simp only [wadd, wof] <;> omega))

/-- A word that a block stored relative to register `r`. -/
theorem read_reg (st : SymState) (s : MachineState) (pc : Word) (r : Reg) (off : Word) {v : E} (h : readMem {} ⟨some (.reg r), off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem (s.getReg r + off) = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)

/-- `jal ra, mulmod`: 51 instructions, 75 cycles. -/
theorem mmCall {image : Image} {b : Word} (hc : CodeAt image b mulmodC) {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) (htgt : s.pc + signExtend21 off = b)
    (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, Steps image s 51 75 t ∧ t.pc = s.pc + 4#64 ∧ RegsPreserved (.x1 :: mulmodClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧ t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  have s1 := Steps.of_jal_ra hf
  have hr : ∀ r, r ≠ .x1 → ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getReg r = s.getReg r :=
    fun r h => jal_getReg_ne s _ _ h
  have h1 := jal_getReg_x1 s (s.pc + 4#64) (s.pc + signExtend21 off)
  have hm := jal_getMem s (s.pc + 4#64) (s.pc + signExtend21 off)
  have hp : ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).pc = b := htgt
  generalize (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) = u at *
  obtain ⟨t, st, ⟨rp, rr, rm⟩, v1, v2⟩ := mulmod_spec hc u hp acc x c hacc hx hcP hcx
    ⟨(hr _ (by decide)).trans ha.1, (hr _ (by decide)).trans ha.2.1, (hr _ (by decide)).trans ha.2.2⟩ ((hr _ (by decide)).trans h13)
    ⟨(hr _ (by decide)).trans hcr.1, (hr _ (by decide)).trans hcr.2.1, (hr _ (by decide)).trans hcr.2.2⟩
  refine ⟨t, (s1.trans st).of_eq rfl rfl, by rw [rp, h1, hal], fun r h => ?_, fun m => (rm m (by simp)).trans (hm m), v1, v2⟩
  simp only [List.mem_cons, not_or] at h
  exact (rr r h.2).trans (hr r h.1)

/-- The three words of a field element. -/
theorem node_nat {x : Nat} (hx : x < P_F) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 x ∧ nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128 := by
  have hP : P_F < 2 ^ 129 := by norm_num [P_F]
  have e : (BitVec.ofNat 129 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo0, BitVec.extractLsb'_toNat, e]; simp
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo1, BitVec.extractLsb'_toNat, e, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  · rw [nodeHiBit, BitVec.getLsbD, e, Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]
    have : x / 2 ^ 128 < 2 := by omega
    split_ifs <;> omega

/-- A number in a 32-byte slot, read as three words. -/
theorem nodeAt_nat {s : MachineState} {a : Word} {x : Nat} (hx : x < P_F) : NodeAt s a (BitVec.ofNat 129 x) ↔
    s.getMem a = BitVec.ofNat 64 x ∧ s.getMem (a + 8#64) = BitVec.ofNat 64 (x / 2 ^ 64) ∧ s.getMem (a + 16#64) = BitVec.ofNat 64 (x / 2 ^ 128) := by
  obtain ⟨h0, h1, h2⟩ := node_nat hx
  rw [NodeAt, h0, h1, h2]

theorem nodeRegs_nat {s : MachineState} {a b c : Reg} {x : Nat} (hx : x < P_F) (h : NatRegs s a b c x) : NodeRegs s a b c (BitVec.ofNat 129 x) := by
  obtain ⟨h0, h1, h2⟩ := node_nat hx
  rw [NodeRegs, h0, h1, h2]; exact h

/-- A sum that does not wrap. -/
theorem add_nat {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ret_align {b : Word} (hb : b.toNat % 4 = 0) (k : Nat) : (b + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = b + BitVec.ofNat 64 (4 * k) := by
  apply bv_and_not_one_of_even
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### `poly_at` -/

private def paA : List (BitVec 32) := (CODE_poly_at.drop 2).take 6
private def paB : List (BitVec 32) := (CODE_poly_at.drop 8).take 3
private def paC : List (BitVec 32) := (CODE_poly_at.drop 12).take 2
shrincs_block paSymA := symRun {} paA 0x1000#64 30
shrincs_block paSymB := symRun {} paB 0x1000#64 30
shrincs_block paSymC := symRun {} paC 0x1000#64 30
private theorem paIndA : allPcIndep paA = true := rfl
private theorem paIndB : allPcIndep paB = true := rfl
private theorem paIndC : allPcIndep paC = true := rfl

theorem getD_mem {cs : List Nat} {i : Nat} (hi : i < cs.length) : cs.getD i 0 ∈ cs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

theorem polyAt_drop (x : Nat) (cs : List Nat) (i : Nat) (hi : i < cs.length) :
    polyAt x (cs.drop i) = (polyAt x (cs.drop (i + 1)) * x + cs.getD i 0) % P_F := by
  rw [List.drop_eq_getElem_cons hi, polyAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Nat.add_comm, Nat.mul_comm]

/-- One turn of the loop. -/
theorem pa_step {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_poly_at) (hp : p = b + FIELD_poly_at)
    (x acc c i : Nat) (a : Word) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 296 ≤ MEMORY_BYTES)
    (hi : i < 9) (hacc : acc < P_F) (hcP : c < P_F) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 8))
    (h8 : s.getReg .x8 = a + BitVec.ofNat 64 (32 * i)) (h9 : s.getReg .x9 = a) (h13 : s.getReg .x13 = BitVec.ofNat 64 x)
    (hA : NatRegs s .x10 .x11 .x12 acc) (hn : NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 c)) :
    ∃ t, Steps image s 56 80 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i = 0 then 14 else 8) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ (∀ j, i = j + 1 → t.getReg .x8 = a + BitVec.ofNat 64 (32 * j)) ∧ t.getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hA8 : (a + BitVec.ofNat 64 (32 * i)).toNat = a.toNat + 32 * i := add_nat (by omega)
  rw [nodeAt_nat hcP] at hn
  have s1 := symRun_reloc paSymB paIndB (CodeAt.sub hc 8 3 (by decide)) s hpc (by
    simp only [Result.obligs, paSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h8]
    refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of_nat <;> simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat] <;> omega)
  have r1 : RegsPreserved [.x14, .x15, .x16] s (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := paSymB.res.st) rfl s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
  have v1 : NatRegs (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64))) .x14 .x15 .x16 c := by
    simp only [NatRegs, SymState.toState_getReg, paSymB.res, RegFile.get, E.eval, BinOp.eval, h8, hn.1, hn.2.1, hn.2.2, and_self]
  have p1 : (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * 11) :=
    bv_reloc_off p _ _ _ (by simp [paSymB.res, E.eval])
  generalize paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64)) = t1 at *
  have hf := (CodeAt.fetch_at hc 11 _ rfl t1 p1).trans (show _ = some (.base (.JAL .x1 _)) from rfl)
  obtain ⟨t2, s2, p2, r2, m2, v2, -⟩ := mmCall hm hf (by rw [p1, hp, BitVec.add_assoc, BitVec.add_assoc]; exact (BitVec.add_zero b))
    (by rw [p1, BitVec.add_assoc]; exact ret_align hc.2.1 12) acc x c hacc hx.le hcP (fun h => absurd h (by omega))
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13) v1
  rw [p1, BitVec.add_assoc] at p2
  have s3 := symRun_reloc paSymC paIndC (CodeAt.sub hc 12 2 (by decide)) t2 p2 (by simp [Result.obligs, paSymC.res, Oblig.all])
  have r12 : RegsPreserved callerClob s t2 := r1.trans r2 (by decide) (by decide)
  have e8 := (r12 .x8 (by decide)).trans h8
  have e9 := (r12 .x9 (by decide)).trans h9
  have eg : (a + BitVec.ofNat 64 (32 * i) + 18446744073709551584#64).toNat = a.toNat + 32 * i - 32 := by
    rw [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, paSymC.res, E.eval, BinOp.eval, CmpOp.eval, e8, e9, bv_uge_eq, eg, decide_eq_true_eq]
    by_cases h0 : i = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact r12.trans (SymState.regsPreserved (clob := [.x8]) rfl t2 _) (by decide) (by decide)
  · intro m
    rw [SymState.memEq_of_nil (st := paSymC.res.st) rfl t2 _ m, m2, m1]
  · rintro j rfl
    simp only [SymState.toState_getReg, paSymC.res, RegFile.get, E.eval, BinOp.eval, e8]
    apply BitVec.eq_of_toNat_eq
    rw [eg, add_nat (by omega)]; omega
  · exact ((r2 .x13 (by decide)).trans (r1 .x13 (by decide))).trans h13
  · exact v2

/-- The loop, entered with the coefficients above `i` done. -/
theorem pa_loop {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_poly_at) (hp : p = b + FIELD_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 296 ≤ MEMORY_BYTES)
    (hlen : cs.length ≤ 9) (hlt : ∀ y ∈ cs, y < P_F) :
    ∀ i < cs.length, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 8) → s.getReg .x8 = a + BitVec.ofNat 64 (32 * i) → s.getReg .x9 = a →
      s.getReg .x13 = BitVec.ofNat 64 x → NatRegs s .x10 .x11 .x12 (polyAt x (cs.drop (i + 1))) →
      (∀ j < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0))) →
      ∃ t, Steps image s (56 * (i + 1)) (80 * (i + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 14) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
        (∀ m, t.getMem m = s.getMem m) ∧ NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  intro i
  induction i with
  | zero =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, -, -, vt⟩ := pa_step hm hc hp x _ _ 0 a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs 0 hi] at vt
    exact ⟨t, st, pt, rt, mt, vt⟩
  | succ i ih =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, e8, e13, vt⟩ := pa_step hm hc hp x _ _ (i + 1) a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs (i + 1) hi] at vt
    obtain ⟨u, su, pu, ru, mu, vu⟩ := ih (by omega) t pt (e8 i rfl) ((rt .x9 (by decide)).trans h9) e13 vt
      (fun j hj => by have h := hmem j hj; simpa only [NodeAt, mt] using h)
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun m => (mu m).trans (mt m), vu⟩

/-- `poly_at` with its final state. -/
theorem polyAt_run {image : Image} {b p sv rs : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_poly_at) (hp : p = b + FIELD_poly_at)
    (hsv : CodeAt image sv CODE_save) (hrs : CodeAt image rs CODE_restore)
    (hsv_eq : sv = b - 0x5d8#64) (hrs_eq : rs = b + 0x210#64)
    (s : MachineState) (hpc : s.pc = p)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32) (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 523 ∧ cyc ≤ 739 ∧ Steps image s k cyc t ∧ NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32] := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hA : a.toNat % 8 = 0 ∧ 32 ≤ a.toNat ∧ a.toNat + 296 < 0x200000 ∧ a.toNat + 296 ≤ MEMORY_BYTES := by rcases ha with rfl | rfl | rfl <;> decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have hpos := hcs.pos
  have hlen := hcs.len
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 32 := ⟨(s.getReg .x2).toNat - 32, by omega⟩
  have hF8 : F % 8 = 0 := by omega
  have hFhi : F + 24 ≤ MEMORY_BYTES := by omega
  have hsp_eq : s.getReg .x2 = BitVec.ofNat 64 (F + 32) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub : s.getReg .x2 + signExtend12 0xfe0#12 = BitVec.ofNat 64 F :=
    SgSave.sp_sub 32 0xfe0#12 hsp_eq (by decide) (by decide) (by omega)
  have htgt_pro : p + BitVec.ofNat 64 (4 * 1) + signExtend21 0x1ff880#21 = sv + BitVec.ofNat 64 (4 * 10) := by
    rw [hp, hsv_eq, BitVec.sub_eq_add_neg]; simp only [BitVec.add_assoc]; congr 1; try decide
  obtain ⟨t0, s0, p0, sp0, r0, sl0, m0⟩ := SgSave.pro_spec_at hsv hc 10 (by decide) 0xfe0#12 0x1ff880#21
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ htgt_pro s hpc F hsub hF8 hFhi
  have hf_sub : ∀ k < 296, t0.getMem (a + BitVec.ofNat 64 k) = s.getMem (a + BitVec.ofNat 64 k) := fun k hk =>
    m0 _ fun i hi1 hi2 heq => by
      have haa : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := add_nat (by omega)
      have := congrArg BitVec.toNat heq
      rw [haa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
  have r0_10 : t0.getReg .x10 = BitVec.ofNat 64 x := (r0 .x10 (by decide) (by decide)).trans ha0
  have r0_11 : t0.getReg .x11 = a := (r0 .x11 (by decide) (by decide)).trans ha1
  have s1 := symRun_reloc paSymA paIndA (CodeAt.sub hc 2 6 (by decide)) t0 p0 (by
    simp only [Result.obligs, paSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r0_11]
    exact by lane_acc)
  generalize hq1 : paSymA.res.pc.eval t0 + (p + BitVec.ofNat 64 (4 * 2) - 0x1000#64) = q1 at *
  have v1 : (paSymA.res.st.toState t0 q1).getReg .x8 = s.getMem (a + 288#64) ∧
      (paSymA.res.st.toState t0 q1).getReg .x9 = a ∧
      (paSymA.res.st.toState t0 q1).getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs (paSymA.res.st.toState t0 q1) .x10 .x11 .x12 0 ∧
      (paSymA.res.st.toState t0 q1).getReg .x2 = BitVec.ofNat 64 F := by
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, BinOp.eval, r0_11]
      rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl]
      exact hf_sub 288 (by decide)
    · simp only [SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, BinOp.eval, r0_11]
    · simp only [SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, BinOp.eval, r0_10]
    · simp only [SymState.toState_getReg, paSymA.res, RegFile.get, E.eval]
    · simp only [SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, Nat.zero_div]
    · simp only [SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, Nat.zero_div]
    · simp only [SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, sp0]
  have r1 : RegsPreserved [.x8, .x9, .x10, .x11, .x12, .x13] t0 (paSymA.res.st.toState t0 q1) := SymState.regsPreserved rfl t0 _
  have m1 := SymState.memEq_of_nil (st := paSymA.res.st) rfl t0 q1
  have p1 : (paSymA.res.st.toState t0 q1).pc = p + BitVec.ofNat 64 (4 * 8) :=
    hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [paSymA.res, E.eval]))
  generalize paSymA.res.st.toState t0 q1 = t1 at *
  have hk : ∀ k < 296, t1.getMem (a + BitVec.ofNat 64 k) = s.getMem (a + BitVec.ofNat 64 k) := fun k hk => by
    rw [m1, hf_sub k hk]
  have hN : ∀ j < cs.length, NodeAt t1 (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0)) := fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hcs.mem j hj
    rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [hk _ (by omega), h0]
    · rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h1]
    · rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h2]
  obtain ⟨t2, s2, p2, r2, m2, v2⟩ := pa_loop hm hc hp x a cs hx hA.1 hA.2.1 hA.2.2.2 hlen hcs.lt (cs.length - 1) (by omega) t1 p1 (v1.1.trans hcs.last) v1.2.1 v1.2.2.1
    (by rw [List.drop_eq_nil_of_le (by omega)]; exact v1.2.2.2.1) hN
  have e2 := (r2 .x2 (by decide)).trans v1.2.2.2.2
  have hnew : t2.getReg .x2 + signExtend12 0x20#12 = BitVec.ofNat 64 (F + 32) := by
    rw [e2, show signExtend12 0x20#12 = 32#64 from rfl, bv_ofNat_add]
  have htgt_epi : (p + BitVec.ofNat 64 (4 * 14)) + BitVec.ofNat 64 (4 * 1) + signExtend21 0x30#21 = rs + BitVec.ofNat 64 (4 * 10) := by
    rw [hp, hrs_eq]; simp only [BitVec.add_assoc]; congr 1; try decide
  obtain ⟨t3, s3, p3, sp3, r3, sl3, m3⟩ := SgSave.epi_spec_at hrs (CodeAt.sub hc 14 2 (by decide)) 10 (by decide) 0x20#12 0x30#21
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ htgt_epi t2 p2 F (F + 32) e2 hnew hF8 (by omega)
  have m_slot : ∀ i, 10 ≤ i → i < 13 → t2.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i) := fun i hi1 hi2 => by
    rw [m2, m1]; exact sl0 i hi1 hi2
  have m_F : t2.getMem (BitVec.ofNat 64 F) = s.getReg .x1 := by
    have h12 := m_slot 12 (by decide) (by decide)
    rwa [show SgSave.saveReg 12 = .x1 from rfl] at h12
  have g_x1 : t3.getReg .x1 = s.getReg .x1 := (sl3 12 (by decide) (by decide)).trans m_F
  have g_x8 : t3.getReg .x8 = s.getReg .x8 := (sl3 11 (by decide) (by decide)).trans (m_slot 11 (by decide) (by decide))
  have g_x9 : t3.getReg .x9 = s.getReg .x9 := (sl3 10 (by decide) (by decide)).trans (m_slot 10 (by decide) (by decide))
  have hpaS : paSymA.res.steps ≤ 6 := by decide
  have hpaC : paSymA.res.cycles ≤ 6 := by decide
  refine ⟨t3, _, _, ?_, ?_, (((s0.trans s1).trans s2).trans s3).of_eq rfl rfl, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · refine nodeRegs_nat (polyAt_lt x cs) ?_
    refine ⟨?_, ?_, ?_⟩
    · rw [r3 .x10 (by decide) (by decide) (fun i _ hi => by interval_cases i <;> decide)]; exact v2.1
    · rw [r3 .x11 (by decide) (by decide) (fun i _ hi => by interval_cases i <;> decide)]; exact v2.2.1
    · rw [r3 .x12 (by decide) (by decide) (fun i _ hi => by interval_cases i <;> decide)]; exact v2.2.2
  · rw [p3, m_F]
  · intro r hr
    by_cases h : r ∈ [Reg.x1, .x2, .x8, .x9]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      exacts [g_x1, sp3.trans hsp_eq.symm, g_x8, g_x9]
    · have hr5 : r ≠ .x5 := by intro e; subst e; exact hr (by decide)
      have hr29 : r ≠ .x29 := by intro e; subst e; exact hr (by decide)
      have hr2 : r ≠ .x2 := fun e => h (by simp [e])
      have hrsav : ∀ i, 10 ≤ i → i < 13 → r ≠ SgSave.saveReg i := fun i hi1 hi2 e => by
        interval_cases i <;> (subst e; revert h; decide)
      rw [r3 r hr2 hr5 hrsav, r2 r (fun e => by rcases List.mem_cons.1 e with rfl | h' <;> [exact h (by simp); exact hr h']), r1 r (by revert hr h; cases r <;> decide), r0 r hr2 hr29]
  · intro m hm
    have hm' : ∀ i, 10 ≤ i → i < 13 → m ≠ BitVec.ofNat 64 (F + (96 - 8 * i)) := fun i hi1 hi2 => by
      have := hm (stk s 32) (by simp)
      simp only [stk, hF] at this
      intro heq
      have hto := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
      omega
    rw [m3 m, m2 m, m1, m0 m hm']
