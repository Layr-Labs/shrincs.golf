import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.Machine.TreeLeafField

/-! # Lane F, part 1: calls of `mulmod`, and `poly_at` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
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

/-- `jal ra, mulmod`: 51 instructions, 75 cycles (VM-safe). -/
theorem mmCall_safe {image : Image} {b : Word} (hc : CodeAt image b mulmodC) {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) (htgt : s.pc + signExtend21 off = b)
    (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, SafeSteps image s 51 75 t ∧ t.pc = s.pc + 4#64 ∧ RegsPreserved (.x1 :: mulmodClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧ t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  have s1 := SafeSteps.of_jal_ra hf
  have hr : ∀ r, r ≠ .x1 → ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getReg r = s.getReg r :=
    fun r h => jal_getReg_ne s _ _ h
  have h1 := jal_getReg_x1 s (s.pc + 4#64) (s.pc + signExtend21 off)
  have hm := jal_getMem s (s.pc + 4#64) (s.pc + signExtend21 off)
  have hp : ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).pc = b := htgt
  generalize (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) = u at *
  obtain ⟨t, st, ⟨rp, rr, rm⟩, v1, v2⟩ := mulmod_spec_safe hc u hp acc x c hacc hx hcP hcx
    ⟨(hr _ (by decide)).trans ha.1, (hr _ (by decide)).trans ha.2.1, (hr _ (by decide)).trans ha.2.2⟩ ((hr _ (by decide)).trans h13)
    ⟨(hr _ (by decide)).trans hcr.1, (hr _ (by decide)).trans hcr.2.1, (hr _ (by decide)).trans hcr.2.2⟩
  refine ⟨t, (s1.trans st).of_eq rfl rfl, by rw [rp, h1, hal], fun r h => ?_, fun m => (rm m (by simp)).trans (hm m), v1, v2⟩
  simp only [List.mem_cons, not_or] at h
  exact (rr r h.2).trans (hr r h.1)

/-- `jal ra, mulmod`: 51 instructions, 75 cycles. -/
theorem mmCall {image : Image} {b : Word} (hc : CodeAt image b mulmodC) {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) (htgt : s.pc + signExtend21 off = b)
    (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, Steps image s 51 75 t ∧ t.pc = s.pc + 4#64 ∧ RegsPreserved (.x1 :: mulmodClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧ t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  obtain ⟨t, hs, h⟩ := mmCall_safe hc hf htgt hal acc x c hacc hx hcP hcx ha h13 hcr
  exact ⟨t, hs.toSteps, h⟩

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

private def paA : List (BitVec 32) := CODE_poly_at.take 10
private def paB : List (BitVec 32) := (CODE_poly_at.drop 10).take 3
private def paC : List (BitVec 32) := (CODE_poly_at.drop 14).take 2
private def paD : List (BitVec 32) := (CODE_poly_at.drop 16).take 4
shrincs_block paSymA := symRun { noAlias := true } paA 0x1000#64 30
shrincs_block paSymB := symRun {} paB 0x1000#64 30
shrincs_block paSymC := symRun {} paC 0x1000#64 30
shrincs_block paSymD := symRun {} paD 0x1000#64 30
private theorem paIndA : allPcIndep paA = true := rfl
private theorem paIndB : allPcIndep paB = true := rfl
private theorem paIndC : allPcIndep paC = true := rfl
private theorem paIndD : allPcIndep paD = true := rfl

theorem getD_mem {cs : List Nat} {i : Nat} (hi : i < cs.length) : cs.getD i 0 ∈ cs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

theorem polyAt_drop (x : Nat) (cs : List Nat) (i : Nat) (hi : i < cs.length) :
    polyAt x (cs.drop i) = (polyAt x (cs.drop (i + 1)) * x + cs.getD i 0) % P_F := by
  rw [List.drop_eq_getElem_cons hi, polyAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Nat.add_comm, Nat.mul_comm]

/-- One turn of the loop. -/
theorem pa_step {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_poly_at) (hp : p = b + FIELD_poly_at)
    (x acc c i : Nat) (a : Word) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ MEMORY_BYTES)
    (hi : i < 25) (hacc : acc < P_F) (hcP : c < P_F) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 10))
    (h8 : s.getReg .x8 = a + BitVec.ofNat 64 (32 * i)) (h9 : s.getReg .x9 = a) (h13 : s.getReg .x13 = BitVec.ofNat 64 x)
    (hA : NatRegs s .x10 .x11 .x12 acc) (hn : NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 c)) :
    ∃ t, Steps image s 56 80 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i = 0 then 16 else 10) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ (∀ j, i = j + 1 → t.getReg .x8 = a + BitVec.ofNat 64 (32 * j)) ∧ t.getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hA8 : (a + BitVec.ofNat 64 (32 * i)).toNat = a.toNat + 32 * i := add_nat (by omega)
  rw [nodeAt_nat hcP] at hn
  have s1 := symRun_reloc paSymB paIndB (CodeAt.sub hc 10 3 (by decide)) s hpc (by
    simp only [Result.obligs, paSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h8]
    refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of_nat <;> simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat] <;> omega)
  have r1 : RegsPreserved [.x14, .x15, .x16] s (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 10) - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := paSymB.res.st) rfl s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have v1 : NatRegs (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 10) - 0x1000#64))) .x14 .x15 .x16 c := by
    simp only [NatRegs, SymState.toState_getReg, paSymB.res, RegFile.get, E.eval, BinOp.eval, h8, hn.1, hn.2.1, hn.2.2, and_self]
  have p1 : (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 10) - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * 13) :=
    bv_reloc_off p _ _ _ (by simp [paSymB.res, E.eval])
  generalize paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 10) - 0x1000#64)) = t1 at *
  have hf := (CodeAt.fetch_at hc 13 _ rfl t1 p1).trans (show _ = some (.base (.JAL .x1 _)) from rfl)
  obtain ⟨t2, s2, p2, r2, m2, v2, -⟩ := mmCall hm hf (by rw [p1, hp, BitVec.add_assoc, BitVec.add_assoc]; exact (BitVec.add_zero b))
    (by rw [p1, BitVec.add_assoc]; exact ret_align hc.2.1 14) acc x c hacc hx.le hcP (fun h => absurd h (by omega))
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13) v1
  rw [p1, BitVec.add_assoc] at p2
  have s3 := symRun_reloc paSymC paIndC (CodeAt.sub hc 14 2 (by decide)) t2 p2 (by simp [Result.obligs, paSymC.res, Oblig.all])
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
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ MEMORY_BYTES)
    (hlen : cs.length ≤ 25) (hlt : ∀ y ∈ cs, y < P_F) :
    ∀ i < cs.length, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 10) → s.getReg .x8 = a + BitVec.ofNat 64 (32 * i) → s.getReg .x9 = a →
      s.getReg .x13 = BitVec.ofNat 64 x → NatRegs s .x10 .x11 .x12 (polyAt x (cs.drop (i + 1))) →
      (∀ j < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0))) →
      ∃ t, Steps image s (56 * (i + 1)) (80 * (i + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 16) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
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
theorem polyAt_run {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_poly_at) (hp : p = b + FIELD_poly_at)
    (s : MachineState) (hpc : s.pc = p)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32) (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 1420 ∧ cyc ≤ 2020 ∧ Steps image s k cyc t ∧ NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32] := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hA : a.toNat % 8 = 0 ∧ 32 ≤ a.toNat ∧ a.toNat + 808 < 0x200000 ∧ a.toNat + 808 ≤ MEMORY_BYTES := by rcases ha with rfl | rfl | rfl <;> decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have hpos := hcs.pos
  have hlen := hcs.len
  have s1 := symRun_reloc paSymA paIndA (by have h := CodeAt.sub hc 0 10 (by decide); rwa [show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] at h) s hpc (by
    simp only [Result.obligs, paSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | lane_ne | lane_acc)
  have v1 : (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x8 = s.getMem (a + 800#64) ∧
      (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x9 = a ∧
      (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))) .x10 .x11 .x12 0 ∧
      (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x2 = s.getReg .x2 + 18446744073709551584#64 := by
    simp only [NatRegs, SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, Nat.zero_div, and_self]
  have r1 : RegsPreserved [.x2, .x8, .x9, .x10, .x11, .x12, .x13] s (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [stk s 32] s (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h0 := hm _ (List.mem_singleton_self _)
    simp only [stk] at h0
    simp only [paSymA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval] <;> lane_ne
  have w1 : (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getMem (s.getReg .x2 + 18446744073709551584#64) = s.getReg .x1 ∧
      (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getMem (s.getReg .x2 + 18446744073709551592#64) = s.getReg .x8 ∧
      (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getMem (s.getReg .x2 + 18446744073709551600#64) = s.getReg .x9 := by
    exact ⟨read_reg _ s _ .x2 _ (v := .reg .x1) rfl, read_reg _ s _ .x2 _ (v := .reg .x8) rfl, read_reg _ s _ .x2 _ (v := .reg .x9) rfl⟩
  have p1 : (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * 10) := bv_reloc_eq p _ _ rfl
  generalize paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64)) = t1 at *
  have hk : ∀ k < 808, t1.getMem (a + BitVec.ofNat 64 k) = s.getMem (a + BitVec.ofNat 64 k) := fun k hk => m1 _ fun r hr => by
    rw [List.mem_singleton.1 hr, add_nat (by omega)]; simp only [stk]; omega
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
  have s3 := symRun_reloc paSymD paIndD (CodeAt.sub hc 16 4 (by decide)) t2 p2 (by
    simp only [Result.obligs, paSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e2, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> lane_acc)
  generalize hq3 : paSymD.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 16) - 0x1000#64) = q3 at *
  have v3 : (paSymD.res.st.toState t2 q3).getReg .x1 = s.getReg .x1 ∧ (paSymD.res.st.toState t2 q3).getReg .x8 = s.getReg .x8 ∧
      (paSymD.res.st.toState t2 q3).getReg .x9 = s.getReg .x9 ∧ (paSymD.res.st.toState t2 q3).getReg .x2 = s.getReg .x2 := by
    simp only [SymState.toState_getReg, paSymD.res, RegFile.get, E.eval, BinOp.eval, e2, m2, BitVec.add_assoc, BitVec.reduceAdd, w1.1, w1.2.1, w1.2.2, BitVec.add_zero, and_self]
  have r3 : RegsPreserved [.x1, .x2, .x8, .x9] t2 (paSymD.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := paSymD.res.st) rfl t2 q3
  have p3 : (paSymD.res.st.toState t2 q3).pc = p + BitVec.ofNat 64 (4 * 20) := hq3.symm.trans (bv_reloc_off p _ _ _ (by simp [paSymD.res, E.eval]))
  generalize paSymD.res.st.toState t2 q3 = t3 at *
  have s4 := Steps.of_ret hc 20 rfl t3 p3
  refine ⟨_, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans s4, ?_, ?_, ?_, ?_⟩
  · simp only [paSymA.res, paSymD.res]; omega
  · simp only [paSymA.res, paSymD.res]; omega
  · refine nodeRegs_nat (polyAt_lt x cs) ?_
    simp only [NatRegs, MachineState.getReg_setPC]
    rw [r3 .x10 (by decide), r3 .x11 (by decide), r3 .x12 (by decide)]; exact v2
  · change t3.getReg .x1 &&& ~~~1#64 = _
    rw [v3.1]
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases h : r ∈ [Reg.x1, .x2, .x8, .x9]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      exacts [v3.1, v3.2.2.2, v3.2.1, v3.2.2.1]
    · rw [r3 r h, r2 r, r1 r] <;> (revert hr h; cases r <;> decide)
  · intro m hm
    exact ((m3 m).trans (m2 m)).trans (m1 m hm)

/-! ### Generic VM-safe `poly_at` body (for `KG_poly_at` with 800-byte offset) -/

def paInitKgC : List (BitVec 32) :=
  [0x3205b403#32, 0x00058493#32, 0x00050693#32, 0x00000513#32, 0x00000593#32, 0x00000613#32]
def paLoadKgC : List (BitVec 32) := paB
def paStepKgC : List (BitVec 32) := paC
shrincs_block paSymAKg := symRun {} paInitKgC 0x1000#64 30
private theorem paIndAKg : allPcIndep paInitKgC = true := rfl

theorem pa_step_gen_safe {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadKgC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepKgC)
    (hp4 : p.toNat % 4 = 0)
    (x acc c i : Nat) (a : Word) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ VM_LO)
    (hi : i < 25) (hacc : acc < P_F) (hcP : c < P_F) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 6))
    (h8 : s.getReg .x8 = a + BitVec.ofNat 64 (32 * i)) (h9 : s.getReg .x9 = a) (h13 : s.getReg .x13 = BitVec.ofNat 64 x)
    (hA : NatRegs s .x10 .x11 .x12 acc) (hn : NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 c)) :
    ∃ t, SafeSteps image s 56 80 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i = 0 then 12 else 6) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ (∀ j, i = j + 1 → t.getReg .x8 = a + BitVec.ofNat 64 (32 * j)) ∧ t.getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hVL : VM_LO = 0xfd0000 := rfl
  have hA8 : (a + BitVec.ofNat 64 (32 * i)).toNat = a.toNat + 32 * i := add_nat (by omega)
  rw [nodeAt_nat hcP] at hn
  have s1 := symRun_safe_reloc paSymB paIndB hB s hpc (by
    simp only [Result.obligsSafe, paSymB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h8]
    refine ⟨?_, ?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega); (simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega); (left; simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat, VM_LO]; omega)))
  have r1 : RegsPreserved [.x14, .x15, .x16] s (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := paSymB.res.st) rfl s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have v1 : NatRegs (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) .x14 .x15 .x16 c := by
    simp only [NatRegs, SymState.toState_getReg, paSymB.res, RegFile.get, E.eval, BinOp.eval, h8, hn.1, hn.2.1, hn.2.2, and_self]
  have p1 : (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * 9) :=
    bv_reloc_off p _ _ _ (by simp [paSymB.res, E.eval])
  generalize paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64)) = t1 at *
  obtain ⟨wJ, offJ, hcJ, hdJ, htJ⟩ := hJ
  have hf : fetch image t1 = some (.base (.JAL .x1 offJ)) := by
    rw [CodeAt.fetch_at hcJ 0 wJ rfl t1 (p1.trans (BitVec.add_zero _).symm), hdJ]
  obtain ⟨t2, s2, p2, r2, m2, v2, -⟩ := mmCall_safe hm hf (by rw [p1]; exact htJ)
    (by rw [p1, BitVec.add_assoc]; exact ret_align hp4 10) acc x c hacc hx.le hcP (fun h => absurd h (by omega))
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13) v1
  rw [p1, BitVec.add_assoc] at p2
  have s3 := symRun_safe_reloc paSymC paIndC hC t2 p2 (by simp [Result.obligsSafe, paSymC.res, Oblig.allSafe])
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

theorem pa_loop_gen_safe {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadKgC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepKgC)
    (hp4 : p.toNat % 4 = 0)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ VM_LO)
    (hlen : cs.length ≤ 25) (hlt : ∀ y ∈ cs, y < P_F) :
    ∀ i < cs.length, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 6) → s.getReg .x8 = a + BitVec.ofNat 64 (32 * i) → s.getReg .x9 = a →
      s.getReg .x13 = BitVec.ofNat 64 x → NatRegs s .x10 .x11 .x12 (polyAt x (cs.drop (i + 1))) →
      (∀ j < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0))) →
      ∃ t, SafeSteps image s (56 * (i + 1)) (80 * (i + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 12) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
        (∀ m, t.getMem m = s.getMem m) ∧ NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  intro i
  induction i with
  | zero =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, -, -, vt⟩ := pa_step_gen_safe hm hB hJ hC hp4 x _ _ 0 a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs 0 hi] at vt
    exact ⟨t, st, pt, rt, mt, vt⟩
  | succ i ih =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, e8, e13, vt⟩ := pa_step_gen_safe hm hB hJ hC hp4 x _ _ (i + 1) a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs (i + 1) hi] at vt
    obtain ⟨u, su, pu, ru, mu, vu⟩ := ih (by omega) t pt (e8 i rfl) ((rt .x9 (by decide)).trans h9) e13 vt
      (fun j hj => by have h := hmem j hj; simpa only [NodeAt, mt] using h)
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun m => (mu m).trans (mt m), vu⟩

theorem pa_body_gen_safe {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hA : CodeAt image p paInitKgC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadKgC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepKgC)
    (hp4 : p.toNat % 4 = 0)
    (s : MachineState) (hpc : s.pc = p)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32)
    (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ VM_LO)
    (hcs : CoefAt s a cs)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1r : s.getReg .x11 = a) :
    ∃ t, SafeSteps image s (6 + 56 * cs.length) (6 + 80 * cs.length) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 12) ∧
      RegsPreserved (.x8 :: .x9 :: callerClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hVL : VM_LO = 0xfd0000 := rfl
  have hpos := hcs.pos
  have hlen := hcs.len
  have s1 := symRun_safe_reloc paSymAKg paIndAKg hA s hpc (by
    simp only [Result.obligsSafe, paSymAKg.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, ha1r]
    apply safeAccessValid_of_nat; (simp only [wadd, wof]; omega); (simp only [wadd, wof]; omega); (left; simp only [wadd, wof, VM_LO]; omega))
  have v1 : (paSymAKg.res.st.toState s (paSymAKg.res.pc.eval s + (p - 0x1000#64))).getReg .x8 = s.getMem (a + 800#64) ∧
      (paSymAKg.res.st.toState s (paSymAKg.res.pc.eval s + (p - 0x1000#64))).getReg .x9 = a ∧
      (paSymAKg.res.st.toState s (paSymAKg.res.pc.eval s + (p - 0x1000#64))).getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs (paSymAKg.res.st.toState s (paSymAKg.res.pc.eval s + (p - 0x1000#64))) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, paSymAKg.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1r, Nat.zero_div, and_self]
  have r1 : RegsPreserved [.x8, .x9, .x10, .x11, .x12, .x13] s (paSymAKg.res.st.toState s (paSymAKg.res.pc.eval s + (p - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := paSymAKg.res.st) rfl s (paSymAKg.res.pc.eval s + (p - 0x1000#64))
  have p1 : (paSymAKg.res.st.toState s (paSymAKg.res.pc.eval s + (p - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * 6) := bv_reloc_eq p _ _ rfl
  generalize paSymAKg.res.st.toState s (paSymAKg.res.pc.eval s + (p - 0x1000#64)) = t1 at *
  have hN : ∀ j < cs.length, NodeAt t1 (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0)) := fun j hj => by
    have h := hcs.mem j hj; simpa only [NodeAt, m1] using h
  obtain ⟨t2, s2, p2, r2, m2, v2⟩ := pa_loop_gen_safe hm hB hJ hC hp4 x a cs hx ha8 ha1 ha2 hlen hcs.lt (cs.length - 1) (by omega) t1 p1 (v1.1.trans hcs.last) v1.2.1 v1.2.2.1
    (by rw [List.drop_eq_nil_of_le (by omega)]; exact v1.2.2.2) hN
  refine ⟨t2, (s1.trans s2).of_eq (by simp only [paSymAKg.res]; omega) (by simp only [paSymAKg.res]; omega), p2,
    r1.trans r2 (by decide) (by decide), fun m => (m2 m).trans (m1 m), v2⟩

end ShrincsGolfCandidate.S2769.Machine.FieldRun
