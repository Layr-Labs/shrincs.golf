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

private def paPre : List (BitVec 32) := [0xfe010113#32]
private def paA : List (BitVec 32) := polyAtBody.take 6
private def paB : List (BitVec 32) := (polyAtBody.drop 6).take 3
private def paC : List (BitVec 32) := (polyAtBody.drop 10).take 2
private def paPost : List (BitVec 32) := [0x02010293#32]
shrincs_block paSymPre := symRun {} paPre 0x1000#64 4
shrincs_block paSymA := symRun {} paA 0x1000#64 20
shrincs_block paSymB := symRun {} paB 0x1000#64 20
shrincs_block paSymC := symRun {} paC 0x1000#64 20
shrincs_block paSymPost := symRun {} paPost 0x1000#64 4
private theorem paIndPre : allPcIndep paPre = true := rfl
private theorem paIndA : allPcIndep paA = true := rfl
private theorem paIndB : allPcIndep paB = true := rfl
private theorem paIndC : allPcIndep paC = true := rfl
private theorem paIndPost : allPcIndep paPost = true := rfl

theorem getD_mem {cs : List Nat} {i : Nat} (hi : i < cs.length) : cs.getD i 0 ∈ cs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

theorem polyAt_drop (x : Nat) (cs : List Nat) (i : Nat) (hi : i < cs.length) :
    polyAt x (cs.drop i) = (polyAt x (cs.drop (i + 1)) * x + cs.getD i 0) % P_F := by
  rw [List.drop_eq_getElem_cons hi, polyAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Nat.add_comm, Nat.mul_comm]

/-- One turn of the loop (`polyAtBody` at `q = b + FIELD_poly_at69 + 8`). -/
theorem pa_step {image : Image} {b q : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image q polyAtBody) (hq : q = b + FIELD_poly_at69 + 8#64)
    (x acc c i : Nat) (a : Word) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 296 ≤ MEMORY_BYTES)
    (hi : i < 9) (hacc : acc < P_F) (hcP : c < P_F) (s : MachineState) (hpc : s.pc = q + BitVec.ofNat 64 (4 * 6))
    (h8 : s.getReg .x8 = a + BitVec.ofNat 64 (32 * i)) (h9 : s.getReg .x9 = a) (h13 : s.getReg .x13 = BitVec.ofNat 64 x)
    (hA : NatRegs s .x10 .x11 .x12 acc) (hn : NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 c)) :
    ∃ t, Steps image s 56 80 t ∧ t.pc = q + BitVec.ofNat 64 (4 * if i = 0 then 12 else 6) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ (∀ j, i = j + 1 → t.getReg .x8 = a + BitVec.ofNat 64 (32 * j)) ∧ t.getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hA8 : (a + BitVec.ofNat 64 (32 * i)).toNat = a.toNat + 32 * i := add_nat (by omega)
  rw [nodeAt_nat hcP] at hn
  have s1 := symRun_reloc paSymB paIndB (CodeAt.sub hc 6 3 (by decide)) s hpc (by
    simp only [Result.obligs, paSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h8]
    refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of_nat <;> simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat] <;> omega)
  have r1 : RegsPreserved [.x14, .x15, .x16] s (paSymB.res.st.toState s (paSymB.res.pc.eval s + (q + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := paSymB.res.st) rfl s (paSymB.res.pc.eval s + (q + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have v1 : NatRegs (paSymB.res.st.toState s (paSymB.res.pc.eval s + (q + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) .x14 .x15 .x16 c := by
    simp only [NatRegs, SymState.toState_getReg, paSymB.res, RegFile.get, E.eval, BinOp.eval, h8, hn.1, hn.2.1, hn.2.2, and_self]
  have p1 : (paSymB.res.st.toState s (paSymB.res.pc.eval s + (q + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).pc = q + BitVec.ofNat 64 (4 * 9) :=
    bv_reloc_off q _ _ _ (by simp [paSymB.res, E.eval])
  generalize paSymB.res.st.toState s (paSymB.res.pc.eval s + (q + BitVec.ofNat 64 (4 * 6) - 0x1000#64)) = t1 at *
  have hf := (CodeAt.fetch_at hc 9 _ rfl t1 p1).trans (show _ = some (.base (.JAL .x1 _)) from rfl)
  obtain ⟨t2, s2, p2, r2, m2, v2, -⟩ := mmCall hm hf (by rw [p1, hq, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact (BitVec.add_zero b))
    (by rw [p1, BitVec.add_assoc]; exact ret_align hc.2.1 10) acc x c hacc hx.le hcP (fun h => absurd h (by omega))
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13) v1
  rw [p1, BitVec.add_assoc] at p2
  have s3 := symRun_reloc paSymC paIndC (CodeAt.sub hc 10 2 (by decide)) t2 p2 (by simp [Result.obligs, paSymC.res, Oblig.all])
  have r12 : RegsPreserved callerClob s t2 := r1.trans r2 (by decide) (by decide)
  have e8 := (r12 .x8 (by decide)).trans h8
  have e9 := (r12 .x9 (by decide)).trans h9
  have eg : (a + BitVec.ofNat 64 (32 * i) + 18446744073709551584#64).toNat = a.toNat + 32 * i - 32 := by
    rw [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, paSymC.res, E.eval, BinOp.eval, CmpOp.eval, e8, e9, bv_uge_eq, eg, decide_eq_true_eq]
    by_cases h0 : i = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off q _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off q _ _ _ (by decide)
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
theorem pa_loop {image : Image} {b q : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image q polyAtBody) (hq : q = b + FIELD_poly_at69 + 8#64)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 296 ≤ MEMORY_BYTES)
    (hlen : cs.length ≤ 9) (hlt : ∀ y ∈ cs, y < P_F) :
    ∀ i < cs.length, ∀ s : MachineState, s.pc = q + BitVec.ofNat 64 (4 * 6) → s.getReg .x8 = a + BitVec.ofNat 64 (32 * i) → s.getReg .x9 = a →
      s.getReg .x13 = BitVec.ofNat 64 x → NatRegs s .x10 .x11 .x12 (polyAt x (cs.drop (i + 1))) →
      (∀ j < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0))) →
      ∃ t, Steps image s (56 * (i + 1)) (80 * (i + 1)) t ∧ t.pc = q + BitVec.ofNat 64 (4 * 12) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
        (∀ m, t.getMem m = s.getMem m) ∧ NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  intro i
  induction i with
  | zero =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, -, -, vt⟩ := pa_step hm hc hq x _ _ 0 a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs 0 hi] at vt
    exact ⟨t, st, pt, rt, mt, vt⟩
  | succ i ih =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, e8, e13, vt⟩ := pa_step hm hc hq x _ _ (i + 1) a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs (i + 1) hi] at vt
    obtain ⟨u, su, pu, ru, mu, vu⟩ := ih (by omega) t pt (e8 i rfl) ((rt .x9 (by decide)).trans h9) e13 vt
      (fun j hj => by have h := hmem j hj; simpa only [NodeAt, mt] using h)
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun m => (mu m).trans (mt m), vu⟩

/-- `poly_at` with its final state (using `SaveRestore.save10_spec` / `restore10_spec`). -/
theorem polyAt_run {image : Image} {b sv rs : Word} (hF : FieldAt image b sv rs)
    (s : MachineState) (hpc : s.pc = b + FIELD_poly_at69)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32) (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 523 ∧ cyc ≤ 739 ∧ Steps image s k cyc t ∧ NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32] := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hA : a.toNat % 8 = 0 ∧ 32 ≤ a.toNat ∧ a.toNat + 296 < 0x200000 ∧ a.toNat + 296 ≤ MEMORY_BYTES := by rcases ha with rfl | rfl | rfl <;> decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have hpos := hcs.pos
  have hlen := hcs.len
  set p := b + FIELD_poly_at69 with hp_def
  set q := p + 8#64 with hq_def
  -- 1. `addi sp, sp, -32`
  have s0 := symRun_reloc paSymPre paIndPre hF.poly_s0 s hpc (by simp [Result.obligs, paSymPre.res, Oblig.all])
  set t0 := paSymPre.res.st.toState s (paSymPre.res.pc.eval s + (p - 0x1000#64)) with ht0
  have r0 : RegsPreserved [.x2] s t0 := SymState.regsPreserved rfl s _
  have m0 : ∀ m, t0.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have t0_2 : t0.getReg .x2 = s.getReg .x2 + 18446744073709551584#64 := by
    rw [ht0, SymState.toState_getReg]; simp [paSymPre.res, RegFile.get, E.eval, BinOp.eval]
  have t0_2n : (t0.getReg .x2).toNat = (s.getReg .x2).toNat - 32 := by
    rw [t0_2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t0_pc : t0.pc = p + 4#64 := bv_reloc_eq p _ _ (by simp [paSymPre.res, E.eval])
  -- 2. `jal t0, save + 40` + `save10_spec`
  have sSv0 := hF.poly_sv.step t0 t0_pc
  set t0' := (t0.setReg .x5 (p + 4#64 + 4#64)).setPC (sv + 40#64) with ht0'
  obtain ⟨tSv, sSv1, pSv, rSv, mSv⟩ := SaveRestore.save10_spec hF.save t0' rfl
    (by change (t0.getReg .x2).toNat % 8 = 0; omega) (by change (t0.getReg .x2).toNat + 24 ≤ MEMORY_BYTES; omega)
  have hq_al : q &&& ~~~1#64 = q := by
    have h4 : q.toNat % 4 = 0 := hF.poly_body.2.1
    exact bv_and_not_one_of_even (by omega)
  have pSv' : tSv.pc = q := by
    rw [pSv]; change (p + 4#64 + 4#64) &&& ~~~1#64 = q; rw [BitVec.add_assoc, show (4#64 : Word) + 4#64 = 8#64 from rfl, ← hq_def, hq_al]
  have rSv_s : RegsPreserved [.x2, .x5] s tSv := fun r hr => by
    have h5 : r ≠ .x5 := fun h => hr (by rw [h]; simp)
    have h2 : r ≠ .x2 := fun h => hr (by rw [h]; simp)
    rw [rSv r (by simp), ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5), r0 r (by simpa using h2)]
  have tSv_2 : tSv.getReg .x2 = s.getReg .x2 + 18446744073709551584#64 := by
    rw [rSv .x2 (by simp), ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), t0_2]
  have mSv_s : ∀ m, tSv.getMem m =
      if m = s.getReg .x2 + 18446744073709551584#64 then s.getReg .x1
      else if m = s.getReg .x2 + 18446744073709551592#64 then s.getReg .x8
      else if m = s.getReg .x2 + 18446744073709551600#64 then s.getReg .x9
      else s.getMem m := by
    intro m; rw [mSv m]
    have e2' : t0'.getReg .x2 = s.getReg .x2 + 18446744073709551584#64 := by
      rw [ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), t0_2]
    have e1' : t0'.getReg .x1 = s.getReg .x1 := by
      rw [ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), r0 .x1 (by decide)]
    have e8' : t0'.getReg .x8 = s.getReg .x8 := by
      rw [ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), r0 .x8 (by decide)]
    have e9' : t0'.getReg .x9 = s.getReg .x9 := by
      rw [ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), r0 .x9 (by decide)]
    have em' : t0'.getMem m = s.getMem m := by rw [ht0', MachineState.getMem_setPC, MachineState.getMem_setReg, m0]
    rw [e2', e1', e8', e9', em', BitVec.add_assoc, BitVec.add_assoc]; rfl
  have m1 : MemEqOutside [stk s 32] s tSv := fun m hm => by
    have h0 := hm _ (List.mem_singleton_self _); simp only [stk] at h0
    rw [mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne)]
  -- 3. `paA` (words 0..5 of `polyAtBody`)
  have s1 := symRun_reloc paSymA paIndA (by have h := CodeAt.sub hF.poly_body 0 6 (by decide); rwa [Nat.mul_zero, BitVec.add_zero] at h) tSv pSv' (by
    simp only [Result.obligs, paSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, (rSv_s .x11 (by decide)).trans ha1]
    lane_acc)
  set t1 := paSymA.res.st.toState tSv (paSymA.res.pc.eval tSv + (q - 0x1000#64)) with ht1
  have r1 : RegsPreserved [.x8, .x9, .x10, .x11, .x12, .x13] tSv t1 := SymState.regsPreserved rfl tSv _
  have mA : ∀ m, t1.getMem m = tSv.getMem m := SymState.memEq_of_nil rfl tSv _
  have hk : ∀ k < 296, tSv.getMem (a + BitVec.ofNat 64 k) = s.getMem (a + BitVec.ofNat 64 k) := fun k hk => m1 _ fun r hr => by
    rw [List.mem_singleton.1 hr, add_nat (by omega)]; simp only [stk]; omega
  have v1_8 : t1.getReg .x8 = a + BitVec.ofNat 64 (32 * (cs.length - 1)) := by
    rw [ht1, SymState.toState_getReg]
    simp only [paSymA.res, RegFile.get, E.eval, BinOp.eval, (rSv_s .x11 (by decide)).trans ha1]
    rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl, hk 288 (by decide)]; exact hcs.last
  have v1_9 : t1.getReg .x9 = a := by
    rw [ht1, SymState.toState_getReg]; simp [paSymA.res, RegFile.get, E.eval, (rSv_s .x11 (by decide)).trans ha1]
  have v1_13 : t1.getReg .x13 = BitVec.ofNat 64 x := by
    rw [ht1, SymState.toState_getReg]; simp [paSymA.res, RegFile.get, E.eval, (rSv_s .x10 (by decide)).trans ha0]
  have v1_acc : NatRegs t1 .x10 .x11 .x12 0 := by
    simp only [NatRegs, ht1, SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, Nat.zero_div, and_self]
  have p1 : t1.pc = q + BitVec.ofNat 64 (4 * 6) := bv_reloc_eq q _ _ (by simp [paSymA.res, E.eval])
  have hN : ∀ j < cs.length, NodeAt t1 (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0)) := fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hcs.mem j hj
    rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [mA, hk _ (by omega), h0]
    · rw [BitVec.add_assoc, bv_ofNat_add, mA, hk _ (by omega), h1]
    · rw [BitVec.add_assoc, bv_ofNat_add, mA, hk _ (by omega), h2]
  -- 4. Horner loop
  obtain ⟨t2, s2, p2, r2, m2, v2⟩ := pa_loop hF.mulmod hF.poly_body hq_def x a cs hx hA.1 hA.2.1 hA.2.2.2 hlen hcs.lt (cs.length - 1) (by omega) t1 p1 v1_8 v1_9 v1_13
    (by rw [List.drop_eq_nil_of_le (by omega)]; exact v1_acc) hN
  -- 5. `addi t0, sp, 32` + `j restore + 40` + `restore10_spec`
  have s3 := symRun_reloc paSymPost paIndPost hF.poly_s1 t2 (by rw [p2, BitVec.add_assoc]; rfl) (by simp [Result.obligs, paSymPost.res, Oblig.all])
  set t3 := paSymPost.res.st.toState t2 (paSymPost.res.pc.eval t2 + ((p + 56#64) - 0x1000#64)) with ht3
  have r3 : RegsPreserved [.x5] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ m, t3.getMem m = t2.getMem m := SymState.memEq_of_nil rfl t2 _
  have p3 : t3.pc = p + 60#64 := (bv_reloc_eq (p + 56#64) _ 4#64 (by simp [paSymPost.res, E.eval])).trans (by rw [BitVec.add_assoc]; rfl)
  have e2 : t3.getReg .x2 = s.getReg .x2 + 18446744073709551584#64 := (r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans tSv_2))
  have e5 : t3.getReg .x5 = s.getReg .x2 := by
    rw [ht3, SymState.toState_getReg]
    simp only [paSymPost.res, RegFile.get, E.eval, BinOp.eval, (r2 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans tSv_2)]
    bv_omega
  have e2n : (t3.getReg .x2).toNat = (s.getReg .x2).toNat - 32 := by
    rw [e2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have sJ := hF.poly_rs.step t3 p3
  obtain ⟨t4, sRs, pRs, v1_rs, v8_rs, v9_rs, v2_rs, rRs, mRs⟩ := SaveRestore.restore10_spec hF.restore (t3.setPC (rs + 40#64)) rfl
    (by rw [MachineState.getReg_setPC, e2n]; omega)
    (by rw [MachineState.getReg_setPC, e2n]; omega)
  have hmAll : ∀ m, t3.getMem m = tSv.getMem m := fun m => (m3 m).trans ((m2 m).trans (mA m))
  have w1 : t3.getMem (t3.getReg .x2) = s.getReg .x1 := by rw [hmAll, e2, mSv_s, if_pos rfl]
  have w8 : t3.getMem (t3.getReg .x2 + 8#64) = s.getReg .x8 := by
    rw [hmAll, e2, BitVec.add_assoc, show (18446744073709551584#64 + 8#64 : Word) = 18446744073709551592#64 from rfl, mSv_s, if_neg (by lane_ne), if_pos rfl]
  have w9 : t3.getMem (t3.getReg .x2 + 16#64) = s.getReg .x9 := by
    rw [hmAll, e2, BitVec.add_assoc, show (18446744073709551584#64 + 16#64 : Word) = 18446744073709551600#64 from rfl, mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_pos rfl]
  have hst := (((((s0.trans sSv0).trans sSv1).trans s1).trans s2).trans s3).trans (sJ.trans sRs)
  refine ⟨t4, _, _, ?_, ?_, hst, ?_, ?_, ?_, ?_⟩
  · simp only [paSymPre.res, paSymA.res, paSymPost.res]; omega
  · simp only [paSymPre.res, paSymA.res, paSymPost.res]; omega
  · refine nodeRegs_nat (polyAt_lt x cs) ?_
    simp only [NatRegs]
    rw [rRs .x10 (by decide), rRs .x11 (by decide), rRs .x12 (by decide),
        MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
        r3 .x10 (by decide), r3 .x11 (by decide), r3 .x12 (by decide)]
    exact v2
  · rw [pRs, MachineState.getMem_setPC, MachineState.getReg_setPC, w1]
  · intro r hr
    by_cases h : r ∈ [Reg.x1, .x2, .x8, .x9]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · rw [v1_rs, MachineState.getMem_setPC, MachineState.getReg_setPC]; exact w1
      · rw [v2_rs, MachineState.getReg_setPC]; exact e5
      · rw [v8_rs, MachineState.getMem_setPC, MachineState.getReg_setPC]; exact w8
      · rw [v9_rs, MachineState.getMem_setPC, MachineState.getReg_setPC]; exact w9
    · rw [rRs r (by revert h; cases r <;> decide), MachineState.getReg_setPC,
          r3 r (by revert hr; cases r <;> decide), r2 r (by revert hr h; cases r <;> decide),
          r1 r (by revert hr h; cases r <;> decide), rSv_s r (by revert hr h; cases r <;> decide)]
  · intro m hm
    rw [mRs m, MachineState.getMem_setPC]
    exact (hmAll m).trans (m1 m hm)

end ShrincsGolfCandidate.S2769.Machine.FieldRun
