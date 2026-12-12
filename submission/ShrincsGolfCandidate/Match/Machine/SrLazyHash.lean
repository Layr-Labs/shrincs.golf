import ShrincsGolfCandidate.Match.Machine.SrShared
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase

/-! # Tree search, part 3: `ms_hjoin`, `ms_htip`, and `ms_tip_lim` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_HBUF ADDR_HOUT CallAt)
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)

set_option maxRecDepth 8000

shrincs_block hS := symRun {} ((CODE_ms_hjoin.drop 0).take 1) 0x1000#64 1
shrincs_block hJ := symRun {} ((CODE_ms_hjoin.drop 1).take 10) 0x1000#64 10
shrincs_block hR := symRun {} ((CODE_ms_hjoin.drop 13).take 1) 0x1000#64 1
shrincs_block h64 := symRun {} ((CODE_hash_merge_m.drop 12).take 4) 0x1000#64 4
shrincs_block hTL1 := symRun {} (CODE_ms_tip_lim.take 4) 0x1000#64 4
shrincs_block hTL2 := symRun {} ((CODE_ms_tip_lim.drop 4).take 1) 0x1000#64 1
shrincs_block hTBr := symRun {} ((CODE_ms_htip.drop 1).take 3) 0x1000#64 3
shrincs_block hTHt := symRun { noAlias := true } ((CODE_ms_htip.drop 4).take 18) 0x1000#64 18
shrincs_block hTFts := symRun {} ((CODE_ms_htip.drop 24).take 13) 0x1000#64 13

variable {image : Image} {b : Word} {T : Tab}

theorem adad (b : Word) (i j : Nat) : b + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j) = ad b (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

/-- A call at instruction `j` of a routine at `ad b i`. -/
theorem callAt {code : List (BitVec 32)} {i : Nat} (hc : CodeAt image (ad b i) code) (j k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (code.drop j).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (ho : BitVec.ofNat 64 (4 * (i + j)) + signExtend21 off = BitVec.ofNat 64 (4 * k))
    (hl : j + 1 ≤ code.length) : CallAt image (ad b (i + j)) (ad b k) := by
  refine ⟨w, off, ?_, hd, by rw [BitVec.add_assoc, ho]⟩
  have := CodeAt.sub hc j 1 hl
  rwa [hw, adad] at this

theorem ofN {x k : Nat} : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := (BitVec.ofNat_add _ _).symm

/-- Registers that the hash routines change. -/
def hCl : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- **`ms_tip_lim`**: sets `t0` (`x5`) to `T.R i` (`T.Rs` if `i < T.pow2H`, else `T.R0`). -/
theorem tipLim_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 603) (hE : Env T s) {i : Nat} (hi : i < 2 ^ 16) (hat : AtN T s i) :
    ∃ t n, n ≤ 6 ∧ Steps image s n n t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x5 = BitVec.ofNat 64 (T.R i) ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t8, thi⟩ := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hnr1 : 1 ≤ T.nrows := hT.nrows.1
  have e104 : BitVec.ofNat 64 T.F + 104#64 = BitVec.ofNat 64 (T.F + 104) := ofN
  have e40 : BitVec.ofNat 64 T.tb + 40#64 = BitVec.ofNat 64 (T.tb + 40) := ofN
  have e32 : BitVec.ofNat 64 T.tb + 32#64 = BitVec.ofNat 64 (T.tb + 32) := ofN
  have htb : s.getMem (s.getReg .x2 + 104#64) = BitVec.ofNat 64 T.tb := by rw [hE.sp, e104, hE.tbSaved]
  have hw5 : s.getMem (BitVec.ofNat 64 T.tb + 40#64) = BitVec.ofNat 64 T.pow2H := by
    rw [e40, ← hT.w0_tip.2]
    simpa [Nat.mul_zero, Nat.add_zero] using hE.tab 0 (by omega) 5 (by decide)
  have hw4 : s.getMem (BitVec.ofNat 64 T.tb + 32#64) = BitVec.ofNat 64 T.Rs := by
    rw [e32, ← hT.w0_tip.1]
    simpa [Nat.mul_zero, Nat.add_zero] using hE.tab 0 (by omega) 4 (by decide)
  have a1 := symRun_reloc hTL1 rfl (CodeAt.sub hb.tipLim 0 4 (by decide)) s (hpc.trans (BitVec.add_zero _).symm) (by
    simp only [Result.obligs, hTL1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hE.sp, e104, hE.tbSaved, e40]
    exact ⟨accessValid_of_align8 (by omega) (by omega), accessValid_of_align8 (by omega) (by omega)⟩)
  set z1 := hTL1.res.pc.eval s + (ad b 603 + BitVec.ofNat 64 (4 * 0) - 0x1000#64)
  have m1 := SymState.memEq_of_nil (st := hTL1.res.st) rfl s z1
  have k1 : RegsPreserved [.x5, .x6, .x7] s (hTL1.res.st.toState s z1) := SymState.regsPreserved (st := hTL1.res.st) rfl s z1
  have x5_1 : (hTL1.res.st.toState s z1).getReg .x5 = BitVec.ofNat 64 T.R0 := by
    simp only [SymState.toState_getReg, hTL1.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, hE.s5]
  have x6_1 : (hTL1.res.st.toState s z1).getReg .x6 = BitVec.ofNat 64 T.tb := by
    simp only [SymState.toState_getReg, hTL1.res, RegFile.get, E.eval, BinOp.eval, htb]
  have hcmp : CmpOp.geu.eval (s.getReg .x8) (s.getMem (s.getMem (s.getReg .x2 + 104#64) + 40#64)) = decide (T.pow2H ≤ i) := by
    rw [hat.1, htb, hw5]
    dsimp only [CmpOp.eval, BitVec.ult]
    have hp := hT.pow2H
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : T.pow2H < 2 ^ 64)]
    by_cases h : T.pow2H ≤ i
    · simp [h, show ¬ i < T.pow2H by omega]
    · simp [h, show i < T.pow2H by omega]
  by_cases hlt : i < T.pow2H
  · have hpc1 : z1 = ad (ad b 603) 4 := by
      have hev : hTL1.res.pc.eval s = 0x1010#64 := by
        simp only [hTL1.res, E.eval, BinOp.eval, hcmp, decide_eq_false (by omega : ¬ T.pow2H ≤ i), Bool.false_eq_true, ↓reduceIte]
      dsimp only [z1]; rw [hev]; exact bv_reloc_off _ _ _ _ rfl
    have a1' : Steps image s 4 4 (hTL1.res.st.toState s z1) := a1
    have pc1' : (hTL1.res.st.toState s z1).pc = ad (ad b 603) 4 := hpc1
    clear a1
    generalize hTL1.res.st.toState s z1 = t1 at a1' pc1' m1 k1 x5_1 x6_1
    have a2 := symRun_reloc hTL2 rfl (CodeAt.sub hb.tipLim 4 1 (by decide)) t1 pc1' (by
      simp only [Result.obligs, hTL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x6_1, e32]
      exact accessValid_of_align8 (by omega) (by omega))
    set z2 := hTL2.res.pc.eval t1 + (ad b 603 + BitVec.ofNat 64 (4 * 4) - 0x1000#64)
    have hpc2 : z2 = ad (ad b 603) 5 := by
      dsimp only [z2, hTL2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    have m2 := SymState.memEq_of_nil (st := hTL2.res.st) rfl t1 z2
    have k2 : RegsPreserved [.x5] t1 (hTL2.res.st.toState t1 z2) := SymState.regsPreserved (st := hTL2.res.st) rfl t1 z2
    have x5_2 : (hTL2.res.st.toState t1 z2).getReg .x5 = BitVec.ofNat 64 T.Rs := by
      simp only [SymState.toState_getReg, hTL2.res, RegFile.get, E.eval, BinOp.eval, x6_1, m1, hw4]
    have a2' : Steps image t1 1 1 (hTL2.res.st.toState t1 z2) := a2
    have pc2' : (hTL2.res.st.toState t1 z2).pc = ad (ad b 603) 5 := hpc2
    clear a2
    generalize hTL2.res.st.toState t1 z2 = t2 at a2' pc2' m2 k2 x5_2
    have a3 := Steps.of_ret hb.tipLim 5 rfl t2 pc2'
    refine ⟨_, 6, le_rfl, (a1'.trans a2').trans a3, ?_, ?_, ?_, fun a => (m2 a).trans (m1 a)⟩
    · change t2.getReg .x1 &&& ~~~1#64 = _
      rw [k2 .x1 (by decide), k1 .x1 (by decide)]
    · rw [Tab.R, if_pos hlt]; exact x5_2
    · intro r hr
      change t2.getReg r = _
      rw [k2 r (fun h => hr (by simp_all)), k1 r hr]
  · have hpc1 : z1 = ad (ad b 603) 5 := by
      have hev : hTL1.res.pc.eval s = 0x1014#64 := by
        simp only [hTL1.res, E.eval, BinOp.eval, hcmp, decide_eq_true (by omega : T.pow2H ≤ i), ↓reduceIte]
      dsimp only [z1]; rw [hev]; exact bv_reloc_off _ _ _ _ rfl
    have a1' : Steps image s 4 4 (hTL1.res.st.toState s z1) := a1
    have a3 := Steps.of_ret hb.tipLim 5 rfl (hTL1.res.st.toState s z1) hpc1
    refine ⟨_, 5, by decide, a1'.trans a3, ?_, ?_, k1, m1⟩
    · change (hTL1.res.st.toState s z1).getReg .x1 &&& ~~~1#64 = _
      rw [k1 .x1 (by decide)]
    · rw [Tab.R, if_neg hlt]; exact x5_1

/-- Direct 1-block hash (`CODE_hash_merge_m[12..17]`): hashes the 8 words already in `0x1000..0x1038` into `ADDR_HOUT`. -/
theorem hash64Go_spec {base : Word} (hc : CodeAt image base ((CODE_hash_merge_m.drop 12).take 6))
    (s : MachineState) (hpc : s.pc = base) (hgp : s.getReg .x3 = 0x1000#64) (w : Nat → Word)
    (hw : ∀ j < 8, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = w j) :
    let q := mkQuery 1 le_rfl w
    SimRun image s (hQuery q) 6 fun t ans c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      RegsPreserved [.x5, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧
      c = ⟨6, 5 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ := by
  intro q
  have hsub : CodeAt image base ((CODE_hash_merge_m.drop 12).take 4) := by
    have := CodeAt.sub hc 0 4 (by decide)
    rwa [Nat.mul_zero, BitVec.add_zero, List.drop_zero, List.take_take] at this
  have hst1 := symRun_reloc h64 rfl hsub s hpc (by simp [Result.obligs, h64.res, Oblig.all])
  set u := h64.res.st.toState s (h64.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [hu, SymState.toState_pc, h64.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved [.x5, .x10, .x11, .x12] s u := SymState.regsPreserved (st := h64.res.st) rfl s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil (st := h64.res.st) rfl s _
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hc 4 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, h64.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, h64.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, h64.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, h64.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = q :=
    hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl w hu10 hu11 (by decide) (by decide) (fun j hj => (hmem1 _).trans (hw j hj))
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 5) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hc 5 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw' := writeHash_getMem_words u ans
  rw [hu12] at hw'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw'.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp)
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, q, mkQuery_blocks]; decide

/-- The common tail: call `hash_merge_m`, call `hout_nodem`, return to the saved address. `p`: instruction of the first call. -/
theorem tail_spec (hb : SrAt image b) (hT : TabOK T) {p : Nat} (c1 : CallAt image (ad b p) (ad b 609)) (c2 : CallAt image (ad b (p + 1)) (ad b 627))
    (hc : CodeAt image (ad b (p + 2)) ((CODE_ms_hjoin.drop 13).take 2)) (s : MachineState) (hpc : s.pc = ad b p) {ra : Word} (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F)
    (hgp : s.getReg .x3 = 0x1000#64)
    (hra : s.getMem (BitVec.ofNat 64 (T.F + 120)) = ra) {q : Node → Node → Query} {x y : Node} (hq : IsAsk q (s.getReg .x10) (s.getReg .x11))
    (hx : s.getReg .x12 = nodeLo0 x ∧ s.getReg .x13 = nodeLo1 x ∧ s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit x))
    (hy : s.getReg .x15 = nodeLo0 y ∧ s.getReg .x16 = nodeLo1 y ∧ s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit y)) :
    Amt image s (hQuery (q x y)) 38 fun t a _ m => m = 1 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved (.x1 :: hCl) s t ∧ MemEqOutside [(0x1000, 0x1060)] s t := by
  obtain ⟨kind, layer, w, i1, i2, st, h1, h2, h3⟩ := hq
  rw [h3]
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t1, a1, p1, r1, k1, m1⟩ := call_step c1 s hpc
  have g : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => k1 r (by simpa using hr)
  have H := hashMergeN_spec hb.merge t1 p1 ((g _ (by decide)).trans hgp) kind layer w i1 i2 st x y ((g _ (by decide)).trans h1) ((g _ (by decide)).trans h2) ((g _ (by decide)).trans hx.1)
    ((g _ (by decide)).trans hx.2.1) ((g _ (by decide)).trans hx.2.2) ((g _ (by decide)).trans hy.1) ((g _ (by decide)).trans hy.2.1) ((g _ (by decide)).trans hy.2.2)
  refine (SimRun.then_steps_var (M := 19) (SimRun.steps_then a1 H) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t2 a c ⟨c', ⟨p2, w0, w8, w16, _, k2, m2, rfl⟩, _, rfl⟩ _
  obtain ⟨t3, a3, p3, r3, k3, m3⟩ := call_step c2 t2 (by rw [p2, r1]; exact adad b p 1)
  obtain ⟨t4, kh, ch, hkh, hch, a4, p4, v0, v1, v2, k4, m4⟩ := houtNodeM_any_spec hb.hout t3 p3 ((k3 .x3 (by decide)).trans ((k2 .x3 (by decide)).trans ((g _ (by decide)).trans hgp))) a ((m3 _).trans w0) ((m3 _).trans w8) ((m3 _).trans w16)
  have K4 : RegsPreserved (.x1 :: hCl) s t4 :=
    ((k1.trans k2 (by decide) (by decide) : RegsPreserved (.x1 :: hCl) s t2).trans k3 (fun _ h => h) (by decide)).trans k4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(0x1000, 0x1060)] s t4 := fun z hz => by rw [m4, m3, m2 z hz, m1]
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 T.F := (K4 _ (by decide)).trans hsp
  have sv : t4.getMem (BitVec.ofNat 64 (T.F + 120)) = ra := by
    rw [M4 _ (by intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at Fhi; omega)]; dsimp only; omega), hra]
  have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
  have hc1 : CodeAt image (ad b (p + 2)) ((CODE_ms_hjoin.drop 13).take 1) := by
    have := CodeAt.sub hc 0 1 (by decide)
    rwa [Nat.mul_zero, BitVec.add_zero, List.drop_zero, List.take_take] at this
  have a5 := symRun_reloc hR rfl hc1 t4 (by rw [p4, r3]; exact adad b (p + 1) 1) (by
    simp only [Result.obligs, hR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp4, e120]
    exact accessValid_of_align8 (by omega) (by omega))
  generalize hz : hR.res.pc.eval t4 + (ad b (p + 2) - 0x1000#64) = z at a5
  have p5 : z = ad b (p + 2) + 4#64 := hz.symm.trans (by
    have := bv_reloc_off (ad b (p + 2)) 0#64 0x1004#64 4#64 rfl
    rwa [BitVec.add_zero] at this)
  have x1 : (hR.res.st.toState t4 z).getReg .x1 = ra := by
    simp only [SymState.toState_getReg, hR.res, RegFile.get, E.eval, BinOp.eval, sp4, e120, sv]
  have a6 := Steps.of_ret hc 1 rfl (hR.res.st.toState t4 z) p5
  refine ⟨_, _, _, ?_, ((a3.trans a4).trans a5).trans a6, 38, le_rfl, ?_, ?_, rfl, ?_, x1, v0, v1, ?_, ?_, ?_⟩
  · simp only [hR.res]; omega
  · simp only [ExecCost.add, hR.res]; omega
  · simp only [ExecCost.add, hR.res]; omega
  · rw [x1]; rfl
  · exact v2.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)])
  · exact (K4.trans (SymState.regsPreserved (st := hR.res.st) (clob := [.x1]) rfl t4 z) (fun _ h => h) (by decide) : RegsPreserved (.x1 :: hCl) s _)
  · exact fun y hy => (SymState.memEq_of_nil (st := hR.res.st) rfl t4 z y).trans (M4 y hy)

/-- `sd ra,120(sp)`, the first instruction of both routines. -/
theorem save_spec (hT : TabOK T) {p : Nat} (hc : CodeAt image (ad b p) ((CODE_ms_hjoin.drop 0).take 1)) (s : MachineState) (hpc : s.pc = ad b p)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = ad b (p + 1) ∧ (∀ r, t.getReg r = s.getReg r) ∧ t.getMem (BitVec.ofNat 64 (T.F + 120)) = s.getReg .x1 ∧
      MemEqOutside [(T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
  have a := symRun_reloc hS rfl hc s hpc (by
    simp only [Result.obligs, hS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, e120]
    exact accessValid_of_align8 (by omega) (by omega))
  refine ⟨_, a, ?_, fun r => SymState.regsPreserved (st := hS.res.st) (clob := []) rfl s _ r (by simp), ?_, fun z hz => ?_⟩
  · rw [SymState.toState_pc, ← adad]
    have := bv_reloc_off (ad b p) 0#64 0x1004#64 4#64 rfl
    rwa [BitVec.add_zero] at this
  · simp only [SymState.toState_getMem, hS.res, memEval, Addr.eval, E.eval, hsp, e120, if_true]
  · simp only [SymState.toState_getMem, hS.res, memEval, Addr.eval, E.eval, hsp, e120]
    rw [if_neg]
    rintro rfl
    have := hz _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at Fhi; omega)] at this
    dsimp only at this; omega

/-- **`ms_hjoin`** (`askP`): a0, a1 = addresses of the two values. -/
theorem hjoin_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 361) (hE : Env T s) {i : Nat} (hi : T.Nd i) (hd : i.log2 < T.nrows) (hat : AtN T s i)
    {q : Node → Node → Query} (hq : IsAsk q (T.hdJ i) T.x2) {x y : Node} {pa pb : Nat} (h10 : s.getReg .x10 = BitVec.ofNat 64 pa) (h11 : s.getReg .x11 = BitVec.ofNat 64 pb)
    (ha : pa % 8 = 0 ∧ 0x1060 ≤ pa ∧ pa + 16 ≤ T.F) (hb' : pb % 8 = 0 ∧ 0x1060 ≤ pb ∧ pb + 16 ≤ T.F) (hx : Val s pa x) (hy : Val s pb y) :
    Amt image s (hQuery (q x y)) 50 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t8, thi⟩ := hT.tb
  have Fhi' := Fhi
  unfold MEMORY_BYTES at Fhi'
  obtain ⟨t1, a1, p1, k1, v1, m1⟩ := save_spec hT (by simpa using CodeAt.sub hb.hjoin 0 1 (by decide)) s hpc hE.sp
  have far : ∀ z, z + 8 ≤ T.F + 120 → t1.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z hz => m1 _ (by
    intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; dsimp only; omega)
  have tabw : t1.getMem (BitVec.ofNat 64 (T.row i + 48)) = T.w i.log2 6 := by
    rw [m1 _ (by
      intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold Tab.row; unfold MEMORY_BYTES at thi; omega)]; dsimp only
      have := (hT.tbo (T.row i + 48) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
      unfold Scr at this; omega)]
    exact hE.tab _ hd 6 (by decide)
  have e1 : ∀ z k, BitVec.ofNat 64 z + BitVec.ofNat 64 k = BitVec.ofNat 64 (z + k) := fun _ _ => ofN
  have x10 := (k1 .x10).trans h10
  have x11 := (k1 .x11).trans h11
  have x9 := (k1 .x9).trans hat.2
  have x8 := (k1 .x8).trans hat.1
  have x18 := (k1 .x18).trans hE.s2
  have a2 := symRun_reloc hJ rfl (CodeAt.sub hb.hjoin 1 10 (by decide)) t1 (by rw [p1, adad]) (by
    simp only [Result.obligs, hJ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x10, x11, x9, e1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine accessValid_of_align8 ?_ ?_ <;> (try unfold Tab.row) <;> omega)
  generalize hz : hJ.res.pc.eval t1 + _ = z at a2
  have p2 : z = ad b 372 := hz.symm.trans ((bv_reloc_off (ad b 361) _ 0x1028#64 44#64 rfl).trans (adad b 361 11))
  have k2 : RegsPreserved hCl t1 (hJ.res.st.toState t1 z) := SymState.regsPreserved (st := hJ.res.st) rfl t1 z
  have m2 := SymState.memEq_of_nil (st := hJ.res.st) rfl t1 z
  have H := tail_spec hb hT (p := 372) (callAt hb.hjoin 11 609 0x3b4000ef#32 _ rfl rfl (by decide) (by decide)) (callAt hb.hjoin 12 627 0x3f8000ef#32 _ rfl rfl (by decide) (by decide))
    (by have := CodeAt.sub hb.hjoin 13 2 (by decide); rwa [adad] at this) (hJ.res.st.toState t1 z) p2 ((k2 _ (by decide)).trans ((k1 _).trans hE.sp)) ((k2 _ (by decide)).trans ((k1 _).trans hE.gp)) ((m2 _).trans v1)
    (q := q) (x := x) (y := y) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x8, x9, x18, e1, tabw, BitVec.add_zero]
      exact hq) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x10, e1, far pa (by omega), far (pa + 8) (by omega), hx.1, hx.2.1, hx.2.2, true_and]) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x11, e1, far pb (by omega), far (pb + 8) (by omega), hy.1, hy.2.1, hy.2.2, true_and])
  refine (Amt.steps (k1 := 11) (a1.trans a2) (by decide) (by decide) (H.mono (K' := 39) (by omega) ?_))
  rintro t a k m _ ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨hm, h1, h3, h4, h5, fun r hr => ?_, fun w hw => ?_⟩
  · by_cases hr1 : r = .x1
    · rw [hr1]; exact h2
    · rw [h6 r (by simp [hr1, hr]), k2 r hr, k1]
  · rw [h7 w (fun r hr => hw r (by simp_all)), m2, m1 w (fun r hr => hw r (by simp_all))]

/-- **`ms_htip`** (`tipP`): nonce `n` in s9. Handles both HT (`T.few = false`, H0-LN direct 8-word hash) and FTS (`T.few = true`). -/
theorem htip_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 376) (hE : Env T s) {i n : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0)
    (hd : i.log2 < T.nrows) (hat : AtN T s i) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) {a0 b0 : Node} {q : Node → Node → Query}
    (hq : (T.few = true → a0 = (T.inp i).1 ∧ b0 = (T.inp i).2 ∧ IsAsk q (T.hdT i n) (T.w1T i)) ∧
          (T.few = false → IsTipAsk q (T.tipBlk i) n)) :
    Amt image s (hQuery (q a0 b0)) 56 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t8, thi⟩ := hT.tb
  obtain ⟨p8, phi⟩ := hT.hp
  have Fhi' := Fhi
  unfold MEMORY_BYTES at Fhi'
  obtain ⟨t1, a1, p1, k1, v1, m1⟩ := save_spec hT (by
    have := CodeAt.sub hb.htip 0 1 (by decide)
    rwa [Nat.mul_zero, BitVec.add_zero, show (CODE_ms_htip.drop 0).take 1 = (CODE_ms_hjoin.drop 0).take 1 from rfl] at this) s hpc hE.sp
  have far : ∀ z, z + 8 ≤ T.F + 120 → t1.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z hz => m1 _ (by
    intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; dsimp only; omega)
  have e1 : ∀ z k, BitVec.ofNat 64 z + BitVec.ofNat 64 k = BitVec.ofNat 64 (z + k) := fun _ _ => ofN
  have e6 : BitVec.ofNat 64 i <<< (6 : Nat) = BitVec.ofNat 64 (64 * i) := by rw [bv_shl_ofNat_eq i 6 (by decide) (by have := hT.tip0; omega)]; congr 1; omega
  have x9 := (k1 .x9).trans hat.2
  have x8 := (k1 .x8).trans hat.1
  have x18 := (k1 .x18).trans hE.s2
  have x19 := (k1 .x19).trans hE.s3
  have x20 := (k1 .x20).trans hE.s4
  have x23 := (k1 .x23).trans hE.s7
  have x25 := (k1 .x25).trans h25
  have x3 := (k1 .x3).trans hE.gp
  -- [1..3]: compute x6 = hp + 64 * i and branch on T.few
  have a2 := symRun_reloc hTBr rfl (CodeAt.sub hb.htip 1 3 (by decide)) t1 (by rw [p1, adad]) (by simp [Result.obligs, hTBr.res, Oblig.all])
  generalize hz2 : hTBr.res.pc.eval t1 + _ = z2 at a2
  have k2 : RegsPreserved [.x6] t1 (hTBr.res.st.toState t1 z2) := SymState.regsPreserved (st := hTBr.res.st) rfl t1 z2
  have m2 := SymState.memEq_of_nil (st := hTBr.res.st) rfl t1 z2
  have u6 : (hTBr.res.st.toState t1 z2).getReg .x6 = BitVec.ofNat 64 (T.hp + 64 * i) := by
    simp only [SymState.toState_getReg, hTBr.res, RegFile.get, E.eval, BinOp.eval, x8, x19]
    change BitVec.ofNat 64 T.hp + BitVec.ofNat 64 i <<< 6 = _
    rw [e6, e1]
  have P2 : z2 = ad b (if T.few then 400 else 380) := by
    rw [← hz2]; dsimp only [hTBr.res, E.eval]; simp only [x23]
    cases T.few
    · exact (bv_reloc_off (ad b 376) _ 0x100c#64 16#64 rfl).trans (adad b 376 4)
    · exact (bv_reloc_off (ad b 376) _ 0x105c#64 96#64 rfl).trans (adad b 376 24)
  have pc2 : (hTBr.res.st.toState t1 z2).pc = z2 := rfl
  have a2' : Steps image t1 3 3 (hTBr.res.st.toState t1 z2) := a2
  clear a2 hz2
  generalize hTBr.res.st.toState t1 z2 = t2 at *
  have hinp := hE.inp i hi hi2
  cases hf : T.few
  · -- HT branch (`T.few = false`): direct 8-word H0-LN block copy + hash64Go + hout_nodem
    rw [hf] at P2 hinp
    simp only [Bool.false_eq_true, ↓reduceIte] at hinp
    have hq_ht : q a0 b0 = mkQuery 1 le_rfl (fun j => if j = 0 then T.tipBlk i 0 ||| (BitVec.ofNat 64 n <<< 33) else T.tipBlk i j) := hq.2 hf a0 b0
    have t2_gp : t2.getReg .x3 = 0x1000#64 := (k2 .x3 (by decide)).trans x3
    have t2_25 : t2.getReg .x25 = BitVec.ofNat 64 n := (k2 .x25 (by decide)).trans x25
    have t2_sp : t2.getReg .x2 = BitVec.ofNat 64 T.F := (k2 .x2 (by decide)).trans ((k1 .x2).trans hE.sp)
    have hblk : ∀ j < 8, t2.getMem (BitVec.ofNat 64 (T.hp + 64 * i + 8 * j)) = T.tipBlk i j := fun j hj => by
      rw [m2, far _ (by omega)]; exact hinp j hj
    have hpo := hT.hpo
    have a3 := symRun_reloc hTHt rfl (CodeAt.sub hb.htip 4 18 (by decide)) t2 (by rw [pc2, P2, adad]; rfl) (by
      simp only [Result.obligs, hTHt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u6, t2_gp, e1]
      repeat (first
        | constructor
        | decide
        | (refine accessValid_of_align8 ?_ ?_ <;> omega)
        | (intro heq; have htn := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at htn; simp at htn; omega)))
    generalize hz3 : hTHt.res.pc.eval t2 + _ = z3 at a3
    have p3 : z3 = ad b 398 := hz3.symm.trans ((bv_reloc_off (ad b 376) _ 0x1048#64 88#64 rfl).trans (adad b 376 22))
    have k3 : RegsPreserved [.x7, .x12] t2 (hTHt.res.st.toState t2 z3) := SymState.regsPreserved (st := hTHt.res.st) rfl t2 z3
    have m3_out : MemEqOutside [(0x1000, 0x1060)] t2 (hTHt.res.st.toState t2 z3) := by
      apply SymState.memEqOutside t2 _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp)
      simp only [hTHt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, t2_gp] at this; omega)
    have hbuf : ∀ j < 8, (hTHt.res.st.toState t2 z3).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
        (if j = 0 then T.tipBlk i 0 ||| (BitVec.ofNat 64 n <<< 33) else T.tipBlk i j) := fun j hj => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
          SymState.toState_getMem, hTHt.res, memEval, Addr.eval, E.eval, BinOp.eval, u6, t2_gp, t2_25, ADDR_HBUF]
        simpa [Nat.mul_zero, Nat.add_zero] using congrArg (· ||| (BitVec.ofNat 64 n <<< 33)) (hblk 0 (by decide))
      · simpa [SymState.toState_getMem, hTHt.res, memEval, Addr.eval, E.eval, BinOp.eval, u6, t2_gp, ADDR_HBUF, e1] using hblk 1 (by decide)
      · simpa [SymState.toState_getMem, hTHt.res, memEval, Addr.eval, E.eval, BinOp.eval, u6, t2_gp, ADDR_HBUF, e1] using hblk 2 (by decide)
      · simpa [SymState.toState_getMem, hTHt.res, memEval, Addr.eval, E.eval, BinOp.eval, u6, t2_gp, ADDR_HBUF, e1] using hblk 3 (by decide)
      · simpa [SymState.toState_getMem, hTHt.res, memEval, Addr.eval, E.eval, BinOp.eval, u6, t2_gp, ADDR_HBUF, e1] using hblk 4 (by decide)
      · simpa [SymState.toState_getMem, hTHt.res, memEval, Addr.eval, E.eval, BinOp.eval, u6, t2_gp, ADDR_HBUF, e1] using hblk 5 (by decide)
      · simpa [SymState.toState_getMem, hTHt.res, memEval, Addr.eval, E.eval, BinOp.eval, u6, t2_gp, ADDR_HBUF, e1] using hblk 6 (by decide)
      · simpa [SymState.toState_getMem, hTHt.res, memEval, Addr.eval, E.eval, BinOp.eval, u6, t2_gp, ADDR_HBUF, e1] using hblk 7 (by decide)
    set t3 := hTHt.res.st.toState t2 z3
    have c_go : CallAt image (ad b 398) (ad b 621) := callAt hb.htip 22 621 0x37c000ef#32 _ rfl rfl (by decide) (by decide)
    obtain ⟨t4, a4, p4, r4, k4, m4⟩ := call_step c_go t3 p3
    have hcode64 : CodeAt image (ad b 621) ((CODE_hash_merge_m.drop 12).take 6) := by
      have := CodeAt.sub hb.merge 12 6 (by decide); rwa [adad] at this
    have H64 := hash64Go_spec hcode64 t4 p4 ((k4 .x3 (by decide)).trans ((k3 .x3 (by decide)).trans t2_gp))
      (fun j => if j = 0 then T.tipBlk i 0 ||| (BitVec.ofNat 64 n <<< 33) else T.tipBlk i j)
      (fun j hj => (m4 _).trans (hbuf j hj))
    rw [hq_ht]
    have hpre := (((a1.trans a2').trans a3).trans a4)
    refine (SimRun.then_steps_var (M := 20) (SimRun.steps_then hpre H64) ?_).conseq (by simp only [hTHt.res]; omega) (fun _ _ _ h _ => h)
    rintro t5 ans c ⟨c', ⟨p5, w0, w8, w16, _, k5, m5, rfl⟩, _, rfl⟩ _
    have hp5 : t5.pc = ad b 399 := by
      rw [p5, r4]; exact adad b 398 1
    have hf_j : fetch image t5 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-104)))) := by
      rw [CodeAt.fetch_at hb.htip 23 0xf99ff06f#32 rfl t5 (by rw [hp5, adad])]; rfl
    have a5j := Steps.of_jal hf_j
    set t6 := (t5.setReg .x0 (t5.pc + 4#64)).setPC (t5.pc + signExtend21 (BitVec.ofInt 21 (-104))) with ht6
    have p6 : t6.pc = ad b 373 := by
      change t5.pc + signExtend21 (BitVec.ofInt 21 (-104)) = _
      rw [hp5]; unfold ad; rw [BitVec.add_assoc]; rfl
    have r6 : ∀ r, t6.getReg r = t5.getReg r := fun r => by rw [ht6, MachineState.getReg_setPC]; simp [MachineState.setReg]
    have m6 : ∀ a, t6.getMem a = t5.getMem a := fun a => by rw [ht6, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have c_hout : CallAt image (ad b 373) (ad b 627) := callAt hb.hjoin 12 627 0x3f8000ef#32 _ rfl rfl (by decide) (by decide)
    obtain ⟨t7, a7, p7, r7, k7, m7⟩ := call_step c_hout t6 p6
    have t7_gp : t7.getReg .x3 = 0x1000#64 :=
      (k7 .x3 (by decide)).trans ((r6 .x3).trans ((k5 .x3 (by decide)).trans ((k4 .x3 (by decide)).trans ((k3 .x3 (by decide)).trans t2_gp))))
    obtain ⟨t8, kh, ch, hkh, hch, a8, p8', u0, u1, u2, k8, m8⟩ :=
      houtNodeM_any_spec hb.hout t7 p7 t7_gp ans ((m7 _).trans ((m6 _).trans w0)) ((m7 _).trans ((m6 _).trans w8)) ((m7 _).trans ((m6 _).trans w16))
    have K8 : RegsPreserved (.x1 :: hCl) s t8 := fun r hr => by
      have hr' : r ≠ .x1 ∧ r ∉ hCl := by simpa using hr
      rw [k8 r (fun h => hr'.2 (by simp_all [houtNodeC1Clob, hCl])), k7 r (by simp [hr'.1]), r6,
        k5 r (fun h => hr'.2 (by simp_all [hCl])), k4 r (by simp [hr'.1]),
        k3 r (fun h => hr'.2 (by simp_all [hCl])), k2 r (fun h => hr'.2 (by simp_all [hCl])), k1]
    have M8 : MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t8 := fun w hw => by
      rw [m8, m7, m6, m5 w (fun r hr => hw r (by simp_all)), m4, m3_out w (fun r hr => hw r (by simp_all)), m2, m1 w (fun r hr => hw r (by simp_all))]
    have sp8 : t8.getReg .x2 = BitVec.ofNat 64 T.F := (K8 .x2 (by decide)).trans hE.sp
    have sv8 : t8.getMem (BitVec.ofNat 64 (T.F + 120)) = s.getReg .x1 := by
      rw [m8, m7, m6, m5 _ (by intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; dsimp only; omega),
        m4, m3_out _ (by intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; dsimp only; omega), m2, v1]
    have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
    have hc_tail : CodeAt image (ad b 374) ((CODE_ms_hjoin.drop 13).take 2) := by
      have := CodeAt.sub hb.hjoin 13 2 (by decide); rwa [adad] at this
    have hc1 : CodeAt image (ad b 374) ((CODE_ms_hjoin.drop 13).take 1) := by
      have := CodeAt.sub hc_tail 0 1 (by decide)
      rwa [Nat.mul_zero, BitVec.add_zero, List.drop_zero, List.take_take] at this
    have a9 := symRun_reloc hR rfl hc1 t8 (by rw [p8', r7]; exact adad b 373 1) (by
      simp only [Result.obligs, hR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp8, e120]
      exact accessValid_of_align8 (by omega) (by omega))
    generalize hz9 : hR.res.pc.eval t8 + (ad b 374 - 0x1000#64) = z9 at a9
    have p9 : z9 = ad b 374 + 4#64 := hz9.symm.trans (by
      have := bv_reloc_off (ad b 374) 0#64 0x1004#64 4#64 rfl
      rwa [BitVec.add_zero] at this)
    have x1_9 : (hR.res.st.toState t8 z9).getReg .x1 = s.getReg .x1 := by
      simp only [SymState.toState_getReg, hR.res, RegFile.get, E.eval, BinOp.eval, sp8, e120, sv8]
    have a10 := Steps.of_ret hc_tail 1 rfl (hR.res.st.toState t8 z9) p9
    refine ⟨_, _, _, ?_, (((a5j.trans a7).trans a8).trans a9).trans a10, 56, le_rfl, ?_, ?_, rfl, ?_, u0, u1, ?_, ?_, ?_⟩
    · simp only [hR.res]; omega
    · simp only [ExecCost.add, hR.res, hTHt.res]; omega
    · simp only [ExecCost.add, hR.res, hTHt.res]; omega
    · change (hR.res.st.toState t8 z9).getReg .x1 &&& ~~~1#64 = _; rw [x1_9]
    · exact u2.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf ans)])
    · intro r hr
      by_cases hr1 : r = .x1
      · rw [hr1]; exact x1_9
      · change (hR.res.st.toState t8 z9).getReg r = _
        rw [SymState.regsPreserved (st := hR.res.st) (clob := [.x1]) rfl t8 z9 r (by simp [hr1]), K8 r (by simp [hr1, hr])]
    · exact fun y hy => (SymState.memEq_of_nil (st := hR.res.st) rfl t8 z9 y).trans (M8 y hy)
  · -- FTS branch (`T.few = true`): loads 6 words & jumps to `tail_spec` at `ad b 372`
    rw [hf] at P2 hinp
    simp only [↓reduceIte] at hinp
    obtain ⟨rfl, rfl, hq_fts⟩ := hq.1 hf
    obtain ⟨⟨l0, l1, l2⟩, r0, r1, r2⟩ := hinp
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofN, ← far _ (by omega)] at l1 r1
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofN, ← far _ (by omega)] at l2 r2
    rw [← far _ (by omega)] at l0 r0
    simp only [Nat.add_assoc, Nat.reduceAdd] at l0 l1 l2 r0 r1 r2
    have tabw : t2.getMem (BitVec.ofNat 64 (T.row i + 48)) = T.w i.log2 6 := by
      rw [m2, m1 _ (by
        intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold Tab.row; unfold MEMORY_BYTES at thi; omega)]; dsimp only
        have := (hT.tbo (T.row i + 48) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
        unfold Scr at this; omega)]
      exact hE.tab _ hd 6 (by decide)
    have y8 := (k2 .x8 (by decide)).trans x8
    have y9 := (k2 .x9 (by decide)).trans x9
    have y18 := (k2 .x18 (by decide)).trans x18
    have y20 := (k2 .x20 (by decide)).trans x20
    have y25 := (k2 .x25 (by decide)).trans x25
    have thi' := thi; unfold MEMORY_BYTES at thi'
    have a3 := symRun_reloc hTFts rfl (CodeAt.sub hb.htip 24 13 (by decide)) t2 (by rw [pc2, P2, adad]; rfl) (by
      simp only [Result.obligs, hTFts.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u6, y9, e1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine accessValid_of_align8 ?_ ?_ <;> (try unfold Tab.row) <;> omega)
    generalize hz3 : hTFts.res.pc.eval t2 + _ = z3 at a3
    have p3 : z3 = ad b 413 := hz3.symm.trans ((bv_reloc_off (ad b 376) _ 0x1034#64 148#64 rfl).trans (adad b 376 37))
    have k3 : RegsPreserved hCl t2 (hTFts.res.st.toState t2 z3) := SymState.regsPreserved (st := hTFts.res.st) rfl t2 z3
    have m3 := SymState.memEq_of_nil (st := hTFts.res.st) rfl t2 z3
    have X : (hTFts.res.st.toState t2 z3).getReg .x12 = nodeLo0 (T.inp i).1 ∧ (hTFts.res.st.toState t2 z3).getReg .x13 = nodeLo1 (T.inp i).1 ∧
        (hTFts.res.st.toState t2 z3).getReg .x14 = BitVec.ofNat 64 (nodeHiBit (T.inp i).1) := by
      simp only [SymState.toState_getReg, hTFts.res, RegFile.get, E.eval, BinOp.eval, u6, m2, e1, Nat.add_assoc]; exact ⟨l0, l1, l2⟩
    have Y : (hTFts.res.st.toState t2 z3).getReg .x15 = nodeLo0 (T.inp i).2 ∧ (hTFts.res.st.toState t2 z3).getReg .x16 = nodeLo1 (T.inp i).2 ∧
        (hTFts.res.st.toState t2 z3).getReg .x17 = BitVec.ofNat 64 (nodeHiBit (T.inp i).2) := by
      simp only [SymState.toState_getReg, hTFts.res, RegFile.get, E.eval, BinOp.eval, u6, m2, e1, Nat.add_assoc]; exact ⟨r0, r1, r2⟩
    have H10 : (hTFts.res.st.toState t2 z3).getReg .x10 = T.hdT i n := by
      unfold Tab.hdT; rw [hf, if_pos rfl, BitVec.add_zero]
      simp only [SymState.toState_getReg, hTFts.res, RegFile.get, E.eval, BinOp.eval, y9, y25, e1, tabw]
      rfl
    have H11 : (hTFts.res.st.toState t2 z3).getReg .x11 = T.w1T i := by
      unfold Tab.w1T; rw [hf, if_pos rfl]
      simp only [SymState.toState_getReg, hTFts.res, RegFile.get, E.eval, BinOp.eval, y8, y18, y20]
      rfl
    set t3 := hTFts.res.st.toState t2 z3
    have hf_j : fetch image t3 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-164)))) := by
      rw [CodeAt.fetch_at hb.htip 37 0xf5dff06f#32 rfl t3 (by rw [show t3.pc = z3 from rfl, p3, adad])]; rfl
    have a3j := Steps.of_jal hf_j
    set t3' := (t3.setReg .x0 (t3.pc + 4#64)).setPC (t3.pc + signExtend21 (BitVec.ofInt 21 (-164))) with ht3'
    have p3' : t3'.pc = ad b 372 := by
      change t3.pc + signExtend21 (BitVec.ofInt 21 (-164)) = _
      rw [show t3.pc = z3 from rfl, p3]; unfold ad; rw [BitVec.add_assoc]; rfl
    have r3' : ∀ r, t3'.getReg r = t3.getReg r := fun r => by rw [ht3', MachineState.getReg_setPC]; simp [MachineState.setReg]
    have m3' : ∀ a, t3'.getMem a = t3.getMem a := fun a => by rw [ht3', MachineState.getMem_setPC, MachineState.getMem_setReg]
    have H := tail_spec hb hT (p := 372) (callAt hb.hjoin 11 609 0x3b4000ef#32 _ rfl rfl (by decide) (by decide)) (callAt hb.hjoin 12 627 0x3f8000ef#32 _ rfl rfl (by decide) (by decide))
      (by have := CodeAt.sub hb.hjoin 13 2 (by decide); rwa [adad] at this) t3' p3'
      ((r3' _).trans ((k3 _ (by decide)).trans ((k2 _ (by decide)).trans ((k1 _).trans hE.sp))))
      ((r3' _).trans ((k3 _ (by decide)).trans ((k2 _ (by decide)).trans x3)))
      ((m3' _).trans ((m3 _).trans ((m2 _).trans v1)))
      (q := q) (by rw [r3', r3', H10, H11]; exact hq_fts)
      (by rw [r3', r3', r3']; exact X) (by rw [r3', r3', r3']; exact Y)
    refine (Amt.steps (k1 := 18) (((a1.trans a2').trans a3).trans a3j) (by decide) (by decide) (H.mono (K' := 38) le_rfl ?_))
    rintro t a k m _ ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨hm, h1, h3, h4, h5, fun r hr => ?_, fun w hw => ?_⟩
    · by_cases hr1 : r = .x1
      · rw [hr1]; exact h2
      · rw [h6 r (by simp [hr1, hr]), r3', k3 r hr, k2 r (fun h => hr (by simp_all [hCl])), k1]
    · rw [h7 w (fun r hr => hw r (by simp_all)), m3', m3, m2, m1 w (fun r hr => hw r (by simp_all))]

end ShrincsGolfCandidate.S2769.Machine.Sr.Z
