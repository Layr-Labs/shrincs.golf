import ShrincsGolfCandidate.Match.Machine.SrShared
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase

/-! # Tree search, part 3: `ms_hjoin` and `ms_htip` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img (CallAt)
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)

set_option maxRecDepth 8000

shrincs_block hS := symRun {} ((CODE_ms_hjoin.drop 0).take 1) 0x1000#64 1
shrincs_block hJ := symRun {} ((CODE_ms_hjoin.drop 1).take 10) 0x1000#64 10
shrincs_block hR := symRun {} ((CODE_ms_hjoin.drop 13).take 1) 0x1000#64 1
shrincs_block hT' := symRun {} ((CODE_ms_htip.drop 1).take 10) 0x1000#64 10
shrincs_block hU := symRun {} ((CODE_ms_htip.drop 11).take 5) 0x1000#64 5
shrincs_block hV := symRun {} ((CODE_ms_htip.drop 16).take 4) 0x1000#64 4
shrincs_block hW := symRun {} ((CODE_ms_htip.drop 20).take 1) 0x1000#64 1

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

theorem shl_split (n i : Nat) : ((BitVec.ofNat 64 n <<< 17 + BitVec.ofNat 64 i) <<< 16 : Word) = BitVec.ofNat 64 n <<< 33 + BitVec.ofNat 64 i <<< 16 := by
  have sh : ∀ (a k : Nat), (BitVec.ofNat 64 a <<< k : Word) = BitVec.ofNat 64 (2 ^ k * a) := fun a k => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]
  simp only [sh, bv_ofNat_add]
  congr 1; ring

/-- Registers that the hash routines change. -/
def hCl : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- The common tail: call `hash_merge_m`, call `hout_nodem`, return to the saved address. `p`: instruction of the first call. -/
theorem tail_spec (hb : SrAt image b) (hT : TabOK T) {p : Nat} (c1 : CallAt image (ad b p) (ad b 656)) (c2 : CallAt image (ad b (p + 1)) (ad b 643))
    (hc : CodeAt image (ad b (p + 2)) ((CODE_ms_hjoin.drop 13).take 2)) (s : MachineState) (hpc : s.pc = ad b p) {ra : Word} (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F)
    (hra : s.getMem (BitVec.ofNat 64 (T.F + 120)) = ra) {q : Node → Node → Query} {x y : Node} (hq : IsAsk q (s.getReg .x10) (s.getReg .x11))
    (hx : s.getReg .x12 = nodeLo0 x ∧ s.getReg .x13 = nodeLo1 x ∧ s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit x))
    (hy : s.getReg .x15 = nodeLo0 y ∧ s.getReg .x16 = nodeLo1 y ∧ s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit y)) :
    Amt image s (hQuery (q x y)) 39 fun t a _ m => m = 1 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved (.x1 :: hCl) s t ∧ MemEqOutside [(0x1000, 0x1060)] s t := by
  obtain ⟨kind, layer, w, i1, i2, st, h1, h2, h3⟩ := hq
  rw [h3]
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t1, a1, p1, r1, k1, m1⟩ := call_step c1 s hpc
  have g : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => k1 r (by simpa using hr)
  have H := hashMergeN_spec hb.merge t1 p1 kind layer w i1 i2 st x y ((g _ (by decide)).trans h1) ((g _ (by decide)).trans h2) ((g _ (by decide)).trans hx.1)
    ((g _ (by decide)).trans hx.2.1) ((g _ (by decide)).trans hx.2.2) ((g _ (by decide)).trans hy.1) ((g _ (by decide)).trans hy.2.1) ((g _ (by decide)).trans hy.2.2)
  refine (SimRun.then_steps_var (M := 16) (SimRun.steps_then a1 H) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t2 a c ⟨c', ⟨p2, w0, w8, w16, _, k2, m2, rfl⟩, _, rfl⟩ _
  obtain ⟨t3, a3, p3, r3, k3, m3⟩ := call_step c2 t2 (by rw [p2, r1]; exact adad b p 1)
  obtain ⟨t4, a4, p4, v0, v1, v2, k4, m4⟩ := houtNodeM_spec hb.hout t3 p3 a ((m3 _).trans w0) ((m3 _).trans w8) ((m3 _).trans w16)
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
  refine ⟨_, _, _, ?_, ((a3.trans a4).trans a5).trans a6, 39, le_rfl, ?_, ?_, rfl, ?_, x1, v0, v1, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [x1]; rfl
  · exact v2.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)])
  · exact (K4.trans (SymState.regsPreserved (st := hR.res.st) (clob := [.x1]) rfl t4 z) (fun _ h => h) (by decide) : RegsPreserved (.x1 :: hCl) s _)
  · exact fun y hy => (SymState.memEq_of_nil (st := hR.res.st) rfl t4 z y).trans (M4 y hy)

/-- A `jal zero` at `pc` that goes to `target`. -/
def JmpAt (image : Image) (pc target : Word) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧ pc + signExtend21 off = target

theorem jmpAt {code : List (BitVec 32)} {i : Nat} (hc : CodeAt image (ad b i) code) (j k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (code.drop j).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x0 off))) (ho : BitVec.ofNat 64 (4 * (i + j)) + signExtend21 off = BitVec.ofNat 64 (4 * k))
    (hl : j + 1 ≤ code.length) : JmpAt image (ad b (i + j)) (ad b k) := by
  refine ⟨w, off, ?_, hd, by rw [BitVec.add_assoc, ho]⟩
  have := CodeAt.sub hc j 1 hl
  rwa [hw, adad] at this

/-- The tail of `ms_htip`: call `hash_merge_m`, restore the return address, jump to `hout_nodem` (which returns to it). -/
theorem tail2_spec (hb : SrAt image b) (hT : TabOK T) {p : Nat} (c1 : CallAt image (ad b p) (ad b 656))
    (hc : CodeAt image (ad b (p + 1)) ((CODE_ms_hjoin.drop 13).take 1)) (hj : JmpAt image (ad b (p + 2)) (ad b 643)) (s : MachineState) (hpc : s.pc = ad b p)
    {ra : Word} (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F)
    (hra : s.getMem (BitVec.ofNat 64 (T.F + 120)) = ra) {q : Node → Node → Query} {x y : Node} (hq : IsAsk q (s.getReg .x10) (s.getReg .x11))
    (hx : s.getReg .x12 = nodeLo0 x ∧ s.getReg .x13 = nodeLo1 x ∧ s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit x))
    (hy : s.getReg .x15 = nodeLo0 y ∧ s.getReg .x16 = nodeLo1 y ∧ s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit y)) :
    Amt image s (hQuery (q x y)) 39 fun t a _ m => m = 1 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved (.x1 :: hCl) s t ∧ MemEqOutside [(0x1000, 0x1060)] s t := by
  obtain ⟨kind, layer, w, i1, i2, st, h1, h2, h3⟩ := hq
  rw [h3]
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t1, a1, p1, r1, k1, m1⟩ := call_step c1 s hpc
  have g : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => k1 r (by simpa using hr)
  have H := hashMergeN_spec hb.merge t1 p1 kind layer w i1 i2 st x y ((g _ (by decide)).trans h1) ((g _ (by decide)).trans h2) ((g _ (by decide)).trans hx.1)
    ((g _ (by decide)).trans hx.2.1) ((g _ (by decide)).trans hx.2.2) ((g _ (by decide)).trans hy.1) ((g _ (by decide)).trans hy.2.1) ((g _ (by decide)).trans hy.2.2)
  refine (SimRun.then_steps_var (M := 16) (SimRun.steps_then a1 H) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t2 a c ⟨c', ⟨p2, w0, w8, w16, _, k2, m2, rfl⟩, _, rfl⟩ _
  have K2 : RegsPreserved (.x1 :: hCl) s t2 := k1.trans k2 (by decide) (by decide)
  have M2 : MemEqOutside [(0x1000, 0x1060)] s t2 := fun z hz => by rw [m2 z hz, m1]
  have sp2 : t2.getReg .x2 = BitVec.ofNat 64 T.F := (K2 _ (by decide)).trans hsp
  have sv : t2.getMem (BitVec.ofNat 64 (T.F + 120)) = ra := by
    rw [M2 _ (by intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at Fhi; omega)]; dsimp only; omega), hra]
  have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
  have q2 : t2.pc = ad b (p + 1) := by rw [p2, r1]; exact adad b p 1
  have a5 := symRun_reloc hR rfl hc t2 q2 (by
    simp only [Result.obligs, hR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp2, e120]
    exact accessValid_of_align8 (by omega) (by omega))
  generalize hz : hR.res.pc.eval t2 + (ad b (p + 1) - 0x1000#64) = z at a5
  have p5 : z = ad b (p + 2) := hz.symm.trans (by
    have := bv_reloc_off (ad b (p + 1)) 0#64 0x1004#64 4#64 rfl
    rw [BitVec.add_zero] at this; exact this.trans (adad b (p + 1) 1))
  have x1 : (hR.res.st.toState t2 z).getReg .x1 = ra := by
    simp only [SymState.toState_getReg, hR.res, RegFile.get, E.eval, BinOp.eval, sp2, e120, sv]
  have K5 : RegsPreserved [.x1] t2 (hR.res.st.toState t2 z) := SymState.regsPreserved (st := hR.res.st) rfl t2 z
  have M5 : ∀ y, (hR.res.st.toState t2 z).getMem y = t2.getMem y := fun y => SymState.memEq_of_nil (st := hR.res.st) rfl t2 z y
  have pc3 : (hR.res.st.toState t2 z).pc = z := rfl
  generalize hR.res.st.toState t2 z = t3 at a5 x1 K5 M5 pc3
  obtain ⟨jw, off, jc, jd, jt⟩ := hj
  have hf : fetch image t3 = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at jc 0 jw rfl t3 (by rw [pc3, p5]; exact (BitVec.add_zero _).symm), jd]
  have a6 := Steps.of_j hf
  generalize ht4 : t3.setPC (t3.pc + signExtend21 off) = t4 at a6
  have pc4 : t4.pc = ad b 643 := by rw [← ht4]; change t3.pc + signExtend21 off = _; rw [pc3, p5, jt]
  have r4 : ∀ r, t4.getReg r = t3.getReg r := fun r => by rw [← ht4, MachineState.getReg_setPC]
  have n4 : ∀ y, t4.getMem y = t3.getMem y := fun y => by rw [← ht4, MachineState.getMem_setPC]
  obtain ⟨t5, a7, p7, v0, v1, v2, k7, m7⟩ := houtNodeM_spec hb.hout t4 pc4 a ((n4 _).trans ((M5 _).trans w0)) ((n4 _).trans ((M5 _).trans w8))
    ((n4 _).trans ((M5 _).trans w16))
  have K4 : RegsPreserved (.x1 :: hCl) s t4 := fun r hr => by
    rw [r4]; exact (K2.trans K5 (fun _ h => h) (by decide) : RegsPreserved (.x1 :: hCl) s t3) r hr
  have y1 : t5.getReg .x1 = ra := (k7 .x1 (by decide)).trans ((r4 _).trans x1)
  refine ⟨_, _, _, ?_, (a5.trans a6).trans a7, 39, le_rfl, ?_, ?_, rfl, ?_, y1, v0, v1, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [p7, r4, x1]
  · exact v2.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)])
  · exact (K4.trans k7 (fun _ h => h) (by decide) : RegsPreserved (.x1 :: hCl) s t5)
  · exact fun y hy => by rw [m7, n4, M5, M2 y hy]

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
theorem hjoin_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 381) (hE : Env T s) {i : Nat} (hi : T.Nd i) (hd : i.log2 < 10) (hat : AtN T s i)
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
  have p2 : z = ad b 392 := hz.symm.trans ((bv_reloc_off (ad b 381) _ 0x1028#64 44#64 rfl).trans (adad b 381 11))
  have k2 : RegsPreserved hCl t1 (hJ.res.st.toState t1 z) := SymState.regsPreserved (st := hJ.res.st) rfl t1 z
  have m2 := SymState.memEq_of_nil (st := hJ.res.st) rfl t1 z
  have H := tail_spec hb hT (p := 392) (callAt hb.hjoin 11 656 0x420000ef#32 _ rfl rfl (by decide) (by decide)) (callAt hb.hjoin 12 643 0x3e8000ef#32 _ rfl rfl (by decide) (by decide))
    (by have := CodeAt.sub hb.hjoin 13 2 (by decide); rwa [adad] at this) (hJ.res.st.toState t1 z) p2 ((k2 _ (by decide)).trans ((k1 _).trans hE.sp)) ((m2 _).trans v1)
    (q := q) (x := x) (y := y) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x8, x9, x18, e1, tabw, BitVec.add_zero]
      exact hq) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x10, e1, far pa (by omega), far (pa + 8) (by omega), hx.1, hx.2.1, hx.2.2, true_and]) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x11, e1, far pb (by omega), far (pb + 8) (by omega), hy.1, hy.2.1, hy.2.2, true_and])
  refine (Amt.steps (k1 := 11) (a1.trans a2) (by decide) (by decide) (H.mono (K' := 39) le_rfl ?_))
  rintro t a k m _ ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨hm, h1, h3, h4, h5, fun r hr => ?_, fun w hw => ?_⟩
  · by_cases hr1 : r = .x1
    · rw [hr1]; exact h2
    · rw [h6 r (by simp [hr1, hr]), k2 r hr, k1]
  · rw [h7 w (fun r hr => hw r (by simp_all)), m2, m1 w (fun r hr => hw r (by simp_all))]

/-- **`ms_htip`** (`tipP`): nonce `n` in s9. -/
theorem htip_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 396) (hE : Env T s) {i n : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0)
    (hd : i.log2 < 10) (hat : AtN T s i) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) {q : Node → Node → Query} (hq : IsAsk q (T.hdT i n) (T.w1T i)) :
    Amt image s (hQuery (q (T.inp i).1 (T.inp i).2)) 56 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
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
  have tabw : t1.getMem (BitVec.ofNat 64 (T.row i + 48)) = T.w i.log2 6 := by
    rw [m1 _ (by
      intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold Tab.row; unfold MEMORY_BYTES at thi; omega)]; dsimp only
      have := (hT.tbo (T.row i + 48) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
      unfold Scr at this; omega)]
    exact hE.tab _ hd 6 (by decide)
  have e1 : ∀ z k, BitVec.ofNat 64 z + BitVec.ofNat 64 k = BitVec.ofNat 64 (z + k) := fun _ _ => ofN
  have e6 : BitVec.ofNat 64 i <<< (6 : Nat) = BitVec.ofNat 64 (64 * i) := by rw [bv_shl_ofNat_eq i 6 (by decide) (by have := hT.tip0; omega)]; congr 1; omega
  have x9 := (k1 .x9).trans hat.2
  have x8 := (k1 .x8).trans hat.1
  have x18 := (k1 .x18).trans hE.s2
  have x19 := (k1 .x19).trans hE.s3
  have x20 := (k1 .x20).trans hE.s4
  have x23 := (k1 .x23).trans hE.s7
  have x25 := (k1 .x25).trans h25
  obtain ⟨⟨l0, l1, l2⟩, r0, r1, r2⟩ := hE.inp i hi hi2
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofN, ← far _ (by omega)] at l1 r1
  rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofN, ← far _ (by omega)] at l2 r2
  rw [← far _ (by omega)] at l0 r0
  simp only [Nat.add_assoc, Nat.reduceAdd] at l0 l1 l2 r0 r1 r2
  have a2 := symRun_reloc hT' rfl (CodeAt.sub hb.htip 1 10 (by decide)) t1 (by rw [p1, adad]) (by
    simp only [Result.obligs, hT'.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x8, x9, x19, e1]
    have e6' : BitVec.ofNat 64 i <<< ((6#64 : Word).toNat % 64) = BitVec.ofNat 64 (64 * i) := e6
    simp only [e6', e1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine accessValid_of_align8 ?_ ?_ <;> (try unfold Tab.row) <;> omega)
  generalize hz : hT'.res.pc.eval t1 + _ = z at a2
  have k2 : RegsPreserved hCl t1 (hT'.res.st.toState t1 z) := SymState.regsPreserved (st := hT'.res.st) rfl t1 z
  have m2 := SymState.memEq_of_nil (st := hT'.res.st) rfl t1 z
  have V : (hT'.res.st.toState t1 z).getReg .x10 = T.w i.log2 6 := by
    simp only [SymState.toState_getReg, hT'.res, RegFile.get, E.eval, BinOp.eval, x9, e1, tabw]
  have X : (hT'.res.st.toState t1 z).getReg .x12 = nodeLo0 (T.inp i).1 ∧ (hT'.res.st.toState t1 z).getReg .x13 = nodeLo1 (T.inp i).1 ∧
      (hT'.res.st.toState t1 z).getReg .x14 = BitVec.ofNat 64 (nodeHiBit (T.inp i).1) := by
    simp only [SymState.toState_getReg, hT'.res, RegFile.get, E.eval, BinOp.eval, x8, x19]
    change t1.getMem (_ + BitVec.ofNat 64 i <<< 6) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _
    rw [e6]; simp only [e1, Nat.add_assoc]; exact ⟨l0, l1, l2⟩
  have Y : (hT'.res.st.toState t1 z).getReg .x15 = nodeLo0 (T.inp i).2 ∧ (hT'.res.st.toState t1 z).getReg .x16 = nodeLo1 (T.inp i).2 ∧
      (hT'.res.st.toState t1 z).getReg .x17 = BitVec.ofNat 64 (nodeHiBit (T.inp i).2) := by
    simp only [SymState.toState_getReg, hT'.res, RegFile.get, E.eval, BinOp.eval, x8, x19]
    change t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _
    rw [e6]; simp only [e1, Nat.add_assoc]; exact ⟨r0, r1, r2⟩
  have P2 : z = ad b (if T.few then 412 else 407) := by
    rw [← hz]
    dsimp only [hT'.res, E.eval]
    simp only [x23]
    cases T.few
    · exact (bv_reloc_off (ad b 396) _ 0x1028#64 44#64 rfl).trans (adad b 396 11)
    · exact (bv_reloc_off (ad b 396) _ 0x103c#64 64#64 rfl).trans (adad b 396 16)
  have pc2 : (hT'.res.st.toState t1 z).pc = z := rfl
  have a2' : Steps image t1 10 10 (hT'.res.st.toState t1 z) := a2
  clear a2 hz
  generalize hT'.res.st.toState t1 z = t2 at *
  -- the two ways to the nonce term
  obtain ⟨t3, k3n, a3, k3le, p3, k3, m3, h6, h10, h11⟩ : ∃ t3 k, Steps image t2 k k t3 ∧ k ≤ 5 ∧ t3.pc = ad b 416 ∧ RegsPreserved [.x6, .x7, .x11] t2 t3 ∧
      (∀ a, t3.getMem a = t2.getMem a) ∧
      t3.getReg .x6 = (if T.few then BitVec.ofNat 64 n <<< 16 else ((BitVec.ofNat 64 n <<< 17) + BitVec.ofNat 64 i) <<< 16) ∧
      t3.getReg .x10 = T.w i.log2 6 ∧ t3.getReg .x11 = T.w1T i := by
    have y8 : t2.getReg .x8 = BitVec.ofNat 64 i := (k2 _ (by decide)).trans x8
    have y18 : t2.getReg .x18 = T.x2 := (k2 _ (by decide)).trans x18
    have y20 : t2.getReg .x20 = BitVec.ofNat 64 T.tip0 := (k2 _ (by decide)).trans x20
    have y25 : t2.getReg .x25 = BitVec.ofNat 64 n := (k2 _ (by decide)).trans x25
    unfold Tab.w1T
    cases hf : T.few
    · rw [hf] at P2
      refine ⟨_, 5, symRun_reloc hU rfl (CodeAt.sub hb.htip 11 5 (by decide)) t2 (by rw [pc2, P2, adad]; rfl) trivial, le_rfl, ?_,
        SymState.regsPreserved (st := hU.res.st) rfl t2 _, SymState.memEq_of_nil (st := hU.res.st) rfl t2 _, ?_, ?_, ?_⟩
      · exact (bv_reloc_off (ad b 396) _ 0x1024#64 80#64 rfl).trans (adad b 396 20)
      · simp only [SymState.toState_getReg, hU.res, RegFile.get, E.eval, BinOp.eval, y8, y25]; rfl
      · exact (SymState.regsPreserved (st := hU.res.st) (clob := [.x6, .x7, .x11]) rfl t2 _ .x10 (by decide)).trans V
      · simp only [SymState.toState_getReg, hU.res, RegFile.get, E.eval, BinOp.eval, y18, BitVec.add_zero]; rfl
    · rw [hf] at P2
      refine ⟨_, 4, symRun_reloc hV rfl (CodeAt.sub hb.htip 16 4 (by decide)) t2 (by rw [pc2, P2, adad]; rfl) trivial, by decide, ?_,
        SymState.regsPreserved (st := hV.res.st) rfl t2 _, SymState.memEq_of_nil (st := hV.res.st) rfl t2 _, ?_, ?_, ?_⟩
      · exact (bv_reloc_off (ad b 396) _ 0x1010#64 80#64 rfl).trans (adad b 396 20)
      · simp only [SymState.toState_getReg, hV.res, RegFile.get, E.eval, BinOp.eval, y25]; rfl
      · exact (SymState.regsPreserved (st := hV.res.st) (clob := [.x6, .x7, .x11]) rfl t2 _ .x10 (by decide)).trans V
      · simp only [SymState.toState_getReg, hV.res, RegFile.get, E.eval, BinOp.eval, y8, y18, y20]; rfl
  -- the header
  have a4 := symRun_reloc hW rfl (CodeAt.sub hb.htip 20 1 (by decide)) t3 (by rw [p3, adad]) trivial
  change Steps image t3 1 1 _ at a4
  have p4 : (hW.res.st.toState t3 (hW.res.pc.eval t3 + (ad b 396 + BitVec.ofNat 64 (4 * 20) - 0x1000#64))).pc = ad b 417 :=
    (bv_reloc_off (ad b 396) _ 0x1004#64 84#64 rfl).trans (adad b 396 21)
  have k4 : RegsPreserved [.x10] t3 _ := SymState.regsPreserved (st := hW.res.st) (clob := [.x10]) rfl t3 (hW.res.pc.eval t3 + (ad b 396 + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
  have m4 := SymState.memEq_of_nil (st := hW.res.st) rfl t3 (hW.res.pc.eval t3 + (ad b 396 + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
  have h10' : (hW.res.st.toState t3 (hW.res.pc.eval t3 + (ad b 396 + BitVec.ofNat 64 (4 * 20) - 0x1000#64))).getReg .x10 = T.hdT i n := by
    simp only [SymState.toState_getReg, hW.res, RegFile.get, E.eval, BinOp.eval, h6, h10]
    unfold Tab.hdT
    cases T.few
    · simp only [if_false, Bool.false_eq_true]
      rw [shl_split]
    · simp only [eq_self_iff_true, if_true]
  generalize hW.res.st.toState t3 _ = t4 at a4 p4 k4 m4 h10'
  have g3 : ∀ r, r ∉ [Reg.x6, .x7, .x11] → t3.getReg r = t2.getReg r := k3
  have g4 : ∀ r, r ≠ .x10 → t4.getReg r = t3.getReg r := fun r hr => k4 r (by simpa using hr)
  have gg : ∀ r, r ∉ [Reg.x6, .x7, .x10, .x11] → t4.getReg r = t2.getReg r := fun r hr =>
    (g4 r (fun h => hr (by simp [h]))).trans (g3 r (fun h => hr (by simp_all)))
  have H := tail2_spec hb hT (p := 417) (callAt hb.htip 21 656 0x3bc000ef#32 _ rfl rfl (by decide) (by decide))
    (by have := CodeAt.sub hb.htip 22 1 (by decide); rwa [adad, show (CODE_ms_htip.drop 22).take 1 = (CODE_ms_hjoin.drop 13).take 1 from rfl] at this)
    (jmpAt hb.htip 23 643 0x3800006f#32 _ rfl rfl (by decide) (by decide)) t4 p4
    ((gg _ (by decide)).trans ((k2 _ (by decide)).trans ((k1 _).trans hE.sp))) ((m4 _).trans ((m3 _).trans ((m2 _).trans v1))) (q := q)
    (by rw [h10', g4 _ (by decide), h11]; exact hq)
    (by rw [gg _ (by decide), gg _ (by decide), gg _ (by decide)]; exact X) (by rw [gg _ (by decide), gg _ (by decide), gg _ (by decide)]; exact Y)
  refine (Amt.steps (k1 := 17) (((a1.trans a2').trans a3).trans a4) (by omega) (by omega) (H.mono (K' := 39) le_rfl ?_))
  rintro t a k m _ ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨hm, h1, h3, h4, h5, fun r hr => ?_, fun w hw => ?_⟩
  · by_cases hr1 : r = .x1
    · rw [hr1]; exact h2
    · rw [h6 r (by simp [hr1, hr]), gg r (fun h => hr ((by decide : ∀ r ∈ [Reg.x6, .x7, .x10, .x11], r ∈ hCl) r h)), k2 r hr, k1]
  · rw [h7 w (fun r hr => hw r (by simp_all)), m4, m3, m2, m1 w (fun r hr => hw r (by simp_all))]

end ShrincsGolfCandidate.S2769.Machine.Sr.Z
