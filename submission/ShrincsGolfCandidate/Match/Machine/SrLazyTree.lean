import ShrincsGolfCandidate.Match.Machine.SrRead
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.SignerSearch
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed

section E1SrLazyHash

/-! # Tree search, part 3: `ms_hjoin` and `ms_htip` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img (CallAt)
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)

set_option maxRecDepth 8000

shrincs_block hS := symRun {} ((CODE_ms_hjoin.drop 0).take 1) 0x1000#64 1
shrincs_block hJ := symRun {} ((CODE_ms_hjoin.drop 2).take 9) 0x1000#64 9
shrincs_block hR := symRun {} ((CODE_ms_hjoin.drop 13).take 1) 0x1000#64 1
shrincs_block ht0 := symRun {} (kgHtip.take 1) 0x1000#64 1
shrincs_block ht1 := symRun {} ((kgHtip.drop 1).take 7) 0x1000#64 7
shrincs_block ht2 := symRun {} ((kgHtip.drop 8).take 4) 0x1000#64 4
shrincs_block pad := symRun { noAlias := true } (kgPadCode.take 34) 0x1000#64 34

variable {image : Image} {b : Word} {T : Tab}

private theorem eitherHout {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodem ∨ CodeAt image base SignOut.reduceCode) (s : MachineState) (hpc : s.pc = base)
    (hp : s.getReg .x12 = 0x1040#64) (ans : BitVec 256)
    (hm0 : s.getMem 0x1040#64 = ans.extractLsb' 0 64)
    (hm8 : s.getMem (0x1040#64 + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (0x1040#64 + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps image s 13 16 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a)  := by
  rcases hcode with hh | hh
  · exact houtNodeM_spec_safe hh s hpc ans hm0 hm8 hm16
  · exact SignOut.houtNodeM_spec_safe hh s hpc hp ans hm0 hm8 hm16

theorem call_step_safe {image : Image} {at_ tgt : Word} (hc : CallAt image at_ tgt) (s : MachineState) (hpc : s.pc = at_) :
    ∃ u, SafeSteps image s 1 1 u ∧ u.pc = tgt ∧ u.getReg .x1 &&& ~~~1#64 = at_ + 4#64 ∧ RegsPreserved [.x1] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  obtain ⟨w, off, hcode, hdec, hadd⟩ := hc
  refine ⟨_, SafeSteps.of_jal_ra ((hcode.fetch s hpc).trans hdec), by change s.pc + signExtend21 off = tgt; rw [hpc]; exact hadd,
    by rw [jal_getReg_x1, hpc]; exact bv_ret_align hcode 1, fun r hr => ?_, fun _ => rfl⟩
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; exact hr (by simp))]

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

/-- The common tail: call `hash_merge_m`, call `hout_nodem`, return to the saved address. `p`: instruction of the first call. -/
theorem tail_spec (hb : SrShared image b) (hT : TabOK T) {p : Nat} (c1 : CallAt image (ad b p) (ad b 656)) (c2 : CallAt image (ad b (p + 1)) (ad b 643))
    (hc : CodeAt image (ad b (p + 2)) ((CODE_ms_hjoin.drop 13).take 2)) (s : MachineState) (hpc : s.pc = ad b p) {ra : Word} (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F)
    (hra : s.getMem (BitVec.ofNat 64 (T.F + 120)) = ra) {q : Node → Node → Query} {x y : Node} (hq : IsAsk q (s.getReg .x10) (s.getReg .x11))
    (hx : s.getReg .x12 = nodeLo0 x ∧ s.getReg .x13 = nodeLo1 x ∧ s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit x))
    (hy : s.getReg .x15 = nodeLo0 y ∧ s.getReg .x16 = nodeLo1 y ∧ s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit y)) :
    AmtSafe image s (hQuery (q x y)) 39 fun t a _ m => m = 1 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved (.x1 :: hCl) s t ∧ MemEqOutside [(0x1000, 0x1060)] s t := by
  obtain ⟨kind, layer, w, i1, i2, st, h1, h2, h3⟩ := hq
  rw [h3]
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t1, a1, p1, r1, k1, m1⟩ := call_step_safe c1 s hpc
  have g : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => k1 r (by simpa using hr)
  have H := hashMergePacket_safe hb.merge t1 p1 kind layer w i1 i2 st x y ((g _ (by decide)).trans h1) ((g _ (by decide)).trans h2) ((g _ (by decide)).trans hx.1)
    ((g _ (by decide)).trans hx.2.1) ((g _ (by decide)).trans hx.2.2) ((g _ (by decide)).trans hy.1) ((g _ (by decide)).trans hy.2.1) ((g _ (by decide)).trans hy.2.2)
  refine (SafeSimRun.then_steps_var (M := 16) (SafeSimRun.steps_then a1 H) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t2 a c ⟨c', ⟨p2, w0, w8, w16, _, k2, m2, _, _, _, hOut, _, rfl⟩, _, rfl⟩ _
  obtain ⟨t3, a3, p3, r3, k3, m3⟩ := call_step_safe c2 t2 (by rw [p2, r1]; exact adad b p 1)
  obtain ⟨t4, a4, p4, v0, v1, v2, k4, m4⟩ := eitherHout hb.hout t3 p3 ((k3 _ (by decide)).trans hOut) a ((m3 _).trans w0) ((m3 _).trans w8) ((m3 _).trans w16)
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
  have a5 := symRun_safe_reloc hR rfl hc1 t4 (by rw [p4, r3]; exact adad b (p + 1) 1) (by
    simp only [Result.obligsSafe, hR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp4, e120]
    exact safeAccessValid_of_align8 (by omega) (by omega) (by first | (unfold VM_LO VM_HI; omega) | (unfold VM_HI; omega) | (unfold VM_LO; omega) | omega))
  generalize hz : hR.res.pc.eval t4 + (ad b (p + 2) - 0x1000#64) = z at a5
  have p5 : z = ad b (p + 2) + 4#64 := hz.symm.trans (by
    have := bv_reloc_off (ad b (p + 2)) 0#64 0x1004#64 4#64 rfl
    rwa [BitVec.add_zero] at this)
  have x1 : (hR.res.st.toState t4 z).getReg .x1 = ra := by
    simp only [SymState.toState_getReg, hR.res, RegFile.get, E.eval, BinOp.eval, sp4, e120, sv]
  have a6 := SafeSteps.of_ret hc 1 rfl (hR.res.st.toState t4 z) p5
  refine ⟨_, _, _, ?_, ((a3.trans a4).trans a5).trans a6, 39, le_rfl, ?_, ?_, rfl, ?_, x1, v0, v1, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [x1]; rfl
  · exact v2.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)])
  · exact (K4.trans (SymState.regsPreserved (st := hR.res.st) (clob := [.x1]) rfl t4 z) (fun _ h => h) (by decide) : RegsPreserved (.x1 :: hCl) s _)
  · exact fun y hy => (SymState.memEq_of_nil (st := hR.res.st) rfl t4 z y).trans (M4 y hy)

/-- `sd ra,120(sp)`, the first instruction of both routines. -/
theorem save_spec (hT : TabOK T) {p : Nat} (hc : CodeAt image (ad b p) ((CODE_ms_hjoin.drop 0).take 1)) (s : MachineState) (hpc : s.pc = ad b p)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = ad b (p + 1) ∧ (∀ r, t.getReg r = s.getReg r) ∧ t.getMem (BitVec.ofNat 64 (T.F + 120)) = s.getReg .x1 ∧
      MemEqOutside [(T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
  have a := symRun_safe_reloc hS rfl hc s hpc (by
    simp only [Result.obligsSafe, hS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp, e120]
    exact safeAccessValid_of_align8 (by omega) (by omega) (by first | (unfold VM_LO VM_HI; omega) | (unfold VM_HI; omega) | (unfold VM_LO; omega) | omega))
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
theorem walkJoin {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 381) (hE : Env T s) {i : Nat} (hi : T.Nd i) (hd : i.log2 < 2 + T.extra) (hat : AtN T s i)
    {q : Node → Node → Query} (hq : IsAsk q (T.hdJ i) T.x2) {x y : Node} {pa pb : Nat} (h10 : s.getReg .x10 = BitVec.ofNat 64 pa) (h11 : s.getReg .x11 = BitVec.ofNat 64 pb)
    (ha : pa % 8 = 0 ∧ 0x1060 ≤ pa ∧ pa + 16 ≤ 0xfd0000) (hb' : pb % 8 = 0 ∧ 0x1060 ≤ pb ∧ pb + 16 ≤ 0xfd0000) (hx : Val s pa x) (hy : Val s pb y) :
    AmtSafe image s (hQuery (q x y)) ((11 + δ) + 39) fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t8, thi⟩ := hT.tb
  have Fhi' := Fhi
  unfold MEMORY_BYTES at Fhi'
  have start : CodeAt image (ad b 381) ((CODE_ms_hjoin.drop 0).take 1) := by
    rcases hb.path with ⟨h,_⟩ | ⟨h,_⟩ <;> have H := CodeAt.sub h.hjoin 0 1 (by decide) <;>
      rw [Nat.mul_zero,BitVec.add_zero] at H <;> exact H
  have suf : CodeAt image (ad b 383) (CODE_ms_hjoin.drop 2) := by
    rw [← show 381 + 2 = 383 from rfl, ← adAdd]
    rcases hb.path with ⟨h,_⟩ | ⟨h,_⟩ <;> exact CodeAt.sub h.hjoin 2 13 (by decide)
  obtain ⟨t1, a1, p1, k1, v1, m1⟩ := save_spec hT start s hpc hE.sp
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
  have htbLo := hT.tbLo
  have ld := hb.load t1 (by rw [p1,adAdd]) ((k1 _).trans hE.s7)
    (by rw [x10]; exact safeAccessValid_of_align8 (by omega) (by omega) (by first | (unfold VM_LO VM_HI; omega) | (unfold VM_HI; omega) | (unfold VM_LO; omega) | omega))
  let v := (t1.setReg .x12 (t1.getMem (t1.getReg .x10))).setPC (ad (ad b 381) 2)
  have vpc : v.pc = ad (ad b 383) 0 := by
    change ad (ad b 381) 2 = _
    rw [adAdd]; exact (BitVec.add_zero _).symm
  have a2 := symRun_safe_reloc hJ rfl (CodeAt.sub suf 0 9 (by decide)) v vpc (by
    simp only [Result.obligsSafe, hJ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    change Ok (t1.getReg .x9 + 48#64) ∧ Ok (t1.getReg .x11 + 8#64) ∧
      Ok (t1.getReg .x11) ∧ Ok (t1.getReg .x10 + 8#64)
    rw [x10,x11,x9,e1,e1,e1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine safeAccessValid_of_align8 ?_ ?_ ?_ <;> (try unfold Tab.row) <;> (try unfold VM_LO) <;> (try unfold VM_HI) <;> omega)
  generalize hz : hJ.res.pc.eval v + _ = z at a2
  have p2 : z = ad b 392 := hz.symm.trans ((bv_reloc_off (ad b 383) _ 0x1024#64 36#64 rfl).trans (adad b 383 9))
  have k2 : RegsPreserved hCl t1 (hJ.res.st.toState v z) := by
    intro reg hr
    rw [SymState.regsPreserved (st := hJ.res.st) (clob := hCl) rfl v z reg hr]
    cases reg <;> first | rfl | exact absurd (by decide) hr
  have m2 : ∀ a, (hJ.res.st.toState v z).getMem a = t1.getMem a := SymState.memEq_of_nil (st := hJ.res.st) rfl v z
  have H := tail_spec hb.toSrShared hT (p := 392) (callAt suf 9 656 0x420000ef#32 _ rfl rfl (by decide) (by decide)) (callAt suf 10 643 0x3e8000ef#32 _ rfl rfl (by decide) (by decide))
    (by have := CodeAt.sub suf 11 2 (by decide); rw [adad] at this; exact this) (hJ.res.st.toState v z) p2 ((k2 _ (by decide)).trans ((k1 _).trans hE.sp)) ((m2 _).trans v1)
    (q := q) (x := x) (y := y) (by
      change IsAsk q ((t1.getReg .x8 <<< 16) + t1.getMem (t1.getReg .x9 + 48#64)) (t1.getReg .x18)
      rw [x8,x9,x18,e1,tabw]
      exact hq) (by
      change t1.getMem (t1.getReg .x10) = _ ∧ t1.getMem (t1.getReg .x10 + 8#64) = _ ∧ 0#64 = _
      rw [x10,e1,far pa (by omega),far (pa+8) (by omega),hx.2.2]
      exact ⟨hx.1,hx.2.1,rfl⟩) (by
      change t1.getMem (t1.getReg .x11) = _ ∧ t1.getMem (t1.getReg .x11 + 8#64) = _ ∧ 0#64 = _
      rw [x11,e1,far pb (by omega),far (pb+8) (by omega),hy.2.2]
      exact ⟨hy.1,hy.2.1,rfl⟩)
  refine (AmtSafe.steps (k1 := 11 + δ) ((a1.trans ld).trans a2) (by simp only [hJ.res]; omega) (by simp only [hJ.res]; omega) (H.mono (K' := 39) le_rfl ?_))
  rintro t a k m _ ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨hm, h1, h3, h4, h5, fun r hr => ?_, fun w hw => ?_⟩
  · by_cases hr1 : r = .x1
    · rw [hr1]; exact h2
    · rw [h6 r (by simp [hr1, hr]), k2 r hr, k1]
  · rw [h7 w (fun r hr => hw r (by simp_all)), m2, m1 w (fun r hr => hw r (by simp_all))]

theorem hjoin_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 381) (hE : Env T s) {i : Nat} (hi : T.Nd i) (hd : i.log2 < 2 + T.extra) (hat : AtN T s i)
    {q : Node → Node → Query} (hq : IsAsk q (T.hdJ i) T.x2) {x y : Node} {pa pb : Nat} (h10 : s.getReg .x10 = BitVec.ofNat 64 pa) (h11 : s.getReg .x11 = BitVec.ofNat 64 pb)
    (ha : pa % 8 = 0 ∧ 0x1060 ≤ pa ∧ pa + 16 ≤ 0xfd0000) (hb' : pb % 8 = 0 ∧ 0x1060 ≤ pb ∧ pb + 16 ≤ 0xfd0000) (hx : Val s pa x) (hy : Val s pb y) :
    AmtSafe image s (hQuery (q x y)) 50 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t :=
  walkJoin (hb.walk T) hT s hpc hE hi hd hat hq h10 h11 ha hb' hx hy

open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_HBUF ADDR_HOUT)
open Scheme.Fold (wireFoldLeaf)

def padPC (b : Word) := if b = sgB then sgPad else kgPad

theorem jumpPad (hb : SrShared image b) (s : MachineState) (p : s.pc = ad b 408) :
    SafeSteps image s 1 1 (s.setPC (padPC b)) := by
  have h := hb.htip
  rw [← show 396 + 12 = 408 from rfl, ← adAdd] at p
  rcases hb.site with hsite | hsite <;> rw [hsite] at h p ⊢ <;>
    exact Row.hopAt (j := 12) h rfl rfl s p rfl

theorem jumpOut (hb : SrShared image b) (s : MachineState) (p : s.pc = ad (padPC b) 35) :
    SafeSteps image s 1 1 (s.setPC (ad b 643)) := by
  have h := hb.pad
  rcases hb.site with hsite | hsite <;> rw [hsite] at h p ⊢ <;>
    exact Row.hopAt (j := 35) h rfl rfl s p rfl

def leafHdr (l x : Nat) := BitVec.ofNat 64 (256 + l * 4096 + x * 65536)

theorem indexHdr {l x : Nat} (hl : l < 4) (hx : x < 2048) :
    leafHdr l x >>> 16 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  unfold leafHdr
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega), tn (by unfold MEMORY_BYTES; omega)]
  omega

theorem adjust (hb : SrShared image b) (cc : CodeAt image (ad b 396) (kgHtip.take 12))
    {l x lf i : Nat} (hx : x < 2048) (idx : lf = x + (x - (i - T.tip0))) (s v : MachineState)
    (pre : SafeSteps image s 8 8 v) (pc : v.pc = ad (ad b 396) (if x ≤ i - T.tip0 then 12 else 8))
    (r1 : RegsPreserved hCl s v) (m1 : ∀ a, v.getMem a = s.getMem a)
    (v6 : v.getReg .x6 = leafHdr l x) (v7 : v.getReg .x7 = BitVec.ofNat 64 x)
    (v11 : v.getReg .x11 = BitVec.ofNat 64 (i - T.tip0)) :
    ∃ t, Run image s t 13 ∧ t.pc = padPC b ∧ RegsPreserved hCl s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = leafHdr l lf ∧ t.getReg .x7 = BitVec.ofNat 64 lf := by
  by_cases le : x ≤ i - T.tip0
  · rw [if_pos le, adAdd] at pc
    rw [Nat.sub_eq_zero_of_le le, Nat.add_zero] at idx
    exact ⟨_, ⟨9,9,le_rfl,by decide,pre.trans (jumpPad hb v pc)⟩,rfl,
      fun r hr => r1 r hr, m1, idx.symm ▸ v6, idx.symm ▸ v7⟩
  rw [if_neg le] at pc
  have cc2 : CodeAt image (ad (ad b 396) 8) ((kgHtip.drop 8).take 4) := CodeAt.sub cc 8 4 (by decide)
  have a2 := symRun_safe_reloc ht2 rfl cc2 v pc trivial
  generalize ez : ht2.res.pc.eval v + _ = w at a2
  let t := ht2.res.st.toState v w
  have p2 : t.pc = ad b 408 := ez.symm.trans ((bv_reloc_off (ad b 396) _ 4112#64 48#64 rfl).trans (adad b 396 12))
  have r2 : RegsPreserved hCl v t := SymState.regsPreserved (st := ht2.res.st) rfl v w
  have m2 := SymState.memEq_of_nil (st := ht2.res.st) rfl v w
  refine ⟨_, ⟨13,13,le_rfl,le_rfl,(pre.trans a2).trans (jumpPad hb t p2)⟩,rfl,
    fun r hr => (r2 r hr).trans (r1 r hr),fun a => (m2 a).trans (m1 a),?_,?_⟩
  · change t.getReg .x6 = _
    simp only [t, SymState.toState_getReg, ht2.res, RegFile.get, E.eval, BinOp.eval, v6, v7, v11,
      bv_ofNat_sub (show i - T.tip0 ≤ x by omega) (by omega)]
    change leafHdr l x + (BitVec.ofNat 64 (x - (i - T.tip0)) <<< 16) = _
    rw [bv_shl_ofNat_eq _ 16 (by decide) (by omega)]
    unfold leafHdr; rw [ofN]; congr 1; omega
  · change t.getReg .x7 = _
    simp only [t, SymState.toState_getReg, ht2.res, RegFile.get, E.eval, BinOp.eval, v7, v11,
      bv_ofNat_sub (show i - T.tip0 ≤ x by omega) (by omega), ofN, idx]

theorem dispatch (hb : SrShared image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 396)
    (hE : Env T s) {i l x lf : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0) (hat : AtN T s i)
    (few : T.few = false) (hl : l < 4) (hx : x < 2048)
    (hw : T.w i.log2 6 + (BitVec.ofNat 64 i <<< 16) + 18446744073709551360#64 = leafHdr l x)
    (idx : lf = x + (x - (i - T.tip0))) :
    ∃ t, Run image s t 13 ∧ t.pc = padPC b ∧ RegsPreserved hCl s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = leafHdr l lf ∧ t.getReg .x7 = BitVec.ofNat 64 lf := by
  have cc : CodeAt image (ad b 396) (kgHtip.take 12) := by
    have H := hb.htip
    split at H <;> have h := CodeAt.sub H 0 12 (by decide) <;> rw [Nat.mul_zero, BitVec.add_zero] at h <;> exact h
  have c0 : CodeAt image (ad b 396) (kgHtip.take 1) := by
    have h := CodeAt.sub cc 0 1 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h; exact h
  have a0 := symRun_safe_reloc ht0 rfl c0 s hpc trivial
  have z0 : ht0.res.pc.eval s + (ad b 396 - 4096#64) = ad (ad b 396) 1 := by
    simp only [ht0.res, E.eval, CmpOp.eval, hE.s7, few]
    exact bv_reloc_eq _ 4100#64 _ rfl
  rw [z0] at a0
  let u := ht0.res.st.toState s (ad (ad b 396) 1)
  have hc : CodeAt image (ad (ad b 396) 1) ((kgHtip.drop 1).take 7) := CodeAt.sub cc 1 7 (by decide)
  have g := hT.tip0
  have nd : T.Nd i := ⟨by omega, hi2⟩
  have e9 : u.getReg .x9 + 48#64 = BitVec.ofNat 64 (T.row i + 8 * 6) := by
    change s.getReg .x9 + _ = _; rw [hat.2]; exact ofN
  have a1 := symRun_safe_reloc ht1 rfl hc u rfl (by
    simp only [Result.obligsSafe, ht1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e9]
    exact rowOk hT nd (k := 6) (by decide))
  have e6 : u.getMem (u.getReg .x9 + 48#64) + (u.getReg .x8 <<< ((16#64).toNat % 64)) + 18446744073709551360#64 = leafHdr l x := by
    rw [e9]; change s.getMem _ + (s.getReg .x8 <<< 16) + _ = _
    rw [hat.1, rowW hT hE nd (by decide)]; exact hw
  have e11 : u.getReg .x8 - u.getReg .x20 = BitVec.ofNat 64 (i - T.tip0) := by
    change s.getReg .x8 - s.getReg .x20 = _
    rw [hat.1, hE.s4, bv_ofNat_sub hi (by omega)]
  generalize eqz : ht1.res.pc.eval u + _ = z at a1
  let v := ht1.res.st.toState u z
  have r1 : RegsPreserved hCl s v := fun r hr => (SymState.regsPreserved (st := ht1.res.st) (clob := hCl) rfl u z r hr).trans (SymState.regsPreserved (st := ht0.res.st) (clob := hCl) rfl s _ r hr)
  have m1 : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil (st := ht1.res.st) rfl u z a).trans (SymState.memEq_of_nil (st := ht0.res.st) rfl s _ a)
  have v6 : v.getReg .x6 = leafHdr l x := e6
  have v7 : v.getReg .x7 = BitVec.ofNat 64 x := by
    change v.getReg .x6 >>> 16 = _; rw [v6, indexHdr hl hx]
  have v11 : v.getReg .x11 = BitVec.ofNat 64 (i - T.tip0) := e11
  have pc : v.pc = ad (ad b 396) (if x ≤ i - T.tip0 then 12 else 8) := by
    change z = _; rw [← eqz]
    dsimp only [ht1.res, E.eval, CmpOp.eval, BinOp.eval]
    refine pcT ?_ rfl rfl
    change (! (v.getReg .x11).ult (v.getReg .x7)) = true ↔ _
    rw [v11, v7, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  have pre : SafeSteps image s 8 8 v := a0.trans a1
  exact adjust (T := T) (i := i) hb cc hx idx s v pre pc r1 m1 v6 v7 v11

theorem mask3 (a b c : Node) :
    BitVec.ofNat 64 (nodeHiBit a) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 1) |||
      (BitVec.ofNat 64 (nodeHiBit c) <<< 2) = BitVec.ofNat 64 (hiMaskOf [a,b,c]) := by
  have e : BitVec.ofNat 64 (nodeHiBit a) = BitVec.ofNat 64 (hiMaskOf [a]) := by
    simp [hiMaskOf]
  have f := hiMaskOf_or_append [a] b (by simp)
  change BitVec.ofNat 64 (hiMaskOf [a]) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< (1 : Nat)) = BitVec.ofNat 64 (hiMaskOf [a,b]) at f
  rw [e,f]
  exact hiMaskOf_or_append [a,b] c (by simp)

theorem header3 {l lf n : Nat} (hl : l < 4) (hf : lf < 1024) (hn : n < 128) (a b c : Node) :
    leafHdr l lf ||| (BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40) ||| (BitVec.ofNat 64 n <<< 33) =
      packHdr0 0 KIND_WOTS_LEAF l lf 0 n (hiMaskOf [a,b,c]) := by
  have e : leafHdr l lf = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 0 := by
    simp [leafHdr,packHdr0,KIND_WOTS_LEAF,Nat.mod_eq_of_lt (show l < 16 by omega),Nat.mod_eq_of_lt (show lf < 4096 by omega)]
  have m := hiMaskOf_lt_pow [a,b,c]
  rw [e, BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40), ← BitVec.or_assoc, packHdr0_or_step _ _ _ _ _ hn,
    packHdr0_or_hiMask _ _ _ _ _ _ (by change _ < 8 at m; omega)]

theorem padOffset {lf : Nat} (hf : lf < 1024) :
    (BitVec.ofNat 64 lf + (BitVec.ofNat 64 lf <<< 1)) <<< 5 = BitVec.ofNat 64 (96 * lf) := by
  rw [bv_shl_ofNat_eq _ 1 (by decide) (by omega), ofN, bv_shl_ofNat_eq _ 5 (by decide) (by omega)]
  congr 1; omega

set_option maxHeartbeats 1500000 in
theorem padObl (s : MachineState) {lf : Nat} (hf : lf < 1024) (g : s.getReg .x7 = BitVec.ofNat 64 lf) :
    pad.res.obligsSafe s := by
  have e : (s.getReg .x7 + (s.getReg .x7 <<< ((1#64).toNat % 64))) <<< ((5#64).toNat % 64) = BitVec.ofNat 64 (96 * lf) := by rw [g]; exact padOffset hf
  simp only [Result.obligsSafe, pad.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e, ofN]
  repeat' apply And.intro
  all_goals first
    | exact safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (by first | omega | (unfold VM_HI; omega) | (unfold VM_LO VM_HI; omega))
    | (intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)

noncomputable def padState (s : MachineState) (p : Word) := pad.res.st.toState s p

theorem padFrame (s : MachineState) (p : Word) :
    MemEqOutside [(0x1000,0x1060)] s (padState s p) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1060) (by simp)
  simp only [pad.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)

theorem padHeader {l lf n : Nat} (s : MachineState) (p : Word) (hl : l < 4) (hf : lf < 1024) (hn : n < 128)
    (v6 : s.getReg .x6 = leafHdr l lf) (v7 : s.getReg .x7 = BitVec.ofNat 64 lf)
    (v25 : s.getReg .x25 = BitVec.ofNat 64 n)
    (a b c : Node) (ha : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf)) a)
    (hb : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32)) b)
    (hc : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 64)) c) :
    (padState s p).getMem ADDR_HBUF = packHdr0 0 KIND_WOTS_LEAF l lf 0 n (hiMaskOf [a,b,c]) := by
  have e : (s.getReg .x7 + (s.getReg .x7 <<< ((1#64).toNat % 64))) <<< ((5#64).toNat % 64) = BitVec.ofNat 64 (96 * lf) := by rw [v7]; exact padOffset hf
  simp at e
  have move (d : Nat) : s.getReg .x7 <<< 5 + s.getReg .x7 <<< 6 + BitVec.ofNat 64 d =
      BitVec.ofNat 64 (96 * lf + d) := by rw [e, ofN]
  have a2 := ha.2.2
  have b2 := hb.2.2
  have c2 := hc.2.2
  rw [ofN] at a2 b2 c2
  simp [padState, SymState.toState_getMem, pad.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, v6, v25, move]
  rw [show 96 * lf + 458768 = 458752 + 96 * lf + 16 by omega,
      show 96 * lf + 458800 = 458752 + 96 * lf + 32 + 16 by omega,
      show 96 * lf + 458832 = 458752 + 96 * lf + 64 + 16 by omega, a2, b2, c2, mask3]
  exact header3 hl hf hn a b c

def delta (s : MachineState) := (s.getReg .x7 + (s.getReg .x7 <<< 1)) <<< 5

/-- Evaluate the buffer with an abstract read function to keep kernel reduction of the symbolic stores local. -/
theorem words8 (s : MachineState) (x0 x1 x2 x3 x4 x5 x6 x7 : E) :
    let ws : SymMem := [(⟨none,4096#64⟩,x0),
      (⟨none,4152#64⟩,x7),
      (⟨none,4144#64⟩,x6),
      (⟨none,4136#64⟩,x5),
      (⟨none,4128#64⟩,x4),
      (⟨none,4120#64⟩,x3),
      (⟨none,4112#64⟩,x2),
      (⟨none,4104#64⟩,x1)]
    memEval s ws 4104#64 = x1.eval s ∧
    memEval s ws 4112#64 = x2.eval s ∧
    memEval s ws 4120#64 = x3.eval s ∧
    memEval s ws 4128#64 = x4.eval s ∧
    memEval s ws 4136#64 = x5.eval s ∧
    memEval s ws 4144#64 = x6.eval s ∧
    memEval s ws 4152#64 = x7.eval s := by
  simp [memEval,Addr.eval]

theorem onWords (s : MachineState) (get : Word → Word) (x0 x1 x2 x3 x4 x5 x6 x7 : E)
    (eq : get = memEval s [(⟨none,4096#64⟩,x0),
      (⟨none,4152#64⟩,x7),
      (⟨none,4144#64⟩,x6),
      (⟨none,4136#64⟩,x5),
      (⟨none,4128#64⟩,x4),
      (⟨none,4120#64⟩,x3),
      (⟨none,4112#64⟩,x2),
      (⟨none,4104#64⟩,x1)]) :
    get 4104#64 = x1.eval s ∧
    get 4112#64 = x2.eval s ∧
    get 4120#64 = x3.eval s ∧
    get 4128#64 = x4.eval s ∧
    get 4136#64 = x5.eval s ∧
    get 4144#64 = x6.eval s ∧
    get 4152#64 = x7.eval s := by
  rw [eq]; exact words8 s x0 x1 x2 x3 x4 x5 x6 x7

noncomputable def atPad (s : MachineState) (p : Word) : Word → Word := (padState s p).getMem

theorem padRaw (s : MachineState) (p : Word) :
    atPad s p 4104#64 = s.getReg .x18 ∧
    atPad s p 4112#64 = s.getMem (delta s + 458752#64) ∧
    atPad s p 4120#64 = s.getMem (delta s + 458760#64) ∧
    atPad s p 4128#64 = s.getMem (delta s + 458784#64) ∧
    atPad s p 4136#64 = s.getMem (delta s + 458792#64) ∧
    atPad s p 4144#64 = s.getMem (delta s + 458816#64) ∧
    atPad s p 4152#64 = s.getMem (delta s + 458824#64) := by
  let x (i : Nat) := (pad.res.st.mem[i]?.map Prod.snd).getD (.c 0)
  have h := onWords s (atPad s p) (x 0) (x 7) (x 6) (x 5) (x 4) (x 3) (x 2) (x 1) rfl
  simp only [x, pad.res, List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.getD_some,E.eval,BinOp.eval] at h
  exact h

theorem padPayload {lf : Nat} (s : MachineState) (p : Word) (hf : lf < 1024)
    (v7 : s.getReg .x7 = BitVec.ofNat 64 lf)
    (a b c : Node) (ha : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf)) a)
    (hb : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32)) b)
    (hc : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 64)) c) :
    (padState s p).getMem 4112#64 = nodeLo0 a ∧
    (padState s p).getMem 4120#64 = nodeLo1 a ∧
    (padState s p).getMem 4128#64 = nodeLo0 b ∧
    (padState s p).getMem 4136#64 = nodeLo1 b ∧
    (padState s p).getMem 4144#64 = nodeLo0 c ∧
    (padState s p).getMem 4152#64 = nodeLo1 c := by
  obtain ⟨_,r2,r3,r4,r5,r6,r7⟩ := padRaw s p
  have e : delta s = BitVec.ofNat 64 (96*lf) := by unfold delta; rw [v7]; exact padOffset hf
  obtain ⟨a0,a1,_⟩ := ha
  obtain ⟨b0,b1,_⟩ := hb
  obtain ⟨c0,c1,_⟩ := hc
  rw [ofN] at a1 b1 c1
  change atPad s p _ = _ ∧ atPad s p _ = _ ∧ atPad s p _ = _ ∧ atPad s p _ = _ ∧ atPad s p _ = _ ∧ atPad s p _ = _
  rw [r2,r3,r4,r5,r6,r7,e]
  simp only [ofN]
  repeat' apply And.intro
  all_goals first | rw [← a0] | rw [← a1] | rw [← b0] | rw [← b1] | rw [← c0] | rw [← c1]
  all_goals congr 2 <;> omega

theorem padInput {l tree lf n : Nat} (s : MachineState) (p : Word) (hl : l < 4) (hf : lf < 1024) (hn : n < 128)
    (v6 : s.getReg .x6 = leafHdr l lf) (v7 : s.getReg .x7 = BitVec.ofNat 64 lf)
    (v18 : s.getReg .x18 = BitVec.ofNat 64 tree) (v25 : s.getReg .x25 = BitVec.ofNat 64 n)
    (a b c : Node) (ha : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf)) a)
    (hb : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32)) b)
    (hc : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 64)) c) :
    hashInput (padState s p) = wireFoldLeaf l tree lf n [a,b,c] := by
  have header := padHeader s p hl hf hn v6 v7 v25 a b c ha hb hc
  obtain ⟨w2,w3,w4,w5,w6,w7⟩ := padPayload s p hf v7 a b c ha hb hc
  have w1 : (padState s p).getMem 4104#64 = BitVec.ofNat 64 tree := by
    exact (padRaw s p).1.trans v18
  have g10 : (padState s p).getReg .x10 = ADDR_HBUF := by simp [padState, pad.res, RegFile.get, E.eval, ADDR_HBUF]
  have g11 : (padState s p).getReg .x11 = 64#64 := by simp [padState, pad.res, RegFile.get, E.eval]
  unfold wireFoldLeaf wireCircuit
  apply hashInput_eq_mkQuery _ ADDR_HBUF 1 le_rfl _ g10 g11 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact header
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact w5
  · exact w6
  · exact w7

theorem padCode (hb : SrShared image b) :
    CodeAt image (padPC b) (kgPadCode.take 35) := by
  have H := hb.pad
  unfold padPC
  rcases hb.site with site | site <;> rw [site] at H ⊢ <;> have h := CodeAt.sub H 0 35 (by decide) <;> rw [Nat.mul_zero, BitVec.add_zero] at h <;> exact h

theorem hashOut (hb : SrShared image b) (s : MachineState) (p : s.pc = ad (padPC b) 34)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = ADDR_HBUF)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT)
    (q : Query) (one : q.blocks = 1) (hq : hashInput s = q) :
    AmtSafe image s (hQuery q) 19 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000,0x1060)] s t := by
  have hf : fetch image s = some (.base .ECALL) :=
    (CodeAt.fetch_at (padCode hb) 34 0x00000073#32 rfl s p).trans decode_ecall
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)
  refine (SafeSimRun.then_steps_var (M := 14) (SafeSimRun.of_hash hf h5 hv
    ⟨Or.inl (by rw [h10, h11]; decide), Or.inl (by rw [h12]; decide)⟩ hq) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro _ a _ ⟨rfl,rfl⟩ _
  have pj : (writeHash s a).pc = ad (padPC b) 35 := by rw [writeHash_pc,p]; exact adAdd _ 34 1
  have j := jumpOut hb _ pj
  have hw := writeHash_getMem_words s a
  rw [h12] at hw
  obtain ⟨t,z,pc,x,y,w,k,m⟩ := eitherHout hb.hout ((writeHash s a).setPC (ad b 643)) rfl
    (by rw [MachineState.getReg_setPC, writeHash_getReg, h12]) a
    (by rw [MachineState.getMem_setPC]; exact hw.1) (by rw [MachineState.getMem_setPC]; exact hw.2.1)
    (by rw [MachineState.getMem_setPC]; exact hw.2.2.1)
  rw [one]
  refine ⟨_,_,_,le_rfl,j.trans z,19,le_rfl,by decide,by decide,rfl,?_,x,y,?_,?_,?_⟩
  · rw [pc,MachineState.getReg_setPC,writeHash_getReg]
  · exact w.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)])
  · intro r hr
    rw [k r (fun h => hr ((by decide : ∀ r ∈ houtNodeC1Clob, r ∈ hCl) r h)), MachineState.getReg_setPC,writeHash_getReg]
  · intro x hx
    have h := hx (0x1000,0x1060) (by simp)
    rw [m,MachineState.getMem_setPC,writeHash_getMem_ne s a x]
    all_goals (rw [h12]; intro eq; have := congrArg BitVec.toNat eq; simp [ADDR_HOUT] at this; omega)

theorem padSteps (hb : SrShared image b) (s : MachineState) (p : s.pc = padPC b)
    {lf : Nat} (hf : lf < 1024) (v7 : s.getReg .x7 = BitVec.ofNat 64 lf) :
    SafeSteps image s 34 34 (padState s (ad (padPC b) 34)) := by
  have c := CodeAt.sub (padCode hb) 0 34 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero] at c
  have z := symRun_safe_reloc pad rfl c s p (padObl s hf v7)
  rw [show pad.res.pc.eval s + (padPC b - 4096#64) = ad (padPC b) 34 from bv_reloc_eq _ 4232#64 _ rfl] at z
  exact z

theorem padRun (hb : SrShared image b) {l tree lf n : Nat} (s : MachineState) (p : s.pc = padPC b)
    (hl : l < 4) (hf : lf < 1024) (hn : n < 128)
    (v6 : s.getReg .x6 = leafHdr l lf) (v7 : s.getReg .x7 = BitVec.ofNat 64 lf)
    (v18 : s.getReg .x18 = BitVec.ofNat 64 tree) (v25 : s.getReg .x25 = BitVec.ofNat 64 n)
    (ts : List Node) (size : ts.length = 3)
    (stg : ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32*j)) (ts.getD j 0)) :
    AmtSafe image s (hQuery (wireFoldLeaf l tree lf n ts)) 53 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000,0x1060)] s t := by
  let z := ad (padPC b) 34
  have q : hashInput (padState s z) = wireFoldLeaf l tree lf n ts := by
    have a := stg 0 (by decide)
    have d := stg 1 (by decide)
    have c := stg 2 (by decide)
    rcases ts with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | ⟨r,rs⟩⟩⟩⟩ <;> simp at size
    exact padInput s z hl hf hn v6 v7 v18 v25 x y w a d c
  have g : RegsPreserved hCl s (padState s z) := SymState.regsPreserved (st := pad.res.st) rfl s z
  have H := hashOut hb (padState s z) rfl rfl rfl rfl rfl _ rfl q
  refine AmtSafe.steps (k1 := 34) (K := 19) (padSteps hb s p hf v7) le_rfl le_rfl (H.mono le_rfl ?_)
  rintro t a _ m _ ⟨hm,pc,v,w,h,r,k⟩
  exact ⟨hm, pc.trans (by rw [g _ (by decide)]),v,w,h,g.trans r (fun _ h => h) (fun _ h => h),
    fun a ha => (k a ha).trans (padFrame s z a ha)⟩

/-- **`ms_htip`** (`tipP`): nonce `n` in s9. -/
theorem sharedTip (hb : SrShared image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 396) (hE : Env T s) {i n : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0)
    (hd : i.log2 < 2 + T.extra) (hat : AtN T s i) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) {q : Node → Node → Query} (hq : TipAsk T i n q) :
    AmtSafe image s (hQuery (q (T.inp i).1 (T.inp i).2)) 66 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t := by
  obtain ⟨few,l,tree,x,lf,hl,hn,hx,hx2,hw,idx,hf,size,query⟩ := hq
  obtain ⟨u,⟨m,k,hm,hk,pre⟩,pc,regs,mem,v6,v7⟩ :=
    dispatch hb hT s hpc hE hi hi2 hat few hl hx hw idx
  have P := padRun (lf := lf) hb u pc hl (by have := hT.tip0; omega) hn v6 v7
    ((regs _ (by decide)).trans (hE.s2.trans hx2)) ((regs _ (by decide)).trans h25)
    _ size (fun j hj => by
      have := hE.inp few lf hf j hj
      unfold NodeAt at this ⊢
      simpa only [mem] using this)
  rw [query]
  refine AmtSafe.steps (k1 := 13) (K := 53) pre (by omega) hk (P.mono le_rfl ?_)
  rintro t a _ m _ ⟨hm,p,x,y,z,g,f⟩
  exact ⟨hm,p.trans (by rw [regs _ (by decide)]),x,y,z,regs.trans g (fun _ h => h) (fun _ h => h),
    fun a ha => (f a (fun r hr => ha r (by
      simp only [List.mem_singleton] at hr; subst r; simp))).trans (mem a)⟩

theorem htip_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 396) (hE : Env T s) {i n : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0)
    (hd : i.log2 < 2 + T.extra) (hat : AtN T s i) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) {q : Node → Node → Query} (hq : TipAsk T i n q) :
    AmtSafe image s (hQuery (q (T.inp i).1 (T.inp i).2)) 66 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t :=
  sharedTip hb.toSrShared hT s hpc hE hi hi2 hd hat h25 hq

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyHash

section E1SrLazy

/-!
# Tree search, part 4: the lazy phase is `fillP`

`PutS` (`m1_put` to `m1_look` of the parent) and `PairS` (`m1_pair` to `m1_put`) are the two pieces without control flow. `next_spec` is the induction over the tree.

**Changed 01:08:** in `PutS`, `Same` also keeps the state words 1 to 3 of the child. **Changed 01:06:** `PutS` and `PairS` end with one more part, `Keep T s t`. `LazyTop` (SrTop) needs it: `Env` says nothing about x3 and x4, `Same` nothing about addresses
from `MEMORY_BYTES` on.

**Budget.** `rem` is the number of entries that a subtree can still make, `pot` their own cycles: `cT` for a nonce node, `cJ` for a join, as in `bound.py` (210, 260). Of
these, `cP` (`m1_put`, and the `m1_look` that led to the node) are spent by the parent. A failed way down costs at most `fz`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace Z

/-! ### Budget -/

def rem : Tr → PSt → Nat
  | .tip r, .tip es => r - es.length
  | .join _ n tl tr, .join es l r _ _ => (n - es.length) + rem tl l + rem tr r
  | _, _ => 0
def fz : Tr → Nat
  | .tip _ => 6
  | .join _ _ l r => 27 + max (fz l) (fz r)
/-- `m1_put` with its routines, and the `m1_look` before. -/
abbrev cP : Nat := 130 + 8
abbrev cT : Nat := 210
/-- The signer takes three extra instructions on each HT join. -/
abbrev cJ : Nat → Nat | 0 => 260 | _ + 1 => 263
def pot : Tr → PSt → Nat
  | .tip r, .tip es => cT * (r - es.length)
  | .join _ n tl tr, .join es l r _ _ => cJ 0 * (n - es.length) + pot tl l + pot tr r
  | _, _ => 0

/-! ### The two pieces -/

/-- An entry in a0, a1, a2. -/
def ERegs (s : MachineState) (e : PEnt) : Prop :=
  s.getReg .x10 = nodeLo0 e.v ∧ s.getReg .x11 = nodeLo1 e.v ∧ nodeHiBit e.v = 0 ∧ s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri) ∧ e.li < 2 ^ 16 ∧ e.ri < 2 ^ 16

/-- Same memory except scratch and the addresses in `A`. -/
def Same (T : Tab) (A : Nat → Prop) (s t : MachineState) : Prop := ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ A a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

/-- The registers of the caller apart from those that `ms_search` saves, and all memory outside the search. -/
def Keep (T : Tab) (s t : MachineState) : Prop :=
  RegsPreserved S2795.Machine.Specs.allClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)] s t

/-- `m1_put` at the child `i` of `p` that half-step `st` of `p` reads, to `m1_look` at `p`. `es`: entries of `i`, all linked; `ds`: entries of the sibling, all linked. -/
def PutS (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (s : MachineState) (p st n : Nat) (e : PEnt) (es ds : List PEnt), s.pc = ad b 63 → Env T s → 1 ≤ p → p < T.tip0 →
    AtS T s (2 * p + st % 2) es.length → ERegs s e → es.length < T.room (2 * p + st % 2) → es.length = st / 2 → ds.length = (st + 1) / 2 →
    NodeL T s (2 * p + st % 2) es.length es → NodeL T s (2 * p + (st + 1) % 2) ds.length ds →
    s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st →
    ∃ t m k, m ≤ 130 ∧ k ≤ 130 ∧ SafeSteps image s m k t ∧ t.pc = ad b 48 ∧ Env T t ∧ AtS T t p n ∧
      NodeL T t (2 * p + st % 2) (es.length + 1) (es ++ [e]) ∧ t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt T t p (st + 1) (if st % 2 = 0 then newP (T.bt (2 * p)) (es ++ [e]) ds st else newP (T.bt (2 * p)) ds (es ++ [e]) st) ∧
      Same T (fun a => (Own T (2 * p + st % 2) a ∧ ¬ (Tab.sa (2 * p + st % 2) + 8 ≤ a ∧ a < Tab.sa (2 * p + st % 2) + 32)) ∨ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32)) s t ∧ Keep T s t

/-- `m1_pair` at node `i` (not the root) with the pair `p` first, to `m1_put`. -/
def PairS (δ : Nat) (image : Image) (b : Word) (T : Tab) (c : Ctx) : Prop :=
  ∀ (s : MachineState) (i st n k x : Nat) (p : Nat × Nat) (q : List (Nat × Nat)) (l r : PSt), s.pc = ad b 56 → Env T s → T.Nd i → i < T.tip0 → AtS T s i n →
    IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
    EntsAt s (T.eb (2 * i)) l.es → EntsAt s (T.eb (2 * i + 1)) r.es → l.es.length ≤ T.room (2 * i) → r.es.length ≤ T.room (2 * i + 1) →
    p.1 < l.es.length → p.2 < r.es.length →
    AmtSafe image s (askP c k x l r p) (101 + δ) fun t e _ m => m = 1 ∧ t.pc = ad b 63 ∧ Env T t ∧ AtS T t i n ∧ ERegs t e ∧ e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i st q ∧
      Same T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t ∧ Keep T s t

end Z

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrLazy

section E1SrLazyBlk

/-! # Tree search, part 4: the control blocks `m1_ask`, `m1_look`, `m1_tip` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l1 := symRun {} ((CODE_ms_search.drop 42).take 4) 0x1000#64 9
shrincs_block l2 := symRun {} ((CODE_ms_search.drop 47).take 1) 0x1000#64 9
shrincs_block l3 := symRun {} ((CODE_ms_search.drop 48).take 2) 0x1000#64 9
shrincs_block l4 := symRun {} ((CODE_ms_search.drop 50).take 6) 0x1000#64 9
shrincs_block l5 := symRun {} ((CODE_ms_search.drop 61).take 1) 0x1000#64 9

variable {image : Image} {b : Word} {T : Tab} {c : Ctx} {s : MachineState}

/-- SafeSteps that change only the registers `cl` (none of `Env`) and no memory. -/
theorem Env.keepZ {t : MachineState} (h : Env T s) (hr : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] s t) (hm : ∀ a, t.getMem a = s.getMem a) : Env T t :=
  ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => (hm _).trans (h.tab d hd k hk), fun few i hi j hj => by
      have := h.inp few i hi j hj
      unfold ShrincsGolfCandidate.S2795.Machine.MemPreds.NodeAt at this ⊢
      simpa only [hm] using this⟩

/-- Code shared by both branches of the signer and by keygen before
the pick dispatch. No condition on the flag in register 23. -/
structure LazyCode (image : Image) (b : Word) : Prop extends SrShared image b where
  search : SearchAt image b (CODE_ms_search.take 101)

theorem lazyCode {δ : Nat} (h : WalkAt image b T δ) : LazyCode image b :=
  ⟨h.toSrShared,h.search⟩

theorem signCode (h : SrAtSign image sgB) : LazyCode image sgB :=
  ⟨h.toSrShared, h.search.cut62⟩

/-- `m1_ask`, first part: s8, s9, and the branch at a nonce node. -/
theorem ask_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 42) (hE : Env T s) {i n : Nat} (hi : i < 2 * T.tip0) (hA : AtN T s i)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n) :
    ∃ t, SafeSteps image s 4 4 t ∧ t.pc = ad b (if T.tip0 ≤ i then 61 else 46) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e5 : s.getReg .x22 + s.getReg .x8 <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1]
    change _ + BitVec.ofNat 64 i <<< (5 : Nat) = _
    rw [bv_shl_ofNat_eq i 5 (by decide) (by omega), bv_ofNat_add]; unfold Tab.sa; congr 1; omega
  have a := symRun_safe_reloc l1 rfl (hb.search.sub 42 4 (by decide)) s hpc (by
    simp only [Result.obligsSafe, l1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e5, BitVec.add_zero]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega) (Or.inl (by unfold Tab.sa; omega)))
  have r := SymState.regsPreserved (st := l1.res.st) (clob := [.x5, .x24, .x25]) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l1.res.st) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1, (r _ (by decide)).trans hA.2⟩, ?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]
    dsimp only [l1.res, E.eval, CmpOp.eval]
    refine pcT ?_ rfl rfl
    rw [hE.s4, hA.1, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5]
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5, hn]

/-- `m1_ask`, the limit of a join. -/
theorem cap_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 46) (hE : Env T s) {i n : Nat} (hi : T.Nd i) (hi' : i < T.tip0) (hA : AtS T s i n) (hn : n ≤ T.room i) :
    ∃ t, Run image s t 15 ∧ t.pc = ad b (if T.cap i ≤ n then 116 else 48) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e2 : s.getReg .x9 + 16#64 = BitVec.ofNat 64 (T.row i + 8 * 2) := by rw [hA.1.2]; exact bv_ofNat_add _ _
  have g := hT.tip0
  have H := hT.cap i hi
  obtain ⟨u,hu,mu,x6⟩ := Row.loadCallS (i := 46) hb.search rfl rfl (Row.capHop hb.toSrShared)
    (by unfold ad; rw [BitVec.add_assoc]; rfl) (Row.cap6 hb.fix) hpc (by rw [e2]; exact rowOk hT hi (k := 2) (by decide))
  rw [hE.s4,hA.1.1,tn (by unfold MEMORY_BYTES; omega),tn (by unfold MEMORY_BYTES; omega),e2,rowW hT hE hi (by decide)] at x6
  change u.getReg .x6 = T.capW i at x6
  rw [H.1] at x6
  have a := symRun_safe_reloc l2 rfl (hb.search.sub 47 1 (by decide)) u hu.pc trivial
  generalize eqz : l2.res.pc.eval u + _ = z at a
  have r : RegsPreserved [.x1,.x6] s (l2.res.st.toState u z) :=
    hu.regs.trans (SymState.regsPreserved (st := l2.res.st) (clob := []) rfl u z) (by decide) (by decide)
  have m : ∀ a, (l2.res.st.toState u z).getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil (st := l2.res.st) rfl u z a).trans (mu a)
  refine ⟨_, Row.seq hu.run (m := 1) ⟨1,1,le_rfl,le_rfl,a⟩, ?_, Env.keepZ hE (r.mono (by decide)) m,
    ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc, ← eqz]
  dsimp only [l2.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcT ?_ rfl rfl
  have : T.room i = 2 * T.cap i := if_pos hi'
  rw [x6, hu.keep .x25, hA.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega

/-- `m1_tip`, the limit of a nonce node. -/
theorem tip_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 61) (hE : Env T s) {i n : Nat} (hA : AtS T s i n) (hn : n ≤ T.R) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = ad b (if T.R ≤ n then 116 else 62) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := hT.R
  have a := symRun_safe_reloc l5 rfl (hb.search.sub 61 1 (by decide)) s hpc trivial
  have r := SymState.regsPreserved (st := l5.res.st) (clob := []) rfl s (l5.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l5.res.st) rfl s (l5.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l5.res, E.eval, CmpOp.eval]
  refine pcT ?_ rfl rfl
  rw [hE.s5, hA.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega

/-- `m1_look`: does a pair wait? -/
theorem look_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 48) (hE : Env T s) {i n h : Nat} (hi : i < 2 * T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 h) (hh : h < 2 ^ 64) :
    ∃ t, SafeSteps image s 2 2 t ∧ t.pc = ad b (if h = 0 then 50 else 56) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (Tab.sa i + 24) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_safe_reloc l3 rfl (hb.search.sub 48 2 (by decide)) s hpc (by
    simp only [Result.obligsSafe, l3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega) (Or.inl (by unfold Tab.sa; omega)))
  have r := SymState.regsPreserved (st := l3.res.st) (clob := [.x7]) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l3.res.st) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l3.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcF ?_ rfl rfl
  rw [e2, hw, cN, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]; rfl

/-- `m1_look`, the way down: left and right child in turn. -/
theorem down_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 50) (hE : Env T s) {i n st : Nat} (h1 : 1 ≤ i) (hi : i < T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) :
    ∃ t, SafeSteps image s 6 6 t ∧ t.pc = ad b 42 ∧ Env T t ∧ AtN T t (2 * i + st % 2) ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_safe_reloc l4 rfl (hb.search.sub 50 6 (by decide)) s hpc (by
    simp only [Result.obligsSafe, l4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega) (Or.inl (by unfold Tab.sa; omega)))
  have r := SymState.regsPreserved (st := l4.res.st) (clob := [.x5, .x8, .x9]) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l4.res.st) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]; exact bv_reloc_off b _ 0xfe0#64 _ rfl
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, e2, hw, hA.1.1]
    change BitVec.ofNat 64 i <<< (1 : Nat) + (BitVec.ofNat 64 st &&& 1#64) = _
    rw [bv_shl_ofNat_eq i 1 (by decide) (by omega), show BitVec.ofNat 64 st &&& 1#64 = BitVec.ofNat 64 (st % 2) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega, bv_ofNat_add]
    congr 1; omega
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, hA.1.2]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
    unfold Tab.row
    rw [show (2 * i + st % 2).log2 = i.log2 + 1 from by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega]
    congr 1

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyBlk

section E1SrLazyTree

/-!
# Tree search, part 4: the induction over the tree

`NextOK`: from `m1_ask` at a node, `nextP` ends at `m1_put` with the new entry in registers, or at `m2_start`. `FillOK`: from `m1_look` at a join, `fillP` ends at `m1_pair`
or at `m2_start`. An entry costs at most `cJ` own cycles; `cP` of them are spent by the parent. A failed way down costs at most `fz`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Pure part -/

/-- Entries that a subtree has, and that it can have in the lazy phase. -/
def have' : PSt → Nat
  | .tip es => es.length
  | .join es l r _ _ => es.length + have' l + have' r
def push (e : PEnt) : PSt → PSt
  | .tip es => .tip (es ++ [e])
  | .join es l r s q => .join (es ++ [e]) l r s q
/-- The indices of a new entry. -/
def EOk (e : PEnt) : PSt → Prop
  | .tip _ => e.li = 0 ∧ e.ri = 0
  | .join _ l r _ _ => e.li < l.es.length ∧ e.ri < r.es.length

theorem push_es (e : PEnt) (st : PSt) : (push e st).es = st.es ++ [e] := by cases st <;> rfl
theorem push_have (e : PEnt) (st : PSt) : have' (push e st) = have' st + 1 := by cases st <;> simp [push, have']; omega

theorem Even.capZ {t : Tr} {st : PSt} (h : Even t st) : st.es.length ≤ t.cap := by cases t <;> cases st <;> first | exact h.elim | exact h | exact h.1
theorem Even.mostZ : ∀ {t : Tr} {st : PSt}, Even t st → have' st ≤ most t
  | .tip _, .tip _, h => h
  | .join .., .join .., h => by
      have h1 := Even.mostZ h.2.2.2.1
      have h2 := Even.mostZ h.2.2.2.2
      have := h.1
      simp only [have', most]; omega
  | .tip _, .join .., h => h.elim
  | .join .., .tip _, h => h.elim

/-- A full list makes no entry. -/
theorem next_full {t : Tr} {k x : Nat} {st : PSt} (h : Even t st) (hf : t.cap ≤ st.es.length) : nextP c t k x st = pure (false, st) := by
  cases t <;> cases st
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]
  · exact h.elim
  · exact h.elim
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]

/-! ### Memory -/

/-- The memory of the subtree of `i`. -/
def SubO (T : Tab) (i a : Nat) : Prop := ∃ j, Sub i j ∧ j < 2 * T.tip0 ∧ Own T j a

theorem Same.trans {A : Nat → Prop} {s t u : MachineState} (h : Same T A s t) (h' : Same T A t u) : Same T A s u := fun a ha h1 h2 => (h' a ha h1 h2).trans (h a ha h1 h2)
theorem Same.mono {A B : Nat → Prop} {s t : MachineState} (h : Same T A s t) (hA : ∀ a, A a → B a) : Same T B s t := fun a ha h1 h2 => h a ha h1 fun h3 => h2 (hA a h3)
theorem Same.of_eq {A : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : Same T A s t := fun _ _ _ _ => h _
theorem Same.own (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (h : Same T A s t) {j : Nat} (hj : j < 2 * T.tip0) {a : Nat} (ho : Own T j a) (hA : ¬ A a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h a (own_scrZ hT hj ho).2 (own_scrZ hT hj ho).1 hA

theorem Keep.trans {s t u : MachineState} (h : Keep T s t) (h' : Keep T t u) : Keep T s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) (fun _ h => h), fun a ha => (h'.2 a ha).trans (h.2 a ha)⟩
theorem Keep.of_eq {s t : MachineState} (h : RegsPreserved allClob s t) (h' : ∀ a, t.getMem a = s.getMem a) : Keep T s t := ⟨h, fun a _ => h' a⟩

/-- A node that is not in the subtree of `i` has no address there. -/
theorem SubO.not (hT : TabOK T) {i j a : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 2 * T.tip0) (ho : Own T j a) (h : ¬ Sub i j) : ¬ SubO T i a := fun ⟨k, h1, h2, h3⟩ =>
  h (hT.sep k j a (hi.trans h1.geZ) h2 hj hj' h3 ho ▸ h1)

/-! ### The statements -/

structure Inv (T : Tab) (i : Nat) (s u : MachineState) : Prop where
  env : Env T u
  keep : Keep T s u
  same : Same T (SubO T i) s u

def NextPost (δ : Nat) (b : Word) (T : Tab) (t : Tr) (i : Nat) (st : PSt) (s u : MachineState) (y : Bool × PSt) (κ m : Nat) : Prop :=
  Inv T i s u ∧ Even t y.2 ∧ m + have' st = have' y.2 ∧
  if y.1 = true then κ + cP ≤ cJ δ * m ∧ ∃ st0 e, y.2 = push e st0 ∧ st0.es.length = st.es.length ∧ st.es.length < t.cap ∧ u.pc = ad b 63 ∧ AtS T u i st.es.length ∧ ERegs u e ∧
    EOk e st0 ∧ LazyAt T u t i st.es.length st0
  else κ ≤ cJ δ * m + fz t ∧ u.pc = ad b 116 ∧ y.2.es.length = st.es.length ∧ LazyAt T u t i st.es.length y.2

def NextOK (δ : Nat) (image : Image) (b : Word) (T : Tab) (c : Ctx) (t : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (st : PSt), s.pc = ad b 42 → Env T s → AtN T s i → LazyAt T s t i st.es.length st → Even t st →
    AmtSafe image s (nextP c t k x st) (cJ δ * (most t - have' st) + fz t) (NextPost δ b T t i st s)

def FillPost (δ : Nat) (b : Word) (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s u : MachineState) (y : Bool × HalfP) (κ m : Nat) : Prop :=
  Inv T i s u ∧ HalfOK T β n tl tr i rd es y.2 u ∧ m + have' h.l + have' h.r = have' y.2.l + have' y.2.r ∧
  if y.1 = true then κ ≤ cJ δ * m + 2 ∧ u.pc = ad b 56 ∧ y.2.q ≠ [] ∧ AtJ T u i es.length
  else κ ≤ cJ δ * m + 8 + max (fz tl) (fz tr) ∧ u.pc = ad b 116 ∧ y.2.q = []

def FillOK (δ : Nat) (image : Image) (b : Word) (T : Tab) (c : Ctx) (β n : Nat) (tl tr : Tr) (i k x rd : Nat) (es : List PEnt) (fuel : Nat) (h : HalfP) : Prop :=
  ∀ s : MachineState, s.pc = ad b 48 → Env T s → AtJ T s i es.length → HalfOK T β n tl tr i rd es h s →
    AmtSafe image s (fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) fuel h)
      (cJ δ * (most tl + most tr - (have' h.l + have' h.r)) + 8 + max (fz tl) (fz tr)) (FillPost δ b T β n tl tr i rd es h s)

/-! ### One entry goes to the parent -/

/-- The child after `m1_put`. -/
theorem lazy_push (hT : TabOK T) {u v : MachineState} {t : Tr} {i k x : Nat} {st0 : PSt} {e : PEnt} (hF : Fits T c t i k x) (hi : 2 ≤ i)
    (h : LazyAt T u t i st0.es.length st0) (he : EOk e st0) (hc : st0.es.length < t.cap) (hN : NodeL T v i (st0.es.length + 1) (st0.es ++ [e]))
    (hw : ∀ a, Tab.sa i + 8 ≤ a → a < Tab.sa i + 32 → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a))
    (hm : ∀ j, Sub i j → j ≠ i → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a)) :
    LazyAt T v t i (st0.es.length + 1) (push e st0) := by
  cases t with
  | tip r =>
    cases st0 with
    | join => exact h.elim
    | tip es =>
      refine ⟨hN, by simpa [PSt.es, Tr.cap] using hc, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact h.2.2 y hy
      · rw [List.mem_singleton.mp hy]; exact he
  | join β n tl tr =>
    cases st0 with
    | tip => exact h.elim
    | join es l r st q =>
      obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
      obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
      have sl : ∀ j, Sub (2 * i) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 0) (by omega) hj, by have := hj.geZ; omega⟩
      have sr : ∀ j, Sub (2 * i + 1) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 1) (by omega) hj, by have := hj.geZ; omega⟩
      have n6 := h6.nodeZ (by omega)
      have n7 := h7.nodeZ (by omega)
      refine ⟨fun _ => hN, (hw _ (by omega) (by omega)).trans h2, h3.frameZ h5 hw ?_ ?_, fun y hy => ?_, h5, ?_, ?_⟩
      · exact fun j hj => hm (2 * i) (sl _ (Sub.reflZ _)).1 (by omega) f6.ltZ _ (Or.inr ⟨⟨by omega, f6.ltZ⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
      · exact fun j hj => hm (2 * i + 1) (sr _ (Sub.reflZ _)).1 (by omega) f7.ltZ _ (Or.inr ⟨⟨by omega, f7.ltZ⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
      · rcases List.mem_append.mp hy with hy | hy
        · exact h4 y hy
        · rw [List.mem_singleton.mp hy]; exact he
      · exact LazyAt.frameZ hT f6 (by omega) (fun j hj => hm j (sl j hj).1 (sl j hj).2) h6
      · exact LazyAt.frameZ hT f7 (by omega) (fun j hj => hm j (sr j hj).1 (sr j hj).2) h7

theorem cap_room (hT : TabOK T) {t : Tr} {i k x : Nat} (hF : Fits T c t i k x) (hi : 2 ≤ i) : t.cap ≤ T.room i := by
  cases t with
  | tip r => rw [Tab.room, if_neg (by have := hF.1; omega)]; exact hF.2.2.1.le
  | join β n l r => rw [Tab.room, if_pos hF.2.1]; have := (hF.2.2.1 (by omega)).1; simp only [Tr.cap]; omega

/-! ### The loop -/

/-- `NodeL` does not depend on the state words 1 to 3. -/
theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.NodeL.frameW (hT : TabOK T) {s t : MachineState} {i rd : Nat} {es : List PEnt} (hi : T.Nd i)
    (hm : ∀ a, Own T i a → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (h : NodeL T s i rd es) : NodeL T t i rd es := by
  have hr := h.room
  have h0 := hT.tip0.2
  have hi2 := hi.2
  have g1 := hT.eb i hi
  have g2 := hT.lb i hi
  have he : ∀ j < es.length, ∀ z < 24, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩) (by unfold Tab.sa; omega)
  have hl : ∀ j < es.length, lw t (T.eb i) j = lw s (T.eb i) j := fun j hj => by unfold lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, fld f t (T.eb i) j = fld f s (T.eb i) j := fun f j hj => by unfold fld; rw [hl j hj]
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩) (by omega)).trans h.cnt, hr, h.le, fun j hj => ?_, fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · obtain ⟨h1, h2⟩ := h.bk x hx
    exact ⟨(hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩) (by unfold Tab.sa; omega)).trans h1, Chain.frameZ (fun j hj => he j hj 16 (by omega)) _
      (fun j hj => lt_of_lt_of_le (List.mem_range.mp (List.mem_of_mem_filter hj)) h.le) h2⟩

/-- One turn of `fillP`. -/
theorem fill_step {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hPut : PutS image b T) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : Fits T c (.join β n tl tr) i k x)
    (hL : NextOK δ image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK δ image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) (fuel : Nat) (h : HalfP)
    (hIH : ∀ h' : HalfP, h'.s = h.s + 1 → FillOK δ image b T c β n tl tr i k x rd es fuel h') : FillOK δ image b T c β n tl tr i k x rd es (fuel + 1) h := by
  intro s hpc hE ⟨n', hA, hn'⟩ H
  obtain ⟨z1, z2, ⟨e0', ps, w0, w1, w2, w3⟩, z4, z5, z6, z7⟩ := H.lazy
  obtain ⟨i1, i2, _, f4, _, fl, fr⟩ := hF
  have hll := H.ll
  have hlr := H.lr
  have ml := Even.mostZ H.el
  have mr := Even.mostZ H.er
  have il := fl.ltZ
  have ir := fr.ltZ
  have zl : LazyAt T s tl (2 * i) h.l.es.length h.l := by rwa [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega] at z6
  have zr : LazyAt T s tr (2 * i + 1) h.r.es.length h.r := by rwa [show min (h.s / 2) h.r.es.length = h.r.es.length by omega] at z7
  have rl := (zl.nodeZ (by omega)).room
  have rr := (zr.nodeZ (by omega)).room
  have cl := (hT.cap (2 * i) ⟨by omega, il⟩).2.2
  have cr := (hT.cap (2 * i + 1) ⟨by omega, ir⟩).2.2
  set B := cJ δ * (most tl + most tr - (have' h.l + have' h.r)) with hB
  have hh : hd1 ps < 2 ^ 64 := by
    cases ps with
    | nil => decide
    | cons j ps =>
      have := z5 _ (by rw [w0]; exact List.mem_cons_self)
      simp only [hd1]
      split_ifs at this <;> dsimp only at this <;> omega
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := look_blk (lazyCode hb) hT hpc hE (by omega) hA w2 hh
  cases ps with
  | cons j ps =>
    have hq : h.q ≠ [] := by rw [w0]; simp
    rw [fillP, if_pos (by simpa using hq)]
    refine (AmtSafe.steps (k1 := 2) (K := 0) a1 le_rfl le_rfl (AmtSafe.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨⟨E1, Keep.of_eq K1 M1, Same.of_eq M1⟩, ⟨LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨i1, i2, by assumption, f4, by assumption, fl, fr⟩ i1 (fun _ _ _ _ _ => M1 _) H.lazy, hll, hlr, H.el, H.er⟩, by dsimp only; omega, ?_⟩
    simp only [if_true]
    exact ⟨by omega, by rw [p1, if_neg (by simp [hd1])], hq, n', A1, hn'⟩
  | nil =>
    have hq : h.q = [] := w0
    obtain ⟨t2, a2, p2, E2, A2, K2', M2'⟩ := down_blk (lazyCode hb) hT (by rw [p1]; rfl) E1 i1 i2 A1 ((M1 _).trans z2)
    have M2 : ∀ a, t2.getMem a = s.getMem a := fun a => (M2' a).trans (M1 a)
    have K2 : Keep T s t2 := (Keep.of_eq K1 M1).trans (Keep.of_eq K2' M2')
    rw [fillP, if_neg (by simp [hq])]
    rcases Nat.mod_two_eq_zero_or_one h.s with hs | hs
    · -- left child
      have e0 : h.s % 2 = 0 := by omega
      have e1 : (h.s + 1) % 2 = 1 := by omega
      rw [e0] at A2
      simp only [e0, if_true]
      have F2 : LazyAt T t2 tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) (fun j _ _ a _ => M2 _) zl
      have G := hL t2 h.l p2 E2 A2 F2 H.el
      refine (AmtSafe.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega) (AmtSafe.bind G (by rcases hb.fee with rfl | rfl <;> (dsimp only [B, cJ]; omega)) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        (I.same.own hT h3 ho (SubO.not hT (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i + 1) j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
        nS j (fun h => Sub.neZ i1 h hj) ((by omega : 1 ≤ 2 * i + 1).trans hj.geZ)
      have Yu : LazyAt T u tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) nO zr
      have Iu : Inv T i s u := ⟨I.env, K2.trans I.keep, (Same.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 0) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine AmtSafe.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_, fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) l'.es.length = h.l.es.length by omega]; exact v6, by rw [show min (h.s / 2) h.r.es.length = h.r.es.length by omega]; exact Yu⟩, v5.trans H.ll, H.lr, v1, H.er⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at v3 ⊢; omega), v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have P := hPut u i h.s n2 e st0.es h.r.es v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, if_true] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := P v8 v9 (lt_of_lt_of_le v6 (cap_room hT fl (by omega))) (by omega) (by omega) (v11.nodeZ (by omega)) (Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : LazyAt T v tl (2 * i) (st0.es.length + 1) (push e st0) := lazy_push hT fl (by omega) v11 v10 v6 N3 (fun a h1 h2 =>
            S3.own hT (j := 2 * i) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i).trans h1.geZ) h3)
        have Yv : LazyAt T v tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact absurd h4.geZ (by omega)) ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hp := push_have e st0
        have mst := Even.mostZ v1
        have Iv : Inv T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i, Sub.upZ (e := 0) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨push e st0, h.r, h.s + 1, newP β (push e st0).es h.r.es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [push_es, ← f4]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega, fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv, by rw [show min ((h.s + 1) / 2) h.r.es.length = h.r.es.length by omega]; exact Yv⟩, by dsimp only; omega, by dsimp only; omega, v1, H.er⟩
        refine (AmtSafe.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP, B] at v3 ⊢; omega)) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP] at v3 j4 ⊢; omega), j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP] at v3 j4 ⊢; omega), j4.2⟩
    · -- right child
      have e0 : h.s % 2 = 1 := by omega
      have e1 : (h.s + 1) % 2 = 0 := by omega
      rw [e0] at A2
      simp only [e0, one_ne_zero, if_false]
      have F2 : LazyAt T t2 tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) (fun j _ _ a _ => M2 _) zr
      have G := hR t2 h.r p2 E2 A2 F2 H.er
      refine (AmtSafe.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega) (AmtSafe.bind G (by rcases hb.fee with rfl | rfl <;> (dsimp only [B, cJ]; omega)) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i + 1) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        (I.same.own hT h3 ho (SubO.not hT (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i) j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
        nS j (fun h => Sub.neZ i1 hj h) ((by omega : 1 ≤ 2 * i).trans hj.geZ)
      have Yu : LazyAt T u tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) nO zl
      have Iu : Inv T i s u := ⟨I.env, K2.trans I.keep, (Same.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 1) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine AmtSafe.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_, fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yu, by rw [show min (h.s / 2) l'.es.length = h.r.es.length by omega]; exact v6⟩, H.ll, v5.trans H.lr, H.el, v1⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at v3 ⊢; omega), v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have P := hPut u i h.s n2 e st0.es h.l.es v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, one_ne_zero, if_false] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := P v8 v9 (lt_of_lt_of_le v6 (cap_room hT fr (by omega))) (by omega) (by omega) (v11.nodeZ (by omega)) (Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i + 1 → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i + 1) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : LazyAt T v tr (2 * i + 1) (st0.es.length + 1) (push e st0) := lazy_push hT fr (by omega) v11 v10 v6 N3 (fun a h1 h2 =>
            S3.own hT (j := 2 * i + 1) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h3)
        have Yv : LazyAt T v tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact Sub.neZ i1 h4 (Sub.reflZ _)) ((by omega : 1 ≤ 2 * i).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i + 1) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hp := push_have e st0
        have mst := Even.mostZ v1
        have Iv : Inv T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i + 1, Sub.upZ (e := 1) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨h.l, push e st0, h.s + 1, newP β h.l.es (push e st0).es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [push_es, ← f4]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega, fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yv, by rw [show min ((h.s + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv⟩, by dsimp only; omega, by dsimp only; omega, H.el, v1⟩
        refine (AmtSafe.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP, B] at v3 ⊢; omega)) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP] at v3 j4 ⊢; omega), j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ, cP] at v3 j4 ⊢; omega), j4.2⟩

theorem fill_ok {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hPut : PutS image b T) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : Fits T c (.join β n tl tr) i k x)
    (hL : NextOK δ image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK δ image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    ∀ (fuel : Nat) (h : HalfP), tl.cap + tr.cap ≤ fuel + h.s → FillOK δ image b T c β n tl tr i k x rd es fuel h
  | 0, h, hs => by
      intro s hpc hE hA H
      have hcap : tl.cap = tr.cap := hF.2.2.2.2.1
      have h1 := Even.capZ H.el
      have h2 := Even.capZ H.er
      have h3 := H.ll
      have h4 := H.lr
      have e : fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 0 h = fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 1 h := by
        rw [fillP, fillP]
        cases hq : h.q with
        | cons p q => simp
        | nil =>
          rw [if_neg (by simp), if_pos (by omega), next_full H.el (by omega)]
          simp [← hq]
      rw [e]
      refine fill_step hb hT hPut hF hL hR 0 h (fun h' hs' s' _ _ _ H' => ?_) s hpc hE hA H
      have h1 := Even.capZ H'.el
      have h2 := Even.capZ H'.er
      have h3 := H'.ll
      have h4 := H'.lr
      omega
  | fuel + 1, h, hs => fill_step hb hT hPut hF hL hR fuel h fun h' hs' => fill_ok hb hT hPut hF hL hR fuel h' (by omega)

/-! ### A nonce node -/

theorem env_same (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (hm : Same T A s t) (hA : ∀ a, A a → 0x110000 ≤ a ∧ a < srTabHi) (h : Env T s)
    (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r) : Env T t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => ?_, ?_⟩
  · have h0 := hT.tb
    have h3 := hT.tbo (T.tb + 64 * d + 8 * k) (by omega) (by omega)
    exact (hm _ (by omega) h3.1 (fun h => by have := hA _ h; omega)).trans (h.tab d hd k hk)
  · apply h.inp.frame hT
    intro a lo up
    exact hm a (by omega) (by unfold Scr; have := hT.F; omega) (fun h => by have := hA _ h; omega)

theorem next_tip (plain : Signer.Plain c) {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) {r i k x : Nat} (hF : Fits T c (.tip r) i k x) : NextOK δ image b T c (.tip r) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | join => exact hZ.elim
  | tip es =>
  obtain ⟨f1, f2, rfl, f4, f5⟩ := hF
  have g0 := hT.tip0
  have hN := hZ.1
  have hl : es.length ≤ T.R := hV
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk (lazyCode hb) hT hpc hE f2 hA hN.cnt
  rw [if_pos f1] at p1
  obtain ⟨t2, a2, p2, E2, A2, K2, M2⟩ := tip_blk (lazyCode hb) hT p1 E1 A1 hl
  have I2 : Inv T i s t2 := ⟨E2, (Keep.of_eq K1 M1).trans (Keep.of_eq K2 M2), Same.of_eq fun a => (M2 a).trans (M1 a)⟩
  have Z2 : LazyAt T t2 (.tip T.R) i es.length (.tip es) := LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega) (fun _ _ _ _ _ => (M2 _).trans (M1 _)) hZ
  rw [nextP]
  by_cases hlt : es.length < T.R
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    unfold Signer.Plain at plain
    simp only [tipP, bind_assoc, pure_bind, f4, plain]
    obtain ⟨t3, a3, p3, r3, K3, M3⟩ := call_step_safe (callAt (i := 62) (hb.search.sub 62 1) 0 396 0x538000ef#32 _ rfl rfl (by decide) (by decide)) t2 (by rw [p2])
    have k3 : ∀ r, r ≠ .x1 → t3.getReg r = t2.getReg r := fun r hr => K3 r (by simpa using hr)
    have E3 : Env T t3 := Env.keepZ E2 (K3.mono (by decide)) M3
    have H := sharedTip hb.toSrShared hT t3 p3 E3 f1 f2 (log2_lt hT ⟨by omega, f2⟩) ⟨(k3 _ (by decide)).trans A2.1.1, (k3 _ (by decide)).trans A2.1.2⟩ ((k3 _ (by decide)).trans A2.2.2) (f5 _ hlt)
    refine (AmtSafe.steps (k1 := 6) (K := 66) ((a1.trans a2).trans a3) (by omega) (by omega) (AmtSafe.bind H le_rfl ?_)).mono (by rcases hb.fee with rfl | rfl <;> (simp only [most, have', cJ]; omega)) (fun _ _ _ _ _ h => h)
    rintro u a κ m hκ ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    have kr : ∀ r, r ∉ hCl → r ≠ .x1 → u.getReg r = t2.getReg r := fun r hr h1 => (h5 r hr).trans (k3 r h1)
    have hF' := hT.F
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have S : Same T (fun _ => False) t2 u := fun a ha hs _ => by
      rw [h6 _ (fun r hr => by
        rw [tn (by omega)]; unfold Scr at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> dsimp only <;> omega), M3]
    have Eu : Env T u := env_same hT S (fun _ h => h.elim) E2 (fun r hr => kr r ((by decide : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ hCl) r hr)
      ((by decide : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ≠ .x1) r hr))
    have Ku : Keep T t2 u := ⟨K3.trans h5 (by decide) (by decide), fun a ha => by
      rw [h6 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have q1 := ha (0x1000, 0x1060) (by simp)
        have q2 := ha (T.F + 112, T.F + 144) (by simp)
        rcases hr with rfl | rfl <;> dsimp only at q1 q2 ⊢ <;> omega), M3]⟩
    refine AmtSafe.pure ⟨⟨Eu, I2.keep.trans Ku, I2.same.trans (S.mono fun _ h => h.elim)⟩, by simpa [Even] using hlt, by simp [have']; omega, ?_⟩
    simp only [if_true]
    refine ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cP, cJ]; omega), .tip es, ⟨merkleNodeOf a, 0, 0, 0⟩, rfl, rfl, hlt, ?_, ?_, ?_, ⟨rfl, rfl⟩, ?_⟩
    · rw [h1, r3]; exact adad b 62 1
    · exact ⟨⟨(kr _ (by decide) (by decide)).trans A2.1.1, (kr _ (by decide) (by decide)).trans A2.1.2⟩, (kr _ (by decide) (by decide)).trans A2.2.1, (kr _ (by decide) (by decide)).trans A2.2.2⟩
    · exact ⟨h2, h3, merkle_hiBit_zero (inMerkle_merkleNodeOf a), h4, Nat.two_pow_pos 16, Nat.two_pow_pos 16⟩
    · exact LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega) (fun j _ h2 a ho => S.own hT h2 ho id) Z2
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (AmtSafe.steps (k1 := 5) (K := 0) (a1.trans a2) (by omega) (by omega) (AmtSafe.pure ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨I2, hV, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [fz]; omega, p2, trivial, Z2⟩

/-! ### A join, and the induction -/

theorem next_join {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hPut : PutS image b T) (hPair : PairS δ image b T c) {β n : Nat} {tl tr : Tr} {i k x : Nat} (hF : Fits T c (.join β n tl tr) i k x) (hi : 2 ≤ i)
    (hL : NextOK δ image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK δ image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) : NextOK δ image b T c (.join β n tl tr) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | tip => exact hZ.elim
  | join es l r hs q =>
  have hF' := hF
  obtain ⟨_, f2, f3, _, _, fl, fr⟩ := hF
  obtain ⟨f3, f3'⟩ := f3 (by omega)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hV
  have hN := hZ.1 (by omega)
  have ml := Even.mostZ v4
  have mr := Even.mostZ v5
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk (lazyCode hb) hT hpc hE (by omega) hA hN.cnt
  rw [if_neg (by omega)] at p1
  obtain ⟨t2, ⟨n2,k2,hn2,hk2,a2⟩, p2, E2, A2, K2, M2⟩ := cap_blk (lazyCode hb) hT p1 E1 ⟨hi, by omega⟩ f2 A1 hN.room
  have I2 : Inv T i s t2 := ⟨E2, (Keep.of_eq K1 M1).trans (Keep.of_eq K2 M2), Same.of_eq fun a => (M2 a).trans (M1 a)⟩
  have Z2 : LazyAt T t2 (.join β n tl tr) i es.length (.join es l r hs q) := LazyAt.frameZ hT hF' (by omega) (fun _ _ _ _ _ => (M2 _).trans (M1 _)) hZ
  rw [nextP]
  by_cases hlt : es.length < n
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    have G := fill_ok hb hT hPut hF' hL hR (rd := es.length) (es := es) (tl.cap + tr.cap) ⟨l, r, hs, q⟩ (by omega) t2 p2 E2 ⟨_, A2, fun _ => rfl⟩ ⟨Z2, v2, v3, v4, v5⟩
    dsimp only at G
    refine (AmtSafe.steps (k1 := 19) (K := cJ δ * (most (.join β n tl tr) - have' (.join es l r hs q)) + 8 + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega)
      (AmtSafe.bind G (by rcases hb.fee with rfl | rfl <;> (simp only [most, have', cJ]; omega)) ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    rintro u ⟨ok, h⟩ κ m hκ ⟨I, H, u1, u2⟩
    dsimp only at H u1 u2 ⊢
    have Iu : Inv T i s u := ⟨I.env, I2.keep.trans I.keep, I2.same.trans I.same⟩
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at u2 ⊢
      refine AmtSafe.pure ⟨Iu, ⟨v1, H.ll, H.lr, H.el, H.er⟩, by simp only [have']; omega, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      exact ⟨by rcases hb.fee with rfl | rfl <;> (simp only [fz, cJ] at u2 ⊢; omega), u2.2.1, rfl, H.lazy⟩
    | true =>
      simp only [if_true] at u2
      obtain ⟨u2, u3, u4, n', u5, u6⟩ := u2
      obtain rfl := u6 (by omega)
      obtain ⟨hl, hr, hs', hq⟩ := h
      cases hq with
      | nil => exact absurd rfl u4
      | cons p q' =>
      dsimp only at H u1 ⊢
      obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := H.lazy
      have n6 := z6.nodeZ (by omega)
      have n7 := z7.nodeZ (by omega)
      have zp := z5 p List.mem_cons_self
      have P := hPair u i hs' es.length k x p q' hl hr u3 I.env ⟨hi, by omega⟩ f2 u5 f3' z2 z3 n6.ents n7.ents n6.room n7.room zp.1 zp.2
      have ml' := Even.mostZ H.el
      have mr' := Even.mostZ H.er
      dsimp only at ml' mr'
      refine AmtSafe.bind P (by rcases hb.fee with rfl | rfl <;> (simp only [most, have', cJ] at u2 ⊢; omega)) ?_
      rintro w e κ' m' hκ' ⟨rfl, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩
      have oth : ∀ j, j ≠ i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        w8.own hT h3 ho fun h4 => h1 (hT.sep j i a h2 h3 (by omega) (by omega) ho (Or.inl ⟨by omega, by omega⟩))
      refine AmtSafe.pure ⟨⟨w2, Iu.keep.trans w9, Iu.same.trans (w8.mono fun a h => ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩,
        ⟨by simpa using hlt, H.ll, H.lr, H.el, H.er⟩, by simp only [have', List.length_append, List.length_singleton]; omega, ?_⟩
      simp only [if_true]
      refine ⟨by rcases hb.fee with rfl | rfl <;> (simp only [cJ, cP] at u2 ⊢; omega), .join es hl hr hs' q', e, rfl, rfl, hlt, w1, w3, w4, ⟨by rw [w5]; exact zp.1, by rw [w6]; exact zp.2⟩, ?_⟩
      refine ⟨fun h1 => NodeL.frameW hT ⟨hi, by omega⟩ (fun a ho h2 => w8.own hT (by omega) ho fun h3 => h2 ⟨by omega, h3.2⟩) (z1 h1), ?_, w7, z4,
        fun y hy => z5 y (List.mem_cons_of_mem _ hy), ?_, ?_⟩
      · exact (w8.own hT (j := i) (by omega) (Or.inl ⟨by omega, by omega⟩) (by omega)).trans z2
      · exact LazyAt.frameZ hT fl (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z6
      · exact LazyAt.frameZ hT fr (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z7
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (AmtSafe.steps (k1 := 19) (K := 0) (a1.trans a2) (by omega) (by omega) (AmtSafe.pure ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨I2, ⟨v1, v2, v3, v4, v5⟩, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [fz]; omega, p2, trivial, Z2⟩

/-- **The lazy phase below the root.** -/
theorem next_spec (plain : Signer.Plain c) {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hPut : PutS image b T) (hPair : PairS δ image b T c) : ∀ (t : Tr) (i k x : Nat), Fits T c t i k x → 2 ≤ i → NextOK δ image b T c t i k x
  | .tip _, _, _, _, hF, _ => next_tip plain hb hT hF
  | .join _ _ tl tr, i, k, x, hF, hi => next_join hb hT hPut hPair hF hi (next_spec plain hb hT hPut hPair tl _ _ _ hF.2.2.2.2.2.1 (by omega))
      (next_spec plain hb hT hPut hPair tr _ _ _ hF.2.2.2.2.2.2 (by omega))

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyTree
