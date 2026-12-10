import ShrincsGolfCandidate.Match.Machine.TreeLeafBlocks

/-! # Lane T1: entry, leaf hash and exit of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def lfN : List (BitVec 32) := (leafC4.drop 10).take 1
def lfR : List (BitVec 32) := (leafC5.drop 0).take 13
shrincs_block lfNSym := symRun {} lfN 0x1000#64 30
shrincs_block lfRSym := symRun {} lfR 0x1000#64 30

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word}
include hT

theorem lfP_spec (s : MachineState) (hpc : s.pc = T.ht_leaf) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t, Steps image s 168 168 t ∧ t.pc = T.ht_leaf + 0x6c#64 ∧ RegsPreserved leafAll s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ Saved leafSave F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := leafFrame F
  have st1 := symRun_reloc lfPSym rfl (piece (off' := 0#64) hT.ht_leaf_s0 0 23 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) (by
    simp only [Result.obligs, lfPSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    oblw)
  generalize hq : lfPSym.res.pc.eval s + (T.ht_leaf + 0#64 - 0x1000#64) = q at st1
  have p1 : q = T.ht_leaf + 0x5c#64 := hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfPSym.res, E.eval]))
  have r1 : RegsPreserved leafAll s (lfPSym.res.st.toState s q) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(F, F + 104)] s (lfPSym.res.st.toState s q) := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfPSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> rintro rfl <;>
      natw at ha' <;> omega
  have v1 : (lfPSym.res.st.toState s q).getReg .x2 = BitVec.ofNat 64 F := by
    simp only [SymState.toState_getReg, lfPSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  have sv1 : Saved leafSave F s (lfPSym.res.st.toState s q) := by
    simp only [Saved, leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, lfPSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> memw
  have w1 : (lfPSym.res.st.toState s q).getReg .x8 = s.getReg .x10 ∧ (lfPSym.res.st.toState s q).getReg .x9 = s.getReg .x11 ∧
      (lfPSym.res.st.toState s q).getReg .x18 = s.getReg .x12 ∧ (lfPSym.res.st.toState s q).getReg .x19 = s.getReg .x13 ∧
      (lfPSym.res.st.toState s q).getReg .x20 = s.getReg .x14 ∧ (lfPSym.res.st.toState s q).getReg .x21 = s.getReg .x15 ∧
      (lfPSym.res.st.toState s q).getReg .x22 = s.getReg .x16 ∧ (lfPSym.res.st.toState s q).getReg .x24 = 0#64 ∧
      (lfPSym.res.st.toState s q).getReg .x5 = BitVec.ofNat 64 0x1600 ∧ (lfPSym.res.st.toState s q).getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pc1 : (lfPSym.res.st.toState s q).pc = T.ht_leaf + 0x5c#64 := p1
  have st1' : Steps image s 23 23 (lfPSym.res.st.toState s q) := st1
  clear st1 hq
  generalize lfPSym.res.st.toState s q = t1 at *
  obtain ⟨w8, w9, w18, w19, w20, w21, w22, w24, w5, w6⟩ := w1
  -- zero loop
  have hz : CodeAt image (T.ht_leaf + 0x5c#64) CODE_zeroLoop := piece (off' := 0x5c#64) hT.ht_leaf_s0 23 3 (by decide) rfl
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_spec hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have st3 := symRun_reloc lfZSym rfl (piece (off' := 0x68#64) hT.ht_leaf_s0 26 1 (by decide) rfl) t2 (by rw [pc2, BitVec.add_assoc]; rfl)
    (by simp [Result.obligs, lfZSym.res, Oblig.all])
  generalize hq : lfZSym.res.pc.eval t2 + (T.ht_leaf + 0x68#64 - 0x1000#64) = q3 at st3
  have r3 : RegsPreserved [.x27] t2 (lfZSym.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := lfZSym.res.st) rfl t2 q3
  have k : ∀ r, r ∉ [Reg.x27, .x5] → (lfZSym.res.st.toState t2 q3).getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp_all))).trans (r2 r (fun h => hr (by simp_all)))
  refine ⟨_, Steps.of_eq ((st1'.trans st2).trans st3) (by simp [lfZSym.res]) (by simp [lfZSym.res]), hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZSym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (by decide) (by omega) (by simp only [List.forall_mem_singleton]; omega) (by decide)).keep (rs := []) (fun a _ => m3 a) (by decide) (by omega)
      (by simp) (by decide), fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp_all)), m1 a (by intro r hr; exact ha r (by simp_all))]

omit hT in
/-- Exit. -/
theorem lfX_inline {p : Word} (hc : CodeAt image (p + 0x184#64) CODE_ht_leaf_s5) :
    FrameExit image (p + 0x184#64) 128 14 leafSave := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc lfXSym rfl (piece (off' := 0x184#64) hc 0 11 (by decide) rfl) s hpc (by
    simp only [Result.obligs, lfXSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off p 0x184#64 (lfXSym.res.pc.eval s) 0x1b0#64 (by simp [lfXSym.res, E.eval])
  have st2 := Steps.of_ret hc 11 rfl (lfXSym.res.st.toState s (lfXSym.res.pc.eval s + (p + 0x184#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, 12, by decide, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x5 :: .x2 :: leafSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

theorem lfX_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x184#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 F) (hF8 : F % 8 = 0) (hFhi : F + 128 ≤ MEMORY_BYTES) :
    ∃ t n, n ≤ 14 ∧ Steps image s n n t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved (.x5 :: .x2 :: leafSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧
      ∀ p ∈ leafSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) :=
  hT.ht_leaf_s5 s F hpc hsp hF8 hFhi

/-- `fold_buf`, then the header of the leaf hash. -/
theorem lfQ_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x140#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4) (hlf : lf < 4096)
    (hm : Nat) (hhm : hm < 2 ^ 24) (h24 : s.getReg .x24 >>> (htL l - 7) = BitVec.ofNat 64 hm) :
    ∃ t, Steps image s 22 22 t ∧ t.pc = T.ht_leaf + 0x17c#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(0x1590 + 16 * htL l, 0x15a0 + 16 * htL l)] s t ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (0x1590 + 16 * htL l) ∧ t.getReg .x11 = BitVec.ofNat 64 (64 * 2) ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem (BitVec.ofNat 64 (0x1590 + 16 * htL l)) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm ∧ t.getMem (BitVec.ofNat 64 (0x1598 + 16 * htL l)) = BitVec.ofNat 64 tree := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  have a1 := symRun_reloc lfNSym rfl (piece (off' := 0x140#64) hT.ht_leaf_s4 10 1 (by decide) rfl) s hpc (by simp [Result.obligs, lfNSym.res, Oblig.all])
  have p1 : lfNSym.res.pc.eval s + (T.ht_leaf + 0x140#64 - 0x1000#64) = T.ht_leaf + 0x144#64 := bv_reloc_off _ _ _ _ (by simp [lfNSym.res, E.eval])
  rw [p1] at a1
  have r1 : RegsPreserved [.x10] s (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [SymState.toState_getReg, lfNSym.res, RegFile.get, E.eval, BinOp.eval, h.r20, BitVec.add_zero]
  have q1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)).pc = T.ht_leaf + 0x144#64 := rfl
  generalize lfNSym.res.st.toState s (T.ht_leaf + 0x144#64) = s1 at *
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_leaf_c5 s1 q1
  obtain ⟨s3, a3, x10, x24, p3, r3, m3⟩ := hT.fold.buf s2 (htL l) p2 (by omega) hL2 ((r2 _ (by decide)).trans x1)
  rw [ra2, BitVec.add_assoc] at p3
  have R3 : RegsPreserved (.x24 :: callerClob) s s3 := ((r1.trans r2 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) s s2)).trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have y24 : s3.getReg .x24 = BitVec.ofNat 64 hm := by rw [x24, r2 _ (by decide), r1 _ (by decide), h24]
  have y8 : s3.getReg .x8 = BitVec.ofNat 64 l := (R3 _ (by decide)).trans h.r8
  have y9 : s3.getReg .x9 = BitVec.ofNat 64 tree := (R3 _ (by decide)).trans h.r9
  have y18 : s3.getReg .x18 = BitVec.ofNat 64 lf := (R3 _ (by decide)).trans h.r18
  have e8 : (BitVec.ofNat 64 (0x1590 + 16 * htL l) + 8#64 : Word) = BitVec.ofNat 64 (0x1598 + 16 * htL l) := by rw [← BitVec.ofNat_add]; congr 1; omega
  have a4 := symRun_reloc lfRSym rfl (piece (off' := 0x148#64) hT.ht_leaf_s6 0 13 (by decide) rfl) s3 p3 (by
    simp only [Result.obligs, lfRSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    oblw)
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]), R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide), fun a ha => ?_,
    rfl, ?_, rfl, rfl, ?_, ?_⟩
  · rw [← M3]
    refine SymState.memEqOutside (ranges := [(0x1590 + 16 * htL l, 0x15a0 + 16 * htL l)]) s3 _ ?_ a ha
    intro kv hkv a ha
    simp only [lfRSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, x10]
  · rw [← packHdr0_wotsLeaf l lf hm (by omega) hlf hhm, ← y8, ← y18, ← y24]
    simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    memw
  · simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
