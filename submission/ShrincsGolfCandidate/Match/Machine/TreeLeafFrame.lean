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

def lfP2 : List (BitVec 32) := (leafC0.drop 0).take 11
def lfZ2 : List (BitVec 32) := (leafC0.drop 14).take 1
shrincs_block lfP2Sym := symRun {} lfP2 0x1000#64 30
shrincs_block lfZ2Sym := symRun {} lfZ2 0x1000#64 30
def lfN : List (BitVec 32) := [0x000a0513#32]
def lfFoldKind : List (BitVec 32) := leafC5.take 3
def lfFoldInline : List (BitVec 32) :=
  [0xffda0293#32, 0x005c5c33#32, 0x5e030513#32, 0x00c41313#32, 0x10030313#32]
def lfR : List (BitVec 32) := (leafC5.drop 3).take 10
shrincs_block lfNSym := symRun {} lfN 0x1000#64 30
shrincs_block lfFoldKindSym := symRun {} lfFoldKind 0x1000#64 6
shrincs_block lfFoldInlineSym := symRun {} lfFoldInline 0x1000#64 6
shrincs_block lfRSym := symRun {} lfR 0x1000#64 30

theorem leafFoldSetup_inline {image : Image} {b : Word}
    (code : CodeAt image (b + 0x134#64) lfFoldInline) : LeafFoldSetup image b := by
  intro s L l pc h7 h22 hl x20 x8 x6
  have trace := symRun_reloc lfFoldInlineSym rfl code s pc
    (by simp [Result.obligs, lfFoldInlineSym.res, Oblig.all])
  refine ⟨_, 5, by decide, trace, bv_reloc_off _ _ _ _ (by simp [lfFoldInlineSym.res, E.eval]), ?_, ?_, ?_, ?_,
    SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, lfFoldInlineSym.res, RegFile.get, E.eval, BinOp.eval, x6]
    interval_cases L <;> decide
  · simp only [SymState.toState_getReg, lfFoldInlineSym.res, RegFile.get, E.eval, BinOp.eval, x8]
    interval_cases l <;> decide
  · simp only [SymState.toState_getReg, lfFoldInlineSym.res, RegFile.get, E.eval, BinOp.eval, x20]
    interval_cases L <;> rfl
  · exact SymState.regsPreserved (clob := .x24 :: callerClob) rfl s _

theorem leafFoldSetup_call {image : Image} {b helper : Word}
    (copyLen : CodeAt image (b + 0x134#64) lfN)
    (call : CallAt image (b + 0x138#64) helper)
    (buf : FoldBuf image helper)
    (kind : CodeAt image (b + 0x13c#64) lfFoldKind) : LeafFoldSetup image b := by
  intro s L l pc h7 h22 _ x20 x8 _
  have a1 := symRun_reloc lfNSym rfl copyLen s pc (by simp [Result.obligs, lfNSym.res, Oblig.all])
  have p1 : lfNSym.res.pc.eval s + (b + 0x134#64 - 0x1000#64) = b + 0x138#64 :=
    bv_reloc_off _ _ _ _ (by simp [lfNSym.res, E.eval])
  rw [p1] at a1
  let s1 := lfNSym.res.st.toState s (b + 0x138#64)
  change Steps image s 1 1 s1 at a1
  have r1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : s1.getReg .x10 = BitVec.ofNat 64 L := by
    simp only [s1, SymState.toState_getReg, lfNSym.res, RegFile.get, E.eval, x20]
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step call s1 rfl
  obtain ⟨s3, n, hn, a3, x10, x24, p3, r3, m3⟩ := buf s2 L p2 h7 h22 ((r2 _ (by decide)).trans x1)
  rw [ra2, BitVec.add_assoc] at p3
  have R2 : RegsPreserved (.x24 :: callerClob) s s2 := r1.trans r2 (by decide) (by decide)
  have R3 := R2.trans r3 (fun _ h => h) (by decide)
  have y8 : s3.getReg .x8 = BitVec.ofNat 64 l := (R3 _ (by decide)).trans x8
  have a4 := symRun_reloc lfFoldKindSym rfl kind s3 p3 (by simp [Result.obligs, lfFoldKindSym.res, Oblig.all])
  let s4 := lfFoldKindSym.res.st.toState s3
    (lfFoldKindSym.res.pc.eval s3 + (b + 0x13c#64 - 0x1000#64))
  change Steps image s3 3 3 s4 at a4
  have r4 : RegsPreserved [.x6, .x7] s3 s4 := SymState.regsPreserved rfl s3 _
  refine ⟨_, 5 + n, by omega, Steps.of_eq (((a1.trans a2).trans a3).trans a4) (by omega) (by omega), bv_reloc_off _ _ _ _ (by simp [lfFoldKindSym.res, E.eval]),
    (r4 _ (by decide)).trans x10, ?_, ?_, R3.trans r4 (fun _ h => h) (by decide), fun a => ?_⟩
  · simp only [s4, SymState.toState_getReg, lfFoldKindSym.res, RegFile.get, E.eval, BinOp.eval, y8]
    rfl
  · rw [r4 _ (by decide), x24, r2 _ (by decide), r1 _ (by decide)]
  · exact (SymState.memEq_of_nil rfl s3 _ a).trans ((m3 a).trans ((m2 a).trans (m1 a)))

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word}
include hT

theorem lfP_spec (s : MachineState) (hpc : s.pc = T.leaf_in) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t k, k ≤ 173 ∧ Steps image s k k t ∧ t.pc = T.ht_leaf + 0x68#64 ∧ RegsPreserved leafAll s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ Saved (leafSv T.lx) F s t ∧ Saved (lxL T.lx) F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  -- [yG] the frame (own stores, or the shared save block)
  obtain ⟨t0, n0, hn0, st0, pc0, sp0, rg0, mu0, sv0, sx0⟩ := hT.lpro s F hpc hsp hF8 hFhi
  have r0 : RegsPreserved leafAll s t0 := fun r hr =>
    rg0 r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
  -- register moves and the bounds of the zero loop
  have st1 := symRun_reloc lfP2Sym rfl (piece (off' := 0x2c#64) hT.ht_leaf_s0 0 11 (by decide) rfl) t0 pc0
    (by simp [Result.obligs, lfP2Sym.res, Oblig.all])
  generalize hq : lfP2Sym.res.pc.eval t0 + (T.ht_leaf + 0x2c#64 - 0x1000#64) = q at st1
  have p1 : q = T.ht_leaf + 0x58#64 := hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfP2Sym.res, E.eval]))
  have r1' : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24] t0 (lfP2Sym.res.st.toState t0 q) :=
    SymState.regsPreserved rfl t0 _
  have r1 : RegsPreserved leafAll s (lfP2Sym.res.st.toState t0 q) := r0.trans r1' (fun _ h => h) (by decide)
  have mq : ∀ a, (lfP2Sym.res.st.toState t0 q).getMem a = t0.getMem a := SymState.memEq_of_nil rfl t0 q
  have m1 : MemEqOutside [(F, F + 104)] s (lfP2Sym.res.st.toState t0 q) := fun a ha => (mq a).trans (mu0 a ha)
  have v1 : (lfP2Sym.res.st.toState t0 q).getReg .x2 = BitVec.ofNat 64 F := (r1' .x2 (by decide)).trans sp0
  have sv1 : Saved (leafSv T.lx) F s (lfP2Sym.res.st.toState t0 q) := fun p hp => (mq _).trans (sv0 p hp)
  have sx1 : Saved (lxL T.lx) F s (lfP2Sym.res.st.toState t0 q) := fun p hp => (mq _).trans (sx0 p hp)
  have k0 : ∀ r, r ≠ .x2 → r ≠ .x29 → t0.getReg r = s.getReg r := rg0
  have w1 : (lfP2Sym.res.st.toState t0 q).getReg .x8 = s.getReg .x10 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x9 = s.getReg .x11 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x18 = s.getReg .x12 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x19 = s.getReg .x13 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x20 = s.getReg .x14 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x21 = s.getReg .x15 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x22 = s.getReg .x16 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x24 = 0#64 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x5 = BitVec.ofNat 64 0x1600 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨(show _ = t0.getReg .x10 from rfl).trans (k0 _ (by decide) (by decide)), (show _ = t0.getReg .x11 from rfl).trans (k0 _ (by decide) (by decide)),
      (show _ = t0.getReg .x12 from rfl).trans (k0 _ (by decide) (by decide)), (show _ = t0.getReg .x13 from rfl).trans (k0 _ (by decide) (by decide)),
      (show _ = t0.getReg .x14 from rfl).trans (k0 _ (by decide) (by decide)), (show _ = t0.getReg .x15 from rfl).trans (k0 _ (by decide) (by decide)),
      (show _ = t0.getReg .x16 from rfl).trans (k0 _ (by decide) (by decide)), rfl, rfl, rfl⟩
  have pc1 : (lfP2Sym.res.st.toState t0 q).pc = T.ht_leaf + 0x58#64 := p1
  have st1' : Steps image t0 11 11 (lfP2Sym.res.st.toState t0 q) := st1
  clear st1 hq
  generalize lfP2Sym.res.st.toState t0 q = t1 at *
  obtain ⟨w8, w9, w18, w19, w20, w21, w22, w24, w5, w6⟩ := w1
  -- zero loop
  have hz : CodeAt image (T.ht_leaf + 0x58#64) CODE_zeroLoop := piece (off' := 0x58#64) hT.ht_leaf_s0 11 3 (by decide) rfl
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_spec hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have st3 := symRun_reloc lfZ2Sym rfl (piece (off' := 0x64#64) hT.ht_leaf_s0 14 1 (by decide) rfl) t2 (by rw [pc2, BitVec.add_assoc]; rfl)
    (by simp [Result.obligs, lfZ2Sym.res, Oblig.all])
  generalize hq : lfZ2Sym.res.pc.eval t2 + (T.ht_leaf + 0x64#64 - 0x1000#64) = q3 at st3
  have r3 : RegsPreserved [.x27] t2 (lfZ2Sym.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := lfZ2Sym.res.st) rfl t2 q3
  have k : ∀ r, r ∉ [Reg.x27, .x5] → (lfZ2Sym.res.st.toState t2 q3).getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp_all))).trans (r2 r (fun h => hr (by simp_all)))
  refine ⟨_, n0 + 156, by omega, Steps.of_eq ((st0.trans (st1'.trans st2)).trans st3) (by simp [lfZ2Sym.res] <;> omega) (by simp [lfZ2Sym.res] <;> omega),
    hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZ2Sym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (leafSv_lt128 T.lx) (by omega) (by simp only [List.forall_mem_singleton]; omega) (leafSv_lt104 T.lx)).keep (rs := []) (fun a _ => m3 a) (leafSv_lt128 T.lx) (by omega)
      (by simp) (leafSv_lt104 T.lx),
    (sx1.keep m2 (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega) (by omega) (by simp only [List.forall_mem_singleton]; omega)
      (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega)).keep (rs := []) (fun a _ => m3 a)
      (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega) (by omega) (by simp) (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega),
    fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp_all)), m1 a (by intro r hr; exact ha r (by simp_all))]

/-- `fold_buf`, then the header of the leaf hash. -/
theorem lfQ_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x134#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4) (hlf : lf < 4096)
    (hm : Nat) (hhm : hm < 2 ^ 24) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0x1000 + 16 * (htL l - 1))) :
    ∃ t k, k ≤ 22 ∧ Steps image s k k t ∧ t.pc = T.ht_leaf + 0x170#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] s t ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧ t.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm ∧ t.getMem (BitVec.ofNat 64 (0x15d8 + 16 * htL l)) = BitVec.ofNat 64 tree := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  obtain ⟨s3, k, hk, a3, p3, x10, x6, x24, R3, M3⟩ :=
    hT.fold.setup s (htL l) l hpc (by omega) hL2 hl h.r20 h.r8 h6
  have y24 : s3.getReg .x24 = BitVec.ofNat 64 hm := x24.trans h24
  have y9 : s3.getReg .x9 = BitVec.ofNat 64 tree := (R3 _ (by decide)).trans h.r9
  have y18 : s3.getReg .x18 = BitVec.ofNat 64 lf := (R3 _ (by decide)).trans h.r18
  have e8 : (BitVec.ofNat 64 (0x15d0 + 16 * htL l) + 8#64 : Word) = BitVec.ofNat 64 (0x15d8 + 16 * htL l) := by rw [← BitVec.ofNat_add]; congr 1; omega
  have a4 := symRun_reloc lfRSym rfl (piece (off' := 0x148#64) hT.ht_leaf_s6 0 10 (by decide) rfl) s3 p3 (by
    simp only [Result.obligs, lfRSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x10, e8, BitVec.add_zero]
    oblw)
  refine ⟨_, k + 10, by omega, a3.trans a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]), R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide), fun a ha => ?_,
    rfl, ?_, rfl, rfl, ?_, ?_⟩
  · rw [← M3]
    refine SymState.memEqOutside (ranges := [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)]) s3 _ ?_ a ha
    intro kv hkv a ha
    simp only [lfRSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, x10]
  · rw [← packHdr0_wotsLeaf l lf hm (by omega) hlf hhm, ← y18, ← y24]
    simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, x6, e8, BitVec.add_zero]
    memw
  · simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
