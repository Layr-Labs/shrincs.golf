import ShrincsGolfCandidate.Match.Machine.TreeLeafBlocks

/-! # Lane T1: entry, leaf hash and exit of `signImage`'s 85w `ht_leaf` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def leafSave69 : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80), (.x26, 88), (.x27, 96)]
def leafAll69 : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

def lfP0 : List (BitVec 32) := sgLeafS0
def lfP1 : List (BitVec 32) := sgLeafS1.take 10
def lfZ69 : List (BitVec 32) := (sgLeafS1.drop 13).take 1
def lfN69 : List (BitVec 32) := (sgLeafS5.drop 9).take 1
def lfR69 : List (BitVec 32) := sgLeafS6.take 12
def lfX0 : List (BitVec 32) := sgLeafS7

shrincs_block lfP0Sym := symRun {} lfP0 0x1000#64 20
shrincs_block lfP1Sym := symRun {} lfP1 0x1000#64 30
shrincs_block lfZ69Sym := symRun {} lfZ69 0x1000#64 20
shrincs_block lfN69Sym := symRun {} lfN69 0x1000#64 20
shrincs_block lfR69Sym := symRun {} lfR69 0x1000#64 30
shrincs_block lfX0Sym := symRun {} lfX0 0x1000#64 20

private theorem align_and_not1 {a : Word} (h4 : a.toNat % 4 = 0) : a &&& ~~~1#64 = a :=
  bv_and_not_one_of_even (by omega)

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word}
include hT

theorem lfP_spec (s : MachineState) (hpc : s.pc = T.ht_leaf) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hgp : s.getReg .x3 = 0x1000#64)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t, Steps image s 171 171 t ∧ t.pc = T.ht_leaf + 0x40#64 ∧ RegsPreserved leafAll69 s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ Saved leafSave69 F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hf0 : (BitVec.ofNat 64 (F + 128) + 18446744073709551488#64 : Word) = BitVec.ofNat 64 F := by
    have := (leafFrame F).1; simpa using this
  -- [0] addi sp, sp, -128
  have st0 := symRun_reloc lfP0Sym rfl hT.ht_leaf_s0 s (by rw [hpc, BitVec.add_zero]) (by simp [Result.obligs, lfP0Sym.res, Oblig.all])
  set s0 := lfP0Sym.res.st.toState s (lfP0Sym.res.pc.eval s + (T.ht_leaf + 0#64 - 0x1000#64))
  have p0 : s0.pc = T.ht_leaf + 0x4#64 := bv_reloc_off _ _ _ _ (by simp [lfP0Sym.res, E.eval])
  have r0 : RegsPreserved [.x2] s s0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sp0 : s0.getReg .x2 = BitVec.ofNat 64 F := by
    simp only [s0, SymState.toState_getReg, lfP0Sym.res, RegFile.get, E.eval, BinOp.eval, hsp, hf0]
  -- [1] jal t0, save
  have st_sv0 := hT.ht_leaf_sv.step s0 p0
  set s0b := (s0.setReg .x5 (T.ht_leaf + 0x4#64 + 4#64)).setPC T.save
  have sp0b : s0b.getReg .x2 = BitVec.ofNat 64 F := sp0
  have sp0bn : (s0b.getReg .x2).toNat = F := by rw [sp0b, BitVec.toNat_ofNat]; omega
  obtain ⟨s1, st_sv1, p1, r_sv, m_sv⟩ := SaveRestore.save0_spec hT.save s0b rfl (by rw [sp0bn]; exact hF8) (by rw [sp0bn]; unfold MEMORY_BYTES; omega)
  have ht4 : (T.ht_leaf + 0x8#64).toNat % 4 = 0 := by
    have h4 := hT.ht_leaf_s0.2.1
    rw [BitVec.add_zero] at h4
    bv_omega
  have p1' : s1.pc = T.ht_leaf + 0x8#64 := by
    rw [p1]; change (T.ht_leaf + 0x4#64 + 4#64) &&& ~~~1#64 = T.ht_leaf + 0x8#64
    rw [show T.ht_leaf + 0x4#64 + 4#64 = T.ht_leaf + 0x8#64 by bv_omega]
    exact align_and_not1 ht4
  have r1 : RegsPreserved [.x2, .x5] s s1 := fun r hr => by
    have h5 : r ≠ .x5 := fun h => hr (by simp [h])
    have h2 : r ≠ .x2 := fun h => hr (by simp [h])
    rw [r_sv r (by simp), show s0b.getReg r = s0.getReg r from by
      simp only [s0b, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5),
      r0 r (by simpa using h2)]
  have m1 : MemEqOutside [(F, F + 104)] s s1 := fun a ha => by
    have ha' := ha _ List.mem_cons_self
    rw [m_sv a]
    simp only [sp0b]
    repeat (rw [if_neg (by rintro rfl; natw at ha'; omega)])
    exact m0 a
  have sv1 : Saved leafSave69 F s s1 := by
    simp only [Saved, leafSave69, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have hreg : ∀ r : Reg, r ≠ .x2 → r ≠ .x5 → s0b.getReg r = s.getReg r := fun r h2 h5 => by
      rw [show s0b.getReg r = s0.getReg r from by simp only [s0b, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5)]
      exact r0 r (by simpa using h2)
    have hne : ∀ i j : Nat, i ≤ 96 → j ≤ 96 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj hn h =>
      hn (by have := congrArg BitVec.toNat h; natw at this; omega)
    have hne0 : ∀ i : Nat, i ≤ 96 → i ≠ 0 → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 F := fun i hi hn h =>
      hne i 0 hi (by decide) hn (by simpa using h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [m_sv]; simp only [sp0b, bv_ofNat_add, Nat.add_zero, ↓reduceIte];
       repeat (first | rw [if_pos rfl] | rw [if_neg (hne0 _ (by decide) (by decide))] | rw [if_neg (hne _ _ (by decide) (by decide) (by decide))]);
       exact hreg _ (by decide) (by decide))
  -- [2..11] setup registers and zero loop bounds
  have st1 := symRun_reloc lfP1Sym rfl (piece (off' := 0x8#64) hT.ht_leaf_s1 0 10 (by decide) rfl) s1 p1' (by simp [Result.obligs, lfP1Sym.res, Oblig.all])
  set t1 := lfP1Sym.res.st.toState s1 (lfP1Sym.res.pc.eval s1 + (T.ht_leaf + 0x8#64 - 0x1000#64))
  have pt1 : t1.pc = T.ht_leaf + 0x30#64 := bv_reloc_off _ _ _ _ (by simp [lfP1Sym.res, E.eval])
  have rt1 : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24] s1 t1 := SymState.regsPreserved rfl s1 _
  have mt1 : ∀ a, t1.getMem a = s1.getMem a := SymState.memEq_of_nil rfl s1 _
  have w5 : t1.getReg .x5 = BitVec.ofNat 64 0x1600 := by
    simp only [t1, SymState.toState_getReg, lfP1Sym.res, RegFile.get, E.eval, BinOp.eval, r1 .x3 (by decide), hgp]; decide
  have w6 : t1.getReg .x6 = BitVec.ofNat 64 0x1780 := by
    simp only [t1, SymState.toState_getReg, lfP1Sym.res, RegFile.get, E.eval, BinOp.eval, r1 .x3 (by decide), hgp]; decide
  -- [12..14] zeroLoop
  have hz : CodeAt image (T.ht_leaf + 0x30#64) CODE_zeroLoop := piece (off' := 0x30#64) hT.ht_leaf_s1 10 3 (by decide) rfl
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_spec hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pt1 w5 w6
  -- [15] addi s11, zero, 0
  have st3 := symRun_reloc lfZ69Sym rfl (piece (off' := 0x3c#64) hT.ht_leaf_s1 13 1 (by decide) rfl) t2 (by rw [pc2, BitVec.add_assoc]; rfl)
    (by simp [Result.obligs, lfZ69Sym.res, Oblig.all])
  set t3 := lfZ69Sym.res.st.toState t2 (lfZ69Sym.res.pc.eval t2 + (T.ht_leaf + 0x3c#64 - 0x1000#64))
  have r3 : RegsPreserved [.x27] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  have k : ∀ r, r ∉ [Reg.x27, .x5] → t3.getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact Or.inl h))).trans
      (r2 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact Or.inr h)))
  have Rall : RegsPreserved leafAll69 s t3 :=
    ((r1.trans rt1 (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨t3, Steps.of_eq (((((st0.trans st_sv0).trans st_sv1).trans st1).trans st2).trans st3) rfl rfl,
    bv_reloc_off _ _ _ _ (by simp [lfZ69Sym.res, E.eval]), Rall, fun a ha => ?_,
    ⟨(k _ (by decide)).trans ((rt1 _ (by decide)).trans ((r_sv _ (by decide)).trans sp0b)),
     (Rall _ (by decide)).trans hgp,
     (k _ (by decide)).trans ((r1 _ (by decide)).trans ha0),
     (k _ (by decide)).trans ((r1 _ (by decide)).trans ha1),
     (k _ (by decide)).trans ((r1 _ (by decide)).trans ha2),
     (k _ (by decide)).trans ((r1 _ (by decide)).trans ha3),
     (k _ (by decide)).trans ((r1 _ (by decide)).trans ha4),
     (k _ (by decide)).trans ((r1 _ (by decide)).trans ha5),
     (k _ (by decide)).trans ((r1 _ (by decide)).trans ha6), rfl⟩,
    (k _ (by decide)).trans rfl,
    fun p hp => by
      have hp96 : p.2 ≤ 96 := by revert p; decide
      rw [m3, m2 _ (by simp only [List.forall_mem_singleton]; natw; omega), mt1]
      exact sv1 p hp,
    fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact Or.inl hr)),
      mt1, m1 a (by intro r hr; exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact Or.inr hr))]

/-- Exit via `addi t0, sp, 128; j restore`. -/
theorem lfX_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x14c#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 17 17 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x5 :: .x2 :: leafSave69.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧ ∀ p ∈ leafSave69, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have st0 := symRun_reloc lfX0Sym rfl hT.ht_leaf_s7 s hpc (by simp [Result.obligs, lfX0Sym.res, Oblig.all])
  set s0 := lfX0Sym.res.st.toState s (lfX0Sym.res.pc.eval s + (T.ht_leaf + 0x14c#64 - 0x1000#64))
  have p0 : s0.pc = T.ht_leaf + 0x150#64 := bv_reloc_off _ _ _ _ (by simp [lfX0Sym.res, E.eval])
  have r0 : RegsPreserved [.x5] s s0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have t0v : s0.getReg .x5 = BitVec.ofNat 64 (F + 128) := by
    simp only [s0, SymState.toState_getReg, lfX0Sym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  have sp0 : s0.getReg .x2 = BitVec.ofNat 64 F := (r0 _ (by decide)).trans hsp
  have st1 := hT.ht_leaf_rs.step s0 p0
  set s1 := s0.setPC T.restore
  have sp1n : (s1.getReg .x2).toNat = F := by rw [show s1.getReg .x2 = BitVec.ofNat 64 F from sp0, BitVec.toNat_ofNat]; omega
  obtain ⟨t, st2, pt, g1, g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g2, r2, m2⟩ :=
    SaveRestore.restore0_spec hT.restore s1 rfl (by rw [sp1n]; exact hF8) (by rw [sp1n]; unfold MEMORY_BYTES; omega)
  refine ⟨t, Steps.of_eq ((st0.trans st1).trans st2) rfl rfl, by rw [pt, g1],
    r0.trans (fun r hr => r2 r hr) (by decide) (by decide),
    fun a => (m2 a).trans (m0 a), g2.trans t0v, ?_⟩
  simp only [leafSave69, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g1, show s1.getMem (s1.getReg .x2) = s.getMem (BitVec.ofNat 64 (F + 0)) by simp [s1, sp0, m0]]
  · rw [g8, show s1.getMem (s1.getReg .x2 + 8#64) = s.getMem (BitVec.ofNat 64 (F + 8)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g9, show s1.getMem (s1.getReg .x2 + 16#64) = s.getMem (BitVec.ofNat 64 (F + 16)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g18, show s1.getMem (s1.getReg .x2 + 24#64) = s.getMem (BitVec.ofNat 64 (F + 24)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g19, show s1.getMem (s1.getReg .x2 + 32#64) = s.getMem (BitVec.ofNat 64 (F + 32)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g20, show s1.getMem (s1.getReg .x2 + 40#64) = s.getMem (BitVec.ofNat 64 (F + 40)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g21, show s1.getMem (s1.getReg .x2 + 48#64) = s.getMem (BitVec.ofNat 64 (F + 48)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g22, show s1.getMem (s1.getReg .x2 + 56#64) = s.getMem (BitVec.ofNat 64 (F + 56)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g23, show s1.getMem (s1.getReg .x2 + 64#64) = s.getMem (BitVec.ofNat 64 (F + 64)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g24, show s1.getMem (s1.getReg .x2 + 72#64) = s.getMem (BitVec.ofNat 64 (F + 72)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g25, show s1.getMem (s1.getReg .x2 + 80#64) = s.getMem (BitVec.ofNat 64 (F + 80)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g26, show s1.getMem (s1.getReg .x2 + 88#64) = s.getMem (BitVec.ofNat 64 (F + 88)) by simp [s1, sp0, m0, BitVec.ofNat_add]]
  · rw [g27, show s1.getMem (s1.getReg .x2 + 96#64) = s.getMem (BitVec.ofNat 64 (F + 96)) by simp [s1, sp0, m0, BitVec.ofNat_add]]

/-- `fold_buf`, then the header of the leaf hash. -/
theorem lfQ_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x10c#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4) (hlf : lf < 4096)
    (hm : Nat) (hhm : hm < 2 ^ 24) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm) :
    ∃ t, Steps image s 20 20 t ∧ t.pc = T.ht_leaf + 0x144#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] s t ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧ t.getReg .x11 = BitVec.ofNat 64 64 ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm ∧ t.getMem (BitVec.ofNat 64 (0x15d8 + 16 * htL l)) = BitVec.ofNat 64 tree := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  have a1 := symRun_reloc lfN69Sym rfl (piece (off' := 0x10c#64) hT.ht_leaf_s5 9 1 (by decide) rfl) s hpc (by simp [Result.obligs, lfN69Sym.res, Oblig.all])
  have p1 : lfN69Sym.res.pc.eval s + (T.ht_leaf + 0x10c#64 - 0x1000#64) = T.ht_leaf + 0x110#64 := bv_reloc_off _ _ _ _ (by simp [lfN69Sym.res, E.eval])
  rw [p1] at a1
  have r1 : RegsPreserved [.x10] s (lfN69Sym.res.st.toState s (T.ht_leaf + 0x110#64)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (lfN69Sym.res.st.toState s (T.ht_leaf + 0x110#64)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : (lfN69Sym.res.st.toState s (T.ht_leaf + 0x110#64)).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [SymState.toState_getReg, lfN69Sym.res, RegFile.get, E.eval, BinOp.eval, h.r20, BitVec.add_zero]
  have q1 : (lfN69Sym.res.st.toState s (T.ht_leaf + 0x110#64)).pc = T.ht_leaf + 0x110#64 := rfl
  generalize lfN69Sym.res.st.toState s (T.ht_leaf + 0x110#64) = s1 at *
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_leaf_c5 s1 q1
  obtain ⟨s3, a3, x10, x24, p3, r3, m3⟩ := hT.fold.buf s2 (htL l) p2 ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans h.r3)) (by omega) hL2 ((r2 _ (by decide)).trans x1)
  rw [ra2, BitVec.add_assoc] at p3
  have R3 : RegsPreserved (.x24 :: callerClob) s s3 := ((r1.trans r2 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) s s2)).trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have y24 : s3.getReg .x24 = BitVec.ofNat 64 hm := by rw [x24, r2 _ (by decide), r1 _ (by decide), h24]
  have y3 : s3.getReg .x3 = 0x1000#64 := (R3 _ (by decide)).trans h.r3
  have y8 : s3.getReg .x8 = BitVec.ofNat 64 l := (R3 _ (by decide)).trans h.r8
  have y9 : s3.getReg .x9 = BitVec.ofNat 64 tree := (R3 _ (by decide)).trans h.r9
  have y18 : s3.getReg .x18 = BitVec.ofNat 64 lf := (R3 _ (by decide)).trans h.r18
  have e8 : (BitVec.ofNat 64 (0x15d0 + 16 * htL l) + 8#64 : Word) = BitVec.ofNat 64 (0x15d8 + 16 * htL l) := by rw [← BitVec.ofNat_add]; congr 1; omega
  have a4 := symRun_reloc lfR69Sym rfl (piece (off' := 0x114#64) hT.ht_leaf_s6 0 12 (by decide) rfl) s3 p3 (by
    simp only [Result.obligs, lfR69Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    oblw)
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, bv_reloc_off _ _ _ _ (by simp [lfR69Sym.res, E.eval]), R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide), fun a ha => ?_,
    rfl, ?_, rfl, ?_, ?_, ?_⟩
  · rw [← M3]
    refine SymState.memEqOutside (ranges := [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)]) s3 _ ?_ a ha
    intro kv hkv a ha
    simp only [lfR69Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfR69Sym.res, RegFile.get, E.eval, x10]
  · simp only [SymState.toState_getReg, lfR69Sym.res, RegFile.get, E.eval, BinOp.eval, y3]; decide
  · rw [← packHdr0_wotsLeaf l lf hm (by omega) hlf hhm, ← y8, ← y18, ← y24]
    simp only [SymState.toState_getMem, lfR69Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    memw
  · simp only [SymState.toState_getMem, lfR69Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
