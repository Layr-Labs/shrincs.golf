import ShrincsGolfCandidate.Match.Machine.TreeAllBlocks

/-! # Lane T2: entry, exit, and search-call blocks of `signImage`'s 64w `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def trP0 : List (BitVec 32) := sgTreeS0
def trP1 : List (BitVec 32) := sgTreeS1.take 8
def trT : List (BitVec 32) := (sgTreeS4.drop 13).take 3
def trX0 : List (BitVec 32) := sgTreeS5
shrincs_block trP0Sym := symRun {} trP0 0x1000#64 20
shrincs_block trP1Sym := symRun {} trP1 0x1000#64 40
shrincs_block trTSym := symRun {} trT 0x1000#64 40
shrincs_block trX0Sym := symRun {} trX0 0x1000#64 20

def treeSave : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80)]
/-- Registers that `ht_tree` changes before it restores them. -/
def treeAll : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]

theorem treeFrame (F : Nat) :
    (BitVec.ofNat 64 (F + 112) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 (F + 0) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551512#64 : Word) = BitVec.ofNat 64 (F + 8) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551520#64 : Word) = BitVec.ofNat 64 (F + 16) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551528#64 : Word) = BitVec.ofNat 64 (F + 24) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551536#64 : Word) = BitVec.ofNat 64 (F + 32) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (F + 40) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551552#64 : Word) = BitVec.ofNat 64 (F + 48) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551560#64 : Word) = BitVec.ofNat 64 (F + 56) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551568#64 : Word) = BitVec.ofNat 64 (F + 64) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551576#64 : Word) = BitVec.ofNat 64 (F + 72) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551584#64 : Word) = BitVec.ofNat 64 (F + 80) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551600#64 : Word) = BitVec.ofNat 64 (F + 96) :=
  ⟨below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num)⟩

private theorem align_and_not1_tr {a : Word} (h4 : a.toNat % 4 = 0) : a &&& ~~~1#64 = a :=
  bv_and_not_one_of_even (by omega)

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT

theorem trP_spec (s : MachineState) (hpc : s.pc = T.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x4000#64)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t, Steps image s 22 22 t ∧ t.pc = T.ht_tree + 0x28#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hf0 : (BitVec.ofNat 64 (F + 112) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 F := by
    have := (treeFrame F).1; simpa using this
  -- [0] addi sp, sp, -112
  have st0 := symRun_reloc trP0Sym rfl hT.ht_tree_s0 s (by rw [hpc, BitVec.add_zero]) (by simp [Result.obligs, trP0Sym.res, Oblig.all])
  set s0 := trP0Sym.res.st.toState s (trP0Sym.res.pc.eval s + (T.ht_tree + 0#64 - 0x1000#64))
  have p0 : s0.pc = T.ht_tree + 0x4#64 := bv_reloc_off _ _ _ _ (by simp [trP0Sym.res, E.eval])
  have r0 : RegsPreserved [.x2] s s0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sp0 : s0.getReg .x2 = BitVec.ofNat 64 F := by
    simp only [s0, SymState.toState_getReg, trP0Sym.res, RegFile.get, E.eval, BinOp.eval, hsp, hf0]
  -- [1] jal t0, save + 8
  have st_sv0 := hT.ht_tree_sv.step s0 p0
  set s0b := (s0.setReg .x5 (T.ht_tree + 0x4#64 + 4#64)).setPC (T.save + 8#64)
  have sp0b : s0b.getReg .x2 = BitVec.ofNat 64 F := sp0
  have sp0bn : (s0b.getReg .x2).toNat = F := by rw [sp0b, BitVec.toNat_ofNat]; omega
  obtain ⟨s1, st_sv1, p1, r_sv, m_sv⟩ := SaveRestore.save2_spec hT.save s0b rfl (by rw [sp0bn]; exact hF8) (by rw [sp0bn]; unfold MEMORY_BYTES; omega)
  have ht4 : (T.ht_tree + 0x8#64).toNat % 4 = 0 := by
    have h4 := hT.ht_tree_s0.2.1
    rw [BitVec.add_zero] at h4
    bv_omega
  have p1' : s1.pc = T.ht_tree + 0x8#64 := by
    rw [p1]; change (T.ht_tree + 0x4#64 + 4#64) &&& ~~~1#64 = T.ht_tree + 0x8#64
    rw [show T.ht_tree + 0x4#64 + 4#64 = T.ht_tree + 0x8#64 by bv_omega]
    exact align_and_not1_tr ht4
  have r1 : RegsPreserved [.x2, .x5] s s1 := fun r hr => by
    have h5 : r ≠ .x5 := fun h => hr (by simp [h])
    have h2 : r ≠ .x2 := fun h => hr (by simp [h])
    rw [r_sv r (by simp), show s0b.getReg r = s0.getReg r from by
      simp only [s0b, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5),
      r0 r (by simpa using h2)]
  have sp1 : s1.getReg .x2 = BitVec.ofNat 64 F := (r_sv _ (by decide)).trans sp0b
  have m1 : MemEqOutside [(F, F + 88)] s s1 := fun a ha => by
    have ha' := ha _ List.mem_cons_self
    rw [m_sv a]; simp only [sp0b]
    repeat (rw [if_neg (by rintro rfl; natw at ha'; omega)])
    exact m0 a
  have sv1 : Saved treeSave F s s1 := by
    simp only [Saved, treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have hreg : ∀ r : Reg, r ≠ .x2 → r ≠ .x5 → s0b.getReg r = s.getReg r := fun r h2 h5 => by
      rw [show s0b.getReg r = s0.getReg r from by simp only [s0b, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5)]
      exact r0 r (by simpa using h2)
    have hne : ∀ i j : Nat, i ≤ 80 → j ≤ 80 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj hn h =>
      hn (by have := congrArg BitVec.toNat h; natw at this; omega)
    have hne0 : ∀ i : Nat, i ≤ 80 → i ≠ 0 → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 F := fun i hi hn h =>
      hne i 0 hi (by decide) hn (by simpa using h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [m_sv]; simp only [sp0b, bv_ofNat_add, Nat.add_zero, ↓reduceIte];
       repeat (first | rw [if_pos rfl] | rw [if_neg (hne0 _ (by decide) (by decide))] | rw [if_neg (hne _ _ (by decide) (by decide) (by decide))]);
       exact hreg _ (by decide) (by decide))
  -- [2..9] sd a6, 96(sp); s0..s6
  have st1 := symRun_reloc trP1Sym rfl (piece (off' := 0x8#64) hT.ht_tree_s1 0 8 (by decide) rfl) s1 p1' (by
    simp only [Result.obligs, trP1Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp1]
    oblw)
  set t1 := trP1Sym.res.st.toState s1 (trP1Sym.res.pc.eval s1 + (T.ht_tree + 0x8#64 - 0x1000#64))
  have rt1 : RegsPreserved treeAll s1 t1 := SymState.regsPreserved rfl s1 _
  have Rall : RegsPreserved treeAll s t1 := r1.trans rt1 (by decide) (fun _ h => h)
  have mt1 : ∀ a, a ≠ BitVec.ofNat 64 (F + 96) → t1.getMem a = s1.getMem a := fun a ha => by
    simp only [t1, SymState.toState_getMem, trP1Sym.res, memEval, Addr.eval, E.eval, sp1, bv_ofNat_add]
    rw [if_neg ha]
  refine ⟨t1, Steps.of_eq (((st0.trans st_sv0).trans st_sv1).trans st1) rfl rfl,
    bv_reloc_off _ _ _ _ (by simp [trP1Sym.res, E.eval]), Rall, fun a ha => ?_,
    ⟨by simp only [t1, SymState.toState_getReg, trP1Sym.res, RegFile.get, E.eval, sp1],
     (Rall _ (by decide)).trans hgp, (Rall _ (by decide)).trans htp,
     (r1 _ (by decide)).trans ha0, (r1 _ (by decide)).trans ha1, (r1 _ (by decide)).trans ha2,
     (r1 _ (by decide)).trans ha3, (r1 _ (by decide)).trans ha4, (r1 _ (by decide)).trans ha5, rfl⟩,
    fun p hp => by
      have hp80 : p.2 ≤ 80 := by revert p; decide
      rw [mt1 _ (by intro h; have := congrArg BitVec.toNat h; natw at this; omega)]
      exact sv1 p hp,
    ?_⟩
  · have ha' := ha _ List.mem_cons_self
    rw [mt1 a (by rintro rfl; natw at ha'; omega), m1 a (by simp only [List.forall_mem_singleton]; omega)]
  · simp only [t1, SymState.toState_getMem, trP1Sym.res, memEval, Addr.eval, E.eval, sp1, bv_ofNat_add, ↓reduceIte]
    exact r1 _ (by decide)

/-- Exit via `addi t0, sp, 112; j restore + 8`. -/
theorem trX_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xf8#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 15 15 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x5 :: .x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have st0 := symRun_reloc trX0Sym rfl hT.ht_tree_s5 s hpc (by simp [Result.obligs, trX0Sym.res, Oblig.all])
  set s0 := trX0Sym.res.st.toState s (trX0Sym.res.pc.eval s + (T.ht_tree + 0xf8#64 - 0x1000#64))
  have p0 : s0.pc = T.ht_tree + 0xfc#64 := bv_reloc_off _ _ _ _ (by simp [trX0Sym.res, E.eval])
  have r0 : RegsPreserved [.x5] s s0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have t0v : s0.getReg .x5 = BitVec.ofNat 64 (F + 112) := by
    simp only [s0, SymState.toState_getReg, trX0Sym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  have sp0 : s0.getReg .x2 = BitVec.ofNat 64 F := (r0 _ (by decide)).trans hsp
  have st1 := hT.ht_tree_rs.step s0 p0
  set s1 := s0.setPC (T.restore + 8#64)
  have sp1n : (s1.getReg .x2).toNat = F := by rw [show s1.getReg .x2 = BitVec.ofNat 64 F from sp0, BitVec.toNat_ofNat]; omega
  obtain ⟨t, st2, pt, g1, g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g2, r2, m2⟩ :=
    SaveRestore.restore2_spec hT.restore s1 rfl (by rw [sp1n]; exact hF8) (by rw [sp1n]; unfold MEMORY_BYTES; omega)
  refine ⟨t, Steps.of_eq ((st0.trans st1).trans st2) rfl rfl, by rw [pt, g1],
    r0.trans (fun r hr => r2 r hr) (by decide) (by decide),
    fun a => (m2 a).trans (m0 a), g2.trans t0v, ?_⟩
  simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- Arguments of the search. -/
theorem trT_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xe8#64) (h : TreeRegs s F l tree H M pr op i) (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = T.ht_tree + 0xf4#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (BitVec.ofNat 64 (F + 96)) ∧ t.getReg .x11 = BitVec.ofNat 64 H ∧ t.getReg .x12 = BitVec.ofNat 64 tree := by
  unfold MEMORY_BYTES at hFhi
  refine ⟨_, symRun_reloc trTSym rfl (piece (off' := 0xe8#64) hT.ht_tree_s4 13 3 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trTSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trTSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r2]
    oblw
  · simp only [SymState.toState_getReg, trTSym.res, RegFile.get, E.eval, BinOp.eval, h.r2, BitVec.ofNat_add]
  · exact h.r18
  · exact h.r9

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
