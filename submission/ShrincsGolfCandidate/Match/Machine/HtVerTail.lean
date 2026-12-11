import ShrincsGolfCandidate.Match.Machine.HtVerClimb
import ShrincsGolfCandidate.Match.Machine.HtVerHead

/-! # `ht_verify`: before and after the climb

Built on abhay's submission cc023e19 (PR #775); the shorter `ht_verify` is from b10claude's submission d9c38c5a (PR #768). -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b154 := symRun { noAlias := true } (sl 134 10) (pcv 134) 60
shrincs_block b165 := symRun { noAlias := true } (sl 144 3) (pcv 144) 60
shrincs_block b168 := symRunAux { noAlias := true } (sl 147 4) (pcv 147) 60 σK
shrincs_block b211 := symRun { noAlias := true } (sl 187 2) (pcv 187) 60
shrincs_block b213 := symRun { noAlias := true } (sl 189 6) (pcv 189) 60
shrincs_block b223 := symRun { noAlias := true } (sl 195 6) (pcv 195) 60
shrincs_block b236 := symRun { noAlias := true } (sl 201 2) (pcv 201) 60

theorem eq3 : ∀ l < 4, (BitVec.ofNat 64 l == 3#64) = decide (l = 3) := by decide

theorem sp_eq (V : Env s0 gd p authTop) (a b : Nat) (ha : a < 160) (hb : b < 160) :
    (BitVec.ofNat 64 (spn s0 + a) = BitVec.ofNat 64 (spn s0 + b)) = (a = b) := by
  have h := V.spn_spec
  apply propext
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
  omega

theorem sp_valid (V : Env s0 gd p authTop) (a : Nat) (ha : a + 8 ≤ 160) (h8 : a % 8 = 0) : accessValid (BitVec.ofNat 64 (spn s0 + a)) 8 = true := by
  have h := V.spn_spec
  exact ofNat_valid (by omega) (by omega)

theorem sp_off (a : Nat) : BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 a = BitVec.ofNat 64 (spn s0 + a) := bv_ofNat_add _ _

/-- The two stored message nodes, and the address of the next path slot. -/
def MsgAt (s0 t : MachineState) (m : Node × Node) : Prop := NdA t (spn s0 + 104) m.1 ∧ NdA t (spn s0 + 128) m.2
def PtrAt (s0 t : MachineState) (P : Nat) : Prop := t.getMem (BitVec.ofNat 64 (spn s0 + 152)) = BitVec.ofNat 64 (mnodeA P)

/-! ### Before the climb -/

abbrev initClob : List Reg := [.x1, .x5, .x6, .x10, .x11, .x20, .x21, .x22, .x23, .x24, .x25, .x26]

theorem climb_init (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l tree P : Nat} (hl : l < 4) (hR : LR s0 l tree (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 134) {ans : BitVec 256} (hn : NodeRegs s .x10 .x11 .x12 (merkleNodeOf ans)) (hP : PtrAt s0 s P) :
    ∃ t n, n ≤ 27 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 151 ∧ t.getReg .x5 = BitVec.ofNat 64 0x1360 ∧
      Nd s0 l tree (gd.pos.leafAt l) P (shallow l (gd.pos.leafAt l)) (leafIdx l (gd.pos.leafAt l)) (p.non l) (merkleNodeOf ans) t ∧ RegsPreserved initClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ initClob, r ∈ initClob := fun _ h => h
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have k3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have aN : BitVec.ofNat 64 l <<< 3 + 6688#64 = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> rfl
  have gN : s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = BitVec.ofNat 64 (p.non l) := by
    rw [V.get hF _ (by unfold Saf; omega), ← V.sig.nonce l (by omega)]
    exact congrArg _ (by interval_cases l <;> rfl)
  have vN := ofNat_valid (a := 0x1a20 + 8 * l) (by omega) (by omega)
  have s1 := stp b154 (by decide) s hpc (by
    simp only [Result.obligs, b154.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hR.x9, hR.x8, k3, aN, and_true]
    exact ⟨hval 0 (by decide), vN⟩)
  have p2 : (b154.res.toState s).pc = pcv 144 := rfl
  have r1 : RegsPreserved initClob s (b154.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b154.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have n1 : (b154.res.toState s).getReg .x20 = nodeLo0 (merkleNodeOf ans) := hn.1
  have n2 : (b154.res.toState s).getReg .x21 = nodeLo1 (merkleNodeOf ans) := hn.2.1
  have n3 : (b154.res.toState s).getReg .x22 = BitVec.ofNat 64 (p.non l) <<< 33 := by
    simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, BinOp.eval, hR.x8, k3, aN, gN]; rfl
  have ld : s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l)) = BitVec.ofNat 64 (htHeight l) := by
    refine Eq.trans ?_ (hrow 0 (by decide))
    exact congrArg s.getMem (BitVec.add_zero _).symm
  have x2 : (b154.res.toState s).getReg .x23 = BitVec.ofNat 64 (climbN l) := by
    simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, BinOp.eval, hR.x9, hR.x8, BitVec.add_zero, ld]
    interval_cases l <;> decide
  generalize b154.res.toState s = v at *
  have r2 := r1
  have mv := m1
  have v9 := (r2 .x9 (by decide)).trans hR.x9
  have s3 := stp b165 (by decide) v p2 (by
    simp only [Result.obligs, b165.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]
    exact hval 13 (by decide))
  have rw3 : RegsPreserved [.x1, .x10, .x11] v (b165.res.toState v) := SymState.regsPreserved rfl v _
  have m3 : ∀ a, (b165.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have a3 : (b165.res.toState v).getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) := (r2 .x19 (by decide)).trans hR.x19
  have b3 : (b165.res.toState v).getReg .x11 = BitVec.ofNat 64 (htDeep l) := by
    refine Eq.trans ?_ (hrow 13 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b165.res, RegFile.get, E.eval, BinOp.eval, v9, mv]
  have p3 : (b165.res.toState v).pc = VF_PC_leaf_pos := rfl
  have l3 : (b165.res.toState v).getReg .x1 = pcv 147 := rfl
  generalize b165.res.toState v = w at *
  obtain ⟨y, s4, y10, y11, yp, yr, ym⟩ := leafPos_spec codeAt_VF_leaf_pos w p3 l _ hl (leafAt_lt _ _ hl) a3 b3
  have ry : RegsPreserved [.x1, .x5, .x10, .x11] v y := rw3.trans yr (by decide) (by decide)
  have r4 : RegsPreserved initClob s y := r2.trans ry hid (by decide)
  have m4 : ∀ a, y.getMem a = s.getMem a := fun a => (ym a (by simp)).trans (m3 a)
  have y2 := (r4 .x2 (by decide)).trans hR.x2
  have y27 := (r4 .x3 (by decide)).trans hR.x3
  have s5 := stpK b168 (by decide) y (by rw [yp, l3]; decide) y27 (by
    simp only [Result.obligs, b168.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y2, and_true]
    exact (sp_off (s0 := s0) 152).symm ▸ sp_valid V 152 (by decide) (by decide))
  have r5 : RegsPreserved initClob s (b168.res.toState y) := r4.trans (regsPreservedK (clob := initClob) rfl rfl y _ y27) hid hid
  refine ⟨_, _, ?_, ((s1.trans s3).trans s4).trans s5, rfl, rfl, ⟨hR.keep r5 (by decide), ?_, ?_, merkle_hiBit_zero (inMerkle_merkleNodeOf ans), ?_, ?_, ?_, y10, y11⟩,
    r5, fun a => (SymState.memEq_of_nil rfl y _ a).trans (m4 a)⟩
  · change 10 + 3 + 7 + 4 ≤ 27; omega
  · exact (ry .x20 (by decide)).trans n1
  · exact (ry .x21 (by decide)).trans n2
  · exact (ry .x22 (by decide)).trans n3
  · exact (ry .x23 (by decide)).trans x2
  · simp only [Result.toState, SymState.toState_getReg, b168.res, RegFile.get, E.eval, BinOp.eval, y2, m4]
    exact (congrArg s.getMem (sp_off 152)).trans hP

/-! ### After the climb -/

theorem sp_frame (V : Env s0 gd p authTop) {a : Word} {ws : SymMem} {u : MachineState} (ha : a.toNat < spn s0 + 104 ∨ spn s0 + 160 ≤ a.toNat)
    (h : ∀ kv ∈ ws, ∃ k, 104 ≤ k ∧ k < 160 ∧ kv.1.eval u = BitVec.ofNat 64 (spn s0 + k)) : memEval u ws a = u.getMem a := by
  apply memEval_eq_of_ne
  intro kv hkv e
  obtain ⟨k, h1, h2, h3⟩ := h kv hkv
  have hs := V.spn_spec
  rw [h3] at e
  rw [e, bv_ofNat_toNat_of_lt (by omega)] at ha
  omega

private theorem nx_add (x c d e : Nat) (h : c + d = e) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 c + BitVec.ofNat 64 d = BitVec.ofNat 64 (x + e) := by
  subst h; rw [BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]

private theorem nx_sub (x c d e : Nat) (h : d = c + e) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 c + BitVec.ofNat 64 d = BitVec.ofNat 64 (x + e) := by
  subst h; rw [← bv_ofNat_add c e, ← BitVec.add_assoc, BitVec.sub_add_cancel, bv_ofNat_add]

abbrev nxClob : List Reg := [.x5, .x6, .x7, .x8, .x24, .x28, .x29]

/-- Layers 0 to 2, after the sibling load: store the pair that the next layer signs. -/
theorem next_go (V : Env s0 gd p authTop) {s : MachineState} {l tree lf P k idx : Nat} {cur sib : Node} (hl : l < 3) (hpc : s.pc = pcv 187)
    (H : Nd s0 l tree lf (P + 1) k idx 0 cur s) (h6 : s.getReg .x6 = nodeLo0 sib) (h7 : s.getReg .x7 = nodeLo1 sib) (gh : nodeHiBit sib = 0) :
    ∃ t n, n ≤ 17 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 12 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t (order idx cur sib) ∧ PtrAt s0 t (P + 1) ∧
      RegsPreserved nxClob s t ∧ MemEqOutside [(spn s0 + 104, spn s0 + 160)] s t := by
  have hid : ∀ r ∈ nxClob, r ∈ nxClob := fun _ h => h
  have s1 := stp b211 (by decide) s hpc (by simp [Result.obligs, b211.res, Oblig.all])
  have p1 : (b211.res.toState s).pc = pcv 189 := by
    simp only [Result.toState, SymState.toState_pc, b211.res, E.eval, CmpOp.eval, H.lr.x8, eq3 l (by omega), show ¬ l = 3 by omega, decide_false]
    rfl
  have r1 : RegsPreserved nxClob s (b211.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b211.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u24 : (b211.res.toState s).getReg .x24 = BitVec.ofNat 64 (mnodeA (P + 1)) := H.x24
  have h6' : (b211.res.toState s).getReg .x6 = nodeLo0 sib := ((SymState.regsPreserved (clob := [.x28]) rfl s _) .x6 (by decide)).trans h6
  have h7' : (b211.res.toState s).getReg .x7 = nodeLo1 sib := ((SymState.regsPreserved (clob := [.x28]) rfl s _) .x7 (by decide)).trans h7
  have u8 : (b211.res.toState s).getReg .x8 = BitVec.ofNat 64 l := H.lr.x8
  have hu28 : (b211.res.toState s).getReg .x28 = 3#64 := rfl
  generalize b211.res.toState s = u at *
  have o152 := sp_off (s0 := s0) 152
  have vs := sp_valid V 152 (by decide) (by decide)
  have u2 := (r1 .x2 (by decide)).trans H.lr.x2
  have u20 := (r1 .x20 (by decide)).trans H.x20
  have u28 : u.getReg .x28 = 3#64 := hu28
  have s2 := stp b213 (by decide) u p1 (by simp [Result.obligs, b213.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2, o152, vs])
  have p2 : (b213.res.toState u).pc = pcv 195 := rfl
  have n6 : (b213.res.toState u).getReg .x6 = nodeLo0 sib := ((SymState.regsPreserved (clob := [.x5, .x29]) rfl u _) .x6 (by decide)).trans h6'
  have n7 : (b213.res.toState u).getReg .x7 = nodeLo1 sib := ((SymState.regsPreserved (clob := [.x5, .x29]) rfl u _) .x7 (by decide)).trans h7'
  have hk : ((3#64 : Word) <<< ((BitVec.ofNat 64 idx &&& 1#64).toNat % 64)) <<< (3 % 64) = BitVec.ofNat 64 (24 + 24 * (idx % 2)) := by
    rw [and_one]; rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> rw [h] <;> decide
  have n5 : (b213.res.toState u).getReg .x5 = BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 (24 + 24 * (idx % 2)) := by
    rw [← hk]; simp only [Result.toState, SymState.toState_getReg, b213.res, RegFile.get, E.eval, BinOp.eval, u2, u28, (r1 .x25 (by decide)).trans H.x25]; rfl
  have n29 : (b213.res.toState u).getReg .x29 = BitVec.ofNat 64 (spn s0) - BitVec.ofNat 64 (24 + 24 * (idx % 2)) := by
    rw [← hk]; simp only [Result.toState, SymState.toState_getReg, b213.res, RegFile.get, E.eval, BinOp.eval, u2, u28, (r1 .x25 (by decide)).trans H.x25]; rfl
  have r2 : RegsPreserved nxClob s (b213.res.toState u) := r1.trans (SymState.regsPreserved (clob := nxClob) rfl u _) hid hid
  have v152 : (b213.res.toState u).getMem (BitVec.ofNat 64 (spn s0 + 152)) = BitVec.ofNat 64 (mnodeA (P + 1)) := by
    simp only [Result.toState, SymState.toState_getMem, b213.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, u24, o152, if_true]
  have m2 : MemEqOutside [(spn s0 + 104, spn s0 + 160)] s (b213.res.toState u) := fun a ha => by
    rw [← m1]
    refine sp_frame V (by simpa using ha) ?_
    simp only [b213.res, List.forall_mem_cons, Addr.eval, E.eval, u2, o152]
    exact ⟨⟨152, by decide, by decide, rfl⟩, by simp⟩
  have w8 : (b213.res.toState u).getReg .x8 = BitVec.ofNat 64 l := u8
  generalize b213.res.toState u = v at *
  have c20 := (r2 .x20 (by decide)).trans H.x20
  have c21 := (r2 .x21 (by decide)).trans H.x21
  have c22 : v.getReg .x22 = BitVec.ofNat 64 0 := ((r2 .x22 (by decide)).trans H.x22).trans (by decide)
  have w2 := (r2 .x2 (by decide)).trans H.lr.x2
  obtain ⟨y, n, hn, s3, p3, q3, t3, r3, m3⟩ : ∃ y n, n ≤ 6 ∧ Steps verifyImage v n n y ∧ y.pc = pcv 201 ∧ MsgAt s0 y (order idx cur sib) ∧ PtrAt s0 y (P + 1) ∧
      RegsPreserved [] v y ∧ MemEqOutside [(spn s0 + 104, spn s0 + 160)] v y := by
    unfold PtrAt
    rcases Nat.mod_two_eq_zero_or_one idx with h | h
    · have a0 : v.getReg .x5 + BitVec.ofNat 64 80 = BitVec.ofNat 64 (spn s0 + 104) := by rw [n5, h]; exact nx_add _ _ _ _ (by omega)
      have a1 : v.getReg .x5 + BitVec.ofNat 64 88 = BitVec.ofNat 64 (spn s0 + 112) := by rw [n5, h]; exact nx_add _ _ _ _ (by omega)
      have a2 : v.getReg .x5 + BitVec.ofNat 64 96 = BitVec.ofNat 64 (spn s0 + 120) := by rw [n5, h]; exact nx_add _ _ _ _ (by omega)
      have a3 : v.getReg .x29 + BitVec.ofNat 64 152 = BitVec.ofNat 64 (spn s0 + 128) := by rw [n29, h]; exact nx_sub _ _ _ _ (by omega)
      have a4 : v.getReg .x29 + BitVec.ofNat 64 160 = BitVec.ofNat 64 (spn s0 + 136) := by rw [n29, h]; exact nx_sub _ _ _ _ (by omega)
      have a5 : v.getReg .x29 + BitVec.ofNat 64 168 = BitVec.ofNat 64 (spn s0 + 144) := by rw [n29, h]; exact nx_sub _ _ _ _ (by omega)
      refine ⟨_, _, by decide, stp b223 (by decide) v p2 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl v _, fun a ha => ?_⟩
      · simp only [Result.obligs, b223.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a0, a1, a2, a3, a4, a5]
        simp [sp_valid V]
      · simp only [order, if_pos h, MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, b223.res, memEval, Addr.eval, E.eval, a0, a1, a2, a3, a4, a5,
          Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c20, c21, c22, n6, n7, H.hb, gh, and_self]
      · rw [← v152]
        simp only [Result.toState, SymState.toState_getMem, b223.res, memEval, Addr.eval, E.eval, a0, a1, a2, a3, a4, a5,
          sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_false]
      · refine sp_frame V (by simpa using ha) ?_
        simp only [b223.res, List.forall_mem_cons, Addr.eval, E.eval, a0, a1, a2, a3, a4, a5]
        exact ⟨⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩, ⟨120, by decide, by decide, rfl⟩, ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩, by simp⟩
    · have a0 : v.getReg .x5 + BitVec.ofNat 64 80 = BitVec.ofNat 64 (spn s0 + 128) := by rw [n5, h]; exact nx_add _ _ _ _ (by omega)
      have a1 : v.getReg .x5 + BitVec.ofNat 64 88 = BitVec.ofNat 64 (spn s0 + 136) := by rw [n5, h]; exact nx_add _ _ _ _ (by omega)
      have a2 : v.getReg .x5 + BitVec.ofNat 64 96 = BitVec.ofNat 64 (spn s0 + 144) := by rw [n5, h]; exact nx_add _ _ _ _ (by omega)
      have a3 : v.getReg .x29 + BitVec.ofNat 64 152 = BitVec.ofNat 64 (spn s0 + 104) := by rw [n29, h]; exact nx_sub _ _ _ _ (by omega)
      have a4 : v.getReg .x29 + BitVec.ofNat 64 160 = BitVec.ofNat 64 (spn s0 + 112) := by rw [n29, h]; exact nx_sub _ _ _ _ (by omega)
      have a5 : v.getReg .x29 + BitVec.ofNat 64 168 = BitVec.ofNat 64 (spn s0 + 120) := by rw [n29, h]; exact nx_sub _ _ _ _ (by omega)
      refine ⟨_, _, by decide, stp b223 (by decide) v p2 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl v _, fun a ha => ?_⟩
      · simp only [Result.obligs, b223.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a0, a1, a2, a3, a4, a5]
        simp [sp_valid V]
      · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega), MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, b223.res, memEval, Addr.eval, E.eval, a0, a1, a2, a3, a4, a5,
          Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c20, c21, c22, n6, n7, H.hb, gh, and_self]
      · rw [← v152]
        simp only [Result.toState, SymState.toState_getMem, b223.res, memEval, Addr.eval, E.eval, a0, a1, a2, a3, a4, a5,
          sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_false]
      · refine sp_frame V (by simpa using ha) ?_
        simp only [b223.res, List.forall_mem_cons, Addr.eval, E.eval, a0, a1, a2, a3, a4, a5]
        exact ⟨⟨120, by decide, by decide, rfl⟩, ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩, ⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩, by simp⟩
  have s4 := stp b236 (by decide) y p3 (by simp [Result.obligs, b236.res, Oblig.all])
  have m4 : ∀ a, (b236.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
  refine ⟨_, _, ?_, ((s1.trans s2).trans s3).trans s4, rfl, ?_, ?_, (m4 _).trans t3, ?_, fun a ha => (m4 a).trans ((m3 a ha).trans (m2 a ha))⟩
  · change 2 + 6 + n + 2 ≤ 17; omega
  · simp only [Result.toState, SymState.toState_getReg, b236.res, RegFile.get, E.eval, BinOp.eval, r3 .x8 (by decide), w8]
    exact bv_ofNat_add _ _
  · simpa only [MsgAt, NdA, m4] using q3
  · exact (r2.trans r3 hid (by decide)).trans (SymState.regsPreserved (clob := nxClob) rfl y _) hid hid

/-- Layers 0 to 2: at the loop head on top of the tree, load the sibling, leave the loop, and store the pair. -/
theorem next_layer (V : Env s0 gd p authTop) {s : MachineState} {l tree lf P k idx : Nat} {cur sib : Node} (hl : l < 3) (hpc : s.pc = pcv 151)
    (hk : k = climbN l) (hP : P < 36)
    (H : Nd s0 l tree lf (P + 1) k idx 0 cur s) (hx5 : s.getReg .x5 = BitVec.ofNat 64 (mnodeA P)) (hs : Sib s (mnodeA P) cur sib) :
    ∃ t n, n ≤ 23 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 12 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t (order idx cur sib) ∧ PtrAt s0 t (P + 1) ∧
      RegsPreserved nxClob s t ∧ MemEqOutside [(spn s0 + 104, spn s0 + 160)] s t := by
  have e8 : BitVec.ofNat 64 (mnodeA P) + 8#64 = BitVec.ofNat 64 (mnodeA P + 8) := bv_ofNat_add _ _
  have e24 : BitVec.ofNat 64 (mnodeA P) + 24#64 = BitVec.ofNat 64 (mnodeA P + 24) := bv_ofNat_add _ _
  have v0 := ofNat_valid (a := mnodeA P) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have v8 := ofNat_valid (a := mnodeA P + 8) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have v24 := ofNat_valid (a := mnodeA P + 24) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  obtain ⟨g0, g8, gh⟩ := hs
  have s0' := stp bL (by decide) s hpc (by simp [Result.obligs, bL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5, e8, e24, v0, v8, v24])
  have p0 : (bL.res.toState s).pc = pcv 187 := by
    have h9 := climbN_le l (by omega)
    simp only [Result.toState, SymState.toState_pc, bL.res, E.eval, BinOp.eval, CmpOp.eval, H.x26, H.x23]
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp [show ¬ k < climbN l by omega] <;> rfl
  have r0 : RegsPreserved [.x6, .x7] s (bL.res.toState s) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (bL.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have w6 : (bL.res.toState s).getReg .x6 = nodeLo0 sib := by
    rw [← g0, ← H.x20]; simp only [Result.toState, SymState.toState_getReg, bL.res, RegFile.get, E.eval, BinOp.eval, hx5, e24]
  have w7 : (bL.res.toState s).getReg .x7 = nodeLo1 sib := by
    rw [← g8]; simp only [Result.toState, SymState.toState_getReg, bL.res, RegFile.get, E.eval, BinOp.eval, hx5, e8]
  have H' : Nd s0 l tree lf (P + 1) k idx 0 cur (bL.res.toState s) :=
    ⟨H.lr.keep r0 (by decide), (r0 .x20 (by decide)).trans H.x20, (r0 .x21 (by decide)).trans H.x21, H.hb, (r0 .x22 (by decide)).trans H.x22,
      (r0 .x23 (by decide)).trans H.x23, (r0 .x24 (by decide)).trans H.x24, (r0 .x25 (by decide)).trans H.x25, (r0 .x26 (by decide)).trans H.x26⟩
  obtain ⟨t, n, hn, s1, q1, q2, q3, q4, q5, q6⟩ := next_go V hl p0 H' w6 w7 gh
  exact ⟨t, _, by change 6 + n ≤ 23; omega, s0'.trans s1, q1, q2, q3, q4, r0.trans q5 (by decide) (fun _ h => h), fun a ha => (q6 a ha).trans (m0 a)⟩

/-! ### The whole tail -/

/-- End of `verifyLayerM`, from the leaf node. -/
def tailM (q : HTPos) (sg : ParsedSig) (authTop : Nat) (auth0 : Node) (l : Nat) (leaf : Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) := do
  let tree := htTree l q.nat
  let lf := q.leafAt l
  let s := shallow l lf
  let i := leafIdx l lf
  let o := order i leaf auth0
  let ans ← hQuery (wireHN l tree (i / 2) s (sg.non l) o.1 o.2)
  let n := pathLen l lf - 2
  let nd ← climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt q sg (laySlot q l + (k - s - 1))) n (s + 1) (i / 2) (merkleNodeOf ans)
  let t := order (i / 2 ^ (n + 1)) nd (if l = 3 then topJoin authTop nd else sibAt q sg (laySlot q l + n) nd)
  if l = 3 then do
    let raw ← hQuery (wireHN 3 tree 0 8 0 t.1 t.2)
    pure (some ((0, 0), pkRootOf raw))
  else pure (some (t, 0))

/-- What a finished layer leaves. -/
def Done (q : HTPos) (s0 t : MachineState) (l : Nat) (r : (Node × Node) × PublicKey) : Prop :=
  (l < 3 ∧ t.pc = pcv 12 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ t.getReg .x3 = 0x1000#64 ∧ MsgAt s0 t r.1 ∧ PtrAt s0 t (laySlot q (l + 1))) ∨
    (l = 3 ∧ t.pc = 0x10c4#64 ∧ ∃ raw, HoutAt t raw ∧ r.2 = pkRootOf raw)

theorem leafIdx_lt (l lf : Nat) (hl : l < 4) (h : lf < htN l) : leafIdx l lf < 1024 := by
  unfold leafIdx
  split_ifs <;> interval_cases l <;> simp only [htN, htDeep] at * <;> omega

/-- Two nodes are left below the root. -/
theorem top_idx (lf : Nat) (h : lf < htN 3) : leafIdx 3 lf / 2 ^ (pathLen 3 lf - 2 + 1) / 2 = 0 := by
  unfold leafIdx pathLen shallow
  simp only [htN, htDeep, htHeight] at *
  split_ifs <;> norm_num <;> omega

abbrev tlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (spn s0 + 104, spn s0 + 160)]

theorem tail_spec (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l : Nat} (hl : l < 4) (hR : LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 134) {la : BitVec 256} {auth0 : Node} (hn : NodeRegs s .x10 .x11 .x12 (merkleNodeOf la)) (h0 : A0 s auth0) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (tailM gd.pos p authTop auth0 l (merkleNodeOf la)) 725 (fun t o c => ∃ r, o = some r ∧ Done gd.pos s0 t l r ∧ RegsPreserved allClob s t ∧
      MemEqOutside (tlRng s0) s t ∧ Cost c 700 9) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hlf := leafAt_lt gd.pos l hl
  have hs1 := shallow_le l _ hl hlf
  have hslot := lay_slots gd.pos l hl
  have hH : htHeight l = 9 + (if l = 1 then 1 else 0) := by interval_cases l <;> rfl
  have hc : climbN l = if l = 3 then 9 else htHeight l - 1 := rfl
  have hi := leafIdx_lt _ _ hl hlf
  have hpl : pathLen l (gd.pos.leafAt l) = htHeight l - shallow l (gd.pos.leafAt l) := rfl
  have hnc : p.non l < 128 := by
    unfold ParsedSig.non; rw [dif_pos (by omega)]
    exact (V.enc.2.1 ⟨l, by omega⟩).trans ((by decide : ∀ t < 5, mNonce t < 128) l (by omega))
  obtain ⟨u, n0, hn0, s1, up, u5, H, ur, um⟩ := climb_init V hF hl hR hpc hn hP
  have hSib : Sib u 0x1360 (merkleNodeOf la) auth0 := by
    obtain ⟨a1, a2, a3, a4⟩ := h0
    refine ⟨?_, (um _).trans a2, a4⟩
    rw [um, um, a1, a3, BitVec.zero_and, BitVec.or_zero]
  have hfirst := simPre s1 (body_spec hl (by split_ifs at hH hc <;> omega) hi hnc H up u5 (by decide) (by decide) hSib)
    (Q := fun t ans c => t.pc = atPc l (shallow l (gd.pos.leafAt l) + 1) ∧ Nd s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) (laySlot gd.pos l + 1) (shallow l (gd.pos.leafAt l) + 1)
      (leafIdx l (gd.pos.leafAt l) / 2) 0 (merkleNodeOf ans) t ∧ t.getReg .x5 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l)) ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 97 1)
    (fun t ans c h => by
      obtain ⟨q1, q2, qx5, -, q4, q5, q6⟩ := h
      exact ⟨q1, q2, qx5, (ur.mono (by decide)).trans (q4.mono (c₂ := allClob) (by decide)) hid hid, fun a ha => (q5 a ha).trans (um a), costMono (costAdd (costSteps _ _) q6) (by omega) (by decide)⟩)
  unfold tailM
  simp only
  generalize hsh : shallow l (gd.pos.leafAt l) = sh at *
  generalize hix : leafIdx l (gd.pos.leafAt l) = ix at *
  generalize hm : pathLen l (gd.pos.leafAt l) - 2 = m at *
  have h15 : l % 2 ≤ 1 := by omega
  have hm8 : m ≤ 8 ∧ sh + 1 + m = htHeight l - 1 := by split_ifs at hH <;> omega
  refine (SimRun.bind_flat hfirst (m₂ := 69 * m + 77) (fun t ans c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, tx5, t3, t4, t5⟩ := ht
  have hloop := climb_loop V (tree := htTree l gd.pos.nat) (lf := gd.pos.leafAt l) (b := laySlot gd.pos l) (sh := sh) hl (by split_ifs at hslot <;> omega) m (sh + 1) (ix / 2) (merkleNodeOf ans) t le_rfl
    hm8.2 (by omega) (hF.step t4 (by simp)) (by rw [show sh + 1 - sh - 1 = 0 by omega]; exact t2) (by rw [show sh + 1 - sh - 1 = 0 by omega]; exact tx5) t1
  refine SimRun.bind_flat hloop (m₂ := 77) (fun v nd c' hv _ => ?_)
  obtain ⟨v1, v2, vx5, v3, v4, v5⟩ := hv
  rw [show htHeight l - 1 - sh - 1 = m by omega] at v2 vx5
  rw [Nat.div_div_eq_div_mul, ← pow_succ'] at v2
  have rv : RegsPreserved allClob s v := t3.trans (v3.mono (c₂ := allClob) (by decide)) hid hid
  have mv : MemEqOutside [(0x1000, 0x1060)] s v := t4.trans v4
  have hFv : Fr s0 v := hF.step mv (by simp)
  by_cases h3 : l = 3
  · subst h3
    simp only [if_true] at hslot ⊢
    rw [hslot] at v2 vx5
    have hk : htHeight 3 - 1 = 8 := rfl
    rw [hk] at v1 v2
    have hz : ix / 2 ^ (m + 1) / 2 = 0 := by rw [← hix, ← hm]; exact top_idx _ hlf
    have hq := turn_spec (by decide) (by decide) (lt_of_le_of_lt (Nat.div_le_self _ _) hi) le_rfl v2 vx5 v1 (top_sib V hFv nd)
    rw [hz] at hq
    refine (SimRun.bind_flat hq (m₂ := 8) (fun w raw c2 hw _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, wx5, w3, w4, w5, w6⟩ := hw
    have e8 : BitVec.ofNat 64 (mnodeA (36 + 1)) + 8#64 = BitVec.ofNat 64 (mnodeA (36 + 1) + 8) := bv_ofNat_add _ _
    have e24 : BitVec.ofNat 64 (mnodeA (36 + 1)) + 24#64 = BitVec.ofNat 64 (mnodeA (36 + 1) + 24) := bv_ofNat_add _ _
    have a0 := ofNat_valid (a := mnodeA (36 + 1)) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
    have a8 := ofNat_valid (a := mnodeA (36 + 1) + 8) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
    have a24 := ofNat_valid (a := mnodeA (36 + 1) + 24) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
    have s1 := stp bL (by decide) w w1 (by simp [Result.obligs, bL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, wx5, e8, e24, a0, a8, a24])
    have p1 : (bL.res.toState w).pc = pcv 187 := by
      simp only [Result.toState, SymState.toState_pc, bL.res, E.eval, BinOp.eval, CmpOp.eval, w2.x26, w2.x23]
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
      decide
    have r1 : RegsPreserved [.x6, .x7] w (bL.res.toState w) := SymState.regsPreserved rfl w _
    have m1 : ∀ a, (bL.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have x8' := (r1 .x8 (by decide)).trans w2.lr.x8
    generalize bL.res.toState w = w' at *
    have s2 := stp b211 (by decide) w' p1 (by simp [Result.obligs, b211.res, Oblig.all])
    have m2 : ∀ a, (b211.res.toState w').getMem a = w'.getMem a := SymState.memEq_of_nil rfl w' _
    refine simPure _ (s1.trans s2) ⟨_, rfl, Or.inr ⟨rfl, ?_, raw, fun i hi => (m2 _).trans ((m1 _).trans (w3 i hi)), rfl⟩,
      ((rv.trans (w4.mono (c₂ := allClob) (by decide)) hid hid).trans (r1.mono (c₂ := allClob) (by decide)) hid hid).trans
        (SymState.regsPreserved (clob := allClob) rfl w' _) hid hid,
      fun a ha => (m2 a).trans ((m1 a).trans ((mv.trans w5) a fun r hr => ha r (by simp at hr; simp [hr]))),
      costMono (costAdd t5 (costAdd v5 (costAdd w6 (costSteps _ _)))) (by change _ + (_ + (_ + (6 + 2))) ≤ _; omega) (by omega)⟩
    simp only [Result.toState, SymState.toState_pc, b211.res, E.eval, CmpOp.eval, x8']
    rfl
  · simp only [if_neg h3] at hslot ⊢
    rw [atPc] at v1
    obtain ⟨w, k, hk, s2, w1, w2, w3, w4, w5, w6⟩ := next_layer V (by omega) v1 (by rw [hc, if_neg h3]) hslot.1 v2 vx5 (slot_sib V hFv hslot.1 nd)
    refine (simPure _ s2 ⟨_, rfl, Or.inl ⟨by omega, w1, w2, (w5 .x3 (by decide)).trans v2.lr.x3, w3, by rw [hslot.2]; exact w4⟩, rv.trans (w5.mono (c₂ := allClob) (by decide)) hid hid,
      fun a ha => (w6 a fun r hr => ha r (by simp at hr; simp [hr])).trans (mv a fun r hr => ha r (by simp at hr; simp [hr])),
      costMono (costAdd t5 (costAdd v5 (costSteps _ _))) (by omega) (by omega)⟩).conseq (by omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.S2769.Machine.HtVer
