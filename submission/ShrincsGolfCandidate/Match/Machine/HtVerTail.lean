import ShrincsGolfCandidate.Match.Machine.HtVerClimb
import ShrincsGolfCandidate.Match.Machine.HtVerHead

/-! # `ht_verify`: before and after the climb -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_ht_verify CODE_run_chain CODE_hash_merge_m CODE_hout_nodem CODE_hout_node_c1 CODE_unrank_wots
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {pk : PublicKey} {gd : GoodDigest} {p : ParsedSig} {carry : Nat}

shrincs_block b146 := symRun { noAlias := true } (sl 146 9) (pcv 146) 60
shrincs_block b155 := symRun { noAlias := true } (sl 155 3) (pcv 155) 60
shrincs_block b158 := symRun { noAlias := true } (sl 158 5) (pcv 158) 60
shrincs_block b200 := symRun { noAlias := true } (sl 200 2) (pcv 200) 60
shrincs_block b202 := symRun { noAlias := true } (sl 202 10) (pcv 202) 60
shrincs_block b212 := symRun { noAlias := true } (sl 212 7) (pcv 212) 60
shrincs_block b219 := symRun { noAlias := true } (sl 219 6) (pcv 219) 60
shrincs_block b225 := symRun { noAlias := true } (sl 225 2) (pcv 225) 60

theorem eq3 : ∀ l < 4, (BitVec.ofNat 64 l == 3#64) = decide (l = 3) := by decide

theorem sp_eq (V : Env s0 pk gd p carry) (a b : Nat) (ha : a < 160) (hb : b < 160) :
    (BitVec.ofNat 64 (spn s0 + a) = BitVec.ofNat 64 (spn s0 + b)) = (a = b) := by
  have h := V.spn_spec
  apply propext
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
  omega

theorem sp_valid (V : Env s0 pk gd p carry) (a : Nat) (ha : a + 8 ≤ 160) (h8 : a % 8 = 0) : accessValid (BitVec.ofNat 64 (spn s0 + a)) 8 = true := by
  have h := V.spn_spec
  exact ofNat_valid (by omega) (by omega)

theorem sp_off (a : Nat) : BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 a = BitVec.ofNat 64 (spn s0 + a) := bv_ofNat_add _ _

/-- The two stored message nodes, and the address of the next path slot. -/
def MsgAt (s0 t : MachineState) (m : Node × Node) : Prop := NdA t (spn s0 + 104) m.1 ∧ NdA t (spn s0 + 128) m.2
def PtrAt (s0 t : MachineState) (P : Nat) : Prop := t.getMem (BitVec.ofNat 64 (spn s0 + 152)) = BitVec.ofNat 64 (mnodeA P)

/-! ### Before the climb -/

abbrev initClob : List Reg := [.x1, .x5, .x6, .x10, .x11, .x20, .x21, .x22, .x23, .x24, .x25, .x26]

theorem climb_init (V : Env s0 pk gd p carry) {s : MachineState} (hF : Fr s0 s) {l tree P : Nat} (hl : l < 4) (hR : LR s0 l tree (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 146) {ans : BitVec 256} (hn : NodeRegs s .x10 .x11 .x12 (merkleNodeOf ans)) (hP : PtrAt s0 s P) :
    ∃ t n, n ≤ 27 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 165 ∧ t.getReg .x5 = BitVec.ofNat 64 0x1360 ∧
      Nd s0 l tree (gd.pos.leafAt l) P (shallow l (gd.pos.leafAt l)) (leafIdx l (gd.pos.leafAt l)) (p.non l) (merkleNodeOf ans) t ∧ RegsPreserved initClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ initClob, r ∈ initClob := fun _ h => h
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have k3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have aN : 8192#64 + BitVec.ofNat 64 l <<< 3 + 18446744073709550112#64 = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> rfl
  have gN : s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = BitVec.ofNat 64 (p.non l) := by
    rw [V.get hF _ (by unfold Saf; omega), ← V.sig.nonce l (by omega)]
    exact congrArg _ (by interval_cases l <;> rfl)
  have vN := ofNat_valid (a := 0x1a20 + 8 * l) (by omega) (by omega)
  have s1 := stp b146 (by decide) s hpc (by
    simp only [Result.obligs, b146.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hR.x4, hR.x9, hR.x8, k3, aN, and_true]
    exact ⟨hval 0 (by decide), vN⟩)
  have p2 : (b146.res.toState s).pc = pcv 155 := rfl
  have r2 : RegsPreserved initClob s (b146.res.toState s) := SymState.regsPreserved rfl s _
  have mv : ∀ a, (b146.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have n1 : (b146.res.toState s).getReg .x20 = nodeLo0 (merkleNodeOf ans) := hn.1
  have n2 : (b146.res.toState s).getReg .x21 = nodeLo1 (merkleNodeOf ans) := hn.2.1
  have n3 : (b146.res.toState s).getReg .x22 = BitVec.ofNat 64 (p.non l) <<< 33 := by
    simp only [Result.toState, SymState.toState_getReg, b146.res, RegFile.get, E.eval, BinOp.eval, hR.x4, hR.x8, k3, aN, gN]; rfl
  have x2 : (b146.res.toState s).getReg .x23 = BitVec.ofNat 64 (climbN l) := by
    have h0 : s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l)) = BitVec.ofNat 64 (htHeight l) :=
      (congrArg s.getMem (BitVec.add_zero _).symm).trans (hrow 0 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b146.res, RegFile.get, E.eval, BinOp.eval, hR.x9, h0]
    interval_cases l <;> rfl
  generalize b146.res.toState s = v at *
  have v9 := (r2 .x9 (by decide)).trans hR.x9
  have s3 := stp b155 (by decide) v p2 (by
    simp only [Result.obligs, b155.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]
    exact hval 13 (by decide))
  have rw3 : RegsPreserved [.x1, .x10, .x11] v (b155.res.toState v) := SymState.regsPreserved rfl v _
  have m3 : ∀ a, (b155.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have a3 : (b155.res.toState v).getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) := (r2 .x19 (by decide)).trans hR.x19
  have b3 : (b155.res.toState v).getReg .x11 = BitVec.ofNat 64 (htDeep l) := by
    refine Eq.trans ?_ (hrow 13 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b155.res, RegFile.get, E.eval, BinOp.eval, v9, mv]
  have p3 : (b155.res.toState v).pc = VF_PC_leaf_pos := rfl
  have l3 : (b155.res.toState v).getReg .x1 = pcv 158 := rfl
  generalize b155.res.toState v = w at *
  obtain ⟨y, s4, y10, y11, yp, yr, ym⟩ := leafPos_spec codeAt_VF_leaf_pos w p3 l _ hl (leafAt_lt _ _ hl) a3 b3
  have ry : RegsPreserved [.x1, .x5, .x10, .x11] v y := rw3.trans yr (by decide) (by decide)
  have r4 : RegsPreserved initClob s y := r2.trans ry hid (by decide)
  have m4 : ∀ a, y.getMem a = s.getMem a := fun a => (ym a (by simp)).trans (m3 a)
  have y2 := (r4 .x2 (by decide)).trans hR.x2
  have y3 := (r4 .x3 (by decide)).trans hR.x3
  have s5 := stp b158 (by decide) y (by rw [yp, l3]; decide) (by
    simp only [Result.obligs, b158.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y2, and_true]
    exact (sp_off (s0 := s0) 152).symm ▸ sp_valid V 152 (by decide) (by decide))
  have r5 : RegsPreserved initClob s (b158.res.toState y) := r4.trans (SymState.regsPreserved (clob := initClob) rfl y _) hid hid
  refine ⟨_, _, ?_, ((s1.trans s3).trans s4).trans s5, rfl, by simp only [Result.toState, SymState.toState_getReg, b158.res, RegFile.get, E.eval, BinOp.eval, y3]; rfl, ⟨hR.keep r5 (by decide), ?_, ?_, merkle_hiBit_zero (inMerkle_merkleNodeOf ans), ?_, ?_, ?_, y10, y11⟩,
    r5, fun a => (SymState.memEq_of_nil rfl y _ a).trans (m4 a)⟩
  · change 9 + 3 + 7 + 5 ≤ 27; decide
  · exact (ry .x20 (by decide)).trans n1
  · exact (ry .x21 (by decide)).trans n2
  · exact (ry .x22 (by decide)).trans n3
  · exact (ry .x23 (by decide)).trans x2
  · simp only [Result.toState, SymState.toState_getReg, b158.res, RegFile.get, E.eval, BinOp.eval, y2, m4]
    exact (congrArg s.getMem (sp_off 152)).trans hP

/-! ### After the climb -/

theorem sp_frame (V : Env s0 pk gd p carry) {a : Word} {ws : SymMem} {u : MachineState} (ha : a.toNat < spn s0 + 104 ∨ spn s0 + 160 ≤ a.toNat)
    (h : ∀ kv ∈ ws, ∃ k, 104 ≤ k ∧ k < 160 ∧ kv.1.eval u = BitVec.ofNat 64 (spn s0 + k)) : memEval u ws a = u.getMem a := by
  apply memEval_eq_of_ne
  intro kv hkv e
  obtain ⟨k, h1, h2, h3⟩ := h kv hkv
  have hs := V.spn_spec
  rw [h3] at e
  rw [e, bv_ofNat_toNat_of_lt (by omega)] at ha
  omega

abbrev nxClob : List Reg := [.x5, .x6, .x7, .x8, .x24, .x28, .x29]

/-- Layers 0 to 2: store the pair that the next layer signs. -/
theorem next_layer (V : Env s0 pk gd p carry) {s : MachineState} {l tree lf P k idx : Nat} {cur sib : Node} (hl : l < 3) (hpc : s.pc = pcv 200) (hP : P < 36)
    (H : Nd s0 l tree lf P k idx 0 cur s) (hs : Sib s (mnodeA P) cur sib) :
    ∃ t n, n ≤ 21 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 15 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t (order idx cur sib) ∧ PtrAt s0 t (P + 1) ∧
      RegsPreserved nxClob s t ∧ MemEqOutside [(spn s0 + 104, spn s0 + 160)] s t := by
  have hid : ∀ r ∈ nxClob, r ∈ nxClob := fun _ h => h
  have s1 := stp b200 (by decide) s hpc (by simp [Result.obligs, b200.res, Oblig.all])
  have p1 : (b200.res.toState s).pc = pcv 202 := by
    simp only [Result.toState, SymState.toState_pc, b200.res, E.eval, CmpOp.eval, H.lr.x8, eq3 l (by omega), show ¬ l = 3 by omega, decide_false]
    rfl
  have r1 : RegsPreserved nxClob s (b200.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b200.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u24 : (b200.res.toState s).getReg .x24 = BitVec.ofNat 64 (mnodeA P) := H.x24
  have u8 : (b200.res.toState s).getReg .x8 = BitVec.ofNat 64 l := H.lr.x8
  generalize b200.res.toState s = u at *
  have e8 : BitVec.ofNat 64 (mnodeA P) + 8#64 = BitVec.ofNat 64 (mnodeA P + 8) := bv_ofNat_add _ _
  have e24 : BitVec.ofNat 64 (mnodeA P) + 24#64 = BitVec.ofNat 64 (mnodeA P + 24) := bv_ofNat_add _ _
  have e32 : BitVec.ofNat 64 (mnodeA P) + 32#64 = BitVec.ofNat 64 (mnodeA (P + 1)) := (bv_ofNat_add _ _).trans (congrArg _ (by unfold mnodeA; omega))
  have v0 := ofNat_valid (a := mnodeA P) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have v8 := ofNat_valid (a := mnodeA P + 8) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have v24 := ofNat_valid (a := mnodeA P + 24) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have o152 := sp_off (s0 := s0) 152
  have vs := sp_valid V 152 (by decide) (by decide)
  obtain ⟨g0, g8, gh⟩ := hs
  have u2 := (r1 .x2 (by decide)).trans H.lr.x2
  have u20 := (r1 .x20 (by decide)).trans H.x20
  have s2 := stp b202 (by decide) u p1 (by simp [Result.obligs, b202.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u24, u2, e8, e24, o152, v0, v8, v24, vs])
  have p2 : (b202.res.toState u).pc = if idx % 2 = 0 then pcv 212 else pcv 219 := by
    simp only [Result.toState, SymState.toState_pc, b202.res, E.eval, BinOp.eval, CmpOp.eval, r1 .x25 (by decide), H.x25, and_one]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h]
  have n6 : (b202.res.toState u).getReg .x6 = nodeLo0 sib := by
    rw [← g0, ← u20]; simp only [Result.toState, SymState.toState_getReg, b202.res, RegFile.get, E.eval, BinOp.eval, u24, e24, m1]
  have n7 : (b202.res.toState u).getReg .x7 = nodeLo1 sib := by
    rw [← g8]; simp only [Result.toState, SymState.toState_getReg, b202.res, RegFile.get, E.eval, BinOp.eval, u24, e8, m1]
  have n28 : (b202.res.toState u).getReg .x28 = BitVec.ofNat 64 0 := rfl
  have r2 : RegsPreserved nxClob s (b202.res.toState u) := r1.trans (SymState.regsPreserved (clob := nxClob) rfl u _) hid hid
  have v152 : (b202.res.toState u).getMem (BitVec.ofNat 64 (spn s0 + 152)) = BitVec.ofNat 64 (mnodeA (P + 1)) := by
    simp only [Result.toState, SymState.toState_getMem, b202.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, u24, o152, e32, if_true]
  have m2 : MemEqOutside [(spn s0 + 104, spn s0 + 160)] s (b202.res.toState u) := fun a ha => by
    rw [← m1]
    refine sp_frame V (by simpa using ha) ?_
    simp only [b202.res, List.forall_mem_cons, Addr.eval, E.eval, u2, o152]
    exact ⟨⟨152, by decide, by decide, rfl⟩, by simp⟩
  have w8 : (b202.res.toState u).getReg .x8 = BitVec.ofNat 64 l := u8
  generalize b202.res.toState u = v at *
  have c20 := (r2 .x20 (by decide)).trans H.x20
  have c21 := (r2 .x21 (by decide)).trans H.x21
  have c22 : v.getReg .x22 = BitVec.ofNat 64 0 := ((r2 .x22 (by decide)).trans H.x22).trans (by decide)
  have w2 := (r2 .x2 (by decide)).trans H.lr.x2
  have o104 := sp_off (s0 := s0) 104; have o112 := sp_off (s0 := s0) 112; have o120 := sp_off (s0 := s0) 120
  have o128 := sp_off (s0 := s0) 128; have o136 := sp_off (s0 := s0) 136; have o144 := sp_off (s0 := s0) 144
  obtain ⟨y, n, hn, s3, p3, q3, t3, r3, m3⟩ : ∃ y n, n ≤ 7 ∧ Steps verifyImage v n n y ∧ y.pc = pcv 225 ∧ MsgAt s0 y (order idx cur sib) ∧ PtrAt s0 y (P + 1) ∧
      RegsPreserved [] v y ∧ MemEqOutside [(spn s0 + 104, spn s0 + 160)] v y := by
    unfold PtrAt
    rcases Nat.mod_two_eq_zero_or_one idx with h | h
    · rw [if_pos h] at p2
      refine ⟨_, _, by decide, stp b212 (by decide) v p2 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl v _, fun a ha => ?_⟩
      · simp only [Result.obligs, b212.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        simp [sp_valid V]
      · simp only [order, if_pos h, MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, b212.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c20, c21, c22, n6, n7, n28, H.hb, gh, and_self]
      · rw [← v152]
        simp only [Result.toState, SymState.toState_getMem, b212.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_false]
      · refine sp_frame V (by simpa using ha) ?_
        simp only [b212.res, List.forall_mem_cons, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        exact ⟨⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩, ⟨120, by decide, by decide, rfl⟩,
          ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩, by simp⟩
    · rw [if_neg (by omega)] at p2
      refine ⟨_, _, by decide, stp b219 (by decide) v p2 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl v _, fun a ha => ?_⟩
      · simp only [Result.obligs, b219.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        simp [sp_valid V]
      · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega), MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, b219.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c20, c21, c22, n6, n7, n28, H.hb, gh, and_self]
      · rw [← v152]
        simp only [Result.toState, SymState.toState_getMem, b219.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_false]
      · refine sp_frame V (by simpa using ha) ?_
        simp only [b219.res, List.forall_mem_cons, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        exact ⟨⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩, ⟨120, by decide, by decide, rfl⟩,
          ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩, by simp⟩
  have s4 := stp b225 (by decide) y p3 (by simp [Result.obligs, b225.res, Oblig.all])
  have m4 : ∀ a, (b225.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
  refine ⟨_, _, ?_, ((s1.trans s2).trans s3).trans s4, rfl, ?_, ?_, (m4 _).trans t3, ?_, fun a ha => (m4 a).trans ((m3 a ha).trans (m2 a ha))⟩
  · change 2 + 10 + n + 2 ≤ 21; omega
  · simp only [Result.toState, SymState.toState_getReg, b225.res, RegFile.get, E.eval, BinOp.eval, r3 .x8 (by decide), w8]
    exact bv_ofNat_add _ _
  · simpa only [MsgAt, NdA, m4] using q3
  · exact (r2.trans r3 hid (by decide)).trans (SymState.regsPreserved (clob := nxClob) rfl y _) hid hid

/-! ### The whole tail -/

/-- End of `verifyLayerM`, from the leaf node. -/
def tailM (q : HTPos) (sg : ParsedSig) (auth0 : Node) (l : Nat) (leaf : Node) : OracleComp HashSpec (Option (Node × Node)) := do
  let tree := htTree l q.nat
  let lf := q.leafAt l
  let s := shallow l lf
  let i := leafIdx l lf
  let o := order i leaf auth0
  let ans ← hQuery (wireHN l tree (i / 2) s (sg.non l) o.1 o.2)
  let n := pathLen l lf - 2
  let nd ← climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt q sg (laySlot q l + (k - s - 1))) n (s + 1) (i / 2) (merkleNodeOf ans)
  if l = 3 then pure (some (nd, 0))
  else pure (some (order (i / 2 ^ (n + 1)) nd (sibAt q sg (laySlot q l + n) nd)))

/-- What a finished layer leaves. -/
def Done (q : HTPos) (s0 t : MachineState) (l : Nat) (r : Node × Node) : Prop :=
  (l < 3 ∧ t.pc = pcv 15 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t r ∧ PtrAt s0 t (laySlot q (l + 1))) ∨
    (l = 3 ∧ t.pc = VF_PC_vf_try_top3 ∧ Nd s0 3 0 (q.leafAt 3) 36 8 (leafIdx 3 (q.leafAt 3) / 2 ^ (pathLen 3 (q.leafAt 3) - 1)) 0 r.1 t)

theorem leafIdx_lt (l lf : Nat) (hl : l < 4) (h : lf < htN l) : leafIdx l lf < 1024 := by
  unfold leafIdx
  split_ifs <;> interval_cases l <;> simp only [htN, htDeep] at * <;> omega

theorem htTree_three (q : HTPos) : htTree 3 q.nat = 0 := by
  have := posNat_lt q
  unfold htTree
  simp only [htBitOffset, htHeight]
  omega

abbrev tlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (spn s0 + 104, spn s0 + 160)]

theorem tail_spec (V : Env s0 pk gd p carry) {s : MachineState} (hF : Fr s0 s) {l : Nat} (hl : l < 4) (hR : LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 146) {la : BitVec 256} {auth0 : Node} (hn : NodeRegs s .x10 .x11 .x12 (merkleNodeOf la)) (h0 : A0 s auth0) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (tailM gd.pos p auth0 l (merkleNodeOf la)) 700 (fun t o c => ∃ r, o = some r ∧ Done gd.pos s0 t l r ∧ RegsPreserved allClob s t ∧
      MemEqOutside (tlRng s0) s t ∧ Cost c 700 9) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hlf := leafAt_lt gd.pos l hl
  have hs1 := shallow_le l _ hl hlf
  have hslot := lay_slots gd.pos l hl
  have hH : htHeight l = 9 + (if l = 1 then 1 else 0) := by interval_cases l <;> rfl
  have hc : climbN l = htHeight l - 1 := rfl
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
  have hfirst := simPre s1 (body_spec hl (by split_ifs at hH <;> omega) hi hnc H up u5 (by decide) (by decide) hSib)
    (Q := fun t ans c => t.pc = atPc l (shallow l (gd.pos.leafAt l) + 1) ∧ Nd s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) (laySlot gd.pos l) (shallow l (gd.pos.leafAt l) + 1)
      (leafIdx l (gd.pos.leafAt l) / 2) 0 (merkleNodeOf ans) t ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 95 1)
    (fun t ans c h => by
      obtain ⟨q1, q2, -, q4, q5, q6⟩ := h
      exact ⟨q1, q2, (ur.mono (by decide)).trans (q4.mono (c₂ := allClob) (by decide)) hid hid, fun a ha => (q5 a ha).trans (um a), costMono (costAdd (costSteps _ _) q6) (by omega) (by decide)⟩)
  unfold tailM
  simp only
  generalize hsh : shallow l (gd.pos.leafAt l) = sh at *
  generalize hix : leafIdx l (gd.pos.leafAt l) = ix at *
  generalize hm : pathLen l (gd.pos.leafAt l) - 2 = m at *
  have h15 : l % 2 ≤ 1 := by omega
  have hm8 : m ≤ 8 ∧ sh + 1 + m = htHeight l - 1 := by split_ifs at hH <;> omega
  refine (SimRun.bind_flat hfirst (m₂ := 66 * m + 25) (fun t ans c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  have hloop := climb_loop V (tree := htTree l gd.pos.nat) (lf := gd.pos.leafAt l) (b := laySlot gd.pos l) (sh := sh) hl (by split_ifs at hslot <;> omega) m (sh + 1) (ix / 2) (merkleNodeOf ans) t le_rfl
    hm8.2 (by omega) (hF.step t4 (by simp)) (by rw [show sh + 1 - sh - 1 = 0 by omega]; exact t2) t1
  refine SimRun.bind_flat hloop (m₂ := 25) (fun v nd c' hv _ => ?_)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv
  rw [show htHeight l - 1 - sh - 1 = m by omega, Nat.div_div_eq_div_mul, ← pow_succ'] at v2
  have rv : RegsPreserved allClob s v := t3.trans (v3.mono (c₂ := allClob) (by decide)) hid hid
  have mv : MemEqOutside [(0x1000, 0x1060)] s v := t4.trans v4
  have hFv : Fr s0 v := hF.step mv (by simp)
  rw [atPc, if_neg (by rw [hc]; omega)] at v1
  by_cases h3 : l = 3
  · subst h3
    simp only [if_true] at hslot ⊢
    rw [hslot, htTree_three gd.pos] at v2
    have hk : htHeight 3 - 1 = 8 := rfl
    rw [hk] at v2
    have hm1 : m + 1 = pathLen 3 (gd.pos.leafAt 3) - 1 := by rw [← hm, hpl, hH]; omega
    rw [hm1] at v2
    have s2 := stp b200 (by decide) v v1 (by simp [Result.obligs, b200.res, Oblig.all])
    have r2 : RegsPreserved [.x5] v (b200.res.toState v) := SymState.regsPreserved rfl v _
    have m2 : ∀ a, (b200.res.toState v).getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
    have p2 : (b200.res.toState v).pc = VF_PC_vf_try_top3 := by
      simp only [Result.toState, SymState.toState_pc, b200.res, E.eval, CmpOp.eval, v2.lr.x8]; rfl
    have n2 : Nd s0 3 0 (gd.pos.leafAt 3) 36 8 (ix / 2 ^ (pathLen 3 (gd.pos.leafAt 3) - 1)) 0 nd (b200.res.toState v) :=
      ⟨v2.lr.keep r2 (by decide), (r2 .x20 (by decide)).trans v2.x20, (r2 .x21 (by decide)).trans v2.x21, v2.hb,
        (r2 .x22 (by decide)).trans v2.x22, (r2 .x23 (by decide)).trans v2.x23, (r2 .x24 (by decide)).trans v2.x24,
        (r2 .x25 (by decide)).trans v2.x25, (r2 .x26 (by decide)).trans v2.x26⟩
    refine (simPure _ s2 ⟨(nd, 0), rfl, Or.inr ⟨rfl, p2, by rw [hix]; exact n2⟩,
      rv.trans (r2.mono (c₂ := allClob) (by decide)) hid hid,
      fun a ha => (m2 a).trans (mv a fun r hr => ha r (by simp at hr; simp [hr])),
      costMono (costAdd t5 (costAdd v5 (costSteps _ _))) (by change _ + (_ + 2) ≤ _; omega) (by omega)⟩).conseq (by decide) (fun _ _ _ h _ => h)
  · simp only [if_neg h3] at hslot ⊢
    obtain ⟨w, k, hk, s2, w1, w2, w3, w4, w5, w6⟩ := next_layer V (by omega) v1 hslot.1 v2 (slot_sib V hFv hslot.1 nd)
    refine (simPure _ s2 ⟨_, rfl, Or.inl ⟨by omega, w1, w2, w3, by rw [hslot.2]; exact w4⟩, rv.trans (w5.mono (c₂ := allClob) (by decide)) hid hid,
      fun a ha => (w6 a fun r hr => ha r (by simp at hr; simp [hr])).trans (mv a fun r hr => ha r (by simp at hr; simp [hr])),
      costMono (costAdd t5 (costAdd v5 (costSteps _ _))) (by omega) (by omega)⟩).conseq (by omega) (fun _ _ _ h _ => h)

/-! ### Top-3 root check (`CODE_vf_try_top3`) -/

def slt (i n : Nat) : List (BitVec 32) := (CODE_vf_try_top3.drop i).take n
abbrev pct (i : Nat) : Word := BitVec.ofNat 64 (0x2600 + 4 * i)

theorem code_slt (i n : Nat) (h : i + n ≤ 46) : CodeAt verifyImage (pct i) (slt i n) := by
  have h1 := CodeAt.sub codeAt_VF_vf_try_top3 i n (by have : CODE_vf_try_top3.length = 46 := (by decide +kernel); omega)
  rwa [show VF_PC_vf_try_top3 = BitVec.ofNat 64 0x2600 from rfl, bv_ofNat_add] at h1

theorem stpt {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (slt i n) (pct i) 60 = some r) (h : i + n ≤ 46) (s : MachineState)
    (hpc : s.pc = pct i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_slt i n h) s hpc ho

shrincs_block t0 := symRun { noAlias := true } (slt 0 6) (pct 0) 60
shrincs_block t6 := symRun { noAlias := true } (slt 6 3) (pct 6) 60
shrincs_block t9 := symRun { noAlias := true } (slt 9 8) (pct 9) 60
shrincs_block t17 := symRun { noAlias := true } (slt 17 5) (pct 17) 60
shrincs_block t22 := symRun { noAlias := true } (slt 22 4) (pct 22) 60
shrincs_block t26 := symRun { noAlias := true } (slt 26 7) (pct 26) 60
shrincs_block t33 := symRun { noAlias := true } (slt 33 4) (pct 33) 60
shrincs_block t37 := symRun { noAlias := true } (slt 37 3) (pct 37) 60
shrincs_block t40 := symRun { noAlias := true } (slt 40 5) (pct 40) 60
shrincs_block t45 := symRun { noAlias := true } (slt 45 1) (pct 45) 60

def topV (rem carry b : Nat) : Nat := (K_TOP * rem + b) * HMSG_T + carry

def atTp (k : Nat) : Word := if k = 0 then pct 45 else pct 6

structure TpI (s0 : MachineState) (idx : Nat) (nd : Node) (rem carry b k : Nat) (s : MachineState) : Prop where
  fr : Fr s0 s
  x2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)
  x3 : s.getReg .x3 = 0x1000#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 (topV rem carry b * 2 ^ 19)
  x19 : s.getReg .x19 = BitVec.ofNat 64 (topV rem carry b * 2 ^ 19 / 2 ^ 64)
  x20 : s.getReg .x20 = nodeLo0 nd
  x21 : s.getReg .x21 = nodeLo1 nd
  hb : nodeHiBit nd = 0
  x22 : s.getReg .x22 = BitVec.ofNat 64 k
  x23 : s.getReg .x23 = BitVec.ofNat 64 (HMSG_T * 2 ^ 19)
  x24 : s.getReg .x24 = BitVec.ofNat 64 (mnodeA 36)
  x25 : s.getReg .x25 = BitVec.ofNat 64 idx
  vlt : topV rem carry b * 2 ^ 19 < 2 ^ 128

theorem u128_add64 {x d : Nat} (hd : d < 2 ^ 64) (hxd : x + d < 2 ^ 128) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 d = BitVec.ofNat 64 (x + d) ∧
    BitVec.ofNat 64 (x / 2 ^ 64) + (if (BitVec.ofNat 64 x + BitVec.ofNat 64 d).ult (BitVec.ofNat 64 d) = true then (1 : Word) else 0) =
      BitVec.ofNat 64 ((x + d) / 2 ^ 64) := by
  have h1 : BitVec.ofNat 64 x + BitVec.ofNat 64 d = BitVec.ofNat 64 (x + d) := bv_ofNat_add x d
  refine ⟨h1, ?_⟩
  rw [h1, bv_ult_eq, BitVec.toNat_ofNat, bv_ofNat_toNat_of_lt hd]
  by_cases hc : x % 2 ^ 64 + d < 2 ^ 64
  · have hu : ¬ ((x + d) % 2 ^ 64 < d) := by omega
    rw [decide_eq_false hu]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact congrArg _ (by omega)
  · have hu : (x + d) % 2 ^ 64 < d := by omega
    rw [decide_eq_true hu]; simp only [↓reduceIte, show (1 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    exact congrArg _ (by omega)

theorem root_eq_iff (raw : BitVec 256) (pk : PublicKey) :
    (pkRootOf raw == pk) = (decide (raw.extractLsb' 0 64 = pk.extractLsb' 0 64) && decide (raw.extractLsb' 64 64 = pk.extractLsb' 64 64)) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro rfl
    constructor <;> (unfold pkRootOf; ext i hi; simp [show i < 128 by omega, show 64 + i < 128 by omega])
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold pkRootOf
    by_cases h : i < 64
    · have := congrArg (fun x => x.getLsbD i) h1
      simpa [hi, h] using this
    · have := congrArg (fun x => x.getLsbD (i - 64)) h2
      simpa [hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this

abbrev tpPreClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28]

theorem try_top3_loop (V : Env s0 pk gd p carry) {idx : Nat} {nd : Node} : ∀ (k b : Nat) (s : MachineState),
    k ≤ 3 → TpI s0 idx nd p.authTopRem carry b k s → s.pc = atTp k →
    SimRun verifyImage s (tryTopM pk idx nd p.authTopRem carry (List.range' b k)) (56 * k + 1) (fun t ok c =>
      RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c (55 * k + 1) k ∧
      match ok with
      | false => t.pc = pcv 229
      | true => t.pc = pcv 227 ∧ t.getMem 0x1040#64 = pk.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = pk.extractLsb' 64 64) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  intro k
  induction k with
  | zero =>
    intro b s _ _ hpc
    rw [atTp, if_pos rfl] at hpc
    rw [List.range', tryTopM]
    have s1 := stpt t45 (by decide) s hpc (by simp [Result.obligs, t45.res, Oblig.all])
    exact simPure false s1 ⟨SymState.regsPreserved (clob := allClob) rfl s _, fun a _ => SymState.memEq_of_nil rfl s _ a, costSteps 1 1, rfl⟩
  | succ k ih =>
    intro b s hk H hpc
    rw [atTp, if_neg (Nat.succ_ne_zero k)] at hpc
    rw [List.range', tryTopM]
    have s1 := stpt t6 (by decide) s hpc (by simp [Result.obligs, t6.res, Oblig.all])
    have r1 : RegsPreserved [.x5, .x6] s (t6.res.toState s) := SymState.regsPreserved rfl s _
    have m1 : ∀ a, (t6.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have p1 : (t6.res.toState s).pc = if topV p.authTopRem carry b * 2 ^ 19 < MERKLE_RADIX then pct 9 else pcv 229 := by
      have e : (t6.res.toState s).pc = if (!(s.getReg .x19 >>> 56).ult 140#64) = true then pcv 229 else pct 9 := rfl
      rw [e, H.x19, hi_lt H.vlt]
      by_cases hv : topV p.authTopRem carry b * 2 ^ 19 < MERKLE_RADIX
      · rw [if_pos hv, decide_eq_true hv]; rfl
      · rw [if_neg hv, decide_eq_false hv]; rfl
    have hj : authTopJoin p.authTopRem carry b = if topV p.authTopRem carry b * 2 ^ 19 < MERKLE_RADIX then some (topV p.authTopRem carry b) else none := rfl
    rw [hj]
    by_cases hv : topV p.authTopRem carry b * 2 ^ 19 < MERKLE_RADIX
    swap
    · rw [if_neg hv] at p1 ⊢
      exact (simPure false s1 ⟨r1.mono (by decide), fun a _ => m1 a, costMono (costSteps _ _) (by simp only [t6.res]; omega) (Nat.zero_le _), p1⟩).conseq (by simp only [t6.res]; omega) (fun _ _ _ h _ => h)
    rw [if_pos hv] at p1 ⊢
    simp only
    generalize t6.res.toState s = u1 at *
    have u1_24 : u1.getReg .x24 = BitVec.ofNat 64 (mnodeA 36) := (r1 .x24 (by decide)).trans H.x24
    have u1_9 : u1.getReg .x9 = BitVec.ofNat 64 (topV p.authTopRem carry b * 2 ^ 19) := (r1 .x9 (by decide)).trans H.x9
    have u1_19 : u1.getReg .x19 = BitVec.ofNat 64 (topV p.authTopRem carry b * 2 ^ 19 / 2 ^ 64) := (r1 .x19 (by decide)).trans H.x19
    have u1_20 : u1.getReg .x20 = nodeLo0 nd := (r1 .x20 (by decide)).trans H.x20
    have u1_21 : u1.getReg .x21 = nodeLo1 nd := (r1 .x21 (by decide)).trans H.x21
    have u1_25 : u1.getReg .x25 = BitVec.ofNat 64 idx := (r1 .x25 (by decide)).trans H.x25
    have gmask : u1.getMem (BitVec.ofNat 64 (mnodeA 36) + 24#64) = BitVec.ofNat 64 (2 ^ 19 - 1) := by
      rw [m1, bv_ofNat_add, V.get H.fr _ (by unfold Saf mnodeA; omega)]
      exact V.top.mask
    have s2 := stpt t9 (by decide) u1 p1 (by
      simp only [Result.obligs, t9.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u1_24, and_true]; decide)
    have r2 : RegsPreserved [.x6, .x7, .x14, .x17, .x28] u1 (t9.res.toState u1) := SymState.regsPreserved rfl u1 _
    have m2 : ∀ a, (t9.res.toState u1).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (m1 a)
    obtain ⟨jw0, jw1, jwh⟩ := topJoin_words hv nd
    have u2_6 : (t9.res.toState u1).getReg .x6 = nodeLo0 (topJoin (topV p.authTopRem carry b) nd) := by
      simp only [Result.toState, SymState.toState_getReg, t9.res, RegFile.get, E.eval, BinOp.eval, u1_24, u1_9, u1_20, gmask]
      exact jw0
    have u2_7 : (t9.res.toState u1).getReg .x7 = nodeLo1 (topJoin (topV p.authTopRem carry b) nd) := by
      simp only [Result.toState, SymState.toState_getReg, t9.res, RegFile.get, E.eval, BinOp.eval, u1_19]
      exact jw1
    have u2_14 : (t9.res.toState u1).getReg .x14 = 0#64 := rfl
    have u2_17 : (t9.res.toState u1).getReg .x17 = 0#64 := rfl
    have p2 : (t9.res.toState u1).pc = if idx % 2 = 0 then pct 17 else pct 22 := by
      simp only [Result.toState, SymState.toState_pc, t9.res, E.eval, BinOp.eval, CmpOp.eval, u1_25, and_one]
      rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h]
    generalize t9.res.toState u1 = u2 at *
    have u2_20 : u2.getReg .x20 = nodeLo0 nd := (r2 .x20 (by decide)).trans u1_20
    have u2_21 : u2.getReg .x21 = nodeLo1 nd := (r2 .x21 (by decide)).trans u1_21
    obtain ⟨u3, n3, hn3, s3, p3, aL, aR, r3, m3⟩ : ∃ u3 n3, n3 ≤ 5 ∧ Steps verifyImage u2 n3 n3 u3 ∧ u3.pc = pct 26 ∧
        NodeRegs u3 .x12 .x13 .x14 (order idx nd (topJoin (topV p.authTopRem carry b) nd)).1 ∧
        NodeRegs u3 .x15 .x16 .x17 (order idx nd (topJoin (topV p.authTopRem carry b) nd)).2 ∧
        RegsPreserved [.x12, .x13, .x15, .x16] u2 u3 ∧ ∀ a, u3.getMem a = s.getMem a := by
      rcases Nat.mod_two_eq_zero_or_one idx with h | h
      · rw [if_pos h] at p2
        refine ⟨_, _, by decide, stpt t17 (by decide) u2 p2 (by simp [Result.obligs, t17.res, Oblig.all]), rfl, ?_, ?_,
          SymState.regsPreserved rfl u2 _, fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m2 a)⟩ <;> simp only [order, if_pos h]
        · exact ⟨u2_20, u2_21, by rw [H.hb]; exact u2_14⟩
        · exact ⟨u2_6, u2_7, by rw [jwh]; exact u2_17⟩
      · rw [if_neg (by omega)] at p2
        refine ⟨_, _, by decide, stpt t22 (by decide) u2 p2 (by simp [Result.obligs, t22.res, Oblig.all]), rfl, ?_, ?_,
          SymState.regsPreserved rfl u2 _, fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m2 a)⟩ <;> simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]
        · exact ⟨u2_6, u2_7, by rw [jwh]; exact u2_14⟩
        · exact ⟨u2_20, u2_21, by rw [H.hb]; exact u2_17⟩
    have s4 := stpt t26 (by decide) u3 p3 (by simp [Result.obligs, t26.res, Oblig.all])
    have r4 : RegsPreserved [.x1, .x5, .x10, .x11] u3 (t26.res.toState u3) := SymState.regsPreserved rfl u3 _
    have m4 : ∀ a, (t26.res.toState u3).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (m3 a)
    have hidP : ∀ r ∈ tpPreClob, r ∈ tpPreClob := fun _ h => h
    have rPreP : RegsPreserved tpPreClob s (t26.res.toState u3) :=
      (((r1.mono (by decide)).trans (r2.mono (by decide)) hidP hidP).trans (r3.mono (by decide)) hidP hidP).trans (r4.mono (by decide)) hidP hidP
    have e10 : (t26.res.toState u3).getReg .x10 = packHdr0 0 KIND_H_HT 3 0 8 0 0 := by
      simp only [Result.toState_getReg, t26.res, RegFile.get, E.eval, BinOp.eval]; decide
    have e11 : (t26.res.toState u3).getReg .x11 = BitVec.ofNat 64 0 := rfl
    have p4 : (t26.res.toState u3).pc = VF_PC_hash_merge_m := rfl
    have l4 : (t26.res.toState u3).getReg .x1 = pct 33 := rfl
    have aL' : NodeRegs (t26.res.toState u3) .x12 .x13 .x14 _ := aL
    have aR' : NodeRegs (t26.res.toState u3) .x15 .x16 .x17 _ := aR
    have sPre := ((s1.trans s2).trans s3).trans s4
    generalize t26.res.toState u3 = u4 at *
    have hm := hashMergeN_spec codeAt_VF_hash_merge_m u4 p4 ((rPreP .x3 (by decide)).trans H.x3) KIND_H_HT 3 0 0 8 0 _ _ e10 e11 aL'.1 aL'.2.1 aL'.2.2 aR'.1 aR'.2.1 aR'.2.2
    have hq := simPre sPre hm (Q := fun w raw c => w.pc = pct 33 ∧ w.getMem 0x1040#64 = raw.extractLsb' 0 64 ∧ w.getMem 0x1048#64 = raw.extractLsb' 64 64 ∧
      RegsPreserved tpPreClob s w ∧ MemEqOutside [(0x1000, 0x1060)] s w ∧ Cost c 42 1) (by
        rintro w raw c ⟨wpc, w0, w8, -, -, wr, wm, rfl⟩
        exact ⟨by rw [wpc, l4]; decide, w0, w8, rPreP.trans (wr.mono (by decide)) hidP hidP, fun a ha => (wm a ha).trans (m4 a),
          costMono (costAdd (costSteps _ _) (show Cost _ 19 1 from by simp [Cost, ORACLE_QUERY_RISCV_CYCLES])) (by change 3 + 8 + n3 + 7 + 19 ≤ 42; omega) le_rfl⟩)
    refine (SimRun.bind_flat hq (m₂ := 56 * k + 13) (fun w raw c hw _ => ?_)).conseq (by change 3 + 8 + n3 + 7 + 19 + (56 * k + 13) ≤ 56 * (k + 1) + 1; omega) (fun _ _ _ h _ => h)
    obtain ⟨wpc, w0, w8, wrP, wm, wc⟩ := hw
    have wrAll : RegsPreserved allClob s w := wrP.mono (by decide)
    have wF : Fr s0 w := H.fr.step wm (by simp)
    have wpk := V.pkIn wF
    have s5 := stpt t33 (by decide) w wpc (by simp only [Result.obligs, t33.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, and_true])
    have r5 : RegsPreserved [.x5, .x6, .x7] w (t33.res.toState w) := SymState.regsPreserved rfl w _
    have m5 : ∀ a, (t33.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have p5 : (t33.res.toState w).pc = if raw.extractLsb' 0 64 = pk.extractLsb' 0 64 then pct 37 else pct 40 := by
      have e : (t33.res.toState w).pc = if (w.getMem 4160#64 != w.getMem 32#64) = true then pct 40 else pct 37 := rfl
      rw [e, show (4160#64 : Word) = 0x1040#64 from rfl, w0, wpk.1]
      by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64 <;> simp [h0]
    have x5_5 : (t33.res.toState w).getReg .x5 = 4096#64 := rfl
    rw [root_eq_iff raw pk]
    by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
    · rw [if_pos h0] at p5
      have s6 := stpt t37 (by decide) (t33.res.toState w) p5 (by
        simp only [Result.obligs, t37.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x5_5, and_true]; decide)
      have r6 : RegsPreserved [.x6, .x7] (t33.res.toState w) (t37.res.toState (t33.res.toState w)) := SymState.regsPreserved rfl _ _
      have m6 : ∀ a, (t37.res.toState (t33.res.toState w)).getMem a = w.getMem a := fun a => (SymState.memEq_of_nil rfl _ _ a).trans (m5 a)
      have p6 : (t37.res.toState (t33.res.toState w)).pc = if raw.extractLsb' 64 64 = pk.extractLsb' 64 64 then pcv 227 else pct 40 := by
        have e : (t37.res.toState (t33.res.toState w)).pc = if ((t33.res.toState w).getMem ((t33.res.toState w).getReg .x5 + 72#64) == (t33.res.toState w).getMem 40#64) = true then pcv 227 else pct 40 := rfl
        rw [e, x5_5, show (4096#64 + 72#64 : Word) = 0x1048#64 from rfl, m5, m5, w8, wpk.2]
        by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64 <;> simp [h1]
      by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64
      · rw [if_pos h1] at p6
        rw [decide_eq_true h0, decide_eq_true h1, Bool.and_self, if_pos rfl]
        refine (simPure true (s5.trans s6) ⟨(wrAll.trans (r5.mono (by decide)) hid hid).trans (r6.mono (by decide)) hid hid,
          fun a ha => (m6 a).trans (wm a ha), costMono (costAdd wc (costSteps _ _)) (by simp only [t33.res, t37.res]; omega) (by omega), p6, (m6 _).trans (w0.trans h0), (m6 _).trans (w8.trans h1)⟩).conseq (by simp only [t33.res, t37.res]; omega) (fun _ _ _ h _ => h)
      · rw [if_neg h1] at p6
        rw [decide_eq_true h0, decide_eq_false h1, Bool.and_false, if_neg (by decide)]
        set z := t37.res.toState (t33.res.toState w)
        have rzP : RegsPreserved tpPreClob s z := (wrP.trans (r5.mono (by decide)) hidP hidP).trans (r6.mono (by decide)) hidP hidP
        have s7 := stpt t40 (by decide) z p6 (by simp [Result.obligs, t40.res, Oblig.all])
        have r7 : RegsPreserved [.x5, .x9, .x19, .x22] z (t40.res.toState z) := SymState.regsPreserved rfl z _
        have m7 : ∀ a, (t40.res.toState z).getMem a = w.getMem a := fun a => (SymState.memEq_of_nil rfl z _ a).trans (m6 a)
        have hstep : topV p.authTopRem carry (b + 1) * 2 ^ 19 = topV p.authTopRem carry b * 2 ^ 19 + HMSG_T * 2 ^ 19 := by unfold topV; ring
        have hlt' : topV p.authTopRem carry b * 2 ^ 19 + HMSG_T * 2 ^ 19 < 2 ^ 128 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right hv _) (by decide : MERKLE_RADIX + HMSG_T * 2 ^ 19 ≤ 2 ^ 128)
        obtain ⟨ua1, ua2⟩ := u128_add64 (x := topV p.authTopRem carry b * 2 ^ 19) (d := HMSG_T * 2 ^ 19) (by decide) hlt'
        have hz9 : z.getReg .x9 = BitVec.ofNat 64 (topV p.authTopRem carry b * 2 ^ 19) := (rzP .x9 (by decide)).trans H.x9
        have hz19 : z.getReg .x19 = BitVec.ofNat 64 (topV p.authTopRem carry b * 2 ^ 19 / 2 ^ 64) := (rzP .x19 (by decide)).trans H.x19
        have hz22 : z.getReg .x22 = BitVec.ofNat 64 (k + 1) := (rzP .x22 (by decide)).trans H.x22
        have hz23 : z.getReg .x23 = BitVec.ofNat 64 (HMSG_T * 2 ^ 19) := (rzP .x23 (by decide)).trans H.x23
        have hk3 : k < 3 := by omega
        have p7 : (t40.res.toState z).pc = atTp k := by
          simp only [Result.toState_pc, t40.res, E.eval, CmpOp.eval, BinOp.eval, hz22]
          unfold atTp
          interval_cases k <;> decide
        have H' : TpI s0 idx nd p.authTopRem carry (b + 1) k (t40.res.toState z) := {
          fr := H.fr.step (fun a ha => (m7 a).trans (wm a ha)) (by simp)
          x2 := (r7 .x2 (by decide)).trans ((rzP .x2 (by decide)).trans H.x2)
          x3 := (r7 .x3 (by decide)).trans ((rzP .x3 (by decide)).trans H.x3)
          x9 := by simp only [Result.toState_getReg, t40.res, RegFile.get, E.eval, BinOp.eval, hz9, hz23]; rw [hstep]; exact ua1
          x19 := by simp only [Result.toState_getReg, t40.res, RegFile.get, E.eval, BinOp.eval, hz9, hz19, hz23]; rw [hstep]; exact ua2
          x20 := (r7 .x20 (by decide)).trans ((rzP .x20 (by decide)).trans H.x20)
          x21 := (r7 .x21 (by decide)).trans ((rzP .x21 (by decide)).trans H.x21)
          hb := H.hb
          x22 := by simp only [Result.toState_getReg, t40.res, RegFile.get, E.eval, BinOp.eval, hz22]; interval_cases k <;> decide
          x23 := (r7 .x23 (by decide)).trans hz23
          x24 := (r7 .x24 (by decide)).trans ((rzP .x24 (by decide)).trans H.x24)
          x25 := (r7 .x25 (by decide)).trans ((rzP .x25 (by decide)).trans H.x25)
          vlt := hstep ▸ hlt' }
        have rStep : RegsPreserved allClob s (t40.res.toState z) :=
          (rzP.mono (by decide)).trans (r7.mono (by decide)) hid hid
        refine (simPre ((s5.trans s6).trans s7) (ih (b + 1) _ (by omega) H' p7) (Q := _) ?_).conseq (by simp only [t33.res, t37.res, t40.res]; omega) (fun _ _ _ h _ => h)
        rintro t ok c' ⟨t1, t2, t3, t4⟩
        exact ⟨rStep.trans t1 hid hid, fun a ha => (t2 a ha).trans ((m7 a).trans (wm a ha)), costMono (costAdd wc (costAdd (costSteps _ _) t3)) (by simp only [t33.res, t37.res, t40.res]; omega) (by omega), t4⟩
    · rw [if_neg h0] at p5
      rw [decide_eq_false h0, Bool.false_and, if_neg (by decide)]
      set z := t33.res.toState w
      have rzP : RegsPreserved tpPreClob s z := wrP.trans (r5.mono (by decide)) hidP hidP
      have s7 := stpt t40 (by decide) z p5 (by simp [Result.obligs, t40.res, Oblig.all])
      have r7 : RegsPreserved [.x5, .x9, .x19, .x22] z (t40.res.toState z) := SymState.regsPreserved rfl z _
      have m7 : ∀ a, (t40.res.toState z).getMem a = w.getMem a := fun a => (SymState.memEq_of_nil rfl z _ a).trans (m5 a)
      have hstep : topV p.authTopRem carry (b + 1) * 2 ^ 19 = topV p.authTopRem carry b * 2 ^ 19 + HMSG_T * 2 ^ 19 := by unfold topV; ring
      have hlt' : topV p.authTopRem carry b * 2 ^ 19 + HMSG_T * 2 ^ 19 < 2 ^ 128 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right hv _) (by decide : MERKLE_RADIX + HMSG_T * 2 ^ 19 ≤ 2 ^ 128)
      obtain ⟨ua1, ua2⟩ := u128_add64 (x := topV p.authTopRem carry b * 2 ^ 19) (d := HMSG_T * 2 ^ 19) (by decide) hlt'
      have hz9 : z.getReg .x9 = BitVec.ofNat 64 (topV p.authTopRem carry b * 2 ^ 19) := (rzP .x9 (by decide)).trans H.x9
      have hz19 : z.getReg .x19 = BitVec.ofNat 64 (topV p.authTopRem carry b * 2 ^ 19 / 2 ^ 64) := (rzP .x19 (by decide)).trans H.x19
      have hz22 : z.getReg .x22 = BitVec.ofNat 64 (k + 1) := (rzP .x22 (by decide)).trans H.x22
      have hz23 : z.getReg .x23 = BitVec.ofNat 64 (HMSG_T * 2 ^ 19) := (rzP .x23 (by decide)).trans H.x23
      have hk3 : k < 3 := by omega
      have p7 : (t40.res.toState z).pc = atTp k := by
        simp only [Result.toState_pc, t40.res, E.eval, CmpOp.eval, BinOp.eval, hz22]
        unfold atTp
        interval_cases k <;> decide
      have H' : TpI s0 idx nd p.authTopRem carry (b + 1) k (t40.res.toState z) := {
        fr := H.fr.step (fun a ha => (m7 a).trans (wm a ha)) (by simp)
        x2 := (r7 .x2 (by decide)).trans ((rzP .x2 (by decide)).trans H.x2)
        x3 := (r7 .x3 (by decide)).trans ((rzP .x3 (by decide)).trans H.x3)
        x9 := by simp only [Result.toState_getReg, t40.res, RegFile.get, E.eval, BinOp.eval, hz9, hz23]; rw [hstep]; exact ua1
        x19 := by simp only [Result.toState_getReg, t40.res, RegFile.get, E.eval, BinOp.eval, hz9, hz19, hz23]; rw [hstep]; exact ua2
        x20 := (r7 .x20 (by decide)).trans ((rzP .x20 (by decide)).trans H.x20)
        x21 := (r7 .x21 (by decide)).trans ((rzP .x21 (by decide)).trans H.x21)
        hb := H.hb
        x22 := by simp only [Result.toState_getReg, t40.res, RegFile.get, E.eval, BinOp.eval, hz22]; interval_cases k <;> decide
        x23 := (r7 .x23 (by decide)).trans hz23
        x24 := (r7 .x24 (by decide)).trans ((rzP .x24 (by decide)).trans H.x24)
        x25 := (r7 .x25 (by decide)).trans ((rzP .x25 (by decide)).trans H.x25)
        vlt := hstep ▸ hlt' }
      have rStep : RegsPreserved allClob s (t40.res.toState z) :=
        (rzP.mono (by decide)).trans (r7.mono (by decide)) hid hid
      refine (simPre (s5.trans s7) (ih (b + 1) _ (by omega) H' p7) (Q := _) ?_).conseq (by simp only [t33.res, t40.res]; omega) (fun _ _ _ h _ => h)
      rintro t ok c' ⟨t1, t2, t3, t4⟩
      exact ⟨rStep.trans t1 hid hid, fun a ha => (t2 a ha).trans ((m7 a).trans (wm a ha)), costMono (costAdd wc (costAdd (costSteps _ _) t3)) (by simp only [t33.res, t40.res]; omega) (by omega), t4⟩

/-- `CODE_vf_try_top3`: try `b ∈ [0, 1, 2]` for layer 3's top sibling against `pk`. -/
theorem try_top3_spec (V : Env s0 pk gd p carry) {s : MachineState} {nd : Node} (hF : Fr s0 s) (hpc : s.pc = VF_PC_vf_try_top3)
    (H : Nd s0 3 0 (gd.pos.leafAt 3) 36 8 (leafIdx 3 (gd.pos.leafAt 3) / 2 ^ (pathLen 3 (gd.pos.leafAt 3) - 1)) 0 nd s) :
    SimRun verifyImage s (verifyTopM pk gd.pos.lf3.val nd p.authTopRem carry) 200 (fun t ok c =>
      RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 200 3 ∧
      match ok with
      | false => t.pc = pcv 229
      | true => t.pc = pcv 227 ∧ t.getMem 0x1040#64 = pk.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = pk.extractLsb' 64 64) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have s1 := stpt t0 (by decide) s hpc (by
    simp only [Result.obligs, t0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, H.x24, and_true]; decide)
  have r1 : RegsPreserved [.x9, .x19, .x22, .x23] s (t0.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have h0 : topV p.authTopRem carry 0 = K_TOP * p.authTopRem * HMSG_T + carry := by simp [topV]
  have g0 : s.getMem (BitVec.ofNat 64 (mnodeA 36)) = BitVec.ofNat 64 (topV p.authTopRem carry 0 * 2 ^ 19) := by
    rw [V.get hF _ (by unfold Saf mnodeA; omega), h0]; exact V.top.lo
  have g8 : s.getMem (BitVec.ofNat 64 (mnodeA 36) + 8#64) = BitVec.ofNat 64 (topV p.authTopRem carry 0 * 2 ^ 19 / 2 ^ 64) := by
    rw [bv_ofNat_add, V.get hF _ (by unfold Saf mnodeA; omega), h0]; exact V.top.hi
  have hlt0 : topV p.authTopRem carry 0 * 2 ^ 19 < 2 ^ 128 := by
    have := V.topOk; rw [h0]; simp only [MERKLE_RADIX, HI_A, mBit, mBits, show 2 ^ [19, 7, 6, 5, 4, 3, 4].getD (1 - 1) 0 = 2 ^ 19 from rfl] at this ⊢; omega
  have H' : TpI s0 (leafIdx 3 (gd.pos.leafAt 3) / 2 ^ (pathLen 3 (gd.pos.leafAt 3) - 1)) nd p.authTopRem carry 0 3 (t0.res.toState s) := {
    fr := fun a ha => (m1 a).trans (hF a ha)
    x2 := (r1 .x2 (by decide)).trans H.lr.x2
    x3 := (r1 .x3 (by decide)).trans H.lr.x3
    x9 := by simp only [Result.toState_getReg, t0.res, RegFile.get, E.eval, H.x24, g0]
    x19 := by simp only [Result.toState_getReg, t0.res, RegFile.get, E.eval, BinOp.eval, H.x24, g8]
    x20 := (r1 .x20 (by decide)).trans H.x20
    x21 := (r1 .x21 (by decide)).trans H.x21
    hb := H.hb
    x22 := rfl
    x23 := by simp only [Result.toState_getReg, t0.res, RegFile.get, E.eval, BinOp.eval]; decide
    x24 := (r1 .x24 (by decide)).trans H.x24
    x25 := (r1 .x25 (by decide)).trans H.x25
    vlt := hlt0 }
  unfold verifyTopM
  have hl3 : gd.pos.lf3.val = gd.pos.leafAt 3 := rfl
  rw [hl3]
  refine (simPre s1 (try_top3_loop V 3 0 _ le_rfl H' rfl) (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t ok c ⟨t1, t2, t3, t4⟩
  exact ⟨(r1.mono (by decide)).trans t1 hid hid, fun a ha => (t2 a ha).trans (m1 a), costMono (costAdd (costSteps _ _) t3) (by decide) le_rfl, t4⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
