import ShrincsGolfCandidate.S2795.Machine.HtVerPath

/-! # `ht_verify`: from the leaf node to the end of a layer -/

namespace ShrincsGolfCandidate.S2795.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Node}

shrincs_block b147 := symRun { noAlias := true } (sl 142 6) (pcv 142) 60
shrincs_block b153 := symRun { noAlias := true } (sl 148 1) (pcv 148) 60
shrincs_block b154 := symRun { noAlias := true } (sl 149 3) (pcv 149) 60
shrincs_block b157 := symRun { noAlias := true } (sl 152 7) (pcv 152) 60
shrincs_block b209 := symRun { noAlias := true } (sl 203 2) (pcv 203) 60
shrincs_block b211 := symRun { noAlias := true } (sl 205 5) (pcv 205) 60
shrincs_block b216 := symRun { noAlias := true } (sl 210 7) (pcv 210) 60
shrincs_block b223 := symRun { noAlias := true } (sl 217 6) (pcv 217) 60
shrincs_block b229 := symRun { noAlias := true } (sl 223 2) (pcv 223) 60

theorem eq3 : ∀ l < 4, (BitVec.ofNat 64 l == 3#64) = decide (l = 3) := by decide

/-! ### Before the climb -/

abbrev initClob : List Reg := [.x1, .x5, .x10, .x11, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

theorem climb_init (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l tree : Nat} (hl : l < 4) (hR : LR s0 l tree (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 142) {nd : Node} (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t n, n ≤ 24 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 167 ∧ t.getReg .x5 = BitVec.ofNat 64 0x1360 ∧ NodeRegs t .x20 .x21 .x22 nd ∧
      t.getReg .x23 = BitVec.ofNat 64 (climbN l) ∧ t.getReg .x24 = BitVec.ofNat 64 (mnodeA (dblOff l)) ∧ t.getReg .x25 = BitVec.ofNat 64 (leafIdx l (gd.pos.leafAt l)) ∧
      t.getReg .x26 = BitVec.ofNat 64 (shallow l (gd.pos.leafAt l)) ∧ t.getReg .x27 = BitVec.ofNat 64 (l % 2) ∧ RegsPreserved initClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ initClob, r ∈ initClob := fun _ h => h
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffb20 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffb20 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have s1 := stp b147 (by decide) s hpc (by
    simp only [Result.obligs, b147.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, and_true]
    exact hval 0 (by decide))
  have p1 : (b147.res.toState s).pc = if l = 3 then pcv 149 else pcv 148 := by
    simp only [Result.toState, SymState.toState_pc, b147.res, E.eval, CmpOp.eval, hR.x8, eq3 l hl, decide_eq_true_eq]
  have r1 : RegsPreserved initClob s (b147.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b147.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have n1 : NodeRegs (b147.res.toState s) .x20 .x21 .x22 nd := hn
  have x1 : (b147.res.toState s).getReg .x23 = BitVec.ofNat 64 (htHeight l) := by
    refine Eq.trans ?_ (hrow 0 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b147.res, RegFile.get, E.eval, hR.x9]
    exact congrArg s.getMem (BitVec.add_zero _).symm
  generalize b147.res.toState s = u at *
  obtain ⟨v, n, hn1, s2, p2, n2, x2, r2, m2⟩ : ∃ v n, n ≤ 1 ∧ Steps verifyImage u n n v ∧ v.pc = pcv 149 ∧ NodeRegs v .x20 .x21 .x22 nd ∧
      v.getReg .x23 = BitVec.ofNat 64 (climbN l) ∧ RegsPreserved initClob s v ∧ ∀ a, v.getMem a = s.getMem a := by
    by_cases h3 : l = 3
    · rw [if_pos h3] at p1
      subst h3
      exact ⟨u, 0, by decide, Steps.refl _, p1, n1, x1, r1, m1⟩
    · rw [if_neg h3] at p1
      refine ⟨_, _, by decide, stp b153 (by decide) u p1 (by simp [Result.obligs, b153.res, Oblig.all]), rfl, n1, ?_,
        r1.trans (SymState.regsPreserved (clob := initClob) rfl u _) hid hid, fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩
      simp only [Result.toState, SymState.toState_getReg, b153.res, RegFile.get, E.eval, BinOp.eval, x1]
      interval_cases l <;> first | rfl | omega
  have v9 := (r2 .x9 (by decide)).trans hR.x9
  have s3 := stp b154 (by decide) v p2 (by
    simp only [Result.obligs, b154.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]
    exact hval 13 (by decide))
  have r3 : RegsPreserved initClob s (b154.res.toState v) := r2.trans (SymState.regsPreserved (clob := initClob) rfl v _) hid hid
  have m3 : ∀ a, (b154.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (m2 a)
  have n3 : NodeRegs (b154.res.toState v) .x20 .x21 .x22 nd := n2
  have x3 : (b154.res.toState v).getReg .x23 = BitVec.ofNat 64 (climbN l) := x2
  have a3 : (b154.res.toState v).getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) := (r2 .x19 (by decide)).trans hR.x19
  have b3 : (b154.res.toState v).getReg .x11 = BitVec.ofNat 64 (htDeep l) := by
    refine Eq.trans ?_ (hrow 13 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, BinOp.eval, v9, m2]
  have p3 : (b154.res.toState v).pc = VF_PC_leaf_pos := rfl
  have l3 : (b154.res.toState v).getReg .x1 = pcv 152 := rfl
  generalize b154.res.toState v = w at *
  obtain ⟨y, s4, y10, y11, yp, yr, ym⟩ := leafPos_spec codeAt_VF_leaf_pos w p3 l _ hl (leafAt_lt _ _ hl) a3 b3
  have r4 : RegsPreserved initClob s y := r3.trans yr hid (by decide)
  have m4 : ∀ a, y.getMem a = s.getMem a := fun a => (ym a (by simp)).trans (m3 a)
  have y9 := (r4 .x9 (by decide)).trans hR.x9
  have s5 := stp b157 (by decide) y (by rw [yp, l3]; decide) (by
    simp only [Result.obligs, b157.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y9, and_true]
    exact hval 15 (by decide))
  refine ⟨_, _, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, rfl, rfl, (nrKeep n3 yr (by decide) : NodeRegs y .x20 .x21 .x22 nd), (yr .x23 (by decide)).trans x3, ?_, y10, y11, ?_,
    r4.trans (SymState.regsPreserved (clob := initClob) rfl y _) hid hid, fun a => (SymState.memEq_of_nil rfl y _ a).trans (m4 a)⟩
  · change 6 + n + 3 + 7 + 7 ≤ 24; omega
  · refine Eq.trans ?_ (hrow 15 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b157.res, RegFile.get, E.eval, BinOp.eval, y9, m4]
  · simp only [Result.toState, SymState.toState_getReg, b157.res, RegFile.get, E.eval, BinOp.eval, r4 .x8 (by decide), hR.x8, and_one]

/-! ### After the climb -/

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

/-- The two stored message nodes. -/
def MsgAt (s0 t : MachineState) (m : Node × Node) : Prop := NdA t (spn s0 + 104) m.1 ∧ NdA t (spn s0 + 128) m.2

theorem sp_frame (V : Env s0 gd p authTop) {a : Word} {ws : SymMem} {u : MachineState} (ha : a.toNat < spn s0 + 104 ∨ spn s0 + 152 ≤ a.toNat)
    (h : ∀ kv ∈ ws, ∃ k, 104 ≤ k ∧ k < 152 ∧ kv.1.eval u = BitVec.ofNat 64 (spn s0 + k)) : memEval u ws a = u.getMem a := by
  apply memEval_eq_of_ne
  intro kv hkv e
  obtain ⟨k, h1, h2, h3⟩ := h kv hkv
  have hs := V.spn_spec
  rw [h3] at e
  rw [e, bv_ofNat_toNat_of_lt (by omega)] at ha
  omega

/-- Layers 0 to 2: store the pair that the next layer signs. -/
theorem next_layer (V : Env s0 gd p authTop) {s : MachineState} {l idx A : Nat} {cur sib : Node} (hl : l < 3) (hpc : s.pc = pcv 203)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (hc : NodeRegs s .x20 .x21 .x22 cur)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA8 : A % 8 = 0) (hA : A + 24 ≤ 0x1000000) (hs : NdA s A sib) (hx25 : s.getReg .x25 = BitVec.ofNat 64 idx) :
    ∃ t n, n ≤ 16 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 9 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t (order idx cur sib) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x28, .x29] s t ∧ MemEqOutside [(spn s0 + 104, spn s0 + 152)] s t := by
  have hid : ∀ r ∈ ([.x5, .x6, .x7, .x8, .x28, .x29] : List Reg), r ∈ ([.x5, .x6, .x7, .x8, .x28, .x29] : List Reg) := fun _ h => h
  have s1 := stp b209 (by decide) s hpc (by simp [Result.obligs, b209.res, Oblig.all])
  have p1 : (b209.res.toState s).pc = pcv 205 := by
    simp only [Result.toState, SymState.toState_pc, b209.res, E.eval, CmpOp.eval, hx8, eq3 l (by omega), show ¬ l = 3 by omega, decide_false]
    rfl
  have r1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s (b209.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b209.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize b209.res.toState s = u at *
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := bv_ofNat_add _ _
  have e16 : BitVec.ofNat 64 A + 16#64 = BitVec.ofNat 64 (A + 16) := bv_ofNat_add _ _
  have v0 := ofNat_valid (a := A) hA8 (by omega)
  have v8 := ofNat_valid (a := A + 8) (by omega) (by omega)
  have v16 := ofNat_valid (a := A + 16) (by omega) (by omega)
  obtain ⟨g0, g8, g16⟩ := hs
  have u24 := (r1 .x24 (by decide)).trans hx24
  have s2 := stp b211 (by decide) u p1 (by simp [Result.obligs, b211.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u24, e8, e16, v0, v8, v16])
  have p2 : (b211.res.toState u).pc = if idx % 2 = 0 then pcv 210 else pcv 217 := by
    simp only [Result.toState, SymState.toState_pc, b211.res, E.eval, BinOp.eval, CmpOp.eval, r1 .x25 (by decide), hx25, and_one]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h]
  have n2 : NodeRegs (b211.res.toState u) .x6 .x7 .x28 sib := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState, SymState.toState_getReg, b211.res, RegFile.get, E.eval, BinOp.eval, u24, e8, e16, m1, g0, g8, g16]
  have r2 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s (b211.res.toState u) := r1.trans (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x28, .x29]) rfl u _) (by decide) (by decide)
  have m2 : ∀ a, (b211.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
  generalize b211.res.toState u = v at *
  have c2 := nrKeep hc r2 (by decide)
  have w2 := (r2 .x2 (by decide)).trans hx2
  have w8 := (r2 .x8 (by decide)).trans hx8
  have o104 := sp_off (s0 := s0) 104; have o112 := sp_off (s0 := s0) 112; have o120 := sp_off (s0 := s0) 120
  have o128 := sp_off (s0 := s0) 128; have o136 := sp_off (s0 := s0) 136; have o144 := sp_off (s0 := s0) 144
  obtain ⟨y, n, hn, s3, p3, q3, r3, m3⟩ : ∃ y n, n ≤ 7 ∧ Steps verifyImage v n n y ∧ y.pc = pcv 223 ∧ MsgAt s0 y (order idx cur sib) ∧ RegsPreserved [] v y ∧
      MemEqOutside [(spn s0 + 104, spn s0 + 152)] v y := by
    rcases Nat.mod_two_eq_zero_or_one idx with h | h
    · rw [if_pos h] at p2
      refine ⟨_, _, by decide, stp b216 (by decide) v p2 ?_, rfl, ?_, SymState.regsPreserved rfl v _, fun a ha => ?_⟩
      · simp only [Result.obligs, b216.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        simp [sp_valid V]
      · simp only [order, if_pos h, MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, b216.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c2.1, c2.2.1, c2.2.2, n2.1, n2.2.1, n2.2.2, and_self]
      · refine sp_frame V (by simpa using ha) ?_
        simp only [b216.res, List.forall_mem_cons, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        exact ⟨⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩, ⟨120, by decide, by decide, rfl⟩,
          ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩, by simp⟩
    · rw [if_neg (by omega)] at p2
      refine ⟨_, _, by decide, stp b223 (by decide) v p2 ?_, rfl, ?_, SymState.regsPreserved rfl v _, fun a ha => ?_⟩
      · simp only [Result.obligs, b223.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        simp [sp_valid V]
      · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega), MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, b223.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c2.1, c2.2.1, c2.2.2, n2.1, n2.2.1, n2.2.2, and_self]
      · refine sp_frame V (by simpa using ha) ?_
        simp only [b223.res, List.forall_mem_cons, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        exact ⟨⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩, ⟨120, by decide, by decide, rfl⟩,
          ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩, by simp⟩
  have s4 := stp b229 (by decide) y p3 (by simp [Result.obligs, b229.res, Oblig.all])
  have m4 : ∀ a, (b229.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
  refine ⟨_, _, ?_, ((s1.trans s2).trans s3).trans s4, rfl, ?_, ?_, ?_, fun a ha => (m4 a).trans ((m3 a ha).trans (m2 a))⟩
  · change 2 + 5 + n + 2 ≤ 16; omega
  · simp only [Result.toState, SymState.toState_getReg, b229.res, RegFile.get, E.eval, BinOp.eval, r3 .x8 (by decide), w8]
    exact bv_ofNat_add _ _
  · simpa only [MsgAt, NdA, m4] using q3
  · exact ((r2.mono (by decide)).trans r3 hid (by decide)).trans (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x8, .x28, .x29]) rfl y _) hid hid

/-! ### The whole tail -/

/-- End of `verifyLayerM`, from the leaf node. -/
def tailM (q : HTPos) (sg : ParsedSig) (authTop auth0 : Node) (l : Nat) (nd : Node) : OracleComp HashSpec (Option ((Node × Node) × BitVec 256)) :=
  let s := shallow l (q.leafAt l)
  let n := htHeight l - s - 1
  if l = 3 then do
    let (_, raw) ← htVerifyClimbM l (htTree l q.nat) (n + 1) s (leafIdx l (q.leafAt l)) nd 0 (pathOf q sg authTop auth0 l)
    pure (some ((0, 0), raw))
  else do
    let (nd, _) ← htVerifyClimbM l (htTree l q.nat) n s (leafIdx l (q.leafAt l)) nd 0 (pathOf q sg authTop auth0 l)
    pure (some (order (leafIdx l (q.leafAt l) / 2 ^ n) nd ((pathOf q sg authTop auth0 l).getD n 0), 0))

abbrev midClob : List Reg := initClob ++ loopClob

/-- What a finished layer leaves. -/
def Done (s0 t : MachineState) (l : Nat) (r : (Node × Node) × BitVec 256) : Prop :=
  (l < 3 ∧ t.pc = pcv 9 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t r.1) ∨ (l = 3 ∧ t.pc = pcv 225 ∧ HoutAt t r.2)

theorem leafIdx_lt (l lf : Nat) (hl : l < 4) (h : lf < htN l) : leafIdx l lf < 1024 := by
  unfold leafIdx
  split_ifs <;> interval_cases l <;> simp only [htN, htDeep] at * <;> omega

theorem tail_spec (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l : Nat} (hl : l < 4) (hR : LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 142) {nd auth0 : Node} (hn : NodeRegs s .x10 .x11 .x12 nd) (h0 : NdA s 0x1360 auth0) :
    SimRun verifyImage s (tailM gd.pos p authTop auth0 l nd) 860 (fun t o c => ∃ r, o = some r ∧ Done s0 t l r ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (spn s0 + 104, spn s0 + 152)] s t ∧ Cost c 860 18) := by
  have hs1 := shallow_le l _ hl (leafAt_lt gd.pos l hl)
  have hcN : climbN l = htHeight l - (if l = 3 then 0 else 1) := by interval_cases l <;> rfl
  have hH : 9 ≤ htHeight l := by interval_cases l <;> decide
  have h9 := climbN_le l hl
  obtain ⟨u, n, hn24, s1, up, u5, un, u23, u24, u25, u26, u27, ur, um⟩ := climb_init V hF hl hR hpc hn
  have hFu : Fr s0 u := hF.step (rs := []) (fun a _ => um a) (by simp)
  have hRu := hR.keep ur (by decide)
  have hu0 : NdA u 0x1360 ((pathOf gd.pos p authTop auth0 l).getD 0 0) := by
    change NdA u 0x1360 auth0
    simpa only [NdA, um] using h0
  have hloop := climb_loop V (lf := gd.pos.leafAt l) auth0 hl (climbN l - shallow l (gd.pos.leafAt l) - 1) 0 (leafIdx l (gd.pos.leafAt l)) 0x1360 nd 0 u
    (by split_ifs at hcN <;> omega) (leafIdx_lt _ _ hl (leafAt_lt _ _ hl)) hFu hRu up u5 (by decide) (by decide) hu0
    un u23 (by rw [u24]; congr 1; unfold dAd; congr 2; omega) u25 u26 u27
  rw [show climbN l - shallow l (gd.pos.leafAt l) - 1 + 1 = climbN l - shallow l (gd.pos.leafAt l) by split_ifs at hcN <;> omega, Nat.add_zero, List.drop_zero] at hloop
  have hmain := simPre s1 hloop (Q := fun t r c => t.pc = pcv 203 ∧ NodeRegs t .x20 .x21 .x22 r.1 ∧ t.getReg .x24 = BitVec.ofNat 64 (dAd l (climbN l)) ∧
      t.getReg .x25 = BitVec.ofNat 64 (leafIdx l (gd.pos.leafAt l) / 2 ^ (climbN l - shallow l (gd.pos.leafAt l))) ∧ (l = 3 → HoutAt t r.2) ∧ RegsPreserved midClob s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 843 18) (fun t r c h => by
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := h
    exact ⟨w1, w2, w3, w4, w5, (ur.mono (by decide)).trans w6 (fun _ h => h) (by decide), fun a ha => (w7 a ha).trans (um a),
      costMono (costAdd (costSteps _ _) w8) (by omega) (by omega)⟩)
  unfold tailM
  by_cases h3 : l = 3
  · simp only [if_pos h3]
    rw [if_pos h3] at hcN
    rw [show htHeight l - shallow l (gd.pos.leafAt l) - 1 + 1 = climbN l - shallow l (gd.pos.leafAt l) by omega]
    refine (SimRun.bind_flat hmain (m₂ := 2) (fun t r c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := ht
    have t8 : t.getReg .x8 = BitVec.ofNat 64 l := (w6 .x8 (by decide)).trans hR.x8
    have s2 := stp b209 (by decide) t w1 (by simp [Result.obligs, b209.res, Oblig.all])
    have m2 : ∀ a, (b209.res.toState t).getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    refine simPure _ s2 ⟨_, rfl, Or.inr ⟨h3, ?_, fun i hi => (m2 _).trans (w5 h3 i hi)⟩,
      (w6.mono (by decide)).trans (SymState.regsPreserved (clob := allClob) rfl t _) (fun _ h => h) (fun _ h => h),
      fun a ha => (m2 a).trans (w7 a fun r hr => ha r (by simp at hr; simp [hr])), costMono (costAdd w8 (costSteps _ _)) (by decide) (by decide)⟩
    simp only [Result.toState, SymState.toState_pc, b209.res, E.eval, CmpOp.eval, t8, eq3 l hl, h3, decide_true, if_true]
    rfl
  · simp only [if_neg h3]
    rw [if_neg h3] at hcN
    rw [show htHeight l - shallow l (gd.pos.leafAt l) - 1 = climbN l - shallow l (gd.pos.leafAt l) by omega]
    refine (SimRun.bind_flat hmain (m₂ := 16) (fun t r c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := ht
    have hFt : Fr s0 t := hF.step w7 (by simp)
    have hk : shallow l (gd.pos.leafAt l) + (climbN l - shallow l (gd.pos.leafAt l)) = climbN l := by omega
    have hsib := dbl_node V hFt (l := l) (j := climbN l - shallow l (gd.pos.leafAt l)) auth0 hl (by omega) (by omega)
    rw [hk] at hsib
    have h37 := dblOff_le l hl
    have hd : htHeight l = htDbl l + 1 + l % 2 := by interval_cases l <;> rfl
    obtain ⟨y, j, hj, s2, yp, y8, yq, yr, ym⟩ := next_layer V (show l < 3 by omega) w1 ((w6 .x2 (by decide)).trans hR.x2) ((w6 .x8 (by decide)).trans hR.x8) w2 w3
      (by unfold dAd mnodeA; omega) (by unfold dAd mnodeA; omega) hsib w4
    refine (simPure _ s2 ⟨_, rfl, Or.inl ⟨by omega, yp, y8, yq⟩, (w6.mono (by decide)).trans yr (fun _ h => h) (by decide), fun a ha => ?_,
      costMono (costAdd w8 (costSteps _ _)) (by omega) (by decide)⟩).conseq hj (fun _ _ _ h _ => h)
    exact (ym a fun r hr => ha r (by simp at hr; simp [hr])).trans (w7 a fun r hr => ha r (by simp at hr; simp [hr]))

end ShrincsGolfCandidate.S2795.Machine.HtVer
