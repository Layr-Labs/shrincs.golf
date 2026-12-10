import ShrincsGolfCandidate.Match.Machine.HtVerPath

/-! # `ht_verify`: the climb to the top of a tree -/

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

shrincs_block b163 := symRun { noAlias := true } (sl 163 2) (pcv 163) 60
shrincs_block b165 := symRun { noAlias := true } (sl 165 9) (pcv 165) 60
shrincs_block b174 := symRun { noAlias := true } (sl 174 5) (pcv 174) 60
shrincs_block b179 := symRun { noAlias := true } (sl 179 4) (pcv 179) 60
shrincs_block b183 := symRun { noAlias := true } (sl 183 12) (pcv 183) 60
shrincs_block b195 := symRun { noAlias := true } (sl 195 1) (pcv 195) 60
shrincs_block b196 := symRun { noAlias := true } (sl 196 4) (pcv 196) 60

variable {s0 : MachineState} {pk : PublicKey} {gd : GoodDigest} {p : ParsedSig} {carry : Nat}

/-- The loop runs while the height is below this. -/
def climbN (l : Nat) : Nat := htHeight l - 1
theorem climbN_le : ∀ l < 4, climbN l ≤ 9 := by decide

/-- Where the loop is at height `k`. -/
def atPc (l k : Nat) : Word := if k < climbN l then pcv 163 else pcv 200

/-- Node `cur` of height `k` in layer `l`; its sibling is in slot `P`, and `nc` is the nonce of the node above. -/
structure Nd (s0 : MachineState) (l tree lf P k idx nc : Nat) (cur : Node) (s : MachineState) : Prop where
  lr : LR s0 l tree lf s
  x20 : s.getReg .x20 = nodeLo0 cur
  x21 : s.getReg .x21 = nodeLo1 cur
  hb : nodeHiBit cur = 0
  x22 : s.getReg .x22 = BitVec.ofNat 64 nc <<< 33
  x23 : s.getReg .x23 = BitVec.ofNat 64 (climbN l)
  x24 : s.getReg .x24 = BitVec.ofNat 64 (mnodeA P)
  x25 : s.getReg .x25 = BitVec.ofNat 64 idx
  x26 : s.getReg .x26 = BitVec.ofNat 64 k

/-- Left and right child into the argument registers. -/
theorem children {s : MachineState} {A l tree lf P k idx nc : Nat} {cur sib : Node} (H : Nd s0 l tree lf P k idx nc cur s) (hpc : s.pc = pcv 165)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    ∃ t n, n ≤ 14 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 183 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur sib).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur sib).2 ∧ RegsPreserved [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ ([.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28] : List Reg), r ∈ ([.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28] : List Reg) := fun _ h => h
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := bv_ofNat_add _ _
  have e24 : BitVec.ofNat 64 A + 24#64 = BitVec.ofNat 64 (A + 24) := bv_ofNat_add _ _
  have v0 := ofNat_valid (a := A) h8 (by omega)
  have v8 := ofNat_valid (a := A + 8) (by omega) (by omega)
  have v24 := ofNat_valid (a := A + 24) (by omega) (by omega)
  obtain ⟨g0, g8, gh⟩ := hs
  have s1 := stp b165 (by decide) s hpc (by simp [Result.obligs, b165.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5, e8, e24, v0, v8, v24])
  have p1 : (b165.res.toState s).pc = if idx % 2 = 0 then pcv 174 else pcv 179 := by
    simp only [Result.toState, SymState.toState_pc, b165.res, E.eval, BinOp.eval, CmpOp.eval, H.x25, and_one]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h]
  have r1 : RegsPreserved [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28] s (b165.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b165.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u6 : (b165.res.toState s).getReg .x6 = nodeLo0 sib := by
    rw [← g0, ← H.x20]; simp only [Result.toState, SymState.toState_getReg, b165.res, RegFile.get, E.eval, BinOp.eval, hx5, e24]
  have u7 : (b165.res.toState s).getReg .x7 = nodeLo1 sib := by
    rw [← g8]; simp only [Result.toState, SymState.toState_getReg, b165.res, RegFile.get, E.eval, BinOp.eval, hx5, e8]
  have u14 : (b165.res.toState s).getReg .x14 = 0#64 := rfl
  have u17 : (b165.res.toState s).getReg .x17 = 0#64 := rfl
  generalize b165.res.toState s = u at *
  have u20 := (r1 .x20 (by decide)).trans H.x20
  have u21 := (r1 .x21 (by decide)).trans H.x21
  rcases Nat.mod_two_eq_zero_or_one idx with h | h
  · rw [if_pos h] at p1
    have s2 := stp b174 (by decide) u p1 (by simp [Result.obligs, b174.res, Oblig.all])
    refine ⟨_, _, by decide, s1.trans s2, rfl, ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28]) rfl u _) hid hid,
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩ <;> simp only [order, if_pos h]
    · exact ⟨u20, u21, by rw [H.hb]; exact u14⟩
    · exact ⟨u6, u7, by rw [gh]; exact u17⟩
  · rw [if_neg (by omega)] at p1
    have s2 := stp b179 (by decide) u p1 (by simp [Result.obligs, b179.res, Oblig.all])
    refine ⟨_, _, by decide, s1.trans s2, rfl, ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28]) rfl u _) hid hid,
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩ <;> simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]
    · exact ⟨u6, u7, by rw [gh]; exact u14⟩
    · exact ⟨u20, u21, by rw [H.hb]; exact u17⟩

theorem hdr_node (l idx k nc : Nat) (hl : l < 4) (hi : idx < 1024) (hk : k < 9) (hn : nc < 128) :
    ((((512#64 ||| (BitVec.ofNat 64 l <<< 12)) ||| (BitVec.ofNat 64 (idx / 2) <<< 16)) ||| (BitVec.ofNat 64 k <<< 28)) ||| (BitVec.ofNat 64 nc <<< 33)) =
      packHdr0 0 KIND_H_HT l (idx / 2) k nc 0 := by
  rw [← hdr_nonce KIND_H_HT l (idx / 2) k nc hn]
  have hm := packHdr0_or_fields 0 KIND_H_HT l (idx / 2) k 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  rw [← hm]
  simp [KIND_H_HT, show (0#64 ||| (2#64 <<< 8) : Word) = 512#64 from rfl]

/-- Registers that one step of the climb changes. -/
abbrev bodyClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x21, .x22, .x24, .x25, .x26, .x28]

/-- One path step, with the sibling at address `A`. -/
theorem body_spec {l k idx nc A tree lf P : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024) (hnc : nc < 128)
    (H : Nd s0 l tree lf P k idx nc cur s) (hpc : s.pc = pcv 165) (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    SimRun verifyImage s (hQuery (wireHN l tree (idx / 2) k nc (order idx cur sib).1 (order idx cur sib).2)) 64 (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd s0 l tree lf P (k + 1) (idx / 2) 0 (merkleNodeOf ans) t ∧ HoutAt t ans ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 68 1) := by
  have h9 := climbN_le l hl
  have hid : ∀ r ∈ bodyClob, r ∈ bodyClob := fun _ h => h
  obtain ⟨u, n, hn, s1, p1, a1, a2, r1, m1⟩ := children H hpc hx5 h8 hA hs
  have s2 := stp b183 (by decide) u p1 (by simp [Result.obligs, b183.res, Oblig.all])
  have r2 : RegsPreserved bodyClob s (b183.res.toState u) := r1.trans (SymState.regsPreserved (clob := [.x1, .x5, .x10, .x11, .x22, .x25]) rfl u _) (by decide) (by decide)
  have e25 : (b183.res.toState u).getReg .x25 = BitVec.ofNat 64 (idx / 2) := by
    simp only [Result.toState, SymState.toState_getReg, b183.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), H.x25]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have e10 : (b183.res.toState u).getReg .x10 = packHdr0 0 KIND_H_HT l (idx / 2) k nc 0 := by
    rw [← hdr_node l idx k nc hl hi (by omega) hnc, ← pow_one 2, ← bv_shr_ofNat_eq idx 1 (by omega), ← H.x22]
    simp only [Result.toState, SymState.toState_getReg, b183.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), H.x25, r1 .x8 (by decide), H.lr.x8,
      r1 .x26 (by decide), H.x26, r1 .x22 (by decide)]
    rfl
  have e11 : (b183.res.toState u).getReg .x11 = BitVec.ofNat 64 tree := (r1 .x18 (by decide)).trans H.lr.x18
  have a1' : NodeRegs (b183.res.toState u) .x12 .x13 .x14 _ := a1
  have a2' : NodeRegs (b183.res.toState u) .x15 .x16 .x17 _ := a2
  have m2 : ∀ a, (b183.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
  have p2 : (b183.res.toState u).pc = VF_PC_hash_merge_m := rfl
  have x1 : (b183.res.toState u).getReg .x1 = pcv 195 := rfl
  have e22 : (b183.res.toState u).getReg .x22 = 0#64 := rfl
  have e23 : (b183.res.toState u).getReg .x23 = BitVec.ofNat 64 (climbN l) := (r1 .x23 (by decide)).trans H.x23
  have e24 : (b183.res.toState u).getReg .x24 = BitVec.ofNat 64 (mnodeA P) := (r1 .x24 (by decide)).trans H.x24
  have e26 : (b183.res.toState u).getReg .x26 = BitVec.ofNat 64 k := (r1 .x26 (by decide)).trans H.x26
  have e3 : (b183.res.toState u).getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans H.lr.x3
  have s12 := s1.trans s2
  generalize b183.res.toState u = v at *
  have hm := hashMergeN_spec codeAt_VF_hash_merge_m v p2 e3 KIND_H_HT l tree (idx / 2) k nc _ _ e10 e11 a1'.1 a1'.2.1 a1'.2.2 a2'.1 a2'.2.1 a2'.2.2
  refine (SimRun.then_exists_steps (k := 18) (simPre s12 hm (Q := fun w ans c => w.pc = pcv 195 ∧ HoutAt w ans ∧ RegsPreserved hashMergeMClob v w ∧
    MemEqOutside hashBufRange v w ∧ Cost c (n + 12 + 19) 1) ?_) (Q := _) ?_).conseq (by change n + 12 + 19 + 18 ≤ 64; omega) (fun _ _ _ h _ => h)
  · rintro w ans c ⟨wpc, w0, w8, w16, w24, wr, wm, rfl⟩
    refine ⟨by rw [wpc, x1]; decide, fun i hi4 => ?_, wr, wm, costMono (costAdd (costSteps _ _) (show Cost _ 19 1 from by simp [Cost, ORACLE_QUERY_RISCV_CYCLES])) le_rfl (by decide)⟩
    interval_cases i
    · simpa using w0
    · exact w8
    · exact w16
    · exact w24
  · rintro w ans c ⟨wpc, wh, wr, wm, wc⟩ _
    have s3 := stp b195 (by decide) w wpc (by simp [Result.obligs, b195.res, Oblig.all])
    have m3 : ∀ a, (b195.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have r3 : RegsPreserved [.x1] w (b195.res.toState w) := SymState.regsPreserved rfl w _
    obtain ⟨y, s4, yp, y10, y11, -, yr, ym⟩ := houtNodeM_spec codeAt_VF_hout_nodem (b195.res.toState w) rfl ((wr .x3 (by decide)).trans e3) ans ((m3 _).trans (by simpa using wh 0 (by decide)))
      ((m3 _).trans (wh 1 (by decide))) ((m3 _).trans (wh 2 (by decide)))
    have ry : RegsPreserved (hashMergeMClob ++ .x1 :: houtNodeC1Clob) v y := (wr.trans r3 (by decide) (by decide)).trans yr (fun _ h => h) (by decide)
    have s5 := stp b196 (by decide) y (yp.trans (show pcv 196 &&& ~~~1#64 = pcv 196 by decide)) (by simp [Result.obligs, b196.res, Oblig.all])
    have m5 : ∀ a, (b196.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
    have r5 : RegsPreserved [.x20, .x21, .x26] y (b196.res.toState y) := SymState.regsPreserved rfl y _
    have rA : RegsPreserved bodyClob s (b196.res.toState y) := (r2.trans ry hid (by decide)).trans r5 hid (by decide)
    have y26 := (ry .x26 (by decide)).trans e26
    have y23 := (ry .x23 (by decide)).trans e23
    refine ⟨_, _, _, by decide, (s3.trans s4).trans s5, ?_, ⟨H.lr.keep rA (by decide), y10, y11, merkle_hiBit_zero (inMerkle_merkleNodeOf ans), ?_, y23,
      (ry .x24 (by decide)).trans e24, (ry .x25 (by decide)).trans e25, ?_⟩, fun i hi4 => ((m5 _).trans ((ym _).trans (m3 _))).trans (wh i hi4), rA, fun a ha => ?_, ?_⟩
    · simp only [Result.toState, SymState.toState_pc, b196.res, E.eval, BinOp.eval, CmpOp.eval, y26, y23]
      rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) from bv_ofNat_add _ _, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [decide_eq_true_eq]; rfl
    · exact ((ry .x22 (by decide)).trans e22).trans (by decide)
    · simp only [Result.toState, SymState.toState_getReg, b196.res, RegFile.get, E.eval, BinOp.eval, y26]
      exact bv_ofNat_add _ _
    · rw [m5, ym, m3, wm a ha, m2]
    · exact costMono (costAdd wc (costSteps _ _)) (by change n + 12 + 19 + (1 + 15 + 4) ≤ 68; omega) (by decide)

/-- One turn of the loop: the sibling is in slot `P`. -/
theorem turn_spec {l k idx tree lf P : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024) (hP : P ≤ 36)
    (H : Nd s0 l tree lf P k idx 0 cur s) (hpc : s.pc = atPc l k) (hs : Sib s (mnodeA P) cur sib) :
    SimRun verifyImage s (hQuery (wireHN l tree (idx / 2) k 0 (order idx cur sib).1 (order idx cur sib).2)) 66 (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd s0 l tree lf (P + 1) (k + 1) (idx / 2) 0 (merkleNodeOf ans) t ∧ HoutAt t ans ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 70 1) := by
  rw [atPc, if_pos hk] at hpc
  have s1 := stp b163 (by decide) s hpc (by simp [Result.obligs, b163.res, Oblig.all])
  have r1 : RegsPreserved [.x5, .x24] s (b163.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b163.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u5 : (b163.res.toState s).getReg .x5 = BitVec.ofNat 64 (mnodeA P) := H.x24
  have u24 : (b163.res.toState s).getReg .x24 = BitVec.ofNat 64 (mnodeA (P + 1)) := by
    simp only [Result.toState, SymState.toState_getReg, b163.res, RegFile.get, E.eval, BinOp.eval, H.x24]
    exact (bv_ofNat_add _ 32).trans (congrArg _ (by unfold mnodeA; omega))
  have up : (b163.res.toState s).pc = pcv 165 := rfl
  generalize b163.res.toState s = u at *
  have H' : Nd s0 l tree lf (P + 1) k idx 0 cur u := ⟨H.lr.keep r1 (by decide), (r1 _ (by decide)).trans H.x20, (r1 _ (by decide)).trans H.x21, H.hb,
    (r1 _ (by decide)).trans H.x22, (r1 _ (by decide)).trans H.x23, u24, (r1 _ (by decide)).trans H.x25, (r1 _ (by decide)).trans H.x26⟩
  refine (simPre s1 (body_spec hl hk hi (by decide) H' up u5 (by unfold mnodeA; omega) (by unfold mnodeA; omega) (by simpa only [Sib, m1] using hs)) (Q := _) ?_).conseq
    (by decide) (fun _ _ _ h _ => h)
  rintro t ans c ⟨q1, q2, q3, q4, q5, q6⟩
  exact ⟨q1, q2, q3, (r1.mono (by decide)).trans q4 (fun _ h => h) (fun _ h => h), fun a ha => (q5 a ha).trans (m1 a), costMono (costAdd (costSteps _ _) q6) (by decide) (by decide)⟩

/-- The loop from height `k` up to the two nodes below the root, `n` turns. -/
theorem climb_loop (V : Env s0 pk gd p carry) {l tree lf b sh : Nat} (hl : l < 4) (hb : b + (htHeight l - 1 - (sh + 1)) ≤ 36) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState),
    sh + 1 ≤ k → k + n = htHeight l - 1 → idx < 1024 → Fr s0 s → Nd s0 l tree lf (b + (k - sh - 1)) k idx 0 cur s → s.pc = atPc l k →
    SimRun verifyImage s (climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt gd.pos p (b + (k - sh - 1))) n k idx cur) (66 * n) (fun t r c =>
      t.pc = atPc l (htHeight l - 1) ∧ Nd s0 l tree lf (b + (htHeight l - 1 - sh - 1)) (htHeight l - 1) (idx / 2 ^ n) 0 r t ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c (70 * n) n) := by
  intro n
  induction n with
  | zero =>
    intro k idx cur s _ hkn _ _ H hpc
    obtain rfl : k = htHeight l - 1 := by omega
    rw [climbM]
    exact simPure _ (Steps.refl s) ⟨hpc, by simpa using H, RegsPreserved.refl _ _, fun _ _ => rfl, costSteps 0 0⟩
  | succ n ih =>
    intro k idx cur s hk hkn hi hF H hpc
    have hc : htHeight l - 1 ≤ climbN l := by interval_cases l <;> decide
    rw [climbM]
    refine (SimRun.bind_flat (turn_spec hl (by omega) hi (by omega) H hpc (slot_sib V hF (by omega) cur)) (m₂ := 66 * n) (fun t ans c ht _ => ?_)).conseq (by omega)
      (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, -, q4, q5, q6⟩ := ht
    rw [show b + (k - sh - 1) + 1 = b + (k + 1 - sh - 1) by omega] at q2
    refine (ih (k + 1) (idx / 2) (merkleNodeOf ans) t (by omega) (by omega) (by omega) (hF.step q5 (by simp)) q2 q1).conseq le_rfl ?_
    rintro u r c' ⟨w1, w2, w3, w4, w5⟩ _
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at w2
    exact ⟨w1, w2, q4.trans w3 (fun _ h => h) (fun _ h => h), q5.trans w4, costMono (costAdd q6 w5) (by omega) (by omega)⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
