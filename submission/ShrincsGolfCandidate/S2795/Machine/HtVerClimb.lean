import ShrincsGolfCandidate.S2795.Machine.HtVerBase

/-! # `ht_verify`: one step of the path climb -/

namespace ShrincsGolfCandidate.S2795.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block b172 := symRun { noAlias := true } (sl 166 2) (pcv 166) 60
shrincs_block b174 := symRun { noAlias := true } (sl 168 7) (pcv 168) 60
shrincs_block b181 := symRun { noAlias := true } (sl 175 6) (pcv 175) 60
shrincs_block b187 := symRun { noAlias := true } (sl 181 9) (pcv 181) 60
shrincs_block b197 := symRun { noAlias := true } (sl 190 1) (pcv 190) 60
shrincs_block b198 := symRun { noAlias := true } (sl 191 3) (pcv 191) 60
shrincs_block b201 := symRun { noAlias := true } (sl 194 1) (pcv 194) 60
shrincs_block b202 := symRun { noAlias := true } (sl 195 1) (pcv 195) 60
shrincs_block b203 := symRun { noAlias := true } (sl 196 1) (pcv 196) 60
shrincs_block b204 := symRun { noAlias := true } (sl 197 5) (pcv 197) 60

variable {s0 : MachineState}

/-- Hashed path heights of layer `l`: the loop runs while the height is below this. -/
def climbN (l : Nat) : Nat := htHeight l - 1

/-- Left and right child into the argument registers. -/
theorem children {s : MachineState} {A idx : Nat} {cur sib : Node} (hpc : s.pc = pcv 166) (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0)
    (hA : A + 24 ≤ 0x1000000) (hs : NdA s A sib) (hc : NodeRegs s .x20 .x21 .x22 cur) (hx25 : s.getReg .x25 = BitVec.ofNat 64 idx) :
    ∃ t k, k ≤ 9 ∧ Steps verifyImage s k k t ∧ t.pc = pcv 181 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur sib).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur sib).2 ∧ RegsPreserved [.x6, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := stp b172 (by decide) s hpc (by simp [Result.obligs, b172.res, Oblig.all])
  have p1 : (b172.res.toState s).pc = if idx % 2 = 0 then pcv 168 else pcv 175 := by
    simp only [Result.toState, SymState.toState_pc, b172.res, E.eval, BinOp.eval, CmpOp.eval, hx25, and_one]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h]
  have r1 : RegsPreserved [.x6] s (b172.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b172.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize b172.res.toState s = u at *
  have ux5 : u.getReg .x5 = BitVec.ofNat 64 A := (r1 _ (by decide)).trans hx5
  have uc := nrKeep hc r1 (by decide)
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := bv_ofNat_add _ _
  have e16 : BitVec.ofNat 64 A + 16#64 = BitVec.ofNat 64 (A + 16) := bv_ofNat_add _ _
  have v0 := ofNat_valid (a := A) h8 (by omega)
  have v8 := ofNat_valid (a := A + 8) (by omega) (by omega)
  have v16 := ofNat_valid (a := A + 16) (by omega) (by omega)
  obtain ⟨g0, g8, g16⟩ := hs
  rcases Nat.mod_two_eq_zero_or_one idx with h | h
  · rw [if_pos h] at p1
    have s2 := stp b174 (by decide) u p1 (by simp [Result.obligs, b174.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ux5, e8, e16, v0, v8, v16])
    refine ⟨_, _, by decide, s1.trans s2, rfl, ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x12, .x13, .x14, .x15, .x16, .x17]) rfl u _) (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩
    · simp only [order, if_pos h]
      exact ⟨uc.1, uc.2.1, uc.2.2⟩
    · simp only [order, if_pos h]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState, SymState.toState_getReg, b174.res, RegFile.get, E.eval, BinOp.eval, ux5, e8, e16, m1, g0, g8, g16]
  · rw [if_neg (by omega)] at p1
    have s2 := stp b181 (by decide) u p1 (by simp [Result.obligs, b181.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ux5, e8, e16, v0, v8, v16])
    refine ⟨_, _, by decide, s1.trans s2, rfl, ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x12, .x13, .x14, .x15, .x16, .x17]) rfl u _) (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩
    · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState, SymState.toState_getReg, b181.res, RegFile.get, E.eval, BinOp.eval, ux5, e8, e16, m1, g0, g8, g16]
    · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]
      exact ⟨uc.1, uc.2.1, uc.2.2⟩

theorem hdr_node (l idx k : Nat) (hl : l < 4) (hi : idx < 1024) (hk : k < 9) :
    ((((BitVec.ofNat 64 l <<< 12) ||| 512#64) ||| (BitVec.ofNat 64 (idx / 2) <<< 16)) ||| (BitVec.ofNat 64 k <<< 28)) = packHdr0 0 KIND_H_HT l (idx / 2) k 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 12) 512#64]
  have hm := packHdr0_or_fields 0 KIND_H_HT l (idx / 2) k 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  simpa [KIND_H_HT, show (0#64 ||| (2#64 <<< 8) : Word) = 512#64 from rfl] using hm

theorem sel_cmp : ∀ l < 4, ∀ k < climbN l, (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 (l % 2)) = decide (k < l % 2) ∧
    (BitVec.ofNat 64 l + BitVec.ofNat 64 k == 11#64) = decide (l + k = 11) ∧ (htNodeExtra l k = if k < l % 2 ∨ l + k = 11 then 0 else 1) := by decide

theorem climbN_le : ∀ l < 4, climbN l ≤ 9 := by decide

/-- After the first call: to `rep_nodem` for a doubled node, else to `hout_nodem`. -/
theorem sel_spec {s : MachineState} {l k : Nat} (hl : l < 4) (hk : k < climbN l) (hpc : s.pc = pcv 190) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 k) (hx27 : s.getReg .x27 = BitVec.ofNat 64 (l % 2)) :
    ∃ t n, n ≤ 5 ∧ Steps verifyImage s n n t ∧ t.pc = (if htNodeExtra l k = 1 then VF_PC_rep_nodem else VF_PC_hout_nodem) ∧
      t.getReg .x1 = (if htNodeExtra l k = 1 then pcv 195 else pcv 197) ∧ RegsPreserved [.x1, .x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨c1, c2, c3⟩ := sel_cmp l hl k hk
  have s1 := stp b197 (by decide) s hpc (by simp [Result.obligs, b197.res, Oblig.all])
  have p1 : (b197.res.toState s).pc = if k < l % 2 then pcv 196 else pcv 191 := by
    simp only [Result.toState, SymState.toState_pc, b197.res, E.eval, CmpOp.eval, hx26, hx27, c1, decide_eq_true_eq]
  have r1 : RegsPreserved [.x1, .x5, .x6, .x13] s (b197.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b197.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize b197.res.toState s = u at *
  have hid : ∀ r ∈ ([.x1, .x5, .x6, .x13] : List Reg), r ∈ ([.x1, .x5, .x6, .x13] : List Reg) := fun _ h => h
  by_cases h1 : k < l % 2
  · rw [if_pos h1] at p1
    rw [if_pos (Or.inl h1)] at c3
    have s2 := stp b203 (by decide) u p1 (by simp [Result.obligs, b203.res, Oblig.all])
    exact ⟨_, _, by decide, s1.trans s2, by rw [c3]; rfl, by rw [c3]; rfl, r1.trans (SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13]) rfl u _) hid hid,
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩
  rw [if_neg h1] at p1
  have s2 := stp b198 (by decide) u p1 (by simp [Result.obligs, b198.res, Oblig.all])
  have p2 : (b198.res.toState u).pc = if l + k = 11 then pcv 196 else pcv 194 := by
    simp only [Result.toState, SymState.toState_pc, b198.res, E.eval, BinOp.eval, CmpOp.eval, r1 .x8 (by decide), r1 .x26 (by decide), hx26, hx8, c2, decide_eq_true_eq]
  have r2 := r1.trans (SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13]) (st := b198.res.st) rfl u (b198.res.pc.eval u)) hid hid
  have m2 : ∀ a, (b198.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
  change RegsPreserved _ s (b198.res.toState u) at r2
  generalize b198.res.toState u = v at *
  by_cases h2 : l + k = 11
  · rw [if_pos h2] at p2
    rw [if_pos (Or.inr h2)] at c3
    have s3 := stp b203 (by decide) v p2 (by simp [Result.obligs, b203.res, Oblig.all])
    exact ⟨_, _, by decide, (s1.trans s2).trans s3, by rw [c3]; rfl, by rw [c3]; rfl, r2.trans (SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13]) rfl v _) hid hid,
      fun a => (SymState.memEq_of_nil rfl v _ a).trans (m2 a)⟩
  · rw [if_neg h2] at p2
    rw [if_neg (by tauto)] at c3
    have s3 := stp b201 (by decide) v p2 (by simp [Result.obligs, b201.res, Oblig.all])
    exact ⟨_, _, by decide, (s1.trans s2).trans s3, by rw [c3]; rfl, by rw [c3]; rfl, r2.trans (SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13]) rfl v _) hid hid,
      fun a => (SymState.memEq_of_nil rfl v _ a).trans (m2 a)⟩

/-- Registers that one step of the climb changes. -/
abbrev bodyClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x21, .x22, .x25, .x26]

/-- The node after its hash calls: registers, height, loop test. -/
theorem body_end {t : MachineState} {l k e : Nat} {ans : BitVec 256} (hl : l < 4) (hk : k < climbN l) (hpc : t.pc = if e = 1 then pcv 195 else pcv 197)
    (hn : NodeRegs t .x10 .x11 .x12 (merkleNodeOf e ans)) (hx23 : t.getReg .x23 = BitVec.ofNat 64 (climbN l)) (hx26 : t.getReg .x26 = BitVec.ofNat 64 k) :
    ∃ u n, n ≤ 6 ∧ Steps verifyImage t n n u ∧ u.pc = (if k + 1 < climbN l then pcv 158 else pcv 202) ∧ NodeRegs u .x20 .x21 .x22 (merkleNodeOf e ans) ∧
      u.getReg .x26 = BitVec.ofNat 64 (k + 1) ∧ RegsPreserved [.x20, .x21, .x22, .x26] t u ∧ ∀ a, u.getMem a = t.getMem a := by
  have h9 := climbN_le l hl
  obtain ⟨v, n, hn1, s1, p1, r1, m1⟩ : ∃ v n, n ≤ 1 ∧ Steps verifyImage t n n v ∧ v.pc = pcv 197 ∧ RegsPreserved [] t v ∧ ∀ a, v.getMem a = t.getMem a := by
    by_cases he : e = 1
    · rw [if_pos he] at hpc
      exact ⟨_, _, by decide, stp b202 (by decide) t hpc (by simp [Result.obligs, b202.res, Oblig.all]), rfl, SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
    · rw [if_neg he] at hpc
      exact ⟨t, 0, by decide, Steps.refl _, hpc, RegsPreserved.refl _ _, fun _ => rfl⟩
  have s2 := stp b204 (by decide) v p1 (by simp [Result.obligs, b204.res, Oblig.all])
  refine ⟨_, _, ?_, s1.trans s2, ?_, ⟨(r1 _ (by decide)).trans hn.1, (r1 _ (by decide)).trans hn.2.1, (r1 _ (by decide)).trans hn.2.2⟩, ?_,
    r1.trans (SymState.regsPreserved (clob := [.x20, .x21, .x22, .x26]) rfl v _) (by decide) (by decide), fun a => (SymState.memEq_of_nil rfl v _ a).trans (m1 a)⟩
  · change n + 5 ≤ 6; omega
  · simp only [Result.toState, SymState.toState_pc, b204.res, E.eval, BinOp.eval, CmpOp.eval, r1 .x26 (by decide), r1 .x23 (by decide), hx26, hx23]
    rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) from bv_ofNat_add _ _, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [decide_eq_true_eq]
  · simp only [Result.toState, SymState.toState_getReg, b204.res, RegFile.get, E.eval, BinOp.eval, r1 .x26 (by decide), hx26]
    exact bv_ofNat_add _ _

/-- One path step, from the chosen sibling at address `A`. -/
theorem body_spec {l k idx A tree lf : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024)
    (hR : LR s0 l tree lf s) (hpc : s.pc = pcv 166) (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0)
    (hA : A + 24 ≤ 0x1000000) (hs : NdA s A sib) (hc : NodeRegs s .x20 .x21 .x22 cur) (hx25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (climbN l)) (hx26 : s.getReg .x26 = BitVec.ofNat 64 k) (hx27 : s.getReg .x27 = BitVec.ofNat 64 (l % 2)) :
    SimRun verifyImage s (htNodeHashM l tree (idx / 2) k (order idx cur sib).1 (order idx cur sib).2) 85 (fun t ans c =>
      t.pc = (if k + 1 < climbN l then pcv 158 else pcv 202) ∧ NodeRegs t .x20 .x21 .x22 (merkleNodeOf (htNodeExtra l k) ans) ∧
      t.getReg .x25 = BitVec.ofNat 64 (idx / 2) ∧ t.getReg .x26 = BitVec.ofNat 64 (k + 1) ∧ (htNodeExtra l k = 0 → HoutAt t ans) ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 85 (1 + htNodeExtra l k)) := by
  have h9 := climbN_le l hl
  obtain ⟨u, n, hn, s1, p1, a1, a2, r1, m1⟩ := children hpc hx5 h8 hA hs hc hx25
  have s2 := stp b187 (by decide) u p1 (by simp [Result.obligs, b187.res, Oblig.all])
  have r2 : RegsPreserved bodyClob s (b187.res.toState u) := r1.trans (SymState.regsPreserved (clob := [.x1, .x5, .x10, .x11, .x25]) rfl u _) (by decide) (by decide)
  have e25 : (b187.res.toState u).getReg .x25 = BitVec.ofNat 64 (idx / 2) := by
    simp only [Result.toState, SymState.toState_getReg, b187.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), hx25]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have e10 : (b187.res.toState u).getReg .x10 = packHdr0 0 KIND_H_HT l (idx / 2) k 0 0 := by
    rw [← hdr_node l idx k hl hi (by omega), ← pow_one 2, ← bv_shr_ofNat_eq idx 1 (by omega)]
    simp only [Result.toState, SymState.toState_getReg, b187.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), hx25, r1 .x8 (by decide), hR.x8,
      r1 .x26 (by decide), hx26]
    rfl
  have e11 : (b187.res.toState u).getReg .x11 = BitVec.ofNat 64 tree := (r1 .x18 (by decide)).trans hR.x18
  have a1' : NodeRegs (b187.res.toState u) .x12 .x13 .x14 _ := a1
  have a2' : NodeRegs (b187.res.toState u) .x15 .x16 .x17 _ := a2
  have m2 : ∀ a, (b187.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
  have p2 : (b187.res.toState u).pc = VF_PC_hash_merge_m := rfl
  have x1 : (b187.res.toState u).getReg .x1 = pcv 190 := rfl
  have s12 := s1.trans s2
  have e26 : (b187.res.toState u).getReg .x26 = BitVec.ofNat 64 k := (r1 .x26 (by decide)).trans hx26
  generalize b187.res.toState u = v at *
  have hm := hashMergeM_spec_buf codeAt_VF_hash_merge_m v p2 KIND_H_HT l tree (idx / 2) k _ _ e10 e11 a1'.1 a1'.2.1 a1'.2.2 a2'.1 a2'.2.1 a2'.2.2
  rw [htNodeHashM_second]
  have hb := SimRun.bind_flat (ideal₂ := secondM (htNodeExtra l k) (wireHRep l tree (idx / 2) k 0)) (m₂ := 44)
    (Q := fun t ans c => t.pc = (if k + 1 < climbN l then pcv 158 else pcv 202) ∧ NodeRegs t .x20 .x21 .x22 (merkleNodeOf (htNodeExtra l k) ans) ∧
      t.getReg .x25 = BitVec.ofNat 64 (idx / 2) ∧ t.getReg .x26 = BitVec.ofNat 64 (k + 1) ∧ (htNodeExtra l k = 0 → HoutAt t ans) ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 66 (1 + htNodeExtra l k)) hm (fun w x c1 hw _ => by
    obtain ⟨wpc, w0, w8, w16, w24, wr, wm, w10, w12, b0, b8, rfl⟩ := hw
    have wR : RegsPreserved bodyClob s w := r2.trans wr (fun _ h => h) (by decide)
    obtain ⟨z, n', hn', s3, zp, z1, zr, zm⟩ := sel_spec (s := w) hl hk (by rw [wpc, x1]; decide) ((wR .x8 (by decide)).trans hR.x8)
      ((wr .x26 (by decide)).trans e26) ((wR .x27 (by decide)).trans hx27)
    have ht := bufTail_spec (repAt_of_core coreAt_VF) codeAt_VF_hout_nodem (htNodeExtra l k) (htNodeExtra_cases l k) w z n' s3 zp ADDR_HBUF (Or.inl rfl) zr zm
      KIND_H_HT l tree (idx / 2) k _ (by decide) x w10 w12 b0 b8 w0 w8 w16 w24
    refine (SimRun.then_exists_steps (k := 6) ht (Q := _) (fun t ans c ht _ => ?_)).conseq (by rcases htNodeExtra_cases l k with h | h <;> rw [h] <;> omega)
      (fun _ _ _ h _ => h)
    obtain ⟨tpc, t10, t11, t12, tout, tr, tm, rfl⟩ := ht
    have tR : RegsPreserved bodyClob s t := wR.trans tr (fun _ h => h) (by decide)
    obtain ⟨y, j, hj, s4, yp, yn, y26, yr, ym⟩ := body_end (t := t) (e := htNodeExtra l k) (ans := ans) hl hk
      (by rw [tpc, z1]; split_ifs <;> decide) ⟨t10, t11, t12⟩ ((tR .x23 (by decide)).trans hx23) ((tr .x26 (by decide)).trans ((wr .x26 (by decide)).trans e26))
    refine ⟨y, j, j, hj, s4, yp, yn, ?_, y26, fun h0 => ?_, tR.trans yr (fun _ h => h) (by decide), fun a ha => ?_, ?_⟩
    · rw [yr .x25 (by decide), tr .x25 (by decide), wr .x25 (by decide), e25]
    · obtain ⟨o0, o1, o2, o3⟩ := tout h0
      intro i hi4
      rw [ym]
      interval_cases i
      · simpa using o0
      · exact o1
      · exact o2
      · exact o3
    · rw [ym, tm a (repRange_hbuf ha), wm a ha, m2]
    · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]
      rcases htNodeExtra_cases l k with h | h <;> rw [h] <;> omega)
  refine (simPre s12 hb (Q := _) (fun t ans c h => ?_)).conseq (by change n + 9 + (20 + 44) ≤ 85; omega) (fun _ _ _ h _ => h)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := h
  exact ⟨q1, q2, q3, q4, q5, q6, q7, costMono (costAdd (costSteps _ _) q8) (by change n + 9 + 66 ≤ 85; omega) (by omega)⟩

end ShrincsGolfCandidate.S2795.Machine.HtVer
