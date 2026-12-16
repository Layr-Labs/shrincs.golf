import ShrincsGolfCandidate.Match.Machine.HtVerBase
import ShrincsGolfCandidate.Match.Machine.HtVerChains
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.VfPk
import ShrincsGolfCandidate.Match.Bind2Ht

section -- HtVerHead
/-! # `ht_verify`: counter hash, digits and lowest path node of one layer (R2 stackless 176w) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b16a := symRun { noAlias := true } (sl 4 5) (pcv 4) 60
shrincs_block b16b := symRun { noAlias := true } (sl 9 10) (pcv 9) 60
shrincs_block bHmm := symRun { noAlias := true } (CODE_hash_merge_mV.take 3) VF_PC_hash_merge_m 16
shrincs_block b65a := symRun { noAlias := true } (sl 19 2) (pcv 19) 60
shrincs_block b65b := symRun { noAlias := true } (sl 21 2) (pcv 21) 60
shrincs_block b72  := symRun { noAlias := true } (sl 44 4) (pcv 44) 60
shrincs_block b74  := symRun { noAlias := true } (sl 48 6) (pcv 48) 60
shrincs_block bRad := symRun { noAlias := true } (sl 54 3) (pcv 54) 60
shrincs_block b91  := symRun { noAlias := true } (sl 57 2) (pcv 57) 60

theorem rad_stub {s : MachineState} {l v : Nat} (hl : l < 4) (hv : v < 2 ^ 128)
    (hpc : s.pc = pcv 54) (h16 : s.getReg .x16 = BitVec.ofNat 64 (v / 2 ^ 64)) :
    ∃ t, Steps verifyImage s 3 3 t ∧
      t.pc = (if v < LEAF_RADIX l then pcv 57 else 0xffc#64) ∧
      RegsPreserved [.x6, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := stp bRad (by decide) s hpc (by simp [Result.obligs, bRad.res, Oblig.all])
  refine ⟨bRad.res.toState s, st, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have hrad : LEAF_RADIX l = 135 * 2 ^ 120 := by interval_cases l <;> decide
  have hlt : v / 2 ^ 64 < 2 ^ 64 := by omega
  have hshr : BitVec.ofNat 64 (v / 2 ^ 64) >>> 56 = BitVec.ofNat 64 (v / 2 ^ 120) := by
    rw [bv_shr_ofNat_eq _ 56 hlt]; congr 1; omega
  have hge : (BitVec.ofNat 64 (v / 2 ^ 120)).ult 135#64 = decide (v < LEAF_RADIX l) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (135#64 : Word).toNat = 135 from rfl, hrad]
    exact decide_eq_decide.mpr (by omega)
  simp only [Result.toState, SymState.toState_pc, bRad.res, E.eval, BinOp.eval, CmpOp.eval, h16]
  change (if (!(BitVec.ofNat 64 (v / 2 ^ 64) >>> 56).ult 135#64) = true then 0xffc#64 else pcv 57) = _
  rw [hshr, hge]
  by_cases h : v < LEAF_RADIX l
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

/-! ### Numbers -/

theorem hdr_wots (l lf ctr : Nat) (a b : Node) (hl : l < 16) (hlf : lf < 4096) (hc : ctr < 2 ^ 24) :
    ((((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 lf <<< 12)) ||| (BitVec.ofNat 64 ctr <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit a) <<< 48)) |||
        (BitVec.ofNat 64 (nodeHiBit b) <<< 49)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 8) 4#64]
  have h1 := nodeHiBit_lt2 a
  have h2 := nodeHiBit_lt2 b
  rw [bv_or_shift_eq_add (a := 4) (by decide) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

/-- Value of `x18` on entry to layer `l`: `pos.nat` at `l = 0`, `htTree (l - 1) pos.nat` afterwards. -/
def prevTree (l : Nat) (q : HTPos) : Nat := match l with
  | 0 => q.nat
  | l' + 1 => htTree l' q.nat

theorem prevTree_shr (q : HTPos) (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 (prevTree l q) >>> (((BitVec.ofNat 64 l &&& 1#64) + 9#64).toNat % 64) = BitVec.ofNat 64 (htTree l q.nat) := by
  have h := posNat_lt q
  interval_cases l <;> simp only [prevTree, htTree, htBitOffset, htHeight]
  · rw [show ((BitVec.ofNat 64 0 &&& 1#64) + 9#64).toNat % 64 = 9 from rfl, bv_shr_ofNat_eq _ 9 (by omega)]
  · rw [show ((BitVec.ofNat 64 1 &&& 1#64) + 9#64).toNat % 64 = 10 from rfl, bv_shr_ofNat_eq _ 10 (by omega)]; congr 1; omega
  · rw [show ((BitVec.ofNat 64 2 &&& 1#64) + 9#64).toNat % 64 = 9 from rfl, bv_shr_ofNat_eq _ 9 (by omega)]; congr 1; omega
  · rw [show ((BitVec.ofNat 64 3 &&& 1#64) + 9#64).toNat % 64 = 10 from rfl, bv_shr_ofNat_eq _ 10 (by omega)]; congr 1; omega

theorem hWotsX_words (a : BitVec 256) : hWotsX a = (a.extractLsb' 0 64).toNat + (a.extractLsb' 64 64).toNat * 2 ^ 64 + (a.extractLsb' 128 64).toNat % 2 ^ 16 * 2 ^ 128 := by
  simp only [hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem small_consts : ∀ l < 4, K_HIT_144 * htCarryT l < 2 ^ 64 ∧ htCarryT l < 2 ^ 64 ∧ 0 < htCarryT l ∧ htMaxCtr l ≤ 2 ^ 24 ∧
    htAuth0HiRadix l * 2 ^ 105 * htCarryT l ≤ 2 ^ 128 ∧ 2 ^ 80 ≤ N_HTX l := by decide +kernel

theorem carried_fit {l rem c : Nat} (hl : l < 4) (hr : rem < htAuth0HiRadix l * 2 ^ 105) (hc : c < htCarryT l) : rem * htCarryT l + c < 2 ^ 128 := by
  obtain ⟨_, _, _, _, h, _⟩ := small_consts l hl
  have h1 : (rem + 1) * htCarryT l ≤ htAuth0HiRadix l * 2 ^ 105 * htCarryT l := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul] at h1
  omega

/-! ### The counter hash -/

abbrev headClob : List Reg := callerClob ++ [.x9, .x18, .x19]

/-- Counter of layer `l`, as in `verifyLayerM`. -/
def ctrAt (sg : ParsedSig) (l : Nat) : Nat := if h : l < 4 then sg.ctr ⟨l, h⟩ else 0

theorem hdr_wots0_hi (l lf ctr : Nat) (a b : Node) (hl : l < 16) (hlf : lf < 4096) (hc : ctr < 2 ^ 24)
    (ha : nodeHiBit a = 0) (hb : nodeHiBit b = 0) :
    ((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 lf <<< 12)) ||| (BitVec.ofNat 64 ctr <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  have h := hdr_wots l lf ctr a b hl hlf hc
  rw [ha, hb] at h ⊢
  simpa using h

private theorem head_hmm (u : MachineState) (hpc : u.pc = VF_PC_hash_merge_m) (h3 : u.getReg .x3 = 0x1000#64)
    (hz48 : u.getMem 0x1030#64 = 0#64) (hz56 : u.getMem 0x1038#64 = 0#64)
    (w0v w1v : Word) (msg : Node × Node) (h10 : u.getReg .x10 = w0v) (h11 : u.getReg .x11 = w1v)
    (h14 : u.getReg .x14 = 0#64) (hri : RootInput u msg) :
    ∃ v, Steps verifyImage u 3 3 v ∧ v.pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 3) ∧
      RegsPreserved [.x7] u v ∧ MemEqOutside [(0x1000, 0x1010)] u v ∧
      (∀ j < 8, v.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
        (fun j => match j with
          | 0 => w0v | 1 => w1v | 2 => nodeLo0 msg.1 | 3 => nodeLo1 msg.1 | 4 => nodeLo0 msg.2 | 5 => nodeLo1 msg.2 | _ => 0#64) j) := by
  have sHmm := symRun_sound bHmm (by have h := CodeAt.sub codeAt_VF_hash_merge_m 0 3 (by decide); rwa [show VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 0) = VF_PC_hash_merge_m from BitVec.add_zero _] at h) u hpc (by
    simp only [Result.obligs, bHmm.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3]; decide)
  have rHmm : RegsPreserved [.x7] u (bHmm.res.toState u) := SymState.regsPreserved rfl u _
  have mHmm : MemEqOutside [(0x1000, 0x1010)] u (bHmm.res.toState u) := fun a ha => by
    have h := ha (0x1000, 0x1010) (by simp)
    apply memEval_eq_of_ne
    simp only [bHmm.res, List.forall_mem_cons, Addr.eval, E.eval, h3]
    refine ⟨?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have pHmm : (bHmm.res.toState u).pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 3) := rfl
  have w0 : (bHmm.res.toState u).getMem 4096#64 = w0v := by
    simp only [Result.toState, SymState.toState_getMem, bHmm.res, memEval, Addr.eval, E.eval, BinOp.eval, h3, h10, h14]
    simp
  have w1 : (bHmm.res.toState u).getMem 4104#64 = w1v := by
    simp [Result.toState, SymState.toState_getMem, bHmm.res, memEval, Addr.eval, E.eval, h3, h11]
  have w2 : (bHmm.res.toState u).getMem 4112#64 = nodeLo0 msg.1 := (mHmm 0x1010#64 (by decide)).trans hri.1
  have w3 : (bHmm.res.toState u).getMem 4120#64 = nodeLo1 msg.1 := (mHmm 0x1018#64 (by decide)).trans hri.2.1
  have w4 : (bHmm.res.toState u).getMem 4128#64 = nodeLo0 msg.2 := (mHmm 0x1020#64 (by decide)).trans hri.2.2.1
  have w5 : (bHmm.res.toState u).getMem 4136#64 = nodeLo1 msg.2 := (mHmm 0x1028#64 (by decide)).trans hri.2.2.2
  have w6 : (bHmm.res.toState u).getMem 4144#64 = 0#64 := (mHmm 0x1030#64 (by decide)).trans hz48
  have w7 : (bHmm.res.toState u).getMem 4152#64 = 0#64 := (mHmm 0x1038#64 (by decide)).trans hz56
  refine ⟨bHmm.res.toState u, sHmm, pHmm, rHmm, mHmm, fun j hj => ?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [w0, w1, w2, w3, w4, w5, w6, w7]

theorem head_hash (V : Env s0 gd p authTop) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 4)
    (hx2 : s.getReg .x2 = 0x2000#64) (hx3 : s.getReg .x3 = 0x1000#64) (hx4 : s.getReg .x4 = 0x1000000#64)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (hx9 : s.getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (prevTree l gd.pos))
    (hri : RootInput s msg) (hx14 : s.getReg .x14 = 0#64) (hhi1 : nodeHiBit msg.1 = 0) (hhi2 : nodeHiBit msg.2 = 0) :
    SimRun verifyImage s (hQuery (wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2)) 38 (fun t a c =>
      t.pc = pcv 19 ∧ HoutAt t a ∧ LR l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ t.getReg .x12 = BitVec.ofNat 64 0x1040 ∧ RegsPreserved headClob s t ∧
      MemEqOutside vfHashBufRange s t ∧ Cost c 37 1) := by
  have hctr : ctrAt p l < 2 ^ 24 := by
    unfold ctrAt; rw [dif_pos hl]; exact lt_of_lt_of_le (V.enc.1 ⟨l, hl⟩) (small_consts l hl).2.2.2.1
  obtain ⟨_, _, _, _, _, hN, _⟩ := htL_le l hl
  have hlf : gd.pos.leafAt l < 1024 := by
    have : gd.pos.leafAt l < htN l := by
      interval_cases l
      exacts [gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt]
    omega
  have k3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have k8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have k12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have k24 : (24#64 : Word).toNat % 64 = 24 := rfl
  have aL : 0x1000#64 + BitVec.ofNat 64 l <<< 3 + 232#64 = BitVec.ofNat 64 (0x10e8 + 8 * l) := by interval_cases l <;> rfl
  have aC : 0x1000#64 + BitVec.ofNat 64 l <<< 3 + 112#64 = BitVec.ofNat 64 (0x1070 + 8 * l) := by interval_cases l <;> rfl
  have gL : s.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    rw [V.get hF _ (by unfold Saf; omega), ← V.dig.leaf l hl]
    exact congrArg _ (by interval_cases l <;> rfl)
  have gC : s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (ctrAt p l) := by
    rw [V.get hF _ (by unfold Saf; omega)]
    unfold ctrAt; rw [dif_pos hl, ← V.sig.ctr ⟨l, hl⟩]
    exact congrArg _ (bv_ofNat_add 0x1070 (8 * l)).symm
  have vv : ∀ n, n % 8 = 0 → n + 8 ≤ 0x1000000 → accessValid (BitVec.ofNat 64 n) 8 = true := fun n => ofNat_valid
  have s1a := stp b16a (by decide) s hpc (by simp [Result.obligs, b16a.res, Oblig.all])
  have r1a : RegsPreserved headClob s (b16a.res.toState s) := SymState.regsPreserved rfl s _
  have m1a : ∀ a, (b16a.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have t2 : (b16a.res.toState s).getReg .x2 = 0x2000#64 := (r1a .x2 (by decide)).trans hx2
  have t3 : (b16a.res.toState s).getReg .x3 = 0x1000#64 := (r1a .x3 (by decide)).trans hx3
  have t4 : (b16a.res.toState s).getReg .x4 = 0x1000000#64 := (r1a .x4 (by decide)).trans hx4
  have t8 : (b16a.res.toState s).getReg .x8 = BitVec.ofNat 64 l := (r1a .x8 (by decide)).trans hx8
  have t9 : (b16a.res.toState s).getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact hx9)
  have t14 : (b16a.res.toState s).getReg .x14 = 0#64 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact hx14)
  have t18 : (b16a.res.toState s).getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    rw [← prevTree_shr gd.pos l hl]
    simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval, BinOp.eval, hx8, hx18]
  have t5 : (b16a.res.toState s).getReg .x5 = 0x1000#64 + BitVec.ofNat 64 l <<< 3 := by
    simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval, BinOp.eval, hx3, hx8, k3]
  have tp : (b16a.res.toState s).pc = pcv 9 := rfl
  generalize b16a.res.toState s = s' at *
  have s1b := stp b16b (by decide) s' tp (by
    simp only [Result.obligs, b16b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, t5, aL, aC]
    exact ⟨vv _ (by omega) (by omega), vv _ (by omega) (by omega)⟩)
  have r1b : RegsPreserved headClob s' (b16b.res.toState s') := SymState.regsPreserved rfl s' _
  have m1b : ∀ a, (b16b.res.toState s').getMem a = s'.getMem a := SymState.memEq_of_nil rfl s' _
  have s1 := s1a.trans s1b
  have r1 : RegsPreserved headClob s (b16b.res.toState s') := r1a.trans r1b (fun _ h => h) (fun _ h => h)
  have m1 : ∀ a, (b16b.res.toState s').getMem a = s.getMem a := fun a => (m1b a).trans (m1a a)
  have u2 : (b16b.res.toState s').getReg .x2 = 0x2000#64 := (r1b .x2 (by decide)).trans t2
  have u3 : (b16b.res.toState s').getReg .x3 = 0x1000#64 := (r1b .x3 (by decide)).trans t3
  have u4 : (b16b.res.toState s').getReg .x4 = 0x1000000#64 := (r1b .x4 (by decide)).trans t4
  have u8 : (b16b.res.toState s').getReg .x8 = BitVec.ofNat 64 l := (r1b .x8 (by decide)).trans t8
  have u9 : (b16b.res.toState s').getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t9
  have u14 : (b16b.res.toState s').getReg .x14 = 0#64 := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t14
  have u18 : (b16b.res.toState s').getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t18
  have u19 : (b16b.res.toState s').getReg .x19 = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval, BinOp.eval, t5, aL, m1a, gL]
  have u10a : (b16b.res.toState s').getReg .x10 = ((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 (gd.pos.leafAt l) <<< 12)) ||| (BitVec.ofNat 64 (ctrAt p l) <<< 24)) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval, BinOp.eval, t8, t5, aL, aC, m1a, gL, gC, k8, k12, k24]
  have u10 : (b16b.res.toState s').getReg .x10 = BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (gd.pos.leafAt l % 4096) * 2 ^ 12 + (ctrAt p l % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49) :=
    u10a.trans (hdr_wots0_hi l (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2 (by omega) (by omega) hctr hhi1 hhi2)
  have u11 : (b16b.res.toState s').getReg .x11 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval, t18]
  have p1 : (b16b.res.toState s').pc = VF_PC_hash_merge_m := by simp only [Result.toState_pc, b16b.res, E.eval]
  have ura : (b16b.res.toState s').getReg .x1 = pcv 19 := by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; rfl
  generalize b16b.res.toState s' = u at *
  have uri : RootInput u msg := ⟨(m1 _).trans hri.1, (m1 _).trans hri.2.1, (m1 _).trans hri.2.2.1, (m1 _).trans hri.2.2.2⟩
  obtain ⟨v, sHmm, pHmm, rHmm, mHmm, hw⟩ := head_hmm u p1 u3 ((m1 _).trans (V.hz48 hF)) ((m1 _).trans (V.hz56 hF)) _ _ msg u10 u11 u14 uri
  have v1 : v.getReg .x1 = pcv 19 := (rHmm .x1 (by decide)).trans ura
  have v2 : v.getReg .x2 = 0x2000#64 := (rHmm .x2 (by decide)).trans u2
  have v3 : v.getReg .x3 = 0x1000#64 := (rHmm .x3 (by decide)).trans u3
  have v4 : v.getReg .x4 = 0x1000000#64 := (rHmm .x4 (by decide)).trans u4
  have v8 : v.getReg .x8 = BitVec.ofNat 64 l := (rHmm .x8 (by decide)).trans u8
  have v9 : v.getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) := (rHmm .x9 (by decide)).trans u9
  have v18 : v.getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := (rHmm .x18 (by decide)).trans u18
  have v19 : v.getReg .x19 = BitVec.ofNat 64 (gd.pos.leafAt l) := (rHmm .x19 (by decide)).trans u19
  have hh := hash64Go_specV codeAt_VF_hash_merge_m v pHmm v3 _ hw
  refine (simPre (s1.trans sHmm) hh (Q := _) ?_).conseq (by simp only [b16a.res, b16b.res]; decide) (fun _ _ _ h _ => h)
  rintro t a c ⟨h1, -, -, -, h12, ha0, ha1, ha2, ha3, h3, h4, rfl⟩
  refine ⟨by rw [h1, v1]; decide, fun j hj => ?_,
    ⟨(h3 .x2 (by decide)).trans v2, (h3 .x3 (by decide)).trans v3, (h3 .x4 (by decide)).trans v4,
     (h3 .x8 (by decide)).trans v8, (h3 .x9 (by decide)).trans v9, (h3 .x18 (by decide)).trans v18, (h3 .x19 (by decide)).trans v19⟩,
    h12, (r1.trans rHmm (fun _ h => h) (by decide)).trans h3 (fun _ h => h) (by decide),
    fun a ha => (h4 a (fun r hr => ha r (by simp at hr; simp [vfHashBufRange, hr]))).trans
      ((mHmm a (fun r hr => by have h0 := ha (0x1000, 0x1030) (by simp [vfHashBufRange]); simp at hr; subst hr; simp only at h0 ⊢; omega)).trans (m1 a)),
    costMono (costAdd (costSteps _ _) (show Cost ⟨6, 5 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ 5 1 by simp [Cost]; omega)) (by simp only [b16a.res, b16b.res]; decide) (by decide)⟩
  interval_cases j
  · simpa using ha0
  · exact ha1
  · exact ha2
  · exact ha3

/-! ### The answer -/

/-- Sibling leaf in memory, with no bits to copy. -/
def A0 (t : MachineState) (nd : Node) : Prop := t.getMem (BitVec.ofNat 64 0x1360) = nodeLo0 nd ∧ t.getMem (BitVec.ofNat 64 0x1368) = nodeLo1 nd ∧
  t.getMem (BitVec.ofNat 64 0x1378) = 0#64 ∧ nodeHiBit nd = 0

theorem node_words {V : Nat} (h : V < 2 ^ 128) : nodeLo0 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V % 2 ^ 64) ∧ nodeLo1 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 V) = 0 := by
  have hn : (BitVec.ofNat 129 V).toNat = V := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [nodeLo0, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mod_mod]
  · rw [nodeLo1, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, BitVec.getLsbD, Nat.testBit_lt_two_pow (by rw [hn]; omega)]; rfl

/-- Digits and sibling leaf. -/
def headO (sg : ParsedSig) (l : Nat) (a : BitVec 256) : Option (List Nat × Node) :=
  match decodeHWots l a with
  | none => none
  | some (ds, c) => match auth0Join l (sg.carried l) c with
    | none => none
    | some nd => some (ds, nd)

abbrev hdRng : List (Nat × Nat) := [(0x1000, 0x1030), (0x1040, 0x1060), (0x1260, 0x1310), (0x1360, 0x1370)]

theorem head_ans (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {a : BitVec 256} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 19) (hA : HoutAt s a)
    (hR : LR l tree lf s) (hx12 : s.getReg .x12 = BitVec.ofNat 64 0x1040) :
    ∃ t n cyc, n ≤ 11566 ∧ cyc ≤ 100 + WDp.unrankCycles l ∧ Steps verifyImage s n cyc t ∧ RegsPreserved (.x20 :: callerClob) s t ∧ MemEqOutside hdRng s t ∧
      match headO p l a with
      | none => t.pc = 0xffc#64
      | some (ds, nd) => t.pc = pcv 92 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd ∧
          t.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * htL l) ∧ t.getReg .x20 = BitVec.ofNat 64 (htL l) := by
  have hid : ∀ r ∈ (.x20 :: callerClob), r ∈ (.x20 :: callerClob) := fun _ h => h
  obtain ⟨c1, c2, c3, _, _, c6⟩ := small_consts l hl
  have hNp := nHtx_pos l
  have hrow : ∀ i < 8, s.getMem (BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((vfMetaRow (l % 2)).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 8, accessValid (BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have hN_lo_eq : (vfMetaRow (l % 2)).getD 5 0 = N_HTX l % 2 ^ 64 := by interval_cases l <;> decide
  have hN_hi_eq : (vfMetaRow (l % 2)).getD 6 0 = N_HTX l / 2 ^ 64 := by interval_cases l <;> decide
  have hT_eq : (vfMetaRow (l % 2)).getD 4 0 = htCarryT l := by interval_cases l <;> decide
  -- division (vf_ld3 + 2w meta load + 21w divmod_144_nhtxV -> Q in x7, rk_lo in x30, rk_hi in x29)
  have s1a := stp b65a (by decide) s hpc (by simp [Result.obligs, b65a.res, Oblig.all])
  have r1a : RegsPreserved [.x5, .x29] s (b65a.res.toState s) := SymState.regsPreserved rfl s _
  have m1a : ∀ a, (b65a.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1a : (b65a.res.toState s).pc = VF_PC_vf_ld3 := rfl
  have ra1a : (b65a.res.toState s).getReg .x29 = pcv 21 := rfl
  have x5_1a : (b65a.res.toState s).getReg .x5 = BitVec.ofNat 64 0x1040 := by
    simp only [Result.toState, SymState.toState_getReg, b65a.res, RegFile.get, E.eval, BinOp.eval, hx12, BitVec.add_zero]
  obtain ⟨u0, s1b, p1b, u0_10, u0_11, u0_12, r1b, m1b⟩ :=
    FtsVerP.vf_ld3_spec (b65a.res.toState s) p1a (BitVec.ofNat 64 0x1040) x5_1a (by decide) (by decide) (by decide)
  have p1b' : u0.pc = pcv 21 := p1b.trans (by rw [ra1a]; decide)
  have r1ab : RegsPreserved [.x5, .x10, .x11, .x12, .x29] s u0 := r1a.trans r1b (by decide) (by decide)
  have m1ab : ∀ a, u0.getMem a = s.getMem a := fun a => (m1b a).trans (m1a a)
  have u0_9 : u0.getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) := (r1ab .x9 (by decide)).trans hR.x9
  have s1c := stp b65b (by decide) u0 p1b' (by
    simp only [Result.obligs, b65b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u0_9, and_true]
    exact ⟨hval 6 (by decide), hval 5 (by decide)⟩)
  have r1c : RegsPreserved [.x13, .x14] u0 (b65b.res.toState u0) := SymState.regsPreserved rfl u0 _
  have m1c : ∀ a, (b65b.res.toState u0).getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  have s1 := (s1a.trans s1b).trans s1c
  have r1 : RegsPreserved (.x20 :: callerClob) s (b65b.res.toState u0) := (r1ab.mono (by decide)).trans (r1c.mono (by decide)) hid hid
  have m1 : ∀ a, (b65b.res.toState u0).getMem a = s.getMem a := fun a => (m1c a).trans (m1ab a)
  have u10 : (b65b.res.toState u0).getReg .x10 = a.extractLsb' 0 64 :=
    (r1c .x10 (by decide)).trans (u0_10.trans ((m1a _).trans (by simpa using hA 0 (by decide))))
  have u11 : (b65b.res.toState u0).getReg .x11 = a.extractLsb' 64 64 :=
    (r1c .x11 (by decide)).trans (u0_11.trans ((m1a _).trans (hA 1 (by decide))))
  have u12 : (b65b.res.toState u0).getReg .x12 = a.extractLsb' 128 64 :=
    (r1c .x12 (by decide)).trans (u0_12.trans ((m1a _).trans (hA 2 (by decide))))
  have u13 : (b65b.res.toState u0).getReg .x13 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b65b.res, RegFile.get, E.eval, BinOp.eval, u0_9, m1ab]
    rw [← hN_lo_eq]; exact hrow 5 (by decide)
  have u14 : (b65b.res.toState u0).getReg .x14 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b65b.res, RegFile.get, E.eval, BinOp.eval, u0_9, m1ab]
    rw [← hN_hi_eq]; exact hrow 6 (by decide)
  have p1 : (b65b.res.toState u0).pc = pcv 23 := rfl
  generalize b65b.res.toState u0 = u at *
  obtain ⟨v, k2, y2, hk2, hy2, s2, p2, v7, v30, v29, r2, m2⟩ := divmod144_specV codeAt_VF_divmod_144_nhtx u p1 l _ _ _ u10 u11 u12 u13 u14
  rw [← hWotsX_words] at v7 v30 v29
  have hX : hWotsX a < 2 ^ 144 := (a.extractLsb' 0 144).isLt
  have hQ : hWotsX a / N_HTX l < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have := Nat.mul_le_mul_right (2 ^ 64) c6
    omega)
  have hdec : hWotsX a < K_HIT_144 * htCarryT l * N_HTX l ↔ hWotsX a / N_HTX l < K_HIT_144 * htCarryT l := (Nat.div_lt_iff_lt_mul hNp).symm
  have hrk : hWotsX a % N_HTX l < N_HTX l := Nat.mod_lt _ hNp
  unfold headO decodeHWots
  simp only [hdec]
  generalize hWotsX a / N_HTX l = Q at *
  generalize hWotsX a % N_HTX l = rk at *
  have rv : RegsPreserved (.x20 :: callerClob) s v := r1.trans r2 hid (by decide)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have v9 := (rv .x9 (by decide)).trans hR.x9
  have v4 := (rv .x4 (by decide)).trans hR.x4
  have aKhit : (0x1000000#64 : Word) + 18446744073709550752#64 = 0xfffca0#64 := rfl
  have gT : s.getMem (BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) + 32#64) = BitVec.ofNat 64 (htCarryT l) := by
    rw [← hT_eq]; exact hrow 4 (by decide)
  have gKhit : s.getMem 0xfffca0#64 = BitVec.ofNat 64 K_HIT_144 := V.khit hF
  -- range check on Q in x7 (loads x17 = htCarryT l, x5 = K_HIT_144 * htCarryT l)
  have s3 := stp b72 (by decide) v (by rw [p2]; decide) (by
    simp only [Result.obligs, b72.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, v4, aKhit, and_true]
    exact ⟨by decide, hval 4 (by decide)⟩)
  have hmulKT : BitVec.ofNat 64 K_HIT_144 * BitVec.ofNat 64 (htCarryT l) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) :=
    (BitVec.ofNat_mul _ _).symm
  have p3 : (b72.res.toState v).pc = if Q < K_HIT_144 * htCarryT l then pcv 48 else 0xffc#64 := by
    simp only [Result.toState, SymState.toState_pc, b72.res, E.eval, BinOp.eval, CmpOp.eval, v9, v4, v7, mv, aKhit, gT, gKhit, hmulKT, bv_uge_eq,
      bv_ofNat_toNat_of_lt c1, bv_ofNat_toNat_of_lt hQ]
    simp only [decide_eq_true_eq]
    by_cases h : Q < K_HIT_144 * htCarryT l
    · rw [if_pos h, if_neg (by omega)]; rfl
    · rw [if_neg h, if_pos (by omega)]
  have r3 : RegsPreserved (.x20 :: callerClob) s (b72.res.toState v) := rv.trans (SymState.regsPreserved (clob := .x20 :: callerClob) rfl v _) hid hid
  have m3 : ∀ a, (b72.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have w7  : (b72.res.toState v).getReg .x7  = BitVec.ofNat 64 Q := v7
  have w17 : (b72.res.toState v).getReg .x17 = BitVec.ofNat 64 (htCarryT l) := by
    simp only [Result.toState, SymState.toState_getReg, b72.res, RegFile.get, E.eval, BinOp.eval, v9, mv, gT]
  have w30 : (b72.res.toState v).getReg .x30 = BitVec.ofNat 64 rk := by
    refine (show _ = v.getReg .x30 from rfl).trans (v30.trans ?_)
    apply BitVec.eq_of_toNat_eq; simp
  have w29 : (b72.res.toState v).getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64) := v29
  have s123 := (s1.trans s2).trans s3
  generalize b72.res.toState v = w at *
  by_cases h1 : Q < K_HIT_144 * htCarryT l
  swap
  · rw [if_neg h1] at p3
    simp only [if_neg h1]
    exact ⟨w, _, _, by simp only [b65a.res, b65b.res, b72.res]; omega, by simp only [b65a.res, b65b.res, b72.res]; omega, s123, r3, fun a _ => m3 a, p3⟩
  rw [if_pos h1] at p3
  simp only [if_pos h1]
  -- lowest path node via vf_muladd128
  have hcl : Q % htCarryT l < htCarryT l := Nat.mod_lt _ c3
  have hrem : p.carried l < htAuth0HiRadix l * 2 ^ 105 := by
    rw [ParsedSig.carried, dif_pos hl]
    exact V.enc.2.2.2.1 ⟨l, hl⟩
  have hfit := carried_fit hl hrem hcl
  have hcar := V.sig.carried l hl
  have k4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have aR : 0x1000#64 + BitVec.ofNat 64 l <<< 4 + 160#64 = BitVec.ofNat 64 (0x10a0 + 16 * l) := by interval_cases l <;> rfl
  have aR8 : 0x1000#64 + BitVec.ofNat 64 l <<< 4 + 168#64 = BitVec.ofNat 64 (0x10a8 + 16 * l) := by interval_cases l <;> rfl
  have md : ∀ x, BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := fun x => by apply BitVec.eq_of_toNat_eq; simp
  have gR : w.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = BitVec.ofNat 64 (p.carried l) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), ← hcar.1]; exact congrArg _ (by interval_cases l <;> rfl)
  have gR8 : w.getMem (BitVec.ofNat 64 (0x10a8 + 16 * l)) = BitVec.ofNat 64 (p.carried l / 2 ^ 64) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), ← hcar.2]; exact congrArg _ (by interval_cases l <;> rfl)
  have w3 := (r3 .x3 (by decide)).trans hR.x3
  have w8 := (r3 .x8 (by decide)).trans hR.x8
  have s4a := stp b74 (by decide) w p3 (by
    simp only [Result.obligs, b74.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, w3, w8, k4, aR, aR8, and_true]
    exact ⟨ofNat_valid (by omega) (by omega), ofNat_valid (by omega) (by omega)⟩)
  have r4a : RegsPreserved [.x1, .x10, .x15, .x16, .x28] w (b74.res.toState w) := SymState.regsPreserved rfl w _
  have m4a : ∀ a, (b74.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have q15 : (b74.res.toState w).getReg .x15 = BitVec.ofNat 64 (p.carried l) := by
    simp only [Result.toState, SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, w3, w8, k4, aR, gR]
  have q16 : (b74.res.toState w).getReg .x16 = BitVec.ofNat 64 (p.carried l / 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, w3, w8, k4, aR8, gR8]
  have q17 : (b74.res.toState w).getReg .x17 = BitVec.ofNat 64 (htCarryT l) := (r4a .x17 (by decide)).trans w17
  have q10 : (b74.res.toState w).getReg .x10 = BitVec.ofNat 64 (Q % htCarryT l) := by
    simp only [Result.toState, SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, w7, w17, rv64_remu_ofNat Q _ hQ c3 c2]
  have q1 : (b74.res.toState w).getReg .x1 = pcv 54 := rfl
  have qp : (b74.res.toState w).pc = VF_PC_vf_muladd128 := rfl
  obtain ⟨m, s4b, mp, m15, m16, r4b, m4b⟩ :=
    ShrincsGolfCandidate.S2769.Machine.vfMuladd128_specV codeAt_VF_vf_muladd128 (b74.res.toState w) qp
      (p.carried l) (htCarryT l) (Q % htCarryT l) (by nlinarith) c2 (hcl.trans c2) q15 q16 q17 q10
  have mp' : m.pc = pcv 54 := mp.trans (by rw [q1]; decide)
  have r4ab : RegsPreserved [.x1, .x5, .x10, .x15, .x16, .x28] w m := r4a.trans r4b (by decide) (by decide)
  have r4 : RegsPreserved (.x20 :: callerClob) s m := r3.trans r4ab hid (by decide)
  have m4 : ∀ a, m.getMem a = s.getMem a := fun a => (m4b a).trans ((m4a a).trans (m3 a))
  -- radix check on x16
  obtain ⟨z, s5r, p5r, r5r, m5r⟩ := rad_stub hl hfit mp' m16
  have r4' : RegsPreserved (.x20 :: callerClob) s z := r4.trans r5r hid (by decide)
  have m4' : ∀ a, z.getMem a = s.getMem a := fun a => (m5r a).trans (m4 a)
  have z2  : z.getReg .x2  = 0x2000#64 := (r4' .x2 (by decide)).trans hR.x2
  have z3  : z.getReg .x3  = 0x1000#64 := (r4' .x3 (by decide)).trans hR.x3
  have z9  : z.getReg .x9  = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) := (r4' .x9 (by decide)).trans hR.x9
  have z15 : z.getReg .x15 = BitVec.ofNat 64 (p.carried l * htCarryT l + Q % htCarryT l) := (r5r .x15 (by decide)).trans m15
  have z16 : z.getReg .x16 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) / 2 ^ 64) := (r5r .x16 (by decide)).trans m16
  have z30 : z.getReg .x30 = BitVec.ofNat 64 rk := (r5r .x30 (by decide)).trans ((r4ab .x30 (by decide)).trans w30)
  have z29 : z.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64) := (r5r .x29 (by decide)).trans ((r4ab .x29 (by decide)).trans w29)
  have s1234 := ((s123.trans s4a).trans s4b).trans s5r
  unfold auth0Join
  by_cases h2 : p.carried l * htCarryT l + Q % htCarryT l < LEAF_RADIX l
  swap
  · rw [if_neg h2] at p5r ⊢
    exact ⟨z, _, _, by simp only [b65a.res, b65b.res, b72.res, b74.res]; omega, by simp only [b65a.res, b65b.res, b72.res, b74.res]; omega, s1234, r4', fun a _ => m4' a, p5r⟩
  rw [if_pos h2] at p5r ⊢
  obtain ⟨d0, d1, d2⟩ := node_words hfit
  -- store A0 (0x1360, 0x1368; 0x1378 is permanently 0 from V.hz1378) and fall through into inlined unrank_wotsV at pcv 59
  have e1 : BitVec.ofNat 64 0x1000 + 864#64 = BitVec.ofNat 64 0x1360 := rfl
  have e2 : BitVec.ofNat 64 0x1000 + 872#64 = BitVec.ofNat 64 0x1368 := rfl
  have s5 := stp b91 (by decide) z p5r (by
    simp only [Result.obligs, b91.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z3, e1, e2, and_true]
    exact ⟨by decide, by decide⟩)
  have r5b : RegsPreserved [] z (b91.res.toState z) := SymState.regsPreserved rfl z _
  have r5 : RegsPreserved (.x20 :: callerClob) s (b91.res.toState z) := r4'.trans r5b hid (by decide)
  have m5 : MemEqOutside [(0x1360, 0x1370)] s (b91.res.toState z) := fun a ha => by
    have h := ha (0x1360, 0x1370) (by simp)
    rw [← m4']
    apply memEval_eq_of_ne
    simp only [b91.res, List.forall_mem_cons, Addr.eval, E.eval, z3, e1, e2]
    refine ⟨?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have n5 : A0 (b91.res.toState z) (BitVec.ofNat 129 (p.carried l * htCarryT l + Q % htCarryT l)) := by
    unfold A0
    rw [d0, d1, md, ← z15, ← z16]
    refine ⟨?_, ?_, (m5 0x1378#64 (by decide)).trans (V.hz1378 hF), d2⟩ <;>
      simp [Result.toState, SymState.toState_getMem, b91.res, memEval, Addr.eval, E.eval, z3]
  have p5 : (b91.res.toState z).pc = VF_PC_unrank_wots + WOTS_unrank_wotsV := rfl
  have y2  : (b91.res.toState z).getReg .x2  = 0x2000#64 := (r5b .x2 (by decide)).trans z2
  have y3  : (b91.res.toState z).getReg .x3  = 0x1000#64 := (r5b .x3 (by decide)).trans z3
  have y9  : (b91.res.toState z).getReg .x9  = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) := (r5b .x9 (by decide)).trans z9
  have y30 : (b91.res.toState z).getReg .x30 = BitVec.ofNat 64 rk := (r5b .x30 (by decide)).trans z30
  have y29 : (b91.res.toState z).getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64) := (r5b .x29 (by decide)).trans z29
  have s15 := s1234.trans s5
  generalize b91.res.toState z = y at *
  have hFy : Fr s0 y := hF.step m5 (by simp)
  have mn : (BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2))).toNat = 0xfffc00 + 64 * (l % 2) := bv_ofNat_toNat_of_lt (by omega)
  have hL := (htL_le l hl).1
  obtain ⟨t, k6, y6, hk6, hy6, s6, ⟨p6, r6, m6⟩, D, t13, t20⟩ := unrankWots_spec_costV wotsAt_VF y p5 l rk (BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2))) hl hrk
    (fun i hi => by
      rw [bv_ofNat_add, V.get hFy _ (by unfold Saf; omega), ← bv_ofNat_add]; exact V.ro.meta (by omega) i hi)
    (by rw [mn]; omega) (by rw [mn]; unfold MEMORY_BYTES; omega)
    (fun k hk x hx => by
      have hdA : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split_ifs <;> simp
      have hVle : htV l ≤ 441 := by interval_cases l <;> decide
      rw [V.get hFy _ (by unfold Saf; omega)]; exact V.dp l hl k hk x hx)
    y2 y3 y9 y30 y29
  refine ⟨t, _, _, ?_, ?_, s15.trans s6, r5.trans r6 hid hid, fun a ha => ?_, p6.trans (by decide), Bud.unrankWots_ok hl hrk, D, ?_, t13, t20⟩
  · simp only [b65a.res, b65b.res, b72.res, b74.res, b91.res]; omega
  · simp only [b65a.res, b65b.res, b72.res, b74.res, b91.res]; omega
  · have q1' := ha (0x1260, 0x1310) (by simp)
    rw [m6 a (by intro r hr; simp at hr; subst hr; simp only at q1' ⊢; omega), m5 a fun r hr => ha r (by simp at hr; simp [hr])]
  · have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → t.getMem (BitVec.ofNat 64 n) = y.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
      m6 _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)
    exact ⟨(mq _ (by omega) (by omega)).trans n5.1, (mq _ (by omega) (by omega)).trans n5.2.1, (mq _ (by omega) (by omega)).trans n5.2.2.1, n5.2.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer

end -- HtVerHead

section -- HtVerClimb
section
-- From HtVerPath.lean
/-! # `ht_verify`: slots of the path nodes -/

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

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

theorem leafAt_lt (q : HTPos) (l : Nat) (hl : l < 4) : q.leafAt l < htN l := by
  interval_cases l
  exacts [q.lf0.isLt, q.lf1.isLt, q.lf2.isLt, q.lf3.isLt]

theorem shallow_le (l lf : Nat) (hl : l < 4) (hlf : lf < htN l) : shallow l lf ≤ l % 2 := by
  unfold shallow
  split_ifs with h
  · interval_cases l <;> simp only [htN, htDeep] at h hlf <;> omega
  · omega

/-- Slots of layer `l`: one after another, up to slot 36 for the top sibling of layer 3. -/
theorem lay_slots (q : HTPos) (l : Nat) (hl : l < 4) :
    if l = 3 then laySlot q l + (pathLen l (q.leafAt l) - 2) = 36 else laySlot q l + (pathLen l (q.leafAt l) - 2) < 36 ∧ laySlot q (l + 1) = laySlot q l + (pathLen l (q.leafAt l) - 2) + 1 := by
  have h0 := shallow_le 0 _ (by decide) (leafAt_lt q 0 (by decide))
  have h1 := shallow_le 1 _ (by decide) (leafAt_lt q 1 (by decide))
  have h2 := shallow_le 2 _ (by decide) (leafAt_lt q 2 (by decide))
  have h3 := shallow_le 3 _ (by decide) (leafAt_lt q 3 (by decide))
  have e1 : shallow 1 q.lf1.val = shallow 1 (q.leafAt 1) := rfl
  have e3 : shallow 3 q.lf3.val = shallow 3 (q.leafAt 3) := rfl
  interval_cases l <;> simp only [laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, htHeight, e1, e3] <;> simp <;> omega

private theorem mask_nonnegH (b : Nat) (hb : b ≤ 19) : (BitVec.ofNat 64 (2 ^ b - 1)).slt 0#64 = false := by
  interval_cases b <;> decide

/-- The code reads the node `sib` next to `cur` from address `A`. -/
def Sib (s : MachineState) (A : Nat) (cur sib : Node) : Prop :=
  if A = mnodeA 36 then
    ∃ u, Pk.TopSlotV s u ∧ u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX ∧ sib = topJoin (pkSumIn s) u cur
  else
    (s.getMem (BitVec.ofNat 64 (A + 24))).slt 0#64 = false ∧
    s.getMem (BitVec.ofNat 64 A) ||| (s.getMem (BitVec.ofNat 64 (A + 24)) &&& nodeLo0 cur) = nodeLo0 sib ∧
    s.getMem (BitVec.ofNat 64 (A + 8)) = nodeLo1 sib ∧ nodeHiBit sib = 0

theorem slot_hi {n : Nat} (hn : n < 2) (h : 0#64 = BitVec.ofNat 64 n) : n = 0 := by
  interval_cases n
  · rfl
  · exact absurd h (by decide)

theorem slot_sib (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {j : Nat} (hj : j < 36) (cur : Node) : Sib s (mnodeA j) cur (sibAt gd.pos p j cur) := by
  obtain ⟨h1, h2, h3⟩ := V.slots.join (fun j => (V.enc.2.2.2.2.2.2 j).trans_le (by decide)) hj cur
  have hm := (V.slots j hj).mask
  rw [Sib, if_neg (show mnodeA j ≠ mnodeA 36 by unfold mnodeA; omega)]
  rw [V.get hF _ (by unfold Saf mnodeA; omega), V.get hF _ (by unfold Saf mnodeA; omega), V.get hF _ (by unfold Saf mnodeA; omega)]
  exact ⟨by rw [hm]; exact mask_nonnegH _ (slotBits_le gd.pos j), h1, h2, slot_hi (nodeHiBit_lt2 _) h3⟩

theorem top_sib (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) (cur : Node) :
    Sib s (mnodeA 36) cur (topJoin (pkSumIn s0) authTop cur) := by
  have hp : pkSumIn s = pkSumIn s0 := by
    have hl : s.getMem 32#64 = s0.getMem 32#64 := V.get hF 32 (by unfold Saf; decide)
    have hh : s.getMem 40#64 = s0.getMem 40#64 := V.get hF 40 (by unfold Saf; decide)
    rw [pkSumIn, hl, hh]; rfl
  rw [Sib, if_pos rfl]
  refine ⟨authTop, ?_, V.topOk, by rw [hp]⟩
  exact ⟨(V.get hF _ (by unfold Saf; decide)).trans V.top.lo, (V.get hF _ (by unfold Saf; decide)).trans V.top.hi,
    (V.get hF _ (by unfold Saf; decide)).trans V.top.sent⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
end

/-! # `ht_verify`: the climb to the top of a tree -/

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

shrincs_block b194 := symRun { noAlias := true } (sl 162 4) (pcv 162) 60
shrincs_block b207 := symRun { noAlias := true } (sl 166 1) (pcv 166) 60
shrincs_block b174 := symRun { noAlias := true } (sl 169 1) (pcv 169) 60
shrincs_block b170 := symRun { noAlias := true } (sl 170 1) (pcv 170) 60

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

/-- The loop runs while the height is below this. -/
def climbN (l : Nat) : Nat := if l = 3 then 9 else htHeight l - 1
theorem climbN_le : ∀ l < 4, climbN l ≤ 9 := by decide

/-- Where the loop is at height `k` (`pcv 169` for another climb turn, `pcv 167` at top of tree). -/
def atPc (l k : Nat) : Word := if k < climbN l then pcv 169 else pcv 167

/-- Node `cur` of height `k` in layer `l`; its sibling is in slot `P` (cursor in `x27`); `x22` holds `climbN l`. -/
structure Nd (l tree lf P k idx : Nat) (cur : Node) (s : MachineState) : Prop where
  lr : LR l tree lf s
  x20 : s.getReg .x20 = nodeLo0 cur
  x21 : s.getReg .x21 = nodeLo1 cur
  hb : nodeHiBit cur = 0
  x22 : s.getReg .x22 = BitVec.ofNat 64 (climbN l)
  x27 : s.getReg .x27 = BitVec.ofNat 64 (mnodeA P)
  x25 : s.getReg .x25 = BitVec.ofNat 64 idx
  x26 : s.getReg .x26 = BitVec.ofNat 64 k

abbrev chChildClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x15, .x16, .x17, .x29]

/-- Left and right child written into `RootInput` + `x14 = 0` (entered directly at `VF_PC_vf_sib_ord`). -/
theorem childrenAt {u : MachineState} {A l tree lf P k idx : Nat} {cur sib : Node} (H : Nd l tree lf P k idx cur u)
    (hpc : u.pc = VF_PC_vf_sib_ord) (hi : idx < 2 ^ 64) (hx5 : u.getReg .x5 = BitVec.ofNat 64 A)
    (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib u A cur sib) :
    ∃ t n cyc, n ≤ (if A = mnodeA 36 then 50 else 18) ∧ cyc ≤ (if A = mnodeA 36 then 74 else 18) ∧
      Steps verifyImage u n cyc t ∧ t.pc = u.getReg .x29 &&& ~~~1#64 ∧
      RootInput t (order idx cur sib) ∧ t.getReg .x14 = 0#64 ∧
      nodeHiBit (order idx cur sib).1 = 0 ∧ nodeHiBit (order idx cur sib).2 = 0 ∧
      RegsPreserved chChildClob u t ∧ MemEqOutside vfHashBufRange u t := by
  by_cases htop : A = mnodeA 36
  · subst htop
    rw [Sib, if_pos rfl] at hs
    obtain ⟨ut, hts, htok, rfl⟩ := hs
    obtain ⟨t, n2, c2, hn2, hc2, s2, p2, tri, t14, r2, m2⟩ := Pk.vf_sib_ht_top_spec u hpc H.lr.x3 idx hi cur ut hx5 H.x25 H.x20 H.x21 H.hb hts htok
    have htop0 : nodeHiBit (topJoin (pkSumIn u) ut cur) = 0 := merkle_hiBit_zero (topJoinR5_toNat htok).2
    have hord : nodeHiBit (order idx cur (topJoin (pkSumIn u) ut cur)).1 = 0 ∧ nodeHiBit (order idx cur (topJoin (pkSumIn u) ut cur)).2 = 0 := by
      unfold order; split_ifs <;> first | exact ⟨H.hb, htop0⟩ | exact ⟨htop0, H.hb⟩
    exact ⟨t, n2, c2, by simp; omega, by simp; omega, s2, p2, tri, t14, hord.1, hord.2, r2.mono (by decide), m2⟩
  · rw [Sib, if_neg htop] at hs
    obtain ⟨hpos, g0, g8, gh⟩ := hs
    have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := bv_ofNat_add _ _
    have e24 : BitVec.ofNat 64 A + 24#64 = BitVec.ofNat 64 (A + 24) := bv_ofNat_add _ _
    have v0 := ofNat_valid (a := A) h8 (by omega)
    have v8 := ofNat_valid (a := A + 8) (by omega) (by omega)
    have v24 := ofNat_valid (a := A + 24) (by omega) (by omega)
    obtain ⟨t, s2, p2, tri, t14, r2, m2⟩ := FtsVerP.vf_sib_ht_spec u hpc H.lr.x3 idx hi (BitVec.ofNat 64 A) cur sib hx5 H.x25 H.x20 H.x21
      v0 (e8.symm ▸ v8) (e24.symm ▸ v24) (by rw [e24]; exact hpos) (by rw [e24]; exact g0) (by rw [e8]; exact g8)
    have hord : nodeHiBit (order idx cur sib).1 = 0 ∧ nodeHiBit (order idx cur sib).2 = 0 := by
      unfold order; split_ifs <;> first | exact ⟨H.hb, gh⟩ | exact ⟨gh, H.hb⟩
    exact ⟨t, 18, 18, by rw [if_neg htop], by rw [if_neg htop], s2, p2, tri, t14, hord.1, hord.2, r2.mono (by decide), m2⟩

private theorem hdr_node_base (l : Nat) (hl : l < 4) :
    (BitVec.ofNat 64 l <<< 12) ||| 512#64 = packHdr0 0 KIND_H_HT l 0 0 0 0 := by
  interval_cases l <;> decide

/-- Registers that one step of the climb changes (preserves `x22` and `x23`). -/
abbrev bodyClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x21, .x25, .x26, .x27, .x28, .x29]

/-- Hash and advance one path step from `pcv 162`, with ordered children already in `RootInput` + `x14 = 0`. -/
theorem body_hash {l k idx tree lf P : Nat} {cur o1 o2 : Node} {u : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024)
    (hz48 : u.getMem 0x1030#64 = 0#64) (hz56 : u.getMem 0x1038#64 = 0#64)
    (H : Nd l tree lf P k idx cur u) (hpc : u.pc = pcv 162)
    (hri : RootInput u (o1, o2)) (h14 : u.getReg .x14 = 0#64) (ho1 : nodeHiBit o1 = 0) (ho2 : nodeHiBit o2 = 0) :
    SimRun verifyImage u (hQuery (wireHN l tree (idx / 2) k 0 o1 o2)) 45 (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd l tree lf P (k + 1) (idx / 2) (merkleNodeOf ans) t ∧ HoutAt t ans ∧ RootInput t (o1, o2) ∧
      RegsPreserved bodyClob u t ∧ MemEqOutside vfHashBufRange u t ∧ Cost c 45 1) := by
  have h9 := climbN_le l hl
  have hid : ∀ r ∈ bodyClob, r ∈ bodyClob := fun _ h => h
  have s2 := stp b194 (by decide) u hpc (by simp [Result.obligs, b194.res, Oblig.all])
  have r2 : RegsPreserved [.x10, .x11, .x29] u (b194.res.toState u) := SymState.regsPreserved rfl u _
  have m2 : ∀ a, (b194.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have e10 : (b194.res.toState u).getReg .x10 = packHdr0 0 KIND_H_HT l 0 0 0 0 := by
    rw [← hdr_node_base l hl]
    simp only [Result.toState, SymState.toState_getReg, b194.res, RegFile.get, E.eval, BinOp.eval, H.lr.x8]
    rfl
  have e11 : (b194.res.toState u).getReg .x11 = BitVec.ofNat 64 tree := by
    simp only [Result.toState, SymState.toState_getReg, b194.res, RegFile.get, E.eval, BinOp.eval, H.lr.x18, BitVec.add_zero]
  have p2 : (b194.res.toState u).pc = VF_PC_vf_merkle_step := rfl
  have e29 : (b194.res.toState u).getReg .x29 = pcv 166 := rfl
  have e22 : (b194.res.toState u).getReg .x22 = BitVec.ofNat 64 (climbN l) := (r2 .x22 (by decide)).trans H.x22
  have e25 : (b194.res.toState u).getReg .x25 = BitVec.ofNat 64 idx := (r2 .x25 (by decide)).trans H.x25
  have e26 : (b194.res.toState u).getReg .x26 = BitVec.ofNat 64 k := (r2 .x26 (by decide)).trans H.x26
  have e27 : (b194.res.toState u).getReg .x27 = BitVec.ofNat 64 (mnodeA P) := (r2 .x27 (by decide)).trans H.x27
  have e14 : (b194.res.toState u).getReg .x14 = BitVec.ofNat 64 (hiMaskOf [o1, o2]) <<< 40 := by
    rw [hiMaskOf_pair, ho1, ho2]; exact (r2 .x14 (by decide)).trans h14
  have eri : RootInput (b194.res.toState u) (o1, o2) := ⟨(m2 _).trans hri.1, (m2 _).trans hri.2.1, (m2 _).trans hri.2.2.1, (m2 _).trans hri.2.2.2⟩
  generalize b194.res.toState u = v at *
  have hm := ShrincsGolfCandidate.S2769.Machine.vfMerkleStep0_specV v p2 ((r2 .x3 (by decide)).trans H.lr.x3)
    ((m2 _).trans hz48) ((m2 _).trans hz56) KIND_H_HT l tree idx k o1 o2 (by omega) (by omega)
    e10 e11 e25 e26 eri e14
  refine (SimRun.then_exists_steps (k := 1) (simPre s2 hm (Q := fun w ans c =>
      w.pc = pcv 166 ∧ Nd l tree lf P (k + 1) (idx / 2) (merkleNodeOf ans) w ∧ HoutAt w ans ∧ RootInput w (o1, o2) ∧
      RegsPreserved bodyClob u w ∧ MemEqOutside vfHashBufRange u w ∧ Cost c 40 1) ?_) (Q := _) ?_).conseq
    (by simp only [b194.res]; decide) (fun _ _ _ h _ => h)
  · rintro w ans c ⟨wpc, -, -, -, w20, w21, w25, w26, wri, w0, w8, w16, w24, wr, wm, rfl⟩
    have rwU : RegsPreserved bodyClob u w := (r2.mono (by decide)).trans wr hid (by decide)
    refine ⟨by rw [wpc, e29]; decide,
      ⟨H.lr.keep rwU (by decide), w20, w21, merkle_hiBit_zero (inMerkle_merkleNodeOf ans),
       (wr .x22 (by decide)).trans e22, (wr .x27 (by decide)).trans e27, w25, w26⟩,
      fun i hi4 => by interval_cases i <;> simpa using ‹_›,
      wri, rwU, fun a ha => (wm a ha).trans (m2 a),
      costMono (costAdd (costSteps _ _) (show Cost ⟨33, 35 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ 35 1 by simp [Cost]; omega))
        (by simp only [b194.res]; decide) (by decide)⟩
  · rintro w ans c ⟨wpc, wNd, wh, wri, wr, wm, wc⟩ _
    have s5 := stp b207 (by decide) w wpc (by simp [Result.obligs, b207.res, Oblig.all])
    have m5 : ∀ a, (b207.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have r5 : RegsPreserved [] w (b207.res.toState w) := SymState.regsPreserved rfl w _
    have rA : RegsPreserved bodyClob u (b207.res.toState w) := wr.trans r5 hid (by decide)
    refine ⟨_, _, _, by decide, s5, ?_,
      ⟨H.lr.keep rA (by decide), (r5 .x20 (by decide)).trans wNd.x20, (r5 .x21 (by decide)).trans wNd.x21, wNd.hb,
       (r5 .x22 (by decide)).trans wNd.x22, (r5 .x27 (by decide)).trans wNd.x27,
       (r5 .x25 (by decide)).trans wNd.x25, (r5 .x26 (by decide)).trans wNd.x26⟩,
      fun i hi4 => (m5 _).trans (wh i hi4),
      by simpa only [RootInput, m5] using wri,
      rA, fun a ha => (m5 a).trans (wm a ha),
      costMono (costAdd wc (costSteps _ _)) (by decide) (by decide)⟩
    simp only [Result.toState, SymState.toState_pc, b207.res, E.eval, BinOp.eval, CmpOp.eval, wNd.x26, wNd.x22]
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [decide_eq_true_eq]; rfl

/-- One turn of the loop: `jal x29, vf_sib_step` at `pcv 169` -> `vf_sib_ord` -> `bltu` at `pcv 170` -> `body_hash` at `pcv 162`. -/
theorem turn_spec {l k idx tree lf P : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024) (hP : P ≤ 36)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (H : Nd l tree lf P k idx cur s) (hpc : s.pc = atPc l k) (hs : Sib s (mnodeA P) cur sib) :
    SimRun verifyImage s (hQuery (wireHN l tree (idx / 2) k 0 (order idx cur sib).1 (order idx cur sib).2)) (if P = 36 then 100 else 70) (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd l tree lf (P + 1) (k + 1) (idx / 2) (merkleNodeOf ans) t ∧ HoutAt t ans ∧ RootInput t (order idx cur sib) ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside vfHashBufRange s t ∧ Cost c (if P = 36 then 124 else 70) 1) := by
  have hid : ∀ r ∈ bodyClob, r ∈ bodyClob := fun _ h => h
  have h9 := climbN_le l hl
  rw [atPc, if_pos hk] at hpc
  have s1a := stp b174 (by decide) s hpc (by simp [Result.obligs, b174.res, Oblig.all])
  have r1a : RegsPreserved [.x29] s (b174.res.toState s) := SymState.regsPreserved rfl s _
  have m1a : ∀ a, (b174.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1a : (b174.res.toState s).pc = VF_PC_vf_sib_step := rfl
  have ra1a : (b174.res.toState s).getReg .x29 = pcv 170 := rfl
  obtain ⟨u, s1b, up, u5, u27, r1b, m1b⟩ := FtsVerP.vf_sib_step_spec (b174.res.toState s) p1a (BitVec.ofNat 64 (mnodeA P)) ((r1a .x27 (by decide)).trans H.x27)
  have r1 : RegsPreserved [.x5, .x27, .x29] s u := r1a.trans r1b (by decide) (by decide)
  have m1 : ∀ a, u.getMem a = s.getMem a := fun a => (m1b a).trans (m1a a)
  have u27' : u.getReg .x27 = BitVec.ofNat 64 (mnodeA (P + 1)) := u27.trans ((bv_ofNat_add _ 32).trans (congrArg _ (by unfold mnodeA; omega)))
  have u29 : u.getReg .x29 = pcv 170 := (r1b .x29 (by decide)).trans ra1a
  have H' : Nd l tree lf (P + 1) k idx cur u := ⟨H.lr.keep r1 (by decide), (r1 _ (by decide)).trans H.x20, (r1 _ (by decide)).trans H.x21, H.hb,
    (r1 _ (by decide)).trans H.x22, u27', (r1 _ (by decide)).trans H.x25, (r1 _ (by decide)).trans H.x26⟩
  have hsu : Sib u (mnodeA P) cur sib := by
    unfold Sib at hs ⊢
    split_ifs at hs ⊢
    · obtain ⟨ut, ht, hok, heq⟩ := hs
      exact ⟨ut, ⟨(m1 _).trans ht.lo, (m1 _).trans ht.hi, (m1 _).trans ht.mask⟩, hok, by simpa [pkSumIn, m1] using heq⟩
    · simpa [m1] using hs
  obtain ⟨v0, nv, cycv, hnv, hcycv, s2, vp0, v0ri, v014, ho1, ho2, r2, m2⟩ := childrenAt H' up (by omega) u5 (by unfold mnodeA; omega) (by unfold mnodeA; omega) hsu
  have vp0' : v0.pc = pcv 170 := vp0.trans (by rw [u29]; decide)
  have s2b := stp b170 (by decide) v0 vp0' (by simp [Result.obligs, b170.res, Oblig.all])
  set v := b170.res.toState v0 with hv
  have r2b : RegsPreserved [] v0 v := SymState.regsPreserved rfl v0 _
  have m2b : ∀ a, v.getMem a = v0.getMem a := SymState.memEq_of_nil rfl v0 _
  have vp' : v.pc = pcv 162 := by
    simp only [hv, Result.toState, SymState.toState_pc, b170.res, E.eval, BinOp.eval, CmpOp.eval,
      (r2 .x26 (by decide)).trans H'.x26, (r2 .x22 (by decide)).trans H'.x22]
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true hk]; rfl
  have r2all' : RegsPreserved chChildClob u v := r2.trans r2b (fun _ h => h) (by decide)
  have r2all : RegsPreserved bodyClob u v := r2all'.mono (by decide)
  have m2all : MemEqOutside vfHashBufRange u v := fun a ha => (m2b a).trans (m2 a ha)
  have H'' : Nd l tree lf (P + 1) k idx cur v := ⟨H'.lr.keep r2all' (by decide), (r2all' _ (by decide)).trans H'.x20, (r2all' _ (by decide)).trans H'.x21, H'.hb,
    (r2all' _ (by decide)).trans H'.x22, (r2all' _ (by decide)).trans H'.x27, (r2all' _ (by decide)).trans H'.x25, (r2all' _ (by decide)).trans H'.x26⟩
  have vri : RootInput v (order idx cur sib) := ⟨(m2b _).trans v0ri.1, (m2b _).trans v0ri.2.1, (m2b _).trans v0ri.2.2.1, (m2b _).trans v0ri.2.2.2⟩
  have v14 : v.getReg .x14 = 0#64 := (r2b .x14 (by decide)).trans v014
  have heq36 : (mnodeA P = mnodeA 36) ↔ (P = 36) := by unfold mnodeA; omega
  refine (simPre (((s1a.trans s1b).trans s2).trans s2b) (body_hash hl hk hi
      ((m2all _ (by simp [vfHashBufRange])).trans ((m1 _).trans hz48))
      ((m2all _ (by simp [vfHashBufRange])).trans ((m1 _).trans hz56)) H'' vp' vri v14 ho1 ho2) (Q := _) ?_).conseq
    (by by_cases h : P = 36 <;> simp [b174.res, b170.res, h, heq36] at hnv ⊢ <;> omega) (fun _ _ _ h _ => h)
  rintro t ans c ⟨q1, q2, q3, qri, q4, q5, q6⟩
  exact ⟨q1, q2, q3, qri, ((r1.mono (by decide)).trans r2all hid hid).trans q4 hid hid,
    fun a ha => (q5 a ha).trans ((m2all a ha).trans (m1 a)),
    costMono (costAdd (costSteps _ _) q6) (by by_cases h : P = 36 <;> simp [b174.res, b170.res, h, heq36] at hcycv ⊢ <;> omega) (by decide)⟩

/-- The loop from height `k` up to the two nodes below the root, `n` turns. -/
theorem climb_loop (V : Env s0 gd p authTop) {l tree lf b sh : Nat} (hl : l < 4) (hb : b + (htHeight l - 1 - (sh + 1)) ≤ 36) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState),
    sh + 1 ≤ k → k + n = htHeight l - 1 → idx < 1024 → Fr s0 s → Nd l tree lf (b + (k - sh - 1)) k idx cur s → s.pc = atPc l k →
    SimRun verifyImage s (climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt gd.pos p (b + (k - sh - 1))) n k idx cur) (70 * n) (fun t r c =>
      t.pc = atPc l (htHeight l - 1) ∧ Nd l tree lf (b + (htHeight l - 1 - sh - 1)) (htHeight l - 1) (idx / 2 ^ n) r t ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside vfHashBufRange s t ∧ Cost c (70 * n) n) := by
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
    have hlt36 : b + (k - sh - 1) < 36 := by omega
    rw [climbM]
    have ht0 := turn_spec hl (by omega) hi (by omega) (V.hz48 hF) (V.hz56 hF) H hpc (slot_sib V hF hlt36 cur)
    rw [if_neg (by omega), if_neg (by omega)] at ht0
    refine (SimRun.bind_flat ht0 (m₂ := 70 * n) (fun t ans c ht _ => ?_)).conseq (by omega)
      (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, -, -, q4, q5, q6⟩ := ht
    rw [show b + (k - sh - 1) + 1 = b + (k + 1 - sh - 1) by omega] at q2
    refine (ih (k + 1) (idx / 2) (merkleNodeOf ans) t (by omega) (by omega) (by omega) (hF.step q5 (by simp [vfHashBufRange])) q2 q1).conseq le_rfl ?_
    rintro u r c' ⟨w1, w2, w3, w4, w5⟩ _
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at w2
    exact ⟨w1, w2, q4.trans w3 (fun _ h => h) (fun _ h => h), q5.trans w4, costMono (costAdd q6 w5) (by omega) (by omega)⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer

end -- HtVerClimb

section -- HtVerLeaf
/-! # `ht_verify`: from the digits to the leaf node

`fold_ok` rejects a word before any chain. The leaf hash has 1 block: the 3 absorbing ends, with the header written over the end before them. -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b99   := symRun { noAlias := true } (sl 108 8) (pcv 108) 60
shrincs_block b139a := symRun { noAlias := true } (sl 139 7) (pcv 139) 60
shrincs_block b139b := symRun { noAlias := true } (sl 146 6) (pcv 146) 60
shrincs_block b122  := symRun { noAlias := true } (sl 152 1) (pcv 152) 60

private theorem packHdr0_wotsLeaf_non (l lf nc hiMask : Nat) (hl : l < 16) (hlf : lf < 4096) (hnc : nc < 128) (hhi : hiMask < 2 ^ 24) :
    ((((BitVec.ofNat 64 l <<< 12 ||| BitVec.ofNat 64 lf <<< 16) ||| 256#64) ||| BitVec.ofNat 64 hiMask <<< 40) ||| BitVec.ofNat 64 nc <<< 33) =
      packHdr0 0 KIND_WOTS_LEAF l lf 0 nc hiMask := by
  have h1 : BitVec.ofNat 64 256 ||| (BitVec.ofNat 64 l <<< 12) = BitVec.ofNat 64 (256 + l * 2 ^ 12) :=
    bv_or_shift_eq_add (by decide) (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (256 + l * 2 ^ 12) ||| (BitVec.ofNat 64 lf <<< 16) = BitVec.ofNat 64 (256 + l * 2 ^ 12 + lf * 2 ^ 16) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h3a : 256 + l * 2 ^ 12 + lf * 2 ^ 16 < 2 ^ 33 :=
    lt_trans (by omega : 256 + l * 2 ^ 12 + lf * 2 ^ 16 < 2 ^ 28) (Nat.pow_lt_pow_right (by decide) (by decide))
  have h3b : nc * 2 ^ 33 < 2 ^ 64 := by
    have : (2 : Nat) ^ 64 = 2 ^ 31 * 2 ^ 33 := by rw [← pow_add]
    rw [this]; exact Nat.mul_lt_mul_of_pos_right (lt_trans hnc (by decide)) (Nat.pow_pos (by decide))
  have h3 : BitVec.ofNat 64 (256 + l * 2 ^ 12 + lf * 2 ^ 16) ||| (BitVec.ofNat 64 nc <<< 33) =
      BitVec.ofNat 64 (256 + l * 2 ^ 12 + lf * 2 ^ 16 + nc * 2 ^ 33) :=
    bv_or_shift_eq_add h3a (by decide) h3b
  have h4a : 256 + l * 2 ^ 12 + lf * 2 ^ 16 + nc * 2 ^ 33 < 2 ^ 40 := by
    have h40 : (2 : Nat) ^ 40 = 2 ^ 7 * 2 ^ 33 := by rw [← pow_add]
    have hnc_le : (nc + 1) * 2 ^ 33 ≤ 2 ^ 40 := by rw [h40]; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hnc_le
    exact lt_of_lt_of_le (Nat.add_lt_add_right h3a _) (by rw [Nat.add_comm]; exact hnc_le)
  have h4b : hiMask * 2 ^ 40 < 2 ^ 64 := by
    have : (2 : Nat) ^ 64 = 2 ^ 24 * 2 ^ 40 := by rw [← pow_add]
    rw [this]; exact Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
  have h4 := bv_or_shift_eq_add h4a (by decide) h4b
  rw [BitVec.or_assoc _ (BitVec.ofNat 64 hiMask <<< 40) (BitVec.ofNat 64 nc <<< 33),
    BitVec.or_comm (BitVec.ofNat 64 hiMask <<< 40) (BitVec.ofNat 64 nc <<< 33),
    ← BitVec.or_assoc,
    BitVec.or_comm (BitVec.ofNat 64 l <<< 12 ||| BitVec.ofNat 64 lf <<< 16) 256#64,
    ← BitVec.or_assoc, show (256#64 : BitVec 64) = BitVec.ofNat 64 256 from rfl,
    h1, h2, h3, h4]
  unfold packHdr0
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hnc, Nat.mod_eq_of_lt hhi]
  simp only [KIND_WOTS_LEAF, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  rfl

abbrev lfClob : List Reg := .x20 :: .x21 :: .x22 :: .x26 :: chClob

/-- `fold_ok`, then the place of end 19 and the start of the loop (`x20 = htL l` and `x23 = slotA (1 + htChainOff l)` already set). -/
theorem chains_init (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hF : Fr s0 s) (hR : LR l tree lf s)
    (hD : WDigs s ds (htL l)) (hds : ∀ c < htL l, ds.getD c 0 < htW l)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * htL l)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (htL l))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l))) (hpc : s.pc = pcv 92) :
    ∃ t k, k ≤ 53 ∧ Steps verifyImage s k k t ∧ RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧
      if FoldOK l ds then t.pc = pcv 116 ∧ ChI s0 l tree lf ds 0 [] t else t.pc = 0xffc#64 := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, _, hW, hW1, hO, _, _⟩ := htL_le l hl
  have hrow : ∀ {v : MachineState}, Fr s0 v → ∀ i < 8, v.getMem (BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((vfMetaRow (l % 2)).getD i 0) := fun hv i hi => by
    rw [bv_ofNat_add]; exact V.row hv hl i hi
  have hval : ∀ i < 8, accessValid (BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have hWm1_eq : (vfMetaRow (l % 2)).getD 2 0 = htW l - 1 := by interval_cases l <;> decide
  have p1 : s.pc = VF_PC_fold_ok := hpc
  obtain ⟨v, k, hk, s2, up, ur, um⟩ := X.ok s l ds p1 hl h20 h13 hD (fun c hc => by have := hds c hc; omega)
  have p3 : v.pc = if FoldOK l ds then pcv 108 else 0xffc#64 := by
    rw [up]; by_cases h : FoldOK l ds
    · rw [if_pos h, if_pos h]; decide
    · rw [if_neg h, if_neg h]; decide
  have rv : RegsPreserved lfClob s v := ur.mono (by decide)
  by_cases hok : FoldOK l ds
  swap
  · rw [if_neg hok] at p3
    exact ⟨v, k, by omega, s2, rv, fun a _ => um a, by rw [if_neg hok]; exact p3⟩
  rw [if_pos hok] at p3
  have hFv : Fr s0 v := hF.step (rs := chRng) (fun a _ => um a) (by simp)
  have v9 := (rv .x9 (by decide)).trans hR.x9
  have v3 := (rv .x3 (by decide)).trans hR.x3
  have v20 : v.getReg .x20 = BitVec.ofNat 64 (htL l) := (ur .x20 (by decide)).trans h20
  have v23 : v.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := (ur .x23 (by decide)).trans h23
  have ne : ∀ d n, d < 64 → n < 0x10000 → BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) + BitVec.ofNat 64 d ≠ BitVec.ofNat 64 n := fun d n h1 h2 => by
    rw [bv_ofNat_add]; exact ofNat_ne (by omega) (by omega) (by omega)
  have s4 := stp b99 (by decide) v p3 (by
    simp only [Result.obligs, b99.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v3, v9, and_true]
    exact ⟨ne 16 _ (by decide) (by decide), ne 16 _ (by decide) (by decide), hval 2 (by decide), by decide, by decide⟩)
  have m4 : ∀ a, (b99.res.toState v).getMem a = if a = 0x1748#64 then 0#64 else if a = 0x1740#64 then 0#64 else v.getMem a := fun a => by
    simp only [Result.toState, SymState.toState_getMem, b99.res, memEval, Addr.eval, E.eval, BinOp.eval, v3]; rfl
  have r4 : RegsPreserved [.x5, .x21, .x22, .x24, .x25] v (b99.res.toState v) := SymState.regsPreserved rfl v _
  have rt : RegsPreserved lfClob s (b99.res.toState v) := rv.trans r4 hid (by decide)
  have mt : MemEqOutside chRng s (b99.res.toState v) := fun a ha => by
    have h := ha (0x1600, 0x1780) (by simp)
    rw [m4, if_neg (by rintro rfl; revert h; decide), if_neg (by rintro rfl; revert h; decide), um]
  refine ⟨_, k + b99.res.steps, by simp only [b99.res]; omega, s2.trans s4, rt, mt, ?_⟩
  rw [if_pos hok]
  refine ⟨rfl, ⟨hF.step mt (by simp), hR.keep rt (by decide), fun i hi => ?_, ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => ⟨?_, ?_⟩⟩,
    fun h => absurd h (Nat.not_lt_zero _), (r4 .x20 (by decide)).trans v20, ?_, ?_, (r4 .x23 (by decide)).trans v23, rfl, rfl, fun h => absurd h (Nat.not_lt_zero _)⟩⟩
  · have := hD i hi
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add] at this ⊢
    rw [mt _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> omega), this]
  · rw [m4, if_neg (by decide), if_pos rfl]
  · rw [m4, if_pos rfl]
  · have h2 := hrow hFv 2 (by decide)
    rw [hWm1_eq] at h2
    refine Eq.trans ?_ h2
    simp only [Result.toState, SymState.toState_getReg, b99.res, RegFile.get, E.eval, BinOp.eval, v9]
  · have v8 := (rv .x8 (by decide)).trans hR.x8
    have v19 := (rv .x19 (by decide)).trans hR.x19
    simp only [Result.toState, SymState.toState_getReg, b99.res, RegFile.get, E.eval, BinOp.eval, v8, v19]; rfl

/-! ### Leaf hash -/

/-- Leaf hash: entered directly at `VF_PC_fold_buf = pcv 136`, ends at `pcv 153` with `leafNodeOf l a` in `x20`/`x21`, `htDeep l` in `x24`, and `x23` preserved. -/
theorem leaf_hash (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf : Nat} {ds : List Nat} {es ts : List Node} (hl : l < 4) (hlf : lf < 1024) (hes : es.length = foldA l) (hts : ts.length = 3)
    (hI : ChI s0 l tree lf ds (htL l) (es ++ ts) s) (hpc : s.pc = pcv 136) (hF : Fr s0 s) :
    SimRun verifyImage s (hQuery (wireFoldLeaf l tree lf (p.non l) ts)) 42
      (fun t a c => t.pc = pcv 153 ∧ t.getReg .x20 = nodeLo0 (leafNodeOf l a) ∧ t.getReg .x21 = nodeLo1 (leafNodeOf l a) ∧
        t.getReg .x23 = s.getReg .x23 ∧ t.getReg .x24 = BitVec.ofNat 64 (htDeep l) ∧ InMerkle (leafNodeOf l a) ∧
        RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c 42 1) := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hA, hA'⟩ := foldA_eq l hl
  have hm := hiMaskOf_lt_pow ts
  rw [hts] at hm
  have hnc : p.non l < 128 := by
    unfold ParsedSig.non; rw [dif_pos (by omega)]
    exact (V.enc.2.1 ⟨l, by omega⟩).trans ((by decide : ∀ t < 4, mNonce t < 128) l (by omega))
  obtain ⟨A, eA⟩ : ∃ A, A = 0x15d0 + 16 * htL l := ⟨_, rfl⟩
  have rA : 0x1720 ≤ A ∧ A ≤ 0x1730 ∧ A % 16 = 0 ∧ A + 16 = 0x1610 + 16 * foldA l := by omega
  obtain ⟨u, s2, v10, v24, vp, vr, vm⟩ := X.buf s (htL l) (hpc.trans (by decide)) (by omega) (by omega) hI.x20 (hI.x6 (by omega))
  rw [show VF_PC_fold_buf + BitVec.ofNat 64 (4 * 3) = pcv 139 by decide] at vp
  rw [← eA] at v10
  have v24 : u.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ts) := by
    rw [v24, hI.x24]
    apply BitVec.eq_of_toNat_eq
    have h1 := hiMaskOf_lt_pow (es ++ ts)
    have h2 := hiMaskOf_lt_pow es
    rw [List.length_append] at h1
    have h3 : hiMaskOf (es ++ ts) < 2 ^ 64 := h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h3, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, hiMaskOf_append, show htL l - 3 = es.length by omega,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, Nat.zero_add]
  have ru : RegsPreserved lfClob s u := vr.mono (by decide)
  have u23 : u.getReg .x23 = s.getReg .x23 := vr .x23 (by decide)
  have mu : ∀ a, u.getMem a = s.getMem a := vm
  have hR := hI.lr.keep ru (by decide)
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := bv_ofNat_add _ _
  have o0 := ofNat_valid (a := A) (by omega) (by omega)
  have o8 := ofNat_valid (a := A + 8) (by omega) (by omega)
  have k3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have k33 : (33#64 : Word).toNat % 64 = 33 := rfl
  have k40 : (40#64 : Word).toNat % 64 = 40 := rfl
  have aD : 0x1000000#64 + BitVec.ofNat 64 l <<< 3 + 18446744073709550720#64 = BitVec.ofNat 64 (0xfffc80 + 8 * l) := by interval_cases l <;> rfl
  have vD := ofNat_valid (a := 0xfffc80 + 8 * l) (by omega) (by omega)
  have gD : u.getMem (BitVec.ofNat 64 (0xfffc80 + 8 * l)) = BitVec.ofNat 64 (htDeep l) := by
    rw [mu]; exact V.deep hF hl
  have aN : 0x2000#64 + BitVec.ofNat 64 l <<< 3 + 18446744073709550112#64 = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> rfl
  have vN := ofNat_valid (a := 0x1a20 + 8 * l) (by omega) (by omega)
  have gN : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = BitVec.ofNat 64 (p.non l) := by
    rw [mu, V.get hF _ (by unfold Saf; omega), ← V.sig.nonce l (by omega)]
    exact congrArg _ (by interval_cases l <;> rfl)
  have s3a := stp b139a (by decide) u vp (by
    simp only [Result.obligs, b139a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hR.x4, hR.x8, k3, aD, vD, and_self])
  have r3a : RegsPreserved [.x5, .x6, .x7, .x24] u (b139a.res.toState u) := SymState.regsPreserved rfl u _
  have m3a : ∀ a, (b139a.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have u22 : u.getReg .x22 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (vr .x22 (by decide)).trans hI.x22
  have u3a_5 : (b139a.res.toState u).getReg .x5 = 0x2000#64 + (BitVec.ofNat 64 l <<< 3) := by
    simp only [Result.toState, SymState.toState_getReg, b139a.res, RegFile.get, E.eval, BinOp.eval, hR.x2, hR.x8, k3]
  have u3a_6 : (b139a.res.toState u).getReg .x6 = (((BitVec.ofNat 64 l <<< 12 ||| BitVec.ofNat 64 lf <<< 16) ||| 256#64) ||| BitVec.ofNat 64 (hiMaskOf ts) <<< 40) := by
    simp only [Result.toState, SymState.toState_getReg, b139a.res, RegFile.get, E.eval, BinOp.eval, u22, v24, k40]
  have u3a_24 : (b139a.res.toState u).getReg .x24 = BitVec.ofNat 64 (htDeep l) := by
    simp only [Result.toState, SymState.toState_getReg, b139a.res, RegFile.get, E.eval, BinOp.eval, hR.x4, hR.x8, k3, aD, gD]
  have u3a_10 : (b139a.res.toState u).getReg .x10 = BitVec.ofNat 64 A := (r3a .x10 (by decide)).trans v10
  have u3a_18 : (b139a.res.toState u).getReg .x18 = BitVec.ofNat 64 tree := (r3a .x18 (by decide)).trans hR.x18
  have u3a_3 : (b139a.res.toState u).getReg .x3 = 0x1000#64 := (r3a .x3 (by decide)).trans hR.x3
  have u3a_23 : (b139a.res.toState u).getReg .x23 = s.getReg .x23 := (r3a .x23 (by decide)).trans u23
  have u3a_pc : (b139a.res.toState u).pc = pcv 146 := rfl
  generalize b139a.res.toState u = u' at *
  have s3b := stp b139b (by decide) u' u3a_pc (by
    simp only [Result.obligs, b139b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u3a_5, u3a_10, e8, aN, BitVec.add_zero, o0, o8, vN, and_self])
  have r3b : RegsPreserved [.x1, .x6, .x7] u' (b139b.res.toState u') := SymState.regsPreserved rfl u' _
  have r3 : RegsPreserved lfClob u (b139b.res.toState u') := (r3a.mono (by decide)).trans (r3b.mono (by decide)) hid hid
  have m3 : MemEqOutside [(A, A + 16)] u (b139b.res.toState u') := fun a ha => by
    have h := ha (A, A + 16) (by simp)
    rw [← m3a]
    apply memEval_eq_of_ne
    simp only [b139b.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval, u3a_10, e8, BitVec.add_zero]
    exact ⟨by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega, by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega, by simp⟩
  have w0 : (b139b.res.toState u').getMem (BitVec.ofNat 64 A) = packHdr0 0 KIND_WOTS_LEAF l lf 0 (p.non l) (hiMaskOf ts) := by
    rw [← packHdr0_wotsLeaf_non l lf (p.non l) (hiMaskOf ts) (by omega) (by omega) hnc (by omega)]
    simp only [Result.toState, SymState.toState_getMem, b139b.res, memEval, Addr.eval, E.eval, BinOp.eval, u3a_5, u3a_6, u3a_10, e8, k33, aN, m3a, gN, BitVec.add_zero]
    rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_true]
  have w1 : (b139b.res.toState u').getMem (BitVec.ofNat 64 (A + 8)) = BitVec.ofNat 64 tree := by
    simp only [Result.toState, SymState.toState_getMem, b139b.res, memEval, Addr.eval, E.eval, BinOp.eval, u3a_18, u3a_10, e8, if_true]
  have hE : ∀ i < 3, (b139b.res.toState u').getMem (BitVec.ofNat 64 (A + 16 + 16 * i)) = nodeLo0 (ts.getD i 0) ∧ (b139b.res.toState u').getMem (BitVec.ofNat 64 (A + 24 + 16 * i)) = nodeLo1 (ts.getD i 0) := fun i hi => by
    obtain ⟨x, y⟩ := hI.ends.mem (foldA l + i) (by rw [List.length_append]; omega)
    rw [List.getD_append_right _ _ _ _ (by omega), show foldA l + i - es.length = i by omega] at x y
    rw [m3 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega), hr]; simp only; omega),
      m3 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega), hr]; simp only; omega), mu, mu,
      show A + 16 + 16 * i = 0x1610 + 16 * (foldA l + i) by omega, show A + 24 + 16 * i = 0x1618 + 16 * (foldA l + i) by omega]
    exact ⟨x, y⟩
  have y10 : (b139b.res.toState u').getReg .x10 = BitVec.ofNat 64 A := (r3b .x10 (by decide)).trans u3a_10
  have y23 : (b139b.res.toState u').getReg .x23 = s.getReg .x23 := (r3b .x23 (by decide)).trans u3a_23
  have y24 : (b139b.res.toState u').getReg .x24 = BitVec.ofNat 64 (htDeep l) := (r3b .x24 (by decide)).trans u3a_24
  have p3 : (b139b.res.toState u').pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 4) := rfl
  have x1_3 : (b139b.res.toState u').getReg .x1 = pcv 152 := rfl
  have pre := (s2.trans s3a).trans s3b
  have rw3 : RegsPreserved lfClob s (b139b.res.toState u') := ru.trans r3 hid hid
  have mw : MemEqOutside chRng s (b139b.res.toState u') := fun x hx => by
    have h6 := hx (0x1600, 0x1780) (by simp)
    rw [m3 x fun r hr => by simp at hr; subst hr; simp only at h6 ⊢; omega, mu]
  let ws : Nat → Word := fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF l lf 0 (p.non l) (hiMaskOf ts)
    else if w = 1 then BitVec.ofNat 64 tree
    else nodesPayloadWord ts (w - 2)
  have hws : ∀ j < 8, (b139b.res.toState u').getMem (BitVec.ofNat 64 A + BitVec.ofNat 64 (8 * j)) = ws j := by
    rcases ts with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩⟩ <;> simp at hts
    intro j hj
    interval_cases j
    · simpa [ws, TAG_CIRCUIT] using w0
    · simpa [ws, e8] using w1
    · simpa [ws, nodesPayloadWord, bv_ofNat_add] using (hE 0 (by decide)).1
    · simpa [ws, nodesPayloadWord, bv_ofNat_add] using (hE 0 (by decide)).2
    · simpa [ws, nodesPayloadWord, bv_ofNat_add] using (hE 1 (by decide)).1
    · simpa [ws, nodesPayloadWord, bv_ofNat_add] using (hE 1 (by decide)).2
    · simpa [ws, nodesPayloadWord, bv_ofNat_add] using (hE 2 (by decide)).1
    · simpa [ws, nodesPayloadWord, bv_ofNat_add] using (hE 2 (by decide)).2
  have hq_eq : mkQuery 1 le_rfl ws = wireCircuit 1 le_rfl KIND_WOTS_LEAF l tree lf 0 (p.non l) ts := rfl
  generalize b139b.res.toState u' = w at *
  have hh := ShrincsGolfCandidate.S2769.Machine.hash64GoX10_specV codeAt_VF_hash_merge_m w p3
    ((r3b .x3 (by decide)).trans u3a_3) A y10 (by omega) (by omega) ws hws
  rw [hq_eq] at hh
  have hfirst := simPre pre hh (Q := fun t a c => t.pc = pcv 152 ∧ HoutAt t a ∧
      t.getReg .x23 = s.getReg .x23 ∧ t.getReg .x24 = BitVec.ofNat 64 (htDeep l) ∧
      RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c 20 1) (by
    rintro t a c ⟨h1, _, h0, h8, h16, h24, hreg, hmem, rfl⟩
    refine ⟨h1.trans (by rw [x1_3]; decide), fun j hj => by interval_cases j <;> simpa [ADDR_HOUT] using ‹_›,
      (hreg .x23 (by decide)).trans y23, (hreg .x24 (by decide)).trans y24,
      rw3.trans hreg hid (by decide),
      fun x hx => (hmem x fun r hr => by have h0x := hx (0x1040, 0x1060) (by simp [chRng]); simp at hr; subst hr; omega).trans (mw x hx),
      costMono (costAdd (costSteps _ _) (K' := 4) (B' := 1) ⟨by simp; omega, le_rfl⟩) (by decide) (by decide)⟩)
  refine (SimRun.then_exists_steps (k := 19) hfirst (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t a c ⟨p1, a1, t23, t24, r1, m1, cost1⟩ _
  have s4 := stp b122 (by decide) t p1 (by simp [Result.obligs, b122.res, Oblig.all])
  have m4 : ∀ x, (b122.res.toState t).getMem x = t.getMem x := SymState.memEq_of_nil rfl t _
  have r4 : RegsPreserved [.x29] t (b122.res.toState t) := SymState.regsPreserved rfl t _
  have t3 := (r4 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hI.lr.x3)
  have x29_4 : (b122.res.toState t).getReg .x29 = pcv 153 := rfl
  obtain ⟨z, s5, zp, -, -, -, z20, z21, -, zr, zm⟩ := ShrincsGolfCandidate.S2769.Machine.vfMerkleStep6_specV (b122.res.toState t) rfl
    t3 a ((m4 _).trans (by simpa using a1 0 (by decide))) ((m4 _).trans (a1 1 (by decide))) ((m4 _).trans (a1 2 (by decide)))
  refine ⟨z, _, _, by decide, s4.trans s5, zp.trans (by rw [x29_4]; decide), z20, z21,
    (zr .x23 (by decide)).trans ((r4 .x23 (by decide)).trans t23),
    (zr .x24 (by decide)).trans ((r4 .x24 (by decide)).trans t24),
    inMerkle_merkleNodeOf a,
    (r1.trans r4 hid (by decide)).trans zr hid (by decide),
    fun x hx => (zm x).trans ((m4 x).trans (m1 x hx)),
    costMono (costAdd cost1 (costSteps _ _)) (by decide) (by decide)⟩

/-! ### The leaf -/

/-- The leaf node, or nothing if the word is rejected. -/
def leafO (l tree lf n : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (Option Node) := if FoldOK l ds then some <$> foldLeafM l tree lf n ds x else pure none

/-- `fold_ok`, chains and leaf hash. -/
theorem leaf_spec (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hlf : lf < 1024) (hds : WotsOK l ds) (hF : Fr s0 s)
    (hR : LR l tree lf s) (hD : WDigs s ds (htL l))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * htL l)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (htL l))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l))) (hpc : s.pc = pcv 92) :
    SimRun verifyImage s (leafO l tree lf (p.non l) ds fun c => p.chainLike (1 + htChainOff l + c)) (1828 + 28 * htV l) (fun t o c =>
      RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c (1828 + 28 * htV l) (htV l + 1) ∧
      match o with
      | none => t.pc = 0xffc#64
      | some nd => t.pc = pcv 153 ∧ InMerkle nd ∧ t.getReg .x20 = nodeLo0 nd ∧ t.getReg .x21 = nodeLo1 nd ∧
          t.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + htL l)) ∧ t.getReg .x24 = BitVec.ofNat 64 (htDeep l)) := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, hL1, hW, hW1, hO, _, hV⟩ := htL_le l hl
  obtain ⟨hA, hA'⟩ := foldA_eq l hl
  obtain ⟨d1, d2, d3⟩ := hds
  have hd : ∀ c < htL l, ds.getD c 0 < htW l := fun c hc => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact d2 _ (List.getElem_mem _)
  obtain ⟨u, k, hk, s1, ur, um, hu⟩ := chains_init V X hl hF hR hD hd h13 h20 h23 hpc
  unfold leafO
  by_cases hok : FoldOK l ds
  swap
  · rw [if_neg hok] at hu ⊢
    exact (simPure _ s1 ⟨ur, um, costMono (costSteps _ _) (by omega) (Nat.zero_le _), hu⟩).conseq (by omega) (fun _ _ _ h _ => h)
  rw [if_pos hok] at hu ⊢
  obtain ⟨up, hI⟩ := hu
  have fx := fixC_le l hl
  have st : stC ds (foldA l) 0 + stC ds 3 (foldA l) = htV l := by
    have a1 := stC_drop ds (foldA l) 0 (by omega)
    have a2 := stC_drop ds 3 (foldA l) (by omega)
    rw [hA, List.drop_eq_nil_of_le (by omega), List.sum_nil] at a2
    rw [Nat.zero_add, List.drop_zero, d3] at a1
    omega
  unfold foldLeafM lowM highM
  simp only [map_bind]
  have h1 := chain_loop V X hl hlf hd (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) (foldA l) 0 [] u (by omega) rfl hI
    (by rw [if_pos (by omega)]; exact up) (fun c' r _ h2 _ => by rw [chI, if_pos (by omega)])
  refine (simPre s1 (SimRun.bind_flat h1 (m₂ := fixC l 3 (foldA l) + 28 * stC ds 3 (foldA l) + 42) (Q := fun t o c => RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧
    Cost c (fixC l (foldA l) 0 + 28 * stC ds (foldA l) 0 + (fixC l 3 (foldA l) + 28 * stC ds 3 (foldA l) + 42)) (htV l + 1) ∧ match o with
      | none => t.pc = 0xffc#64
      | some nd => t.pc = pcv 153 ∧ InMerkle nd ∧ t.getReg .x20 = nodeLo0 nd ∧ t.getReg .x21 = nodeLo1 nd ∧
          t.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + htL l)) ∧ t.getReg .x24 = BitVec.ofNat 64 (htDeep l)) (fun t es c ht _ => ?_)) (Q := _) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ht
    rw [List.nil_append, Nat.zero_add] at q3
    rw [Nat.zero_add] at q1
    have h2 := chain_loop V X hl hlf hd (fun c => foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) 3 (foldA l) es t (by omega) q2 q3 q1
      (fun c' r h1 _ _ => by rw [chI, if_neg (by omega), List.take_left' q2])
    refine (SimRun.bind_flat h2 (m₂ := 42) (fun v ts c' hv _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hv
    rw [hA] at w1 w3
    rw [if_neg (lt_irrefl _)] at w1
    have hFv := hF.step (((um.trans q5).trans w5)) (by simp)
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind]
    refine SimRun.bind_flat (leaf_hash V X hl hlf q2 w2 w3 w1 hFv) (m₂ := 0) (fun z a k' hz _ => ?_)
    obtain ⟨z1, z20, z21, z23, z24, zmk, z4, z5, z6⟩ := hz
    exact simPure _ (Steps.refl z)
      ⟨((ur.trans q4 hid (by decide)).trans w4 hid (by decide)).trans z4 hid hid,
        ((um.trans q5).trans w5).trans z5,
        costMono (costAdd q6 (costAdd w6 (costAdd z6 (costSteps 0 0)))) (by omega) (by omega),
        z1, zmk, z20, z21, z23.trans w3.x23, z24⟩
  · rintro t o c ⟨q1, q2, q3, q4⟩
    exact ⟨q1, q2, costMono (costAdd (costSteps _ _) q3) (by omega) (by omega), q4⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer

end -- HtVerLeaf

section -- HtVerTail
/-! # `ht_verify`: before and after the climb (R2 stackless, cursor in `x27`, `x23` preserved) -/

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

shrincs_block b154 := symRun { noAlias := true } (sl 153 9) (pcv 153) 60
shrincs_block b211 := symRun { noAlias := true } (sl 167 2) (pcv 167) 60
shrincs_block b236 := symRun { noAlias := true } (sl 171 3) (pcv 171) 60

theorem eq3 : ∀ l < 4, (BitVec.ofNat 64 l == 3#64) = decide (l = 3) := by decide

/-- The two message nodes in `RootInput` + `x14 = 0`. -/
def MsgAt (t : MachineState) (m : Node × Node) : Prop := RootInput t m ∧ t.getReg .x14 = 0#64 ∧ nodeHiBit m.1 = 0 ∧ nodeHiBit m.2 = 0

/-! ### Before the climb -/

abbrev initClob : List Reg := [.x5, .x22, .x24, .x25, .x26, .x29]

private theorem inline_leaf_pos (l lf : Nat) (hl : l < 4) (hlf : lf < htN l) :
    let m : Word := (if (BitVec.ofNat 64 lf).ult (BitVec.ofNat 64 (htDeep l)) then 1#64 else 0#64) + 18446744073709551615#64
    BitVec.ofNat 64 lf - ((BitVec.ofNat 64 (htDeep l) >>> 1) &&& m) = BitVec.ofNat 64 (leafIdx l lf) ∧
    (0#64 - m) = BitVec.ofNat 64 (shallow l lf) := by
  intro m
  have hdLt : htDeep l < 2 ^ 64 := by interval_cases l <;> decide
  have hlfLt : lf < 2 ^ 64 := lt_trans hlf (by interval_cases l <;> decide)
  have hult : (BitVec.ofNat 64 lf).ult (BitVec.ofNat 64 (htDeep l)) = decide (lf < htDeep l) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hlfLt, bv_ofNat_toNat_of_lt hdLt]
  have hshr : BitVec.ofNat 64 (htDeep l) >>> 1 = BitVec.ofNat 64 (htDeep l / 2) := bv_shr_ofNat_eq _ 1 hdLt
  unfold leafIdx shallow
  by_cases h : lf < htDeep l
  · have hm : m = 0#64 := by simp [m, hult, h]
    rw [if_neg (by omega), if_neg (by omega), hm, BitVec.and_zero, BitVec.sub_zero]; exact ⟨rfl, rfl⟩
  · have hm : m = 0xffffffffffffffff#64 := by simp [m, hult, h]
    have hev : htDeep l % 2 = 0 := by interval_cases l <;> decide
    have hge : htDeep l / 2 ≤ lf := by omega
    rw [if_pos (by omega), if_pos (by omega), hm, hshr, show (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes, bv_ofNat_sub hge hlfLt]
    exact ⟨congrArg (BitVec.ofNat 64) (by omega), rfl⟩

theorem climb_init (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l tree P : Nat} (hl : l < 4) (hR : LR l tree (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 153) {nd : Node} (hmk : InMerkle nd) (hn0 : s.getReg .x20 = nodeLo0 nd) (hn1 : s.getReg .x21 = nodeLo1 nd)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (htDeep l)) (h27 : s.getReg .x27 = BitVec.ofNat 64 (mnodeA P)) :
    ∃ t n, n ≤ 14 ∧ Steps verifyImage s n n t ∧ t.pc = VF_PC_vf_sib_ord ∧ t.getReg .x29 = pcv 162 ∧ t.getReg .x5 = BitVec.ofNat 64 0x1360 ∧
      Nd l tree (gd.pos.leafAt l) P (shallow l (gd.pos.leafAt l)) (leafIdx l (gd.pos.leafAt l)) nd t ∧ RegsPreserved initClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hcl_eq : (vfMetaRow (l % 2)).getD 0 0 = climbN l := by interval_cases l <;> decide
  have h0 : s.getMem (BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2))) = BitVec.ofNat 64 (climbN l) := by
    rw [← hcl_eq]; exact V.row hF hl 0 (by decide)
  have hval0 : accessValid (BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2))) 8 = true := ofNat_valid (by omega) (by omega)
  have s1 := stp b154 (by decide) s hpc (by
    simp only [Result.obligs, b154.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, BitVec.add_zero, hval0, and_self])
  have r1 : RegsPreserved initClob s (b154.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b154.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨hlp25, hlp26⟩ := inline_leaf_pos l (gd.pos.leafAt l) hl (leafAt_lt _ _ hl)
  refine ⟨b154.res.toState s, b154.res.steps, by decide, s1, rfl, rfl, ?_,
    ⟨hR.keep r1 (by decide), (r1 .x20 (by decide)).trans hn0, (r1 .x21 (by decide)).trans hn1,
      merkle_hiBit_zero hmk, ?_, (r1 .x27 (by decide)).trans h27, ?_, ?_⟩, r1, m1⟩
  · simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, BinOp.eval, hR.x3]; rfl
  · simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, BinOp.eval, hR.x9, BitVec.add_zero, h0]
  · simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, BinOp.eval, hR.x19, h24]
    exact hlp25
  · simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, BinOp.eval, hR.x19, h24]
    exact hlp26

/-! ### After the climb -/

abbrev nxClob : List Reg := [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x14, .x15, .x16, .x27, .x29]

private theorem xor64_meta (l : Nat) (hl : l < 3) :
    BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) ^^^ 64#64 = BitVec.ofNat 64 (0xfffc00 + 64 * ((l + 1) % 2)) := by
  interval_cases l <;> decide

/-- Layers 0 to 2: advance cursor `x27` via shared `vf_sib_step` at `pcv 169`, `bltu` falls through, toggle `x9 ^= 64`, loop to `pcv 4`. -/
theorem next_layer (V : Env s0 gd p authTop) {s : MachineState} {l tree lf P k idx : Nat} {cur sib : Node} (hl : l < 3) (hpc : s.pc = pcv 167) (hP : P < 36)
    (hk : k = climbN l) (hi : idx < 2 ^ 64) (H : Nd l tree lf P k idx cur s) (hs : Sib s (mnodeA P) cur sib) :
    ∃ t n c, n ≤ 34 ∧ c ≤ 34 ∧ Steps verifyImage s n c t ∧ t.pc = pcv 4 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧
      t.getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * ((l + 1) % 2)) ∧ t.getReg .x18 = BitVec.ofNat 64 tree ∧
      MsgAt t (order idx cur sib) ∧ t.getReg .x27 = BitVec.ofNat 64 (mnodeA (P + 1)) ∧
      RegsPreserved nxClob s t ∧ MemEqOutside vfHashBufRange s t := by
  have hid : ∀ r ∈ nxClob, r ∈ nxClob := fun _ h => h
  have h9 := climbN_le l (by omega)
  have s1 := stp b211 (by decide) s hpc (by simp [Result.obligs, b211.res, Oblig.all])
  have p1 : (b211.res.toState s).pc = pcv 169 := by
    simp only [Result.toState, SymState.toState_pc, b211.res, E.eval, CmpOp.eval, H.lr.x8, eq3 l (by omega), show ¬ l = 3 by omega, decide_false]
    rfl
  have r1 : RegsPreserved nxClob s (b211.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b211.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u3  : (b211.res.toState s).getReg .x3  = 0x1000#64 := H.lr.x3
  have u27 : (b211.res.toState s).getReg .x27 = BitVec.ofNat 64 (mnodeA P) := H.x27
  have u8  : (b211.res.toState s).getReg .x8  = BitVec.ofNat 64 l := H.lr.x8
  have u9  : (b211.res.toState s).getReg .x9  = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) := H.lr.x9
  have u18 : (b211.res.toState s).getReg .x18 = BitVec.ofNat 64 tree := H.lr.x18
  have u20 : (b211.res.toState s).getReg .x20 = nodeLo0 cur := H.x20
  have u21 : (b211.res.toState s).getReg .x21 = nodeLo1 cur := H.x21
  have u22 : (b211.res.toState s).getReg .x22 = BitVec.ofNat 64 (climbN l) := H.x22
  have u25 : (b211.res.toState s).getReg .x25 = BitVec.ofNat 64 idx := H.x25
  have u26 : (b211.res.toState s).getReg .x26 = BitVec.ofNat 64 k := H.x26
  generalize b211.res.toState s = u at *
  have e8 : BitVec.ofNat 64 (mnodeA P) + 8#64 = BitVec.ofNat 64 (mnodeA P + 8) := bv_ofNat_add _ _
  have e24 : BitVec.ofNat 64 (mnodeA P) + 24#64 = BitVec.ofNat 64 (mnodeA P + 24) := bv_ofNat_add _ _
  have e32 : BitVec.ofNat 64 (mnodeA P) + 32#64 = BitVec.ofNat 64 (mnodeA (P + 1)) := (bv_ofNat_add _ _).trans (congrArg _ (by unfold mnodeA; omega))
  have v0 := ofNat_valid (a := mnodeA P) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have v8 := ofNat_valid (a := mnodeA P + 8) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have v24 := ofNat_valid (a := mnodeA P + 24) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  rw [Sib, if_neg (by unfold mnodeA; omega)] at hs
  obtain ⟨hpos, g0, g8, gh⟩ := hs
  have s2a := stp b174 (by decide) u p1 (by simp [Result.obligs, b174.res, Oblig.all])
  have r2a : RegsPreserved [.x29] u (b174.res.toState u) := SymState.regsPreserved rfl u _
  have m2a : ∀ a, (b174.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have p2a : (b174.res.toState u).pc = VF_PC_vf_sib_step := rfl
  have ra2a : (b174.res.toState u).getReg .x29 = pcv 170 := rfl
  obtain ⟨v, s2b, p2, v5, v27, r2b, m2b⟩ := FtsVerP.vf_sib_step_spec (b174.res.toState u) p2a (BitVec.ofNat 64 (mnodeA P)) ((r2a .x27 (by decide)).trans u27)
  have r2 : RegsPreserved nxClob s v := (r1.trans r2a hid (by decide)).trans r2b hid (by decide)
  have m2 : ∀ a, v.getMem a = s.getMem a := fun a => (m2b a).trans ((m2a a).trans (m1 a))
  have v3  : v.getReg .x3  = 0x1000#64 := (r2b .x3 (by decide)).trans ((r2a .x3 (by decide)).trans u3)
  have v29 : v.getReg .x29 = pcv 170 := (r2b .x29 (by decide)).trans ra2a
  have v27' : v.getReg .x27 = BitVec.ofNat 64 (mnodeA (P + 1)) := v27.trans e32
  have v25 : v.getReg .x25 = BitVec.ofNat 64 idx := (r2b .x25 (by decide)).trans ((r2a .x25 (by decide)).trans u25)
  have v20 : v.getReg .x20 = nodeLo0 cur := (r2b .x20 (by decide)).trans ((r2a .x20 (by decide)).trans u20)
  have v21 : v.getReg .x21 = nodeLo1 cur := (r2b .x21 (by decide)).trans ((r2a .x21 (by decide)).trans u21)
  have v22 : v.getReg .x22 = BitVec.ofNat 64 (climbN l) := (r2b .x22 (by decide)).trans ((r2a .x22 (by decide)).trans u22)
  have v26 : v.getReg .x26 = BitVec.ofNat 64 k := (r2b .x26 (by decide)).trans ((r2a .x26 (by decide)).trans u26)
  have v8' : v.getReg .x8  = BitVec.ofNat 64 l := (r2b .x8 (by decide)).trans ((r2a .x8 (by decide)).trans u8)
  have v9' : v.getReg .x9  = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) := (r2b .x9 (by decide)).trans ((r2a .x9 (by decide)).trans u9)
  have v18' : v.getReg .x18 = BitVec.ofNat 64 tree := (r2b .x18 (by decide)).trans ((r2a .x18 (by decide)).trans u18)
  obtain ⟨w, s3, p3, wri, w14, r3, m3⟩ := FtsVerP.vf_sib_ht_spec v p2 v3 idx hi (BitVec.ofNat 64 (mnodeA P)) cur sib v5 v25 v20 v21
    v0 (e8.symm ▸ v8) (e24.symm ▸ v24)
    (by rw [e24, m2]; exact hpos) (by rw [e24, m2, m2]; exact g0) (by rw [e8, m2]; exact g8)
  have w8  : w.getReg .x8  = BitVec.ofNat 64 l := (r3 .x8 (by decide)).trans v8'
  have w9  : w.getReg .x9  = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) := (r3 .x9 (by decide)).trans v9'
  have w18 : w.getReg .x18 = BitVec.ofNat 64 tree := (r3 .x18 (by decide)).trans v18'
  have w22 : w.getReg .x22 = BitVec.ofNat 64 (climbN l) := (r3 .x22 (by decide)).trans v22
  have w26 : w.getReg .x26 = BitVec.ofNat 64 k := (r3 .x26 (by decide)).trans v26
  have w27 : w.getReg .x27 = BitVec.ofNat 64 (mnodeA (P + 1)) := (r3 .x27 (by decide)).trans v27'
  have s4a := stp b170 (by decide) w (p3.trans (by rw [v29]; decide)) (by simp [Result.obligs, b170.res, Oblig.all])
  set w1 := b170.res.toState w with hw1
  have r4a : RegsPreserved [] w w1 := SymState.regsPreserved rfl w _
  have m4a : ∀ a, w1.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have w1pc : w1.pc = pcv 171 := by
    simp only [hw1, Result.toState, SymState.toState_pc, b170.res, E.eval, BinOp.eval, CmpOp.eval, w26, w22, hk]
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; simp; rfl
  have s4b := stp b236 (by decide) w1 w1pc (by simp [Result.obligs, b236.res, Oblig.all])
  have r4b : RegsPreserved [.x8, .x9] w1 (b236.res.toState w1) := SymState.regsPreserved rfl w1 _
  have m4b : ∀ a, (b236.res.toState w1).getMem a = w1.getMem a := SymState.memEq_of_nil rfl w1 _
  have hord : nodeHiBit (order idx cur sib).1 = 0 ∧ nodeHiBit (order idx cur sib).2 = 0 := by
    unfold order; split_ifs <;> (first | exact ⟨H.hb, gh⟩ | exact ⟨gh, H.hb⟩)
  refine ⟨_, 2 + (1 + 2) + 18 + 1 + 3, 2 + (1 + 2) + 18 + 1 + 3, by decide, by decide, (((s1.trans (s2a.trans s2b)).trans s3).trans s4a).trans s4b, rfl, ?_, ?_,
    (r4b .x18 (by decide)).trans ((r4a .x18 (by decide)).trans w18),
    ⟨⟨(m4b _).trans ((m4a _).trans wri.1), (m4b _).trans ((m4a _).trans wri.2.1),
      (m4b _).trans ((m4a _).trans wri.2.2.1), (m4b _).trans ((m4a _).trans wri.2.2.2)⟩,
     (r4b .x14 (by decide)).trans ((r4a .x14 (by decide)).trans w14), hord.1, hord.2⟩,
    (r4b .x27 (by decide)).trans ((r4a .x27 (by decide)).trans w27),
    ((r2.trans r3 hid (by decide)).trans r4a hid (by decide)).trans r4b hid (by decide),
    fun a ha => (m4b a).trans ((m4a a).trans ((m3 a ha).trans (m2 a)))⟩
  · simp only [Result.toState, SymState.toState_getReg, b236.res, RegFile.get, E.eval, BinOp.eval, (r4a .x8 (by decide)).trans w8]
    exact bv_ofNat_add _ _
  · simp only [Result.toState, SymState.toState_getReg, b236.res, RegFile.get, E.eval, BinOp.eval, (r4a .x9 (by decide)).trans w9]
    exact xor64_meta l hl

/-! ### The whole tail -/

/-- End of `verifyLayerM`, from the leaf node. -/
def tailM (q : HTPos) (sg : ParsedSig) (pkSum authTop : Nat) (auth0 : Node) (l : Nat) (leaf : Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) := do
  let tree := htTree l q.nat
  let lf := q.leafAt l
  let s := shallow l lf
  let i := leafIdx l lf
  let o := order i leaf auth0
  let ans ← hQuery (wireHN l tree (i / 2) s 0 o.1 o.2)
  let n := pathLen l lf - 2
  let nd ← climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt q sg (laySlot q l + (k - s - 1))) n (s + 1) (i / 2) (merkleNodeOf ans)
  let t := order (i / 2 ^ (n + 1)) nd (if l = 3 then topJoin pkSum authTop nd else sibAt q sg (laySlot q l + n) nd)
  if l = 3 then do
    let pk ← pkChainM t
    pure (some ((0, 0), pk))
  else pure (some (t, 0))

/-- What a finished layer leaves. -/
def Done (q : HTPos) (t : MachineState) (l : Nat) (r : (Node × Node) × PublicKey) : Prop :=
  (l < 3 ∧ t.pc = pcv 4 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ t.getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * ((l + 1) % 2)) ∧
    t.getReg .x18 = BitVec.ofNat 64 (htTree l q.nat) ∧ t.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff (l + 1))) ∧
    MsgAt t r.1 ∧ t.getReg .x27 = BitVec.ofNat 64 (mnodeA (laySlot q (l + 1)))) ∨
    (l = 3 ∧ t.pc = VF_PC_vf_end ∧ t.getReg .x10 = r.2.extractLsb' 0 64 ∧ t.getReg .x11 = r.2.extractLsb' 64 64)

theorem leafIdx_lt (l lf : Nat) (hl : l < 4) (h : lf < htN l) : leafIdx l lf < 1024 := by
  unfold leafIdx
  split_ifs <;> interval_cases l <;> simp only [htN, htDeep] at * <;> omega

/-- Two nodes are left below the root. -/
theorem top_idx (lf : Nat) (h : lf < htN 3) : leafIdx 3 lf / 2 ^ (pathLen 3 lf - 2 + 1) / 2 = 0 := by
  unfold leafIdx pathLen shallow
  simp only [htN, htDeep, htHeight] at *
  split_ifs <;> norm_num <;> omega

abbrev tlRng : List (Nat × Nat) := vfHashBufRange

theorem tail_spec (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l : Nat} (hl : l < 4) (hR : LR l (htTree l gd.pos.nat) (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 153) {la : Node} (hmk : InMerkle la) {auth0 : Node}
    (hn0 : s.getReg .x20 = nodeLo0 la) (hn1 : s.getReg .x21 = nodeLo1 la)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + htL l)))
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (htDeep l)) (h0 : A0 s auth0)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l))) :
    SimRun verifyImage s (tailM gd.pos p (pkSumIn s0) authTop auth0 l la) (800 + if l = 3 then 210 else 0) (fun t o c => ∃ r, o = some r ∧ Done gd.pos t l r ∧ RegsPreserved allClob s t ∧
      MemEqOutside tlRng s t ∧ Cost c (800 + if l = 3 then 210 else 0) (9 + if l = 3 then 2 else 0)) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hlf := leafAt_lt gd.pos l hl
  have hs1 := shallow_le l _ hl hlf
  have hslot := lay_slots gd.pos l hl
  have hH : htHeight l = 9 + (if l = 1 then 1 else 0) := by interval_cases l <;> rfl
  have hc : climbN l = if l = 3 then 9 else htHeight l - 1 := rfl
  have hi := leafIdx_lt _ _ hl hlf
  have hpl : pathLen l (gd.pos.leafAt l) = htHeight l - shallow l (gd.pos.leafAt l) := rfl
  obtain ⟨u, n0, hn0', s1, up, u29, u5, H, ur, um⟩ := climb_init V hF hl hR hpc hmk hn0 hn1 h24 h27
  have hSib : Sib u 0x1360 la auth0 := by
    rw [Sib, if_neg (by decide)]
    obtain ⟨a1, a2, a3, a4⟩ := h0
    refine ⟨?_, ?_, (um _).trans a2, a4⟩
    · rw [um, a3]; rfl
    · rw [um, um, a1, a3, BitVec.zero_and, BitVec.or_zero]
  obtain ⟨u', nc, cycc, hnc', hcycc, s1c, up', u'ri, u'14, ho1, ho2, rc, mc⟩ := childrenAt H up (by omega) u5 (by decide) (by decide) hSib
  rw [if_neg (by decide)] at hnc' hcycc
  have r1all : RegsPreserved allClob s u' := (ur.mono (by decide)).trans (rc.mono (by decide)) hid hid
  have m1all : MemEqOutside vfHashBufRange s u' := fun a ha => (mc a ha).trans (um a)
  have u'23 : u'.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + htL l)) :=
    (rc .x23 (by decide)).trans ((ur .x23 (by decide)).trans h23)
  have H' : Nd l (htTree l gd.pos.nat) (gd.pos.leafAt l) (laySlot gd.pos l) (shallow l (gd.pos.leafAt l)) (leafIdx l (gd.pos.leafAt l)) la u' :=
    ⟨H.lr.keep rc (by decide), (rc _ (by decide)).trans H.x20, (rc _ (by decide)).trans H.x21, H.hb,
      (rc _ (by decide)).trans H.x22, (rc _ (by decide)).trans H.x27, (rc _ (by decide)).trans H.x25,
      (rc _ (by decide)).trans H.x26⟩
  have hbod := body_hash hl (by split_ifs at hH hc <;> omega) hi
    ((m1all _ (by simp [vfHashBufRange])).trans (V.hz48 hF))
    ((m1all _ (by simp [vfHashBufRange])).trans (V.hz56 hF)) H' (up'.trans (by rw [u29]; decide)) u'ri u'14 ho1 ho2
  have hfirst := simPre (s1.trans s1c) hbod
    (Q := fun t ans c => t.pc = atPc l (shallow l (gd.pos.leafAt l) + 1) ∧ Nd l (htTree l gd.pos.nat) (gd.pos.leafAt l) (laySlot gd.pos l) (shallow l (gd.pos.leafAt l) + 1)
      (leafIdx l (gd.pos.leafAt l) / 2) (merkleNodeOf ans) t ∧ t.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + htL l)) ∧
      RegsPreserved allClob s t ∧ MemEqOutside tlRng s t ∧ Cost c 80 1)
    (fun t ans c h => by
      obtain ⟨q1, q2, -, -, q4, q5, q6⟩ := h
      exact ⟨q1, q2, (q4 .x23 (by decide)).trans u'23,
        r1all.trans (q4.mono (c₂ := allClob) (by decide)) hid hid, fun a ha => (q5 a ha).trans (m1all a ha),
        costMono (costAdd (costSteps _ _) q6) (by omega) (by decide)⟩)
  unfold tailM
  simp only
  generalize hsh : shallow l (gd.pos.leafAt l) = sh at *
  generalize hix : leafIdx l (gd.pos.leafAt l) = ix at *
  generalize hm : pathLen l (gd.pos.leafAt l) - 2 = m at *
  have h15 : l % 2 ≤ 1 := by omega
  have hm8 : m ≤ 8 ∧ sh + 1 + m = htHeight l - 1 := by split_ifs at hH <;> omega
  refine (SimRun.bind_flat hfirst (m₂ := 70 * m + if l = 3 then 266 else 34) (fun t ans c ht _ => ?_)).conseq (by split_ifs at hH ⊢ <;> omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t23, t3, t4, t5⟩ := ht
  have hloop := climb_loop V (tree := htTree l gd.pos.nat) (lf := gd.pos.leafAt l) (b := laySlot gd.pos l) (sh := sh) hl (by split_ifs at hslot <;> omega) m (sh + 1) (ix / 2) (merkleNodeOf ans) t le_rfl
    hm8.2 (by omega) (hF.step t4 (by simp [tlRng, vfHashBufRange])) (by rw [show sh + 1 - sh - 1 = 0 by omega]; exact t2) t1
  refine SimRun.bind_flat hloop (m₂ := if l = 3 then 266 else 34) (fun v nd c' hv _ => ?_)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv
  rw [show htHeight l - 1 - sh - 1 = m by omega, Nat.div_div_eq_div_mul, ← pow_succ'] at v2
  have rv : RegsPreserved allClob s v := t3.trans (v3.mono (c₂ := allClob) (by decide)) hid hid
  have mv : MemEqOutside tlRng s v := t4.trans v4
  have v23 : v.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + htL l)) := (v3 .x23 (by decide)).trans t23
  have hFv : Fr s0 v := hF.step mv (by simp [tlRng, vfHashBufRange])
  by_cases h3 : l = 3
  · subst h3
    simp only [if_true] at hslot ⊢
    rw [hslot] at v2
    have hk : htHeight 3 - 1 = 8 := rfl
    rw [hk] at v1 v2
    have hz : ix / 2 ^ (m + 1) / 2 = 0 := by rw [← hix, ← hm]; exact top_idx _ hlf
    have hq := turn_spec (by decide) (by decide) (lt_of_le_of_lt (Nat.div_le_self _ _) hi) le_rfl (V.hz48 hFv) (V.hz56 hFv) v2 v1 (top_sib V hFv nd)
    rw [if_pos rfl, if_pos rfl, hz, Bind2.tree_three] at hq
    unfold pkChainM
    rw [bind_assoc]
    refine (SimRun.bind_flat hq (m₂ := 166) (fun w raw c2 hw _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, w3, wri, w4, w5, w6⟩ := hw
    have s2 := stp b211 (by decide) w w1 (by simp [Result.obligs, b211.res, Oblig.all])
    have m2 : ∀ a, (b211.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have r2 : RegsPreserved [.x5] w (b211.res.toState w) := SymState.regsPreserved rfl w _
    have wp2 : (b211.res.toState w).pc = VF_PC_pk_chainV := by
      simp only [Result.toState, SymState.toState_pc, b211.res, E.eval, CmpOp.eval, w2.lr.x8]; rfl
    let pair := order (ix / 2 ^ (m + 1)) nd (topJoin (pkSumIn s0) authTop nd)
    have high : nodeHiBit pair.1 = 0 ∧ nodeHiBit pair.2 = 0 := by
      have htop := merkle_hiBit_zero (topJoinR5_toNat (cur := nd) (pkSum := pkSumIn s0) V.topOk).2
      unfold pair order
      split_ifs
      · exact ⟨v2.hb, htop⟩
      · exact ⟨htop, v2.hb⟩
    have hFw : Fr s0 w := hFv.step w5 (by simp [vfHashBufRange])
    have wri' : RootInput (b211.res.toState w) pair := ⟨(m2 _).trans wri.1, (m2 _).trans wri.2.1, (m2 _).trans wri.2.2.1, (m2 _).trans wri.2.2.2⟩
    have hpk := simPre s2 (Pk.runV (b211.res.toState w) pair raw wp2 ((r2 .x3 (by decide)).trans w2.lr.x3)
      ((m2 _).trans (V.hz48 hFw)) ((m2 _).trans (V.hz56 hFw))
      wri' high.1 high.2 (fun i hi => (m2 _).trans (w3 i hi)))
      (Q := fun y pk c3 => y.pc = VF_PC_vf_end ∧ y.getReg .x10 = pk.extractLsb' 0 64 ∧ y.getReg .x11 = pk.extractLsb' 64 64 ∧ Pk.FrameV w y ∧ Cost c3 173 2)
      (fun y pk c3 ⟨py, k10, k11, fy, cy⟩ => ⟨py, k10, k11, Pk.FrameV.trans ⟨r2.mono (by decide), fun _ _ => m2 _⟩ fy, costMono (costAdd (costSteps _ _) cy) (by simp only [b211.res]; omega) le_rfl⟩)
    refine SimRun.bind_flat (hpk.conseq (by decide) (fun _ _ _ h _ => h)) (m₂ := 0) (fun y pk c3 ⟨py, k10, k11, fy, cy⟩ _ => ?_)
    exact simPure _ (Steps.refl y) ⟨_, rfl, Or.inr ⟨rfl, py, k10, k11⟩,
      (rv.trans (w4.mono (c₂ := allClob) (by decide)) hid hid).trans fy.1 hid hid,
      (mv.trans w5).trans fy.2,
      costMono (costAdd t5 (costAdd v5 (costAdd w6 (costAdd cy (costSteps 0 0))))) (by omega) (by omega)⟩
  · simp only [if_neg h3] at hslot ⊢
    rw [atPc, if_neg (by rw [hc, if_neg h3]; omega)] at v1
    obtain ⟨w, k, c2, hk, hc2, s2, w1, w2, w9, w18, w3, w27, w5, w6⟩ :=
      next_layer V (by omega) v1 hslot.1 (by rw [hc, if_neg h3]) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) v2 (slot_sib V hFv hslot.1 nd)
    have hchNext : 1 + htChainOff l + htL l = 1 + htChainOff (l + 1) := by simp only [htChainOff]; omega
    refine (simPure _ s2 ⟨_, rfl, Or.inl ⟨by omega, w1, w2, w9, w18, by rw [← hchNext]; exact (w5 .x23 (by decide)).trans v23, w3, by rw [hslot.2]; exact w27⟩,
      rv.trans (w5.mono (c₂ := allClob) (by decide)) hid hid,
      mv.trans w6,
      costMono (costAdd t5 (costAdd v5 (costSteps _ _))) (by omega) (by omega)⟩).conseq (by omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.S2769.Machine.HtVer

end -- HtVerTail

section -- HtVerRun
/-! # `ht_verify`: one layer, four layers, the whole routine -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b0 := symRun { noAlias := true } (sl 0 4) (pcv 0) 60

/-! ### One layer -/

theorem verifyLayerM_eq (q : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (msg : Node × Node) :
    verifyLayerM q sg pkSum authTop l msg = (hQuery (wireHWots l (htTree l q.nat) (q.leafAt l) (ctrAt sg l) msg.1 msg.2) >>= fun a => match headO sg l a with
      | none => pure none
      | some (ds, auth0) => leafO l (htTree l q.nat) (q.leafAt l) (sg.non l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun o => match o with
          | none => pure none
          | some la => tailM q sg pkSum authTop auth0 l la) := by
  unfold verifyLayerM
  refine bind_congr fun a => ?_
  unfold headO leafO
  rcases decodeHWots l a with _ | ⟨ds, c⟩
  · rfl
  simp only
  by_cases h : FoldOK l ds
  · rw [if_neg (not_not.2 h)]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_pos h, bind_map_left]; rfl
  · rw [if_pos h]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_neg h, pure_bind]

theorem layer_spec (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 4)
    (hx2 : s.getReg .x2 = 0x2000#64) (hx3 : s.getReg .x3 = 0x1000#64) (hx4 : s.getReg .x4 = 0x1000000#64)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (hx9 : s.getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (prevTree l gd.pos))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l)))
    (hm : MsgAt s msg) (h27 : s.getReg .x27 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l))) :
    SimRun verifyImage s (verifyLayerM gd.pos p (pkSumIn s0) authTop l msg) (14232 + 28 * htV l + if l = 3 then 210 else 0) (fun t o c =>
      RegsPreserved allClob s t ∧ MemEqOutside rng s t ∧
      Cost c (2765 + WDp.unrankCycles l + 28 * htV l + if l = 3 then 210 else 0) (htV l + 11 + if l = 3 then 2 else 0) ∧
      match o with
      | none => t.pc = 0xffc#64
      | some r => Done gd.pos t l r) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (leafAt_lt gd.pos l hl) (by have := (htL_le l hl).2.2.2.2.2.1; omega)
  have sub : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ rng) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside rng x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have big : ∀ {t : MachineState}, MemEqOutside rng s t → Fr s0 t := fun h => hF.step h (by simp)
  rw [verifyLayerM_eq]
  have h1 := SimRun.then_steps_var (M := 11566) (head_hash V hl hF hpc hx2 hx3 hx4 hx8 hx9 hx18 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2)
    (Q := fun t a c => LR l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧
      t.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      t.getReg .x27 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l)) ∧
      RegsPreserved allClob s t ∧ MemEqOutside rng s t ∧ Cost c (137 + WDp.unrankCycles l) 1 ∧
      match headO p l a with
      | none => t.pc = 0xffc#64
      | some (ds, nd) => t.pc = pcv 92 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd ∧
          t.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * htL l) ∧ t.getReg .x20 = BitVec.ofNat 64 (htL l)) (by
    rintro u a c ⟨u1, u2, u3, u4, u5, u6, u7⟩ _
    obtain ⟨t, n, cyc, hn, hcyc, st, tr, tm, hT⟩ := head_ans V hl (hF.step u6 (by simp [vfHashBufRange])) u1 u2 u3 u4
    exact ⟨n, cyc, t, hn, st, u3.keep tr (by decide),
      (tr .x23 (by decide)).trans ((u5 .x23 (by decide)).trans hx23),
      (tr .x27 (by decide)).trans ((u5 .x27 (by decide)).trans h27),
      (u5.mono (by decide)).trans tr hid (by decide), (sub _ (by simp [vfHashBufRange]) u6).trans (sub _ (by simp) tm),
      costMono (costAdd u7 (costSteps _ _)) (by omega) (by decide), hT⟩)
  refine (SimRun.bind_flat h1 (m₂ := (1828 + 28 * htV l) + (800 + if l = 3 then 210 else 0)) (fun t a c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t23, t27, t2, t3, t4, t5⟩ := ht
  cases hO : headO p l a with
  | none =>
    rw [hO] at t5
    exact (simPure _ (Steps.refl t) ⟨t2, t3, costMono (costAdd t4 (costSteps 0 0)) (by omega) (by omega), t5⟩).conseq (by omega) (fun _ _ _ h _ => h)
  | some x =>
    obtain ⟨ds, nd⟩ := x
    rw [hO] at t5
    obtain ⟨q1, q2, q3, q4, q13, q20⟩ := t5
    refine SimRun.bind_flat (leaf_spec V X hl hlf q2 (big t3) t1 q3 q13 q20 t23 q1) (fun u o c' hu _ => ?_)
    obtain ⟨u3, u4, u5, u1⟩ := hu
    have mu := t3.trans (sub _ (by simp) u4)
    rcases o with _ | la
    · exact (simPure _ (Steps.refl u) ⟨t2.trans u3 hid (by decide), mu, costMono (costAdd t4 (costAdd u5 (costSteps 0 0))) (by omega) (by omega), u1⟩).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨u1, hin, u20, u21, u23, u24⟩ := u1
    have n0 : A0 u nd := by
      have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → u.getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        u4 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> omega)
      exact ⟨(mq _ (by omega) (by omega)).trans q4.1, (mq _ (by omega) (by omega)).trans q4.2.1, (mq _ (by omega) (by omega)).trans q4.2.2.1, q4.2.2.2⟩
    have u27 : u.getReg .x27 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l)) := (u3 .x27 (by decide)).trans t27
    refine (tail_spec V (big mu) hl (t1.keep u3 (by decide)) u1 hin u20 u21 u23 u24 n0 u27).conseq le_rfl ?_
    rintro v o k ⟨r, rfl, v1, v2, v3, v4⟩ _
    exact ⟨(t2.trans u3 hid (by decide)).trans v2 hid hid, mu.trans (sub _ (by simp [tlRng, vfHashBufRange]) v3), costMono (costAdd t4 (costAdd u5 v4)) (by omega) (by omega), v1⟩

/-! ### All layers -/

/-- Compressions, steps, and own cycles of layers `l` to `l + n`. -/
def blks : Nat → Nat → Nat
  | 0, l => htV l + 11 + if l = 3 then 2 else 0
  | n + 1, l => htV l + 11 + (if l = 3 then 2 else 0) + blks n (l + 1)

def layStp : Nat → Nat → Nat
  | 0, l => 14232 + 28 * htV l + if l = 3 then 210 else 0
  | n + 1, l => 14232 + 28 * htV l + (if l = 3 then 210 else 0) + layStp n (l + 1)

def layCyc : Nat → Nat → Nat
  | 0, l => 2765 + WDp.unrankCycles l + 28 * htV l + if l = 3 then 210 else 0
  | n + 1, l => 2765 + WDp.unrankCycles l + 28 * htV l + (if l = 3 then 210 else 0) + layCyc n (l + 1)

theorem layers_spec (V : Env s0 gd p authTop) (X : FoldV) : ∀ (n l : Nat) (msg : Node × Node) (s : MachineState), l + n = 3 → Fr s0 s → s.pc = pcv 4 →
    s.getReg .x2 = 0x2000#64 → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 →
    s.getReg .x8 = BitVec.ofNat 64 l → s.getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * (l % 2)) →
    s.getReg .x18 = BitVec.ofNat 64 (prevTree l gd.pos) →
    s.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) → MsgAt s msg →
    s.getReg .x27 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l)) →
    SimRun verifyImage s (layersM gd.pos p (pkSumIn s0) authTop n l msg) (layStp n l) (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside rng s t ∧
      Cost c (layCyc n l) (blks n l) ∧ match o with
      | none => t.pc = 0xffc#64
      | some pk => t.pc = VF_PC_vf_end ∧ t.getReg .x10 = pk.extractLsb' 0 64 ∧ t.getReg .x11 = pk.extractLsb' 64 64) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  intro n
  induction n with
  | zero =>
    intro l msg s hn hF hpc hx2 hx3 hx4 hx8 hx9 hx18 hx23 hm h27
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V X (by omega) hF hpc hx2 hx3 hx4 hx8 hx9 hx18 hx23 hm h27) (m₂ := 0) (fun t o c ht _ => ?_)).conseq (by unfold layStp; omega) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by unfold layCyc; omega) le_rfl, t4⟩
    · rcases t4 with ⟨h, _⟩ | ⟨_, q1, q2, q3⟩
      · omega
      · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by unfold layCyc; omega) le_rfl, q1, q2, q3⟩
  | succ n ih =>
    intro l msg s hn hF hpc hx2 hx3 hx4 hx8 hx9 hx18 hx23 hm h27
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V X (by omega) hF hpc hx2 hx3 hx4 hx8 hx9 hx18 hx23 hm h27) (m₂ := layStp n (l + 1)) (fun t o c ht _ => ?_)).conseq (by rw [layStp]) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact (simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by unfold layCyc; omega) (by unfold blks; omega), t4⟩).conseq (by omega) (fun _ _ _ h _ => h)
    · rcases t4 with ⟨_, q1, q2, q9, q18, q23, q3, q27⟩ | ⟨h, _⟩
      swap
      · omega
      have hFt : Fr s0 t := hF.step t2 (by simp)
      refine (ih (l + 1) m t (by omega) hFt q1 ((t1 .x2 (by decide)).trans hx2) ((t1 .x3 (by decide)).trans hx3) ((t1 .x4 (by decide)).trans hx4) q2 q9 q18 q23 q3 q27).conseq le_rfl ?_
      rintro u o c' ⟨u1, u2, u3, u4⟩ _
      exact ⟨t1.trans u1 hid hid, t2.trans u2, costMono (costAdd t3 u3) (by rw [layCyc]) le_rfl, u4⟩

/-! ### Entry and exit -/

theorem entry {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hx2 : s0.getReg .x2 = 0x2000#64)
    (hgp : s0.getReg .x3 = 0x1000#64) (htp : s0.getReg .x4 = 0x1000000#64)
    (hpos : s0.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.nat)
    (hri : RootInput s0 msg) (hx14 : s0.getReg .x14 = 0#64)
    (hx27 : s0.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog)) (hhi1 : nodeHiBit msg.1 = 0) (hhi2 : nodeHiBit msg.2 = 0) :
    ∃ t, Steps verifyImage s0 4 4 t ∧ t.pc = pcv 4 ∧ t.getReg .x8 = BitVec.ofNat 64 0 ∧
      t.getReg .x9 = BitVec.ofNat 64 (0xfffc00 + 64 * (0 % 2)) ∧
      t.getReg .x18 = BitVec.ofNat 64 (prevTree 0 gd.pos) ∧
      t.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff 0)) ∧
      MsgAt t msg ∧ t.getReg .x27 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) ∧
      RegsPreserved [.x8, .x9, .x18, .x23] s0 t ∧ Fr s0 t := by
  have aP : (0x1000#64 : Word) + 224#64 = ADDR_POS := rfl
  have s1 := stp b0 (by decide) s0 hpc (by
    simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, aP, and_true]; decide)
  have r1 : RegsPreserved [.x8, .x9, .x18, .x23] s0 (b0.res.toState s0) := SymState.regsPreserved rfl s0 _
  have m1 : ∀ a, (b0.res.toState s0).getMem a = s0.getMem a := SymState.memEq_of_nil rfl s0 _
  have hslot : mnodeA (laySlot gd.pos 0) = 0x30a0 + 32 * gd.pos.uLog := by simp only [laySlot, mnodeA]
  refine ⟨_, s1, rfl, rfl, ?_, ?_, ?_,
    ⟨⟨(m1 _).trans hri.1, (m1 _).trans hri.2.1, (m1 _).trans hri.2.2.1, (m1 _).trans hri.2.2.2⟩,
     (r1 .x14 (by decide)).trans hx14, hhi1, hhi2⟩,
    by rw [hslot, r1 .x27 (by decide), hx27], r1, fun a _ => m1 a⟩
  · simp only [Result.toState, SymState.toState_getReg, b0.res, RegFile.get, E.eval, BinOp.eval, htp]; rfl
  · simp only [Result.toState, SymState.toState_getReg, b0.res, RegFile.get, E.eval, BinOp.eval, hgp, aP, hpos]; rfl
  · simp only [Result.toState, SymState.toState_getReg, b0.res, RegFile.get, E.eval, BinOp.eval, hx2]; decide

/-- The whole routine: four layers plus `pk_chainV`. Ends at `VF_PC_vf_end` with `pk` in `x10`/`x11`, or `0xffc` on failure. -/
theorem run_spec (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify)
    (hx2 : s0.getReg .x2 = 0x2000#64) (hgp : s0.getReg .x3 = 0x1000#64) (htp : s0.getReg .x4 = 0x1000000#64)
    (hri : RootInput s0 msg) (hx14 : s0.getReg .x14 = 0#64)
    (hx27 : s0.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog)) (hhi1 : nodeHiBit msg.1 = 0) (hhi2 : nodeHiBit msg.2 = 0) :
    SimRun verifyImage s0 (layersM gd.pos p (pkSumIn s0) authTop 3 0 msg) 109800 (fun t r c =>
      (RegsPreserved allClob s0 t ∧ MemEqOutside rng s0 t) ∧ Cost c 106000 1740 ∧
      match r with
      | none => t.pc = 0xffc#64
      | some pk => t.pc = VF_PC_vf_end ∧ t.getReg .x10 = pk.extractLsb' 0 64 ∧ t.getReg .x11 = pk.extractLsb' 64 64) := by
  have X : FoldV := ⟨runFoldLow_VF, runFoldHigh_VF, foldBuf_VF, foldOk_VF⟩
  obtain ⟨u, s1, u1, u3, u9, u18, u23, u4, u27, u6, u7⟩ := entry (gd := gd) hpc hx2 hgp htp V.dig.pos hri hx14 hx27 hhi1 hhi2
  have h := simPre s1 (layers_spec V X 3 0 msg u rfl u7 u1 ((u6 .x2 (by decide)).trans hx2) ((u6 .x3 (by decide)).trans hgp) ((u6 .x4 (by decide)).trans htp) u3 u9 u18 u23 u4 u27)
    (Q := fun t o c => RegsPreserved allClob u t ∧ MemEqOutside rng u t ∧ Cost c 106000 1740 ∧
      match o with
      | none => t.pc = 0xffc#64
      | some pk => t.pc = VF_PC_vf_end ∧ t.getReg .x10 = pk.extractLsb' 0 64 ∧ t.getReg .x11 = pk.extractLsb' 64 64)
    (fun t o c ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, costMono (costAdd (costSteps _ _) h3) (by decide) (by decide), h4⟩)
  refine h.conseq (by decide) (fun t o c ⟨t1, t2, t3, t4⟩ _ => ?_)
  refine ⟨⟨(u6.mono (by decide)).trans t1 (fun _ h => h) (fun _ h => h), u7.trans t2⟩, t3, t4⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer

end -- HtVerRun

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.Specs

/-- `ht_verify` interface (`HtSpec`). -/
theorem htVerify_iface : HtSpec := fun s gd p authTop msg hpc hx2 hgp htp hp htop hro hsig hgd hsl hat hdp hz48 hz56 hz1378 hri hx14 hx27 hhi1 hhi2 => by
  exact HtVer.run_spec ⟨hp, hro, hsig, hgd, hsl, hat, htop, hdp, hz48, hz56, hz1378⟩ hpc hx2 hgp htp hri hx14 hx27 hhi1 hhi2

end ShrincsGolfCandidate.S2769.Machine
