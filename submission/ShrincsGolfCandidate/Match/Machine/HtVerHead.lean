-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf


namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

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

shrincs_block b16 := symRun { noAlias := true } (sl 16 44) (pcv 16) 60
shrincs_block b65 := symRun { noAlias := true } (sl 60 7) (pcv 60) 60
shrincs_block b72 := symRun { noAlias := true } (sl 67 2) (pcv 67) 60
theorem hi_ltk {V : Nat} (k : Nat) (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> k).ult 135#64 = decide (V < 135 * 2 ^ (64 + k)) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), show (135#64 : Word).toNat = 135 from rfl]
  refine decide_eq_decide.2 ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), pow_add]

shrincs_block b89 := symRun { noAlias := true } (sl 84 2) (pcv 84) 60

theorem rad_check {s : MachineState} {l V : Nat} (hV : V < 2 ^ 128) (hpc : s.pc = pcv 84)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (V / 2 ^ 64) >>> 56) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = (if V < LEAF_RADIX l then pcv 86 else pcv 219) ∧ RegsPreserved [.x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := stp b89 (by decide) s hpc (by simp [Result.obligs, b89.res, Oblig.all])
  refine ⟨_, st, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  change (if (!BitVec.ult (s.getReg .x28) 135#64) = true then pcv 219 else pcv 86) = _
  rw [h28, hi_ltk 56 hV, show 135 * 2 ^ (64 + 56) = LEAF_RADIX l from rfl]
  by_cases h : V < LEAF_RADIX l
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

shrincs_block b74 := symRun { noAlias := true } (sl 69 15) (pcv 69) 60
shrincs_block b91 := symRun { noAlias := true } (sl 86 3) (pcv 86) 60
shrincs_block bAuth := symRun { noAlias := true } ((helperWords.drop 37).take 4) 0x26a4#64 60
shrincs_block b94 := symRun { noAlias := true } (sl 89 2) (pcv 89) 60


theorem hdr_wots (l lf ctr : Nat) (a b : Node) (hl : l < 16) (hlf : lf < 4096) (hc : ctr < 2 ^ 24) :
    (((((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 lf <<< 12)) ||| (BitVec.ofNat 64 ctr <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit a) <<< 48)) |||
        (BitVec.ofNat 64 (nodeHiBit b) <<< 49)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  have h1 := nodeHiBit_lt2 a
  have h2 := nodeHiBit_lt2 b
  rw [bv_or_shift_eq_add (a := 4) (by decide) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

theorem tree_shr (q : HTPos) (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 q.nat >>> ((BitVec.ofNat 64 (htHeight l) + BitVec.ofNat 64 (htBitOffset l)).toNat % 64) = BitVec.ofNat 64 (htTree l q.nat) := by
  have h := posNat_lt q
  rw [show (BitVec.ofNat 64 (htHeight l) + BitVec.ofNat 64 (htBitOffset l)).toNat % 64 = htBitOffset l + htHeight l by interval_cases l <;> decide,
    bv_shr_ofNat_eq _ _ (by omega)]
  rfl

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


abbrev headClob : List Reg := callerClob ++ [.x9, .x18, .x19]

def ctrAt (sg : ParsedSig) (l : Nat) : Nat := if h : l < 4 then sg.ctr ⟨l, h⟩ else 0

theorem sp_word (a : Nat) : BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 a = BitVec.ofNat 64 (spn s0 + a) := bv_ofNat_add _ _

theorem head_hash (V : Env s0 gd p authTop) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 16)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (h1 : NdA s (spn s0 + 104) msg.1) (h2 : NdA s (spn s0 + 128) msg.2) :
    SimRun verifyImage s (hQuery (wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2)) 53 (fun t a c =>
      t.pc = pcv 60 ∧ HoutAt t a ∧ LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ t.getReg .x12 = BitVec.ofNat 64 0x1040 ∧ RegsPreserved headClob s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 52 1) := by
  have hsp := V.spn_spec
  have hctr : ctrAt p l < 2 ^ 24 := by
    unfold ctrAt; rw [dif_pos hl]; exact lt_of_lt_of_le (V.enc.1 ⟨l, hl⟩) (small_consts l hl).2.2.2.1
  obtain ⟨_, _, _, _, _, hN, _⟩ := htL_le l hl
  have hlf : gd.pos.leafAt l < 1024 := by
    have : gd.pos.leafAt l < htN l := by
      interval_cases l
      exacts [gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt]
    omega
  have k7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have k3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have a0 : BitVec.ofNat 64 l <<< 7 + 16775792#64 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := by interval_cases l <;> rfl
  have a2 : BitVec.ofNat 64 l <<< 7 + 16775808#64 = BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * 2) := by interval_cases l <;> rfl
  have aL : BitVec.ofNat 64 l <<< 3 + 4328#64 = BitVec.ofNat 64 (0x10e8 + 8 * l) := by interval_cases l <;> rfl
  have aC : BitVec.ofNat 64 l <<< 3 + 4208#64 = BitVec.ofNat 64 (0x1070 + 8 * l) := by interval_cases l <;> rfl
  have g0 := V.row hF hl 0 (by decide)
  have g2 := V.row hF hl 2 (by decide)
  have gP : s.getMem 4320#64 = BitVec.ofNat 64 gd.pos.nat := (V.get hF 0x10e0 (by unfold Saf; omega)).trans V.dig.pos
  have gL : s.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    rw [V.get hF _ (by unfold Saf; omega), ← V.dig.leaf l hl]
    exact congrArg _ (by interval_cases l <;> rfl)
  have gC : s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (ctrAt p l) := by
    rw [V.get hF _ (by unfold Saf; omega)]
    have h := V.enc.1 ⟨l,hl⟩
    change p.ctr ⟨l,hl⟩ < 1 at h
    rw [ctrAt, dif_pos hl, show p.ctr ⟨l,hl⟩ = 0 by omega]
    exact V.sig.zeroCtr l hl
  have vv : ∀ n, n % 8 = 0 → n + 8 ≤ 0x1000000 → accessValid (BitVec.ofNat 64 n) 8 = true := fun n => ofNat_valid
  have o104 := sp_word (s0 := s0) 104; have o112 := sp_word (s0 := s0) 112; have o120 := sp_word (s0 := s0) 120
  have o128 := sp_word (s0 := s0) 128; have o136 := sp_word (s0 := s0) 136; have o144 := sp_word (s0 := s0) 144
  have ne : ∀ k < 160, ∀ n < 0x200000, BitVec.ofNat 64 (spn s0 + k) ≠ BitVec.ofNat 64 n := fun k hk n hn => ofNat_ne (by omega) (by omega) (by omega)
  have n1 : s.getMem (BitVec.ofNat 64 (spn s0 + 104)) = nodeLo0 msg.1 := h1.1
  have n2 : s.getMem (BitVec.ofNat 64 (spn s0 + 112)) = nodeLo1 msg.1 := h1.2.1
  have n3 : s.getMem (BitVec.ofNat 64 (spn s0 + 120)) = BitVec.ofNat 64 (nodeHiBit msg.1) := h1.2.2
  have n4 : s.getMem (BitVec.ofNat 64 (spn s0 + 128)) = nodeLo0 msg.2 := h2.1
  have n5 : s.getMem (BitVec.ofNat 64 (spn s0 + 136)) = nodeLo1 msg.2 := h2.2.1
  have n6 : s.getMem (BitVec.ofNat 64 (spn s0 + 144)) = BitVec.ofNat 64 (nodeHiBit msg.2) := h2.2.2
  have vs : ∀ k, k % 8 = 0 → k + 8 ≤ 160 → accessValid (BitVec.ofNat 64 (spn s0 + k)) 8 = true := fun k _ _ => ofNat_valid (by omega) (by omega)
  have s1 := stp b16 (by decide) s hpc (by
    simp only [Result.obligs, b16.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx2, hx8, k7, k3, a0, a2, aL, aC, o104, o112, o120, o128, o136, o144]
    exact ⟨ne 136 (by decide) 4096 (by decide), ne 136 (by decide) 4104 (by decide), vs 136 (by decide) (by decide), ne 128 (by decide) 4096 (by decide), ne 128 (by decide) 4104 (by decide), vs 128 (by decide) (by decide),
      ne 112 (by decide) 4096 (by decide), ne 112 (by decide) 4104 (by decide), vs 112 (by decide) (by decide), ne 104 (by decide) 4096 (by decide), ne 104 (by decide) 4104 (by decide), vs 104 (by decide) (by decide),
      vs 144 (by decide) (by decide), vs 120 (by decide) (by decide), vv _ (by omega) (by omega), vv _ (by omega) (by omega), vv _ (by omega) (by omega),
      vv _ (by omega) (by omega)⟩)
  have r1 : RegsPreserved headClob s (b16.res.toState s) := SymState.regsPreserved rfl s _
  have u9 : (b16.res.toState s).getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := by
    simp only [Result.toState, SymState.toState_getReg, b16.res, RegFile.get, E.eval, BinOp.eval, hx8, k7, a0]
  have u18 : (b16.res.toState s).getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    rw [← tree_shr gd.pos l hl]
    simp only [Result.toState, SymState.toState_getReg, b16.res, RegFile.get, E.eval, BinOp.eval, hx8, k7, a0, a2, gP, g2]
    rw [show s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l)) = BitVec.ofNat 64 (htHeight l) from g0]
    rfl
  have u19 : (b16.res.toState s).getReg .x19 = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    simp only [Result.toState, SymState.toState_getReg, b16.res, RegFile.get, E.eval, BinOp.eval, hx8, k3, aL, gL]
  have w0 : (b16.res.toState s).getMem 4096#64 = BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (gd.pos.leafAt l % 4096) * 2 ^ 12 + (ctrAt p l % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49) := by
    rw [← hdr_wots l _ _ msg.1 msg.2 (by omega) (by omega) hctr]
    simp [Result.toState, SymState.toState_getMem, b16.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2, hx8, k3, aL, gL, aC, gC, o120, n3, o144, n6]
  have wm : (b16.res.toState s).getMem 4104#64 = BitVec.ofNat 64 (htTree l gd.pos.nat) ∧ (b16.res.toState s).getMem 4112#64 = nodeLo0 msg.1 ∧
      (b16.res.toState s).getMem 4120#64 = nodeLo1 msg.1 ∧ (b16.res.toState s).getMem 4128#64 = nodeLo0 msg.2 ∧ (b16.res.toState s).getMem 4136#64 = nodeLo1 msg.2 := by
    refine ⟨u18 ▸ ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Result.toState, SymState.toState_getReg, SymState.toState_getMem, b16.res, memEval, RegFile.get, Addr.eval, E.eval, BinOp.eval, hx2, o104, o112, o128, o136, n1, n2, n4, n5]
  have m1 : MemEqOutside [(0x1000, 0x1060)] s (b16.res.toState s) := fun a ha => by
    have h := ha (0x1000, 0x1060) (by simp)
    apply memEval_eq_of_ne
    simp only [b16.res, List.forall_mem_cons, Addr.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have u6 : (b16.res.toState s).getReg .x6 = 0x1000#64 := rfl
  have u1 : (b16.res.toState s).getReg .x1 = pcv 60 := rfl
  have u2 : (b16.res.toState s).getReg .x2 = BitVec.ofNat 64 (spn s0) := hx2
  have u8 : (b16.res.toState s).getReg .x8 = BitVec.ofNat 64 l := hx8
  have p1 : (b16.res.toState s).pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 11) := rfl
  generalize b16.res.toState s = u at *
  have hh := hashTail11_spec (s := u) (q := wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2) p1 u6 (fun w w10 w11 wme w48 w56 => by
    unfold wireHWots
    apply hashInput_eq_mkQuery w (BitVec.ofNat 64 0x1000) 1 (by decide) _ w10 w11 (by decide) (by decide)
    intro j hj
    obtain ⟨w1, w2, w3, w4, w5⟩ := wm
    rw [bv_ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (wme _ (by decide) (by decide)).trans w0
    · exact (wme _ (by decide) (by decide)).trans w1
    · exact (wme _ (by decide) (by decide)).trans w2
    · exact (wme _ (by decide) (by decide)).trans w3
    · exact (wme _ (by decide) (by decide)).trans w4
    · exact (wme _ (by decide) (by decide)).trans w5
    · exact w48
    · exact w56) (mkQuery_blocks 1 (by decide) _)
  refine (simPre s1 hh (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t a c ⟨h1, h2, h12, h3, h4, h5, h6⟩
  exact ⟨by rw [h1, u1]; decide, h2,
    ⟨(h3 .x2 (by decide)).trans u2, (h3 .x8 (by decide)).trans u8, (h3 .x9 (by decide)).trans u9,
      (h3 .x18 (by decide)).trans u18, (h3 .x19 (by decide)).trans u19⟩,
    h12, r1.trans h3 (fun _ h => h) (by decide),
    m1.trans h4, costMono (costAdd (costSteps _ _) ⟨h5, le_of_eq h6⟩) (by decide) (by decide)⟩


def A0 (t : MachineState) (nd : Node) : Prop := t.getMem (BitVec.ofNat 64 0x1360) = nodeLo0 nd ∧ t.getMem (BitVec.ofNat 64 0x1368) = nodeLo1 nd ∧
  t.getMem 0x1370#64 = 1#64 ∧ t.getMem 0x1378#64 = 0#64 ∧ nodeHiBit nd = 0

theorem node_words {V : Nat} (h : V < 2 ^ 128) : nodeLo0 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V % 2 ^ 64) ∧ nodeLo1 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 V) = 0 := by
  have hn : (BitVec.ofNat 129 V).toNat = V := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [nodeLo0, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mod_mod]
  · rw [nodeLo1, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, BitVec.getLsbD, Nat.testBit_lt_two_pow (by rw [hn]; omega)]; rfl

theorem hi_lt {V : Nat} (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> 56).ult 135#64 = decide (V < MERKLE_RADIX) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (135#64 : Word).toNat = 135 from rfl, show MERKLE_RADIX = 135 * 2 ^ 120 from rfl]
  refine decide_eq_decide.2 ?_
  omega

theorem auth_store {z : MachineState} {nd : Node} (hp : z.pc = pcv 86)
    (hz : z.getReg .x5 = 0x1000#64) (h0 : z.getReg .x30 = nodeLo0 nd)
    (h1 : z.getReg .x31 = nodeLo1 nd) (hh : nodeHiBit nd = 0) :
    ∃ y, Steps verifyImage z 9 9 y ∧ y.pc = VF_PC_unrank_wots ∧ y.getReg .x1 = pcv 91 ∧
      y.getReg .x10 = z.getReg .x9 ∧ y.getReg .x11 = z.getReg .x11 ∧ y.getReg .x12 = z.getReg .x12 ∧
      RegsPreserved callerClob z y ∧ MemEqOutside [(0x1360,0x1380)] z y ∧ A0 y nd := by
  have st := stp b91 (by decide) z hp (by
    simp only [Result.obligs, b91.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hz]
    decide)
  let u := b91.res.toState z
  have hu : u.getReg .x5 = 0x1000#64 := hz
  have su := symRun_sound bAuth (CodeAt.sub codeAt_helpers 37 4 (by rw [helperWords_length]; decide)) u rfl (by
    simp only [Result.obligs, bAuth.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu]
    decide)
  let v := bAuth.res.toState u
  have sv := stp b94 (by decide) v rfl trivial
  have r : RegsPreserved callerClob z u := SymState.regsPreserved rfl z _
  have ru : RegsPreserved callerClob u v := SymState.regsPreserved rfl u _
  have rv : RegsPreserved callerClob v (b94.res.toState v) := SymState.regsPreserved rfl v _
  have idr : ∀ x ∈ callerClob, x ∈ callerClob := fun _ h => h
  refine ⟨_, (st.trans su).trans sv, rfl, rfl, rfl, rfl, rfl,
    (r.trans ru idr idr).trans rv idr idr, ?_, ?_⟩
  · intro a ha
    have H := ha (0x1360,0x1380) (by simp)
    change v.getMem a = z.getMem a
    refine Eq.trans (b := u.getMem a) ?_ ?_ <;> apply memEval_eq_of_ne
    · simp only [bAuth.res, List.forall_mem_cons, Addr.eval, E.eval, hu]
      refine ⟨?_, ?_, by simp⟩ <;> (rintro rfl; revert H; decide)
    · simp only [b91.res, List.forall_mem_cons, Addr.eval, E.eval, hz]
      refine ⟨?_, ?_, by simp⟩ <;> (rintro rfl; revert H; decide)
  · change A0 v nd
    refine ⟨?_, ?_, ?_, ?_, hh⟩ <;>
      simp [v, Result.toState, SymState.toState_getMem, bAuth.res, memEval, Addr.eval, E.eval, hu] <;>
      simp [u, Result.toState, SymState.toState_getMem, b91.res, memEval, Addr.eval, E.eval, hz, h0, h1]

def headO (sg : ParsedSig) (l : Nat) (a : BitVec 256) : Option (List Nat × Node) :=
  match decodeHWots l a with
  | none => none
  | some (ds, c) => match auth0Join l (sg.carried l) c with
    | none => none
    | some nd => some (ds, nd)

abbrev hdRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (spn s0 - 48, spn s0)]

theorem head_ans (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {a : BitVec 256} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 60) (hA : HoutAt s a)
    (hR : LR s0 l tree lf s) (hx12 : s.getReg .x12 = BitVec.ofNat 64 0x1040) :
    ∃ t n cyc, n ≤ 10861 ∧ cyc ≤ (798 + 37 * htL l + 27 * htV l) ∧ Steps verifyImage s n cyc t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (hdRng s0) s t ∧
      match headO p l a with
      | none => t.pc = pcv 219
      | some (ds, nd) => t.pc = pcv 91 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd := by
  have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
  have hsp := V.spn_spec
  obtain ⟨c1, c2, c3, _, _, c6⟩ := small_consts l hl
  have hNp := nHtx_pos l
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have s1 := stp b65 (by decide) s hpc (by
    simp only [Result.obligs, b65.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, hx12, and_true]
    exact ⟨hval 11 (by decide), hval 10 (by decide), hval 9 (by decide), by decide, by decide, by decide⟩)
  have r1 : RegsPreserved callerClob s (b65.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b65.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u10 : (b65.res.toState s).getReg .x10 = a.extractLsb' 0 64 := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, hx12]; simpa using hA 0 (by decide)
  have u11 : (b65.res.toState s).getReg .x11 = a.extractLsb' 64 64 := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hx12]; exact hA 1 (by decide)
  have u12 : (b65.res.toState s).getReg .x12 = a.extractLsb' 128 64 := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hx12]; exact hA 2 (by decide)
  have u13 : (b65.res.toState s).getReg .x13 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 9 (by decide)
  have u14 : (b65.res.toState s).getReg .x14 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 10 (by decide)
  have u15 : (b65.res.toState s).getReg .x15 = BitVec.ofNat 64 (htBarrettM l) := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 11 (by decide)
  have p1 : (b65.res.toState s).pc = VF_PC_divmod_144_nhtx := rfl
  have l1 : (b65.res.toState s).getReg .x1 = pcv 67 := rfl
  generalize b65.res.toState s = u at *
  obtain ⟨v, k2, y2, hk2, hy2, s2, p2, v10, v11, v12, r2, m2⟩ := divmod144_spec codeAt_VF_divmod_144_nhtx u p1 l _ _ _ u10 u11 u12 u13 u14 u15
  rw [← hWotsX_words] at v10 v11 v12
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
  have rv : RegsPreserved callerClob s v := r1.trans r2 hid (by decide)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have v9 := (rv .x9 (by decide)).trans hR.x9
  have s3 := stp b72 (by decide) v (by rw [p2, l1]; decide) (by
    simp only [Result.obligs, b72.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]; exact hval 8 (by decide))
  have p3 : (b72.res.toState v).pc = if Q < K_HIT_144 * htCarryT l then pcv 69 else pcv 219 := by
    simp only [Result.toState, SymState.toState_pc, b72.res, E.eval, BinOp.eval, CmpOp.eval, v9, v10, mv]
    rw [show s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 64#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) from hrow 8 (by decide), bv_uge_eq,
      bv_ofNat_toNat_of_lt c1, bv_ofNat_toNat_of_lt hQ]
    simp only [decide_eq_true_eq]
    by_cases h : Q < K_HIT_144 * htCarryT l
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
  have r3 : RegsPreserved callerClob s (b72.res.toState v) := rv.trans (SymState.regsPreserved (clob := callerClob) rfl v _) hid hid
  have m3 : ∀ a, (b72.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have w10 : (b72.res.toState v).getReg .x10 = BitVec.ofNat 64 Q := v10
  have w11 : (b72.res.toState v).getReg .x11 = BitVec.ofNat 64 rk := by
    refine (show _ = v.getReg .x11 from rfl).trans (v11.trans ?_)
    apply BitVec.eq_of_toNat_eq; simp
  have w12 : (b72.res.toState v).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := v12
  have s123 := (s1.trans s2).trans s3
  generalize b72.res.toState v = w at *
  by_cases h1 : Q < K_HIT_144 * htCarryT l
  swap
  · rw [if_neg h1] at p3
    simp only [if_neg h1]
    exact ⟨w, _, _, by change 7 + k2 + 2 ≤ _; omega, by change 7 + y2 + 2 ≤ _; omega, s123, r3, fun a _ => m3 a, p3⟩
  rw [if_pos h1] at p3
  simp only [if_pos h1]
  have hcl : Q % htCarryT l < htCarryT l := Nat.mod_lt _ c3
  have hrem : p.carried l < htAuth0HiRadix l * 2 ^ 105 := by
    rw [ParsedSig.carried, dif_pos hl]
    exact V.enc.2.2.2.1 ⟨l, hl⟩
  have hfit := carried_fit hl hrem hcl
  obtain ⟨f1, f2, -, -⟩ := u128_mul_add_merkle c2 (hcl.trans c2) hfit
  have hcar := V.sig.carried l hl
  have k4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have aR : BitVec.ofNat 64 l <<< 4 + 4256#64 = BitVec.ofNat 64 (0x10a0 + 16 * l) := by interval_cases l <;> rfl
  have aR8 : BitVec.ofNat 64 l <<< 4 + 4264#64 = BitVec.ofNat 64 (0x10a8 + 16 * l) := by interval_cases l <;> rfl
  have md : ∀ x, BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := fun x => by apply BitVec.eq_of_toNat_eq; simp
  have gR : w.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = BitVec.ofNat 64 (p.carried l % 2 ^ 64) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), md, ← hcar.1]
  have gR8 : w.getMem (BitVec.ofNat 64 (0x10a8 + 16 * l)) = BitVec.ofNat 64 (p.carried l / 2 ^ 64) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), ← hcar.2]; exact congrArg _ (by interval_cases l <;> rfl)
  have w9 := (r3 .x9 (by decide)).trans hR.x9
  have w8 := (r3 .x8 (by decide)).trans hR.x8
  have gT : w.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 48#64) = BitVec.ofNat 64 (htCarryT l) := (m3 _).trans (hrow 6 (by decide))
  have s4 := stp b74 (by decide) w p3 (by
    simp only [Result.obligs, b74.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, w9, w8, k4, aR, aR8, and_true]
    exact ⟨ofNat_valid (by omega) (by omega), ofNat_valid (by omega) (by omega), hval 6 (by decide)⟩)
  have y30 : (b74.res.toState w).getReg .x30 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) % 2 ^ 64) := by
    rw [← f1]
    simp only [Result.toState, SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, w9, w8, w10, k4, aR, aR8, gR, gR8, gT, rv64_remu_ofNat Q _ hQ c3 c2]
  have y31 : (b74.res.toState w).getReg .x31 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) / 2 ^ 64) := by
    rw [← f2]
    simp only [Result.toState, SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, w9, w8, w10, k4, aR, aR8, gR, gR8, gT, rv64_remu_ofNat Q _ hQ c3 c2]
  have y5 : (b74.res.toState w).getReg .x5 = BitVec.ofNat 64 0x1000 := rfl
  have p4 : (b74.res.toState w).pc = pcv 84 := rfl
  have r4 : RegsPreserved callerClob s (b74.res.toState w) := r3.trans (SymState.regsPreserved (clob := callerClob) rfl w _) hid hid
  have m4 : ∀ a, (b74.res.toState w).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl w _ a).trans (m3 a)
  have c74s : b74.res.steps = 15 := rfl
  have c74c : b74.res.cycles ≤ 30 := by decide
  have y28 : (b74.res.toState w).getReg .x28 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) / 2 ^ 64) >>> 56 := by
    rw [← y31]; rfl
  obtain ⟨z, s5r, p5r, r5r, m5r⟩ := rad_check (l := l) hfit p4 y28
  have r4' : RegsPreserved callerClob s z := r4.trans r5r hid (by decide)
  have m4' : ∀ a, z.getMem a = s.getMem a := fun a => (m5r a).trans (m4 a)
  have x11 : z.getReg .x11 = BitVec.ofNat 64 rk := (r5r .x11 (by decide)).trans w11
  have x12 : z.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := (r5r .x12 (by decide)).trans w12
  have z5 : z.getReg .x5 = BitVec.ofNat 64 0x1000 := (r5r .x5 (by decide)).trans y5
  have z30 : z.getReg .x30 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) % 2 ^ 64) := (r5r .x30 (by decide)).trans y30
  have z31 : z.getReg .x31 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) / 2 ^ 64) := (r5r .x31 (by decide)).trans y31
  have s1234 := (s123.trans s4).trans s5r
  unfold auth0Join
  by_cases h2 : p.carried l * htCarryT l + Q % htCarryT l < LEAF_RADIX l
  swap
  · rw [if_neg h2] at p5r
    simp only [if_neg (show ¬ p.carried l * htCarryT l + Q % htCarryT l < LEAF_RADIX l from h2)]
    exact ⟨z, _, _, by change 7 + k2 + 2 + 15 + 2 ≤ _; omega, by change 7 + y2 + 2 + b74.res.cycles + 2 ≤ _; omega, s1234, r4', fun a _ => m4' a, p5r⟩
  rw [if_pos h2] at p5r
  simp only [if_pos (show p.carried l * htCarryT l + Q % htCarryT l < LEAF_RADIX l from h2)]
  obtain ⟨d0, d1, d2⟩ := node_words hfit
  obtain ⟨y,s5,p5,l5,y10,y11,y12,r5',m5',n5⟩ :=
    auth_store p5r z5 (z30.trans d0.symm) (z31.trans d1.symm) d2
  have r5 := r4'.trans r5' hid hid
  have m5 : MemEqOutside [(0x1360,0x1380)] s y := fun a ha => (m5' a ha).trans (m4' a)
  have x10 := y10.trans ((r4' .x9 (by decide)).trans hR.x9)
  have x11' := y11.trans x11
  have x12' := y12.trans x12
  have x2 := (r5 .x2 (by decide)).trans hR.x2
  have s15 := s1234.trans s5
  have hFy : Fr s0 y := hF.step m5 (by simp)
  have x2n : (y.getReg .x2).toNat = spn s0 := by rw [x2, bv_ofNat_toNat_of_lt (by omega)]
  have hL := (htL_le l hl).1
  obtain ⟨t, k6, y6, hk6, hy6, s6, ⟨p6, r6, m6⟩, D⟩ := verify_unrank y p5 ⟨l,hl⟩ rk hrk
    (V.rodata hFy) (by rw [x2n]; unfold RO_FOLD_ODD; omega)
    ⟨by rw [x2n]; omega, by rw [x2n]; omega, by rw [x2n]; unfold MEMORY_BYTES; omega⟩ x10 x11' x12'
  have hst : stk y 48 = (spn s0 - 48, spn s0) := by unfold stk; rw [x2n]
  rw [hst] at m6
  refine ⟨t, _, _, ?_, ?_, s15.trans s6, r5.trans r6 hid hid, fun a ha => ?_, p6.trans (by rw [l5]; decide), Bud.unrankWots_ok hl hrk, D, ?_⟩
  · change 7 + k2 + 2 + 15 + 2 + 9 + k6 ≤ _; omega
  · change y6 ≤ 708 + 37 * htL l + 27 * htV l at hy6
    change 7 + y2 + 2 + b74.res.cycles + 2 + 9 + y6 ≤ _; omega
  · have q1 := ha (0x1260, 0x1310) (by simp)
    have q2 := ha (spn s0 - 48, spn s0) (by simp)
    rw [m6 a (by intro r hr; simp at hr; rcases hr with rfl | rfl
                 · simp only at q1 ⊢; omega
                 · exact q2), m5 a fun r hr => ha r (by simp at hr; simp [hr])]
  · have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → t.getMem (BitVec.ofNat 64 n) = y.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
      m6 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega)
    exact ⟨(mq _ (by omega) (by omega)).trans n5.1, (mq _ (by omega) (by omega)).trans n5.2.1, (mq _ (by omega) (by omega)).trans n5.2.2.1, (mq _ (by omega) (by omega)).trans n5.2.2.2.1, n5.2.2.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
