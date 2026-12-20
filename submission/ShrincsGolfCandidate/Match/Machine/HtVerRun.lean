-- Grouped 2026-12-19 by Kasimir. Keep the original proof sections together for the opening table archive.
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf
import ShrincsGolfCandidate.Match.Machine.HtVerPath
import ShrincsGolfCandidate.Match.Machine.FtsVerLevel
import ShrincsGolfCandidate.Match.Machine.PkWords
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.FoldImg

section
-- Modified 2026-12-18 by Kasimir. Verify the 448-step clipped row and use paired middle ranks.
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

/-! # `ht_verify`: counter hash, digits and lowest path node of one layer -/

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

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

shrincs_block b16 := symRun { noAlias := true } (sl 16 48) (pcv 16) 60
shrincs_block b65 := symRun { noAlias := true } (sl 65 7) (pcv 65) 60
shrincs_block b72 := symRun { noAlias := true } (sl 72 2) (pcv 72) 60
theorem hi_ltk {V : Nat} (k : Nat) (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> k).ult 135#64 = decide (V < 135 * 2 ^ (64 + k)) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), show (135#64 : Word).toNat = 135 from rfl]
  refine decide_eq_decide.2 ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), pow_add]

shrincs_block b89 := symRun { noAlias := true } (sl 89 2) (pcv 89) 60

theorem rad_check {s : MachineState} {l V : Nat} (hV : V < 2 ^ 128) (hpc : s.pc = pcv 89)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (V / 2 ^ 64) >>> 56) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = (if V < LEAF_RADIX l then pcv 91 else pcv 240) ∧ RegsPreserved [.x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := stp b89 (by decide) s hpc (by simp [Result.obligs, b89.res, Oblig.all])
  refine ⟨_, st, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  change (if (!BitVec.ult (s.getReg .x28) 135#64) = true then pcv 240 else pcv 91) = _
  rw [h28, hi_ltk 56 hV, show 135 * 2 ^ (64 + 56) = LEAF_RADIX l from rfl]
  by_cases h : V < LEAF_RADIX l
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

shrincs_block b74 := symRun { noAlias := true } (sl 74 15) (pcv 74) 60
shrincs_block b91 := symRun { noAlias := true } (sl 91 3) (pcv 91) 60
shrincs_block bAuth := symRun { noAlias := true } ((helperWords.drop 56).take 4) 0x2a9c#64 60
shrincs_block b94 := symRun { noAlias := true } (sl 94 2) (pcv 94) 60

/-! ### Numbers -/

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

/-! ### The counter hash -/

abbrev headClob : List Reg := callerClob ++ [.x9, .x18, .x19]

/-- Counter of layer `l`, as in `PairedVerify.verifyLayerM`. -/
def ctrAt (sg : ParsedSig) (l : Nat) : Nat := if h : l < 4 then sg.ctr ⟨l, h⟩ else 0

theorem sp_word (a : Nat) : BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 a = BitVec.ofNat 64 (spn s0 + a) := bv_ofNat_add _ _

theorem head_hash (V : Env s0 gd p authTop) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 16)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (h1 : NdA s (spn s0 + 104) msg.1) (h2 : NdA s (spn s0 + 128) msg.2) :
    SimRun verifyImage s (hQuery (wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2)) 49 (fun t a c =>
      t.pc = pcv 65 ∧ HoutAt t a ∧ LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ t.getReg .x12 = BitVec.ofNat 64 0x1040 ∧ RegsPreserved headClob s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 48 1) := by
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
      (b16.res.toState s).getMem 4120#64 = nodeLo1 msg.1 ∧ (b16.res.toState s).getMem 4128#64 = nodeLo0 msg.2 ∧ (b16.res.toState s).getMem 4136#64 = nodeLo1 msg.2 ∧
      (b16.res.toState s).getMem 4144#64 = 0#64 ∧ (b16.res.toState s).getMem 4152#64 = 0#64 := by
    refine ⟨u18 ▸ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Result.toState, SymState.toState_getReg, SymState.toState_getMem, b16.res, memEval, RegFile.get, Addr.eval, E.eval, BinOp.eval, hx2, o104, o112, o128, o136, n1, n2, n4, n5]
  have m1 : MemEqOutside [(0x1000, 0x1060)] s (b16.res.toState s) := fun a ha => by
    have h := ha (0x1000, 0x1060) (by simp)
    apply memEval_eq_of_ne
    simp only [b16.res, List.forall_mem_cons, Addr.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have u5 : (b16.res.toState s).getReg .x5 = 0#64 := rfl
  have u10 : (b16.res.toState s).getReg .x10 = BitVec.ofNat 64 0x1000 := rfl
  have u11 : (b16.res.toState s).getReg .x11 = BitVec.ofNat 64 (64 * 1) := rfl
  have u12 : (b16.res.toState s).getReg .x12 = ADDR_HOUT := rfl
  have u2 : (b16.res.toState s).getReg .x2 = BitVec.ofNat 64 (spn s0) := hx2
  have u8 : (b16.res.toState s).getReg .x8 = BitVec.ofNat 64 l := hx8
  have p1 : (b16.res.toState s).pc = pcv 64 := rfl
  generalize b16.res.toState s = u at *
  have hq : hashInput u = wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2 := by
    unfold wireHWots
    apply hashInput_eq_mkQuery u (BitVec.ofNat 64 0x1000) 1 (by decide) _ u10 u11 (by decide) (by decide)
    intro j hj
    obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := wm
    rw [bv_ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3, w4, w5, w6, w7]
  have hh := hash_step 64 0x1000 1 _ (by decide) (by decide) p1 u5 u10 u11 u12 (by decide) (by decide) (by decide) hq (mkQuery_blocks 1 (by decide) _)
  refine (simPre s1 hh (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t a c ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, ⟨(h3 _).trans u2, (h3 _).trans u8, (h3 _).trans u9, (h3 _).trans u18, (h3 _).trans u19⟩, (h3 _).trans u12, fun r hr => (h3 r).trans (r1 r hr),
    m1.trans h4, costMono (costAdd (costSteps _ _) h5) (by decide) (by decide)⟩

/-! ### The answer -/

/-- Sibling leaf in memory, with no bits to copy. -/
def A0 (t : MachineState) (nd : Node) : Prop := t.getMem (BitVec.ofNat 64 0x1360) = nodeLo0 nd ∧ t.getMem (BitVec.ofNat 64 0x1368) = nodeLo1 nd ∧
  t.getMem 0x1370#64 = 1#64 ∧ t.getMem 0x1378#64 = 0#64 ∧ nodeHiBit nd = 0

theorem node_words {V : Nat} (h : V < 2 ^ 128) : nodeLo0 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V % 2 ^ 64) ∧ nodeLo1 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 V) = 0 := by
  have hn : (BitVec.ofNat 129 V).toNat = V := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [nodeLo0, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mod_mod]
  · rw [nodeLo1, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, BitVec.getLsbD, Nat.testBit_lt_two_pow (by rw [hn]; omega)]; rfl

/-- The range check of the sibling leaf. -/
theorem hi_lt {V : Nat} (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> 56).ult 135#64 = decide (V < MERKLE_RADIX) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (135#64 : Word).toNat = 135 from rfl, show MERKLE_RADIX = 135 * 2 ^ 120 from rfl]
  refine decide_eq_decide.2 ?_
  omega

/-- The relocated detour gives the already complete sibling modulus one.
The next layer can use the general two-limb restoration code at this slot. -/
theorem auth_store {z : MachineState} {nd : Node} (hp : z.pc = pcv 91)
    (hz : z.getReg .x5 = 0x1000#64) (h0 : z.getReg .x30 = nodeLo0 nd)
    (h1 : z.getReg .x31 = nodeLo1 nd) (hh : nodeHiBit nd = 0) :
    ∃ y, Steps verifyImage z 9 9 y ∧ y.pc = ClipVerify.pc ∧ y.getReg .x1 = pcv 96 ∧
      y.getReg .x10 = z.getReg .x9 ∧ y.getReg .x11 = z.getReg .x11 ∧ y.getReg .x12 = z.getReg .x12 ∧
      RegsPreserved callerClob z y ∧ MemEqOutside [(0x1360,0x1380)] z y ∧ A0 y nd := by
  have st := stp b91 (by decide) z hp (by
    simp only [Result.obligs, b91.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hz]
    decide)
  let u := b91.res.toState z
  have hu : u.getReg .x5 = 0x1000#64 := hz
  have su := symRun_sound bAuth (CodeAt.sub codeAt_helpers 56 4 (by rw [helperWords_length]; decide)) u rfl (by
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

/-- Digits and sibling leaf. -/
def headO (sg : ParsedSig) (l : Nat) (a : BitVec 256) : Option (List Nat × Node) :=
  match PairedVerify.decodeHWots l a with
  | none => none
  | some (ds, c) => match auth0Join l (sg.carried l) c with
    | none => none
    | some nd => some (ds, nd)

abbrev hdRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (spn s0 - 64, spn s0)]


private theorem dual_ok {l k : Nat} (hl : l < 4) (hk : k < N_HTX l) :
    PairedVerify.WotsOK l (PairedVerify.unrankWots l k) := by
  by_cases z : l = 0
  · subst l
    let r := S54F.Row.SelectorClip.r
    have e : (fun i => (HT0.digits k).getD i 0) = r.vec (HT0.vec k) := by
      unfold HT0.digits
      funext i
      by_cases h : i < r.size
      · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using h),
          List.getElem_ofFn,S54F.Row.vec,dif_pos h]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none
          (show (List.ofFn (HT0.vec k)).length ≤ i by simpa using Nat.le_of_not_gt h),S54F.Row.vec,h]
    change (HT0.digits k).length = r.size ∧ r.Valid (fun i => (HT0.digits k).getD i 0)
    rw [e]
    exact ⟨List.length_ofFn,HT0.rank_valid k hk⟩
  simp only [PairedVerify.WotsOK, PairedVerify.unrankWots, PairedVerify.row, if_neg z]
  exact Bud.unrankWots_ok hl hk

theorem head_ans (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {a : BitVec 256} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 65) (hA : HoutAt s a)
    (hR : LR s0 l tree lf s) (hx12 : s.getReg .x12 = BitVec.ofNat 64 0x1040) :
    ∃ t n cyc, n ≤ 11117 ∧ cyc ≤ (1054 + 37 * htL l + 27 * htV l) ∧ Steps verifyImage s n cyc t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (hdRng s0) s t ∧
      match headO p l a with
      | none => t.pc = pcv 240
      | some (ds, nd) => t.pc = pcv 96 ∧ PairedVerify.WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd := by
  have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
  have hsp := V.spn_spec
  obtain ⟨c1, c2, c3, _, _, c6⟩ := small_consts l hl
  have hNp := nHtx_pos l
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  -- division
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
  have l1 : (b65.res.toState s).getReg .x1 = pcv 72 := rfl
  generalize b65.res.toState s = u at *
  obtain ⟨v, k2, y2, hk2, hy2, s2, p2, v10, v11, v12, r2, m2⟩ := divmod144_spec codeAt_VF_divmod_144_nhtx u p1 l _ _ _ u10 u11 u12 u13 u14 u15
  rw [← hWotsX_words] at v10 v11 v12
  have hX : hWotsX a < 2 ^ 144 := (a.extractLsb' 0 144).isLt
  have hQ : hWotsX a / N_HTX l < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have := Nat.mul_le_mul_right (2 ^ 64) c6
    omega)
  have hdec : hWotsX a < K_HIT_144 * htCarryT l * N_HTX l ↔ hWotsX a / N_HTX l < K_HIT_144 * htCarryT l := (Nat.div_lt_iff_lt_mul hNp).symm
  have hrk : hWotsX a % N_HTX l < N_HTX l := Nat.mod_lt _ hNp
  unfold headO PairedVerify.decodeHWots
  simp only [hdec]
  generalize hWotsX a / N_HTX l = Q at *
  generalize hWotsX a % N_HTX l = rk at *
  have rv : RegsPreserved callerClob s v := r1.trans r2 hid (by decide)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have v9 := (rv .x9 (by decide)).trans hR.x9
  -- range check
  have s3 := stp b72 (by decide) v (by rw [p2, l1]; decide) (by
    simp only [Result.obligs, b72.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]; exact hval 8 (by decide))
  have p3 : (b72.res.toState v).pc = if Q < K_HIT_144 * htCarryT l then pcv 74 else pcv 240 := by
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
  -- lowest path node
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
  have p4 : (b74.res.toState w).pc = pcv 89 := rfl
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
  -- digits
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
  obtain ⟨t, k6, y6, hk6, hy6, s6, ⟨p6, r6, m6⟩, D⟩ := ClipVerify.run clip_at y ⟨l,hl⟩ p5 rk hrk
    ⟨by rw [x2n]; omega, by rw [x2n]; omega, by rw [x2n]; unfold MEMORY_BYTES; omega⟩
    (by rw [x2n]; have h := V.spHi; unfold Mid.bookBase at h; unfold WDp.Dual.metaBase; omega)
    (Mid.Pack.data_slices (V.extra hFy)).2.1 (V.rodata hFy) x10 x11' x12'
  have hst : stk y 64 = (spn s0 - 64, spn s0) := by unfold stk; rw [x2n]
  rw [hst] at m6
  refine ⟨t, _, _, ?_, ?_, s15.trans s6, r5.trans r6 hid hid, fun a ha => ?_, p6.trans (by rw [l5]; decide), dual_ok hl hrk, D, ?_⟩
  · change 7 + k2 + 2 + 15 + 2 + 9 + k6 ≤ _; omega
  · change y6 ≤ 755 + 37 * htL l + 27 * PairedVerify.verifySteps l at hy6
    have he : PairedVerify.verifySteps l ≤ htV l + 5 := by interval_cases l <;> decide
    change 7 + y2 + 2 + b74.res.cycles + 2 + 9 + y6 ≤ _; omega
  · have q1 := ha (0x1260, 0x1310) (by simp)
    have q2 := ha (spn s0 - 64, spn s0) (by simp)
    rw [m6 a (by intro r hr; simp at hr; rcases hr with rfl | rfl
                 · simp only at q1 ⊢; omega
                 · exact q2), m5 a fun r hr => ha r (by simp at hr; simp [hr])]
  · have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → t.getMem (BitVec.ofNat 64 n) = y.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
      m6 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega)
    exact ⟨(mq _ (by omega) (by omega)).trans n5.1, (mq _ (by omega) (by omega)).trans n5.2.1, (mq _ (by omega) (by omega)).trans n5.2.2.1, (mq _ (by omega) (by omega)).trans n5.2.2.2.1, n5.2.2.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
end

section
-- Modified 2026-12-18 by Kasimir. Verify the 448-step clipped row and use paired middle ranks.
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

/-! # `ht_verify`: the climb to the top of a tree -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000

shrincs_block b174 := symRun { noAlias := true } (sl 174 2) (pcv 174) 60
shrincs_block b181 := symRun { noAlias := true } (sl 181 4) (pcv 181) 60
shrincs_block b185 := symRun { noAlias := true } (sl 185 5) (pcv 185) 60
shrincs_block b190 := symRun { noAlias := true } (sl 190 4) (pcv 190) 60
shrincs_block b194 := symRun { noAlias := true } (sl 194 12) (pcv 194) 60
shrincs_block b206 := symRun { noAlias := true } (sl 206 1) (pcv 206) 60
shrincs_block b207 := symRun { noAlias := true } (sl 207 4) (pcv 207) 60

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

/-- The loop runs while the height is below this. -/
def climbN (l : Nat) : Nat := if l = 3 then 9 else htHeight l - 1
theorem climbN_le : ∀ l < 4, climbN l ≤ 9 := by decide

/-- Where the loop is at height `k`. -/
def atPc (l k : Nat) : Word := if k < climbN l then pcv 174 else pcv 211

/-- The extra base-five digit comes from the unpacked key. -/
def keyResidue (s : MachineState) := (s.getMem 0x3530#64).toNat

def topResidue (lo hi key : Word) : Word :=
  let r := residue lo hi 2621440#64 1048576#64
  rv64_remu r 524288#64 + rv64_remu (key + 5#64 - rv64_divu r 524288#64) 5#64 * 524288#64

theorem topResidue_eq {x : Node} (hx : nodeHiBit x = 0) {k : Nat} (hk : k < 5) :
    (topResidue (nodeLo0 x) (nodeLo1 x) (BitVec.ofNat 64 k)).toNat =
      x.toNat % 524288 + (k + 5 - x.toNat / 524288 % 5) % 5 * 524288 := by
  let a := x.toNat % 2621440
  have ha : a < 2621440 := Nat.mod_lt _ (by decide)
  have he : residue (nodeLo0 x) (nodeLo1 x) 2621440#64 1048576#64 = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by omega)]
    exact residue_eq (m := 2621440) (by decide) (by decide) (Pk.noHigh hx)
  have hdiv : rv64_divu (BitVec.ofNat 64 a) 524288#64 = BitVec.ofNat 64 (a / 524288) :=
    rv64_divu_ofNat a 524288 (by omega) (by decide) (by decide)
  have hrem : rv64_remu (BitVec.ofNat 64 a) 524288#64 = BitVec.ofNat 64 (a % 524288) :=
    rv64_remu_ofNat a 524288 (by omega) (by decide) (by decide)
  rw [topResidue, he, hdiv, hrem, show (5#64 : Word) = BitVec.ofNat 64 5 from rfl, bv_ofNat_add,
    bv_ofNat_sub (by omega) (by omega), rv64_remu_ofNat _ 5 (by omega) (by decide) (by decide),
    show (524288#64 : Word) = BitVec.ofNat 64 524288 from rfl, ← BitVec.ofNat_mul, bv_ofNat_add,
    bv_ofNat_toNat_of_lt (by omega)]
  unfold a
  omega

def Sib (s : MachineState) (A : Nat) (cur sib : Node) : Prop :=
  let a := BitVec.ofNat 64 A
  let r := if A = mnodeA 36 then topResidue (nodeLo0 cur) (nodeLo1 cur) (s.getMem (a + 16#64))
    else residue (nodeLo0 cur) (nodeLo1 cur) (s.getMem (a + 16#64)) (s.getMem (a + 24#64))
  let lo := s.getMem a + r
  lo = nodeLo0 sib ∧ s.getMem (a + 8#64) + (if lo.ult r then 1#64 else 0#64) = nodeLo1 sib ∧
    nodeHiBit sib = 0

theorem slot_sib (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {j : Nat}
    (hj : j < 36) (cur : Node) (hc : nodeHiBit cur = 0) :
    Sib s (mnodeA j) cur (sibAt gd.pos p j cur) := by
  obtain ⟨hl,hh,hb⟩ := V.slots.join V.enc.2.2.2.2.2.2.1 hj (Pk.noHigh hc)
  have keep (i : Nat) (hi : i ≤ 24) : s.getMem (BitVec.ofNat 64 (mnodeA j) + BitVec.ofNat 64 i) =
      s0.getMem (BitVec.ofNat 64 (mnodeA j + i)) := by
    rw [bv_ofNat_add]
    exact V.get hF _ (by unfold Saf mnodeA; omega)
  simp only [Sib, if_neg (show mnodeA j ≠ mnodeA 36 by unfold mnodeA; omega)]
  rw [keep 8 (by decide), keep 16 (by decide), keep 24 (by decide), V.get hF _ (by unfold Saf mnodeA; omega)]
  exact ⟨hl, hh, Machine.HtVer.slot_hi (nodeHiBit_lt2 _) hb⟩

theorem key_lt (V : Env s0 gd p authTop) : keyResidue s0 < 5 := by
  obtain ⟨pk,ht⟩ := V.top
  have h : pkUnpackSum pk < 5 := Nat.mod_lt _ (by decide)
  rw [keyResidue, ht.residue, bv_ofNat_toNat_of_lt (by omega)]
  exact h

private theorem fit (a b : Nat) (ha : a * 2621440 < 135 * 2^120) (hb : b < 2^64) : a * 2621440 + b < 2^128 :=
  lt_trans (Nat.add_lt_add ha hb) (by decide)

theorem top_sib (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s)
    (cur : Node) (hc : nodeHiBit cur = 0) :
    Sib s (mnodeA 36) cur (topJoin (keyResidue s0) authTop cur) := by
  obtain ⟨pk,ht⟩ := V.top
  have h0 : s.getMem 0x3520#64 = BitVec.ofNat 64 (authTop * 2621440) :=
    (V.get hF 0x3520 (by unfold Saf; decide)).trans ht.base.1
  have h8 : s.getMem 0x3528#64 = BitVec.ofNat 64 (authTop * 2621440 / 2^64) :=
    (V.get hF 0x3528 (by unfold Saf; decide)).trans ht.base.2
  have h16 : s.getMem 0x3530#64 = BitVec.ofNat 64 (keyResidue s0) := by
    rw [keyResidue, BitVec.ofNat_toNat]
    exact V.get hF 0x3530 (by unfold Saf; decide)
  let r := topResidue (nodeLo0 cur) (nodeLo1 cur) (BitVec.ofNat 64 (keyResidue s0))
  have hk := key_lt V
  have er : r.toNat = _ := topResidue_eq hc hk
  have hu : authTop * 2621440 < 135 * 2^120 := V.topOk
  have he : BitVec.ofNat 129 (authTop * 2621440 + r.toNat) = topJoin (keyResidue s0) authTop cur := by
    change _ = BitVec.ofNat 129 ((authTop * 5 + (keyResidue s0 % 5 + 5 - cur.toNat / 524288 % 5) % 5) * 524288 + cur.toNat % 524288)
    rw [Nat.mod_eq_of_lt hk]
    apply congrArg (BitVec.ofNat 129)
    rw [er]
    generalize (keyResidue s0 + 5 - cur.toNat / 524288 % 5) % 5 = b
    omega
  have hj := join_add (v := authTop * 2621440) (r := r) (fit _ _ hu r.isLt)
  dsimp only at hj
  rw [he] at hj
  simp only [Sib, if_true]
  change s.getMem 0x3520#64 + topResidue _ _ (s.getMem 0x3530#64) = _ ∧ s.getMem 0x3528#64 + _ = _ ∧ _
  simp only [show BitVec.ofNat 64 (mnodeA 36) = 0x3520#64 from rfl,
    show (0x3520#64 + 16#64 : Word) = 0x3530#64 from rfl, h0, h8, h16]
  exact ⟨hj.1, hj.2.1, Machine.HtVer.slot_hi (nodeHiBit_lt2 _) hj.2.2⟩

abbrev jp (i : Nat) := 0x29bc#64 + BitVec.ofNat 64 (4 * i)
def js (i n : Nat) := (helperWords.drop i).take n

theorem jstep {r : Result} {i n : Nat} (hr : symRun {} (js i n) (jp i) n = some r)
    (h : i + n ≤ 200) (s : MachineState) (hpc : s.pc = jp i) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_helpers i n (by rw [helperWords_length]; exact h)) s hpc ho

shrincs_block j176 := symRun ⟨true⟩ (sl 176 1) (pcv 176) 60
shrincs_block j26 := symRun {} (js 26 3) (jp 26) 3
shrincs_block j29 := symRun {} (js 29 1) (jp 29) 1
shrincs_block j30 := symRun {} (js 30 13) (jp 30) 13
shrincs_block j60 := symRun {} (js 60 26) (jp 60) 26

abbrev joinClob : List Reg := [.x6,.x7,.x28,.x29,.x30,.x31]

set_option maxHeartbeats 1500000 in
theorem join_run {s : MachineState} {A : Nat} {cur sib : Node}
    (hpc : s.pc = pcv 176) (h5 : s.getReg .x5 = BitVec.ofNat 64 A)
    (h20 : s.getReg .x20 = nodeLo0 cur) (h21 : s.getReg .x21 = nodeLo1 cur)
    (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    ∃ t n c, n ≤ 32 ∧ c ≤ (if A = mnodeA 36 then 64 else 29) ∧
      Steps verifyImage s n c t ∧ t.pc = pcv 181 ∧ t.getReg .x6 = nodeLo0 sib ∧
      t.getReg .x7 = nodeLo1 sib ∧ nodeHiBit sib = 0 ∧ RegsPreserved joinClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ joinClob, r ∈ joinClob := fun _ h => h
  have st := stp j176 (by decide) s hpc trivial
  have b := jstep j26 (by decide) (j176.res.toState s) rfl trivial
  let u := j26.res.toState (j176.res.toState s)
  have r0 : RegsPreserved joinClob s (j176.res.toState s) := SymState.regsPreserved rfl s _
  have ru : RegsPreserved joinClob s u := r0.trans (SymState.regsPreserved (clob := joinClob) rfl _ _) idr idr
  have mu : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u5 : u.getReg .x5 = BitVec.ofNat 64 A := h5
  have pc : u.pc = if A = mnodeA 36 then jp 29 else jp 30 := by
    simp only [u, Result.toState_pc, j26.res, E.eval, CmpOp.eval, Result.toState_getReg, j176.res, RegFile.get]
    simp only [h5]
    have eq : BitVec.ofNat 64 A = 13600#64 ↔ A = mnodeA 36 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (n := A) (by omega)] at this
        exact this
      · rintro rfl; rfl

    simp only [bne_iff_ne, ne_eq, eq]
    split_ifs <;> rfl
  have su : Steps verifyImage s 4 4 u := st.trans b
  clear_value u
  by_cases ht : A = mnodeA 36
  · subst A
    rw [if_pos rfl] at pc ⊢
    simp only [Sib, if_true] at hs
    have j := jstep j29 (by decide) u pc trivial
    let v := j29.res.toState u
    have rv : RegsPreserved joinClob s v := ru.trans (SymState.regsPreserved (clob := joinClob) rfl u _) idr idr
    have mv : ∀ a, v.getMem a = s.getMem a := mu
    have pv : v.pc = jp 60 := rfl
    change Steps verifyImage u 1 1 v at j
    clear_value v
    have v5 := (rv .x5 (by decide)).trans h5
    have k := jstep j60 (by decide) v pv (by
      simp only [Result.obligs, j60.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v5]; decide)
    refine ⟨_,_,_, by decide, by decide, (su.trans j).trans k, rfl, ?_, ?_, hs.2.2,
      rv.trans (SymState.regsPreserved (clob := joinClob) rfl v _) idr idr, mv⟩
    · refine Eq.trans ?_ hs.1
      simp only [Result.toState_getReg, j60.res, RegFile.get, E.eval, BinOp.eval, v5, mv,
        rv .x20 (by decide), rv .x21 (by decide), h20, h21, topResidue, residue]
    · refine Eq.trans ?_ hs.2.1
      simp only [Result.toState_getReg, j60.res, RegFile.get, E.eval, BinOp.eval, v5, mv,
        rv .x20 (by decide), rv .x21 (by decide), h20, h21, topResidue, residue]
      rfl
  · rw [if_neg ht] at pc ⊢
    simp only [Sib, if_neg ht] at hs
    have valid (i : Nat) (hi : i % 8 = 0) (hi' : i ≤ 24) :
        accessValid (BitVec.ofNat 64 A + BitVec.ofNat 64 i) 8 = true := by
      rw [bv_ofNat_add]
      exact ofNat_valid (by omega) (by omega)
    have k := jstep j30 (by decide) u pc (by
      simp only [Result.obligs, j30.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u5]
      repeat' first | constructor | exact valid 0 (by decide) (by decide) | exact valid 8 (by decide) (by decide) |
        exact valid 16 (by decide) (by decide) | exact valid 24 (by decide) (by decide))
    refine ⟨_,_,_, by decide, by decide, su.trans k, rfl, ?_, ?_, hs.2.2,
      ru.trans (SymState.regsPreserved (clob := joinClob) rfl u _) idr idr, mu⟩
    · refine Eq.trans ?_ hs.1
      simp only [Result.toState_getReg, j30.res, RegFile.get, E.eval, BinOp.eval, u5, mu,
        ru .x20 (by decide), ru .x21 (by decide), h20, h21, residue]
    · refine Eq.trans ?_ hs.2.1
      simp only [Result.toState_getReg, j30.res, RegFile.get, E.eval, BinOp.eval, u5, mu,
        ru .x20 (by decide), ru .x21 (by decide), h20, h21, residue]
      rfl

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
theorem children {s : MachineState} {A l tree lf P k idx nc : Nat} {cur sib : Node} (H : Nd s0 l tree lf P k idx nc cur s) (hpc : s.pc = pcv 176)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    ∃ t n c, n ≤ 41 ∧ c ≤ (if A = mnodeA 36 then 73 else 38) ∧ Steps verifyImage s n c t ∧ t.pc = pcv 194 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur sib).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur sib).2 ∧ RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ ([.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] : List Reg), r ∈ ([.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] : List Reg) := fun _ h => h
  obtain ⟨v,n,c,hn,hc,st,pv,v6,v7,gh,rv,mv⟩ := join_run hpc hx5 H.x20 H.x21 h8 hA hs
  have b := stp b181 (by decide) v pv trivial
  have s1 := st.trans b
  have p1 : (b181.res.toState v).pc = if idx % 2 = 0 then pcv 185 else pcv 190 := by
    simp only [Result.toState_pc, b181.res, E.eval, BinOp.eval, CmpOp.eval, rv .x25 (by decide), H.x25, and_one]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h]
  have r1 : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s (b181.res.toState v) :=
    rv.trans (SymState.regsPreserved (clob := [.x14,.x17,.x28]) rfl v _) (by decide) (by decide)
  have m1 : ∀ a, (b181.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have u6 : (b181.res.toState v).getReg .x6 = nodeLo0 sib := v6
  have u7 : (b181.res.toState v).getReg .x7 = nodeLo1 sib := v7
  have u14 : (b181.res.toState v).getReg .x14 = 0#64 := rfl
  have u17 : (b181.res.toState v).getReg .x17 = 0#64 := rfl
  generalize b181.res.toState v = u at *
  have u20 := (r1 .x20 (by decide)).trans H.x20
  have u21 := (r1 .x21 (by decide)).trans H.x21
  rcases Nat.mod_two_eq_zero_or_one idx with h | h
  · rw [if_pos h] at p1
    have s2 := stp b185 (by decide) u p1 (by simp [Result.obligs, b185.res, Oblig.all])
    refine ⟨_, _, _, by simp only [b181.res, b185.res]; omega, by simp only [b181.res, b185.res]; split_ifs at hc ⊢ <;> omega, s1.trans s2, rfl, ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]) rfl u _) hid hid,
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩ <;> simp only [order, if_pos h]
    · exact ⟨u20, u21, by rw [H.hb]; exact u14⟩
    · exact ⟨u6, u7, by rw [gh]; exact u17⟩
  · rw [if_neg (by omega)] at p1
    have s2 := stp b190 (by decide) u p1 (by simp [Result.obligs, b190.res, Oblig.all])
    refine ⟨_, _, _, by simp only [b181.res, b190.res]; omega, by simp only [b181.res, b190.res]; split_ifs at hc ⊢ <;> omega, s1.trans s2, rfl, ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]) rfl u _) hid hid,
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩ <;> simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]
    · exact ⟨u6, u7, by rw [gh]; exact u14⟩
    · exact ⟨u20, u21, by rw [H.hb]; exact u17⟩

theorem hdr_node (l idx k nc : Nat) (hl : l < 4) (hi : idx < 1024) (hk : k < 9) (hn : nc < 128) :
    ((((512#64 ||| (BitVec.ofNat 64 l <<< 12)) ||| (BitVec.ofNat 64 (idx / 2) <<< 16)) ||| (BitVec.ofNat 64 k <<< 28)) ||| (BitVec.ofNat 64 nc <<< 33)) =
      packHdr0 0 KIND_H_HT l (idx / 2) k nc 0 := by
  rw [← hdr_nonce KIND_H_HT l (idx / 2) k nc hn]
  have hm := packHdr0_or_fields 0 KIND_H_HT l (idx / 2) k 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  rw [← hm]
  simp [KIND_H_HT]

/-- Registers that one step of the climb changes. -/
abbrev bodyClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x21, .x22, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

/-- One path step, with the sibling at address `A`. -/
theorem body_spec {l k idx nc A tree lf P : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024) (hnc : nc < 128)
    (H : Nd s0 l tree lf P k idx nc cur s) (hpc : s.pc = pcv 176) (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    SimRun verifyImage s (hQuery (wireHN l tree (idx / 2) k nc (order idx cur sib).1 (order idx cur sib).2)) 91 (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd s0 l tree lf P (k + 1) (idx / 2) 0 (merkleNodeOf ans) t ∧ HoutAt t ans ∧ RootInput t (order idx cur sib) ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c (if A = mnodeA 36 then 125 else 90) 1) := by
  have h9 := climbN_le l hl
  have hid : ∀ r ∈ bodyClob, r ∈ bodyClob := fun _ h => h
  obtain ⟨u, n, cyc, hn, hcy, s1, p1, a1, a2, r1, m1⟩ := children H hpc hx5 h8 hA hs
  have s2 := stp b194 (by decide) u p1 (by simp [Result.obligs, b194.res, Oblig.all])
  have r2 : RegsPreserved bodyClob s (b194.res.toState u) := r1.trans (SymState.regsPreserved (clob := [.x1, .x5, .x10, .x11, .x22, .x25]) rfl u _) (by decide) (by decide)
  have e25 : (b194.res.toState u).getReg .x25 = BitVec.ofNat 64 (idx / 2) := by
    simp only [Result.toState, SymState.toState_getReg, b194.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), H.x25]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have e10 : (b194.res.toState u).getReg .x10 = packHdr0 0 KIND_H_HT l (idx / 2) k nc 0 := by
    rw [← hdr_node l idx k nc hl hi (by omega) hnc, ← pow_one 2, ← bv_shr_ofNat_eq idx 1 (by omega), ← H.x22]
    simp only [Result.toState, SymState.toState_getReg, b194.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), H.x25, r1 .x8 (by decide), H.lr.x8,
      r1 .x26 (by decide), H.x26, r1 .x22 (by decide)]
    rfl
  have e11 : (b194.res.toState u).getReg .x11 = BitVec.ofNat 64 tree := (r1 .x18 (by decide)).trans H.lr.x18
  have a1' : NodeRegs (b194.res.toState u) .x12 .x13 .x14 _ := a1
  have a2' : NodeRegs (b194.res.toState u) .x15 .x16 .x17 _ := a2
  have m2 : ∀ a, (b194.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
  have p2 : (b194.res.toState u).pc = VF_PC_hash_merge_m := rfl
  have x1 : (b194.res.toState u).getReg .x1 = pcv 206 := rfl
  have e22 : (b194.res.toState u).getReg .x22 = 0#64 := rfl
  have e23 : (b194.res.toState u).getReg .x23 = BitVec.ofNat 64 (climbN l) := (r1 .x23 (by decide)).trans H.x23
  have e24 : (b194.res.toState u).getReg .x24 = BitVec.ofNat 64 (mnodeA P) := (r1 .x24 (by decide)).trans H.x24
  have e26 : (b194.res.toState u).getReg .x26 = BitVec.ofNat 64 k := (r1 .x26 (by decide)).trans H.x26
  have s12 := s1.trans s2
  generalize b194.res.toState u = v at *
  have hm := hashMergeN_input codeAt_VF_hash_merge_m v p2 KIND_H_HT l tree (idx / 2) k nc _ _ e10 e11 a1'.1 a1'.2.1 a1'.2.2 a2'.1 a2'.2.1 a2'.2.2
  refine (SimRun.then_exists_steps (k := 18) (simPre s12 hm (Q := fun w ans c => w.pc = pcv 206 ∧ HoutAt w ans ∧ RootInput w (order idx cur sib) ∧ RegsPreserved hashMergeMClob v w ∧
    MemEqOutside hashBufRange v w ∧ Cost c (cyc + 12 + 19) 1) ?_) (Q := _) ?_).conseq (by change n + 12 + 20 + 18 ≤ 91; omega) (fun _ _ _ h _ => h)
  · rintro w ans c ⟨wpc, w0, w8, w16, w24, wr, wm, inp, rfl⟩
    refine ⟨by rw [wpc, x1]; decide, fun i hi4 => ?_, inp, wr, wm, costMono (costAdd (costSteps _ _) (show Cost _ 19 1 from by simp [Cost, ORACLE_QUERY_RISCV_CYCLES])) le_rfl (by decide)⟩
    interval_cases i
    · simpa using w0
    · exact w8
    · exact w16
    · exact w24
  · rintro w ans c ⟨wpc, wh, inp, wr, wm, wc⟩ _
    have s3 := stp b206 (by decide) w wpc (by simp [Result.obligs, b206.res, Oblig.all])
    have m3 : ∀ a, (b206.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have r3 : RegsPreserved [.x1] w (b206.res.toState w) := SymState.regsPreserved rfl w _
    obtain ⟨y, s4, yp, y10, y11, -, yr, ym⟩ := houtNodeM_spec codeAt_VF_hout_nodem (b206.res.toState w) rfl ans ((m3 _).trans (by simpa using wh 0 (by decide)))
      ((m3 _).trans (wh 1 (by decide))) ((m3 _).trans (wh 2 (by decide)))
    have ry : RegsPreserved (hashMergeMClob ++ .x1 :: houtNodeC1Clob) v y := (wr.trans r3 (by decide) (by decide)).trans yr (fun _ h => h) (by decide)
    have s5 := stp b207 (by decide) y (yp.trans (show pcv 207 &&& ~~~1#64 = pcv 207 by decide)) (by simp [Result.obligs, b207.res, Oblig.all])
    have m5 : ∀ a, (b207.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
    have r5 : RegsPreserved [.x20, .x21, .x26] y (b207.res.toState y) := SymState.regsPreserved rfl y _
    have rA : RegsPreserved bodyClob s (b207.res.toState y) := (r2.trans ry hid (by decide)).trans r5 hid (by decide)
    have y26 := (ry .x26 (by decide)).trans e26
    have y23 := (ry .x23 (by decide)).trans e23
    refine ⟨_, _, _, by decide, (s3.trans s4).trans s5, ?_, ⟨H.lr.keep rA (by decide), y10, y11, merkle_hiBit_zero (inMerkle_merkleNodeOf ans), ?_, y23,
      (ry .x24 (by decide)).trans e24, (ry .x25 (by decide)).trans e25, ?_⟩, fun i hi4 => ((m5 _).trans ((ym _).trans (m3 _))).trans (wh i hi4), by simpa only [RootInput, m5, ym, m3] using inp, rA, fun a ha => ?_, ?_⟩
    · simp only [Result.toState, SymState.toState_pc, b207.res, E.eval, BinOp.eval, CmpOp.eval, y26, y23]
      rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) from bv_ofNat_add _ _, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [decide_eq_true_eq]; rfl
    · exact ((ry .x22 (by decide)).trans e22).trans (by decide)
    · simp only [Result.toState, SymState.toState_getReg, b207.res, RegFile.get, E.eval, BinOp.eval, y26]
      exact bv_ofNat_add _ _
    · rw [m5, ym, m3, wm a ha, m2]
    · exact costMono (costAdd wc (costSteps _ _)) (by change cyc + 12 + 19 + (1 + 16 + 4) ≤ _; split_ifs at hcy ⊢ <;> omega) (by decide)

/-- One turn of the loop: the sibling is in slot `P`. -/
theorem turn_spec {l k idx tree lf P : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024) (hP : P ≤ 36)
    (H : Nd s0 l tree lf P k idx 0 cur s) (hpc : s.pc = atPc l k) (hs : Sib s (mnodeA P) cur sib) :
    SimRun verifyImage s (hQuery (wireHN l tree (idx / 2) k 0 (order idx cur sib).1 (order idx cur sib).2)) 93 (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd s0 l tree lf (P + 1) (k + 1) (idx / 2) 0 (merkleNodeOf ans) t ∧ HoutAt t ans ∧ RootInput t (order idx cur sib) ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c (if P = 36 then 127 else 92) 1) := by
  rw [atPc, if_pos hk] at hpc
  have s1 := stp b174 (by decide) s hpc (by simp [Result.obligs, b174.res, Oblig.all])
  have r1 : RegsPreserved [.x5, .x24] s (b174.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b174.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u5 : (b174.res.toState s).getReg .x5 = BitVec.ofNat 64 (mnodeA P) := H.x24
  have u24 : (b174.res.toState s).getReg .x24 = BitVec.ofNat 64 (mnodeA (P + 1)) := by
    simp only [Result.toState, SymState.toState_getReg, b174.res, RegFile.get, E.eval, BinOp.eval, H.x24]
    exact (bv_ofNat_add _ 32).trans (congrArg _ (by unfold mnodeA; omega))
  have up : (b174.res.toState s).pc = pcv 176 := rfl
  generalize b174.res.toState s = u at *
  have H' : Nd s0 l tree lf (P + 1) k idx 0 cur u := ⟨H.lr.keep r1 (by decide), (r1 _ (by decide)).trans H.x20, (r1 _ (by decide)).trans H.x21, H.hb,
    (r1 _ (by decide)).trans H.x22, (r1 _ (by decide)).trans H.x23, u24, (r1 _ (by decide)).trans H.x25, (r1 _ (by decide)).trans H.x26⟩
  have hs' : Sib u (mnodeA P) cur sib := by
    simpa only [Sib, m1] using hs
  refine (simPre s1 (body_spec hl hk hi (by decide) H' up u5 (by unfold mnodeA; omega) (by unfold mnodeA; omega) hs') (Q := _) ?_).conseq
    (by decide) (fun _ _ _ h _ => h)
  rintro t ans c ⟨q1, q2, q3, inp, q4, q5, q6⟩
  exact ⟨q1, q2, q3, inp, (r1.mono (by decide)).trans q4 (fun _ h => h) (fun _ h => h), fun a ha => (q5 a ha).trans (m1 a), costMono (costAdd (costSteps _ _) q6) (by simp only [b174.res]; split_ifs <;> unfold mnodeA at * <;> omega) (by decide)⟩

/-- The loop from height `k` up to the two nodes below the root, `n` turns. -/
theorem climb_loop (V : Env s0 gd p authTop) {l tree lf b sh : Nat} (hl : l < 4) (hb : b + (htHeight l - 1 - (sh + 1)) ≤ 36) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState),
    sh + 1 ≤ k → k + n = htHeight l - 1 → idx < 1024 → Fr s0 s → Nd s0 l tree lf (b + (k - sh - 1)) k idx 0 cur s → s.pc = atPc l k →
    SimRun verifyImage s (climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt gd.pos p (b + (k - sh - 1))) n k idx cur) (93 * n) (fun t r c =>
      t.pc = atPc l (htHeight l - 1) ∧ Nd s0 l tree lf (b + (htHeight l - 1 - sh - 1)) (htHeight l - 1) (idx / 2 ^ n) 0 r t ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c (92 * n) n) := by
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
    refine (SimRun.bind_flat (turn_spec hl (by omega) hi (by omega) H hpc (slot_sib V hF (by omega) cur H.hb)) (m₂ := 93 * n) (fun t ans c ht _ => ?_)).conseq (by omega)
      (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, -, -, q4, q5, q6⟩ := ht
    rw [if_neg (by omega)] at q6
    rw [show b + (k - sh - 1) + 1 = b + (k + 1 - sh - 1) by omega] at q2
    refine (ih (k + 1) (idx / 2) (merkleNodeOf ans) t (by omega) (by omega) (by omega) (hF.step q5 (by simp)) q2 q1).conseq le_rfl ?_
    rintro u r c' ⟨w1, w2, w3, w4, w5⟩ _
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at w2
    exact ⟨w1, w2, q4.trans w3 (fun _ h => h) (fun _ h => h), q5.trans w4, costMono (costAdd q6 w5) (by omega) (by omega)⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
end

section
-- Modified 2026-12-18 by Kasimir. Verify the 448-step clipped row and use paired middle ranks.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.

/-! # `ht_verify`: before and after the climb -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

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

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

shrincs_block b154 := symRun { noAlias := true } (sl 154 10) (pcv 154) 60
shrincs_block b164 := symRun { noAlias := true } (sl 164 1) (pcv 164) 60
shrincs_block b165 := symRun { noAlias := true } (sl 165 3) (pcv 165) 60
shrincs_block b168 := symRun { noAlias := true } (sl 168 6) (pcv 168) 60
shrincs_block b211 := symRun { noAlias := true } (sl 211 1) (pcv 211) 60
shrincs_block b213 := symRun { noAlias := true } (sl 213 1) (pcv 213) 60
shrincs_block j43 := symRun {} (js 43 13) (jp 43) 13
shrincs_block b218 := symRun { noAlias := true } (sl 218 5) (pcv 218) 60
shrincs_block b223 := symRun { noAlias := true } (sl 223 7) (pcv 223) 60
shrincs_block b230 := symRun { noAlias := true } (sl 230 6) (pcv 230) 60
shrincs_block b236 := symRun { noAlias := true } (sl 236 2) (pcv 236) 60

theorem eq3 : ∀ l < 4, (BitVec.ofNat 64 l == 3#64) = decide (l = 3) := by decide

theorem codeAt_VF_leaf_pos : CodeAt verifyImage VF_PC_leaf_pos CODE_leaf_pos := by
  have link := CodeAt.sub codeAt_routines 83 7 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 83).take 7 = CODE_leaf_pos by decide +kernel] at link
  exact link

theorem codeAt_vf_root : CodeAt verifyImage PC_vf_root CODE_vf_root := by
  have link := CodeAt.sub codeAt_routines 1008 3 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 1008).take 3 = CODE_vf_root by decide +kernel] at link
  exact link

def packedWords := ((CODE_pk_chain.set 5 0x00003337#32).set 6 0x53033a03#32).set 7 0x02c0006f#32
def packedCode := packedWords ++ [0xb69ff06f#32]

theorem codeAt_vf_packed : CodeAt verifyImage PC_vf_packed packedCode := by
  have link := CodeAt.sub codeAt_routines 1011 83 (by rw [routineWords_length] <;> decide)
  rw [show (routineWords.drop 1011).take 83 = packedCode by decide +kernel] at link
  exact link

/-- The shared packed-key routine with the verifier's residue load (RVV-to-RVK-2). -/
def PackedSpec : Prop :=
  ∀ {im : Image} {base : Word}, CodeAt im base packedWords →
    ∀ (s : MachineState) (p : Node × Node) (a : BitVec 256),
    s.pc = base → RootInput s p → nodeHiBit p.1 = 0 → nodeHiBit p.2 = 0 → HoutAt s a →
    s.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf p.1 p.2) →
    SimRun im s (Pk.repeats p a) 82 (fun t pk c =>
      t.pc = Pk.pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Pk.Frame s t ∧ Cost c 104 2)

shrincs_block br0 := symRun ⟨true⟩ (CODE_vf_root.take 2) PC_vf_root 60
shrincs_block br2 := symRun ⟨true⟩ ((CODE_vf_root.drop 2).take 1) (PC_vf_root + 8#64) 60
shrincs_block br82 := symRun ⟨true⟩ ((packedCode.drop 82).take 1) (Pk.pc PC_vf_packed 82) 60

theorem dispatch {s : MachineState} {l : Nat} (hpc : s.pc = pcv 211)
    (hx : s.getReg .x8 = BitVec.ofNat 64 l) (hl : l < 4) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = (if l = 3 then PC_vf_packed else PC_vf_root + 8#64) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := stp b211 (by decide) s hpc trivial
  have h : CodeAt verifyImage PC_vf_root (CODE_vf_root.take 2) := CodeAt.sub codeAt_vf_root 0 2 (by decide)
  have su := symRun_sound br0 h (b211.res.toState s) rfl trivial
  have ru : RegsPreserved [.x5] s (b211.res.toState s) := SymState.regsPreserved rfl s _
  refine ⟨_,st.trans su,?_,ru.trans (SymState.regsPreserved (clob := [.x5]) rfl _ _)
    (fun _ x => x) (fun _ x => x),fun _ => rfl⟩
  change (if (s.getReg .x8 == 3#64) = true then PC_vf_packed else PC_vf_root + 8#64) = _
  simp only [hx,eq3 l hl,decide_eq_true_eq]

section
variable (PK : PackedSpec)
include PK in
theorem packed_run {s : MachineState} (hp : s.pc = pcv 211) (hx : s.getReg .x8 = 3#64)
    (p : Node × Node) (a : BitVec 256) (hi : RootInput s p) (ho : HoutAt s a)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0)
    (hsum : s.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf p.1 p.2)) :
    SimRun verifyImage s (Pk.repeats p a) 86 (fun t pk c =>
      t.pc = pcv 238 ∧ PackedAt t pk ∧ Pk.Frame s t ∧ Cost c 108 2) := by
  obtain ⟨u,su,pu,ru,mu⟩ := dispatch (l := 3) hp hx (by decide)
  rw [if_pos rfl] at pu
  have code : CodeAt verifyImage PC_vf_packed packedWords :=
    CodeAt.sub codeAt_vf_packed 0 82 (by decide)
  have fu : Pk.Frame s u := ⟨ru.mono (by decide),fun a _ => mu a⟩
  have run := PK code u p a pu (by simpa only [RootInput,mu] using hi) ha hb
    (fun i h => (mu _).trans (ho i h)) ((mu _).trans hsum)
  refine simPre su (SimRun.then_exists_steps (k := 1) run (Q := fun t pk c =>
    t.pc = pcv 238 ∧ PackedAt t pk ∧ Pk.Frame u t ∧ Cost c 105 2) ?_) ?_
  · rintro v pk c ⟨pv,_,key,fv,cv⟩ _
    have vt := symRun_sound br82 (CodeAt.sub codeAt_vf_packed 82 1 (by decide)) v pv trivial
    exact ⟨_,1,1,le_rfl,vt,rfl,key,fv.trans ⟨SymState.regsPreserved rfl v _,fun _ _ => rfl⟩,
      costAdd cv (costSteps _ _)⟩
  · rintro t pk c ⟨pt,key,ft,ct⟩
    exact ⟨pt,key,fu.trans ft,costAdd (costSteps _ _) ct⟩

end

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
    (hpc : s.pc = pcv 154) {nd : Node} (hmk : InMerkle nd) (hn : NodeRegs s .x10 .x11 .x12 nd) (hP : PtrAt s0 s P) :
    ∃ t n, n ≤ 27 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 176 ∧ t.getReg .x5 = BitVec.ofNat 64 0x1360 ∧
      Nd s0 l tree (gd.pos.leafAt l) P (shallow l (gd.pos.leafAt l)) (leafIdx l (gd.pos.leafAt l)) 0 nd t ∧ RegsPreserved initClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ initClob, r ∈ initClob := fun _ h => h
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have s1 := stp b154 (by decide) s hpc (by
    simp only [Result.obligs, b154.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, and_true]
    exact hval 0 (by decide))
  have p1 : (b154.res.toState s).pc = if l = 3 then pcv 165 else pcv 164 := by
    simp only [Result.toState, SymState.toState_pc, b154.res, E.eval, CmpOp.eval, hR.x8, eq3 l hl, decide_eq_true_eq]
  have r1 : RegsPreserved initClob s (b154.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b154.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have n1 : (b154.res.toState s).getReg .x20 = nodeLo0 nd := hn.1
  have n2 : (b154.res.toState s).getReg .x21 = nodeLo1 nd := hn.2.1
  have n3 : (b154.res.toState s).getReg .x22 = BitVec.ofNat 64 0 <<< 33 := rfl
  have x1 : (b154.res.toState s).getReg .x23 = BitVec.ofNat 64 (htHeight l) := by
    refine Eq.trans ?_ (hrow 0 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, hR.x9]
    exact congrArg s.getMem (BitVec.add_zero _).symm
  generalize b154.res.toState s = u at *
  obtain ⟨v, n, hn1, s2, p2, x2, rv, m2⟩ : ∃ v n, n ≤ 1 ∧ Steps verifyImage u n n v ∧ v.pc = pcv 165 ∧
      v.getReg .x23 = BitVec.ofNat 64 (climbN l) ∧ RegsPreserved [.x23] u v ∧ ∀ a, v.getMem a = u.getMem a := by
    by_cases h3 : l = 3
    · rw [if_pos h3] at p1
      subst h3
      exact ⟨u, 0, by decide, Steps.refl _, p1, x1, RegsPreserved.refl _ _, fun _ => rfl⟩
    · rw [if_neg h3] at p1
      refine ⟨_, _, by decide, stp b164 (by decide) u p1 (by simp [Result.obligs, b164.res, Oblig.all]), rfl, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
      simp only [Result.toState, SymState.toState_getReg, b164.res, RegFile.get, E.eval, BinOp.eval, x1]
      interval_cases l <;> first | rfl | omega
  have r2 : RegsPreserved initClob s v := r1.trans rv hid (by decide)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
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
  have l3 : (b165.res.toState v).getReg .x1 = pcv 168 := rfl
  generalize b165.res.toState v = w at *
  obtain ⟨y, s4, y10, y11, yp, yr, ym⟩ := leafPos_spec codeAt_VF_leaf_pos w p3 l _ hl (leafAt_lt _ _ hl) a3 b3
  have ry : RegsPreserved [.x1, .x5, .x10, .x11] v y := rw3.trans yr (by decide) (by decide)
  have r4 : RegsPreserved initClob s y := r2.trans ry hid (by decide)
  have m4 : ∀ a, y.getMem a = s.getMem a := fun a => (ym a (by simp)).trans (m3 a)
  have y2 := (r4 .x2 (by decide)).trans hR.x2
  have s5 := stp b168 (by decide) y (by rw [yp, l3]; decide) (by
    simp only [Result.obligs, b168.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y2, and_true]
    exact (sp_off (s0 := s0) 152).symm ▸ sp_valid V 152 (by decide) (by decide))
  have r5 : RegsPreserved initClob s (b168.res.toState y) := r4.trans (SymState.regsPreserved (clob := initClob) rfl y _) hid hid
  refine ⟨_, _, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, rfl, rfl, ⟨hR.keep r5 (by decide), ?_, ?_, merkle_hiBit_zero hmk, ?_, ?_, ?_, y10, y11⟩,
    r5, fun a => (SymState.memEq_of_nil rfl y _ a).trans (m4 a)⟩
  · change 10 + n + 3 + 7 + 6 ≤ 27; omega
  · exact ((ry .x20 (by decide)).trans (rv .x20 (by decide))).trans n1
  · exact ((ry .x21 (by decide)).trans (rv .x21 (by decide))).trans n2
  · exact ((ry .x22 (by decide)).trans (rv .x22 (by decide))).trans n3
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

abbrev nxClob : List Reg := [.x5, .x6, .x7, .x8, .x24, .x28, .x29, .x30, .x31]

/-- Layers 0 to 2: store the pair that the next layer signs. -/
theorem next_layer (V : Env s0 gd p authTop) {s : MachineState} {l tree lf P k idx : Nat} {cur sib : Node} (hl : l < 3) (hpc : s.pc = pcv 211) (hP : P < 36)
    (H : Nd s0 l tree lf P k idx 0 cur s) (hs : Sib s (mnodeA P) cur sib) :
    ∃ t n c, n ≤ 32 ∧ c ≤ 44 ∧ Steps verifyImage s n c t ∧ t.pc = pcv 16 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t (order idx cur sib) ∧ PtrAt s0 t (P + 1) ∧
      RegsPreserved nxClob s t ∧ MemEqOutside [(spn s0 + 104, spn s0 + 160)] s t := by
  have hid : ∀ r ∈ nxClob, r ∈ nxClob := fun _ h => h
  obtain ⟨z,sz,pz,rz,mz⟩ := dispatch hpc H.lr.x8 (by omega)
  rw [if_neg (by omega)] at pz
  have zu := symRun_sound br2 (CodeAt.sub codeAt_vf_root 2 1 (by decide)) z pz trivial
  have s1 : Steps verifyImage s 4 4 (br2.res.toState z) := sz.trans zu
  have p1 : (br2.res.toState z).pc = pcv 213 := rfl
  have r1 : RegsPreserved nxClob s (br2.res.toState z) :=
    rz.trans (SymState.regsPreserved (clob := nxClob) rfl z _) (by decide) hid
  have m1 : ∀ a, (br2.res.toState z).getMem a = s.getMem a := mz
  have u24 : (br2.res.toState z).getReg .x24 = _ := (rz .x24 (by decide)).trans H.x24
  have u8 : (br2.res.toState z).getReg .x8 = _ := (rz .x8 (by decide)).trans H.lr.x8
  generalize br2.res.toState z = u at *
  have e32 : BitVec.ofNat 64 (mnodeA P) + 32#64 = BitVec.ofNat 64 (mnodeA (P + 1)) := (bv_ofNat_add _ _).trans (congrArg _ (by unfold mnodeA; omega))
  have o152 := sp_off (s0 := s0) 152
  have vs := sp_valid V 152 (by decide) (by decide)
  simp only [Sib, if_neg (show mnodeA P ≠ mnodeA 36 by unfold mnodeA; omega)] at hs
  obtain ⟨g0, g8, gh⟩ := hs
  simp only [← m1] at g0 g8
  have valid (i : Nat) (hi : i % 8 = 0) (hi' : i ≤ 24) :
      accessValid (BitVec.ofNat 64 (mnodeA P) + BitVec.ofNat 64 i) 8 = true := by
    rw [bv_ofNat_add]
    exact ofNat_valid (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have j := stp b213 (by decide) u p1 trivial
  have k := jstep j43 (by decide) (b213.res.toState u) rfl (by
    simp only [Result.obligs, j43.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, Result.toState_getReg, b213.res, RegFile.get, u24]
    repeat' first | constructor | exact valid 0 (by decide) (by decide) | exact valid 8 (by decide) (by decide) |
      exact valid 16 (by decide) (by decide) | exact valid 24 (by decide) (by decide))
  let x := j43.res.toState (b213.res.toState u)
  have sx : Steps verifyImage s 18 30 x := (s1.trans j).trans k
  have px : x.pc = pcv 218 := rfl
  have rx : RegsPreserved nxClob s x :=
    (r1.trans (SymState.regsPreserved (clob := nxClob) rfl u _) hid hid).trans
      (SymState.regsPreserved (clob := nxClob) rfl _ _) hid hid
  have mx : ∀ a, x.getMem a = s.getMem a := m1
  have x6 : x.getReg .x6 = nodeLo0 sib := by
    refine Eq.trans ?_ g0
    simp only [x, Result.toState_getReg, j43.res, b213.res, RegFile.get, E.eval, BinOp.eval, u24,
      r1 .x20 (by decide), r1 .x21 (by decide), H.x20, H.x21, residue]
    rfl
  have x7 : x.getReg .x7 = nodeLo1 sib := by
    refine Eq.trans ?_ g8
    simp only [x, Result.toState_getReg, j43.res, b213.res, RegFile.get, E.eval, BinOp.eval, u24,
      r1 .x20 (by decide), r1 .x21 (by decide), H.x20, H.x21, residue]
    rfl
  have x24 : x.getReg .x24 = _ := u24
  have x8 : x.getReg .x8 = _ := u8
  clear_value x
  have x2 := (rx .x2 (by decide)).trans H.lr.x2
  have s2 := stp b218 (by decide) x px (by simp [Result.obligs, b218.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x2, o152, vs])
  have p2 : (b218.res.toState x).pc = if idx % 2 = 0 then pcv 223 else pcv 230 := by
    simp only [Result.toState, SymState.toState_pc, b218.res, E.eval, BinOp.eval, CmpOp.eval, rx .x25 (by decide), H.x25, and_one]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h]
  have n6 : (b218.res.toState x).getReg .x6 = nodeLo0 sib := x6
  have n7 : (b218.res.toState x).getReg .x7 = nodeLo1 sib := x7
  have n28 : (b218.res.toState x).getReg .x28 = BitVec.ofNat 64 0 := rfl
  have r2 : RegsPreserved nxClob s (b218.res.toState x) := rx.trans (SymState.regsPreserved (clob := nxClob) rfl x _) hid hid
  have v152 : (b218.res.toState x).getMem (BitVec.ofNat 64 (spn s0 + 152)) = BitVec.ofNat 64 (mnodeA (P + 1)) := by
    simp only [Result.toState, SymState.toState_getMem, b218.res, memEval, Addr.eval, E.eval, BinOp.eval, x2, x24, o152, e32, if_true]
  have m2 : MemEqOutside [(spn s0 + 104, spn s0 + 160)] s (b218.res.toState x) := fun a ha => by
    rw [← mx]
    refine sp_frame V (by simpa using ha) ?_
    simp only [b218.res, List.forall_mem_cons, Addr.eval, E.eval, x2, o152]
    exact ⟨⟨152, by decide, by decide, rfl⟩, by simp⟩
  have w8 : (b218.res.toState x).getReg .x8 = BitVec.ofNat 64 l := x8
  generalize b218.res.toState x = v at *
  have c20 := (r2 .x20 (by decide)).trans H.x20
  have c21 := (r2 .x21 (by decide)).trans H.x21
  have c22 : v.getReg .x22 = BitVec.ofNat 64 0 := ((r2 .x22 (by decide)).trans H.x22).trans (by decide)
  have w2 := (r2 .x2 (by decide)).trans H.lr.x2
  have o104 := sp_off (s0 := s0) 104; have o112 := sp_off (s0 := s0) 112; have o120 := sp_off (s0 := s0) 120
  have o128 := sp_off (s0 := s0) 128; have o136 := sp_off (s0 := s0) 136; have o144 := sp_off (s0 := s0) 144
  obtain ⟨y, n, hn, s3, p3, q3, t3, r3, m3⟩ : ∃ y n, n ≤ 7 ∧ Steps verifyImage v n n y ∧ y.pc = pcv 236 ∧ MsgAt s0 y (order idx cur sib) ∧ PtrAt s0 y (P + 1) ∧
      RegsPreserved [] v y ∧ MemEqOutside [(spn s0 + 104, spn s0 + 160)] v y := by
    unfold PtrAt
    rcases Nat.mod_two_eq_zero_or_one idx with h | h
    · rw [if_pos h] at p2
      refine ⟨_, _, by decide, stp b223 (by decide) v p2 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl v _, fun a ha => ?_⟩
      · simp only [Result.obligs, b223.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        simp [sp_valid V]
      · simp only [order, if_pos h, MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, b223.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c20, c21, c22, n6, n7, n28, H.hb, gh, and_self]
      · rw [← v152]
        simp only [Result.toState, SymState.toState_getMem, b223.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_false]
      · refine sp_frame V (by simpa using ha) ?_
        simp only [b223.res, List.forall_mem_cons, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        exact ⟨⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩, ⟨120, by decide, by decide, rfl⟩,
          ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩, by simp⟩
    · rw [if_neg (by omega)] at p2
      refine ⟨_, _, by decide, stp b230 (by decide) v p2 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl v _, fun a ha => ?_⟩
      · simp only [Result.obligs, b230.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        simp [sp_valid V]
      · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega), MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, b230.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c20, c21, c22, n6, n7, n28, H.hb, gh, and_self]
      · rw [← v152]
        simp only [Result.toState, SymState.toState_getMem, b230.res, memEval, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144,
          sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_false]
      · refine sp_frame V (by simpa using ha) ?_
        simp only [b230.res, List.forall_mem_cons, Addr.eval, E.eval, w2, o104, o112, o120, o128, o136, o144]
        exact ⟨⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩, ⟨120, by decide, by decide, rfl⟩,
          ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩, by simp⟩
  have s4 := stp b236 (by decide) y p3 (by simp [Result.obligs, b236.res, Oblig.all])
  have m4 : ∀ a, (b236.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
  refine ⟨_, _, _, ?_, ?_, ((sx.trans s2).trans s3).trans s4, rfl, ?_, ?_, (m4 _).trans t3, ?_, fun a ha => (m4 a).trans ((m3 a ha).trans (m2 a ha))⟩
  · change 18 + 5 + n + 2 ≤ 32; omega
  · change 30 + 5 + n + 2 ≤ 44; omega
  · simp only [Result.toState, SymState.toState_getReg, b236.res, RegFile.get, E.eval, BinOp.eval, r3 .x8 (by decide), w8]
    exact bv_ofNat_add _ _
  · simpa only [MsgAt, NdA, m4] using q3
  · exact (r2.trans r3 hid (by decide)).trans (SymState.regsPreserved (clob := nxClob) rfl y _) hid hid

/-! ### The whole tail -/

/-- End of `PairedVerify.verifyLayerM`, from the leaf node. -/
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
def Done (q : HTPos) (s0 t : MachineState) (l : Nat) (r : (Node × Node) × PublicKey) : Prop :=
  (l < 3 ∧ t.pc = pcv 16 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t r.1 ∧ PtrAt s0 t (laySlot q (l + 1))) ∨
    (l = 3 ∧ t.pc = pcv 238 ∧ PackedAt t r.2)

theorem leafIdx_lt (l lf : Nat) (hl : l < 4) (h : lf < htN l) : leafIdx l lf < 1024 := by
  unfold leafIdx
  split_ifs <;> interval_cases l <;> simp only [htN, htDeep] at * <;> omega

/-- Two nodes are left below the root. -/
theorem top_idx (lf : Nat) (h : lf < htN 3) : leafIdx 3 lf / 2 ^ (pathLen 3 lf - 2 + 1) / 2 = 0 := by
  unfold leafIdx pathLen shallow
  simp only [htN, htDeep, htHeight] at *
  split_ifs <;> norm_num <;> omega

abbrev tlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (spn s0 + 104, spn s0 + 160)]

section
variable (PK : PackedSpec)
include PK

theorem tail_spec (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l : Nat} (hl : l < 4) (hR : LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 154) {la : Node} (hmk : InMerkle la) {auth0 : Node} (hn : NodeRegs s .x10 .x11 .x12 la) (h0 : A0 s auth0) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (tailM gd.pos p (keyResidue s0) authTop auth0 l la) 1050 (fun t o c => ∃ r, o = some r ∧ Done gd.pos s0 t l r ∧ RegsPreserved allClob s t ∧
      MemEqOutside (tlRng s0) s t ∧ Cost c 1100 (9 + if l = 3 then 2 else 0)) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hlf := leafAt_lt gd.pos l hl
  have hs1 := shallow_le l _ hl hlf
  have hslot := lay_slots gd.pos l hl
  have hH : htHeight l = 9 + (if l = 1 then 1 else 0) := by interval_cases l <;> rfl
  have hc : climbN l = if l = 3 then 9 else htHeight l - 1 := rfl
  have hi := leafIdx_lt _ _ hl hlf
  have hpl : pathLen l (gd.pos.leafAt l) = htHeight l - shallow l (gd.pos.leafAt l) := rfl
  have hnc : 0 < 128 := by decide
  obtain ⟨u, n0, hn0, s1, up, u5, H, ur, um⟩ := climb_init V hF hl hR hpc hmk hn hP
  have hSib : Sib u 0x1360 la auth0 := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h0
    simp only [Sib, if_neg (show 0x1360 ≠ mnodeA 36 by decide), um]
    have zero : residue (nodeLo0 la) (nodeLo1 la) (s.getMem 0x1370#64) (s.getMem 0x1378#64) = 0#64 := by
      rw [a3, a4, residue]
      simp [rv64_remu, BitVec.umod_def, Nat.mod_one]
    change s.getMem 0x1360#64 + residue _ _ (s.getMem 0x1370#64) (s.getMem 0x1378#64) = _ ∧
      s.getMem 0x1368#64 + _ = _ ∧ _
    simp only [show BitVec.ofNat 64 0x1360 + 16#64 = 0x1370#64 from rfl,
      show BitVec.ofNat 64 0x1360 + 24#64 = 0x1378#64 from rfl, zero, BitVec.add_zero,
      BitVec.ult, BitVec.toNat_zero, Nat.not_lt_zero, decide_false, Bool.false_eq_true, if_false]
    exact ⟨a1,a2,a5⟩
  have hfirst := simPre s1 (body_spec hl (by split_ifs at hH hc <;> omega) hi hnc H up u5 (by decide) (by decide) hSib)
    (Q := fun t ans c => t.pc = atPc l (shallow l (gd.pos.leafAt l) + 1) ∧ Nd s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) (laySlot gd.pos l) (shallow l (gd.pos.leafAt l) + 1)
      (leafIdx l (gd.pos.leafAt l) / 2) 0 (merkleNodeOf ans) t ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 117 1)
    (fun t ans c h => by
      obtain ⟨q1, q2, -, -, q4, q5, q6⟩ := h
      rw [if_neg (by decide)] at q6
      exact ⟨q1, q2, (ur.mono (by decide)).trans (q4.mono (c₂ := allClob) (by decide)) hid hid, fun a ha => (q5 a ha).trans (um a), costMono (costAdd (costSteps _ _) q6) (by omega) (by decide)⟩)
  unfold tailM
  simp only
  generalize hsh : shallow l (gd.pos.leafAt l) = sh at *
  generalize hix : leafIdx l (gd.pos.leafAt l) = ix at *
  generalize hm : pathLen l (gd.pos.leafAt l) - 2 = m at *
  have h15 : l % 2 ≤ 1 := by omega
  have hm8 : m ≤ 8 ∧ sh + 1 + m = htHeight l - 1 := by split_ifs at hH <;> omega
  refine (SimRun.bind_flat hfirst (m₂ := 93 * m + 179) (fun t ans c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  have hloop := climb_loop V (tree := htTree l gd.pos.nat) (lf := gd.pos.leafAt l) (b := laySlot gd.pos l) (sh := sh) hl (by split_ifs at hslot <;> omega) m (sh + 1) (ix / 2) (merkleNodeOf ans) t le_rfl
    hm8.2 (by omega) (hF.step t4 (by simp)) (by rw [show sh + 1 - sh - 1 = 0 by omega]; exact t2) t1
  refine SimRun.bind_flat hloop (m₂ := 179) (fun v nd c' hv _ => ?_)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv
  rw [show htHeight l - 1 - sh - 1 = m by omega, Nat.div_div_eq_div_mul, ← pow_succ'] at v2
  have rv : RegsPreserved allClob s v := t3.trans (v3.mono (c₂ := allClob) (by decide)) hid hid
  have mv : MemEqOutside [(0x1000, 0x1060)] s v := t4.trans v4
  have hFv : Fr s0 v := hF.step mv (by simp)
  by_cases h3 : l = 3
  · subst h3
    simp only [if_true] at hslot ⊢
    rw [hslot] at v2
    have hk : htHeight 3 - 1 = 8 := rfl
    rw [hk] at v1 v2
    have hz : ix / 2 ^ (m + 1) / 2 = 0 := by rw [← hix, ← hm]; exact top_idx _ hlf
    have hq := turn_spec (by decide) (by decide) (lt_of_le_of_lt (Nat.div_le_self _ _) hi) le_rfl v2 v1 (top_sib V hFv nd v2.hb)
    rw [hz, show htTree 3 gd.pos.nat = 0 from Nat.div_eq_of_lt (posNat_lt gd.pos)] at hq
    unfold pkChainM
    rw [bind_assoc]
    refine SimRun.bind_flat hq (m₂ := 86) ?_
    rintro w raw c2 ⟨w1,w2,w3,inp,w4,w5,w6⟩ _
    rw [if_pos rfl] at w6
    let pair := order (ix / 2 ^ (m+1)) nd (topJoin (keyResidue s0) authTop nd)
    have high : nodeHiBit pair.1 = 0 ∧ nodeHiBit pair.2 = 0 := by
      have htop := merkle_hiBit_zero (topJoinR5_toNat (cur := nd) (pkSum := keyResidue s0) V.topOk).2
      unfold pair order
      split_ifs
      · exact ⟨v2.hb,htop⟩
      · exact ⟨htop,v2.hb⟩
    have sum : pkSumOf pair.1 pair.2 = keyResidue s0 := by
      have ek := (pkSumOf_topJoinR5 (pkSum := keyResidue s0) (cur := nd) V.topOk).trans (Nat.mod_eq_of_lt (key_lt V))
      unfold pair order
      split_ifs
      · exact ek
      · simp only [pkSumOf] at ek ⊢
        rw [Nat.add_comm]
        exact ek
    have load : w.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf pair.1 pair.2) := by
      rw [sum, keyResidue, BitVec.ofNat_toNat]
      exact V.get (hFv.step w5 (by simp)) 0x3530 (by unfold Saf; decide)
    have pr := packed_run PK w1 w2.lr.x8 pair raw inp w3 high.1 high.2 load
    refine SimRun.bind_flat pr (m₂ := 0) ?_
    rintro y pk c3 ⟨py,key,fy,cy⟩ _
    refine simPure _ (Steps.refl y) ⟨_, rfl, Or.inr ⟨rfl, py, key⟩,
      (rv.trans (w4.mono (c₂ := allClob) (by decide)) hid hid).trans fy.1 hid hid,
      fun a ha => ((mv.trans w5).trans fy.2) a fun r hr => ha r (by simp at hr; simp [hr]),
      costMono (costAdd t5 (costAdd v5 (costAdd w6 (costAdd cy (costSteps 0 0))))) (by omega) (by omega)⟩
  · simp only [if_neg h3] at hslot ⊢
    rw [atPc, if_neg (by rw [hc, if_neg h3]; omega)] at v1
    obtain ⟨w, k, cyc, hk, hcy, s2, w1, w2, w3, w4, w5, w6⟩ := next_layer V (by omega) v1 hslot.1 v2 (slot_sib V hFv hslot.1 nd v2.hb)
    refine (simPure _ s2 ⟨_, rfl, Or.inl ⟨by omega, w1, w2, w3, by rw [hslot.2]; exact w4⟩, rv.trans (w5.mono (c₂ := allClob) (by decide)) hid hid,
      fun a ha => (w6 a fun r hr => ha r (by simp at hr; simp [hr])).trans (mv a fun r hr => ha r (by simp at hr; simp [hr])),
      costMono (costAdd t5 (costAdd v5 (costSteps _ _))) (by omega) (by omega)⟩).conseq (by omega) (fun _ _ _ h _ => h)

end
end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
end

section
-- Modified 2026-12-18 by Kasimir. Verify the 448-step clipped row and use paired middle ranks.
-- Modified 2026-12-17. Use the 144-word verifier fold from yukonautominer PR 1012 (a058aedc, submission 775fe7aa) at 0x2cdc.
-- Modified 2026-12-16. Share verifier preparation and initialize the chain and pair cursors.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share verifier chain setup across both schedules and relink both loops.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.

/-! # `ht_verify`: one layer, four layers, the whole routine -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

shrincs_block b0 := symRun { noAlias := true } (sl 0 16) (pcv 0) 60
shrincs_block b238 := symRun { noAlias := true } (sl 238 2) (pcv 238) 60
shrincs_block b240 := symRun { noAlias := true } (sl 240 1) (pcv 240) 60
shrincs_block b241 := symRun { noAlias := true } (sl 241 3) (pcv 241) 60

abbrev lfClob : List Reg := callerClob ++ [.x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
abbrev chRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0)]

/-! ### Initialize the hash buffer and the pair blocks -/

def setupLen (_ : Fin 4) := 53
def firstChain (_ : Fin 4) := foldPC 55

structure Prepared (l : Fin 4) (tree lf : Nat) (s : MachineState) : Prop where
  pc : s.pc = firstChain l
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x14 : s.getReg .x14 = 0#64
  x15 : s.getReg .x15 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
  x22 : s.getReg .x22 = 0x3600#64
  x24 : s.getReg .x24 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
  x25 : s.getReg .x25 = 1#64 <<< 33
  x26 : s.getReg .x26 = 0x1000#64
  x27 : s.getReg .x27 = 135#64
  x31 : s.getReg .x31 = 0#64
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairTree : ∀ i < (row91 l).m + 3, s.getMem (BitVec.ofNat 64 (pairA i + 16)) = BitVec.ofNat 64 tree
  pad : ∀ i, (row91 l).pad i → s.getMem (BitVec.ofNat 64 (pairA i + 56)) = 0#64 ∧
    s.getMem (BitVec.ofNat 64 (pairA i + 64)) = 0#64

private def prepSlice (i n : Nat) := (foldWords.drop i).take n

shrincs_block prepA := symRun {} (prepSlice 29 20) (foldPC 29) 20
shrincs_block prepPair := symRun {} (prepSlice 49 3) (foldPC 49) 3
shrincs_block prepB := symRun {} (prepSlice 52 3) (foldPC 52) 3

abbrev prepRegs : List Reg := [.x5,.x6,.x7,.x11,.x12,.x14,.x15,.x22,.x24,.x25,.x26,.x27,.x31]

private theorem prepA_frame (s : MachineState) :
    MemEqOutside chRng s (prepA.res.toState s) := by
  intro a ha
  have narrow (x : Word) (hx : (0x1000 ≤ x.toNat ∧ x.toNat < 0x1060) ∨ (0x3600 ≤ x.toNat ∧ x.toNat < 0x38d0)) : a ≠ x := by
    rintro rfl
    have := ha (0x1000,0x1060) (by simp)
    have := ha (0x3600,0x38d0) (by simp)
    omega
  apply memEval_eq_of_ne
  simp only [prepA.res, List.forall_mem_cons, Addr.eval, E.eval, List.forall_mem_nil, and_true]
  repeat' first | constructor | exact narrow _ (by decide)
  all_goals simp

private theorem init_pairs_loop (tree : Nat) :
    ∀ (n i : Nat) (s : MachineState), i + n = 10 →
      s.pc = (if n = 0 then foldPC 52 else foldPC 49) →
      s.getReg .x6 = BitVec.ofNat 64 (0x3610 + 72 * i) →
      s.getReg .x7 = 0x38e0#64 →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      ∃ t, Steps verifyImage s (3 * n) (3 * n) t ∧ t.pc = foldPC 52 ∧
        RegsPreserved [.x6] s t ∧
        (∀ j, i ≤ j → j < 10 → t.getMem (BitVec.ofNat 64 (pairA j + 16)) = BitVec.ofNat 64 tree) ∧
        (∀ a : Word, (∀ j, i ≤ j → j < 10 → a ≠ BitVec.ofNat 64 (pairA j + 16)) → t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro i s hi hp _ _ _
    exact ⟨s, Steps.refl _, by simpa using hp, RegsPreserved.refl _ _, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro i s hi hp h6 h7 h18
    rw [if_neg (Nat.succ_ne_zero n)] at hp
    have st := symRun_sound prepPair (CodeAt.sub codeAt_fold 49 3 (by rw [foldWords_length]; decide)) s hp (by
      simp only [Result.obligs, prepPair.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, h6, and_true]
      exact ofNat_valid (by omega) (by omega))
    let u := prepPair.res.toState s
    have u6 : u.getReg .x6 = BitVec.ofNat 64 (0x3610 + 72 * (i + 1)) := by
      simp only [u, Result.toState_getReg, prepPair.res, RegFile.get, E.eval, BinOp.eval, h6]
      rw [bv_ofNat_add, show 0x3610 + 72 * i + 72 = 0x3610 + 72 * (i + 1) by omega]
    have upc : u.pc = if n = 0 then foldPC 52 else foldPC 49 := by
      have hne : (s.getReg .x6 + 72#64 != s.getReg .x7) = decide (n ≠ 0) := by
        have eq6 : s.getReg .x6 + 72#64 = BitVec.ofNat 64 (0x3610 + 72 * (i + 1)) := u6
        rw [eq6, h7]
        by_cases hn0 : n = 0
        · rw [decide_eq_false (by omega), show i + 1 = 10 by omega]; decide
        · rw [decide_eq_true hn0, bne_iff_ne]
          exact ofNat_ne (b := 0x38e0) (by omega) (by decide) (by omega)
      simp only [u, Result.toState_pc, prepPair.res, E.eval, CmpOp.eval, BinOp.eval, hne]
      by_cases hn0 : n = 0 <;> simp [hn0] <;> rfl
    have ru : RegsPreserved [.x6] s u := SymState.regsPreserved rfl s _
    obtain ⟨t, ut, pt, rt, tw, tm⟩ := ih (i + 1) u (by omega) upc u6 h7 h18
    rw [show 3 * (n + 1) = 3 + 3 * n by omega]
    refine ⟨t, st.trans ut, pt, ru.trans rt (by decide) (by decide), ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        rw [tm _ (fun k hk1 hk2 => ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega))]
        simp only [u, Result.toState_getMem, prepPair.res, memEval, Addr.eval, E.eval, BitVec.add_zero, h6, h18]
        rw [show BitVec.ofNat 64 (pairA j + 16) = BitVec.ofNat 64 (0x3610 + 72 * j) by unfold pairA; congr 1; omega, if_pos rfl]
      · exact tw j (by omega) hj2
    · intro a ha
      rw [tm a (fun k hk1 hk2 => ha k (by omega) hk2)]
      simp only [u, Result.toState_getMem, prepPair.res, memEval, Addr.eval, E.eval, BitVec.add_zero, h6]
      have hne : a ≠ BitVec.ofNat 64 (0x3610 + 72 * i) := by
        simpa only [pairA, show 0x3600 + 72 * i + 16 = 0x3610 + 72 * i by omega] using ha i le_rfl (by omega)
      rw [if_neg hne]

theorem prepare_run (l : Fin 4) {s0 s : MachineState} {tree lf : Nat} (hr : LR s0 l tree lf s)
    (hp : s.pc = coveredPC l) :
    ∃ t, Steps verifyImage s (setupLen l) (setupLen l) t ∧ Prepared l tree lf t ∧
      RegsPreserved prepRegs s t ∧ MemEqOutside chRng s t := by
  have st1 := symRun_sound prepA (CodeAt.sub codeAt_fold 29 20 (by rw [foldWords_length]; decide)) s hp (by
    simp only [Result.obligs, prepA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  let u1 := prepA.res.toState s
  have ru1 : RegsPreserved prepRegs s u1 := SymState.regsPreserved rfl s _
  have mu1 : MemEqOutside chRng s u1 := prepA_frame s
  obtain ⟨u2, st2, pu2, ru2, tw2, tm2⟩ :=
    init_pairs_loop tree 10 0 u1 rfl rfl rfl rfl ((ru1 .x18 (by decide)).trans hr.x18)
  have st3 := symRun_sound prepB (CodeAt.sub codeAt_fold 52 3 (by rw [foldWords_length]; decide)) u2 pu2 trivial
  let t := prepB.res.toState u2
  have ru3 : RegsPreserved prepRegs u2 t := SymState.regsPreserved rfl u2 _
  have r12 : RegsPreserved prepRegs s u2 := ru1.trans ru2 (by decide) (by decide)
  have r13 : RegsPreserved prepRegs s t := r12.trans ru3 (by decide) (by decide)
  have mt2 : MemEqOutside chRng u1 u2 := by
    intro a ha
    apply tm2 a
    intro j _ hj eq
    have h := ha (0x3600, 0x38d0) (by simp)
    rw [eq, bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at h
    unfold pairA at h; omega
  have m_all : MemEqOutside chRng s t := fun a ha => (mt2 a ha).trans (mu1 a ha)
  have notPair (a : Nat) (h : a < 0x3600 ∨ a = 0x37e8 ∨ a = 0x37f0) :
      ∀ j, 0 ≤ j → j < 10 → BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (pairA j + 16) := fun j _ hj =>
    ofNat_ne (by omega) (by unfold pairA; omega) (by unfold pairA; omega)
  have u1_x24 : u1.getReg .x24 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) := by
    rw [← hr.x8, ← hr.x19]; rfl
  have u2_x24 : u2.getReg .x24 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) :=
    (ru2 .x24 (by decide)).trans u1_x24
  refine ⟨t, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, ?_, r13, m_all⟩
  refine ⟨rfl, ru2 .x5 (by decide), ru2 .x11 (by decide), ru2 .x12 (by decide), rfl, u2_x24,
    ru2 .x22 (by decide), u2_x24, ru2 .x25 (by decide), ru2 .x26 (by decide), ru2 .x27 (by decide), rfl,
    ?_, ?_, ?_, ?_⟩
  · change u2.getMem 0x1008#64 = _
    rw [tm2 0x1008#64 (notPair 0x1008 (by omega)), ← hr.x18]; rfl
  · intro i hi
    change u2.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
    rw [tm2 _ (notPair (0x1020 + 8*i) (by omega))]
    interval_cases i <;> rfl
  · intro i hi
    have h10 : (row91 l).m + 3 ≤ 10 := by fin_cases l <;> decide
    exact tw2 i (Nat.zero_le i) (by omega)
  · intro i hi
    have pad : l.val % 2 ≠ 0 ∧ i = 6 := by
      fin_cases l <;> simp only [S54F.Row.pad] at hi
      · change i < 6 ∧ 12 ≤ 2*i+1 at hi; omega
      · change i < 7 ∧ 13 ≤ 2*i+1 at hi; exact ⟨by decide,by omega⟩
      · change i < 6 ∧ 12 ≤ 2*i+1 at hi; omega
      · change i < 7 ∧ 13 ≤ 2*i+1 at hi; exact ⟨by decide,by omega⟩
    rw [pad.2]
    change u2.getMem 0x37e8#64 = 0#64 ∧ u2.getMem 0x37f0#64 = 0#64
    rw [tm2 0x37e8#64 (notPair 0x37e8 (by omega)), tm2 0x37f0#64 (notPair 0x37f0 (by omega))]
    exact ⟨rfl, rfl⟩

/-- The remaining fold body starts with the first chain and ends after the leaf hash. -/
def covCyc (l : Nat) : Nat := if l % 2 = 0 then 12821 else 11741
def leafCyc (l : Nat) : Nat := covCyc l + 154

def CoveredSpec : Prop :=
  ∀ {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}, Env s0 gd p authTop →
  ∀ (l : Fin 4) {s : MachineState} {tree lf : Nat} {ds : List Nat},
    lf < 1024 → PairedVerify.WotsOK l ds → PairedVerify.FoldOK l ds → Fr s0 s → LR s0 l tree lf s → WDigs s ds (htL l) →
    Prepared l tree lf s → s.getReg .x1 = BitVec.ofNat 64 (row91 l).plain →
    s.getReg .x20 = ADDR_WOTS_DIGS →
    s.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) → s.getReg .x23 = BitVec.ofNat 64 (tabBase l) →
    SimRun verifyImage s (some <$> PairedVerify.foldLeafM l tree lf (p.non l) ds (fun c => p.chainLike (1 + htChainOff l + c)))
      (covCyc l.val) (fun t o c => RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c (covCyc l.val) (PairedVerify.verifySteps l + 1) ∧
        ∃ nd, o = some nd ∧ t.pc = pcv 154 ∧ InLeaf l nd ∧ NodeRegs t .x10 .x11 .x12 nd)

theorem leaf_spec (V : Env s0 gd p authTop) (X : CoveredSpec) {s : MachineState} {l tree lf : Nat} {ds : List Nat}
    (hl : l < 4) (hlf : lf < 1024) (hds : PairedVerify.WotsOK l ds) (hF : Fr s0 s)
    (hR : LR s0 l tree lf s) (hD : WDigs s ds (htL l)) (hpc : s.pc = pcv 96) :
    SimRun verifyImage s (leafO l tree lf (p.non l) ds fun c => p.chainLike (1 + htChainOff l + c)) (leafCyc l) (fun t o c =>
      RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c (leafCyc l) (PairedVerify.verifySteps l + 1) ∧
      match o with
      | none => t.pc = pcv 240
      | some nd => t.pc = pcv 154 ∧ InLeaf l nd ∧ NodeRegs t .x10 .x11 .x12 nd) := by
  obtain ⟨u,st,pc,ru,mu,x1,x20,x21,x23⟩ := coverage_run V ⟨l,hl⟩ hF hR hpc hds hD
  simp only at st pc
  unfold leafO
  by_cases ok : PairedVerify.FoldOK l ds
  · rw [if_pos ok] at st pc ⊢
    have fu : Fr s0 u := fun a ha => (mu a).trans (hF a ha)
    let layer : Fin 4 := ⟨l,hl⟩
    have lu := hR.keep ru (by decide)
    obtain ⟨v,sv,pv,rv,mv⟩ := prepare_run layer lu pc
    have fv := fu.step mv (by simp)
    have dv : WDigs v ds (htL l) := by
      intro i hi
      have bound := (htL_le l hl).1
      refine (mv _ ?_).trans ((mu _).trans (hD i hi))
      rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
      simp only [chRng, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      omega
    have run := X V layer hlf hds ok fv (lu.keep rv (by decide)) dv pv
      ((rv .x1 (by decide)).trans x1)
      ((rv .x20 (by decide)).trans x20) ((rv .x21 (by decide)).trans x21) ((rv .x23 (by decide)).trans x23)
    have hcov : covCyc ↑layer = covCyc l := rfl
    rw [hcov] at run
    have hinit : initSteps layer ≤ 19 := by unfold initSteps; split <;> decide
    have rs : RegsPreserved lfClob s v := ru.trans rv (by decide) (by decide)
    have hleaf : (initSteps layer + 82) + setupLen layer + covCyc l ≤ leafCyc l := by
      unfold leafCyc setupLen; omega
    refine (simPre (st.trans sv) run (Q := _) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t o c ⟨rt,mt,ct,nd,rfl,post⟩
    exact ⟨rs.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ((mv.trans mt) a ha).trans (mu a),
      costMono (costAdd (costSteps _ _) ct) (by omega) (by simp [layer]), post⟩
  · have hinit : initSteps ⟨l,hl⟩ ≤ 19 := by unfold initSteps; split <;> decide
    have hfail : initSteps ⟨l,hl⟩ + 83 ≤ leafCyc l := by
      unfold leafCyc covCyc; split_ifs <;> omega
    rw [if_neg ok] at st pc ⊢
    exact (simPure _ st ⟨ru.mono (by decide), fun a _ => mu a,
      costMono (costSteps _ _) (by omega) (by omega), pc⟩).conseq (by omega) (fun _ _ _ h _ => h)

/-! ### One layer -/

theorem verifyLayerM_eq (q : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (msg : Node × Node) :
    PairedVerify.verifyLayerM q sg pkSum authTop l msg = (hQuery (wireHWots l (htTree l q.nat) (q.leafAt l) (ctrAt sg l) msg.1 msg.2) >>= fun a => match headO sg l a with
      | none => pure none
      | some (ds, auth0) => leafO l (htTree l q.nat) (q.leafAt l) (sg.non l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun o => match o with
          | none => pure none
          | some la => tailM q sg pkSum authTop auth0 l la) := by
  unfold PairedVerify.verifyLayerM
  refine bind_congr fun a => ?_
  unfold headO leafO
  rcases PairedVerify.decodeHWots l a with _ | ⟨ds, c⟩
  · rfl
  simp only
  by_cases h : PairedVerify.FoldOK l ds
  · rw [if_neg (not_not.2 h)]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_pos h, bind_map_left]; rfl
  · rw [if_pos h]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_neg h, pure_bind]

/-- Memory that a layer changes: neither the saved return address nor anything that the next layer reads. -/
abbrev lyRng (s0 : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), (spn s0 - 64, spn s0), (spn s0 + 104, spn s0 + 160)]

/-- The same before the climb: the slot address stays. -/
abbrev hlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), (spn s0 - 64, spn s0)]

def lySteps (l : Nat) : Nat := if l % 2 = 0 then 25191 else 24111
def lyCycs (l : Nat) : Nat := if l % 2 = 0 then 27915 else 25657
def sumStps : Nat → Nat → Nat
  | 0, l => lySteps l
  | n + 1, l => lySteps l + sumStps n (l + 1)
def sumCycs : Nat → Nat → Nat
  | 0, l => lyCycs l
  | n + 1, l => lyCycs l + sumCycs n (l + 1)

theorem layer_spec (V : Env s0 gd p authTop) (X : CoveredSpec) (PK : PackedSpec) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 16)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (hm : MsgAt s0 s msg) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (PairedVerify.verifyLayerM gd.pos p (keyResidue s0) authTop l msg) (lySteps l) (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧ Cost c (lyCycs l) (PairedVerify.verifySteps l + 11 + (if l = 3 then 2 else 0)) ∧
      match o with
      | none => t.pc = pcv 240
      | some r => Done gd.pos s0 t l r) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (leafAt_lt gd.pos l hl) (by have := (htL_le l hl).2.2.2.2.2.1; omega)
  have sub : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ lyRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (lyRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have sub' : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ hlRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (hlRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have big : ∀ {t : MachineState}, MemEqOutside (lyRng s0) s t → Fr s0 t := fun h => hF.step h (by
    simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)
  rw [verifyLayerM_eq]
  have h_st : 49 + 11117 + (leafCyc l + 1050) = lySteps l := by
    interval_cases l <;> rfl
  have h_cy : 48 + (1054 + 37 * htL l + 27 * htV l) + leafCyc l + 1100 = lyCycs l := by
    interval_cases l <;> rfl
  have h1 := SimRun.then_steps_var (M := 11117) (head_hash V hl hF hpc hx2 hx8 hm.1 hm.2)
    (Q := fun t a c => LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ RegsPreserved allClob s t ∧ MemEqOutside (hlRng s0) s t ∧ Cost c (48 + (1054 + 37 * htL l + 27 * htV l)) 1 ∧
      match headO p l a with
      | none => t.pc = pcv 240
      | some (ds, nd) => t.pc = pcv 96 ∧ PairedVerify.WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd) (by
    rintro u a c ⟨u1, u2, u3, u4, u5, u6, u7⟩ _
    obtain ⟨t, n, cyc, hn, hcyc, st, tr, tm, hT⟩ := head_ans V hl (hF.step u6 (by simp)) u1 u2 u3 u4
    exact ⟨n, cyc, t, hn, st, u3.keep tr (by decide), (u5.mono (by decide)).trans tr hid (by decide), (sub' _ (by simp) u6).trans (sub' _ (by simp) tm),
      costMono (costAdd u7 (costSteps _ _)) (by omega) (by decide), hT⟩)
  refine (SimRun.bind_flat h1 (m₂ := leafCyc l + 1050) (fun t a c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3h, t4, t5⟩ := ht
  have t3 : MemEqOutside (lyRng s0) s t := sub _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) t3h
  cases hO : headO p l a with
  | none =>
    rw [hO] at t5
    exact (simPure _ (Steps.refl t) ⟨t2, t3, costMono (costAdd t4 (costSteps 0 0)) (by omega) (by omega), t5⟩).conseq (by omega) (fun _ _ _ h _ => h)
  | some x =>
    obtain ⟨ds, nd⟩ := x
    rw [hO] at t5
    obtain ⟨q1, q2, q3, q4⟩ := t5
    refine SimRun.bind_flat (leaf_spec V X hl hlf q2 (big t3) t1 q3 q1) (fun u o c' hu _ => ?_)
    obtain ⟨u3, u4, u5, u1⟩ := hu
    have mu := t3.trans (sub _ (by simp) u4)
    rcases o with _ | la
    · exact (simPure _ (Steps.refl u) ⟨t2.trans u3 hid (by decide), mu, costMono (costAdd t4 (costAdd u5 (costSteps 0 0))) (by omega) (by omega), u1⟩).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨u1, hin, u2⟩ := u1
    have n0 : A0 u nd := by
      have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → u.getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        u4 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl <;> simp only <;> omega)
      exact ⟨(mq _ (by omega) (by omega)).trans q4.1, (mq _ (by omega) (by omega)).trans q4.2.1, (mq 0x1370 (by omega) (by omega)).trans q4.2.2.1,
        (mq 0x1378 (by omega) (by omega)).trans q4.2.2.2.1, q4.2.2.2.2⟩
    have hPu : PtrAt s0 u (laySlot gd.pos l) := ((t3h.trans (sub' _ (by simp) u4)) _ (by
      intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)).trans hP
    refine (tail_spec PK V (big mu) hl (t1.keep u3 (by decide)) u1 hin.inMerkle u2 n0 hPu).conseq le_rfl ?_
    rintro v o k ⟨r, rfl, v1, v2, v3, v4⟩ _
    exact ⟨(t2.trans u3 hid (by decide)).trans v2 hid hid, mu.trans (sub _ (by simp) v3), costMono (costAdd t4 (costAdd u5 v4)) (by omega) (by omega), v1⟩

/-! ### All layers -/

/-- Compressions of layers `l` to `l + n`. -/
def blks : Nat → Nat → Nat
  | 0, l => PairedVerify.verifySteps l + 11 + (if l = 3 then 2 else 0)
  | n + 1, l => PairedVerify.verifySteps l + 11 + (if l = 3 then 2 else 0) + blks n (l + 1)

theorem layers_spec (V : Env s0 gd p authTop) (X : CoveredSpec) (PK : PackedSpec) : ∀ (n l : Nat) (msg : Node × Node) (s : MachineState), l + n = 3 → Fr s0 s → s.pc = pcv 16 →
    s.getReg .x2 = BitVec.ofNat 64 (spn s0) → s.getReg .x8 = BitVec.ofNat 64 l → MsgAt s0 s msg → PtrAt s0 s (laySlot gd.pos l) →
    SimRun verifyImage s (PairedVerify.layersM gd.pos p (keyResidue s0) authTop n l msg) (sumStps n l) (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧
      Cost c (sumCycs n l) (blks n l) ∧ match o with
      | none => t.pc = pcv 240
      | some pk => t.pc = pcv 238 ∧ PackedAt t pk) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  intro n
  induction n with
  | zero =>
    intro l msg s hn hF hpc hx2 hx8 hm hP
    rw [PairedVerify.layersM]
    refine (SimRun.bind_flat (layer_spec V X PK (by omega) hF hpc hx2 hx8 hm hP) (m₂ := 0) (fun t o c ht _ => ?_)).conseq (by simp [sumStps]) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by simp [sumCycs]) le_rfl, t4⟩
    · rcases t4 with ⟨h, _⟩ | ⟨_, q1, q2⟩
      · omega
      · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by simp [sumCycs]) le_rfl, q1, q2⟩
  | succ n ih =>
    intro l msg s hn hF hpc hx2 hx8 hm hP
    rw [PairedVerify.layersM]
    refine (SimRun.bind_flat (layer_spec V X PK (by omega) hF hpc hx2 hx8 hm hP) (m₂ := sumStps n (l + 1)) (fun t o c ht _ => ?_)).conseq (by simp [sumStps]) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact (simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by simp [sumCycs]) (by unfold blks; omega), t4⟩).conseq (by simp [sumStps]) (fun _ _ _ h _ => h)
    · rcases t4 with ⟨_, q1, q2, q3, q5⟩ | ⟨h, _⟩
      swap
      · omega
      have hFt : Fr s0 t := hF.step t2 (by
        simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        omega)
      refine (ih (l + 1) m t (by omega) hFt q1 ((t1 .x2 (by decide)).trans hx2) q2 q3 q5).conseq le_rfl ?_
      rintro u o c' ⟨u1, u2, u3, u4⟩ _
      exact ⟨t1.trans u1 hid hid, t2.trans u2, costMono (costAdd t3 u3) (by simp [sumCycs]) le_rfl, u4⟩

/-! ### Entry and exit -/

theorem entry (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    ∃ t, Steps verifyImage s0 16 16 t ∧ t.pc = pcv 16 ∧ t.getReg .x2 = BitVec.ofNat 64 (spn s0) ∧ t.getReg .x8 = BitVec.ofNat 64 0 ∧ MsgAt s0 t msg ∧ PtrAt s0 t (laySlot gd.pos 0) ∧
      t.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 ∧ RegsPreserved [.x2, .x5, .x6, .x8] s0 t ∧ Fr s0 t := by
  have hsp := V.spn_spec
  have e2 : s0.getReg .x2 = BitVec.ofNat 64 (spn s0 + 160) := by rw [← hsp.2.2.2]; simp
  have hk : ∀ k ≤ 160, s0.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - 160 + k) = BitVec.ofNat 64 (spn s0 + k) := fun k hk => by
    rw [e2, bv_ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have o0 : s0.getReg .x2 + 18446744073709551456#64 = BitVec.ofNat 64 (spn s0 + 0) := hk 0 (by decide)
  have o104 : s0.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (spn s0 + 104) := hk 104 (by decide)
  have o112 : s0.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (spn s0 + 112) := hk 112 (by decide)
  have o120 : s0.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (spn s0 + 120) := hk 120 (by decide)
  have o128 : s0.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (spn s0 + 128) := hk 128 (by decide)
  have o136 : s0.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (spn s0 + 136) := hk 136 (by decide)
  have o144 : s0.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (spn s0 + 144) := hk 144 (by decide)
  have o152 : s0.getReg .x2 + 18446744073709551608#64 = BitVec.ofNat 64 (spn s0 + 152) := hk 152 (by decide)
  have gU : s0.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := V.dig.uLog
  have hU : gd.pos.uLog < 32 := by
    have h1 := shallow_le 1 _ (by decide) gd.pos.lf1.isLt
    have h3 := shallow_le 3 _ (by decide) gd.pos.lf3.isLt
    unfold HTPos.uLog HTPos.sh; omega
  have ne : ∀ k < 160, BitVec.ofNat 64 (spn s0 + k) ≠ 4376#64 := fun k hk => ofNat_ne (b := 4376) (by omega) (by decide) (by omega)
  have s1 := stp b0 (by decide) s0 hpc (by
    simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    simp [sp_valid V, ne, show accessValid 4376#64 8 = true by decide, Ne.symm (ne _ _)]
    exact ⟨(ne 0 (by decide)).symm, sp_valid V 0 (by decide) (by decide)⟩)
  have wU : BitVec.ofNat 64 gd.pos.uLog <<< 5 + 12448#64 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) := by
    rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega)]; exact (bv_ofNat_add _ 12448).trans (congrArg _ (by simp only [laySlot, mnodeA]; omega))
  have g : ∀ k < 160, (b0.res.toState s0).getMem (BitVec.ofNat 64 (spn s0 + k)) = if k = 152 then BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) else if k = 144 then s0.getReg .x15 else if k = 136 then s0.getReg .x14 else if k = 128 then s0.getReg .x13 else if k = 120 then s0.getReg .x12 else if k = 112 then s0.getReg .x11 else if k = 104 then s0.getReg .x10 else if k = 0 then s0.getReg .x1 else
      s0.getMem (BitVec.ofNat 64 (spn s0 + k)) := fun k hk => by
    rw [← wU, ← gU]
    simp only [Result.toState, SymState.toState_getMem, b0.res, memEval, Addr.eval, E.eval, BinOp.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    simp only [sp_eq V k _ hk, Nat.reduceLT]
    rfl
  refine ⟨_, s1, rfl, o0, rfl, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, g 152 (by decide), ?_, SymState.regsPreserved rfl s0 _, fun a ha => ?_⟩
  · exact (g 104 (by decide)).trans hL.1
  · exact (g 112 (by decide)).trans hL.2.1
  · exact (g 120 (by decide)).trans hL.2.2
  · exact (g 128 (by decide)).trans hR.1
  · exact (g 136 (by decide)).trans hR.2.1
  · exact (g 144 (by decide)).trans hR.2.2
  · exact g 0 (by decide)
  · have h := ha (stk s0 224) (by simp)
    simp only [stk, hsp.2.2.2] at h
    apply memEval_eq_of_ne
    simp only [b0.res, List.forall_mem_cons, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega)

/-- `hv_ret`. -/
theorem leave (V : Env s0 gd p authTop) {s : MachineState} (hpc : s.pc = pcv 241) (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0))
    (hra : s.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsp := V.spn_spec
  have s1 := stp b241 (by decide) s hpc (by
    simp only [Result.obligs, b241.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2, and_true]
    exact (sp_off (s0 := s0) 0).symm ▸ sp_valid V 0 (by decide) (by decide))
  refine ⟨_, s1, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState, SymState.toState_pc, b241.res, E.eval, BinOp.eval, hx2, hra]; rfl
  · simp only [Result.toState, SymState.toState_getReg, b241.res, RegFile.get, E.eval, BinOp.eval, hx2]
    refine (sp_off 160).trans ?_
    rw [← hsp.2.2.2]; simp

theorem run_spec (X : CoveredSpec) (PK : PackedSpec) (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s0 (PairedVerify.layersM gd.pos p (keyResidue s0) authTop 3 0 msg) 107165 (fun t r c =>
      Ret s0 t allClob (rng s0) ∧ Cost c 107165 (blks 3 0) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some pk => t.getReg .x10 = 1#64 ∧ PackedAt t pk) := by
  have hsp := V.spn_spec
  have hss : sumStps 3 0 = 98604 ∧ sumCycs 3 0 = 107144 := by decide
  obtain ⟨u, s1, u1, u2, u3, u4, uP, u5, u6, u7⟩ := entry V hpc hL hR
  have h := simPre s1 ((layers_spec V X PK 3 0 msg u rfl u7 u1 u2 u3 u4 uP).conseq le_rfl fun _ _ _ a _ => a) (Q := fun t o c => RegsPreserved allClob u t ∧ MemEqOutside (lyRng s0) u t ∧ Cost c 107160 (blks 3 0) ∧
      match o with
      | none => t.pc = pcv 240
      | some pk => t.pc = pcv 238 ∧ PackedAt t pk) (fun t o c ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, costMono (costAdd (costSteps _ _) h3) (by omega) (by decide), h4⟩)
  refine (SimRun.then_steps_var (M := 5) h (Q := _) (fun t o c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4⟩ := ht
  -- the return, after `a0` is set
  have fin : ∀ (v : MachineState) (n : Nat) (x : Word), n ≤ 2 → Steps verifyImage t n n v → v.pc = pcv 241 → v.getReg .x10 = x → RegsPreserved [.x10] t v →
      (∀ a, v.getMem a = t.getMem a) → ∃ w, Steps verifyImage t (n + 3) (n + 3) w ∧ Ret s0 w allClob (rng s0) ∧ w.getReg .x10 = x ∧ ∀ a, w.getMem a = t.getMem a := by
    intro v n x _ sv vp v10 vr vm
    have hra : v.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 := by
      rw [vm, t2 _ (by
        intro r hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega), u5]
    obtain ⟨w, sw, w1, w2, w3, w4⟩ := leave V vp (((vr .x2 (by decide)).trans (t1 .x2 (by decide))).trans u2) hra
    refine ⟨w, sv.trans sw, ⟨w1, fun r hr => ?_, ?_⟩, (w3 .x10 (by decide)).trans v10, fun a => (w4 a).trans (vm a)⟩
    · by_cases h2 : r = .x2
      · rw [h2, w2]
      · have e1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
        have e8 : r ≠ .x8 := fun h => hr (h ▸ by decide)
        have e5 : r ≠ .x5 := fun h => hr (h ▸ by decide)
        have e6 : r ≠ .x6 := fun h => hr (h ▸ by decide)
        have e10 : r ≠ .x10 := fun h => hr (h ▸ by decide)
        rw [w3 r (by simp [h2, e1]), vr r (by simp [e10]), t1 r hr, u6 r (by simp [h2, e5, e6, e8])]
    · refine Fr.step u7 (rs := lyRng s0) (fun a ha => ((w4 a).trans (vm a)).trans (t2 a ha)) ?_
      simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
      omega
  rcases o with _ | pk
  · obtain ⟨w, sw, w1, w2, _⟩ := fin _ _ 0#64 (by decide) (stp b240 (by decide) t t4 (by simp [Result.obligs, b240.res, Oblig.all])) rfl rfl (SymState.regsPreserved rfl t _)
      (SymState.memEq_of_nil rfl t _)
    exact ⟨_, _, w, by decide, sw, w1, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), w2⟩
  · obtain ⟨hp4, hraw⟩ := t4
    obtain ⟨w, sw, w1, w2, w3⟩ := fin _ _ 1#64 (by decide) (stp b238 (by decide) t hp4 (by simp [Result.obligs, b238.res, Oblig.all])) rfl rfl (SymState.regsPreserved rfl t _)
      (SymState.memEq_of_nil rfl t _)
    exact ⟨_, _, w, by decide, sw, w1, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), w2, (w3 _).trans hraw.1, (w3 _).trans hraw.2⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
end
