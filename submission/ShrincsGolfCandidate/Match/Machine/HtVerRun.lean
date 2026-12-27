import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf
import ShrincsGolfCandidate.Match.Machine.HtVerPath
import ShrincsGolfCandidate.Match.Machine.FtsVerLevel
import ShrincsGolfCandidate.Match.Machine.PkWords
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.FoldImg

section E1HtVerHead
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

shrincs_block b16 := follow { noAlias := true } (pcv 16) (sl 16 45) SymState.init [(hashPC,hashBody)]
shrincs_block b65 := symRun { noAlias := true } (sl 62 7) (pcv 62) 60
shrincs_block b72 := symRun { noAlias := true } (sl 69 2) (pcv 69) 60
theorem hi_ltk {V : Nat} (k : Nat) (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> k).ult 135#64 = decide (V < 135 * 2 ^ (64 + k)) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), show (135#64 : Word).toNat = 135 from rfl]
  refine decide_eq_decide.2 ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), pow_add]

shrincs_block b89 := symRun { noAlias := true } (sl 86 2) (pcv 86) 60

theorem rad_check {s : MachineState} {l V : Nat} (hV : V < 2 ^ 128) (hpc : s.pc = pcv 86)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (V / 2 ^ 64) >>> 56) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = (if V < LEAF_RADIX l then pcv 88 else 0x10b8#64) ∧ RegsPreserved [.x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := stp b89 (by decide) s hpc (by simp [Result.obligs, b89.res, Oblig.all])
  refine ⟨_, st, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  change (if (!BitVec.ult (s.getReg .x28) 135#64) = true then 0x10b8#64 else pcv 88) = _
  rw [h28, hi_ltk 56 hV, show 135 * 2 ^ (64 + 56) = LEAF_RADIX l from rfl]
  by_cases h : V < LEAF_RADIX l
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

shrincs_block b74 := symRun { noAlias := true } (sl 71 15) (pcv 71) 60
shrincs_block b91 := symRun { noAlias := true } (sl 88 3) (pcv 88) 60
shrincs_block bAuth := symRun { noAlias := true } ((helperWords.drop 38).take 4) 0x2690#64 60
shrincs_block b94 := symRun { noAlias := true } (sl 91 2) (pcv 91) 60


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
    SimRun verifyImage s (hQuery (wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2)) 51 (fun t a c =>
      t.pc = pcv 62 ∧ HoutAt t a ∧ LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ t.getReg .x12 = BitVec.ofNat 64 0x1040 ∧ RegsPreserved headClob s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 50 1) := by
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
  have s1 := follow_run b16 (code_sl 16 45 (by decide)) ⟨hashAt,trivial⟩ s hpc (by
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
  have p1 : (b16.res.toState s).pc = pcv 61 := rfl
  generalize b16.res.toState s = u at *
  have hq : hashInput u = wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2 := by
    unfold wireHWots
    apply hashInput_eq_mkQuery u (BitVec.ofNat 64 0x1000) 1 (by decide) _ u10 u11 (by decide) (by decide)
    intro j hj
    obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := wm
    rw [bv_ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3, w4, w5, w6, w7]
  have hh := hash_step 61 0x1000 1 _ (by decide) (by decide) p1 u5 u10 u11 u12 (by decide) (by decide) (by decide) hq (mkQuery_blocks 1 (by decide) _)
  refine (simPre s1 hh (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t a c ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, ⟨(h3 _).trans u2, (h3 _).trans u8, (h3 _).trans u9, (h3 _).trans u18, (h3 _).trans u19⟩, (h3 _).trans u12, fun r hr => (h3 r).trans (r1 r hr),
    m1.trans h4, costMono (costAdd (costSteps _ _) h5) (by decide) (by decide)⟩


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

theorem auth_store {z : MachineState} {nd : Node} (hp : z.pc = pcv 88)
    (hz : z.getReg .x5 = 0x1000#64) (h0 : z.getReg .x30 = nodeLo0 nd)
    (h1 : z.getReg .x31 = nodeLo1 nd) (hh : nodeHiBit nd = 0) :
    ∃ y, Steps verifyImage z 9 9 y ∧ y.pc = ClipVerify.pc ∧ y.getReg .x1 = pcv 93 ∧
      y.getReg .x10 = z.getReg .x9 ∧ y.getReg .x11 = z.getReg .x11 ∧ y.getReg .x12 = z.getReg .x12 ∧
      RegsPreserved callerClob z y ∧ MemEqOutside [(0x1360,0x1380)] z y ∧ A0 y nd := by
  have st := stp b91 (by decide) z hp (by
    simp only [Result.obligs, b91.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hz]
    decide)
  let u := b91.res.toState z
  have hu : u.getReg .x5 = 0x1000#64 := hz
  have su := symRun_sound bAuth (CodeAt.sub codeAt_helpers 38 4 (by rw [helperWords_length]; decide)) u rfl (by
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

theorem head_ans (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {a : BitVec 256} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 62) (hA : HoutAt s a)
    (hR : LR s0 l tree lf s) (hx12 : s.getReg .x12 = BitVec.ofNat 64 0x1040) :
    ∃ t n cyc, n ≤ 11117 ∧ cyc ≤ (1054 + 37 * htL l + 27 * htV l) ∧ Steps verifyImage s n cyc t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (hdRng s0) s t ∧
      match headO p l a with
      | none => BadPC t
      | some (ds, nd) => t.pc = pcv 93 ∧ PairedVerify.WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd := by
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
  have l1 : (b65.res.toState s).getReg .x1 = pcv 69 := rfl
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
  have s3 := stp b72 (by decide) v (by rw [p2, l1]; decide) (by
    simp only [Result.obligs, b72.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]; exact hval 8 (by decide))
  have p3 : (b72.res.toState v).pc = if Q < K_HIT_144 * htCarryT l then pcv 71 else 0x10b8#64 := by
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
    exact ⟨w, _, _, by change 7 + k2 + 2 ≤ _; omega, by change 7 + y2 + 2 ≤ _; omega, s123, r3, fun a _ => m3 a, Or.inl p3⟩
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
  have p4 : (b74.res.toState w).pc = pcv 86 := rfl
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
    exact ⟨z, _, _, by change 7 + k2 + 2 + 15 + 2 ≤ _; omega, by change 7 + y2 + 2 + b74.res.cycles + 2 ≤ _; omega, s1234, r4', fun a _ => m4' a, Or.inl p5r⟩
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
  obtain ⟨t, k6, y6, hk6, hy6, s6, ⟨p6, r6, m6⟩, D⟩ := ClipVerify.run clip_at y ⟨l,hl⟩ p5 rk hrk
    ⟨by rw [x2n]; omega, by rw [x2n]; omega, by rw [x2n]; unfold MEMORY_BYTES; omega⟩
    (by rw [x2n]; have h := V.spHi; unfold Mid.bookBase at h; unfold WDp.Dual.metaBase; omega)
    (Mid.Pack.data_slices (V.extra hFy)).2.1 (V.rodata hFy) x10 x11' x12'
  have hst : stk y 64 = (spn s0 - 64, spn s0) := by unfold stk; rw [x2n]
  rw [hst] at m6
  refine ⟨t, _, _, ?_, ?_, s15.trans s6, r5.trans r6 hid hid, fun a ha => ?_, p6.trans (by rw [l5]; decide), dual_ok hl hrk, D, ?_⟩
  · change 7 + k2 + 2 + 15 + 2 + 9 + k6 ≤ _; omega
  · change y6 ≤ 787 + 37 * htL l + 27 * PairedVerify.verifySteps l at hy6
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
end E1HtVerHead

section E1HtVerClimb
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

shrincs_block b174 := symRun { noAlias := true } (sl 156 2) (pcv 156) 60
shrincs_block b181 := symRun { noAlias := true } (sl 163 4) (pcv 163) 60
shrincs_block b185 := symRun { noAlias := true } (sl 167 5) (pcv 167) 60
shrincs_block b190 := symRun { noAlias := true } (sl 172 4) (pcv 172) 60
shrincs_block b194 := symRun { noAlias := true } (sl 176 12) (pcv 176) 60
shrincs_block b206 := symRun { noAlias := true } (sl 188 1) (pcv 188) 60
shrincs_block b207 := symRun { noAlias := true } (sl 189 4) (pcv 189) 60

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

def climbN (l : Nat) : Nat := if l = 3 then 9 else htHeight l - 1
theorem climbN_le : ∀ l < 4, climbN l ≤ 9 := by decide

def atPc (l k : Nat) : Word := if k < climbN l then pcv 156 else pcv 193

def keyResidue (s : MachineState) := (s.getMem 0x3530#64).toNat

def topResidue (lo hi key : Word) : Word :=
  let r := residue lo hi 2621440#64 1048576#64
  let q := r >>> 19
  r + ((rv64_remu (key + 5#64 - q) 5#64 - q) <<< 19)

theorem topResidue_eq {x : Node} (hx : nodeHiBit x = 0) {k : Nat} (hk : k < 5) :
    (topResidue (nodeLo0 x) (nodeLo1 x) (BitVec.ofNat 64 k)).toNat =
      x.toNat % 524288 + (k + 5 - x.toNat / 524288 % 5) % 5 * 524288 := by
  let a := x.toNat % 2621440
  have ha : a < 2621440 := Nat.mod_lt _ (by decide)
  have he : residue (nodeLo0 x) (nodeLo1 x) 2621440#64 1048576#64 = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by omega)]
    exact residue_eq (m := 2621440) (by decide) (by decide) (Pk.noHigh hx)
  have hshr : BitVec.ofNat 64 a >>> 19 = BitVec.ofNat 64 (a / 524288) := by
    simpa only [show 2 ^ 19 = 524288 from rfl] using bv_shr_ofNat_eq a 19 (by omega)
  have hsh : ∀ q < 5, ∀ q' < 5,
      ((BitVec.ofNat 64 q' - BitVec.ofNat 64 q) <<< 19).toNat =
        if q ≤ q' then (q' - q) * 524288 else 2 ^ 64 - (q - q') * 524288 := by decide
  have hmod : a / 524288 = x.toNat / 524288 % 5 := by unfold a; omega
  have hr : a % 524288 = x.toNat % 524288 := by unfold a; omega
  rw [topResidue, he, hshr, show (5#64 : Word) = BitVec.ofNat 64 5 from rfl, bv_ofNat_add,
    bv_ofNat_sub (by omega) (by omega), rv64_remu_ofNat _ 5 (by omega) (by decide) (by decide),
    BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), hsh _ (by omega) _ (Nat.mod_lt _ (by decide))]
  rw [← hr, ← hmod]
  split_ifs <;> omega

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

abbrev jp (i : Nat) := 0x25f8#64 + BitVec.ofNat 64 (4 * i)
def js (i n : Nat) := (helperWords.drop i).take n

theorem jstep {r : Result} {i n : Nat} (hr : symRun {} (js i n) (jp i) n = some r)
    (h : i + n ≤ 144) (s : MachineState) (hpc : s.pc = jp i) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_helpers i n (by rw [helperWords_length]; exact h)) s hpc ho

shrincs_block j176 := symRun ⟨true⟩ (sl 158 1) (pcv 158) 60
shrincs_block jHtCheck := symRun {} (js 3 3) (jp 3) 3
shrincs_block jHtSlot := symRun {} (js 6 15) (jp 6) 15
shrincs_block jTop := symRun {} (js 21 17) (jp 21) 17
shrincs_block jCarry := symRun {} (js 15 6) (jp 15) 6

abbrev joinClob : List Reg := [.x1,.x6,.x7,.x28,.x29,.x30,.x31]

set_option maxHeartbeats 1500000 in
proof_archive 19271 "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"
end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
end E1HtVerClimb

section E1HtVerTail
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

shrincs_block b154 := symRun { noAlias := true } (sl 140 6) (pcv 140) 60
shrincs_block b164 := symRun { noAlias := true } (sl 146 1) (pcv 146) 60
shrincs_block b165 := symRun { noAlias := true } (sl 147 3) (pcv 147) 60
shrincs_block b168 := symRun { noAlias := true } (sl 150 6) (pcv 150) 60
shrincs_block b211 := symRun { noAlias := true } (sl 193 1) (pcv 193) 60
shrincs_block b212 := symRun { noAlias := true } (sl 194 2) (pcv 194) 60
shrincs_block b218 := symRun { noAlias := true } (sl 200 5) (pcv 200) 60
shrincs_block b223 := symRun { noAlias := true } (sl 205 7) (pcv 205) 60
shrincs_block b230 := symRun { noAlias := true } (sl 212 6) (pcv 212) 60
shrincs_block b236 := symRun { noAlias := true } (sl 218 2) (pcv 218) 60

theorem eq3 : ∀ l < 4, (BitVec.ofNat 64 l == 3#64) = decide (l = 3) := by decide

theorem codeAt_VF_leaf_pos : CodeAt verifyImage VF_PC_leaf_pos CODE_leaf_pos := by
  have link := CodeAt.sub codeAt_routines 79 7 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 79).take 7 = CODE_leaf_pos by decide +kernel] at link
  exact link

theorem codeAt_vf_root : CodeAt verifyImage PC_vf_root CODE_vf_root := by
  have link := CodeAt.sub codeAt_routines 941 2 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 941).take 2 = CODE_vf_root by decide +kernel] at link
  exact link

/-- Yukon #8 (idea: RKursatV, submission 0ba8e4cd): the 2-turn hash loop (`Pk.loopCode`). -/
def packedWords := Pk.loopCode
proof_archive 915 "fVLLbtpAFN3zFVfKxhbI8gsCtESiRBVZJEHQxyJCaGzfwZbxQ54xAUWRuqq67iafkA/pn+RLemcMlKpSV6N75pxzz70zEXIoWZhiNCkihOHoUH0tqkhAuw3Gg70LcMC53eMXnrtUGEG2E/qB7XoEdYBKu+/3/cGxdDj3EfFYul3b73edP2T7P1qOzB+EJ20PiX7obbZaMsaiwgxCSjuWqy1fNXlhCBMNwRarhO9vMrZGmE3OGH+PGexbADHbImySPFVIo7dEHRzdq6KWSY4CBr4HfReMYA/VIzwccL2j1QbztYyX8P7dFUQYJhGa5KxoIi4ewTgnW1FVlMrNtCRLUXmOznORf2MB7RSrHDdLYFIHJEvcsfBQtCJ6tpnWLUoMafiZMh6OiPb24xs8JRlhegfP8BQwQSODSvDcOa6JGBo/f+637z/JoLEwBEluWRhT9oVkEk0wqAPcqZy/XvRJECPoQyK/UAi32zM7Wi+sMqTBtD95wrwo5E1e1hIElBrJST1NSAil5RDV/gd1T+iUFjhWUnYKKKw1ylv6BvbO63r2Rc8ndhPDKvgd7YwQo0wXdXbPdQsyNE/yRZLN61ytQIAxS60KS2RSZWMm9AdgcLqlECnQGFdaAiCboYhOpx7t0qNNvdIFhZnjGqydo1KPr6/nq+n950/6tnklyq/9NJJaHyuWITWXGpgUQlInx3HApS/+Gw=="
shrincs_block br0 := symRun ⟨true⟩ CODE_vf_root PC_vf_root 60
shrincs_block br74 := symRun ⟨true⟩ ((packedCode.drop 73).take 1) (Pk.pc PC_vf_packed 73) 60

theorem dispatch {s : MachineState} {l : Nat} (hpc : s.pc = pcv 193)
    (hx : s.getReg .x8 = BitVec.ofNat 64 l) (hl : l < 4) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = (if l = 3 then PC_vf_packed else pcv 194) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := stp b211 (by decide) s hpc trivial
  have su := symRun_sound br0 codeAt_vf_root (b211.res.toState s) rfl trivial
  have ru : RegsPreserved [.x5] s (b211.res.toState s) := SymState.regsPreserved rfl s _
  refine ⟨_,st.trans su,?_,ru.trans (SymState.regsPreserved (clob := [.x5]) rfl _ _)
    (fun _ x => x) (fun _ x => x),fun _ => rfl⟩
  change (if (s.getReg .x8 != 3#64) = true then pcv 194 else PC_vf_packed) = _
  simp only [bne_iff_ne, ne_eq, hx]
  have hne : BitVec.ofNat 64 l = 3#64 ↔ l = 3 := by
    clear * - hl; revert l; decide
  simp only [hne]
  split_ifs <;> rfl

section
variable (PK : PackedSpec)
include PK in
proof_archive 1366 "lVRdaxNBFH33V1zwZReWJR+2tYUqtSAt0hob0IdShsnubHZIdmeYjzVBfPcf+NhH9Rf4rv+kv8Qzs6mNEQQTwiZ37r3n3HPPxNVCGdGQ5sVClMz4lj5YOqILXtSyFVPHnfhISa0Rs7ku6Jh00dHwcJwiuorRuXBXYk756ilOx4/3n6SPCK8k1FyqUtDPz/GJCo7QC+neioJGe/uhhUTkSil33mrvyJIOQYXgmfLuJET4pl0dilv0OZNoQTofAm4Q0mc7B6N4sKmyvrlneYFBB6vx3ngAksjpmeSquuSOEEn0Yuqb11XsjTZpSkexy1Q2V1CmE0ZW6/OGzwV4JZNFboQW3IE1WNLhmJIKaaCwICj1LNYSuQfdRqMB3X36QpMoN8aLuTGyyF8a3oTGLgZOlXXoMhzu0Qg8jmm2Rj81c1y2dHf71WfWZ9pnxmeNv7v9FlJKaTV3RU3JMvzEjrA4bCmZrakUhcQO0MO8p2tZMa0smWp5Qxhee8Rr3gkqwsKOgF4K0NueeHLKOlRF5hu/vFOmhFuO46B9SW79LDY5cVvpAzoY77CIaJUH1tboPtDGcMbnjWrVdkkWpOXEoCs1njhGvu8SXIu6yauevQ/rwEix2spGc1Ltck3Xv30GxW7IW9nOqZYQiVM96+0SQCTVASQBCktzZ3hroycRhyOSP+LBXlFTUeG6BLSJwQPYvWdyV4uWiZW0zjLrhEarRSA7TCPt5E348bdr/s8zftczo+CZ5yx80O7HdzKydUZR14NAYd1lLFuIdVZ1WdEF/7AIHAXtXGBl12ECZpVvS5qZA1yQf+0YGx5uLywNaB05IzvJl7G5WPHCBXSWDfFeCgYDZp3LwqMns9EVOdN1E/9+cMnmFqpaYTrAIBWNWbQD6+2AEAbINtetgAgnZUmQLgnfp1F1pKa9ZR7UcA9quB7eZYXrs7bI3h/6DbeQtcHYAaC++tEv"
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

def MsgAt (s0 t : MachineState) (m : Node × Node) : Prop := NdA t (spn s0 + 104) m.1 ∧ NdA t (spn s0 + 128) m.2
def PtrAt (s0 t : MachineState) (P : Nat) : Prop := t.getMem (BitVec.ofNat 64 (spn s0 + 152)) = BitVec.ofNat 64 (mnodeA P)


abbrev initClob : List Reg := [.x1, .x5, .x6, .x10, .x11, .x20, .x21, .x22, .x23, .x24, .x25, .x26]

theorem climb_init (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l tree P : Nat} (hl : l < 4) (hR : LR s0 l tree (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 140) {nd : Node} (hmk : InMerkle nd) (hn : NodeRegs s .x10 .x11 .x12 nd) (hP : PtrAt s0 s P) :
    ∃ t n, n ≤ 23 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 158 ∧ t.getReg .x5 = BitVec.ofNat 64 0x1360 ∧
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
  have p1 : (b154.res.toState s).pc = if l = 3 then pcv 147 else pcv 146 := by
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
  obtain ⟨v, n, hn1, s2, p2, x2, rv, m2⟩ : ∃ v n, n ≤ 1 ∧ Steps verifyImage u n n v ∧ v.pc = pcv 147 ∧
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
  have l3 : (b165.res.toState v).getReg .x1 = pcv 150 := rfl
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
  · change 6 + n + 3 + 7 + 6 ≤ 23; omega
  · exact ((ry .x20 (by decide)).trans (rv .x20 (by decide))).trans n1
  · exact ((ry .x21 (by decide)).trans (rv .x21 (by decide))).trans n2
  · exact ((ry .x22 (by decide)).trans (rv .x22 (by decide))).trans n3
  · exact (ry .x23 (by decide)).trans x2
  · simp only [Result.toState, SymState.toState_getReg, b168.res, RegFile.get, E.eval, BinOp.eval, y2, m4]
    exact (congrArg s.getMem (sp_off 152)).trans hP


theorem sp_frame (V : Env s0 gd p authTop) {a : Word} {ws : SymMem} {u : MachineState} (ha : a.toNat < spn s0 + 104 ∨ spn s0 + 160 ≤ a.toNat)
    (h : ∀ kv ∈ ws, ∃ k, 104 ≤ k ∧ k < 160 ∧ kv.1.eval u = BitVec.ofNat 64 (spn s0 + k)) : memEval u ws a = u.getMem a := by
  apply memEval_eq_of_ne
  intro kv hkv e
  obtain ⟨k, h1, h2, h3⟩ := h kv hkv
  have hs := V.spn_spec
  rw [h3] at e
  rw [e, bv_ofNat_toNat_of_lt (by omega)] at ha
  omega

abbrev nxClob : List Reg := [.x1, .x5, .x6, .x7, .x8, .x24, .x28, .x29, .x30, .x31]

theorem next_layer (V : Env s0 gd p authTop) {s : MachineState} {l tree lf P k idx : Nat} {cur sib : Node} (hl : l < 3) (hpc : s.pc = pcv 193) (hP : P < 36)
    (H : Nd s0 l tree lf P k idx 0 cur s) (hs : Sib s (mnodeA P) cur sib) :
    ∃ t n c, n ≤ 34 ∧ c ≤ 46 ∧ Steps verifyImage s n c t ∧ t.pc = pcv 16 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t (order idx cur sib) ∧ PtrAt s0 t (P + 1) ∧
      RegsPreserved nxClob s t ∧ MemEqOutside [(spn s0 + 104, spn s0 + 160)] s t := by
  have hid : ∀ r ∈ nxClob, r ∈ nxClob := fun _ h => h
  obtain ⟨u,s1,p1,rz,m1⟩ := dispatch hpc H.lr.x8 (by omega)
  rw [if_neg (by omega)] at p1
  have r1 : RegsPreserved nxClob s u := rz.mono (by decide)
  have u24 : u.getReg .x24 = _ := (rz .x24 (by decide)).trans H.x24
  have u8 : u.getReg .x8 = _ := (rz .x8 (by decide)).trans H.lr.x8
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
  have j := stp b212 (by decide) u p1 trivial
  have k := jstep jHtSlot (by decide) (b212.res.toState u) rfl (by
    simp only [Result.obligs, jHtSlot.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, Result.toState_getReg, b212.res, RegFile.get, u24]
    repeat' first | constructor | exact valid 0 (by decide) (by decide) | exact valid 8 (by decide) (by decide) |
      exact valid 16 (by decide) (by decide) | exact valid 24 (by decide) (by decide))
  let x := jHtSlot.res.toState (b212.res.toState u)
  have sx : Steps verifyImage s 20 32 x := (s1.trans j).trans k
  have px : x.pc = pcv 200 := by
    simp only [x, Result.toState_pc, jHtSlot.res, Result.toState_getReg, b212.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have rx : RegsPreserved nxClob s x :=
    (r1.trans (SymState.regsPreserved (clob := nxClob) rfl u _) hid hid).trans
      (SymState.regsPreserved (clob := nxClob) rfl _ _) hid hid
  have mx : ∀ a, x.getMem a = s.getMem a := m1
  have x6 : x.getReg .x6 = nodeLo0 sib := by
    refine Eq.trans ?_ g0
    simp only [x, Result.toState_getReg, jHtSlot.res, b212.res, RegFile.get, E.eval, BinOp.eval, u24,
      r1 .x20 (by decide), r1 .x21 (by decide), H.x20, H.x21, residue]
    rfl
  have x7 : x.getReg .x7 = nodeLo1 sib := by
    refine Eq.trans ?_ g8
    simp only [x, Result.toState_getReg, jHtSlot.res, b212.res, RegFile.get, E.eval, BinOp.eval, u24,
      r1 .x20 (by decide), r1 .x21 (by decide), H.x20, H.x21, residue]
    rfl
  have x24 : x.getReg .x24 = _ := u24
  have x8 : x.getReg .x8 = _ := u8
  clear_value x
  have x2 := (rx .x2 (by decide)).trans H.lr.x2
  have s2 := stp b218 (by decide) x px (by simp [Result.obligs, b218.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x2, o152, vs])
  have p2 : (b218.res.toState x).pc = if idx % 2 = 0 then pcv 205 else pcv 212 := by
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
  obtain ⟨y, n, hn, s3, p3, q3, t3, r3, m3⟩ : ∃ y n, n ≤ 7 ∧ Steps verifyImage v n n y ∧ y.pc = pcv 218 ∧ MsgAt s0 y (order idx cur sib) ∧ PtrAt s0 y (P + 1) ∧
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
  · change 20 + 5 + n + 2 ≤ 34; omega
  · change 32 + 5 + n + 2 ≤ 46; omega
  · simp only [Result.toState, SymState.toState_getReg, b236.res, RegFile.get, E.eval, BinOp.eval, r3 .x8 (by decide), w8]
    exact bv_ofNat_add _ _
  · simpa only [MsgAt, NdA, m4] using q3
  · exact (r2.trans r3 hid (by decide)).trans (SymState.regsPreserved (clob := nxClob) rfl y _) hid hid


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

def Done (q : HTPos) (s0 t : MachineState) (l : Nat) (r : (Node × Node) × PublicKey) : Prop :=
  (l < 3 ∧ t.pc = pcv 16 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t r.1 ∧ PtrAt s0 t (laySlot q (l + 1))) ∨
    (l = 3 ∧ t.pc = pcv 220 ∧ PackedAt t r.2)

theorem leafIdx_lt (l lf : Nat) (hl : l < 4) (h : lf < htN l) : leafIdx l lf < 1024 := by
  unfold leafIdx
  split_ifs <;> interval_cases l <;> simp only [htN, htDeep] at * <;> omega

theorem top_idx (lf : Nat) (h : lf < htN 3) : leafIdx 3 lf / 2 ^ (pathLen 3 lf - 2 + 1) / 2 = 0 := by
  unfold leafIdx pathLen shallow
  simp only [htN, htDeep, htHeight] at *
  split_ifs <;> norm_num <;> omega

abbrev tlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (spn s0 + 104, spn s0 + 160)]

def tailK (l : Nat) : Nat := if l = 3 then 1011 else if l = 1 then 933 else 837

section
variable (PK : PackedSpec)
include PK

theorem tail_spec (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l : Nat} (hl : l < 4) (hR : LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 140) {la : Node} (hmk : InMerkle la) {auth0 : Node} (hn : NodeRegs s .x10 .x11 .x12 la) (h0 : A0 s auth0) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (tailM gd.pos p (keyResidue s0) authTop auth0 l la) 1066 (fun t o c => ∃ r, o = some r ∧ Done gd.pos s0 t l r ∧ RegsPreserved allClob s t ∧
      MemEqOutside (tlRng s0) s t ∧ Cost c (tailK l) (9 + if l = 3 then 2 else 0)) := by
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
  refine (SimRun.bind_flat hfirst (m₂ := 95 * m + 188) (fun t ans c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  have hloop := climb_loop V (tree := htTree l gd.pos.nat) (lf := gd.pos.leafAt l) (b := laySlot gd.pos l) (sh := sh) hl (by split_ifs at hslot <;> omega) m (sh + 1) (ix / 2) (merkleNodeOf ans) t le_rfl
    hm8.2 (by omega) (hF.step t4 (by simp)) (by rw [show sh + 1 - sh - 1 = 0 by omega]; exact t2) t1
  refine SimRun.bind_flat hloop (m₂ := 188) (fun v nd c' hv _ => ?_)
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
    refine SimRun.bind_flat hq (m₂ := 93) ?_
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
      costMono (costAdd t5 (costAdd v5 (costAdd w6 (costAdd cy (costSteps 0 0)))))
        (by have e : tailK 3 = 1011 := rfl
            omega) (by omega)⟩
  · simp only [if_neg h3] at hslot ⊢
    rw [atPc, if_neg (by rw [hc, if_neg h3]; omega)] at v1
    obtain ⟨w, k, cyc, hk, hcy, s2, w1, w2, w3, w4, w5, w6⟩ := next_layer V (by omega) v1 hslot.1 v2 (slot_sib V hFv hslot.1 nd v2.hb)
    refine (simPure _ s2 ⟨_, rfl, Or.inl ⟨by omega, w1, w2, w3, by rw [hslot.2]; exact w4⟩, rv.trans (w5.mono (c₂ := allClob) (by decide)) hid hid,
      fun a ha => (w6 a fun r hr => ha r (by simp at hr; simp [hr])).trans (mv a fun r hr => ha r (by simp at hr; simp [hr])),
      costMono (costAdd t5 (costAdd v5 (costSteps _ _)))
        (by have e : tailK l = 837 + 96 * (htHeight l - 9) := by
              unfold tailK; rw [hH, if_neg h3]; split_ifs <;> omega
            omega) (by omega)⟩).conseq (by omega) (fun _ _ _ h _ => h)

end
end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
end E1HtVerTail

section E1HtVerRun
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
shrincs_block b241 := symRun { noAlias := true } (sl 220 3) (pcv 220) 60

abbrev lfClob : List Reg := callerClob ++ [.x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
abbrev chRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0)]


def setupLen (_l : Fin 4) := 50
def firstChain (_l : Fin 4) := foldPC 56

structure Prepared (l : Fin 4) (tree lf : Nat) (s : MachineState) : Prop where
  pc : s.pc = firstChain l
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x14 : s.getReg .x14 = 0#64
  x15 : s.getReg .x15 = 0x3600#64
  x22 : s.getReg .x22 = 0x3600#64
  x24 : s.getReg .x24 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
  x25 : s.getReg .x25 = 1#64 <<< 33
  x26 : s.getReg .x26 = 0x1000#64
  x27 : s.getReg .x27 = 135#64
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairTree : ∀ i < (row91 l).m + 3, s.getMem (BitVec.ofNat 64 (pairA i + 16)) = BitVec.ofNat 64 tree
  pad : ∀ i, (row91 l).pad i → s.getMem (BitVec.ofNat 64 (pairA i + 56)) = 0#64 ∧
    s.getMem (BitVec.ofNat 64 (pairA i + 64)) = 0#64

private def prepSlice (i n : Nat) := (foldWords.drop i).take n

shrincs_block prepHead := symRun {} (prepSlice 33 17) (foldPC 33) 17
shrincs_block treeStep := symRun {} (prepSlice 50 3) (foldPC 50) 3
shrincs_block prepTail := symRun {} (prepSlice 53 3) (foldPC 53) 3

abbrev prepRegs : List Reg := [.x5,.x6,.x11,.x12,.x14,.x15,.x22,.x24,.x25,.x26,.x27]

private theorem pairW_ne {i j : Nat} (hi : i ≤ 9) (hj : j ≤ 9) (h : i ≠ j) :
    BitVec.ofNat 64 (pairA i + 16) ≠ BitVec.ofNat 64 (pairA j + 16) :=
  ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)

private theorem bv_down (F n m k : Nat) (h : n + m = 2 ^ 64 + k) :
    (BitVec.ofNat 64 (F + n) + BitVec.ofNat 64 m : Word) = BitVec.ofNat 64 (F + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.ofNat_add, Nat.add_assoc, h, Nat.add_left_comm, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]

private theorem tree_step {s : MachineState} {k : Nat} (hk : k ≤ 9) (hp : s.pc = foldPC 50)
    (h22 : s.getReg .x22 = 0x3600#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (pairA (k+1))) :
    Steps verifyImage s 3 3 (treeStep.res.toState s) ∧
      (treeStep.res.toState s).getReg .x15 = BitVec.ofNat 64 (pairA k) ∧
      (treeStep.res.toState s).pc = (if k = 0 then foldPC 53 else foldPC 50) ∧
      RegsPreserved [.x15] s (treeStep.res.toState s) ∧
      (treeStep.res.toState s).getMem (BitVec.ofNat 64 (pairA k + 16)) = s.getReg .x18 ∧
      (∀ a, a ≠ BitVec.ofNat 64 (pairA k + 16) → (treeStep.res.toState s).getMem a = s.getMem a) := by
  have a15 : s.getReg .x15 + 18446744073709551544#64 = BitVec.ofNat 64 (pairA k) := by
    rw [h15, show pairA (k+1) = pairA k + 72 by unfold pairA; omega]
    exact bv_down (pairA k) 72 18446744073709551544 0 (by norm_num)
  have aS : s.getReg .x15 + 18446744073709551560#64 = BitVec.ofNat 64 (pairA k + 16) := by
    rw [h15, show pairA (k+1) = (pairA k + 16) + 56 by unfold pairA; omega]
    exact bv_down (pairA k + 16) 56 18446744073709551560 0 (by norm_num)
  refine ⟨symRun_sound treeStep (CodeAt.sub codeAt_fold 50 3 (by rw [foldWords_length]; decide)) s hp (by
      simp only [Result.obligs, treeStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, aS, and_true]
      exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega)), ?_, ?_,
    SymState.regsPreserved rfl s _, ?_, ?_⟩
  · change s.getReg .x15 + 18446744073709551544#64 = _
    exact a15
  · simp only [Result.toState, SymState.toState_pc, treeStep.res, E.eval, BinOp.eval, CmpOp.eval, a15, h22]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, if_neg (by decide)]
      rfl
    · have ne : BitVec.ofNat 64 (pairA k) ≠ 0x3600#64 :=
        ofNat_ne (b := 0x3600) (by unfold pairA; omega) (by decide) (by unfold pairA; omega)
      rw [if_neg hk0, if_pos (by simp [bne_iff_ne, ne])]
      rfl
  · simp only [Result.toState, SymState.toState_getMem, treeStep.res, memEval, Addr.eval, E.eval, aS, if_true]
  · intro a ha
    simp only [Result.toState, SymState.toState_getMem, treeStep.res, memEval, Addr.eval, E.eval, aS, if_neg ha]

private theorem tree_loop : ∀ k, k ≤ 9 → ∀ {s : MachineState}, s.pc = foldPC 50 → s.getReg .x22 = 0x3600#64 →
    s.getReg .x15 = BitVec.ofNat 64 (pairA (k+1)) →
    ∃ t, Steps verifyImage s (3*(k+1)) (3*(k+1)) t ∧ t.pc = foldPC 53 ∧ t.getReg .x15 = 0x3600#64 ∧
      RegsPreserved [.x15] s t ∧
      (∀ i ≤ k, t.getMem (BitVec.ofNat 64 (pairA i + 16)) = s.getReg .x18) ∧
      (∀ a, (∀ i ≤ k, a ≠ BitVec.ofNat 64 (pairA i + 16)) → t.getMem a = s.getMem a)
  | 0, _, s, hp, h22, h15 => by
    obtain ⟨st, t15, tp, tr, tm, tf⟩ := tree_step (k := 0) (by decide) hp h22 h15
    refine ⟨_, st, by rw [tp, if_pos rfl], t15, tr, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact tm
    · intro a ha
      exact tf a (ha 0 le_rfl)
  | k+1, hk, s, hp, h22, h15 => by
    obtain ⟨st, t15, tp, tr, tm, tf⟩ := tree_step (k := k+1) (by omega) hp h22 h15
    rw [if_neg (by omega)] at tp
    obtain ⟨u, su, up, u15, ur, um, uo⟩ := tree_loop k (by omega) tp ((tr _ (by decide)).trans h22) t15
    have t18 : (treeStep.res.toState s).getReg .x18 = s.getReg .x18 := tr _ (by decide)
    refine ⟨u, Steps.of_eq (st.trans su) (by omega) (by omega), up, u15,
      tr.trans ur (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro i hi
      by_cases e : i = k+1
      · subst e
        rw [uo _ (fun j hj => pairW_ne (by omega) (by omega) (by omega))]
        exact tm
      · exact (um i (by omega)).trans t18
    · intro a ha
      rw [uo a (fun j hj => ha j (by omega)), tf a (ha (k+1) le_rfl)]

private theorem tail_mem {v : MachineState} (h22 : v.getReg .x22 = 0x3600#64) (a : Word)
    (h1 : a ≠ BitVec.ofNat 64 (0x3600 + 488)) (h2 : a ≠ BitVec.ofNat 64 (0x3600 + 496)) :
    (prepTail.res.toState v).getMem a = v.getMem a := by
  have e1 : v.getReg .x22 + 488#64 = BitVec.ofNat 64 (0x3600 + 488) := by rw [h22]; rfl
  have e2 : v.getReg .x22 + 496#64 = BitVec.ofNat 64 (0x3600 + 496) := by rw [h22]; rfl
  simp only [Result.toState, SymState.toState_getMem, prepTail.res, memEval, Addr.eval, E.eval, e1, e2,
    if_neg h1, if_neg h2]

private theorem tail_pad {v : MachineState} (h22 : v.getReg .x22 = 0x3600#64) :
    (prepTail.res.toState v).getMem (BitVec.ofNat 64 (0x3600 + 488)) = 0#64 ∧
    (prepTail.res.toState v).getMem (BitVec.ofNat 64 (0x3600 + 496)) = 0#64 := by
  have e1 : v.getReg .x22 + 488#64 = BitVec.ofNat 64 (0x3600 + 488) := by rw [h22]; rfl
  have e2 : v.getReg .x22 + 496#64 = BitVec.ofNat 64 (0x3600 + 496) := by rw [h22]; rfl
  have ne : BitVec.ofNat 64 (0x3600 + 488) ≠ BitVec.ofNat 64 (0x3600 + 496) := by decide
  constructor <;>
  simp only [Result.toState, SymState.toState_getMem, prepTail.res, memEval, Addr.eval, E.eval, e1, e2, ne,
    Ne.symm ne, if_true, if_false]

private theorem head_frame (s : MachineState) :
    MemEqOutside chRng s (prepHead.res.toState s) := by
  intro a ha
  have narrow (x : Word) (hx : (0x1000 ≤ x.toNat ∧ x.toNat < 0x1060) ∨ (0x3600 ≤ x.toNat ∧ x.toNat < 0x38d0)) : a ≠ x := by
    rintro rfl
    have := ha (0x1000,0x1060) (by simp)
    have := ha (0x3600,0x38d0) (by simp)
    omega
  apply memEval_eq_of_ne
  simp only [prepHead.res, List.forall_mem_cons, Addr.eval, E.eval, List.forall_mem_nil, and_true] <;>
    repeat' first | constructor | exact narrow _ (by decide)
  all_goals simp

set_option maxHeartbeats 1600000 in
proof_archive 25440 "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"
end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
end E1HtVerRun
