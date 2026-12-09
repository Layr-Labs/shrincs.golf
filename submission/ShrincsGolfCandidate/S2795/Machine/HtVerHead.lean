import ShrincsGolfCandidate.S2795.Machine.HtVerChains

/-! # `ht_verify`: counter hash, digits and lowest path node of one layer -/

namespace ShrincsGolfCandidate.S2795.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Node}

shrincs_block b9 := symRun { noAlias := true } (sl 9 46) (pcv 9) 60
shrincs_block b58 := symRun { noAlias := true } (sl 56 7) (pcv 56) 60
shrincs_block b65 := symRun { noAlias := true } (sl 63 2) (pcv 63) 60
shrincs_block b67 := symRun { noAlias := true } (sl 65 16) (pcv 65) 60
shrincs_block b83 := symRun { noAlias := true } (sl 81 1) (pcv 81) 60
shrincs_block b84 := symRun { noAlias := true } (sl 82 5) (pcv 82) 60

abbrev pcRad (i : Nat) : Word := BitVec.ofNat 64 (0x2334 + 4 * i)

theorem code_rad (i n : Nat) (h : i + n ≤ 4) : CodeAt verifyImage (pcRad i) ((CODE_vf_auth0_rad.drop i).take n) := by
  have h1 := CodeAt.sub codeAt_VF_vf_auth0_rad i n (by have : CODE_vf_auth0_rad.length = 4 := rfl; omega)
  rwa [show VF_PC_vf_auth0_rad = BitVec.ofNat 64 0x2334 from rfl, bv_ofNat_add] at h1

shrincs_block aRad := symRun { noAlias := true } ((CODE_vf_auth0_rad.drop 0).take 4) (pcRad 0) 10

/-- `t4 := 70 << (l < 3)`: the doubled radix 140 below the top layer, 70 at it. -/
theorem vf_auth0_rad_spec {s : MachineState} {l : Nat} (hl : l < 4) (hpc : s.pc = VF_PC_vf_auth0_rad)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x29 = BitVec.ofNat 64 (mHi (htLeafExtra l)) ∧
      RegsPreserved [.x29, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := symRun_sound aRad (code_rad 0 4 (by decide)) s hpc (by simp [Result.obligs, aRad.res, Oblig.all])
  refine ⟨_, s1.of_eq rfl rfl, ?_, ?_, SymState.regsPreserved (clob := [.x29, .x6]) rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState, SymState.toState_pc, aRad.res, E.eval, BinOp.eval]; rfl
  · simp only [Result.toState, SymState.toState_getReg, aRad.res, RegFile.get, E.eval, BinOp.eval, hx8]
    interval_cases l <;> first | rfl | decide

/-! ### Numbers -/

theorem hdr_wots (l lf ctr : Nat) (a b : Node) (hl : l < 16) (hlf : lf < 4096) (hc : ctr < 2 ^ 24) :
    ((((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 lf <<< 12)) ||| (BitVec.ofNat 64 ctr <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit a) <<< 48)) |||
        (BitVec.ofNat 64 (nodeHiBit b) <<< 49)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  have h1 := nodeHiBit_lt2 a
  have h2 := nodeHiBit_lt2 b
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 8) 4#64]
  rw [bv_or_shift_eq_add (a := 4) (by decide) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

theorem tree_shr (q : HTPos) (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 q.nat >>> ((BitVec.ofNat 64 (htHeight l) + BitVec.ofNat 64 (htBitOffset l)).toNat % 64) = BitVec.ofNat 64 (htTree l q.nat) := by
  have h := q.nat_lt
  rw [show (BitVec.ofNat 64 (htHeight l) + BitVec.ofNat 64 (htBitOffset l)).toNat % 64 = htBitOffset l + htHeight l by interval_cases l <;> decide,
    bv_shr_ofNat_eq _ _ (by omega)]
  rfl

theorem hWotsX_words (a : BitVec 256) : hWotsX a = (a.extractLsb' 0 64).toNat + (a.extractLsb' 64 64).toNat * 2 ^ 64 + (a.extractLsb' 128 64).toNat % 2 ^ 16 * 2 ^ 128 := by
  simp only [hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem small_consts : ∀ l < 4, K_HIT_144 * htCarryT l < 2 ^ 64 ∧ htCarryT l < 2 ^ 64 ∧ 0 < htCarryT l ∧ htMaxCtr l ≤ 2 ^ 24 ∧
    htAuth0HiRadix l * 2 ^ 104 * htCarryT l ≤ 2 ^ 128 ∧ 2 ^ 80 ≤ N_HTX l := by decide +kernel

theorem carried_fit {l rem c : Nat} (hl : l < 4) (hr : rem < htAuth0HiRadix l * 2 ^ 104) (hc : c < htCarryT l) : rem * htCarryT l + c < 2 ^ 128 := by
  obtain ⟨_, _, _, _, h, _⟩ := small_consts l hl
  have h1 : (rem + 1) * htCarryT l ≤ htAuth0HiRadix l * 2 ^ 104 * htCarryT l := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul] at h1
  omega

/-! ### The counter hash -/

abbrev headClob : List Reg := callerClob ++ [.x9, .x18, .x19]

/-- Counter of layer `l`, as in `verifyLayerM`. -/
def ctrAt (sg : ParsedSig) (l : Nat) : Nat := if h : l < 4 then sg.ctr ⟨l, h⟩ else 0

theorem sp_word (a : Nat) : BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 a = BitVec.ofNat 64 (spn s0 + a) := bv_ofNat_add _ _

theorem head_hash (V : Env s0 gd p authTop) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 9)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (h1 : NdA s (spn s0 + 104) msg.1) (h2 : NdA s (spn s0 + 128) msg.2) :
    SimRun verifyImage s (hQuery (wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2)) 49 (fun t a c =>
      t.pc = pcv 56 ∧ HoutAt t a ∧ LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ t.getReg .x12 = BitVec.ofNat 64 0x1040 ∧ RegsPreserved headClob s t ∧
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
  have a0 : BitVec.ofNat 64 l <<< 7 + 16775968#64 = BitVec.ofNat 64 (0xfffb20 + 128 * l) := by interval_cases l <;> rfl
  have a2 : BitVec.ofNat 64 l <<< 7 + 16775984#64 = BitVec.ofNat 64 (0xfffb20 + 128 * l + 8 * 2) := by interval_cases l <;> rfl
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
    unfold ctrAt; rw [dif_pos hl, ← V.sig.ctr ⟨l, hl⟩]
    exact congrArg _ (bv_ofNat_add 0x1070 (8 * l)).symm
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
  have s1 := stp b9 (by decide) s hpc (by
    simp only [Result.obligs, b9.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx2, hx8, k7, k3, a0, a2, aL, aC, o104, o112, o120, o128, o136, o144]
    exact ⟨ne 136 (by decide) 4096 (by decide), ne 136 (by decide) 4104 (by decide), vs 136 (by decide) (by decide), ne 128 (by decide) 4096 (by decide), ne 128 (by decide) 4104 (by decide), vs 128 (by decide) (by decide),
      ne 112 (by decide) 4096 (by decide), ne 112 (by decide) 4104 (by decide), vs 112 (by decide) (by decide), ne 104 (by decide) 4096 (by decide), ne 104 (by decide) 4104 (by decide), vs 104 (by decide) (by decide),
      vs 144 (by decide) (by decide), vs 120 (by decide) (by decide), vv _ (by omega) (by omega), vv _ (by omega) (by omega), vv _ (by omega) (by omega),
      vv _ (by omega) (by omega)⟩)
  have r1 : RegsPreserved headClob s (b9.res.toState s) := SymState.regsPreserved rfl s _
  have u9 : (b9.res.toState s).getReg .x9 = BitVec.ofNat 64 (0xfffb20 + 128 * l) := by
    simp only [Result.toState, SymState.toState_getReg, b9.res, RegFile.get, E.eval, BinOp.eval, hx8, k7, a0]
  have u18 : (b9.res.toState s).getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    rw [← tree_shr gd.pos l hl]
    simp only [Result.toState, SymState.toState_getReg, b9.res, RegFile.get, E.eval, BinOp.eval, hx8, k7, a0, a2, gP, g2]
    rw [show s.getMem (BitVec.ofNat 64 (0xfffb20 + 128 * l)) = BitVec.ofNat 64 (htHeight l) from g0]
    rfl
  have u19 : (b9.res.toState s).getReg .x19 = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    simp only [Result.toState, SymState.toState_getReg, b9.res, RegFile.get, E.eval, BinOp.eval, hx8, k3, aL, gL]
  have w0 : (b9.res.toState s).getMem 4096#64 = BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (gd.pos.leafAt l % 4096) * 2 ^ 12 + (ctrAt p l % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49) := by
    rw [← hdr_wots l _ _ msg.1 msg.2 (by omega) (by omega) hctr]
    simp [Result.toState, SymState.toState_getMem, b9.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2, hx8, k3, aL, gL, aC, gC, o120, n3, o144, n6]
  have wm : (b9.res.toState s).getMem 4104#64 = BitVec.ofNat 64 (htTree l gd.pos.nat) ∧ (b9.res.toState s).getMem 4112#64 = nodeLo0 msg.1 ∧
      (b9.res.toState s).getMem 4120#64 = nodeLo1 msg.1 ∧ (b9.res.toState s).getMem 4128#64 = nodeLo0 msg.2 ∧ (b9.res.toState s).getMem 4136#64 = nodeLo1 msg.2 ∧
      (b9.res.toState s).getMem 4144#64 = 0#64 ∧ (b9.res.toState s).getMem 4152#64 = 0#64 := by
    refine ⟨u18 ▸ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Result.toState, SymState.toState_getReg, SymState.toState_getMem, b9.res, memEval, RegFile.get, Addr.eval, E.eval, BinOp.eval, hx2, o104, o112, o128, o136, n1, n2, n4, n5]
  have m1 : MemEqOutside [(0x1000, 0x1060)] s (b9.res.toState s) := fun a ha => by
    have h := ha (0x1000, 0x1060) (by simp)
    apply memEval_eq_of_ne
    simp only [b9.res, List.forall_mem_cons, Addr.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have u5 : (b9.res.toState s).getReg .x5 = 0#64 := rfl
  have u10 : (b9.res.toState s).getReg .x10 = BitVec.ofNat 64 0x1000 := rfl
  have u11 : (b9.res.toState s).getReg .x11 = BitVec.ofNat 64 (64 * 1) := rfl
  have u12 : (b9.res.toState s).getReg .x12 = ADDR_HOUT := rfl
  have u2 : (b9.res.toState s).getReg .x2 = BitVec.ofNat 64 (spn s0) := hx2
  have u8 : (b9.res.toState s).getReg .x8 = BitVec.ofNat 64 l := hx8
  have p1 : (b9.res.toState s).pc = pcv 55 := rfl
  generalize b9.res.toState s = u at *
  have hq : hashInput u = wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2 := by
    unfold wireHWots
    apply hashInput_eq_mkQuery u (BitVec.ofNat 64 0x1000) 1 (by decide) _ u10 u11 (by decide) (by decide)
    intro j hj
    obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := wm
    rw [bv_ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3, w4, w5, w6, w7]
  have hh := hash_step 55 0x1000 1 _ (by decide) (by decide) p1 u5 u10 u11 u12 (by decide) (by decide) (by decide) hq (mkQuery_blocks 1 (by decide) _)
  refine (simPre s1 hh (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t a c ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, ⟨(h3 _).trans u2, (h3 _).trans u8, (h3 _).trans u9, (h3 _).trans u18, (h3 _).trans u19⟩, (h3 _).trans u12, fun r hr => (h3 r).trans (r1 r hr),
    m1.trans h4, costMono (costAdd (costSteps _ _) h5) (by decide) (by decide)⟩

/-! ### The answer -/

/-- Digits and lowest path node. -/
def headO (sg : ParsedSig) (l : Nat) (a : BitVec 256) : Option (List Nat × Node) :=
  match decodeHWots l a with
  | none => none
  | some (ds, c) => match auth0Join l (sg.carried (l + 1)) c with
    | none => none
    | some nd => some (ds, nd)

abbrev hdRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1378), (spn s0 - 48, spn s0)]

private theorem merkle_lt_iff {v l : Nat} (hv : v < 2 ^ 128) :
    (BitVec.ofNat 64 (v / 2 ^ 64) >>> 56).ult (BitVec.ofNat 64 (mHi (htLeafExtra l))) =
      decide (v < auth0Radix l) := by
  rw [auth0Radix_eq, BitVec.ult, bv_shr_ofNat_toNat _ 56 (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hv)),
    bv_ofNat_toNat_of_lt (lt_of_le_of_lt (mHi_le (htLeafExtra l)) (by decide)),
    Nat.div_div_eq_div_mul, show (2 : Nat) ^ 64 * 2 ^ 56 = 2 ^ 120 by rw [← pow_add]]
  unfold MERKLE_RADIX LO_A
  congr 1; exact propext (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide) : 0 < 2 ^ 120))

private theorem auth0Radix_le_carry (l : Nat) : auth0Radix l ≤ CARRY_RADIX := by
  rw [auth0Radix_eq]; exact merkleRadix_le _

theorem head_ans (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {a : BitVec 256} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 56) (hA : HoutAt s a)
    (hR : LR s0 l tree lf s) (hx12 : s.getReg .x12 = BitVec.ofNat 64 0x1040) :
    ∃ t n cyc, n ≤ 13060 ∧ cyc ≤ 13584 ∧ Steps verifyImage s n cyc t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (hdRng s0) s t ∧
      match headO p l a with
      | none => t.pc = (pcv 227 + 2#64)
      | some (ds, nd) => t.pc = pcv 87 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ NdA t 0x1360 nd := by
  have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
  have hsp := V.spn_spec
  obtain ⟨c1, c2, c3, _, _, c6⟩ := small_consts l hl
  have hNp := nHtx_pos l
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffb20 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffb20 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  -- division
  have s1 := stp b58 (by decide) s hpc (by
    simp only [Result.obligs, b58.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, hx12, and_true]
    exact ⟨hval 11 (by decide), hval 10 (by decide), hval 9 (by decide), by decide, by decide, by decide⟩)
  have r1 : RegsPreserved callerClob s (b58.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b58.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u10 : (b58.res.toState s).getReg .x10 = a.extractLsb' 0 64 := by
    simp only [Result.toState, SymState.toState_getReg, b58.res, RegFile.get, E.eval, hx12]; simpa using hA 0 (by decide)
  have u11 : (b58.res.toState s).getReg .x11 = a.extractLsb' 64 64 := by
    simp only [Result.toState, SymState.toState_getReg, b58.res, RegFile.get, E.eval, BinOp.eval, hx12]; exact hA 1 (by decide)
  have u12 : (b58.res.toState s).getReg .x12 = a.extractLsb' 128 64 := by
    simp only [Result.toState, SymState.toState_getReg, b58.res, RegFile.get, E.eval, BinOp.eval, hx12]; exact hA 2 (by decide)
  have u13 : (b58.res.toState s).getReg .x13 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b58.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 9 (by decide)
  have u14 : (b58.res.toState s).getReg .x14 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b58.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 10 (by decide)
  have u15 : (b58.res.toState s).getReg .x15 = BitVec.ofNat 64 (htBarrettM l) := by
    simp only [Result.toState, SymState.toState_getReg, b58.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 11 (by decide)
  have p1 : (b58.res.toState s).pc = VF_PC_divmod_144_nhtx := rfl
  have l1 : (b58.res.toState s).getReg .x1 = pcv 63 := rfl
  generalize b58.res.toState s = u at *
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
  -- range check
  have s3 := stp b65 (by decide) v (by rw [p2, l1]; decide) (by
    simp only [Result.obligs, b65.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]; exact hval 8 (by decide))
  have p3 : (b65.res.toState v).pc = if Q < K_HIT_144 * htCarryT l then pcv 65 else (pcv 227 + 2#64) := by
    simp only [Result.toState, SymState.toState_pc, b65.res, E.eval, BinOp.eval, CmpOp.eval, v9, v10, mv]
    rw [show s.getMem (BitVec.ofNat 64 (0xfffb20 + 128 * l) + 64#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) from hrow 8 (by decide), bv_uge_eq,
      bv_ofNat_toNat_of_lt c1, bv_ofNat_toNat_of_lt hQ]
    simp only [decide_eq_true_eq]
    by_cases h : Q < K_HIT_144 * htCarryT l
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]; decide
  have r3 : RegsPreserved callerClob s (b65.res.toState v) := rv.trans (SymState.regsPreserved (clob := callerClob) rfl v _) hid hid
  have m3 : ∀ a, (b65.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have w10 : (b65.res.toState v).getReg .x10 = BitVec.ofNat 64 Q := v10
  have w11 : (b65.res.toState v).getReg .x11 = BitVec.ofNat 64 rk := by
    refine (show _ = v.getReg .x11 from rfl).trans (v11.trans ?_)
    apply BitVec.eq_of_toNat_eq; simp
  have w12 : (b65.res.toState v).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := v12
  have s123 := (s1.trans s2).trans s3
  generalize b65.res.toState v = w at *
  by_cases h1 : Q < K_HIT_144 * htCarryT l
  swap
  · rw [if_neg h1] at p3
    simp only [if_neg h1]
    exact ⟨w, _, _, by change 7 + k2 + 2 ≤ _; omega, by change 7 + y2 + 2 ≤ _; omega, s123, r3, fun a _ => m3 a, p3⟩
  rw [if_pos h1] at p3
  simp only [if_pos h1]
  -- lowest path node
  have hcl : Q % htCarryT l < htCarryT l := Nat.mod_lt _ c3
  have hrem : p.carried (l + 1) < htAuth0HiRadix l * 2 ^ 104 := by
    simp only [ParsedSig.carried, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel, dif_pos hl]
    exact V.enc.2.2.1 ⟨l, hl⟩
  have hfit := carried_fit hl hrem hcl
  obtain ⟨f1, f2, f3, f4⟩ := u128_mul_add_merkle c2 (hcl.trans c2) hfit
  have hcar := V.sig.carried (l + 1) (by omega)
  have k4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have aR : BitVec.ofNat 64 l <<< 4 + 4256#64 = BitVec.ofNat 64 (0x10a0 + 16 * l) := by interval_cases l <;> rfl
  have aR8 : BitVec.ofNat 64 l <<< 4 + 4264#64 = BitVec.ofNat 64 (0x10a8 + 16 * l) := by interval_cases l <;> rfl
  have md : ∀ x, BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := fun x => by apply BitVec.eq_of_toNat_eq; simp
  have gR : w.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = BitVec.ofNat 64 (p.carried (l + 1) % 2 ^ 64) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), md, ← hcar.1]; exact congrArg _ (by interval_cases l <;> rfl)
  have gR8 : w.getMem (BitVec.ofNat 64 (0x10a8 + 16 * l)) = BitVec.ofNat 64 (p.carried (l + 1) / 2 ^ 64) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), ← hcar.2]; exact congrArg _ (by interval_cases l <;> rfl)
  have w9 := (r3 .x9 (by decide)).trans hR.x9
  have w8 := (r3 .x8 (by decide)).trans hR.x8
  have gT : w.getMem (BitVec.ofNat 64 (0xfffb20 + 128 * l) + 48#64) = BitVec.ofNat 64 (htCarryT l) := (m3 _).trans (hrow 6 (by decide))
  have s4 := stp b67 (by decide) w p3 (by
    simp only [Result.obligs, b67.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, w9, w8, k4, aR, aR8, and_true]
    exact ⟨ofNat_valid (by omega) (by omega), ofNat_valid (by omega) (by omega), hval 6 (by decide)⟩)
  have y30a : (b67.res.toState w).getReg .x30 = BitVec.ofNat 64 ((p.carried (l + 1) * htCarryT l + Q % htCarryT l) % 2 ^ 64) := by
    rw [← f1]
    simp only [Result.toState, SymState.toState_getReg, b67.res, RegFile.get, E.eval, BinOp.eval, w9, w8, w10, k4, aR, aR8, gR, gR8, gT, rv64_remu_ofNat Q _ hQ c3 c2]
  have y31a : (b67.res.toState w).getReg .x31 = BitVec.ofNat 64 ((p.carried (l + 1) * htCarryT l + Q % htCarryT l) / 2 ^ 64) := by
    rw [← f2]
    simp only [Result.toState, SymState.toState_getReg, b67.res, RegFile.get, E.eval, BinOp.eval, w9, w8, w10, k4, aR, aR8, gR, gR8, gT, rv64_remu_ofNat Q _ hQ c3 c2]
  have y28a : (b67.res.toState w).getReg .x28 = (b67.res.toState w).getReg .x31 >>> 56 := rfl
  have y5a : (b67.res.toState w).getReg .x5 = BitVec.ofNat 64 0x1000 := rfl
  have p4a : (b67.res.toState w).pc = VF_PC_vf_auth0_rad := rfl
  have l4a : (b67.res.toState w).getReg .x1 = pcv 81 := rfl
  have r4a : RegsPreserved callerClob s (b67.res.toState w) := r3.trans (SymState.regsPreserved (clob := callerClob) rfl w _) hid hid
  have m4a : ∀ a, (b67.res.toState w).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl w _ a).trans (m3 a)
  have x11a : (b67.res.toState w).getReg .x11 = BitVec.ofNat 64 rk := w11
  have x12a : (b67.res.toState w).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := w12
  obtain ⟨z1, s4b, p4b, z1_29, r4b, m4b⟩ := vf_auth0_rad_spec hl p4a ((r4a .x8 (by decide)).trans hR.x8)
  have s4c := stp b83 (by decide) z1 (by rw [p4b, l4a]; decide) (by simp [Result.obligs, b83.res, Oblig.all])
  have z1_28 : z1.getReg .x28 = BitVec.ofNat 64 ((p.carried (l + 1) * htCarryT l + Q % htCarryT l) / 2 ^ 64) >>> 56 := by
    rw [r4b .x28 (by decide), y28a, y31a]
  have hcmp := merkle_lt_iff (l := l) hfit
  have p4 : (b83.res.toState z1).pc = if p.carried (l + 1) * htCarryT l + Q % htCarryT l < auth0Radix l then pcv 82 else (pcv 227 + 2#64) := by
    have e : (b83.res.toState z1).pc = if (!BitVec.ult (z1.getReg .x28) (z1.getReg .x29)) = true then (pcv 227 + 2#64) else pcv 82 := rfl
    rw [e, z1_28, z1_29, hcmp]
    by_cases h : p.carried (l + 1) * htCarryT l + Q % htCarryT l < auth0Radix l <;> simp [h]
  have y30 : (b83.res.toState z1).getReg .x30 = BitVec.ofNat 64 ((p.carried (l + 1) * htCarryT l + Q % htCarryT l) % 2 ^ 64) :=
    (r4b .x30 (by decide)).trans y30a
  have y31 : (b83.res.toState z1).getReg .x31 = BitVec.ofNat 64 ((p.carried (l + 1) * htCarryT l + Q % htCarryT l) / 2 ^ 64) :=
    (r4b .x31 (by decide)).trans y31a
  have y5 : (b83.res.toState z1).getReg .x5 = BitVec.ofNat 64 0x1000 := (r4b .x5 (by decide)).trans y5a
  have r4 : RegsPreserved callerClob s (b83.res.toState z1) :=
    (r4a.trans r4b hid (by decide)).trans (SymState.regsPreserved (clob := callerClob) rfl z1 _) hid hid
  have m4 : ∀ a, (b83.res.toState z1).getMem a = s.getMem a := fun a => ((SymState.memEq_of_nil rfl z1 _ a).trans (m4b a)).trans (m4a a)
  have x11 : (b83.res.toState z1).getReg .x11 = BitVec.ofNat 64 rk := (r4b .x11 (by decide)).trans x11a
  have x12 : (b83.res.toState z1).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := (r4b .x12 (by decide)).trans x12a
  have s1234 := ((s123.trans s4).trans s4b).trans s4c
  unfold auth0Join
  generalize b83.res.toState z1 = z at *
  by_cases h2 : p.carried (l + 1) * htCarryT l + Q % htCarryT l < auth0Radix l
  swap
  · rw [if_neg h2] at p4
    simp only [if_neg h2]
    exact ⟨z, _, _, by change 7 + k2 + 2 + 16 + 4 + 1 ≤ _; omega, by change 7 + y2 + 2 + 28 + 4 + 1 ≤ _; omega, s1234, r4, fun a _ => m4 a, p4⟩
  rw [if_pos h2] at p4
  simp only [if_pos h2]
  obtain ⟨d0, d1, d2⟩ := f4 (lt_of_lt_of_le h2 (auth0Radix_le_carry l))
  -- digits
  have e1 : BitVec.ofNat 64 0x1000 + 864#64 = BitVec.ofNat 64 0x1360 := rfl
  have e2 : BitVec.ofNat 64 0x1000 + 872#64 = BitVec.ofNat 64 0x1368 := rfl
  have e3 : BitVec.ofNat 64 0x1000 + 880#64 = BitVec.ofNat 64 0x1370 := rfl
  have s5 := stp b84 (by decide) z p4 (by
    simp only [Result.obligs, b84.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y5, e1, e2, e3, and_true]
    exact ⟨by decide, by decide, by decide⟩)
  have r5 : RegsPreserved callerClob s (b84.res.toState z) := r4.trans (SymState.regsPreserved (clob := callerClob) rfl z _) hid hid
  have m5 : MemEqOutside [(0x1360, 0x1378)] s (b84.res.toState z) := fun a ha => by
    have h := ha (0x1360, 0x1378) (by simp)
    rw [← m4]
    apply memEval_eq_of_ne
    simp only [b84.res, List.forall_mem_cons, Addr.eval, E.eval, y5, e1, e2, e3]
    refine ⟨?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have n5 : NdA (b84.res.toState z) 0x1360 (BitVec.ofNat 129 (p.carried (l + 1) * htCarryT l + Q % htCarryT l)) := by
    unfold NdA
    rw [d0, d1, d2, f2, f1, ← y30, ← y31]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Result.toState, SymState.toState_getMem, b84.res, memEval, Addr.eval, E.eval, y5]
  have p5 : (b84.res.toState z).pc = VF_PC_divmod_128_64 + WOTS_unrank_wots := rfl
  have l5 : (b84.res.toState z).getReg .x1 = pcv 87 := rfl
  have x10 : (b84.res.toState z).getReg .x10 = BitVec.ofNat 64 (0xfffb20 + 128 * l) := (r4 .x9 (by decide)).trans hR.x9
  have x11' : (b84.res.toState z).getReg .x11 = BitVec.ofNat 64 rk := x11
  have x12' : (b84.res.toState z).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := x12
  have x2 := (r5 .x2 (by decide)).trans hR.x2
  have s15 := s1234.trans s5
  generalize b84.res.toState z = y at *
  have hFy : Fr s0 y := hF.step m5 (by simp)
  have x2n : (y.getReg .x2).toNat = spn s0 := by rw [x2, bv_ofNat_toNat_of_lt (by omega)]
  have mn : (BitVec.ofNat 64 (0xfffb20 + 128 * l)).toNat = 0xfffb20 + 128 * l := bv_ofNat_toNat_of_lt (by omega)
  have hV := (htL_le l hl).2.2.2.2.2.2
  have hL := (htL_le l hl).1
  obtain ⟨t, k6, y6, hk6, hy6, s6, ⟨p6, r6, m6⟩, D⟩ := unrankWots_spec wotsAt_VF y p5 l rk (BitVec.ofNat 64 (0xfffb20 + 128 * l)) hl hrk
    (fun i hi => by
      rw [bv_ofNat_add, V.get hFy _ (by unfold Saf; omega), ← bv_ofNat_add]; exact V.ro.meta hl i hi)
    (by rw [mn]; omega) (by rw [mn, x2n]; omega) (by rw [mn]; unfold MEMORY_BYTES; omega)
    (fun k hk x hx => by
      have hdA : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split_ifs <;> simp
      rw [V.get hFy _ (by unfold Saf; omega)]; exact V.dp l hl k hk x hx)
    ⟨by rw [x2n]; omega, by rw [x2n]; omega, by rw [x2n]; unfold MEMORY_BYTES; omega⟩ x10 x11' x12'
  have hst : stk y 48 = (spn s0 - 48, spn s0) := by unfold stk; rw [x2n]
  rw [hst] at m6
  refine ⟨t, _, _, ?_, ?_, s15.trans s6, r5.trans r6 hid hid, fun a ha => ?_, p6.trans (by rw [l5]; decide), unrankWots_ok hl hrk, D, ?_⟩
  · change 7 + k2 + 2 + 16 + 4 + 1 + 5 + k6 ≤ _; omega
  · change 7 + y2 + 2 + 28 + 4 + 1 + 5 + y6 ≤ _; omega
  · have q1 := ha (0x1260, 0x1310) (by simp)
    have q2 := ha (spn s0 - 48, spn s0) (by simp)
    rw [m6 a (by intro r hr; simp at hr; rcases hr with rfl | rfl
                 · simp only at q1 ⊢; omega
                 · exact q2), m5 a fun r hr => ha r (by simp at hr; simp [hr])]
  · have mq : ∀ n, 0x1360 ≤ n → n < 0x1378 → t.getMem (BitVec.ofNat 64 n) = y.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
      m6 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega)
    exact ⟨(mq _ (by omega) (by omega)).trans n5.1, (mq _ (by omega) (by omega)).trans n5.2.1, (mq _ (by omega) (by omega)).trans n5.2.2⟩

end ShrincsGolfCandidate.S2795.Machine.HtVer
