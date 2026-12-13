import ShrincsGolfCandidate.Match.Machine.HtVerChains
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame

section
/-! # `ht_verify`: inlined unconditional doubled-leaf tail (`18w`) and 3w radix check (`DBL = true` on all 4 layers) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- A piece of the inlined doubled-leaf tail (`CODE_ht_verify[116..122]`, 7 words). -/
def dsl (i n : Nat) : List (BitVec 32) := (CODE_ht_verify.drop (116 + i)).take n
abbrev dpc (i : Nat) : Word := BitVec.ofNat 64 (VF_PC_ht_verify.toNat + 4 * (116 + i))

private theorem dpc_eq (i : Nat) : dpc i = VF_PC_ht_verify + BitVec.ofNat 64 (4 * (116 + i)) := by
  simpa only [dpc, BitVec.ofNat_toNat, BitVec.setWidth_eq] using (bv_ofNat_add VF_PC_ht_verify.toNat (4 * (116 + i))).symm

theorem code_dsl (i n : Nat) (h : i + n ≤ 7) : CodeAt verifyImage (dpc i) (dsl i n) := by
  have hlen : CODE_ht_verify.length = 166 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_ht_verify (116 + i) n (by omega)
  simpa only [dsl, dpc_eq] using h1

/-- One straight piece of the inlined doubled-leaf tail. -/
theorem dstp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (dsl i n) (dpc i) 60 = some r) (h : i + n ≤ 7) (s : MachineState)
    (hpc : s.pc = dpc i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_dsl i n h) s hpc ho

shrincs_block d_pre    := symRun { noAlias := true } (dsl 0 5) (dpc 0) 60
shrincs_block d_hm     := symRun { noAlias := true } (dsl 5 2) (dpc 5) 60
shrincs_block radCheck := symRun { noAlias := true } (sl 52 3) (pcv 52) 60

/-! ### Values -/

/-- All four layers are doubled in S = 2756. -/
theorem dbl_all {l : Nat} (hl : l < 4) : DBL l = true := by
  interval_cases l <;> decide

/-- The header word of the second call, as the stub builds it. -/
theorem hdr_rep (l lf : Nat) (hl : l < 16) (hlf : lf < 4096) :
    ((BitVec.ofNat 64 l <<< 4 ||| 9#64) <<< 8) ||| (BitVec.ofNat 64 lf <<< 16) = packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0 := by
  have h1 : BitVec.ofNat 64 l <<< 4 ||| 9#64 = BitVec.ofNat 64 (9 + l * 2 ^ 4) := by
    rw [BitVec.or_comm]; exact bv_or_shift_eq_add (a := 9) (by decide) (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (9 + l * 2 ^ 4) <<< 8 = BitVec.ofNat 64 ((9 + l * 2 ^ 4) * 2 ^ 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  unfold packHdr0
  congr 1
  simp only [TAG_CIRCUIT, KIND_WOTS_LEAF, KIND_REP, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  omega

/-- Bits 64 to 127 of a node with 120 or 119 low bits. -/
theorem lo1_120 (a : BitVec 256) (r : Nat) (hr : r < 135) :
    (nodeLo1 (BitVec.ofNat 129 ((a.extractLsb' 0 120).toNat + r * 2 ^ 120))).toNat = a.toNat / 2 ^ 64 % 2 ^ 56 + r * 2 ^ 56 := by
  have ha : (a.extractLsb' 0 120).toNat = a.toNat % 2 ^ 120 := by simp [BitVec.extractLsb'_toNat]
  rw [nodeLo1, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, ha, Nat.shiftRight_eq_div_pow]
  omega
theorem lo1_119 (a : BitVec 256) (r : Nat) (hr : r < 135) :
    (nodeLo1 (BitVec.ofNat 129 ((a.extractLsb' 0 119).toNat + r * 2 ^ 119))).toNat = a.toNat / 2 ^ 64 % 2 ^ 55 + r * 2 ^ 55 := by
  have ha : (a.extractLsb' 0 119).toNat = a.toNat % 2 ^ 119 := by simp [BitVec.extractLsb'_toNat]
  rw [nodeLo1, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, ha, Nat.shiftRight_eq_div_pow]
  omega
theorem lo0_eq (a : BitVec 256) (k r : Nat) (hk : 64 ≤ k) (hk' : k ≤ 120) (hr : r < 135) :
    (nodeLo0 (BitVec.ofNat 129 ((a.extractLsb' 0 k).toNat + r * 2 ^ k))).toNat = a.toNat % 2 ^ 64 := by
  have ha : (a.extractLsb' 0 k).toNat = a.toNat % 2 ^ k := by simp [BitVec.extractLsb'_toNat]
  obtain ⟨j, rfl⟩ : ∃ j, k = 64 + j := ⟨k - 64, by omega⟩
  have hj : 2 ^ (64 + j) = 2 ^ 64 * 2 ^ j := pow_add _ _ _
  have hj2 : 2 ^ j ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : a.toNat % 2 ^ (64 + j) + r * 2 ^ (64 + j) < 2 ^ 129 := by
    have h1 := Nat.mod_lt a.toNat (show 0 < 2 ^ (64 + j) by positivity)
    have h2 : (r + 1) * 2 ^ (64 + j) ≤ 135 * (2 ^ 64 * 2 ^ 56) := by rw [hj]; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hj2)
    rw [Nat.succ_mul] at h2
    have : 135 * (2 ^ 64 * 2 ^ 56) < 2 ^ 129 := by decide
    omega
  rw [nodeLo0, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, ha, Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt, hj, Nat.add_mod,
    show r * (2 ^ 64 * 2 ^ j) = 2 ^ 64 * (r * 2 ^ j) by ring, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod,
    Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]

/-- The stub's fix of the middle word: bit 119 and up hold the high part. -/
theorem fix_lo1 (x : Word) (e q : Nat) (hq : q < 135) (hx : x.toNat = e % 2 ^ 56 + q * 2 ^ 56) :
    (((x <<< 9) >>> 9) ||| ((x >>> 56) <<< 55)).toNat = e % 2 ^ 55 + q * 2 ^ 55 := by
  have h1 : (x >>> 56).toNat = q := by rw [BitVec.toNat_ushiftRight, hx, Nat.shiftRight_eq_div_pow]; omega
  have h2 : ((x >>> 56) <<< 55).toNat = q <<< 55 := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, bv_shl_shr_toNat _ 9 (by decide), h2, show (64 - 9 : Nat) = 55 from rfl,
    nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide)), hx]
  omega

/-- The leaf node of a doubled layer, word by word from the node of `hout_nodem`. -/
theorem leaf_words {l : Nat} (hd : DBL l = true) (a : BitVec 256) :
    nodeLo0 (leafNodeOf l a) = nodeLo0 (merkleNodeOf a) ∧
    nodeLo1 (leafNodeOf l a) = ((nodeLo1 (merkleNodeOf a) <<< 9) >>> 9) ||| ((nodeLo1 (merkleNodeOf a) >>> 56) <<< 55) ∧
    nodeHiBit (leafNodeOf l a) = nodeHiBit (merkleNodeOf a) := by
  have hq : (a.extractLsb' 128 64).toNat % HI_A < 135 := Nat.mod_lt _ (by decide)
  have eL : leafNodeOf l a = BitVec.ofNat 129 ((a.extractLsb' 0 119).toNat + ((a.extractLsb' 128 64).toNat % HI_A) * 2 ^ 119) := by
    simp [leafNodeOf, hd]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [eL, merkleNodeOf, lo0_eq a 119 _ (by decide) (by decide) hq, lo0_eq a 120 _ (by decide) (by decide) hq]
  · apply BitVec.eq_of_toNat_eq
    rw [fix_lo1 _ (a.toNat / 2 ^ 64) _ hq (by rw [merkleNodeOf]; exact lo1_120 a _ hq), eL, lo1_119 a _ hq]
  · rw [merkle_hiBit_zero (inLeaf_leafNodeOf l a).inMerkle, merkle_hiBit_zero (inMerkle_merkleNodeOf a)]

/-! ### The leaf (unconditional doubled tail) -/

/-- The inlined doubled-leaf tail (`CODE_ht_verify[127..138]`), entered at `dpc 0 = pcv 127`
    with the leaf hash answer at `ADDR_HOUT` and `x22 = (l <<< 12) ||| (lf <<< 16)`. -/
private theorem leaf_words_direct {l : Nat} (hd : DBL l = true) (a : BitVec 256) :
    a.extractLsb' 0 64 = nodeLo0 (leafNodeOf l a) ∧
    (((a.extractLsb' 64 64) <<< 9) >>> 9) ||| ((rv64_remu (a.extractLsb' 128 64) 135#64) <<< 55) = nodeLo1 (leafNodeOf l a) ∧
    (0#64 : Word) = BitVec.ofNat 64 (nodeHiBit (leafNodeOf l a)) := by
  have hq : (a.extractLsb' 128 64).toNat % HI_A < 135 := Nat.mod_lt _ (by decide)
  have eL : leafNodeOf l a = BitVec.ofNat 129 ((a.extractLsb' 0 119).toNat + ((a.extractLsb' 128 64).toNat % HI_A) * 2 ^ 119) := by
    simp [leafNodeOf, hd]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [eL, lo0_eq a 119 _ (by decide) (by decide) hq, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  · apply BitVec.eq_of_toNat_eq
    rw [eL, lo1_119 a _ hq, BitVec.toNat_or, bv_shl_shr_toNat _ 9 (by decide), show (64 - 9 : Nat) = 55 from rfl]
    have hrem : (rv64_remu (a.extractLsb' 128 64) 135#64).toNat = (a.extractLsb' 128 64).toNat % HI_A := by
      rw [rv64_remu_toNat _ _ (by decide)]; rfl
    have hsh : ((rv64_remu (a.extractLsb' 128 64) 135#64) <<< 55).toNat = ((a.extractLsb' 128 64).toNat % HI_A) <<< 55 := by
      rw [BitVec.toNat_shiftLeft, hrem, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [hsh, nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide)), BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [merkle_hiBit_zero (inLeaf_leafNodeOf l a).inMerkle]

theorem leaf_stub {s : MachineState} {l tree lf : Nat} {a : BitVec 256} (hl : l < 4) (hlf : lf < 1024)
    (hpc : s.pc = dpc 0) (hgp : s.getReg .x3 = 0x1000#64)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
    (hA : HoutAt s a) :
    SimRun verifyImage s (leafFinM l tree lf a) 55 (fun t nd c => t.pc = pcv 123 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c (20 + 36 * dblN l) (dblN l)) := by
  have hid : ∀ r ∈ chClob, r ∈ chClob := fun _ h => h
  have hd : DBL l = true := dbl_all hl
  have h0 : dblN l = 1 := by simp [dblN, hd]
  have hhdr : ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) + 1152#64 + 1152#64 =
      packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0 := by
    have hadd : ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) + 1152#64 + 1152#64 =
        ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) ||| 2304#64 := by
      have hlo : (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) = BitVec.ofNat 64 (l * 2 ^ 12 + lf * 2 ^ 16) := by
        rw [bv_shl_ofNat_eq l 12 (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
      rw [hlo, BitVec.add_assoc, show (1152#64 + 1152#64 : Word) = BitVec.ofNat 64 2304 from rfl, bv_ofNat_add,
        BitVec.or_comm, show (2304#64 : Word) = BitVec.ofNat 64 2304 from rfl]
      have hdisj : BitVec.ofNat 64 2304 ||| BitVec.ofNat 64 (l * 2 ^ 12 + lf * 2 ^ 16) =
          BitVec.ofNat 64 (2304 + (l * 2 ^ 12 + lf * 2 ^ 16)) := by
        have := bv_or_shift_eq_add (a := 2304) (b := l + lf * 16) (k := 12) (by decide) (by decide) (by omega)
        rw [bv_shl_ofNat_eq _ 12 (by decide) (by omega)] at this
        have h16 : 16 * 2 ^ 12 = 2 ^ 16 := rfl
        simpa only [Nat.add_mul, Nat.mul_assoc, h16] using this
      rw [hdisj]; congr 1; omega
    rw [hadd, ← hdr_rep l lf (by omega) (by omega)]
    have hl_eq : BitVec.ofNat 64 l <<< 12 ||| 2304#64 = (BitVec.ofNat 64 l <<< 4 ||| 9#64) <<< 8 := by
      interval_cases l <;> decide
    rw [BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 lf <<< 16) 2304#64, ← BitVec.or_assoc, hl_eq]
  -- d_pre (5 steps): write hdr & tree to 0x1000, 0x1008; jal x1, hash64_copy_zero
  have s3 := dstp d_pre (by decide) s hpc (by
    simp only [Result.obligs, d_pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp]; decide)
  have c3 : d_pre.res.steps = 5 ∧ d_pre.res.cycles = 5 := ⟨rfl, rfl⟩
  rw [c3.1, c3.2] at s3
  have r3_sub : RegsPreserved [.x1, .x6] s (d_pre.res.toState s) := SymState.regsPreserved rfl s _
  have m3 : MemEqOutside hashBufRange s (d_pre.res.toState s) := by
    apply SymState.memEqOutside s _
    intro kv hkv x hx
    have h0x := hx (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [d_pre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, BinOp.eval, hgp] at this; omega)
  have m3ho : ∀ j < 4, (d_pre.res.toState s).getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * j)) = s.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * j)) := by
    intro j hj
    apply SymState.memEqOutside s _ (ranges := [(0x1000, 0x1010)])
    · intro kv hkv x hx
      have h0x := hx (0x1000, 0x1010) (by simp)
      simp only [d_pre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, BinOp.eval, hgp] at this; omega)
    · intro r hr; simp at hr; subst hr; interval_cases j <;> decide
  set v := d_pre.res.toState s with hv_eq
  have p3 : v.pc = VF_PC_hash_merge_m + 72#64 := rfl
  have x1_3 : v.getReg .x1 = dpc 5 := rfl
  let ws : Nat → Word := fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0
    else if w = 1 then BitVec.ofNat 64 tree
    else if w = 2 then a.extractLsb' 0 64
    else if w = 3 then a.extractLsb' 64 64
    else if w = 4 then a.extractLsb' 128 64
    else if w = 5 then a.extractLsb' 192 64
    else 0
  have hv0 : v.getMem 0x1000#64 = ws 0 := by
    change v.getMem 0x1000#64 = packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0
    rw [← hhdr]
    simp only [hv_eq, Result.toState, SymState.toState_getMem, d_pre.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp, h22]
    simp (config := { decide := true }) only [↓reduceIte]
    rw [BitVec.add_assoc]; rfl
  have hv1 : v.getMem 0x1008#64 = ws 1 := by
    change v.getMem 0x1008#64 = BitVec.ofNat 64 tree
    simp only [hv_eq, Result.toState, SymState.toState_getMem, d_pre.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp, h18]
    simp (config := { decide := true }) only [↓reduceIte]
  have hvho : ∀ j < 4, v.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * j)) = ws (2 + j) := by
    intro j hj
    rw [m3ho j hj, hA j hj]
    interval_cases j <;> rfl
  have hh := ShrincsGolfCandidate.S2769.Machine.hash64CopyZero_specV codeAt_VF_hash_merge_m
    ((show VF_PC_hash64_copy_zero = VF_PC_hash_merge_m + 72#64 by decide) ▸ codeAt_VF_hash64_copy_zero) v p3 ((r3_sub .x3 (by decide)).trans hgp) ws hv0 hv1 hvho rfl rfl
  have hq_eq : mkQuery 1 le_rfl ws = wireLeaf2 l tree lf a := rfl
  rw [hq_eq] at hh
  rw [show leafFinM l tree lf a = hQuery (wireLeaf2 l tree lf a) >>= fun a2 => pure (leafNodeOf l a2) by simp [leafFinM, hd]]
  refine (simPre s3 (SimRun.bind_flat hh (m₂ := 14) (Q := fun t nd c => t.pc = pcv 123 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
    InLeaf l nd ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 50 1) (fun w a2 c hw _ => ?_)) (Q := fun t nd c => t.pc = pcv 123 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
    InLeaf l nd ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c (20 + 36 * dblN l) (dblN l)) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  · obtain ⟨wpc, -, -, -, -, w0', w8', w16', w24', -, wr, wm, rfl⟩ := hw
    have wpc' : w.pc = dpc 5 := wpc.trans (by rw [x1_3]; decide)
    have s4 := dstp d_hm (by decide) w wpc' (by simp [Result.obligs, d_hm.res, Oblig.all])
    have c4 : d_hm.res.steps = 2 ∧ d_hm.res.cycles = 2 := ⟨rfl, rfl⟩
    rw [c4.1, c4.2] at s4
    have r4 : RegsPreserved [.x1, .x5] w (d_hm.res.toState w) := SymState.regsPreserved rfl w _
    have m4 : ∀ x, (d_hm.res.toState w).getMem x = w.getMem x := SymState.memEq_of_nil rfl w _
    have w5 : (d_hm.res.toState w).getReg .x5 = 9#64 := rfl
    obtain ⟨y, s5, yp, y10, y11, y12, yr, ym⟩ := ShrincsGolfCandidate.S2769.Machine.houtCore_leaf_specV codeAt_VF_hout_nodem
      (d_hm.res.toState w) rfl ((r4 .x3 (by decide)).trans ((wr .x3 (by decide)).trans ((r3_sub .x3 (by decide)).trans hgp)))
      w5 a2 ((m4 _).trans w0') ((m4 _).trans w8') ((m4 _).trans w16')
    have ypc : y.pc = pcv 123 := yp.trans (by simp [d_hm.res, Result.toState, SymState.toState_getReg, RegFile.get, E.eval]; decide)
    obtain ⟨k0, k1, k2⟩ := leaf_words_direct hd a2
    refine simPure _ (s4.trans s5) ⟨ypc, ⟨y10.trans k0, y11.trans k1, y12.trans k2⟩, inLeaf_leafNodeOf l a2, ?_, ?_, ?_⟩
    · exact (((r3_sub.mono (by decide) : RegsPreserved chClob s v).trans wr hid (by decide)).trans r4 hid (by decide)).trans yr hid (by decide)
    · intro x hx
      rw [ym, m4, wm x (fun r hr => hx r (by simp [hashBufRange] at hr; simp [hr])),
          m3 x (fun r hr => hx r (by simp [hashBufRange] at hr; simp [hr]))]
    · exact costMono (costAdd (K := 26) (B := 1) ⟨by simp; omega, le_rfl⟩ (costSteps _ _)) (by decide) (by decide)
  · rintro t nd c ⟨q1', q2', q3', q4', q5', q6'⟩
    exact ⟨q1', q2', q3', q4', q5', costMono (costAdd (costSteps _ _) q6') (by simp [h0]) (by simp [h0])⟩

/-! ### The range check of the sibling leaf (3 words, unconditional `>> 55` on `x16`) -/

theorem hi_ltk {V : Nat} (k : Nat) (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> k).ult 135#64 = decide (V < 135 * 2 ^ (64 + k)) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), show (135#64 : Word).toNat = 135 from rfl]
  refine decide_eq_decide.2 ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), pow_add]

/-- The 3-word radix check at `pcv 52`: checks `x16 >>> 55 < 135` (`V < LEAF_RADIX l`), preserving `x29`/`x30`. -/
theorem rad_stub {s : MachineState} {l V : Nat} (hl : l < 4) (hV : V < 2 ^ 128)
    (hpc : s.pc = pcv 52)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (V / 2 ^ 64)) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = (if V < LEAF_RADIX l then pcv 55 else 0xffc#64) ∧
      RegsPreserved [.x6, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := stp radCheck (by decide) s hpc (by simp [Result.obligs, radCheck.res, Oblig.all])
  refine ⟨_, hs, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have hd : DBL l = true := dbl_all hl
  have hrad : 135 * 2 ^ (64 + 55) = LEAF_RADIX l := by rw [leafRadix_eq, show leafLo l = 119 by simp [leafLo, hd]]
  change (if (!BitVec.ult (s.getReg .x16 >>> 55) 135#64) = true then 0xffc#64 else pcv 55) = _
  rw [h16, hi_ltk 55 hV, hrad]
  by_cases h : V < LEAF_RADIX l <;> simp [h]

theorem dblN_le (l : Nat) : dblN l ≤ 1 := by unfold dblN; cases DBL l <;> decide

end ShrincsGolfCandidate.S2769.Machine.HtVer
end

section
-- (merged from ShrincsGolfCandidate/Match/Machine/TreeLeafDbl.lean)
/-! # `ht_leaf`: the tail stub of the doubled leaves (keygen and sign)

`ht_leaf` + 0x180 calls the stub `dbl` (appended at the end of the code). It tests bit `l` of `dblMask` (the immediate of its first word,
a function of `DBL`): on a single layer it goes on into `hout_nodem`; on a doubled one it hashes the leaf address and the first answer
once more (`wireLeaf2`) and keeps 119 low bits (`leafNodeOf`), as the verifier's stub does. The proofs branch on `DBL l` only. -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Bit `l` of the mask is `dblN l`, for any flags. -/
theorem mask_bit {l : Nat} (hl : l < 4) :
    (BitVec.ofNat 64 dblMask >>> ((BitVec.ofNat 64 l).toNat % 64)) &&& 1#64 = BitVec.ofNat 64 (dblN l) := by
  unfold dblMask dblN
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;>
  generalize DBL 0 = b0 <;> generalize DBL 1 = b1 <;> generalize DBL 2 = b2 <;> generalize DBL 3 = b3 <;>
  revert b0 b1 b2 b3 <;> decide

theorem dblN_le (l : Nat) : dblN l ≤ 1 := by unfold dblN; cases DBL l <;> decide

/-- Registers the stub may change. -/
def dblClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28]

theorem decode_jr_t3 : decodeInstruction 0x000e0067#32 = some (.base (.JALR .x0 .x28 0#12)) := rfl

/-- `jalr zero, 0(t3)`. -/
theorem steps_jr_t3 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x000e0067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x28 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_jr_t3]
  have hs : ordinaryStep s (.base (.JALR .x0 .x28 0#12)) = some (s.setPC (s.getReg .x28 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem leafJmp_step {image : Image} {pc target : Word} (h : LeafJmpAt image pc target) (s : MachineState) (hpc : s.pc = pc) :
    Steps image s 1 1 (s.setPC target) := by
  obtain ⟨w, off, hc, hd, ht⟩ := h
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; exact (BitVec.add_zero pc).symm), hd]
  have e := Steps.of_j hf
  rwa [hpc, ht] at e

def dbA : List (BitVec 32) := (dblC0.drop 0).take 4
def dbB : List (BitVec 32) := (dblC1.drop 0).take 22
def dbC : List (BitVec 32) := (dblC1.drop 23).take 1
def dbD : List (BitVec 32) := (dblC2.drop 0).take 5
shrincs_block dbAS := symRun {} dbA 0x1000#64 30
shrincs_block dbBS := symRun { noAlias := true } dbB 0x1000#64 60
shrincs_block dbCS := symRun {} dbC 0x1000#64 30
shrincs_block dbDS := symRun {} dbD 0x1000#64 30

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad)
include hT

/-- **The leaf stub**, entered by `jal ra` with the first answer at `ADDR_HOUT` and the leaf block (64 bytes) at `a0`. -/
theorem dbl_spec (s : MachineState) (hpc : s.pc = T.dbl) {l tree lf A : Nat} {a : BitVec 256} (hl : l < 4) (hlf : lf < 4096)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l) (h9 : s.getReg .x9 = BitVec.ofNat 64 tree) (h18 : s.getReg .x18 = BitVec.ofNat 64 lf)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (hA1 : 0x1600 ≤ A) (hA2 : A + 64 ≤ 0x1780) (hA3 : A % 8 = 0) (hA : HoutAt s a) :
    SimRun image s (leafFinM l tree lf a) 48 (fun t nd c => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      RegsPreserved dblClob s t ∧ MemEqOutside [(0x1000, 0x1060), (A, A + 64)] s t ∧ Cost c (21 + 29 * dblN l) (dblN l)) := by
  have hid : ∀ r ∈ dblClob, r ∈ dblClob := fun _ h => h
  have s1 := symRun_reloc dbAS rfl (piece (off' := 0x0#64) hT.dbl_s0 0 4 (by decide) rfl) s (by rw [hpc]; exact (BitVec.add_zero _).symm)
    (by simp [Result.obligs, dbAS.res, Oblig.all])
  have v5 : (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))).getReg .x5 = BitVec.ofNat 64 (dblN l) := by
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8]
    exact mask_bit hl
  have r1 : RegsPreserved dblClob s (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 : ∀ x, (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have c1 : dbAS.res.steps = 4 ∧ dbAS.res.cycles = 4 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at s1
  cases hd : DBL l
  · -- a single leaf: on into `hout_nodem`
    have h0 : dblN l = 0 := dblN_single hd
    have e := v5
    rw [h0] at e
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8] at e
    have p1 := bv_reloc_off T.dbl 0x0#64 (dbAS.res.pc.eval s) 0x10#64 (by
      simp only [dbAS.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h8, e]; decide)
    generalize hu : dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64)) = u at *
    have pu : u.pc = T.dbl + 0x10#64 := by rw [← hu, SymState.toState_pc, p1]
    have s2 := leafJmp_step hT.dbl_j0 u pu
    obtain ⟨y, s3, yp, y10, y11, y12, yr, ym⟩ := houtNodeM_spec hT.hout_nodem (u.setPC T.hout_nodem) rfl a
      ((MachineState.getMem_setPC ..).trans ((m1 _).trans (by simpa using hA 0 (by decide))))
      ((MachineState.getMem_setPC ..).trans ((m1 _).trans (hA 1 (by decide))))
      ((MachineState.getMem_setPC ..).trans ((m1 _).trans (hA 2 (by decide))))
    rw [show leafFinM l tree lf a = pure (leafNodeOf l a) by simp [leafFinM, hd]]
    refine (HtVer.simPure (leafNodeOf l a) ((s1.trans s2).trans s3) ⟨?_, ?_, inLeaf_leafNodeOf l a, ?_, fun x _ => ?_, ?_⟩).conseq (by decide)
      (fun _ _ _ h _ => h)
    · rw [yp, MachineState.getReg_setPC, ← hu]; rfl
    · rw [leafNodeOf_single hd]; exact ⟨y10, y11, y12⟩
    · exact (r1.trans (fun r _ => MachineState.getReg_setPC ..) hid hid).trans yr hid (by decide)
    · rw [ym, MachineState.getMem_setPC, m1]
    · rw [h0]; exact HtVer.costMono (HtVer.costSteps _ _) (by decide) le_rfl
  · -- a doubled leaf: the second call
    have h0 : dblN l = 1 := by simp [dblN, hd]
    have e := v5
    rw [h0] at e
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8] at e
    have p1 := bv_reloc_off T.dbl 0x0#64 (dbAS.res.pc.eval s) 0x14#64 (by
      simp only [dbAS.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h8, e]; decide)
    have q10 : (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))).getReg .x10 = BitVec.ofNat 64 A :=
      (show _ = s.getReg .x10 from rfl).trans h10
    generalize hu : dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64)) = u at *
    have pu : u.pc = T.dbl + 0x14#64 := by rw [← hu, SymState.toState_pc, p1]
    have u8 := (r1 .x8 (by decide)).trans h8
    have u9 := (r1 .x9 (by decide)).trans h9
    have u18 := (r1 .x18 (by decide)).trans h18
    have u1 : u.getReg .x1 = s.getReg .x1 := by rw [← hu]; rfl
    have hAu : ∀ i < 4, u.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) = a.extractLsb' (64 * i) 64 := fun i hi => (m1 _).trans (hA i hi)
    have hAneW : ∀ x y : Word, (BitVec.ofNat 64 A + x = BitVec.ofNat 64 A + y) = (x = y) := fun x y =>
      propext ⟨fun h => by
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)] at this
        have := x.isLt
        have := y.isLt
        omega, fun h => by rw [h]⟩
    have hAc : ∀ i c, i < 64 → c < 0x1100 → (BitVec.ofNat 64 c = BitVec.ofNat 64 A + BitVec.ofNat 64 i) = False := fun i c hi hc =>
      propext ⟨fun h => by
        rw [bv_ofNat_add] at h
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        omega, False.elim⟩
    have w0 : u.getMem 4160#64 = a.extractLsb' 0 64 := by rw [show (4160#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 0) from by decide]; exact hAu 0 (by decide)
    have w1 : u.getMem 4168#64 = a.extractLsb' 64 64 := by rw [show (4168#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 1) from by decide]; exact hAu 1 (by decide)
    have w2 : u.getMem 4176#64 = a.extractLsb' 128 64 := by rw [show (4176#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 2) from by decide]; exact hAu 2 (by decide)
    have w3 : u.getMem 4184#64 = a.extractLsb' 192 64 := by rw [show (4184#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 3) from by decide]; exact hAu 3 (by decide)
    have s3 := symRun_reloc dbBS rfl (piece (off' := 0x14#64) hT.dbl_s1 0 22 (by decide) rfl) u pu (by
      simp only [Result.obligs, dbBS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, q10, and_true]
      simp only [bv_ofNat_add]
      repeat' apply And.intro
      all_goals first | exact HtVer.ofNat_valid (by omega) (by omega) | exact HtVer.ofNat_ne (by omega) (by omega) (by omega))
    have c3 : dbBS.res.steps = 22 ∧ dbBS.res.cycles = 22 := ⟨rfl, rfl⟩
    rw [c3.1, c3.2] at s3
    have p3 := bv_reloc_off T.dbl 0x14#64 (dbBS.res.pc.eval u) 0x6c#64 (by simp [dbBS.res, E.eval])
    generalize hv : dbBS.res.st.toState u (dbBS.res.pc.eval u + (T.dbl + 0x14#64 - 0x1000#64)) = v at *
    have v5 : v.getReg .x5 = 0#64 := by rw [← hv]; rfl
    have v10 : v.getReg .x10 = BitVec.ofNat 64 A := by rw [← hv]; exact (show _ = u.getReg .x10 from rfl).trans q10
    have v11 : v.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by rw [← hv]; rfl
    have v12 : v.getReg .x12 = ADDR_HOUT := by rw [← hv]; rfl
    have v1 : v.getReg .x1 = s.getReg .x1 := by rw [← hv]; exact (show _ = u.getReg .x1 from rfl).trans u1
    have r3 : RegsPreserved dblClob u v := by rw [← hv]; exact SymState.regsPreserved rfl u _
    have m3 : MemEqOutside [(A, A + 64)] u v := fun x hx => by
      have h := hx (A, A + 64) (by simp)
      rw [← hv]
      apply memEval_eq_of_ne
      simp only [dbBS.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval, q10, List.forall_mem_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega)
    have hq : hashInput v = wireLeaf2 l tree lf a := by
      unfold wireLeaf2 wireRep
      apply hashInput_eq_mkQuery _ (BitVec.ofNat 64 A) 1 (by decide) _ v10 v11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      intro j hj
      rw [← hv]
      interval_cases j <;> simp only [SymState.toState_getMem, dbBS.res, memEval, Addr.eval, E.eval, BinOp.eval, u8, u9, q10, u18, w0, w1, w2, w3,
        Nat.reduceMul, hAc] <;> simp (config := { decide := true }) only [hAneW, ↓reduceIte]
      exact HtVer.hdr_rep l lf (by omega) (by omega)
    have pv : v.pc = (T.dbl + 0x14#64) + BitVec.ofNat 64 (4 * 22) := by rw [← hv, SymState.toState_pc, p3, BitVec.add_assoc]; rfl
    have hf : fetch image v = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hT.dbl_s1 22 0x00000073#32 rfl v pv, decode_ecall]
    have hav := hashArgumentsValid_of v (BitVec.ofNat 64 A) ADDR_HOUT 1 v10 v11 v12 le_rfl (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hA3)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
    rw [show leafFinM l tree lf a = hQuery (wireLeaf2 l tree lf a) >>= fun a2 => pure (leafNodeOf l a2) by simp [leafFinM, hd]]
    refine (HtVer.simPre (s1.trans s3) (VfCommonHelpers.SimRun.bind_flat (SimRun.of_hash hf v5 hav hq) (m₂ := 21)
      (Q := fun t nd c => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧ RegsPreserved dblClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (A, A + 64)] s t ∧ Cost c 24 1) (fun w a2 c hw _ => ?_)) ?_).conseq (by decide) (fun _ _ _ h _ => h)
    · obtain ⟨rfl, rfl⟩ := hw
      have hwo := writeHash_getMem_words v a2
      rw [v12] at hwo
      have s4 := symRun_reloc dbCS rfl (piece (off' := 0x70#64) hT.dbl_s1 23 1 (by decide) rfl) (writeHash v a2) (by rw [writeHash_pc, pv, BitVec.add_assoc, BitVec.add_assoc]; rfl)
        (by simp [Result.obligs, dbCS.res, Oblig.all])
      have p4 := bv_reloc_off T.dbl 0x70#64 (dbCS.res.pc.eval (writeHash v a2)) 0x74#64 (by simp [dbCS.res, E.eval])
      generalize hw4 : dbCS.res.st.toState (writeHash v a2) (dbCS.res.pc.eval (writeHash v a2) + (T.dbl + 0x70#64 - 0x1000#64)) = w4 at *
      have t28 : w4.getReg .x28 = s.getReg .x1 := by
        rw [← hw4]; exact (show _ = (writeHash v a2).getReg .x1 from rfl).trans ((writeHash_getReg _ _ _).trans v1)
      have r4 : RegsPreserved dblClob (writeHash v a2) w4 := by rw [← hw4]; exact SymState.regsPreserved rfl _ _
      have m4 : ∀ x, w4.getMem x = (writeHash v a2).getMem x := by rw [← hw4]; exact SymState.memEq_of_nil rfl _ _
      have c4 : dbCS.res.steps = 1 ∧ dbCS.res.cycles = 1 := ⟨rfl, rfl⟩
      rw [c4.1, c4.2] at s4
      obtain ⟨w5, s5, p5, ra5, r5, m5⟩ := call_step hT.dbl_c1 w4 (by rw [← hw4, SymState.toState_pc, p4])
      obtain ⟨y, s6, yp, y10, y11, y12, yr, ym⟩ := houtNodeM_spec hT.hout_nodem w5 p5 a2 ((m5 _).trans ((m4 _).trans (by simpa using hwo.1)))
        ((m5 _).trans ((m4 _).trans hwo.2.1)) ((m5 _).trans ((m4 _).trans hwo.2.2.1))
      rw [ra5] at yp
      have y28 : y.getReg .x28 = s.getReg .x1 := (yr .x28 (by decide)).trans ((r5 .x28 (by decide)).trans t28)
      have s7 := symRun_reloc dbDS rfl (piece (off' := 0x78#64) hT.dbl_s2 0 5 (by decide) rfl) y (by rw [yp, BitVec.add_assoc]; rfl)
        (by simp [Result.obligs, dbDS.res, Oblig.all])
      have p7 := bv_reloc_off T.dbl 0x78#64 (dbDS.res.pc.eval y) 0x8c#64 (by simp [dbDS.res, E.eval])
      generalize hw7 : dbDS.res.st.toState y (dbDS.res.pc.eval y + (T.dbl + 0x78#64 - 0x1000#64)) = w7 at *
      have c7 : dbDS.res.steps = 5 ∧ dbDS.res.cycles = 5 := ⟨rfl, rfl⟩
      rw [c7.1, c7.2] at s7
      have s8 := steps_jr_t3 hT.dbl_s2 5 rfl w7 (by rw [← hw7, SymState.toState_pc, p7, BitVec.add_assoc]; rfl)
      have z28 : w7.getReg .x28 = s.getReg .x1 := by rw [← hw7]; exact (show _ = y.getReg .x28 from rfl).trans y28
      obtain ⟨k0, k1, k2⟩ := HtVer.leaf_words hd a2
      have n10 : w7.getReg .x10 = nodeLo0 (leafNodeOf l a2) := by rw [← hw7]; exact ((show _ = y.getReg .x10 from rfl).trans y10).trans k0.symm
      have n11 : w7.getReg .x11 = nodeLo1 (leafNodeOf l a2) := by rw [← hw7, k1, ← y11]; rfl
      have n12 : w7.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (leafNodeOf l a2)) := by rw [← hw7, k2, ← y12]; rfl
      have r7 : RegsPreserved dblClob y w7 := by rw [← hw7]; exact SymState.regsPreserved rfl _ _
      have m7 : ∀ x, w7.getMem x = y.getMem x := by rw [← hw7]; exact SymState.memEq_of_nil rfl _ _
      refine HtVer.simPure _ (((s4.trans s5).trans s6).trans (s7.trans s8)) ⟨?_, ⟨?_, ?_, ?_⟩, inLeaf_leafNodeOf l a2, ?_, ?_, ?_⟩
      · show w7.getReg .x28 &&& ~~~1#64 = _
        rw [z28]
      · rw [MachineState.getReg_setPC]; exact n10
      · rw [MachineState.getReg_setPC]; exact n11
      · rw [MachineState.getReg_setPC]; exact n12
      · intro r hr
        rw [MachineState.getReg_setPC]
        exact ((((r1.trans r3 hid hid).trans (fun r _ => writeHash_getReg _ _ _) hid hid).trans r4 hid hid).trans
          (r5.mono (by decide) : RegsPreserved dblClob w4 w5) hid hid |>.trans yr hid (by decide) |>.trans r7 hid hid) r hr
      · intro x hx
        rw [MachineState.getMem_setPC, m7, ym, m5, m4]
        have h0 := hx (0x1000, 0x1060) (by simp)
        rw [writeHash_getMem_ne _ _ _ (by rw [v12]; rintro rfl; revert h0; decide) (by rw [v12]; rintro rfl; revert h0; decide)
          (by rw [v12]; rintro rfl; revert h0; decide) (by rw [v12]; rintro rfl; revert h0; decide)]
        rw [m3 x (fun r hr => hx r (by simp at hr; simp [hr])), m1]
      · have hb : (wireLeaf2 l tree lf a).blocks = 1 := by simp [wireLeaf2]
        simp only [Cost, ExecCost.add, hb]
        omega
    · rintro t nd c ⟨q1', q2', q3', q4', q5', q6'⟩
      exact ⟨q1', q2', q3', q4', q5', HtVer.costMono (HtVer.costAdd (HtVer.costSteps _ _) q6') (by simp [h0]) (by simp [h0])⟩

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
end

