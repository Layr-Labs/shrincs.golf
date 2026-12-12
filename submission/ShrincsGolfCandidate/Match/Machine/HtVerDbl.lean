import ShrincsGolfCandidate.Match.Machine.HtVerChains
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame

section
-- (merged from ShrincsGolfCandidate/Match/Machine/HtVerDbl.lean)
/-! # `ht_verify`: the tail stub of the doubled leaves

Two sites of `ht_verify` jump into a stub after `fold_ok` that reads slot 15 of the metadata row (`dblN l`):
- the leaf (pc 153): on a doubled layer it hashes the leaf address and the answer once more (`wireLeaf2`) and keeps 119 low bits
  (`leafNodeOf`); else it goes on into `hout_nodem` as before;
- the range check of the sibling leaf (pc 88): the high part is shifted by `56 - dblN l`, so it is checked against `LEAF_RADIX l`. -/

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

/-- A piece of the inlined doubled-leaf block (`CODE_ht_verify[191..217]`, 27 words). -/
def dsl (i n : Nat) : List (BitVec 32) := ((CODE_ht_verify.drop 191).take 27 |>.drop i).take n
abbrev dpc (i : Nat) : Word := BitVec.ofNat 64 (VF_PC_dbl_stub.toNat + 4 * i)

private theorem dpc_eq (i : Nat) : dpc i = VF_PC_dbl_stub + BitVec.ofNat 64 (4 * i) := by
  simpa only [dpc, BitVec.ofNat_toNat, BitVec.setWidth_eq] using (bv_ofNat_add VF_PC_dbl_stub.toNat (4 * i)).symm

private theorem codeAt_VF_dbl_inl : CodeAt verifyImage VF_PC_dbl_stub ((CODE_ht_verify.drop 191).take 27) := by
  have h := CodeAt.sub codeAt_VF_ht_verify 191 27 (by decide)
  rwa [show VF_PC_ht_verify + BitVec.ofNat 64 (4 * 191) = VF_PC_dbl_stub by decide] at h

theorem code_dsl (i n : Nat) (h : i + n ≤ 27) : CodeAt verifyImage (dpc i) (dsl i n) := by
  have hlen : ((CODE_ht_verify.drop 191).take 27).length = 27 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_dbl_inl i n (by omega)
  simpa only [dsl, dpc_eq] using h1

/-- One straight piece of the inlined doubled-leaf block. -/
theorem dstp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (dsl i n) (dpc i) 60 = some r) (h : i + n ≤ 27) (s : MachineState)
    (hpc : s.pc = dpc i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_dsl i n h) s hpc ho

shrincs_block d0 := symRun { noAlias := true } (dsl 0 2) (dpc 0) 60
shrincs_block d2 := symRun { noAlias := true } (dsl 2 17) (dpc 2) 60
shrincs_block d20 := symRun { noAlias := true } (dsl 20 1) (dpc 20) 60
shrincs_block d21 := symRun { noAlias := true } (dsl 21 1) (dpc 21) 60
shrincs_block d22 := symRun { noAlias := true } (dsl 22 5) (dpc 22) 60
shrincs_block radCheck := symRun { noAlias := true } (sl 67 6) (pcv 67) 60

/-- The hash call of the block, with its answer at `ADDR_HOUT`. -/
theorem dhash_step {s : MachineState} (src : Nat) (q : Query) (hpc : s.pc = dpc 19)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * 1)) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h8 : src % 8 = 0) (hr : src + 64 * 1 ≤ 0x1000000) (hq : hashInput s = q) (hqb : q.blocks = 1) :
    SimRun verifyImage s (hQuery q) 1 (fun t a c => t.pc = dpc 20 ∧ HoutAt t a ∧ (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
      Cost c 0 1) := by
  have hf : fetch verifyImage s = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_VF_dbl_inl 19 0x00000073#32 (by decide +kernel) s (by rw [hpc, dpc_eq]),
      decode_ecall]
  have hv := hashArgumentsValid_of s (BitVec.ofNat 64 src) ADDR_HOUT 1 h10 h11 h12 le_rfl (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hr) (by decide) (by decide)
  refine (SimRun.of_hash hf h5 hv hq).conseq le_rfl ?_
  rintro t a c ⟨rfl, rfl⟩ _
  have hw4 := writeHash_getMem_words s a
  rw [h12] at hw4
  refine ⟨?_, fun j hj => ?_, fun r => writeHash_getReg _ _ _, fun x hx => ?_, ?_⟩
  · rw [writeHash_pc, hpc]
    exact (bv_ofNat_add _ 4).trans (congrArg _ (by omega))
  · interval_cases j
    · simpa using hw4.1
    · exact hw4.2.1
    · exact hw4.2.2.1
    · exact hw4.2.2.2
  · have h0 := hx (0x1000, 0x1060) (by simp)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert h0 <;> decide
  · simp only [Cost, hqb, le_refl, and_true, Nat.add_zero]

/-! ### Values -/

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

/-! ### The leaf -/

/-- The inlined doubled-leaf block, entered by fallthrough at `dpc 0 = pcv 125` with the leaf hash answer at `ADDR_HOUT`, `t0 = 0`, `a0 = A`, `a1 = 64`, `a2 = ADDR_HOUT`. -/
theorem leaf_stub {s : MachineState} {l tree lf A : Nat} {a : BitVec 256} (hl : l < 4) (hlf : lf < 1024) (hpc : s.pc = dpc 0) (hgp : s.getReg .x3 = 0x1000#64)
    (h5 : s.getReg .x5 = 0#64) (h8 : s.getReg .x8 = BitVec.ofNat 64 l) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l))
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * 1)) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 tree) (h19 : s.getReg .x19 = BitVec.ofNat 64 lf)
    (hrow : s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * 15)) = BitVec.ofNat 64 (dblN l))
    (hA1 : 0x1600 ≤ A) (hA2 : A + 64 ≤ 0x1780) (hA3 : A % 8 = 0) (hA : HoutAt s a) :
    SimRun verifyImage s (leafFinM l tree lf a) 46 (fun t nd c => t.pc = pcv 126 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c (20 + 24 * dblN l) (dblN l)) := by
  have hid : ∀ r ∈ chClob, r ∈ chClob := fun _ h => h
  have hv : accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 120#64) 8 = true := by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have hr' : s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 120#64) = BitVec.ofNat 64 (dblN l) := by rw [bv_ofNat_add]; exact hrow
  have s1 := dstp d0 (by decide) s hpc (by simp only [Result.obligs, d0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, and_true]; exact hv)
  have r1 : RegsPreserved chClob s (d0.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ x, (d0.res.toState s).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have q10 : (d0.res.toState s).getReg .x10 = BitVec.ofNat 64 A := (show _ = s.getReg .x10 from rfl).trans h10
  have q28 : (d0.res.toState s).getReg .x28 = BitVec.ofNat 64 (dblN l) := by
    simp only [Result.toState, SymState.toState_getReg, d0.res, RegFile.get, E.eval, BinOp.eval, h9, hr']
  have c1 : d0.res.steps = 2 ∧ d0.res.cycles = 2 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at s1
  cases hd : DBL l
  · -- a single leaf: jump straight to `d20` (`jal ra, hout_nodem`) then `d21` (`beq t3, x0, +24`)
    have h0 : dblN l = 0 := dblN_single hd
    rw [h0] at hr' q28
    have p1 : (d0.res.toState s).pc = dpc 20 := by
      simp only [Result.toState, SymState.toState_pc, d0.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h9, hr']; rfl
    generalize d0.res.toState s = u at *
    have s2 := dstp d20 (by decide) u p1 (by simp [Result.obligs, d20.res, Oblig.all])
    have c2 : d20.res.steps = 1 ∧ d20.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [c2.1, c2.2] at s2
    have p2 : (d20.res.toState u).pc = VF_PC_hout_nodem := rfl
    have l2 : (d20.res.toState u).getReg .x1 = dpc 21 := rfl
    have r2 : RegsPreserved chClob u (d20.res.toState u) := SymState.regsPreserved rfl u _
    have m2 : ∀ x, (d20.res.toState u).getMem x = u.getMem x := SymState.memEq_of_nil rfl u _
    have u28 : (d20.res.toState u).getReg .x28 = 0#64 := (show _ = u.getReg .x28 from rfl).trans q28
    obtain ⟨y, s3, yp, y10, y11, y12, yr, ym⟩ := ShrincsGolfCandidate.S2769.Machine.houtNodeM_spec codeAt_VF_hout_nodem (d20.res.toState u) p2
      ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) a ((m2 _).trans ((m1 _).trans (by simpa using hA 0 (by decide))))
      ((m2 _).trans ((m1 _).trans (hA 1 (by decide)))) ((m2 _).trans ((m1 _).trans (hA 2 (by decide))))
    rw [l2, show dpc 21 &&& ~~~1#64 = dpc 21 by decide] at yp
    have y28 : y.getReg .x28 = 0#64 := (yr .x28 (by decide)).trans u28
    have s4 := dstp d21 (by decide) y yp (by simp [Result.obligs, d21.res, Oblig.all])
    have c4 : d21.res.steps = 1 ∧ d21.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [c4.1, c4.2] at s4
    have p4 : (d21.res.toState y).pc = pcv 126 := by
      simp only [Result.toState, SymState.toState_pc, d21.res, E.eval, CmpOp.eval, y28]; rfl
    have r4 : RegsPreserved chClob y (d21.res.toState y) := SymState.regsPreserved rfl y _
    have m4 : ∀ x, (d21.res.toState y).getMem x = y.getMem x := SymState.memEq_of_nil rfl y _
    rw [show leafFinM l tree lf a = pure (leafNodeOf l a) by simp [leafFinM, hd]]
    refine (simPure (leafNodeOf l a) (((s1.trans s2).trans s3).trans s4) ⟨p4, ?_, inLeaf_leafNodeOf l a, ?_,
      fun x _ => (m4 x).trans ((ym x).trans ((m2 x).trans (m1 x))), ?_⟩).conseq (by decide) (fun _ _ _ h _ => h)
    · rw [leafNodeOf_single hd]; exact ⟨(show _ = y.getReg .x10 from rfl).trans y10, (show _ = y.getReg .x11 from rfl).trans y11, (show _ = y.getReg .x12 from rfl).trans y12⟩
    · exact ((r1.trans r2 hid hid).trans yr hid (by decide)).trans r4 hid hid
    · rw [h0]; exact costMono (costSteps _ _) (by decide) le_rfl
  · -- a doubled leaf: build second hash block, ecall, hout_nodem, fall through d21, mask d22
    have h0 : dblN l = 1 := by simp [dblN, hd]
    rw [h0] at hr' q28
    have p1 : (d0.res.toState s).pc = dpc 2 := by
      simp only [Result.toState, SymState.toState_pc, d0.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h9, hr']; rfl
    have r1' : RegsPreserved [.x28] s (d0.res.toState s) := SymState.regsPreserved rfl s _
    generalize hu : d0.res.toState s = u at *
    have u3 := (r1' .x3 (by decide)).trans hgp
    have u5 := (r1' .x5 (by decide)).trans h5
    have u8 := (r1' .x8 (by decide)).trans h8
    have u9 := (r1' .x9 (by decide)).trans h9
    have u10 := q10
    have u11 := (r1' .x11 (by decide)).trans h11
    have u12 := (r1' .x12 (by decide)).trans h12
    have u18 := (r1' .x18 (by decide)).trans h18
    have u19 := (r1' .x19 (by decide)).trans h19
    have hAu : ∀ i < 4, u.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) = a.extractLsb' (64 * i) 64 := fun i hi => (m1 _).trans (hA i hi)
    have hAneW : ∀ x y : Word, (BitVec.ofNat 64 A + x = BitVec.ofNat 64 A + y) = (x = y) := fun x y =>
      propext ⟨fun h => by
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)] at this
        have := x.isLt; have := y.isLt; omega, fun h => by rw [h]⟩
    have hAc : ∀ i c, i < 64 → c < 0x1100 → (BitVec.ofNat 64 c = BitVec.ofNat 64 A + BitVec.ofNat 64 i) = False := fun i c hi hc =>
      propext ⟨fun h => by
        rw [bv_ofNat_add] at h
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega, False.elim⟩
    have w0 : u.getMem 4160#64 = a.extractLsb' 0 64 := by rw [show (4160#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 0) from by decide]; exact hAu 0 (by decide)
    have w1 : u.getMem 4168#64 = a.extractLsb' 64 64 := by rw [show (4168#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 1) from by decide]; exact hAu 1 (by decide)
    have w2 : u.getMem 4176#64 = a.extractLsb' 128 64 := by rw [show (4176#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 2) from by decide]; exact hAu 2 (by decide)
    have w3 : u.getMem 4184#64 = a.extractLsb' 192 64 := by rw [show (4184#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 3) from by decide]; exact hAu 3 (by decide)
    have s3 := dstp d2 (by decide) u p1 (by
      simp only [Result.obligs, d2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u3, u10, BitVec.reduceAdd, and_true]
      simp only [bv_ofNat_add]
      repeat' apply And.intro
      all_goals first | exact ofNat_valid (by omega) (by omega) | exact ofNat_ne (by omega) (by omega) (by omega))
    have c3 : d2.res.steps = 17 ∧ d2.res.cycles = 17 := ⟨rfl, rfl⟩
    rw [c3.1, c3.2] at s3
    have r3 : RegsPreserved chClob u (d2.res.toState u) := SymState.regsPreserved rfl u _
    have r3' : RegsPreserved [.x6, .x7] u (d2.res.toState u) := SymState.regsPreserved rfl u _
    have v5 : (d2.res.toState u).getReg .x5 = 0#64 := (r3' .x5 (by decide)).trans u5
    have v10 : (d2.res.toState u).getReg .x10 = BitVec.ofNat 64 A := (r3' .x10 (by decide)).trans u10
    have v11 : (d2.res.toState u).getReg .x11 = BitVec.ofNat 64 (64 * 1) := (r3' .x11 (by decide)).trans u11
    have v12 : (d2.res.toState u).getReg .x12 = ADDR_HOUT := (r3' .x12 (by decide)).trans u12
    have v28 : (d2.res.toState u).getReg .x28 = 1#64 := (r3' .x28 (by decide)).trans q28
    have p3 : (d2.res.toState u).pc = dpc 19 := rfl
    have m3 : MemEqOutside [(A, A + 64)] u (d2.res.toState u) := fun x hx => by
      have h := hx (A, A + 64) (by simp)
      apply memEval_eq_of_ne
      simp only [d2.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval, u10, List.forall_mem_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega)
    have hq : hashInput (d2.res.toState u) = wireLeaf2 l tree lf a := by
      unfold wireLeaf2 wireRep
      apply hashInput_eq_mkQuery _ (BitVec.ofNat 64 A) 1 (by decide) _ v10 v11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      intro j hj
      interval_cases j <;> simp only [Result.toState, SymState.toState_getMem, d2.res, memEval, Addr.eval, E.eval, BinOp.eval, u3, u8, u9, u10, u18, u19, BitVec.reduceAdd, w0, w1, w2, w3,
        Nat.reduceMul, hAc] <;> simp (config := { decide := true }) only [hAneW, ↓reduceIte]
      exact hdr_rep l lf (by omega) (by omega)
    have hh := dhash_step A (wireLeaf2 l tree lf a) p3 v5 v10 v11 v12 (by omega) (by omega) hq rfl
    generalize d2.res.toState u = v at *
    rw [show leafFinM l tree lf a = hQuery (wireLeaf2 l tree lf a) >>= fun a2 => pure (leafNodeOf l a2) by simp [leafFinM, hd]]
    refine (simPre (s1.trans s3) (SimRun.bind_flat hh (m₂ := 20) (Q := fun t nd c => t.pc = pcv 126 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      InLeaf l nd ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 25 1) (fun w a2 c hw _ => ?_)) (Q := fun t nd c => t.pc = pcv 126 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      InLeaf l nd ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c (20 + 24 * dblN l) (dblN l)) ?_).conseq (by decide) (fun _ _ _ h _ => h)
    · obtain ⟨w1', w2', w3', w4', w5'⟩ := hw
      have s4 := dstp d20 (by decide) w w1' (by simp [Result.obligs, d20.res, Oblig.all])
      have c4 : d20.res.steps = 1 ∧ d20.res.cycles = 1 := ⟨rfl, rfl⟩
      rw [c4.1, c4.2] at s4
      have p4 : (d20.res.toState w).pc = VF_PC_hout_nodem := rfl
      have l4 : (d20.res.toState w).getReg .x1 = dpc 21 := rfl
      have r4 : RegsPreserved chClob w (d20.res.toState w) := SymState.regsPreserved rfl w _
      have m4 : ∀ x, (d20.res.toState w).getMem x = w.getMem x := SymState.memEq_of_nil rfl w _
      have w28 : (d20.res.toState w).getReg .x28 = 1#64 := (show _ = w.getReg .x28 from rfl).trans ((w3' .x28).trans v28)
      obtain ⟨y, s5, yp, y10, y11, y12, yr, ym⟩ := ShrincsGolfCandidate.S2769.Machine.houtNodeM_spec codeAt_VF_hout_nodem (d20.res.toState w) p4
        ((r4 .x3 (by decide)).trans ((w3' .x3).trans ((r3 .x3 (by decide)).trans u3))) a2 ((m4 _).trans (by simpa using w2' 0 (by decide)))
        ((m4 _).trans (w2' 1 (by decide))) ((m4 _).trans (w2' 2 (by decide)))
      rw [l4, show dpc 21 &&& ~~~1#64 = dpc 21 by decide] at yp
      have y28 : y.getReg .x28 = 1#64 := (yr .x28 (by decide)).trans w28
      have s6a := dstp d21 (by decide) y yp (by simp [Result.obligs, d21.res, Oblig.all])
      have c6a : d21.res.steps = 1 ∧ d21.res.cycles = 1 := ⟨rfl, rfl⟩
      rw [c6a.1, c6a.2] at s6a
      have p6a : (d21.res.toState y).pc = dpc 22 := by
        simp only [Result.toState, SymState.toState_pc, d21.res, E.eval, CmpOp.eval, y28]; rfl
      have r6a : RegsPreserved chClob y (d21.res.toState y) := SymState.regsPreserved rfl y _
      have m6a : ∀ x, (d21.res.toState y).getMem x = y.getMem x := SymState.memEq_of_nil rfl y _
      have s6b := dstp d22 (by decide) (d21.res.toState y) p6a (by simp [Result.obligs, d22.res, Oblig.all])
      have c6b : d22.res.steps = 5 ∧ d22.res.cycles = 5 := ⟨rfl, rfl⟩
      rw [c6b.1, c6b.2] at s6b
      have p6 : (d22.res.toState (d21.res.toState y)).pc = pcv 126 := rfl
      have r6b : RegsPreserved chClob (d21.res.toState y) (d22.res.toState (d21.res.toState y)) := SymState.regsPreserved rfl _ _
      have m6b : ∀ x, (d22.res.toState (d21.res.toState y)).getMem x = (d21.res.toState y).getMem x := SymState.memEq_of_nil rfl _ _
      obtain ⟨k0, k1, k2⟩ := leaf_words hd a2
      have n10 : (d22.res.toState (d21.res.toState y)).getReg .x10 = nodeLo0 (leafNodeOf l a2) := ((show _ = y.getReg .x10 from rfl).trans y10).trans k0.symm
      have n11 : (d22.res.toState (d21.res.toState y)).getReg .x11 = nodeLo1 (leafNodeOf l a2) := by rw [k1, ← y11]; rfl
      have n12 : (d22.res.toState (d21.res.toState y)).getReg .x12 = BitVec.ofNat 64 (nodeHiBit (leafNodeOf l a2)) := by rw [k2, ← y12]; rfl
      refine simPure _ (((s4.trans s5).trans s6a).trans s6b) ⟨p6, ⟨n10, n11, n12⟩, inLeaf_leafNodeOf l a2, ?_, ?_, ?_⟩
      · exact (((((r1.trans r3 hid hid).trans (fun r _ => w3' r) hid hid).trans r4 hid hid).trans yr hid (by decide)).trans r6a hid hid).trans r6b hid hid
      · intro x hx
        rw [m6b, m6a, ym, m4, w4' x (fun r hr => hx r (by simp at hr; simp [hr])), m3 x (fun r hr => by
          simp at hr; subst hr; have := hx (0x1600, 0x1780) (by simp); simp only at this ⊢; omega), m1]
      · exact costMono (costAdd w5' (costSteps _ _)) (by decide) (by decide)
    · rintro t nd c ⟨q1', q2', q3', q4', q5', q6'⟩
      exact ⟨q1', q2', q3', q4', q5', costMono (costAdd (costSteps _ _) q6') (by simp [h0]) (by simp [h0])⟩

/-! ### The range check of the sibling leaf -/

theorem hi_ltk {V : Nat} (k : Nat) (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> k).ult 135#64 = decide (V < 135 * 2 ^ (64 + k)) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), show (135#64 : Word).toNat = 135 from rfl]
  refine decide_eq_decide.2 ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), pow_add]

/-- The relinked verifier checks the carried sibling against the layer's leaf radix. -/
theorem rad_stub {s : MachineState} {l V : Nat} (hl : l < 4) (hV : V < 2 ^ 128)
    (hpc : s.pc = pcv 67) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l))
    (hrow : s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * 15)) = BitVec.ofNat 64 (dblN l))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (V / 2 ^ 64)) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc = (if V < LEAF_RADIX l then pcv 70 else 0xffc#64) ∧
      RegsPreserved [.x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hv : accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 120#64) 8 = true := by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have hr' : s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 120#64) = BitVec.ofNat 64 (dblN l) := by
    rw [bv_ofNat_add]; exact hrow
  have hs := stp radCheck (by decide) s hpc (by
    simp only [Result.obligs, radCheck.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, and_true]
    exact hv)
  refine ⟨_, hs, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have hshift : ∃ k, (s.getReg .x31 >>> ((56#64 - s.getMem (s.getReg .x9 + 120#64)).toNat % 64)) =
      BitVec.ofNat 64 (V / 2 ^ 64) >>> k ∧ 135 * 2 ^ (64 + k) = LEAF_RADIX l := by
    rw [h9, hr', h31]
    cases hd : DBL l
    · rw [dblN_single hd]
      exact ⟨56, rfl, by rw [leafRadix_single hd]⟩
    · rw [show dblN l = 1 by simp [dblN, hd]]
      exact ⟨55, rfl, by rw [leafRadix_eq, show leafLo l = 119 by simp [leafLo, hd]]⟩
  obtain ⟨k, hword, hrad⟩ := hshift
  change (if (!BitVec.ult (s.getReg .x31 >>> ((56#64 - s.getMem (s.getReg .x9 + 120#64)).toNat % 64)) 135#64) = true
    then 0xffc#64 else pcv 70) = _
  rw [hword, hi_ltk k hV, hrad]
  by_cases h : V < LEAF_RADIX l <;> simp [h]

theorem dblN_le (l : Nat) : dblN l ≤ 1 := by unfold dblN; cases DBL l <;> decide

end ShrincsGolfCandidate.S2769.Machine.HtVer
end

