import ShrincsGolfCandidate.Match.Machine.HtVerChains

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

/-- A piece of the inlined doubled-leaf tail (`CODE_ht_verify[142..162]`). -/
def dsl (i n : Nat) : List (BitVec 32) := (CODE_ht_verify.drop (142 + i)).take n
abbrev dpc (i : Nat) : Word := BitVec.ofNat 64 (VF_PC_ht_verify.toNat + 4 * (142 + i))

private theorem dpc_eq (i : Nat) : dpc i = VF_PC_ht_verify + BitVec.ofNat 64 (4 * (142 + i)) := by
  simpa only [dpc, BitVec.ofNat_toNat, BitVec.setWidth_eq] using (bv_ofNat_add VF_PC_ht_verify.toNat (4 * (142 + i))).symm

theorem code_dsl (i n : Nat) (h : i + n ≤ 21) : CodeAt verifyImage (dpc i) (dsl i n) := by
  have hlen : CODE_ht_verify.length = 214 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_ht_verify (142 + i) n (by omega)
  simpa only [dsl, dpc_eq] using h1

/-- One straight piece of the inlined doubled-leaf tail. -/
theorem dstp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (dsl i n) (dpc i) 60 = some r) (h : i + n ≤ 21) (s : MachineState)
    (hpc : s.pc = dpc i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_dsl i n h) s hpc ho

shrincs_block d0 := symRun { noAlias := true } (dsl 0 2) (dpc 0) 60
shrincs_block d3_head := symRun { noAlias := true } (dsl 2 7) (dpc 2) 60
shrincs_block d3_iter := symRun { noAlias := true } (dsl 9 4) (dpc 9) 60
shrincs_block d3_jal := symRun { noAlias := true } (dsl 13 1) (dpc 13) 60
shrincs_block d_hm := symRun { noAlias := true } (dsl 14 1) (dpc 14) 60
shrincs_block d_end0 := symRun { noAlias := true } (dsl 15 1) (dpc 15) 60
shrincs_block d_mask := symRun { noAlias := true } (dsl 16 5) (dpc 16) 60
shrincs_block radCheck := symRun { noAlias := true } (sl 67 6) (pcv 67) 60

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

/-- The inlined doubled-leaf tail (`CODE_ht_verify[142..162]`), entered at `dpc 0 = pcv 125`
    with the leaf hash answer at `ADDR_HOUT` and `x22 = (l <<< 12) ||| (lf <<< 16)`. -/
theorem leaf_stub {s : MachineState} {l tree lf : Nat} {a : BitVec 256} (hl : l < 4) (hlf : lf < 1024)
    (hpc : s.pc = dpc 0) (hgp : s.getReg .x3 = 0x1000#64)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l)) (h18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
    (hrow : s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * 15)) = BitVec.ofNat 64 (dblN l))
    (hA : HoutAt s a) :
    SimRun verifyImage s (leafFinM l tree lf a) 57 (fun t nd c => t.pc = pcv 126 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c (20 + 36 * dblN l) (dblN l)) := by
  have hid : ∀ r ∈ chClob, r ∈ chClob := fun _ h => h
  have hv : accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 120#64) 8 = true := by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have hr' : s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 120#64) = BitVec.ofNat 64 (dblN l) := by rw [bv_ofNat_add]; exact hrow
  have s1 := dstp d0 (by decide) s hpc (by simp only [Result.obligs, d0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, and_true]; exact hv)
  have r1 : RegsPreserved chClob s (d0.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ x, (d0.res.toState s).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have c1 : d0.res.steps = 2 ∧ d0.res.cycles = 2 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at s1
  cases hd : DBL l
  · -- single leaf: skip to `dpc 14` (`jal x1, hout_nodem`), then `beq x28, x0, +24` -> `pcv 126`
    have h0 : dblN l = 0 := dblN_single hd
    rw [h0] at hr'
    have p2 : (d0.res.toState s).pc = dpc 14 := by
      simp only [Result.toState, SymState.toState_pc, d0.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h9, hr']; rfl
    have x28_1 : (d0.res.toState s).getReg .x28 = 0#64 := by
      simpa only [Result.toState, SymState.toState_getReg, d0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h9] using hr'
    generalize d0.res.toState s = u at *
    have s2 := dstp d_hm (by decide) u p2 (by simp [Result.obligs, d_hm.res, Oblig.all])
    have r2 : RegsPreserved [.x1] u (d_hm.res.toState u) := SymState.regsPreserved rfl u _
    have m2 : ∀ x, (d_hm.res.toState u).getMem x = u.getMem x := SymState.memEq_of_nil rfl u _
    have c2 : d_hm.res.steps = 1 ∧ d_hm.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [c2.1, c2.2] at s2
    obtain ⟨y, s3, yp, y10, y11, y12, yr, ym⟩ := ShrincsGolfCandidate.S2769.Machine.houtNodeM_spec codeAt_VF_hout_nodem
      (d_hm.res.toState u) rfl ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) a
      ((m2 _).trans ((m1 _).trans (by simpa using hA 0 (by decide))))
      ((m2 _).trans ((m1 _).trans (hA 1 (by decide))))
      ((m2 _).trans ((m1 _).trans (hA 2 (by decide))))
    have ypc : y.pc = dpc 15 := yp.trans (by simp [d_hm.res, Result.toState, SymState.toState_getReg, RegFile.get, E.eval]; decide)
    have y28 : y.getReg .x28 = 0#64 := (yr .x28 (by decide)).trans ((r2 .x28 (by decide)).trans x28_1)
    have s4 := dstp d_end0 (by decide) y ypc (by simp [Result.obligs, d_end0.res, Oblig.all])
    have r4 : RegsPreserved chClob y (d_end0.res.toState y) := SymState.regsPreserved rfl y _
    have m4 : ∀ x, (d_end0.res.toState y).getMem x = y.getMem x := SymState.memEq_of_nil rfl y _
    have c4 : d_end0.res.steps = 1 ∧ d_end0.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [c4.1, c4.2] at s4
    have p4 : (d_end0.res.toState y).pc = pcv 126 := by
      simp only [Result.toState, SymState.toState_pc, d_end0.res, E.eval, CmpOp.eval, y28]; decide
    rw [show leafFinM l tree lf a = pure (leafNodeOf l a) by simp [leafFinM, hd]]
    refine (simPure (leafNodeOf l a) (((s1.trans s2).trans s3).trans s4) ⟨p4, ?_, inLeaf_leafNodeOf l a, ?_, fun x _ => (m4 x).trans ((ym x).trans ((m2 x).trans (m1 x))), ?_⟩).conseq (by decide) (fun _ _ _ h _ => h)
    · rw [leafNodeOf_single hd]; exact ⟨y10, y11, y12⟩
    · exact ((r1.trans r2 hid (by decide)).trans yr hid (by decide)).trans r4 hid hid
    · rw [h0]; exact costMono (costSteps _ _) (by decide) le_rfl
  · -- doubled leaf: pack wireLeaf2 into ADDR_HBUF, call hash64ZeroGo_specV, then hout_nodem + 5-op mask
    have h0 : dblN l = 1 := by simp [dblN, hd]
    rw [h0] at hr'
    have p1 : (d0.res.toState s).pc = dpc 2 := by
      simp only [Result.toState, SymState.toState_pc, d0.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h9, hr']; rfl
    have x28_1 : (d0.res.toState s).getReg .x28 = 1#64 := by
      simpa only [Result.toState, SymState.toState_getReg, d0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h9] using hr'
    generalize hu : d0.res.toState s = u at *
    have u3 := (r1 .x3 (by decide)).trans hgp
    have u18 := (r1 .x18 (by decide)).trans h18
    have u22 := (r1 .x22 (by decide)).trans h22
    have w0 : u.getMem 0x1040#64 = a.extractLsb' 0 64 := (m1 _).trans (by simpa [ADDR_HOUT] using hA 0 (by decide))
    have w1 : u.getMem 0x1048#64 = a.extractLsb' 64 64 := (m1 _).trans (by simpa [ADDR_HOUT] using hA 1 (by decide))
    have w2 : u.getMem 0x1050#64 = a.extractLsb' 128 64 := (m1 _).trans (by simpa [ADDR_HOUT] using hA 2 (by decide))
    have w3 : u.getMem 0x1058#64 = a.extractLsb' 192 64 := (m1 _).trans (by simpa [ADDR_HOUT] using hA 3 (by decide))
    have hhdr : ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) ||| 2304#64 =
        packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0 := by
      rw [← hdr_rep l lf (by omega) (by omega)]
      have hl_eq : BitVec.ofNat 64 l <<< 12 ||| 2304#64 = (BitVec.ofNat 64 l <<< 4 ||| 9#64) <<< 8 := by
        interval_cases l <;> decide
      rw [BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 lf <<< 16) 2304#64, ← BitVec.or_assoc, hl_eq]
    -- d3_head (7 steps): write hdr & tree to 0x1000, 0x1008; init x5=0x1000, x7=0x1020
    have s3h := dstp d3_head (by decide) u p1 (by
      simp only [Result.obligs, d3_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u3]; decide)
    have c3h : d3_head.res.steps = 7 ∧ d3_head.res.cycles = 7 := ⟨rfl, rfl⟩
    rw [c3h.1, c3h.2] at s3h
    have r3h : RegsPreserved [.x5, .x6, .x7] u (d3_head.res.toState u) := SymState.regsPreserved rfl u _
    have m3h : MemEqOutside [(0x1000, 0x1010)] u (d3_head.res.toState u) := by
      apply SymState.memEqOutside u _
      intro kv hkv x hx
      have h0x := hx (0x1000, 0x1010) (by simp)
      simp only [d3_head.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, BinOp.eval, u3] at this; omega)
    set q0 := d3_head.res.toState u with hq0
    have q0_pc : q0.pc = dpc 9 := rfl
    have q0_5 : q0.getReg .x5 = 0x1000#64 := by simp [hq0, Result.toState, SymState.toState_getReg, d3_head.res, RegFile.get, E.eval, BinOp.eval, u3]
    have q0_7 : q0.getReg .x7 = 0x1020#64 := by simp [hq0, Result.toState, SymState.toState_getReg, d3_head.res, RegFile.get, E.eval, BinOp.eval, u3]
    have q0_m0 : q0.getMem 0x1000#64 = packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0 := by
      rw [← hhdr]
      simp only [hq0, Result.toState, SymState.toState_getMem, d3_head.res, memEval, Addr.eval, E.eval, BinOp.eval, u3, u22]
      simp (config := { decide := true }) only [↓reduceIte]
    have q0_m8 : q0.getMem 0x1008#64 = BitVec.ofNat 64 tree := by
      simp only [hq0, Result.toState, SymState.toState_getMem, d3_head.res, memEval, Addr.eval, E.eval, BinOp.eval, u3, u18]
      simp (config := { decide := true }) only [↓reduceIte]
    -- Helper for 1 iteration of copy loop (4 steps): copies [x5+64] -> [x5+16], x5 += 8
    have iter_step : ∀ (st : MachineState) (k : Nat), k < 4 → st.pc = dpc 9 →
        st.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * k) → st.getReg .x7 = 0x1020#64 →
        ∃ st', Steps verifyImage st 4 4 st' ∧
          st'.pc = (if k < 3 then dpc 9 else dpc 13) ∧
          st'.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (k + 1)) ∧
          RegsPreserved [.x5, .x6] st st' ∧
          st'.getMem (BitVec.ofNat 64 (0x1010 + 8 * k)) = st.getMem (BitVec.ofNat 64 (0x1040 + 8 * k)) ∧
          MemEqOutside [(0x1010 + 8 * k, 0x1018 + 8 * k)] st st' := by
      intro st k hk hpc_k h5_k h7_k
      have hsi := dstp d3_iter (by decide) st hpc_k (by
        simp only [Result.obligs, d3_iter.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h5_k]
        interval_cases k <;> decide)
      have ci : d3_iter.res.steps = 4 ∧ d3_iter.res.cycles = 4 := ⟨rfl, rfl⟩
      rw [ci.1, ci.2] at hsi
      refine ⟨d3_iter.res.toState st, hsi, ?_, ?_, SymState.regsPreserved rfl st _, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_pc, d3_iter.res, E.eval, BinOp.eval, CmpOp.eval, h5_k, h7_k]
        interval_cases k <;> decide
      · simp only [Result.toState, SymState.toState_getReg, d3_iter.res, RegFile.get, E.eval, BinOp.eval, h5_k]
        interval_cases k <;> decide
      · simp only [Result.toState, SymState.toState_getMem, d3_iter.res, memEval, Addr.eval, E.eval, BinOp.eval, h5_k]
        interval_cases k <;> simp (config := { decide := true }) only [↓reduceIte] <;> rfl
      · apply SymState.memEqOutside st _
        intro kv hkv x hx
        have h0x := hx (0x1010 + 8 * k, 0x1018 + 8 * k) (by simp)
        simp only [d3_iter.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv
        intro heq; have := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, h5_k] at this
        interval_cases k <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this <;> omega
    obtain ⟨q1, si0, q1_pc, q1_5, q1_r, q1_m, q1_mo⟩ := iter_step q0 0 (by decide) q0_pc q0_5 q0_7
    obtain ⟨q2, si1, q2_pc, q2_5, q2_r, q2_m, q2_mo⟩ := iter_step q1 1 (by decide) (by simpa using q1_pc) q1_5 ((q1_r .x7 (by decide)).trans q0_7)
    obtain ⟨q3, si2, q3_pc, q3_5, q3_r, q3_m, q3_mo⟩ := iter_step q2 2 (by decide) (by simpa using q2_pc) q2_5 ((q2_r .x7 (by decide)).trans ((q1_r .x7 (by decide)).trans q0_7))
    obtain ⟨q4, si3, q4_pc, _, q4_r, q4_m, q4_mo⟩ := iter_step q3 3 (by decide) (by simpa using q3_pc) q3_5 ((q3_r .x7 (by decide)).trans ((q2_r .x7 (by decide)).trans ((q1_r .x7 (by decide)).trans q0_7)))
    have q4_pc' : q4.pc = dpc 13 := by simpa using q4_pc
    have s3j := dstp d3_jal (by decide) q4 q4_pc' (by simp [Result.obligs, d3_jal.res, Oblig.all])
    have c3j : d3_jal.res.steps = 1 ∧ d3_jal.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [c3j.1, c3j.2] at s3j
    have r3j : RegsPreserved [.x1] q4 (d3_jal.res.toState q4) := SymState.regsPreserved rfl q4 _
    have m3j : ∀ x, (d3_jal.res.toState q4).getMem x = q4.getMem x := SymState.memEq_of_nil rfl q4 _
    set v := d3_jal.res.toState q4 with hv_eq
    have s3 : Steps verifyImage u 24 24 v := (((((s3h.trans si0).trans si1).trans si2).trans si3).trans s3j)
    have r3_sub : RegsPreserved [.x1, .x5, .x6, .x7] u v := fun r hr => by
      have h1 : r ∉ ([.x1] : List Reg) := fun h => hr (by simp at h; simp [h])
      have h56 : r ∉ ([.x5, .x6] : List Reg) := fun h => hr (by simp at h; rcases h with rfl | rfl <;> simp)
      have h567 : r ∉ ([.x5, .x6, .x7] : List Reg) := fun h => hr (by simp at h; rcases h with rfl | rfl | rfl <;> simp)
      rw [r3j r h1, q4_r r h56, q3_r r h56, q2_r r h56, q1_r r h56, r3h r h567]
    have m3 : MemEqOutside hashBufRange u v := fun x hx => by
      have h0x := hx (0x1000, 0x1060) (by simp [hashBufRange])
      rw [m3j, q4_mo x (fun r hr => by simp at hr; subst hr; omega),
          q3_mo x (fun r hr => by simp at hr; subst hr; omega),
          q2_mo x (fun r hr => by simp at hr; subst hr; omega),
          q1_mo x (fun r hr => by simp at hr; subst hr; omega),
          m3h x (fun r hr => by simp at hr; subst hr; omega)]
    have p3 : v.pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 10) := rfl
    have x1_3 : v.getReg .x1 = dpc 14 := rfl
    have x28_3 : v.getReg .x28 = 1#64 := (r3_sub .x28 (by decide)).trans x28_1
    let ws : Nat → Word := fun w =>
      if w = 0 then packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0
      else if w = 1 then BitVec.ofNat 64 tree
      else if w = 2 then a.extractLsb' 0 64
      else if w = 3 then a.extractLsb' 64 64
      else if w = 4 then a.extractLsb' 128 64
      else if w = 5 then a.extractLsb' 192 64
      else 0
    have hws6 : ∀ j < 6, v.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = ws j := by
      intro j hj
      interval_cases j
      · change v.getMem 0x1000#64 = _
        rw [m3j, q4_mo _ (by decide), q3_mo _ (by decide), q2_mo _ (by decide), q1_mo _ (by decide), q0_m0]; rfl
      · change v.getMem 0x1008#64 = _
        rw [m3j, q4_mo _ (by decide), q3_mo _ (by decide), q2_mo _ (by decide), q1_mo _ (by decide), q0_m8]; rfl
      · change v.getMem 0x1010#64 = _
        rw [m3j, q4_mo _ (by decide), q3_mo _ (by decide), q2_mo _ (by decide), q1_m, m3h _ (by decide), w0]; rfl
      · change v.getMem 0x1018#64 = _
        rw [m3j, q4_mo _ (by decide), q3_mo _ (by decide), q2_m, q1_mo _ (by decide), m3h _ (by decide), w1]; rfl
      · change v.getMem 0x1020#64 = _
        rw [m3j, q4_mo _ (by decide), q3_m, q2_mo _ (by decide), q1_mo _ (by decide), m3h _ (by decide), w2]; rfl
      · change v.getMem 0x1028#64 = _
        rw [m3j, q4_m, q3_mo _ (by decide), q2_mo _ (by decide), q1_mo _ (by decide), m3h _ (by decide), w3]; rfl
    have hh := ShrincsGolfCandidate.S2769.Machine.hash64ZeroGo_specV codeAt_VF_hash_merge_m v p3
      ((r3_sub .x3 (by decide)).trans u3) ws hws6 rfl rfl
    have hq_eq : mkQuery 1 le_rfl ws = wireLeaf2 l tree lf a := rfl
    rw [hq_eq] at hh
    rw [show leafFinM l tree lf a = hQuery (wireLeaf2 l tree lf a) >>= fun a2 => pure (leafNodeOf l a2) by simp [leafFinM, hd]]
    refine (simPre (s1.trans s3) (SimRun.bind_flat hh (m₂ := 20) (Q := fun t nd c => t.pc = pcv 126 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      InLeaf l nd ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 30 1) (fun w a2 c hw _ => ?_)) (Q := fun t nd c => t.pc = pcv 126 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      InLeaf l nd ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c (20 + 36 * dblN l) (dblN l)) ?_).conseq (by decide) (fun _ _ _ h _ => h)
    · obtain ⟨wpc, w0', w8', w16', w24', wr, wm, rfl⟩ := hw
      have wpc' : w.pc = dpc 14 := wpc.trans (by rw [x1_3]; decide)
      have w28 : w.getReg .x28 = 1#64 := (wr .x28 (by decide)).trans x28_3
      have s4 := dstp d_hm (by decide) w wpc' (by simp [Result.obligs, d_hm.res, Oblig.all])
      have c4 : d_hm.res.steps = 1 ∧ d_hm.res.cycles = 1 := ⟨rfl, rfl⟩
      rw [c4.1, c4.2] at s4
      have r4 : RegsPreserved [.x1] w (d_hm.res.toState w) := SymState.regsPreserved rfl w _
      have m4 : ∀ x, (d_hm.res.toState w).getMem x = w.getMem x := SymState.memEq_of_nil rfl w _
      obtain ⟨y, s5, yp, y10, y11, y12, yr, ym⟩ := ShrincsGolfCandidate.S2769.Machine.houtNodeM_spec codeAt_VF_hout_nodem
        (d_hm.res.toState w) rfl ((r4 .x3 (by decide)).trans ((wr .x3 (by decide)).trans ((r3_sub .x3 (by decide)).trans u3)))
        a2 ((m4 _).trans w0') ((m4 _).trans w8') ((m4 _).trans w16')
      have ypc : y.pc = dpc 15 := yp.trans (by simp [d_hm.res, Result.toState, SymState.toState_getReg, RegFile.get, E.eval]; decide)
      have y28 : y.getReg .x28 = 1#64 := (yr .x28 (by decide)).trans ((r4 .x28 (by decide)).trans w28)
      have s6a := dstp d_end0 (by decide) y ypc (by simp [Result.obligs, d_end0.res, Oblig.all])
      have c6a : d_end0.res.steps = 1 ∧ d_end0.res.cycles = 1 := ⟨rfl, rfl⟩
      rw [c6a.1, c6a.2] at s6a
      have p6a : (d_end0.res.toState y).pc = dpc 16 := by
        simp only [Result.toState, SymState.toState_pc, d_end0.res, E.eval, CmpOp.eval, y28]; decide
      have r6a : RegsPreserved [] y (d_end0.res.toState y) := SymState.regsPreserved rfl y _
      have m6a : ∀ x, (d_end0.res.toState y).getMem x = y.getMem x := SymState.memEq_of_nil rfl y _
      have s6b := dstp d_mask (by decide) (d_end0.res.toState y) p6a (by simp [Result.obligs, d_mask.res, Oblig.all])
      have c6b : d_mask.res.steps = 5 ∧ d_mask.res.cycles = 5 := ⟨rfl, rfl⟩
      rw [c6b.1, c6b.2] at s6b
      have p6 : (d_mask.res.toState (d_end0.res.toState y)).pc = pcv 126 := rfl
      have r6b : RegsPreserved [.x6, .x11] (d_end0.res.toState y) (d_mask.res.toState (d_end0.res.toState y)) := SymState.regsPreserved rfl _ _
      have m6b : ∀ x, (d_mask.res.toState (d_end0.res.toState y)).getMem x = (d_end0.res.toState y).getMem x := SymState.memEq_of_nil rfl _ _
      obtain ⟨k0, k1, k2⟩ := leaf_words hd a2
      have n10 : (d_mask.res.toState (d_end0.res.toState y)).getReg .x10 = nodeLo0 (leafNodeOf l a2) :=
        ((r6b .x10 (by decide)).trans ((r6a .x10 (by decide)).trans y10)).trans k0.symm
      have n11 : (d_mask.res.toState (d_end0.res.toState y)).getReg .x11 = nodeLo1 (leafNodeOf l a2) := by
        have hy11 : E.eval y d_end0.res.st.regs.r11 = nodeLo1 (merkleNodeOf a2) := (r6a .x11 (by decide)).trans y11
        rw [k1]
        simp only [Result.toState, SymState.toState_getReg, d_mask.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval]
        rw [hy11]; rfl
      have n12 : (d_mask.res.toState (d_end0.res.toState y)).getReg .x12 = BitVec.ofNat 64 (nodeHiBit (leafNodeOf l a2)) :=
        ((r6b .x12 (by decide)).trans ((r6a .x12 (by decide)).trans y12)).trans (congrArg (BitVec.ofNat 64) k2.symm)
      refine simPure _ (((s4.trans s5).trans s6a).trans s6b) ⟨p6, ⟨n10, n11, n12⟩, inLeaf_leafNodeOf l a2, ?_, ?_, ?_⟩
      · exact (((((r1.trans r3_sub hid (by decide)).trans wr hid (by decide)).trans r4 hid (by decide)).trans yr hid (by decide)).trans r6a hid (by decide)).trans r6b hid (by decide)
      · intro x hx
        rw [m6b, m6a, ym, m4, wm x (fun r hr => hx r (by simp [hashBufRange] at hr; simp [hr])),
            m3 x (fun r hr => hx r (by simp [hashBufRange] at hr; simp [hr])), m1]
      · exact costMono (costAdd (K := 7) (B := 1) ⟨by simp; omega, le_rfl⟩ (costSteps _ _)) (by decide) (by decide)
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



section
-- (merged from ShrincsGolfCandidate/Match/Machine/TreeLeafDbl.lean)
/-! # `ht_leaf`: the tail stub of the doubled leaves (keygen and sign)

`ht_leaf` + 0x180 calls the stub `dbl` (appended at the end of the code). It tests bit `l` of `dblMask` (the immediate of its first word,
a function of `DBL`): on a single layer it goes on into `hout_nodem`; on a doubled one it hashes the leaf address and the first answer
once more (`wireLeaf2`) and keeps 119 low bits (`leafNodeOf`), as the verifier's stub does. The proofs branch on `DBL l` only. -/

end
