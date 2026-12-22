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
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.CodeWDigB
import ShrincsGolfCandidate.Match.SkelCodec


namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8192

structure DigMem (s : MachineState) (gd : GoodDigest) : Prop where
  pos : s.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.nat
  leaf : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l)
  own0 : s.getMem ADDR_UINIT = BitVec.ofNat 64 (gd.owner 0)
  uLog : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog
  leaves : ∀ r < 15, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.ch.leaf r)
  owners : ∀ r < 15, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)
  words : ∀ r : Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (gd.ch.wd r).val

theorem digMem_of {s : MachineState} {gd : GoodDigest} (h : CodeW.Dig.M.DigestInMem s (goodEquiv60 gd)) : DigMem s gd where
  pos := h.pos
  leaf l hl := by
    rw [show ADDR_POS + BitVec.ofNat 64 (8 + 8 * l) = BitVec.ofNat 64 (0x10e8 + 8 * l) by
      rw [show ADDR_POS = BitVec.ofNat 64 0x10e0 from rfl, BitVec.ofNat_add_ofNat]; congr 1; omega]
    exact h.leaf l hl
  own0 := h.own0
  uLog := h.uLog
  leaves r hr := by
    rw [show ADDR_LEAVES + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1400 + 8 * r) by
      rw [show ADDR_LEAVES = BitVec.ofNat 64 0x1400 from rfl, BitVec.ofNat_add_ofNat]]
    exact h.leaves r hr
  owners r hr := by
    rw [show ADDR_OWNERS + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1480 + 8 * r) by
      rw [show ADDR_OWNERS = BitVec.ofNat 64 0x1480 from rfl, BitVec.ofNat_add_ofNat]]
    exact h.owners r hr
  words r := by
    rw [show ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val) = BitVec.ofNat 64 (0x1500 + 8 * r.val) by
      rw [show ADDR_BGS_RK = BitVec.ofNat 64 0x1500 from rfl, BitVec.ofNat_add_ofNat]]
    exact h.words r


theorem codeAt_decodeHmsgFields :
    CodeAt verifyImage VF_PC_decode_hmsg_fields CodeW.Dig.M.CODE_decode_hmsg_fields := by
  have eq : (routineWords.drop 134).take 79 = CodeW.Dig.M.CODE_decode_hmsg_fields := by decide +kernel
  rw [← eq]
  exact CodeAt.sub codeAt_routines 134 79 (by rw [routineWords_length]; decide)

theorem codeAt_finishDigest :
    CodeAt verifyImage (VF_PC_decode_hmsg_fields + 0x1398#64) CodeW.Dig.M.finishCode := by
  have eq : (helperWords.drop 42).take 7 = CodeW.Dig.M.finishCode := by decide +kernel
  rw [← eq]
  exact CodeAt.sub codeAt_helpers 42 7 (by rw [helperWords_length]; decide)

theorem codeAt_ranks :
    CodeAt verifyImage (VF_PC_decode_hmsg_fields + 0x13b4#64) CodeW.Dig.M.ranksCode := by
  have eq : (helperWords.drop 49).take 21 = CodeW.Dig.M.ranksCode := by decide +kernel
  rw [← eq]
  exact CodeAt.sub codeAt_helpers 49 21 (by rw [helperWords_length]; decide)

theorem decodeHmsgFields_spec (s : MachineState) (hpc : s.pc = VF_PC_decode_hmsg_fields)
    (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s ans)
    (hgd : decodeHMsg ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 269 ∧ cyc ≤ 353 ∧ Steps verifyImage s k cyc t ∧
      Ret s t leafClob digestRange ∧ DigMem t gd := by
  obtain ⟨t, k, cyc, hk, hc, st, ret, dig⟩ :=
    CodeW.Dig.M.decodeHmsgFields_run codeAt_decodeHmsgFields codeAt_finishDigest codeAt_ranks
      s hpc ans (goodEquiv60 gd) carry hout (decodeHMsg_some.1 hgd) ha2 ha3
  exact ⟨t, k, cyc, hk, hc, st, ret, digMem_of dig⟩

theorem carry_lt {a : BitVec 256} {gd : GoodDigest} {carry : Nat}
    (h : decodeHMsg a = some (gd, carry)) : carry < HMSG_T := by
  unfold decodeHMsg at h
  split at h
  · have := congrArg Prod.snd (Option.some.inj h)
    simp only at this
    rw [← this]; exact Nat.mod_lt _ (by decide)
  · cases h

abbrev entryPC (i : Nat) := VF_PC_vf_start + BitVec.ofNat 64 (4*i)

private def digestCalls : List (BitVec 32) :=
  [0x1e0000ef#32, 0x06050c63#32, 0x00058413#32, 0x294000ef#32, 0x2e00106f#32]
private theorem codeAt_digestCalls : CodeAt verifyImage (entryPC 21) digestCalls := by
  have eq : (entryWords.drop 21).take 5 = digestCalls := by decide +kernel
  rw [← eq]
  exact CodeAt.sub codeAt_entryWords 21 5 (by decide)

shrincs_block callGate := symRun {} (digestCalls.take 1) (entryPC 21) 1
shrincs_block gateResult := symRun {} ((digestCalls.drop 1).take 1) (entryPC 22) 1
shrincs_block callFields := symRun {} ((digestCalls.drop 2).take 2) (entryPC 23) 2
shrincs_block jumpTop := symRun {} (digestCalls.drop 4) (entryPC 25) 1

theorem digest_spec (s : MachineState) (a : BitVec 256) (hp : s.pc = entryPC 21)
    (hro : RodataAt s) (hout : HoutAt s a) (ha : s.getReg .x10 = 0x1000#64) :
    ∃ t k cyc, k ≤ 324 ∧ cyc ≤ 430 ∧ Steps verifyImage s k cyc t ∧
      RegsPreserved allClob s t ∧ MemEqOutside digestRange s t ∧
      match decodeHMsg a with
      | none => t.pc = VF_PC_vf_fail
      | some (gd, carry) => t.pc = VF_PC_top ∧ DigMem t gd ∧ carry < HMSG_T ∧
          t.getReg .x8 = BitVec.ofNat 64 carry := by
  have st := symRun_sound callGate (CodeAt.sub codeAt_digestCalls 0 1 (by decide)) s hp trivial
  have rs : RegsPreserved allClob s (callGate.res.toState s) := SymState.regsPreserved rfl s _
  obtain ⟨x, i, c, hi, hc, sx, ⟨px, rx, mx⟩, gate⟩ :=
    checkHmsg_spec (callGate.res.toState s) rfl a hro hout ha
  have pc : x.pc = entryPC 22 := px.trans (by change entryPC 22 &&& ~~~1#64 = _; decide)
  have sb := symRun_sound gateResult (CodeAt.sub codeAt_digestCalls 1 1 (by decide)) x pc trivial
  have pb : (gateResult.res.toState x).pc = if x.getReg .x10 == 0#64 then VF_PC_vf_fail else entryPC 23 := rfl
  have rb : RegsPreserved allClob s (gateResult.res.toState x) := by
    exact (rs.trans rx (c := allClob) (fun _ h => h) (by decide)).trans
      (show RegsPreserved [] x (gateResult.res.toState x) from SymState.regsPreserved rfl x _) (fun _ h => h) (by decide)
  have mb : ∀ m, (gateResult.res.toState x).getMem m = s.getMem m := fun m => mx m (by simp)
  have pre : Steps verifyImage s (1+i+1) (1+c+1) (gateResult.res.toState x) := (st.trans sx).trans sb
  rcases hd : decodeHMsg a with _ | ⟨gd,carry⟩ <;> rw [hd] at gate
  · rw [show x.getReg .x10 = 0#64 from gate, if_pos (by decide)] at pb
    exact ⟨_, _, _, by omega, by omega, pre, rb, fun m _ => mb m, pb⟩
  obtain ⟨ok, hcarry, h3, h2⟩ := gate
  rw [ok, if_neg (by decide)] at pb
  let y := callFields.res.toState (gateResult.res.toState x)
  have sy : Steps verifyImage (gateResult.res.toState x) 2 2 y :=
    symRun_sound callFields (CodeAt.sub codeAt_digestCalls 2 2 (by decide)) _ pb trivial
  have ry : RegsPreserved allClob (gateResult.res.toState x) y := SymState.regsPreserved rfl _ _
  have hy : HoutAt y a := fun j hj => (mb _).trans (hout j hj)
  obtain ⟨z, j, d, hj, hd', sz, ⟨pz, rz, mz⟩, dg⟩ := decodeHmsgFields_spec y rfl a gd carry hy hd h3 h2
  have pz' : z.pc = entryPC 25 := pz.trans (by change entryPC 25 &&& ~~~1#64 = _; decide)
  have sj : Steps verifyImage z 1 1 (jumpTop.res.toState z) :=
    symRun_sound jumpTop (CodeAt.sub codeAt_digestCalls 4 1 (by decide)) _ pz' trivial
  have rj : RegsPreserved [] z (jumpTop.res.toState z) := SymState.regsPreserved rfl _ _
  have rsy := rb.trans ry (c := allClob) (fun _ h => h) (fun _ h => h)
  refine ⟨_, _, _, ?_, ?_, ((pre.trans sy).trans sz).trans sj,
    (rsy.trans rz (c := allClob) (fun _ h => h) (by decide)).trans rj (fun _ h => h) (by decide),
    fun m h => (mz m h).trans (mb m), rfl, ?_, carry_lt hd, ?_⟩
  · omega
  · omega
  · exact ⟨dg.pos, dg.leaf, dg.own0, dg.uLog, dg.leaves, dg.owners, dg.words⟩
  · exact (rj _ (by decide)).trans ((rz _ (by decide)).trans hcarry)


structure TopSlot (s : MachineState) (pk : PublicKey) (u : Nat) : Prop where
  base : W2At s 0x3520#64 (u * (PK_R * 2 ^ mBit 3 1))
  residue : s.getMem 0x3530#64 = BitVec.ofNat 64 (pkUnpackSum pk)

theorem RodataAt.topLimit {s : MachineState} (h : RodataAt s) :
    s.getMem 0xfff7b0#64 = BitVec.ofNat 64 topLimitHigh := by
  have link : (RO_TOP_LIMIT, wordsLE [topLimitHigh, 0]) ∈ dataSections :=
    List.mem_of_getElem? (i := 16) rfl
  exact (h.section link 0 (by decide)).trans (by decide +kernel)

private def topCut (i n : Nat) := (topWords.drop i).take n
private abbrev topPC (i : Nat) := VF_PC_top + BitVec.ofNat 64 (4*i)
private theorem top_code (i n : Nat) (h : i+n ≤ 27) :
    CodeAt verifyImage (topPC i) (topCut i n) := CodeAt.sub codeAt_top i n h

shrincs_block topCheck := follow {} (topPC 0) (topCut 0 6) SymState.init [(mulPC,mulBody),(topPC 6,topCut 6 7)]
shrincs_block topBad := symRun {} [0xef1fe06f#32] 0x21e0#64 1
shrincs_block topWrite := follow {} (topPC 13) (topCut 13 2) SymState.init [(mulPC,mulBody),(topPC 15,topCut 15 12)]

theorem top_check (s : MachineState) (r c : Nat) (hr : r < AUTH_TOP_HI * 2^80)
    (hc : c < HMSG_T) (hp : s.pc = VF_PC_top) (hro : RodataAt s)
    (hw : W2At s 0x1090#64 r) (h8 : s.getReg .x8 = BitVec.ofNat 64 c) :
    let u := r * HMSG_T + c
    ∃ t, Steps verifyImage s 18 27 t ∧ RegsPreserved leafClob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x5 = 0x1000#64 ∧ t.getReg .x6 = BitVec.ofNat 64 u ∧
      t.getReg .x7 = BitVec.ofNat 64 (u / 2^64) ∧
      t.pc = if u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX then topPC 13 else 0x21e0#64 := by
  intro u
  let t := topCheck.res.toState s
  have st := follow_run topCheck (top_code 0 6 (by decide)) ⟨mulAt,top_code 6 7 (by decide),trivial⟩ s hp (by
    simp only [Result.obligs, topCheck.res, Oblig.all])
  have hu : u < 2^128 := by unfold u; unfold AUTH_TOP_HI at hr; unfold HMSG_T at *; omega
  have mul := u128_mul_add_merkle (rem := r) (T := HMSG_T) (carry := c)
    (by decide) (hc.trans (by decide)) hu
  let a := s.getMem 0x1090#64
  let b := s.getMem 0x1098#64
  let f := BitVec.ofNat 64 HMSG_T
  have ea : a = BitVec.ofNat 64 (r % 2^64) := hw.1.trans (BitVec.eq_of_toNat_eq (by simp))
  have eb : b = BitVec.ofNat 64 (r / 2^64) := hw.2
  have lo : t.getReg .x6 = BitVec.ofNat 64 u := by
    change a * f + s.getReg .x8 = _
    rw [ea, h8]
    exact mul.1.trans (BitVec.eq_of_toNat_eq (by simp [u]))
  have hi : t.getReg .x7 = BitVec.ofNat 64 (u / 2^64) := by
    change b * f + rv64_mulhu a f +
      (if (a * f + s.getReg .x8).ult (s.getReg .x8) then 1 else 0) = _
    rw [BitVec.add_comm (b*f), ea, eb, h8]
    exact mul.2.1
  refine ⟨t, st, SymState.regsPreserved rfl _ _, fun _ => rfl, rfl, lo, hi, ?_⟩
  have pc : t.pc = if (!(t.getReg .x7).ult (s.getMem 0xfff7b0#64)) then 0x21e0#64 else topPC 13 := rfl
  have range : u / 2^64 < topLimitHigh ↔ u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX := by
    rw [topSlot_range]; unfold topLimitHigh; omega
  rw [pc, hi, hro.topLimit, Dig.bv_ult_nat (by omega) (by decide)]
  simp only [range]
  by_cases hn : u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX <;> simp [hn]

private theorem pkResidue (s : MachineState) (pk : PublicKey) (hk : PkInMem s pk) :
    rv64_remu (rv64_remu (s.getMem 32#64) 5#64 + rv64_remu (s.getMem 40#64) 5#64) 5#64 =
      BitVec.ofNat 64 (pkUnpackSum pk) := by
  rw [← pkSumIn_eq hk]
  apply BitVec.eq_of_toNat_eq
  have rem (w : Word) : (rv64_remu w 5#64).toNat = w.toNat % 5 := rv64_remu_toNat _ _ (by decide)
  rw [rem, BitVec.toNat_add, rem, rem, BitVec.toNat_ofNat, pkSumIn]
  omega

theorem top_write (s : MachineState) (pk : PublicKey) (u : Nat)
    (hp : s.pc = topPC 13) (h5 : s.getReg .x5 = 0x1000#64) (hk : PkInMem s pk) (hl : s.getReg .x6 = BitVec.ofNat 64 u)
    (hh : s.getReg .x7 = BitVec.ofNat 64 (u / 2^64)) :
    ∃ t, Steps verifyImage s 19 37 t ∧ t.pc = entryPC 26 ∧ RegsPreserved leafClob s t ∧
      MemEqOutside [(0x3520,0x3538)] s t ∧ TopSlot t pk u ∧ t.getReg .x5 = 0x1000#64 := by
  let t := topWrite.res.toState s
  have st := follow_run topWrite (top_code 13 2 (by decide)) ⟨mulAt,top_code 15 12 (by decide),trivial⟩ s hp (by
    simp only [Result.obligs, topWrite.res, Oblig.all])
  have prod := mul_pair u (m := PK_R * 2 ^ mBit 3 1) (by decide)
  refine ⟨t, st, rfl, SymState.regsPreserved rfl _ _, ?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h := hm _ (List.mem_singleton_self _)
    simp only at h
    simp only [topWrite.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval] <;> lane_ne
  · change s.getReg .x6 * 2621440#64 = _
    rw [hl]; exact prod.1
  · change s.getReg .x7 * 2621440#64 + rv64_mulhu (s.getReg .x6) 2621440#64 = _
    rw [hl, hh]; exact prod.2
  · exact pkResidue s pk hk
  · exact (show s.getReg .x5 = 0x1000#64 from h5)

theorem top_spec (s : MachineState) (pk : PublicKey) (r c : Nat)
    (hr : r < AUTH_TOP_HI * 2^80) (hc : c < HMSG_T) (hp : s.pc = VF_PC_top)
    (hro : RodataAt s) (hk : PkInMem s pk)
    (hw : W2At s 0x1090#64 r) (h8 : s.getReg .x8 = BitVec.ofNat 64 c) :
    ∃ t k cyc, k ≤ 37 ∧ cyc ≤ 64 ∧ Steps verifyImage s k cyc t ∧
      RegsPreserved leafClob s t ∧ MemEqOutside [(0x3520,0x3538)] s t ∧
      match authTopJoin r c with
      | none => t.pc = VF_PC_vf_fail
      | some u => t.pc = entryPC 26 ∧ TopSlot t pk u ∧ t.getReg .x5 = 0x1000#64 ∧ u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX := by
  obtain ⟨x, st, rx, mx, x5, lo, hi, pc⟩ := top_check s r c hr hc hp hro hw h8
  by_cases h : (r * HMSG_T + c) * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  · rw [if_pos h] at pc
    rw [show authTopJoin r c = some (r * HMSG_T + c) from if_pos h]
    obtain ⟨t, sy, pt, rt, mt, slot, t5⟩ := top_write x pk _ pc x5
      ⟨(mx _).trans hk.1, (mx _).trans hk.2⟩ lo hi
    exact ⟨t, _, _, le_rfl, le_rfl, st.trans sy, rx.trans rt (fun _ h => h) (fun _ h => h),
      fun m hm => (mt m hm).trans (mx m), pt, slot, t5, h⟩
  · rw [if_neg h] at pc
    rw [show authTopJoin r c = none from if_neg h]
    have sb := symRun_sound topBad codeAt_suffixReject x pc trivial
    have rb : RegsPreserved [] x (topBad.res.toState x) := SymState.regsPreserved rfl _ _
    exact ⟨_, 19, 28, by decide, by decide, st.trans sb, rx.trans rb (fun _ h => h) (by decide),
      fun m _ => mx m, rfl⟩

end ShrincsGolfCandidate.S2769.Machine.Survive
