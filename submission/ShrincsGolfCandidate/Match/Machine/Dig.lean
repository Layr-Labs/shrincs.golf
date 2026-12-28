-- Modified 2026-12-25: Wave 3B-2b paired 2,753-byte verifier Dig (4-word digestCalls, 27-word topWords, direct fail-jump checkHmsg_vf).
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.CodeWDigB
import ShrincsGolfCandidate.Match.SkelCodec
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8192
abbrev DigMem := Mid.DigMem
theorem codeAt_decodeHmsgFields :
    CodeAt verifyImage VF_PC_decode_hmsg_fields CodeW.Dig.M.CODE_decode_hmsg_fields_vf := by
  have eq : (routineWords.drop 121).take 73 = CodeW.Dig.M.CODE_decode_hmsg_fields_vf := by decide +kernel
  rw [← eq]
  simpa only [show VF_PC_routines + BitVec.ofNat 64 (4 * 121) = VF_PC_decode_hmsg_fields from by decide] using
    CodeAt.sub codeAt_routines 121 73 (by rw [routineWords_length]; decide)
theorem item_read {a : BitVec 256} {g : PairedVerify.Item} {c : Nat}
    (h : PairedVerify.read a = some (g,c)) :
    ∃ ha : CodeW.Paired.allowed a, Mid.item a ha = g := by
  unfold PairedVerify.read CodeW.Paired.decode at h
  split at h
  next ha =>
    exact ⟨ha,congrArg (fun q : PairedVerify.Item × Nat => q.1) (Option.some.inj h)⟩
  next => contradiction
theorem decodeHmsgFields_spec (s : MachineState) (hpc : s.pc = VF_PC_decode_hmsg_fields)
    (h5 : s.getReg .x5 = 0x1040#64)
    (ans : BitVec 256) (gd : PairedVerify.Item) (carry : Nat) (hout : HoutAt s ans)
    (hgd : PairedVerify.read ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 342 ∧ cyc ≤ 354 ∧ Steps verifyImage s k cyc t ∧
      Ret s t leafClob digestRange ∧ DigMem t gd := by
  obtain ⟨ha,rfl⟩ := item_read hgd
  exact CodeW.Dig.M.PairedPick.decodeHmsgFields_vf_run codeAt_decodeHmsgFields
    codeAt_ranks s hpc h5 ans ha hout rank_jump ha2 ha3
theorem carry_lt {a : BitVec 256} {gd : PairedVerify.Item} {carry : Nat}
    (h : PairedVerify.read a = some (gd, carry)) : carry < PairedVerify.T :=
  PairedVerify.read_bound h
theorem checkHmsg_spec (s : MachineState) (hpc : s.pc = VF_PC_check_hmsg)
    (h12 : s.getReg .x12 = 0x1040#64)
    (ans : BitVec 256) (hro : Mid.Gate.ConstAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 37 ∧ cyc ≤ 52 ∧ Steps verifyImage s k cyc t ∧
      match PairedVerify.read ans with
      | none => t.pc = VF_PC_vf_fail ∧ RegsPreserved leafClob s t ∧ ∀ m, t.getMem m = s.getMem m
      | some (gd, carry) => Ret s t leafClob [] ∧ t.getReg .x5 = 0x1040#64 ∧
          t.getReg .x11 = BitVec.ofNat 64 carry ∧
          t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨t, k, cyc, hk, hc, st, post⟩ :=
    Mid.Gate.checkHmsg_vf_run codeAt_checkHmsg s hpc h12 ans hro hout
  refine ⟨t, k, cyc, hk, hc, st, ?_⟩
  unfold PairedVerify.read
  rcases hd : CodeW.Paired.decode ans with _ | ⟨p,g,c⟩ <;> rw [hd] at post <;> exact post
abbrev entryPC (i : Nat) := VF_PC_vf_start + BitVec.ofNat 64 (4*i)
private def digestCalls : List (BitVec 32) :=
  [0x1ac000ef#32, 0x00058413#32, 0x23c000ef#32, 0x1f80106f#32]
private theorem codeAt_digestCalls : CodeAt verifyImage (entryPC 19) digestCalls := by
  have eq : (entryWords.drop 19).take 4 = digestCalls := by decide +kernel
  rw [← eq]
  exact CodeAt.sub codeAt_entryWords 19 4 (by decide)
shrincs_block callGate := symRun {} (digestCalls.take 1) (entryPC 19) 1
shrincs_block callFields := symRun {} ((digestCalls.drop 1).take 2) (entryPC 20) 2
shrincs_block jumpTop := symRun {} (digestCalls.drop 3) (entryPC 22) 1
theorem digest_spec (s : MachineState) (a : BitVec 256) (hp : s.pc = entryPC 19)
    (h12 : s.getReg .x12 = 0x1040#64)
    (hro : Mid.Gate.ConstAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 389 ∧ cyc ≤ 417 ∧ Steps verifyImage s k cyc t ∧
      RegsPreserved allClob s t ∧ MemEqOutside digestRange s t ∧
      match PairedVerify.read a with
      | none => t.pc = VF_PC_vf_fail
      | some (gd, carry) => t.pc = VF_PC_top ∧ DigMem t gd ∧ carry < PairedVerify.T ∧
          t.getReg .x8 = BitVec.ofNat 64 carry := by
  have st := symRun_sound callGate (CodeAt.sub codeAt_digestCalls 0 1 (by decide)) s hp trivial
  have rs : RegsPreserved allClob s (callGate.res.toState s) := SymState.regsPreserved rfl s _
  obtain ⟨x, i, c, hi, hc, sx, gate⟩ :=
    checkHmsg_spec (callGate.res.toState s) rfl h12 a hro hout
  have pre : Steps verifyImage s (1+i) (1+c) x := st.trans sx
  rcases hd : PairedVerify.read a with _ | ⟨gd,carry⟩ <;> rw [hd] at gate
  · obtain ⟨px, rx, mx⟩ := gate
    exact ⟨_, _, _, by omega, by omega, pre, rs.trans rx (c := allClob) (fun _ h => h) (by decide), fun m _ => mx m, px⟩
  obtain ⟨⟨px, rx, mx⟩, hx5, hcarry, h3, h2⟩ := gate
  have pb : x.pc = entryPC 20 := px.trans (by change entryPC 20 &&& ~~~1#64 = _; decide)
  have rb : RegsPreserved allClob s x := rs.trans rx (c := allClob) (fun _ h => h) (by decide)
  have mb : ∀ m, x.getMem m = s.getMem m := fun m => mx m (by simp)
  let y := callFields.res.toState x
  have sy : Steps verifyImage x 2 2 y :=
    symRun_sound callFields (CodeAt.sub codeAt_digestCalls 1 2 (by decide)) _ pb trivial
  have ry : RegsPreserved allClob x y := SymState.regsPreserved rfl _ _
  have hy5 : y.getReg .x5 = 0x1040#64 := hx5
  have hy : HoutAt y a := fun j hj => (mb _).trans (hout j hj)
  obtain ⟨z, j, d, hj, hd', sz, ⟨pz, rz, mz⟩, dg⟩ := decodeHmsgFields_spec y rfl hy5 a gd carry hy hd h3 h2
  have pz' : z.pc = entryPC 22 := pz.trans (by change entryPC 22 &&& ~~~1#64 = _; decide)
  have sj : Steps verifyImage z 1 1 (jumpTop.res.toState z) :=
    symRun_sound jumpTop (CodeAt.sub codeAt_digestCalls 3 1 (by decide)) _ pz' trivial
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
shrincs_block topBad := symRun {} [0xf91fe06f#32] 0x20f8#64 1
shrincs_block topWrite := follow {} (topPC 13) (topCut 13 2) SymState.init [(mulPC,mulBody),(topPC 15,topCut 15 12)]
theorem top_check (s : MachineState) (r c : Nat) (hr : r < AUTH_TOP_HI * 2^80)
    (hc : c < PairedVerify.T) (hp : s.pc = VF_PC_top) (hro : RodataAt s)
    (hw : W2At s 0x1090#64 r) (h8 : s.getReg .x8 = BitVec.ofNat 64 c) :
    let u := r * PairedVerify.T + c
    ∃ t, Steps verifyImage s 18 27 t ∧ RegsPreserved leafClob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x5 = 0x1000#64 ∧ t.getReg .x6 = BitVec.ofNat 64 u ∧
      t.getReg .x7 = BitVec.ofNat 64 (u / 2^64) ∧
      t.pc = if u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX then topPC 13 else 0x20f8#64 := by
  intro u
  let t := topCheck.res.toState s
  have st := follow_run topCheck (top_code 0 6 (by decide)) ⟨mulAt,top_code 6 7 (by decide),trivial⟩ s hp (by
    simp only [Result.obligs, topCheck.res, Oblig.all])
  have hu : u < 2^128 := by unfold u; unfold AUTH_TOP_HI at hr; unfold PairedVerify.T at *; omega
  have mul := u128_mul_add_merkle (rem := r) (T := PairedVerify.T) (carry := c)
    (by decide) (hc.trans (by decide)) hu
  let a := s.getMem 0x1090#64
  let b := s.getMem 0x1098#64
  let f := BitVec.ofNat 64 PairedVerify.T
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
  have pc : t.pc = if (!(t.getReg .x7).ult (s.getMem 0xfff7b0#64)) then 0x20f8#64 else topPC 13 := rfl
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
    ∃ t, Steps verifyImage s 19 37 t ∧ t.pc = entryPC 23 ∧ RegsPreserved leafClob s t ∧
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
    (hr : r < AUTH_TOP_HI * 2^80) (hc : c < PairedVerify.T) (hp : s.pc = VF_PC_top)
    (hro : RodataAt s) (hk : PkInMem s pk)
    (hw : W2At s 0x1090#64 r) (h8 : s.getReg .x8 = BitVec.ofNat 64 c) :
    ∃ t k cyc, k ≤ 37 ∧ cyc ≤ 64 ∧ Steps verifyImage s k cyc t ∧
      RegsPreserved leafClob s t ∧ MemEqOutside [(0x3520,0x3538)] s t ∧
      match PairedVerify.authTopJoin r c with
      | none => t.pc = VF_PC_vf_fail
      | some u => t.pc = entryPC 23 ∧ TopSlot t pk u ∧ t.getReg .x5 = 0x1000#64 ∧ u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX := by
  obtain ⟨x, st, rx, mx, x5, lo, hi, pc⟩ := top_check s r c hr hc hp hro hw h8
  by_cases h : (r * PairedVerify.T + c) * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  · rw [if_pos h] at pc
    rw [show PairedVerify.authTopJoin r c = some (r * PairedVerify.T + c) from if_pos h]
    obtain ⟨t, sy, pt, rt, mt, slot, t5⟩ := top_write x pk _ pc x5
      ⟨(mx _).trans hk.1, (mx _).trans hk.2⟩ lo hi
    exact ⟨t, _, _, le_rfl, le_rfl, st.trans sy, rx.trans rt (fun _ h => h) (fun _ h => h),
      fun m hm => (mt m hm).trans (mx m), pt, slot, t5, h⟩
  · rw [if_neg h] at pc
    rw [show PairedVerify.authTopJoin r c = none from if_neg h]
    have sb := symRun_sound topBad codeAt_suffixReject x pc trivial
    have rb : RegsPreserved [] x (topBad.res.toState x) := SymState.regsPreserved rfl _ _
    exact ⟨_, 19, 28, by decide, by decide, st.trans sb, rx.trans rb (fun _ h => h) (by decide),
      fun m _ => mx m, rfl⟩
end ShrincsGolfCandidate.S2769.Machine.Survive
