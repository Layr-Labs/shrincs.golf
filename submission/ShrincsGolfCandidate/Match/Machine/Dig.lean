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
abbrev DigMem:=Mid.DigMem
theorem codeAt_decodeHmsgFields :
    CodeAt verifyImage VF_PC_decode_hmsg_fields CodeW.Dig.M.CODE_decode_hmsg_fields_vf:=by
  exact vfCut 48 71 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
theorem item_read {a:BitVec 256} {g:PairedVerify.Item} {c:Nat}
    (h:PairedVerify.read a = some (g,c)) :
    ∃ ha:CodeW.Paired.allowed a, Mid.item a ha = g:=by
  unfold PairedVerify.read CodeW.Paired.decode at h
  split at h
  next ha =>
    exact ⟨ha,congrArg (fun q:PairedVerify.Item × Nat => q.1) (Option.some.inj h)⟩
  next => contradiction
theorem decodeHmsgFields_spec (s:MachineState) (hpc:s.pc = VF_PC_decode_hmsg_fields + 12#64) (live:(s.getReg .x14=s.getMem 0x1040#64 ∧ s.getReg .x15=s.getMem 0x1048#64 ∧ s.getReg .x30=s.getMem 0x1048#64 >>> 26)) (x3:s.getReg .x3 = 0x1000#64)
    (h5:s.getReg .x5 = 0x1040#64)
    (ans:BitVec 256) (gd:PairedVerify.Item) (carry:Nat) (hout:HoutAt s ans)
    (hgd:PairedVerify.read ans = some (gd, carry))
    (ha2:s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val)
    (ha3:s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 342 ∧ cyc ≤ 354 ∧ Steps verifyImage s k cyc t ∧
      (t.pc=VF_PC_decode_hmsg_fields + 392#64 ∧ RegsPreserved leafClob s t ∧ MemEqOutside digestRange s t) ∧ DigMem t gd:=by
  obtain ⟨ha,rfl⟩:=item_read hgd
  exact CodeW.Dig.M.PairedPick.decodeHmsgFields_vf_run codeAt_decodeHmsgFields
    codeAt_ranks s hpc live x3 h5 ans ha hout rank_jump ha2 ha3
theorem carry_lt {a:BitVec 256} {gd:PairedVerify.Item} {carry:Nat}
    (h:PairedVerify.read a = some (gd, carry)):carry < PairedVerify.T :=
  PairedVerify.read_bound h
theorem checkHmsg_spec (s:MachineState) (hpc:s.pc = VF_PC_check_hmsg)
    (h12:s.getReg .x12 = 0x1040#64)
    (ans:BitVec 256) (hro:Mid.Gate.ConstAt s) (hout:HoutAt s ans) :
    ∃ t k cyc, k ≤ 37 ∧ cyc ≤ 52 ∧ Steps verifyImage s k cyc t ∧
      match PairedVerify.read ans with
      | none => t.pc = VF_PC_vf_fail ∧ RegsPreserved allClob s t ∧ ∀ m, t.getMem m = s.getMem m
      | some (gd, carry) => (t.pc=0x103c#64 + BitVec.ofNat 64 (4 * 36) ∧ RegsPreserved allClob s t ∧ ∀ m,t.getMem m=s.getMem m) ∧ (t.getReg .x14=s.getMem 0x1040#64 ∧ t.getReg .x15=s.getMem 0x1048#64 ∧ t.getReg .x30=s.getMem 0x1048#64 >>> 26) ∧ t.getReg .x5 = 0x1040#64 ∧
          t.getReg .x8 = BitVec.ofNat 64 carry ∧
          t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val:=by
  obtain ⟨t, k, cyc, hk, hc, st, post⟩ :=
    Mid.Gate.checkHmsg_vf_run codeAt_checkHmsg s hpc h12 ans hro hout
  refine ⟨t, k, cyc, hk, hc, st, ?_⟩
  unfold PairedVerify.read
  rcases hd:CodeW.Paired.decode ans with _ | ⟨p,g,c⟩ <;> rw [hd] at post <;> exact post
abbrev entryPC (i:Nat):=VF_PC_vf_start + BitVec.ofNat 64 (4*i)
theorem digest_spec (s:MachineState) (a:BitVec 256) (hp:s.pc = entryPC 15) (bs:VfBases s)
    (h12:s.getReg .x12 = 0x1040#64)
    (hro:Mid.Gate.ConstAt s) (hout:HoutAt s a) :
    ∃ t k cyc, k ≤ 389 ∧ cyc ≤ 417 ∧ Steps verifyImage s k cyc t ∧
      RegsPreserved allClob s t ∧ MemEqOutside digestRange s t ∧
      match PairedVerify.read a with
      | none => t.pc = VF_PC_vf_fail
      | some (gd, carry) => t.pc = VF_PC_top ∧ DigMem t gd ∧ carry < PairedVerify.T ∧
          t.getReg .x8 = BitVec.ofNat 64 carry:=by
  obtain ⟨x,i,c,hi,hc,sx,gate⟩:=checkHmsg_spec s hp h12 a hro hout
  rcases hd:PairedVerify.read a with _ | ⟨gd,carry⟩ <;> rw [hd] at gate
  · obtain ⟨px,rx,mx⟩:=gate
    exact ⟨_,_,_,by omega,by omega,sx,rx,fun m _ => mx m,px⟩
  obtain ⟨⟨px,rx,mx⟩,live,hx5,hcarry,h3,h2⟩:=gate
  obtain ⟨z,j,d,hj,hd',sz,⟨pz,rz,mz⟩,dg⟩:=decodeHmsgFields_spec x px ⟨live.1.trans (mx _).symm, live.2.1.trans (mx _).symm, (by rw [mx]; exact live.2.2)⟩ (bs.steps sx).1 hx5 a gd carry
    (fun j hj => (mx _).trans (hout j hj)) hd h3 h2
  exact ⟨_,_,_,by omega,by omega,sx.trans sz,rx.trans rz (fun _ h => h) (by decide),
    fun m h => (mz m h).trans (mx m),pz,dg,carry_lt hd,(rz _ (by decide)).trans hcarry⟩
structure TopSlot (s:MachineState) (pk:PublicKey) (u:Nat):Prop where
  base:W2At s 0x3520#64 (u * (PK_R * 2 ^ mBit 3 1))
  residue:s.getMem 0x3530#64 = BitVec.ofNat 64 (pkUnpackSum pk)
theorem RodataAt.topLimit {s:MachineState} (h:RodataAt s) :
    s.getMem 0xfff7b0#64 = BitVec.ofNat 64 topLimitHigh:=by
  have link:(RO_TOP_LIMIT, wordsLE [topLimitHigh, 0]) ∈ dataSections :=
    List.mem_of_getElem? (i:=16) rfl
  exact (h.section link 0 (by decide)).trans (by decide +kernel)
private def topCut (i n:Nat):=(topWords.drop i).take n
private abbrev topPC (i:Nat):=VF_PC_top + BitVec.ofNat 64 (4*i)
private theorem top_code (i n:Nat) (h:i+n ≤ 24) :
    CodeAt verifyImage (topPC i) (topCut i n):=CodeAt.sub codeAt_top i n h
shrincs_block topCheck:=follow {} (topPC 0) (topCut 0 5) SymState.init [(mulPC,mulBody),(topPC 5,topCut 5 6)]
shrincs_block topWrite:=follow {} (topPC 11) (topCut 11 2) SymState.init [(mulPC,mulBody),(topPC 13,topCut 13 11)]
theorem top_check (s:MachineState) (r c:Nat) (hr:r < AUTH_TOP_HI * 2^80)
    (hc:c < PairedVerify.T) (hp:s.pc = VF_PC_top) (bs:VfBases s) (_hro:VfRodataAt s)
    (hw:W2At s 0x1090#64 r) (h8:s.getReg .x8 = BitVec.ofNat 64 c) :
    let u:=r * PairedVerify.T + c
    ∃ t, Steps verifyImage s 16 25 t ∧ RegsPreserved leafClob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x6 = BitVec.ofNat 64 u ∧
      t.getReg .x7 = BitVec.ofNat 64 (u / 2^64) ∧
      t.pc = if u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX then topPC 11 else VF_PC_vf_fail:=by
  intro u
  let t:=topCheck.res.toState s
  have st:=follow_run topCheck (top_code 0 5 (by decide)) ⟨mulAt,top_code 5 6 (by decide),trivial⟩ s hp (by
    simp only [Result.obligs, topCheck.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, bs.1] <;> decide)
  have hu:u < 2^128:=by unfold u; unfold AUTH_TOP_HI at hr; unfold PairedVerify.T at *; omega
  have mul:=u128_mul_add_merkle (rem:=r) (T:=PairedVerify.T) (carry:=c)
    (by decide) (hc.trans (by decide)) hu
  let a:=s.getMem 0x1090#64
  let b:=s.getMem 0x1098#64
  let f:=BitVec.ofNat 64 PairedVerify.T
  have ea:a = BitVec.ofNat 64 (r % 2^64):=hw.1.trans (BitVec.eq_of_toNat_eq (by simp))
  have eb:b = BitVec.ofNat 64 (r / 2^64):=hw.2
  have lo:t.getReg .x6 = BitVec.ofNat 64 u:=by
    simp only [t,Result.toState_getReg,topCheck.res,RegFile.get,E.eval,BinOp.eval,bs.1]
    change a * f + s.getReg .x8 = _
    rw [ea, h8]
    exact mul.1.trans (BitVec.eq_of_toNat_eq (by simp [u]))
  have hi:t.getReg .x7 = BitVec.ofNat 64 (u / 2^64):=by
    simp only [t,Result.toState_getReg,topCheck.res,RegFile.get,E.eval,BinOp.eval,bs.1]
    change b * f + rv64_mulhu a f +
      (if (a * f + s.getReg .x8).ult (s.getReg .x8) then 1 else 0) = _
    rw [BitVec.add_comm (b*f), ea, eb, h8]
    exact mul.2.1
  refine ⟨t, st, SymState.regsPreserved rfl _ _, fun _ => rfl, bs.1, lo, hi, ?_⟩
  have pc:t.pc = if (!(t.getReg .x7).ult (BitVec.ofNat 64 topLimitHigh)) then VF_PC_vf_fail else topPC 11:=rfl
  have range:u / 2^64 < topLimitHigh ↔ u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX:=by
    rw [topSlot_range]; unfold topLimitHigh; omega
  rw [pc, hi, Dig.bv_ult_nat (by omega) (by decide)]
  simp only [range]
  by_cases hn:u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX <;> simp [hn]
private theorem pkResidue (s:MachineState) (pk:PublicKey) (hk:PkInMem s pk) :
    rv64_remu (rv64_remu (s.getMem 32#64) 5#64 + rv64_remu (s.getMem 40#64) 5#64) 5#64 =
      BitVec.ofNat 64 (pkUnpackSum pk):=by
  rw [← pkSumIn_eq hk]
  apply BitVec.eq_of_toNat_eq
  have rem (w:Word):(rv64_remu w 5#64).toNat = w.toNat % 5:=rv64_remu_toNat _ _ (by decide)
  rw [rem, BitVec.toNat_add, rem, rem, BitVec.toNat_ofNat, pkSumIn]
  omega
theorem top_write (s:MachineState) (pk:PublicKey) (u:Nat)
    (hp:s.pc = topPC 11) (h5:s.getReg .x3 = 0x1000#64) (hk:PkInMem s pk) (hl:s.getReg .x6 = BitVec.ofNat 64 u)
    (hh:s.getReg .x7 = BitVec.ofNat 64 (u / 2^64)) :
    ∃ t, Steps verifyImage s 18 36 t ∧ t.pc = VF_PC_path_slots ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x3520,0x3538)] s t ∧ TopSlot t pk u ∧ t.getReg .x18 = 0x3000#64:=by
  let t:=topWrite.res.toState s
  have st:=follow_run topWrite (top_code 11 2 (by decide)) ⟨mulAt,top_code 13 11 (by decide),trivial⟩ s hp (by
    simp only [Result.obligs, topWrite.res, Oblig.all])
  have prod:=mul_pair u (m:=PK_R * 2 ^ mBit 3 1) (by decide)
  refine ⟨t, st, rfl, SymState.regsPreserved rfl _ _, ?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h:=hm _ (List.mem_singleton_self _)
    simp only at h
    simp only [topWrite.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval] <;> lane_ne
  · change s.getReg .x6 * 2621440#64 = _
    rw [hl]; exact prod.1
  · change s.getReg .x7 * 2621440#64 + rv64_mulhu (s.getReg .x6) 2621440#64 = _
    rw [hl, hh]; exact prod.2
  · exact pkResidue s pk hk
  · rfl
theorem top_spec (s:MachineState) (pk:PublicKey) (r c:Nat)
    (hr:r < AUTH_TOP_HI * 2^80) (hc:c < PairedVerify.T) (hp:s.pc = VF_PC_top) (bs:VfBases s)
    (hro:VfRodataAt s) (hk:PkInMem s pk)
    (hw:W2At s 0x1090#64 r) (h8:s.getReg .x8 = BitVec.ofNat 64 c) :
    ∃ t k cyc, k ≤ 37 ∧ cyc ≤ 64 ∧ Steps verifyImage s k cyc t ∧
      RegsPreserved allClob s t ∧ MemEqOutside [(0x3520,0x3538)] s t ∧
      match PairedVerify.authTopJoin r c with
      | none => t.pc = VF_PC_vf_fail
      | some u => t.pc = VF_PC_path_slots ∧ TopSlot t pk u ∧ t.getReg .x18 = 0x3000#64 ∧ u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX:=by
  obtain ⟨x, st, rx, mx, x5, lo, hi, pc⟩:=top_check s r c hr hc hp bs hro hw h8
  by_cases h:(r * PairedVerify.T + c) * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  · rw [if_pos h] at pc
    rw [show PairedVerify.authTopJoin r c = some (r * PairedVerify.T + c) from if_pos h]
    obtain ⟨t, sy, pt, rt, mt, slot, t5⟩:=top_write x pk _ pc x5
      ⟨(mx _).trans hk.1, (mx _).trans hk.2⟩ lo hi
    exact ⟨t, _, _, by decide, by decide, st.trans sy, rx.trans rt (by decide) (fun _ h => h),
      fun m hm => (mt m hm).trans (mx m), pt, slot, t5, h⟩
  · rw [if_neg h] at pc
    rw [show PairedVerify.authTopJoin r c = none from if_neg h]
    exact ⟨x,16,25,by decide,by decide,st,rx.trans (fun _ _ => rfl) (by decide) (fun _ h => h),fun m _ => mx m,pc⟩
end ShrincsGolfCandidate.S2769.Machine.Survive
