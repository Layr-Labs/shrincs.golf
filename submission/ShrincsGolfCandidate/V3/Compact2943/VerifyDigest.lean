import ShrincsGolfCandidate.V3.Compact2943.VerifyBlocks

namespace ShrincsGolfCandidate.V3.Compact2943.VerifyDigest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon BgsCode Requests
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem low (w : Word) (k : Nat) (hk : k ≤ 64) :
    ((w <<< k) >>> k).toNat = w.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  simp

private theorem idx (w : Word) :
    ((w >>> 32) &&& 511).toNat = (w.toNat / 2^32) % 512 := by
  change ((w >>> (32:Nat)) &&& BitVec.ofNat 64 (2^9-1)).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ((w.toNat / 2^32) &&& (2^9-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

private def wordBool (a : Bool) : Word := if a then 1 else 0

private theorem and4 (a b c d : Bool) :
    (if !((wordBool a &&& wordBool b &&& wordBool c &&& wordBool d) == 0)
      then (0x1db4 : Word) else 0x1dac) =
      (if a && b && c && d then 0x1db4 else 0x1dac) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem accept (s : MachineState) (digest : BitVec 256)
    (w0 : s.getMem 0x2220 = digest.extractLsb' 0 64)
    (w2 : s.getMem 0x2230 = digest.extractLsb' 128 64)
    (w3 : s.getMem 0x2238 = digest.extractLsb' 192 64) :
    (VerifyBlocks.answer.res.toState s).pc =
      if hmsgAccept digest then 0x1db4 else 0x1dac := by
  let a := BitVec.ult (((s.getMem 0x2220 <<< 32) >>> 32) : Word) (BitVec.ofNat 64 BGS_DELTA)
  let b := BitVec.ult (((s.getMem 0x2220 >>> 32) &&& 511) : Word) 384
  let c := BitVec.ult (((s.getMem 0x2230 <<< 12) >>> 12) : Word) (BitVec.ofNat 64 BGS_N6_4)
  let d := BitVec.ult (((s.getMem 0x2238 <<< 13) >>> 13) : Word) (BitVec.ofNat 64 BGS_N6_3_N5)
  trans (if a && b && c && d then 0x1db4 else 0x1dac)
  · exact and4 a b c d
  · dsimp only [a,b,c,d,hmsgAccept]
    simp only [BitVec.ult_eq_decide,low _ 32 (by decide),low _ 12 (by decide),low _ 13 (by decide),
      idx,w0,w2,w3]
    rfl

private theorem hmsgHeader (x : Nat) (hx : x<2^25) :
    ((BitVec.ofNat 64 x) <<< (8:Nat)) ||| 3 = w0HMsg x := by
  rw [BitVec.or_comm]
  change BitVec.ofNat 64 3 ||| (BitVec.ofNat 64 x <<< (8:Nat)) = _
  rw [word_or_shift 3 x 8 (by decide) (by omega)]
  simp only [w0HMsg,Nat.mod_eq_of_lt hx,Nat.mul_comm x]

structure Fixed (s : MachineState) (m : Message) (r : Node) (base : Nat) (j : Nat) : Prop where
  baseR : s.getReg .x24 = BitVec.ofNat 64 base
  idxR : s.getReg .x25 = BitVec.ofNat 64 j
  buf : s.getReg .x26 = 0x2000
  stop : s.getReg .x31 = 7
  cmp0 : s.getReg .x28 = BitVec.ofNat 64 BGS_DELTA
  cmp2 : s.getReg .x29 = BitVec.ofNat 64 BGS_N6_4
  cmp3 : s.getReg .x30 = BitVec.ofNat 64 BGS_N6_3_N5
  z : s.getMem 0x2008 = 0
  rlo : s.getMem 0x2010 = r.1
  rhi : s.getMem 0x2018 = r.2
  m0 : s.getMem 0x2020 = m.extractLsb' 0 64
  m1 : s.getMem 0x2028 = m.extractLsb' 64 64
  m2 : s.getMem 0x2030 = m.extractLsb' 128 64
  m3 : s.getMem 0x2038 = m.extractLsb' 192 64

theorem msg_packet (s : MachineState) (m : Message) (r : Node) (base j : Nat) (st : Fixed s m r base j)
    (bound : base+j<2^25) : hashInput (VerifyBlocks.msgQuery.res.toState s) = reqHMsg (base+j) r m := by
  rw [hashInput_block1 _ rfl rfl]
  refine qBlock1_congr ?_ st.z st.rlo st.rhi st.m0 st.m1 st.m2 st.m3
  change (((s.getReg .x24 + s.getReg .x25) <<< (8:Nat)) ||| 3) = _
  rw [st.baseR,st.idxR,ofNat64_add,hmsgHeader _ bound]

end ShrincsGolfCandidate.V3.Compact2943.VerifyDigest
