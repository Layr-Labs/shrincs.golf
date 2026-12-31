-- Modified 2026-12-18 by Kasimir. Link the paired verifier entry, tables and rank calls.
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
import ShrincsGolfCandidate.Match.CodeWDigBud
import ShrincsGolfCandidate.Match.Machine.DigCw
import ShrincsGolfCandidate.Match.Machine.Rod
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.CodeW.Dig.M
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
set_option maxRecDepth 8000
def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0xc7030313#32, 0x0082b703#32, 0x01a75713#32, 0x00033383#32, 0x0a777463#32, 0x0102b783#32, 0x0097d793#32,
  0x00833383#32, 0x0877fc63#32, 0x0182b803#32, 0x00085813#32, 0x03833383#32, 0x08787463#32, 0x01033383#32, 0x02775e33#32, 0x02033383#32, 0x027e0e33#32,
  0x01833383#32, 0x02785eb3#32, 0x01de0e33#32, 0x02833383#32, 0x067e7263#32, 0x03033383#32, 0x027e75b3#32, 0x0002bf03#32, 0x009f5693#32, 0x1ff6f693#32,
  0x02700393#32, 0x02775e33#32, 0x08700393#32, 0x027e7e33#32, 0x004e1e13#32, 0x019f5e93#32, 0x00fefe93#32, 0x01de0e33#32, 0x61800e93#32, 0x00500393#32,
  0x00000613#32, 0x01de6863#32, 0x41de0e33#32, 0x00600393#32, 0x13800613#32, 0x027e5e33#32, 0x01c60633#32, 0x00100513#32, 0x00008067#32, 0x00000513#32,
  0x00008067#32]
def CODE_decode_hmsg_fields : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0a028f93#32, 0x0002b703#32, 0x0082b783#32, 0x01a7d313#32, 0x02700393#32, 0x02737e33#32, 0x007e1e13#32, 0x01275e93#32,
  0x07fefe93#32, 0x01de0e33#32, 0x00001eb7#32, 0x2c0e8e93#32, 0x00500393#32, 0x00000813#32, 0x01de6863#32, 0x41de0e33#32, 0x00600393#32, 0x3c000813#32,
  0x027e5e33#32, 0x01c80833#32, 0x1ff77393#32, 0x007fb423#32, 0x010fb823#32, 0x00dfbc23#32, 0x02cfb023#32, 0x00981e13#32, 0x01c3e3b3#32, 0x01369e13#32,
  0x01c3e3b3#32, 0x01c61e13#32, 0x01c3e3b3#32, 0x007fb023#32, 0x3c083393#32, 0x13863e13#32, 0x01c383b3#32, 0x00600e13#32, 0x407e03b3#32, 0x027fbc23#32,
  0x01d75e13#32, 0xfff00e93#32, 0x007e9eb3#32, 0xfffece93#32, 0x01de7e33#32, 0x03cfb823#32, 0x02375313#32, 0x02f79e93#32, 0x012ede93#32, 0x01d36333#32,
  0x7200106f#32, 0x003efe93#32, 0x02be9e93#32, 0x01d36333#32, 0x0182be83#32, 0x001efe93#32, 0x02de9e93#32, 0x01d36333#32, 0x3c028813#32, 0x07080893#32,
  0x01080f13#32, 0x00f37e93#32, 0x00435313#32, 0x01d83023#32, 0x09c83023#32, 0x004e1e13#32, 0x01de6e33#32, 0x1ffe7e13#32, 0x00880813#32, 0xffe860e3#32,
  0x00737e93#32, 0x00335313#32, 0x01d83023#32, 0x09c83023#32, 0x003e1e13#32, 0x01de6e33#32, 0x1ffe7e13#32, 0x00880813#32, 0xff1860e3#32, 0x00683023#32,
  0x09c83023#32, 0x6c00106f#32]
def finishCode : List (BitVec 32) := [
  0x0117de93#32, 0x1ffefe93#32, 0x4dd2b023#32, 0x0102be83#32, 0x1ffefe93#32, 0x4dd2b423#32, 0x8e9fe06f#32]
def ranksCode : List (BitVec 32) := [
  0x0ff00393#32, 0x01a7d313#32, 0x00001e37#32, 0x491e0e13#32, 0x03c35333#32, 0x02737333#32, 0x10683023#32,
  0x0a080813#32, 0x0102b303#32, 0x00935313#32, 0x03080f13#32, 0x06080f93#32, 0x02737e33#32, 0x02735333#32,
  0x01c83023#32, 0x00880813#32, 0xffe868e3#32, 0x0182b303#32, 0x030f0f13#32, 0xfff862e3#32, 0x00008067#32]
abbrev HMSG_BASE : Nat := 39 * 135 * 255
abbrev HMSG_MID : Nat := 255 ^ 6
abbrev HMSG_Q1 : Nat := 2 ^ 38 / HMSG_BASE
abbrev HMSG_Q2 : Nat := 2 ^ 55 / HMSG_MID
abbrev HMSG_Q3 : Nat := 2 ^ 64 / HMSG_MID
abbrev HMSG_T : Nat := ShrincsGolfCandidate.S2769.HMSG_T
abbrev HMSG_K : Nat := HMSG_Q1 * HMSG_Q3 / HMSG_T
def dgRaw (a : BitVec 256) : Nat := raw p60 a
def dgF1 (a : BitVec 256) : Nat := f1 p60 a
def dgF2 (a : BitVec 256) : Nat := f2 p60 a
def dgF3 (a : BitVec 256) : Nat := f3 p60 a
def dgGate (a : BitVec 256) : Nat := dgF1 a / HMSG_BASE * HMSG_Q3 + dgF3 a / HMSG_MID
def dgOK (a : BitVec 256) : Prop := dgF1 a < HMSG_Q1 * HMSG_BASE ∧ dgF2 a < HMSG_Q2 * HMSG_MID ∧ dgF3 a < HMSG_Q3 * HMSG_MID ∧ dgGate a < HMSG_K * HMSG_T
def dgV1 (a : BitVec 256) : Nat := dgRaw a / 2 ^ 18 % 2 ^ 7 + 2 ^ 7 * (dgF1 a % 39)
def dgV3 (a : BitVec 256) : Nat := dgRaw a / 2 ^ 25 % 2 ^ 4 + 2 ^ 4 * (dgF1 a / 39 % 135)
theorem nums : p60.BASE = HMSG_BASE ∧ p60.Q1 = HMSG_Q1 ∧ p60.Q2 = HMSG_Q2 ∧ p60.Q3 = HMSG_Q3 ∧ p60.K = HMSG_K ∧ p60.T = HMSG_T := by decide +kernel
theorem dgV1_lt (a : BitVec 256) : dgV1 a < 4992 := by unfold dgV1; omega
theorem dgV3_lt (a : BitVec 256) : dgV3 a < 2160 := by unfold dgV3; omega
def ConstAt (s : MachineState) : Prop := s.getMem 0xfffc70#64 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) ∧ s.getMem 0xfffc78#64 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) ∧
    s.getMem 0xfffc80#64 = BitVec.ofNat 64 HMSG_BASE ∧ s.getMem 0xfffc88#64 = BitVec.ofNat 64 HMSG_MID ∧ s.getMem 0xfffc90#64 = BitVec.ofNat 64 HMSG_Q3 ∧
    s.getMem 0xfffc98#64 = BitVec.ofNat 64 (HMSG_K * HMSG_T) ∧ s.getMem 0xfffca0#64 = BitVec.ofNat 64 HMSG_T ∧ s.getMem 0xfffca8#64 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID)
def dw (a : BitVec 256) (i : Nat) : Nat := (a.extractLsb' (64 * i) 64).toNat
theorem dw_lt (a : BitVec 256) (i : Nat) : dw a i < 2 ^ 64 := (a.extractLsb' (64 * i) 64).isLt
theorem hout_dw {s : MachineState} {a : BitVec 256} (h : HoutAt s a) (i : Nat) (hi : i < 4) : s.getMem (BitVec.ofNat 64 (0x1040 + 8 * i)) = BitVec.ofNat 64 (dw a i) := by
  rw [dw, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← h i hi, ← bv_ofNat_add]
theorem dg_fields (a : BitVec 256) : dgF1 a = dw a 1 / 2 ^ 26 ∧ dgF2 a = dw a 2 / 2 ^ 9 ∧ dgF3 a = dw a 3 / 2 ^ 0 ∧
    dgRaw a = dw a 0 + dw a 1 % 2 ^ 26 * 2 ^ 64 + dw a 2 % 2 ^ 9 * 2 ^ 90 := by
  have := a.isLt
  simp only [dgF1, dgF2, dgF3, dgRaw, raw, f1, f2, f3, Par.W1, Par.W2, Par.W3, p60, dw, Nat.reduceSub, Nat.reduceAdd, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  generalize a.toNat = x at *
  have k26 : ∀ y, y % 18446744073709551616 % 67108864 = y % 67108864 := fun y => by omega
  have k9 : ∀ y, y % 18446744073709551616 % 512 = y % 512 := fun y => by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reducePow,
    Nat.div_one, k26, k9, Nat.mod_one] <;> omega
theorem digestRanks (a : BitVec 256) :
    let k := fun (r : Fin 15) => ((choice p60 a).wd r).val
    k 0 = dw a 1 / 2^17 % 512 ∧ k 1 = dw a 2 % 512 ∧
    k 14 = dw a 1 / 2^26 / 5265 % 255 ∧
    (∀ i : Nat, ∀ h : i < 6, k ⟨2+i, by omega⟩ = dw a 2 / 2^9 / 255^i % 255) ∧
    (∀ i : Nat, ∀ h : i < 6, k ⟨8+i, by omega⟩ = dw a 3 / 255^i % 255) := by
  obtain ⟨f, g, h, raw⟩ := dg_fields a
  have lo := dw_lt a 0
  have mid := dw_lt a 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change dgRaw a / 2^29 / 2^52 % 512 = _
    omega
  · change dgRaw a / 2^29 / 2^61 % 512 = _
    omega
  · change dgF1 a / 5265 % 255 = _
    rw [f]
  · intro i hi
    change word p60 a (2+i) % roundN (2+i) = _
    rw [roundN, if_neg (by omega), word, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 2+i-2 = i by omega, show f2 p60 a = _ from g]
  · intro i hi
    change word p60 a (8+i) % roundN (8+i) = _
    rw [roundN, if_neg (by omega), word, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 8+i-8 = i by omega, show f3 p60 a = _ from h, pow_zero, Nat.div_one]
theorem digestLeafBits (a : BitVec 256) :
    dgRaw a / 2^35 % 2^46 = dw a 0 / 2^35 + dw a 1 % 2^17 * 2^29 := by
  have := (dg_fields a).2.2.2
  have := dw_lt a 0
  omega
theorem shr_nat {n : Nat} (k : Nat) (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := bv_shr_ofNat_eq n k h
theorem shl_nat {n : Nat} (k : Nat) (hk : k < 64) (h : n * 2 ^ k < 2 ^ 64) : BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := bv_shl_ofNat_eq n k hk h
theorem and_nat {n : Nat} (k : Nat) (hk : k < 64) (h : n < 2 ^ 64) : BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  rw [bv_and_mask_eq _ k hk, bv_ofNat_toNat_of_lt h]
theorem read_block {image : Image} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat} (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hobl : res.obligs s) :
    ∃ t, Steps image s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) s hpc hobl, fun _ => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩
private def ckA : List (BitVec 32) := CODE_check_hmsg.take 8
private def ckB : List (BitVec 32) := (CODE_check_hmsg.drop 8).take 4
private def ckC : List (BitVec 32) := (CODE_check_hmsg.drop 12).take 4
private def ckD : List (BitVec 32) := (CODE_check_hmsg.drop 16).take 9
private def ckE : List (BitVec 32) := (CODE_check_hmsg.drop 25).take 17
private def ckF : List (BitVec 32) := (CODE_check_hmsg.drop 42).take 3
private def ckG : List (BitVec 32) := (CODE_check_hmsg.drop 45).take 3
private def ckH : List (BitVec 32) := (CODE_check_hmsg.drop 49).take 1
shrincs_block ckSymA := symRun {} ckA 0x1000#64 30
shrincs_block ckSymB := symRun {} ckB 0x1000#64 30
shrincs_block ckSymC := symRun {} ckC 0x1000#64 30
shrincs_block ckSymD := symRun {} ckD 0x1000#64 30
shrincs_block ckSymE := symRun {} ckE 0x1000#64 30
shrincs_block ckSymF := symRun {} ckF 0x1000#64 30
shrincs_block ckSymG := symRun {} ckG 0x1000#64 30
shrincs_block ckSymH := symRun {} ckH 0x1000#64 30
end ShrincsGolfCandidate.CodeW.Dig.M
