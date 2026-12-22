-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): `CODE_decode_hmsg_fields` holds the verifier tail unpacker's patch block in its never-executed words 51..57.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.CodeWDigBud
import ShrincsGolfCandidate.Match.Machine.DigCw
import ShrincsGolfCandidate.Match.Machine.Rod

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

/-- Yukon P6b: 47-word verifier copy of `CODE_check_hmsg` using `B + (v - 5B)/6 = (v + B)/6`
(the 51-word `CODE_check_hmsg` above is kept unchanged for the signer). -/
def CODE_check_hmsg_vf : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0xc7030313#32, 0x0082b703#32, 0x01a75713#32, 0x00033383#32, 0x08777c63#32, 0x0102b783#32, 0x0097d793#32,
  0x00833383#32, 0x0877f463#32, 0x0182b803#32, 0x03833383#32, 0x06787e63#32, 0x01033383#32, 0x02775e33#32, 0x02033383#32, 0x027e0e33#32, 0x01833383#32,
  0x02785eb3#32, 0x01de0e33#32, 0x02833383#32, 0x047e7c63#32, 0x03033383#32, 0x027e75b3#32, 0x0002bf03#32, 0x009f5693#32, 0x1ff6f693#32, 0x02700393#32,
  0x02775e33#32, 0x08700393#32, 0x027e7e33#32, 0x004e1e13#32, 0x019f5e93#32, 0x00fefe93#32, 0x01de0e33#32, 0x00500393#32, 0x618e3e93#32, 0x000e9663#32,
  0x138e0e13#32, 0x00600393#32, 0x027e5633#32, 0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00008067#32]
/-- Yukon P6b: 79-word `CODE_decode_hmsg_fields` using `B + (v - 5B)/6 = (v + B)/6`; the never-executed words 48..54 hold the placed Rodec patch block (`patchA`). -/
def CODE_decode_hmsg_fields : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0a028f93#32, 0x0002b703#32, 0x0082b783#32, 0x01a7d313#32, 0x02700393#32, 0x02737e33#32, 0x007e1e13#32, 0x01275e93#32,
  0x07fefe93#32, 0x01de0e33#32, 0x00001eb7#32, 0x2c0e8e93#32, 0x00500393#32, 0x01de6663#32, 0x3c0e0e13#32, 0x00600393#32, 0x027e5833#32, 0x1ff77393#32,
  0x007fb423#32, 0x010fb823#32, 0x00dfbc23#32, 0x02cfb023#32, 0x00981e13#32, 0x01c3e3b3#32, 0x01369e13#32, 0x01c3e3b3#32, 0x01c61e13#32, 0x01c3e3b3#32,
  0x007fb023#32, 0x3c083393#32, 0x13863e13#32, 0x01c383b3#32, 0x00600e13#32, 0x407e03b3#32, 0x027fbc23#32, 0x01d75e13#32, 0xfff00e93#32, 0x007e9eb3#32,
  0xfffece93#32, 0x01de7e33#32, 0x03cfb823#32, 0x02375313#32, 0x02f79e93#32, 0x012ede93#32, 0x01d36333#32, 0x3b40106f#32, 0x0085e283#32, 0x00c5e303#32,
  0xfe54b023#32, 0xfe64b823#32, 0x01058593#32, 0x34048513#32, 0x7900106f#32, 0x3c028813#32, 0x07080893#32, 0x01080f13#32, 0x00f37e93#32, 0x00435313#32,
  0x01d83023#32, 0x09c83023#32, 0x004e1e13#32, 0x01de6e33#32, 0x1ffe7e13#32, 0x00880813#32, 0xffe860e3#32, 0x00737e93#32, 0x00335313#32, 0x01d83023#32,
  0x09c83023#32, 0x003e1e13#32, 0x01de6e33#32, 0x1ffe7e13#32, 0x00880813#32, 0xff1860e3#32, 0x00683023#32, 0x09c83023#32, 0x3540106f#32]

def finishCode : List (BitVec 32) := [
  0x0117de93#32, 0x1ffefe93#32, 0x4dd2b023#32, 0x0102be83#32, 0x1ffefe93#32, 0x4dd2b423#32, 0xc55fe06f#32]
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
theorem gate_eq (a : BitVec 256) : gate p60 a = dgGate a := by rw [gate, nums.1, nums.2.2.2.1]; rfl
theorem ok_iff (a : BitVec 256) : ok p60 a ↔ dgOK a := by
  rw [ok, gate_eq, nums.1, nums.2.1, nums.2.2.1, nums.2.2.2.1, nums.2.2.2.2.1, nums.2.2.2.2.2]; exact Iff.rfl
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
private theorem ckIndA : allPcIndep ckA = true := rfl
private theorem ckIndB : allPcIndep ckB = true := rfl
private theorem ckIndC : allPcIndep ckC = true := rfl
private theorem ckIndD : allPcIndep ckD = true := rfl
private theorem ckIndE : allPcIndep ckE = true := rfl
private theorem ckIndF : allPcIndep ckF = true := rfl
private theorem ckIndG : allPcIndep ckG = true := rfl
private theorem ckIndH : allPcIndep ckH = true := rfl

theorem ck_fail {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 49)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) : ∃ u, Steps image t 2 2 u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 0#64 := by
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 49 1 rfl (by decide) ckSymH ckIndH rfl rfl t hpc
  replace r1 : RegsPreserved [.x10] t t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 50) := p1.trans (bv_reloc_off p _ _ _ (by simp [ckSymH.res, E.eval]))
  have r2 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (by decide)
  refine ⟨_, s1.trans (Steps.of_ret hc 50 rfl t1 p1), ⟨?_, fun r h => MachineState.getReg_setPC.trans (r2 r h), fun m _ => (m1 m).trans (hm m)⟩, ?_⟩
  · change t1.getReg .x1 &&& ~~~1#64 = _
    rw [r2 _ (by decide)]
  · exact MachineState.getReg_setPC.trans (v1 _)

theorem ck_good {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 25)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (a : BitVec 256) (G : Nat) (hG : G < 2 ^ 64) (hro : ConstAt s) (hout : HoutAt s a) (h5 : t.getReg .x5 = 0x1040#64) (h6 : t.getReg .x6 = 0xfffc70#64)
    (h14 : t.getReg .x14 = BitVec.ofNat 64 (dgF1 a)) (h28 : t.getReg .x28 = BitVec.ofNat 64 G) :
    ∃ u k cyc, k ≤ 24 ∧ cyc ≤ 36 ∧ Steps image t k cyc u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 1#64 ∧ u.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) ∧
      u.getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) ∧ u.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := (hm _).trans (hout_dw hout 0 (by decide))
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 25 17 rfl (by decide) ckSymE ckIndE rfl t hpc (by
    simp only [Result.obligs, ckSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h6]; decide)
  replace r1 : RegsPreserved leafClob t t1 := r1 _ rfl
  have e11 : t1.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h6, h28, BitVec.reduceAdd]
    rw [hm, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t1.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_)
    omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; omega
  have hV3 := dgV3_lt a
  have e28 : rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14, h5, w0, shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide), rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega)]
    rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := (v1 _).trans e28
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1560 then 45 else 42) := by
    have e : (rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [e28]; exact bv_ult_nat (by omega) (by decide)
    rw [p1]
    simp only [ckSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  have hm1 : ∀ m, t1.getMem m = s.getMem m := fun m => (m1 m).trans (hm m)
  have r01 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (fun _ h => h)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e12, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 3 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 45) ∧ RegsPreserved [.x7, .x12, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x12 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV3 a - if dgV3 a < 1560 then 0 else 1560) ∧ 0 < B ∧ B < 7 ∧ pick 312 (dgV3 a) = A + (dgV3 a - if dgV3 a < 1560 then 0 else 1560) / B := by
    have hpk : pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p1'
      simp only [if_pos h]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, f28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 42 3 rfl (by decide) ckSymF ckIndF rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [ckSymF.res, E.eval])), r2 _ rfl, m2, 312, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e29 : t1.getReg .x29 = BitVec.ofNat 64 1560 := v1 _
      rw [v2]; simp only [ckSymF.res, RegFile.get, E.eval, BinOp.eval]
      rw [f28, e29, bv_ofNat_sub (by omega) (by omega)]
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 45 3 rfl (by decide) ckSymG ckIndG rfl rfl t2 p2
  replace r3 : RegsPreserved [.x10, .x12, .x28] t2 t3 := r3 _ rfl
  replace p3 : t3.pc = p + BitVec.ofNat 64 (4 * 48) := p3.trans (bv_reloc_off p _ _ _ (by simp [ckSymG.res, E.eval]))
  have r03 : RegsPreserved leafClob s t3 := (r01.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨_, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans (Steps.of_ret hc 48 rfl t3 p3), ⟨?_, fun r h => MachineState.getReg_setPC.trans (r03 r h), fun m _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [ckSymE.res, ckSymG.res]; omega
  · simp only [ckSymE.res, ckSymG.res]; omega
  · change t3.getReg .x1 &&& ~~~1#64 = _
    rw [r03 _ (by decide)]
  · exact (m3 m).trans ((m2 m).trans (hm1 m))
  · exact MachineState.getReg_setPC.trans (v3 _)
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e11]
  · rw [MachineState.getReg_setPC, v3, hval]; simp only [ckSymG.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e12, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add]
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e13]

theorem checkHmsg_run {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (hro : ConstAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
      match dec ok60 a with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 25 → cyc ≤ 34 → Steps image s k cyc t → t.pc = p + BitVec.ofNat 64 (4 * 49) → RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → ¬ dgOK a →
      ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
        match dec ok60 a with
        | none => t.getReg .x10 = 0#64
        | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt hno
    obtain ⟨u, su, ru, vu⟩ := ck_fail hc s t pt rt mt
    refine ⟨u, _, _, by omega, by omega, st.trans su, ru, ?_⟩
    rw [dec, if_neg fun h => hno ((ok_iff a).1 h)]; exact vu
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 8 rfl (by decide) ckSymA ckIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp [Result.obligs, ckSymA.res, Oblig.all])
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1, f1, ← shr_nat 26 l1, ← hout_dw hout 1 (by decide)]; rfl
  have g5 : t1.getReg .x5 = 0x1040#64 := v1 _
  have g6 : t1.getReg .x6 = 0xfffc70#64 := v1 _
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) := (v1 _).trans c0
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgF1 a < HMSG_Q1 * HMSG_BASE then 8 else 49) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < HMSG_Q1 * HMSG_BASE) := by rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x10c4#64 else 0x1020#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    by_cases h : dgF1 a < HMSG_Q1 * HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  by_cases h1 : dgF1 a < HMSG_Q1 * HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    exact hbad t1 _ _ (by decide) (by decide) s1 p1' r1 m1 fun h => h1 h.1
  rw [if_pos h1] at p1'
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block hc 8 4 rfl (by decide) ckSymB ckIndB rfl t1 p1' (by
    simp only [Result.obligs, ckSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r2 : RegsPreserved [.x7, .x15] t1 t2 := r2 _ rfl
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dgF2 a) := by
    rw [v2, f2, ← shr_nat 9 l2, ← hout_dw hout 2 (by decide), ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]; rfl
  have g7 : t2.getReg .x7 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) := by
    rw [v2, ← c1, ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p2' : t2.pc = p + BitVec.ofNat 64 (4 * if dgF2 a < HMSG_Q2 * HMSG_MID then 12 else 49) := by
    have e : (t2.getReg .x15).ult (t2.getReg .x7) = decide (dgF2 a < HMSG_Q2 * HMSG_MID) := by rw [e15, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t2.pc = (if (!(t2.getReg .x15).ult (t2.getReg .x7)) = true then 0x10a4#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64) := by rw [p2, v2, v2]; rfl
    rw [e', e]
    by_cases h : dgF2 a < HMSG_Q2 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r02 : RegsPreserved leafClob s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have m02 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  by_cases h2 : dgF2 a < HMSG_Q2 * HMSG_MID
  swap
  · rw [if_neg h2] at p2'
    exact hbad t2 _ _ (by decide) (by decide) (s1.trans s2) p2' r02 m02 fun h => h2 h.2.1
  rw [if_pos h2] at p2'
  replace g5 := (r2 .x5 (by decide)).trans g5
  replace g6 := (r2 .x6 (by decide)).trans g6
  replace e14 := (r2 .x14 (by decide)).trans e14
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 12 4 rfl (by decide) ckSymC ckIndC rfl t2 p2' (by
    simp only [Result.obligs, ckSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r3 : RegsPreserved [.x7, .x16] t2 t3 := r3 _ rfl
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (dgF3 a) := by
    rw [v3, f3, ← shr_nat 0 l3, ← hout_dw hout 3 (by decide), ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]; rfl
  have g7 : t3.getReg .x7 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID) := by
    rw [v3, ← c7, ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if dgF3 a < HMSG_Q3 * HMSG_MID then 16 else 49) := by
    have e : (t3.getReg .x16).ult (t3.getReg .x7) = decide (dgF3 a < HMSG_Q3 * HMSG_MID) := by rw [e16, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t3.pc = (if (!(t3.getReg .x16).ult (t3.getReg .x7)) = true then 0x1094#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 12) - 0x1000#64) := by rw [p3, v3, v3]; rfl
    rw [e', e]
    by_cases h : dgF3 a < HMSG_Q3 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r03 : RegsPreserved leafClob s t3 := r02.trans r3 (fun _ h => h) (by decide)
  have m03 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m02 m)
  by_cases h3 : dgF3 a < HMSG_Q3 * HMSG_MID
  swap
  · rw [if_neg h3] at p3'
    exact hbad t3 _ _ (by decide) (by decide) ((s1.trans s2).trans s3) p3' r03 m03 fun h => h3 h.2.2.1
  rw [if_pos h3] at p3'
  replace g5 := (r3 .x5 (by decide)).trans g5
  replace g6 := (r3 .x6 (by decide)).trans g6
  replace e14 := (r3 .x14 (by decide)).trans e14
  have hG : dgGate a < 2 ^ 64 := by
    have a1 : dgF1 a / HMSG_BASE < 2 ^ 30 := (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by decide))))
    have a2 : dgF3 a / HMSG_MID < 2 ^ 63 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h3 (Nat.mul_le_mul_right _ (by decide)))
    have a3 : HMSG_Q3 < 2 ^ 30 := by decide
    have a4 := Nat.mul_le_mul a1.le a3.le
    unfold dgGate; omega
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc 16 9 rfl (by decide) ckSymD ckIndD rfl t3 p3' (by
    simp only [Result.obligs, ckSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g6]; decide)
  replace r4 : RegsPreserved [.x7, .x28, .x29] t3 t4 := r4 _ rfl
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (dgGate a) := by
    rw [v4]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd, m03, c2, c3, c4, e14, e16]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide), rv64_divu_ofNat _ HMSG_MID (by omega) (by decide) (by decide), bv_ofNat_mul, bv_ofNat_add]; rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
    rw [v4, ← c5, ← m03]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p4' : t4.pc = p + BitVec.ofNat 64 (4 * if dgGate a < HMSG_K * HMSG_T then 25 else 49) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (dgGate a < HMSG_K * HMSG_T) := by rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x1084#64 else 0x1024#64) + (p + BitVec.ofNat 64 (4 * 16) - 0x1000#64) := by rw [p4, v4, v4]; rfl
    rw [e', e]
    by_cases h : dgGate a < HMSG_K * HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r04 : RegsPreserved leafClob s t4 := r03.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m03 m)
  have s04 := ((s1.trans s2).trans s3).trans s4
  by_cases h4 : dgGate a < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4'
    exact hbad t4 _ _ (by decide) (by decide) s04 p4' r04 m04 fun h => h4 h.2.2.2
  rw [if_pos h4] at p4'
  obtain ⟨u, k, cyc, hk, hcyc, su, ru, e10, e11, e12, e13⟩ := ck_good hc s t4 p4' r04 m04 a (dgGate a) hG hro hout ((r4 _ (by decide)).trans g5) ((r4 _ (by decide)).trans g6)
    ((r4 _ (by decide)).trans e14) e28
  refine ⟨u, _, _, ?_, ?_, s04.trans su, ru, ?_⟩
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · rw [dec, if_pos ((ok_iff a).2 ⟨h1, h2, h3, h4⟩), gate_eq]; exact ⟨e10, e11, e12, e13⟩

private def ckVfA : List (BitVec 32) := CODE_check_hmsg_vf.take 8
private def ckVfB : List (BitVec 32) := (CODE_check_hmsg_vf.drop 8).take 4
private def ckVfC : List (BitVec 32) := (CODE_check_hmsg_vf.drop 12).take 3
private def ckVfD : List (BitVec 32) := (CODE_check_hmsg_vf.drop 15).take 9
private def ckVfE : List (BitVec 32) := (CODE_check_hmsg_vf.drop 24).take 16
private def ckVfF : List (BitVec 32) := (CODE_check_hmsg_vf.drop 40).take 2
private def ckVfG : List (BitVec 32) := (CODE_check_hmsg_vf.drop 42).take 2
private def ckVfH : List (BitVec 32) := (CODE_check_hmsg_vf.drop 45).take 1
shrincs_block ckVfSymA := symRun {} ckVfA 0x1000#64 30
shrincs_block ckVfSymB := symRun {} ckVfB 0x1000#64 30
shrincs_block ckVfSymC := symRun {} ckVfC 0x1000#64 30
shrincs_block ckVfSymD := symRun {} ckVfD 0x1000#64 30
shrincs_block ckVfSymE := symRun {} ckVfE 0x1000#64 30
shrincs_block ckVfSymF := symRun {} ckVfF 0x1000#64 30
shrincs_block ckVfSymG := symRun {} ckVfG 0x1000#64 30
shrincs_block ckVfSymH := symRun {} ckVfH 0x1000#64 30
private theorem ckVfIndA : allPcIndep ckVfA = true := rfl
private theorem ckVfIndB : allPcIndep ckVfB = true := rfl
private theorem ckVfIndC : allPcIndep ckVfC = true := rfl
private theorem ckVfIndD : allPcIndep ckVfD = true := rfl
private theorem ckVfIndE : allPcIndep ckVfE = true := rfl
private theorem ckVfIndF : allPcIndep ckVfF = true := rfl
private theorem ckVfIndG : allPcIndep ckVfG = true := rfl
private theorem ckVfIndH : allPcIndep ckVfH = true := rfl

theorem checkHmsg_run_vf {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg_vf) (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (hro : ConstAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 47 ∧ cyc ≤ 69 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
      match dec ok60 a with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 24 → cyc ≤ 33 → Steps image s k cyc t → t.pc = p + BitVec.ofNat 64 (4 * 45) → RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → ¬ dgOK a →
      ∃ t k cyc, k ≤ 47 ∧ cyc ≤ 69 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
        match dec ok60 a with
        | none => t.getReg .x10 = 0#64
        | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt hno
    obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 45 1 rfl (by decide) ckVfSymH ckVfIndH rfl rfl t pt
    replace r1 : RegsPreserved [.x10] t t1 := r1 _ rfl
    replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 46) := p1.trans (bv_reloc_off p _ _ _ (by simp [ckVfSymH.res, E.eval]))
    have r2 : RegsPreserved leafClob s t1 := rt.trans r1 (fun _ h => h) (by decide)
    refine ⟨_, _, _, by simp only [ckVfSymH.res]; omega, by simp only [ckVfSymH.res]; omega, (st.trans s1).trans (Steps.of_ret hc 46 rfl t1 p1),
      ⟨?_, fun r h => MachineState.getReg_setPC.trans (r2 r h), fun m _ => (m1 m).trans (mt m)⟩, ?_⟩
    · change t1.getReg .x1 &&& ~~~1#64 = _; rw [r2 _ (by decide)]
    · rw [dec, if_neg fun h => hno ((ok_iff a).1 h)]; exact MachineState.getReg_setPC.trans (v1 _)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 8 rfl (by decide) ckVfSymA ckVfIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp [Result.obligs, ckVfSymA.res, Oblig.all])
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1, f1, ← shr_nat 26 l1, ← hout_dw hout 1 (by decide)]; rfl
  have g5 : t1.getReg .x5 = 0x1040#64 := v1 _
  have g6 : t1.getReg .x6 = 0xfffc70#64 := v1 _
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) := (v1 _).trans c0
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgF1 a < HMSG_Q1 * HMSG_BASE then 8 else 45) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < HMSG_Q1 * HMSG_BASE) := by rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x10b4#64 else 0x1020#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    by_cases h : dgF1 a < HMSG_Q1 * HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  by_cases h1 : dgF1 a < HMSG_Q1 * HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    exact hbad t1 _ _ (by decide) (by decide) s1 p1' r1 m1 fun h => h1 h.1
  rw [if_pos h1] at p1'
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block hc 8 4 rfl (by decide) ckVfSymB ckVfIndB rfl t1 p1' (by
    simp only [Result.obligs, ckVfSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r2 : RegsPreserved [.x7, .x15] t1 t2 := r2 _ rfl
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dgF2 a) := by
    rw [v2, f2, ← shr_nat 9 l2, ← hout_dw hout 2 (by decide), ← m1]; simp only [ckVfSymB.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]; rfl
  have g7 : t2.getReg .x7 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) := by
    rw [v2, ← c1, ← m1]; simp only [ckVfSymB.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p2' : t2.pc = p + BitVec.ofNat 64 (4 * if dgF2 a < HMSG_Q2 * HMSG_MID then 12 else 45) := by
    have e : (t2.getReg .x15).ult (t2.getReg .x7) = decide (dgF2 a < HMSG_Q2 * HMSG_MID) := by rw [e15, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t2.pc = (if (!(t2.getReg .x15).ult (t2.getReg .x7)) = true then 0x1094#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64) := by rw [p2, v2, v2]; rfl
    rw [e', e]
    by_cases h : dgF2 a < HMSG_Q2 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r02 : RegsPreserved leafClob s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have m02 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  by_cases h2 : dgF2 a < HMSG_Q2 * HMSG_MID
  swap
  · rw [if_neg h2] at p2'
    exact hbad t2 _ _ (by decide) (by decide) (s1.trans s2) p2' r02 m02 fun h => h2 h.2.1
  rw [if_pos h2] at p2'
  replace g5 := (r2 .x5 (by decide)).trans g5
  replace g6 := (r2 .x6 (by decide)).trans g6
  replace e14 := (r2 .x14 (by decide)).trans e14
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 12 3 rfl (by decide) ckVfSymC ckVfIndC rfl t2 p2' (by
    simp only [Result.obligs, ckVfSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r3 : RegsPreserved [.x7, .x16] t2 t3 := r3 _ rfl
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (dgF3 a) := by
    rw [v3, f3, Nat.pow_zero, Nat.div_one, ← hout_dw hout 3 (by decide), ← m02]
    simp only [ckVfSymC.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]
  have g7 : t3.getReg .x7 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID) := by
    rw [v3, ← c7, ← m02]; simp only [ckVfSymC.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if dgF3 a < HMSG_Q3 * HMSG_MID then 15 else 45) := by
    have e : (t3.getReg .x16).ult (t3.getReg .x7) = decide (dgF3 a < HMSG_Q3 * HMSG_MID) := by rw [e16, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t3.pc = (if (!(t3.getReg .x16).ult (t3.getReg .x7)) = true then 0x1084#64 else 0x100c#64) + (p + BitVec.ofNat 64 (4 * 12) - 0x1000#64) := by rw [p3, v3, v3]; rfl
    rw [e', e]
    by_cases h : dgF3 a < HMSG_Q3 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r03 : RegsPreserved leafClob s t3 := r02.trans r3 (fun _ h => h) (by decide)
  have m03 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m02 m)
  by_cases h3 : dgF3 a < HMSG_Q3 * HMSG_MID
  swap
  · rw [if_neg h3] at p3'
    exact hbad t3 _ _ (by decide) (by decide) ((s1.trans s2).trans s3) p3' r03 m03 fun h => h3 h.2.2.1
  rw [if_pos h3] at p3'
  replace g5 := (r3 .x5 (by decide)).trans g5
  replace g6 := (r3 .x6 (by decide)).trans g6
  replace e14 := (r3 .x14 (by decide)).trans e14
  have hG : dgGate a < 2 ^ 64 := by
    have a1 : dgF1 a / HMSG_BASE < 2 ^ 30 := (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by decide))))
    have a2 : dgF3 a / HMSG_MID < 2 ^ 63 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h3 (Nat.mul_le_mul_right _ (by decide)))
    have a3 : HMSG_Q3 < 2 ^ 30 := by decide
    have a4 := Nat.mul_le_mul a1.le a3.le
    unfold dgGate; omega
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc 15 9 rfl (by decide) ckVfSymD ckVfIndD rfl t3 p3' (by
    simp only [Result.obligs, ckVfSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g6]; decide)
  replace r4 : RegsPreserved [.x7, .x28, .x29] t3 t4 := r4 _ rfl
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (dgGate a) := by
    rw [v4]; simp only [ckVfSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd, m03, c2, c3, c4, e14, e16]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide), rv64_divu_ofNat _ HMSG_MID (by omega) (by decide) (by decide), bv_ofNat_mul, bv_ofNat_add]; rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
    rw [v4, ← c5, ← m03]; simp only [ckVfSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p4' : t4.pc = p + BitVec.ofNat 64 (4 * if dgGate a < HMSG_K * HMSG_T then 24 else 45) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (dgGate a < HMSG_K * HMSG_T) := by rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x1078#64 else 0x1024#64) + (p + BitVec.ofNat 64 (4 * 15) - 0x1000#64) := by rw [p4, v4, v4]; rfl
    rw [e', e]
    by_cases h : dgGate a < HMSG_K * HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r04 : RegsPreserved leafClob s t4 := r03.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m03 m)
  have s04 := ((s1.trans s2).trans s3).trans s4
  by_cases h4 : dgGate a < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4'
    exact hbad t4 _ _ (by decide) (by decide) s04 p4' r04 m04 fun h => h4 h.2.2.2
  rw [if_pos h4] at p4'
  have h5' := (r4 _ (by decide)).trans g5
  have h6' := (r4 _ (by decide)).trans g6
  have h14' := (r4 _ (by decide)).trans e14
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := read_block hc 24 16 rfl (by decide) ckVfSymE ckVfIndE rfl t4 p4' (by
    simp only [Result.obligs, ckVfSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5', h6']; decide)
  replace r5 : RegsPreserved leafClob t4 t5 := r5 _ rfl
  have l0 := dw_lt a 0
  have w0 := (m04 _).trans (hout_dw hout 0 (by decide))
  have e11 : t5.getReg .x11 = BitVec.ofNat 64 (dgGate a % HMSG_T) := by
    rw [v5]; simp only [ckVfSymE.res, RegFile.get, E.eval, BinOp.eval, h6', e28, BitVec.reduceAdd]
    rw [m04, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t5.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v5]; simp only [ckVfSymE.res, RegFile.get, E.eval, BinOp.eval, h5']
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_); obtain ⟨-, -, -, fr⟩ := dg_fields a; omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; obtain ⟨-, -, -, fr⟩ := dg_fields a; omega
  have hV3 := dgV3_lt a
  have f28 : t5.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := by
    rw [v5]
    simp only [ckVfSymE.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod, h14', h5', w0]
    rw [shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide),
      rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega),
      show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega),
      bv_ofNat_add, hV]
  have e28_expr : rv64_remu (rv64_divu (t4.getReg .x14) 39#64) 135#64 <<< 4 + (t4.getMem (t4.getReg .x5) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14', h5', w0, shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide),
      rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega),
      show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega),
      bv_ofNat_add, hV]
  have p5' : t5.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1560 then 42 else 40) := by
    have e : (rv64_remu (rv64_divu (t4.getReg .x14) 39#64) 135#64 <<< 4 + (t4.getMem (t4.getReg .x5) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [e28_expr]; exact bv_ult_nat (by omega) (by decide)
    rw [p5]
    simp only [ckVfSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h, decide_eq_true h]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h]; exact bv_reloc_off p _ _ _ (by decide)
  have hm5 : ∀ m, t5.getMem m = s.getMem m := fun m => (m5 m).trans (m04 m)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (fun _ h => h)
  obtain ⟨t6, n6, hn6, s6, p6, r6, m6, N, B, e7, e28', hN, hB0, hB, hval⟩ : ∃ t6 n6, n6 ≤ 2 ∧ Steps image t5 n6 n6 t6 ∧ t6.pc = p + BitVec.ofNat 64 (4 * 42) ∧ RegsPreserved [.x7, .x28] t5 t6 ∧
      (∀ m, t6.getMem m = t5.getMem m) ∧ ∃ N B, t6.getReg .x7 = BitVec.ofNat 64 B ∧
        t6.getReg .x28 = BitVec.ofNat 64 N ∧ N < 2 ^ 64 ∧ 0 < B ∧ B < 7 ∧ pick 312 (dgV3 a) = N / B := by
    have hpk : pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p5'; simp only [if_pos h]
      exact ⟨t5, 0, by omega, Steps.refl _, p5', fun _ _ => rfl, fun _ => rfl, dgV3 a, 5, v5 _, f28, by omega, by decide, by decide, rfl⟩
    · rw [if_neg h] at p5'; simp only [if_neg h]
      obtain ⟨t6, s6, v6, p6, r6, m6⟩ := plain_block hc 40 2 rfl (by decide) ckVfSymF ckVfIndF rfl rfl t5 p5'
      refine ⟨t6, 2, le_rfl, s6, p6.trans (bv_reloc_off p _ _ _ (by simp [ckVfSymF.res, E.eval])), r6 _ rfl, m6, dgV3 a + 312, 6, v6 _, ?_, by omega, by decide, by decide, by omega⟩
      rw [v6]; simp only [ckVfSymF.res, RegFile.get, E.eval, BinOp.eval, f28]; exact bv_ofNat_add _ 312
  obtain ⟨t7, s7, v7, p7, r7, m7⟩ := plain_block hc 42 2 rfl (by decide) ckVfSymG ckVfIndG rfl rfl t6 p6
  replace r7 : RegsPreserved [.x10, .x12] t6 t7 := r7 _ rfl
  replace p7 : t7.pc = p + BitVec.ofNat 64 (4 * 44) := p7.trans (bv_reloc_off p _ _ _ (by simp [ckVfSymG.res, E.eval]))
  have r07 : RegsPreserved leafClob s t7 := (r05.trans r6 (fun _ h => h) (by decide)).trans r7 (fun _ h => h) (by decide)
  have fin11 : (t7.setPC (t7.getReg .x1 &&& ~~~1#64)).getReg .x11 = BitVec.ofNat 64 (dgGate a % HMSG_T) := by
    rw [MachineState.getReg_setPC, r7 _ (by decide), r6 _ (by decide), e11]
  have fin12 : (t7.setPC (t7.getReg .x1 &&& ~~~1#64)).getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) := by
    rw [MachineState.getReg_setPC, v7, hval]; simp only [ckVfSymG.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e28', rv64_divu_ofNat _ _ hN hB0 (by omega)]
  have fin13 : (t7.setPC (t7.getReg .x1 &&& ~~~1#64)).getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [MachineState.getReg_setPC, r7 _ (by decide), r6 _ (by decide), e13]
  refine ⟨_, _, _, ?_, ?_, s04.trans (((s5.trans s6).trans s7).trans (Steps.of_ret hc 44 rfl t7 p7)),
    ⟨?_, fun r h => MachineState.getReg_setPC.trans (r07 r h), fun m _ => ?_⟩, ?_⟩
  · simp only [ckVfSymA.res, ckVfSymB.res, ckVfSymC.res, ckVfSymD.res, ckVfSymE.res, ckVfSymG.res]; omega
  · simp only [ckVfSymA.res, ckVfSymB.res, ckVfSymC.res, ckVfSymD.res, ckVfSymE.res, ckVfSymG.res]; omega
  · change t7.getReg .x1 &&& ~~~1#64 = _; rw [r07 _ (by decide)]
  · exact (m7 m).trans ((m6 m).trans (hm5 m))
  · rw [dec, if_pos ((ok_iff a).2 ⟨h1, h2, h3, h4⟩), gate_eq]
    exact ⟨MachineState.getReg_setPC.trans (v7 _), fin11, fin12, fin13⟩

end ShrincsGolfCandidate.CodeW.Dig.M

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8192

theorem codeAt_checkHmsg : CodeAt verifyImage VF_PC_check_hmsg CodeW.Dig.M.CODE_check_hmsg_vf := by
  have eq : (routineWords.drop 90).take 47 = CodeW.Dig.M.CODE_check_hmsg_vf := by decide +kernel
  rw [← eq]
  exact CodeAt.sub codeAt_routines 90 47 (by rw [routineWords_length]; decide)

theorem RodataAt.digest {s : MachineState} (h : RodataAt s) : CodeW.Dig.M.ConstAt s := by
  let bs := (dataSections.getD 18 (0, [])).2
  have link : (RO_META, bs) ∈ dataSections := List.mem_of_getElem? (i := 18) rfl
  have len : bs.length = 1424 := by unfold bs; decide +kernel
  have words (i : Nat) (hi : i < 8) :
      s.getMem (BitVec.ofNat 64 (RO_META + 8*(64+i))) = BitVec.ofNat 64 (digestWords.getD i 0) := by
    refine (h.section link (64+i) (by rw [len]; omega)).trans ?_
    unfold bs
    interval_cases i <;> decide +kernel
  exact ⟨words 0 (by decide), words 1 (by decide), words 2 (by decide), words 3 (by decide),
    words 4 (by decide), words 5 (by decide), words 6 (by decide), words 7 (by decide)⟩

theorem checkHmsg_spec (s : MachineState) (hpc : s.pc = VF_PC_check_hmsg)
    (ans : BitVec 256) (hro : RodataAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 47 ∧ cyc ≤ 69 ∧ Steps verifyImage s k cyc t ∧ Ret s t leafClob [] ∧
      match decodeHMsg ans with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧
          t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨t, k, cyc, hk, hc, st, ret, post⟩ :=
    CodeW.Dig.M.checkHmsg_run_vf codeAt_checkHmsg s hpc ans hro.digest hout
  refine ⟨t, k, cyc, hk, hc, st, ret, ?_⟩
  rw [decodeHMsg_eq]
  rcases hd : CodeW.Dig.dec CodeW.Dig.ok60 ans with _ | ⟨g, c⟩ <;> rw [hd] at post <;> exact post

end ShrincsGolfCandidate.S2769.Machine.Survive
