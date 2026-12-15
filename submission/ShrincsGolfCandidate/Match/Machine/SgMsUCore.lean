-- PiHiker, modified 2026-12-15. Prove the shortened native put routine and reuse the row shift.
-- Based on @rayonx PR 942 and PiHiker PR 940, Layr-Labs/shrincs.golf (Apache-2.0).
-- PiHiker, modified 2026-12-15. Update the native join proof after shortening both hash routines.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.ULoop
import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.SrLazyEnd
import ShrincsGolfCandidate.Match.Machine.SrTopMain

/-!
# Native `ms_search_u` Kernel Step Proofs (`SgMsUCore.lean`)

Modular symbolic-execution step lemmas for the 140-word native `NAT_CODE_ms_search_u`
(`0x16bc..0x18d7`) in `SgVm.emuSignImage`:
- `nat_fail_emu` (`NAT_PC_ms_u_fail` -> `NAT_PC_cb_exit_ms` -> `SG_PC_NAT_RET`)
- `nat_pro_emu` (`[0..28]` prologue + dual zero loops -> `nuP 26`)
- `nat_chk_emu` (`[123..134]` node cap / tip dispatch)
- `nat_look_emu`, `nat_down_emu`, `nat_pop_emu` (`[29..39, 122..124]` queue check, descent, pair pop)
- `nat_jpre_emu` (`[40..51]` `ms_kids_emu` + queue advance + F-join / native-join dispatch)
- `nat_hjoin_emu` (`[55..67]` native `hash_merge_m` + `hout_nodem`)
- `nat_fjoin_cb` (`[52..54, 66..67]` F-join VM callback via `cb_ret_bridge` at `0x47c0#64`)
- `nat_leaf_cb` (`[68..69]` tip cap check + leaf VM callback via `cb_ret_bridge` at `SG_PC_ms_htip`)
- `nat_put_emu` (`[70..119]` append + leaf/node mask + `Lnk.spec` + sibling read + climb to `nuP 26`)
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard (linkPair)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. Program slicing & `shrincs_block` definitions (`NAT_CODE_ms_search_u[0..134]`) -/

abbrev nuP (i : Nat) : Word := NAT_PC_ms_search_u + BitVec.ofNat 64 (4 * i)
abbrev nuC (i n : Nat) : List (BitVec 32) := (NAT_CODE_ms_search_u.drop i).take n

theorem nu_steps (i n : Nat) {r : Result} (h : symRun {} (nuC i n) (nuP i) 60 = some r)
    (hin : i + n ≤ NAT_CODE_ms_search_u.length) (s : MachineState)
    (hpc : s.pc = nuP i) (ho : r.obligs s) :
    Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_NAT_ms_search_u i n hin) s hpc ho

shrincs_block nuProA   := symRun {} (nuC 0 8)    (nuP 0)   60
shrincs_block nuProB0  := symRun {} (nuC 8 2)    (nuP 8)   60
shrincs_block nuProB1  := symRun {} (nuC 10 9)   (nuP 10)  60
shrincs_block nuZA     := symRun {} (nuC 19 3)   (nuP 19)  60
shrincs_block nuZB     := symRun {} (nuC 22 1)   (nuP 22)  60
shrincs_block nuZC     := symRun {} (nuC 23 1)   (nuP 23)  60
shrincs_block nuProC   := symRun {} (nuC 24 2)   (nuP 24)  60
shrincs_block nuChk0   := symRun {} (nuC 120 4)   (nuP 120)  60
shrincs_block nuChk1   := symRun {} (nuC 124 6)   (nuP 124)  60
shrincs_block nuChk1o  := symRun {} (nuC 130 1)   (nuP 130)  60
shrincs_block nuChk2   := symRun {} (nuC 131 1)   (nuP 131)  60
shrincs_block nuLook   := symRun {} (nuC 26 4)   (nuP 26)  60
shrincs_block nuDown   := symRun {} (nuC 117 3)   (nuP 117)  60
shrincs_block nuPop0   := symRun {} (nuC 30 3)   (nuP 30)  60
shrincs_block nuPopSw  := symRun {} (nuC 33 2)   (nuP 33)  60
shrincs_block nuPop1   := symRun {} (nuC 35 2)   (nuP 35)  60
shrincs_block nuJPre0  := symRun {} (nuC 37 4)   (nuP 37)  60
shrincs_block nuJPre1  := symRun {} (nuC 41 2)   (nuP 41)  60
shrincs_block nuJPre1a := symRun {} (nuC 43 1)   (nuP 43)  60
shrincs_block nuJPre2a := symRun {} (nuC 44 1)   (nuP 44)  60
shrincs_block nuJPre2b := symRun {} (nuC 45 2)   (nuP 45)  60
shrincs_block nuJPre3  := symRun {} (nuC 47 2)   (nuP 47)  60
shrincs_block nuFJoin  := symRun {} (nuC 49 2)   (nuP 49)  60
shrincs_block nuFJmp   := symRun {} (nuC 51 1)   (nuP 51)  60
shrincs_block nuHJoin0 := symRun {} (nuC 52 10)  (nuP 52)  60
shrincs_block nuHJoin1 := symRun {} (nuC 62 1)   (nuP 62)  60
shrincs_block nuJPost  := symRun {} (nuC 63 2)   (nuP 63)  60
shrincs_block nuLeaf0  := symRun {} (nuC 65 1)   (nuP 65)  60
shrincs_block nuLeaf1  := symRun {} (nuC 66 1)   (nuP 66)  60
shrincs_block nuCbTip  := symRun {} NAT_CODE_cb_ms_htip NAT_PC_cb_ms_htip 60
shrincs_block nuApp    := symRun {} (nuC 67 14)  (nuP 67)  60
shrincs_block nuMask0  := symRun {} (nuC 81 5)  (nuP 81) 60
shrincs_block nuMask1  := symRun {} (nuC 86 1)  (nuP 86) 60
shrincs_block nuLnk0   := symRun {} (nuC 87 10) (nuP 87) 60
shrincs_block nuLnkE   := symRun {} (nuC 97 2)  (nuP 97) 60
shrincs_block nuLnkN   := symRun {} (nuC 99 3)  (nuP 99) 60
shrincs_block nuUp     := symRun {} (nuC 102 15) (nuP 102) 60

/-! ### 2. Small BitVec / subword helpers -/

private theorem ok_nat (a w : Nat) (hal : a % w = 0) (hhi : a + w ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) w = true := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlt : a < 2 ^ 64 := by omega
  exact accessValid_of_nat (BitVec.ofNat 64 a) w (by rw [bv_ofNat_toNat_of_lt hlt]; omega)
    (by rw [bv_ofNat_toNat_of_lt hlt]; exact hal)

private theorem align8_nat {a : Nat} (h8 : a % 8 = 0) (hlt : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).toNat % 8 = 0 := by
  rw [bv_ofNat_toNat_of_lt hlt]; exact h8

private theorem bv_sub_const {a c : Nat} {negc : Word} (hc : c ≤ a) (hlt : a < 2 ^ 64)
    (hneg : BitVec.ofNat 64 c + negc = 0#64) :
    BitVec.ofNat 64 a + negc = BitVec.ofNat 64 (a - c) := by
  have hsub : BitVec.ofNat 64 (a - c) + BitVec.ofNat 64 c = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.sub_add_cancel hc, Nat.mod_eq_of_lt hlt, bv_ofNat_toNat_of_lt hlt]
  calc BitVec.ofNat 64 a + negc
      = (BitVec.ofNat 64 (a - c) + BitVec.ofNat 64 c) + negc := by rw [hsub]
    _ = BitVec.ofNat 64 (a - c) + (BitVec.ofNat 64 c + negc) := BitVec.add_assoc _ _ _
    _ = BitVec.ofNat 64 (a - c) := by rw [hneg, BitVec.add_zero]

private theorem fix992_zero_iff {t0 i : Nat} (ht : t0 ≤ 1024) (hi : i < 2048) :
    ((BitVec.ofNat 64 t0 + 18446744073709550624#64) |||
     ((BitVec.ofNat 64 i + 18446744073709551120#64) >>> 4)) = 0#64 ↔
    (t0 = 992 ∧ 496 ≤ i ∧ i < 512) := by
  have h1 : (BitVec.ofNat 64 t0 + 18446744073709550624#64 = 0#64) ↔ t0 = 992 := by
    constructor
    · intro h
      have h' : BitVec.ofNat 64 t0 = 992#64 := by
        calc BitVec.ofNat 64 t0
            = BitVec.ofNat 64 t0 + (18446744073709550624#64 + 992#64) := by
                rw [show (18446744073709550624#64 : Word) + 992#64 = 0#64 from by decide, BitVec.add_zero]
          _ = (BitVec.ofNat 64 t0 + 18446744073709550624#64) + 992#64 := (BitVec.add_assoc _ _ _).symm
          _ = 992#64 := by rw [h, BitVec.zero_add]
      have hn := congrArg BitVec.toNat h'
      rw [bv_ofNat_toNat_of_lt (by omega), show (992#64 : Word).toNat = 992 from rfl] at hn
      exact hn
    · rintro rfl; decide
  have h2 : (((BitVec.ofNat 64 i + 18446744073709551120#64) >>> 4) = 0#64) ↔ (496 ≤ i ∧ i < 512) := by
    by_cases hge : 496 ≤ i
    · rw [bv_sub_const (c := 496) hge (by omega) (by decide)]
      constructor
      · intro h
        have hn := congrArg BitVec.toNat h
        rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
          Nat.shiftRight_eq_div_pow, show (0#64 : Word).toNat = 0 from rfl] at hn
        omega
      · rintro ⟨_, hhi⟩
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
          Nat.shiftRight_eq_div_pow, show (0#64 : Word).toNat = 0 from rfl]
        omega
    · constructor
      · intro h
        exfalso
        set d := BitVec.ofNat 64 i + 18446744073709551120#64
        have hd_add : d + 496#64 = BitVec.ofNat 64 i := by
          calc d + 496#64
              = BitVec.ofNat 64 i + (18446744073709551120#64 + 496#64) := BitVec.add_assoc _ _ _
            _ = BitVec.ofNat 64 i := by
                rw [show (18446744073709551120#64 : Word) + 496#64 = 0#64 from by decide, BitVec.add_zero]
        have hdn := congrArg BitVec.toNat hd_add
        rw [BitVec.toNat_add, show (496#64 : Word).toNat = 496 from rfl,
          bv_ofNat_toNat_of_lt (by omega)] at hdn
        have hn := congrArg BitVec.toNat h
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64 : Word).toNat = 0 from rfl] at hn
        have hd_lt : d.toNat < 16 := by omega
        rw [Nat.mod_eq_of_lt (by omega : d.toNat + 496 < 2 ^ 64)] at hdn
        omega
      · rintro ⟨h1', _⟩; exact absurd h1' hge
  rw [BitVec.or_eq_zero_iff, h1, h2]

private theorem testBit_pack32 {lo hi b : Nat} (hlo : lo < 2 ^ 32) :
    (lo + 2 ^ 32 * hi).testBit b = if b < 32 then lo.testBit b else hi.testBit (b - 32) := by
  rw [Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hlo, Nat.testBit_or, Nat.testBit_two_pow_mul]
  by_cases h32 : b < 32
  · have hns : ¬(32 ≤ b) := by omega
    simp [h32, hns]
  · have hge : 32 ≤ b := by omega
    have hlt : lo < 2 ^ b := lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge)
    simp [h32, hge, Nat.testBit_lt_two_pow hlt]

private theorem testBit_ffffffff (b : Nat) :
    (0xffffffff : Nat).testBit b = decide (b < 32) := by
  have : (0xffffffff : Nat) = 2 ^ 32 - 1 := rfl
  rw [this, Nat.testBit_two_pow_sub_one]

private theorem sw_hi_eq {lo hi v : Nat} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) (hv : v < 2 ^ 32) :
    StoreKind.w.merge (BitVec.ofNat 64 (lo + 2 ^ 32 * hi)) 4 (BitVec.ofNat 64 v) =
      BitVec.ofNat 64 (lo + 2 ^ 32 * v) := by
  unfold StoreKind.merge replaceWord32
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hb,
    testBit_pack32 hlo, testBit_pack32 hlo, testBit_ffffffff]
  by_cases h32 : b < 32
  · have hge : ¬(32 ≤ b) := by omega
    simp [h32, hge, hb]
  · have hge : 32 ≤ b := by omega
    have hsub : b - 32 < 32 := by omega
    have hsub64 : b - 32 < 64 := by omega
    simp [h32, hge, hsub, hsub64, hb]

private theorem sw_lo_eq {hi v : Nat} (hhi : hi < 2 ^ 32) (hv : v < 2 ^ 32) :
    StoreKind.w.merge (BitVec.ofNat 64 (0 + 2 ^ 32 * hi)) 0 (BitVec.ofNat 64 v) =
      BitVec.ofNat 64 (v + 2 ^ 32 * hi) := by
  unfold StoreKind.merge replaceWord32
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hb,
    Nat.zero_mul, Nat.sub_zero, Nat.zero_le, decide_true, Bool.true_and,
    testBit_pack32 (by decide : 0 < 2 ^ 32), testBit_pack32 hv, testBit_ffffffff]
  by_cases h32 : b < 32 <;> simp [h32, hb]

private theorem lwu0_eq {lo hi : Nat} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    (UnOp.ld .wu 0).eval (BitVec.ofNat 64 (lo + 2 ^ 32 * hi)) = BitVec.ofNat 64 lo := by
  unfold UnOp.eval LoadKind.fromWord extractWord32
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hb, Nat.zero_mul, Nat.add_zero,
    testBit_pack32 hlo]
  by_cases h32 : b < 32
  · simp [h32, hb]
  · have hlt : lo < 2 ^ b := lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h32, Nat.testBit_lt_two_pow hlt]

private theorem lwu4_eq {lo hi : Nat} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    (UnOp.ld .wu 4).eval (BitVec.ofNat 64 (lo + 2 ^ 32 * hi)) = BitVec.ofNat 64 hi := by
  unfold UnOp.eval LoadKind.fromWord extractWord32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem lhu4_eq (w : Word) :
    (UnOp.ld .hu 4).eval w = BitVec.ofNat 64 ((w.toNat / 2 ^ 32) % 2 ^ 16) := by
  unfold UnOp.eval LoadKind.fromWord extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem or_hi32_add {w : Word} {v : Nat} (hv : v < 2 ^ 16)
    (h0 : (w.toNat / 2 ^ 32) % 2 ^ 16 = 0) :
    (w ||| (BitVec.ofNat 64 v <<< 32)).toNat = w.toNat + 2 ^ 32 * v := by
  have hsh : (BitVec.ofNat 64 v <<< 32).toNat = 2 ^ 32 * v := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hdisj : w &&& (BitVec.ofNat 64 v <<< 32) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_zero, hb, decide_true, Bool.true_and]
    by_cases h1 : b < 32
    · have : ¬(32 ≤ b) := by omega
      simp [this]
    · by_cases h2 : b < 48
      · have htb : w.getLsbD b = false := by
          have : ((w.toNat / 2 ^ 32) % 2 ^ 16).testBit (b - 32) = false := by rw [h0]; simp
          rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
            Nat.testBit_div_two_pow, show b - 32 + 32 = b by omega] at this
          simpa [BitVec.getLsbD] using this
        rw [htb]; simp
      · have hlt : v < 2 ^ (b - 32) := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hlt]
  have hsum_lt : w.toNat + 2 ^ 32 * v < 2 ^ 64 := by
    have hhi : w.toNat / 2 ^ 32 < 2 ^ 32 := by have := w.isLt; omega
    have hq : w.toNat / 2 ^ 48 < 2 ^ 16 := by have := w.isLt; omega
    have hd : w.toNat / 2 ^ 32 = 2 ^ 16 * (w.toNat / 2 ^ 48) + (w.toNat / 2 ^ 32) % 2 ^ 16 := by omega
    rw [h0, Nat.add_zero] at hd
    omega
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, BitVec.toNat_add, hsh, Nat.mod_eq_of_lt hsum_lt]

private theorem sh_link {w : Word} {v : Nat} (hv : v < 2 ^ 16)
    (h0 : (w.toNat / 2 ^ 32) % 2 ^ 16 = 0) :
    StoreKind.h.merge w 4 (BitVec.ofNat 64 v) = (w ||| (BitVec.ofNat 64 v <<< 32)) := by
  have hc : ((BitVec.ofNat 64 v).truncate 16).zeroExtend 64 = BitVec.ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  have clean : w &&& ~~~ (0xffff#64 <<< 32) = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [BitVec.getLsbD_and]
    by_cases h : 32 ≤ b ∧ b < 48
    · have htb : w.getLsbD b = false := by
        have hh : ((w.toNat / 2 ^ 32) % 2 ^ 16).testBit (b - 32) = false := by rw [h0]; simp
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
          Nat.testBit_div_two_pow, show b - 32 + 32 = b by omega] at hh
        simpa [BitVec.getLsbD] using hh
      simp [htb]
    · have ht : ∀ i < 64, ¬ (32 ≤ i ∧ i < 48) →
          (~~~ (0xffff#64 <<< 32)).getLsbD i = true := by decide +kernel
      rw [ht b hb h, Bool.and_true]
  change (w &&& ~~~ (0xffff#64 <<< 32)) |||
    (((BitVec.ofNat 64 v).truncate 16).zeroExtend 64 <<< 32) = _
  rw [clean, hc]

private theorem bv_mul24 (k : Nat) :
    BitVec.ofNat 64 k * 24#64 = BitVec.ofNat 64 (24 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_comm]

private theorem bv_xor1 (i : Nat) :
    BitVec.ofNat 64 i ^^^ 1#64 = BitVec.ofNat 64 (i ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, Nat.testBit_xor, hb]

private theorem bv_shr1 (i : Nat) (hi : i < 2 ^ 64) :
    BitVec.ofNat 64 i >>> 1 = BitVec.ofNat 64 (i / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega : i / 2 < 2 ^ 64)]

private theorem bv_sub64 {a : Nat} (ha : 64 ≤ a) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 18446744073709551552#64 = BitVec.ofNat 64 (a - 64) :=
  bv_sub_const ha hlt (by decide)

private theorem bv_sub1 {a : Nat} (ha : 1 ≤ a) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 18446744073709551615#64 = BitVec.ofNat 64 (a - 1) :=
  bv_sub_const ha hlt (by decide)

private theorem bv_and1 (a : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a &&& 1#64 = BitVec.ofNat 64 (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt ha, show (1#64 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod, bv_ofNat_toNat_of_lt (by have := Nat.mod_lt a (by decide : 0 < 2); omega)]

private theorem bv_shl5 (i : Nat) (hi : 32 * i < 2 ^ 64) :
    BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt hi, bv_ofNat_toNat_of_lt hi]

private theorem bv_shl16 (i : Nat) (hi : i * 2 ^ 16 < 2 ^ 64) :
    BitVec.ofNat 64 i <<< 16 = BitVec.ofNat 64 (i * 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hi, bv_ofNat_toNat_of_lt hi]

private theorem bv_shr32 (lo hi : Nat) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    BitVec.ofNat 64 (lo + 2 ^ 32 * hi) >>> 32 = BitVec.ofNat 64 hi := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : lo + 2 ^ 32 * hi < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64)]
  omega

private theorem mem_eq_host_keep {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) :
    HostVmKeep s t := fun a _ _ => h a

private theorem host_keep_of_memOut {rs : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside rs s t) (hrs : ∀ r ∈ rs, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1) :
    HostVmKeep s t := fun a hns _ =>
  hm a fun r hr => by
    unfold SafeWord at hns
    rcases hrs r hr with h1 | h2 <;> omega

private theorem cb0_of_memOut {rs : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside rs s t) (hrs : ∀ r ∈ rs, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1)
    (hcb : s.getMem SG_CB_REGS = 0#64) : t.getMem SG_CB_REGS = 0#64 :=
  (hm SG_CB_REGS fun r hr => by
    have hcb_lo : VM_LO ≤ SG_CB_REGS.toNat := by decide
    have hcb_hi : SG_CB_REGS.toNat < VM_HI := by decide
    rcases hrs r hr with h1 | h2 <;> omega).trans hcb

/-! ### 3. Fail exit (`nat_fail_emu`) & Prologue (`nat_pro_emu`) -/

/-- Native failure exit: `NAT_PC_ms_u_fail` -> `NAT_PC_cb_exit_ms` -> `SG_PC_NAT_RET` (`6` steps/cyc). -/
theorem nat_fail_emu (s : MachineState) (hpc : s.pc = NAT_PC_ms_u_fail) :
    ∃ t, Steps emuSignImage s 6 6 t ∧ t.pc = SG_PC_NAT_RET ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = s.getMem 0xfd9118#64 ∧
      t.getReg .x20 = s.getMem 0xfd9128#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 : Steps emuSignImage s 1 1 (nfA.res.toState s) :=
    symRun_sound nfA codeAt_NAT_ms_u_fail s hpc (by simp [Result.obligs, nfA.res, Oblig.all])
  set u := nfA.res.toState s
  have pu : u.pc = NAT_PC_cb_exit_ms := by simp only [u, Result.toState_pc, nfA.res, E.eval]
  have s2 : Steps emuSignImage u 5 5 (b_nat_cb_exit_ms.res.toState u) :=
    symRun_sound b_nat_cb_exit_ms codeAt_NAT_cb_exit_ms u pu (by simp [Result.obligs, b_nat_cb_exit_ms.res, Oblig.all])
  set t := b_nat_cb_exit_ms.res.toState u
  refine ⟨t, s1.trans s2, ?_, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · simp only [t, Result.toState_pc, b_nat_cb_exit_ms.res, E.eval]; decide
  · simp only [t, u, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval, Addr.eval, memEval]; rfl
  · simp only [t, u, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval, Addr.eval, memEval]; rfl

private theorem nat_zero_loop_gen {idx : Nat} {r : Result}
    (hb : symRun {} (nuC idx 3) (nuP idx) 60 = some r)
    (hin : idx + 3 ≤ NAT_CODE_ms_search_u.length)
    (hsteps : r.steps = 3) (hcyc : r.cycles = 3)
    (hstep_ok : ∀ (s : MachineState) (a hi : Nat),
      s.pc = nuP idx → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x6 = BitVec.ofNat 64 hi →
      a % 8 = 0 → a + 8 ≤ hi → hi ≤ VM_LO →
      r.obligs s ∧
      (r.toState s).pc = (if a + 8 < hi then nuP idx else nuP (idx + 3)) ∧
      (r.toState s).getReg .x5 = BitVec.ofNat 64 (a + 8) ∧
      RegsPreserved [.x5] s (r.toState s) ∧
      ∀ w, (r.toState s).getMem w = if w = BitVec.ofNat 64 a then 0#64 else s.getMem w) :
    ∀ (m : Nat) (s : MachineState) (a hi : Nat),
      s.pc = nuP idx → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x6 = BitVec.ofNat 64 hi →
      a % 8 = 0 → a + 8 * (m + 1) = hi → hi ≤ VM_LO →
      ∃ t, Steps emuSignImage s (3 * (m + 1)) (3 * (m + 1)) t ∧
        t.pc = nuP (idx + 3) ∧ RegsPreserved [.x5] s t ∧
        Zr t a hi ∧ MemEqOutside [(a, hi)] s t := by
  intro m
  induction m with
  | zero =>
    intro s a hi hpc h5 h6 ha8 heq hhi
    obtain ⟨hobl, hpc', _, hreg, hmem⟩ := hstep_ok s a hi hpc h5 h6 ha8 (by omega) hhi
    have hst := nu_steps idx 3 hb hin s hpc hobl
    rw [hsteps, hcyc] at hst
    refine ⟨r.toState s, hst, by rw [hpc', if_neg (by omega)], hreg, ?_, ?_⟩
    · intro x hxlo hxhi hx8
      have hxa : x = a := by omega
      subst hxa; unfold gm; rw [hmem, if_pos rfl]
    · intro w hw
      have := hw _ List.mem_cons_self; dsimp only at this
      rw [hmem, if_neg]
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)] at this; omega
  | succ m ih =>
    intro s a hi hpc h5 h6 ha8 heq hhi
    obtain ⟨hobl, hpc', h5', hreg1, hmem1⟩ := hstep_ok s a hi hpc h5 h6 ha8 (by omega) hhi
    have hst1 := nu_steps idx 3 hb hin s hpc hobl
    rw [hsteps, hcyc] at hst1
    set u := r.toState s
    have hpu : u.pc = nuP idx := by rw [hpc', if_pos (by omega)]
    obtain ⟨t, hst2, hpt, hreg2, hzr2, hout2⟩ := ih u (a + 8) hi hpu h5'
      ((hreg1 .x6 (by decide)).trans h6) (by omega) (by omega) hhi
    have hst12 : Steps emuSignImage s (3 * (m + 1 + 1)) (3 * (m + 1 + 1)) t := by
      have h := hst1.trans hst2
      rwa [show 3 + 3 * (m + 1) = 3 * (m + 1 + 1) by omega] at h
    refine ⟨t, hst12, hpt, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro x hxlo hxhi hx8
      by_cases hxa : x = a
      · subst hxa
        have hlt : x < 2 ^ 64 := by unfold VM_LO at hhi; omega
        unfold gm
        rw [hout2 _ (by intro rng hr; simp at hr; rw [bv_ofNat_toNat_of_lt hlt]; rcases hr with rfl; omega), hmem1, if_pos rfl]
      · exact hzr2 x (by omega) hxhi hx8
    · intro w hw
      have := hw _ List.mem_cons_self; dsimp only at this
      rw [hout2 w (by intro rng hr; simp at hr; rcases hr with rfl; omega), hmem1, if_neg]
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)] at this; omega

/-- One iteration of the fused descending zero loop (`[19..23]`): `addi t0,-8; sd zero,0(t0); bne t0,t1,S;
    lui t0,0x130 (only when t0 hits 0x5b8000); S: bne t0,s6,L`. -/
private theorem zf_iter (s : MachineState) (a : Nat) (hpc : s.pc = nuP 19)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (a + 8)) (h6 : s.getReg .x6 = 0x5b8000#64)
    (h22 : s.getReg .x22 = 0x110000#64)
    (hlo : 0x110000 ≤ a) (hhi : a + 8 ≤ 0x610000) (h8 : a % 8 = 0) :
    ∃ t k, Steps emuSignImage s k k t ∧ k = (if a = 0x5b8000 then 5 else 4) ∧
      t.pc = (if a = 0x110000 then nuP 24 else nuP 19) ∧
      t.getReg .x5 = (if a = 0x5b8000 then 0x130000#64 else BitVec.ofNat 64 a) ∧
      RegsPreserved [.x5] s t ∧
      ∀ w, t.getMem w = if w = BitVec.ofNat 64 a then 0#64 else s.getMem w := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have ha : s.getReg .x5 + 18446744073709551608#64 = BitVec.ofNat 64 a := by
    rw [h5, bv_sub_const (c := 8) (by omega) (by omega) (by decide)]; congr 1
  have sA := nu_steps 19 3 nuZA (by decide) s hpc (by
    simp only [Result.obligs, nuZA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha, BitVec.add_zero]
    exact ok_nat a 8 (by omega) (by omega))
  set u := nuZA.res.toState s with hu
  have ru : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have u5 : u.getReg .x5 = BitVec.ofNat 64 a := by
    simp only [hu, Result.toState_getReg, nuZA.res, RegFile.get, E.eval, BinOp.eval, ha]
  have um : ∀ w, u.getMem w = if w = BitVec.ofNat 64 a then 0#64 else s.getMem w := fun w => by
    simp only [hu, Result.toState_getMem, nuZA.res, memEval, Addr.eval, E.eval, BinOp.eval, ha, BitVec.add_zero]
  have u22 : u.getReg .x22 = 0x110000#64 := (ru .x22 (by decide)).trans h22
  have upc : u.pc = if a = 0x5b8000 then nuP 22 else nuP 23 := by
    simp only [hu, Result.toState_pc, nuZA.res, E.eval, BinOp.eval, CmpOp.eval, ha, h6, bne_iff_ne, ne_eq]
    by_cases hb : a = 0x5b8000
    · subst hb; simp only [if_pos rfl]; decide
    · rw [if_neg hb, if_pos (ofN_ne (a := a) (b := 0x5b8000) (by omega) (by omega) hb)]; decide
  -- the final `bne t0, s6` from a state at `nuP 23`
  have stepC : ∀ v : MachineState, v.pc = nuP 23 → v.getReg .x22 = 0x110000#64 →
      Steps emuSignImage v 1 1 (nuZC.res.toState v) ∧
      (nuZC.res.toState v).pc = (if v.getReg .x5 = 0x110000#64 then nuP 24 else nuP 19) ∧
      RegsPreserved [] v (nuZC.res.toState v) ∧ (∀ w, (nuZC.res.toState v).getMem w = v.getMem w) := by
    intro v hv h22v
    refine ⟨nu_steps 23 1 nuZC (by decide) v hv (by simp [Result.obligs, nuZC.res, Oblig.all]), ?_,
      SymState.regsPreserved rfl v _, SymState.memEq_of_nil rfl v _⟩
    simp only [Result.toState_pc, nuZC.res, E.eval, BinOp.eval, CmpOp.eval, h22v, bne_iff_ne, ne_eq]
    by_cases hb : v.getReg .x5 = 0x110000#64
    · rw [if_pos hb, if_neg (by rw [hb]; decide)]; decide
    · rw [if_neg hb, if_pos hb]; decide
  by_cases hb : a = 0x5b8000
  · -- hop: `lui t0, 0x130` then `bne`
    have upc' : u.pc = nuP 22 := by rw [upc, if_pos hb]
    have sB := nu_steps 22 1 nuZB (by decide) u upc' (by simp [Result.obligs, nuZB.res, Oblig.all])
    set v := nuZB.res.toState u with hv
    have rv : RegsPreserved [.x5] u v := SymState.regsPreserved rfl u _
    have vm : ∀ w, v.getMem w = u.getMem w := SymState.memEq_of_nil rfl u _
    have vpc : v.pc = nuP 23 := by simp only [hv, Result.toState_pc, nuZB.res, E.eval]; decide
    have v5 : v.getReg .x5 = 0x130000#64 := by simp only [hv, Result.toState_getReg, nuZB.res, RegFile.get, E.eval]
    obtain ⟨sC, cpc, rc, cm⟩ := stepC v vpc ((rv .x22 (by decide)).trans u22)
    refine ⟨_, 5, by simpa only [nuZA.res, nuZB.res] using (sA.trans sB).trans sC, by rw [if_pos hb], ?_, ?_,
      (ru.trans rv (fun _ h => h) (fun _ h => h)).trans rc (fun _ h => h) (by simp), fun w => by rw [cm, vm, um]⟩
    · rw [cpc, v5, if_neg (by decide), if_neg (by omega)]
    · rw [rc .x5 (by simp), v5, if_pos hb]
  · have upc' : u.pc = nuP 23 := by rw [upc, if_neg hb]
    obtain ⟨sC, cpc, rc, cm⟩ := stepC u upc' u22
    refine ⟨_, 4, by simpa only [nuZA.res] using sA.trans sC, by rw [if_neg hb], ?_, ?_,
      ru.trans rc (fun _ h => h) (by simp), fun w => by rw [cm, um]⟩
    · rw [cpc, u5]
      by_cases h0 : a = 0x110000
      · subst h0; simp
      · rw [if_neg (ofN_ne (a := a) (b := 0x110000) (by omega) (by omega) h0), if_neg h0]
    · rw [rc .x5 (by simp), u5, if_neg hb]

/-- Phase 2 of the fused loop: zero `[0x110000, 0x110000 + 8 (m + 1))` downwards, exit at `nuP 24`. -/
private theorem zf_phase2 : ∀ (m : Nat) (s : MachineState), m < 16384 → s.pc = nuP 19 →
    s.getReg .x5 = BitVec.ofNat 64 (0x110000 + 8 * (m + 1)) → s.getReg .x6 = 0x5b8000#64 →
    s.getReg .x22 = 0x110000#64 →
    ∃ t, Steps emuSignImage s (4 * (m + 1)) (4 * (m + 1)) t ∧ t.pc = nuP 24 ∧
      RegsPreserved [.x5] s t ∧ Zr t 0x110000 (0x110000 + 8 * (m + 1)) ∧
      MemEqOutside [(0x110000, 0x110000 + 8 * (m + 1))] s t := by
  intro m
  induction m with
  | zero =>
    intro s hm hpc h5 h6 h22
    obtain ⟨t, k, st, hk, tpc, -, rt, tm⟩ := zf_iter s 0x110000 hpc h5 h6 h22 (by decide) (by decide) (by decide)
    rw [if_neg (by decide)] at hk; subst hk
    refine ⟨t, st, by rw [tpc, if_pos rfl], rt, ?_, ?_⟩
    · intro x hxlo hxhi hx8
      have hxa : x = 0x110000 := by omega
      subst hxa; unfold gm; rw [tm, if_pos rfl]
    · intro w hw
      have := hw _ List.mem_cons_self; dsimp only at this
      rw [tm, if_neg]
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ m ih =>
    intro s hm hpc h5 h6 h22
    obtain ⟨u, k, st1, hk, upc, u5, ru, um⟩ := zf_iter s (0x110000 + 8 * (m + 1)) hpc
      (by rw [h5]; congr 1) h6 h22 (by omega) (by omega) (by omega)
    rw [if_neg (by omega)] at hk; subst hk
    rw [if_neg (by omega)] at upc u5
    obtain ⟨t, st2, tpc, rt, tz, tout⟩ := ih u (by omega) upc u5 ((ru .x6 (by decide)).trans h6) ((ru .x22 (by decide)).trans h22)
    refine ⟨t, by have h := st1.trans st2; rwa [show 4 + 4 * (m + 1) = 4 * (m + 1 + 1) by omega] at h,
      tpc, ru.trans rt (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro x hxlo hxhi hx8
      by_cases hxa : x = 0x110000 + 8 * (m + 1)
      · subst hxa
        unfold gm
        rw [tout _ (by intro rng hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl; omega), um, if_pos rfl]
      · exact tz x hxlo (by omega) hx8
    · intro w hw
      have := hw _ List.mem_cons_self; dsimp only at this
      rw [tout w (by intro rng hr; simp at hr; rcases hr with rfl; omega), um, if_neg]
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega

/-- Phase 1 of the fused loop: zero `[0x5b8000, 0x5b8000 + 8 (m + 1))` downwards, then hop `t0 := 0x130000`. -/
private theorem zf_phase1 : ∀ (m : Nat) (s : MachineState), m < 45056 → s.pc = nuP 19 →
    s.getReg .x5 = BitVec.ofNat 64 (0x5b8000 + 8 * (m + 1)) → s.getReg .x6 = 0x5b8000#64 →
    s.getReg .x22 = 0x110000#64 →
    ∃ t, Steps emuSignImage s (4 * (m + 1) + 1) (4 * (m + 1) + 1) t ∧ t.pc = nuP 19 ∧
      t.getReg .x5 = 0x130000#64 ∧
      RegsPreserved [.x5] s t ∧ Zr t 0x5b8000 (0x5b8000 + 8 * (m + 1)) ∧
      MemEqOutside [(0x5b8000, 0x5b8000 + 8 * (m + 1))] s t := by
  intro m
  induction m with
  | zero =>
    intro s hm hpc h5 h6 h22
    obtain ⟨t, k, st, hk, tpc, t5, rt, tm⟩ := zf_iter s 0x5b8000 hpc h5 h6 h22 (by decide) (by decide) (by decide)
    rw [if_pos rfl] at hk t5; subst hk
    refine ⟨t, st, by rw [tpc, if_neg (by decide)], t5, rt, ?_, ?_⟩
    · intro x hxlo hxhi hx8
      have hxa : x = 0x5b8000 := by omega
      subst hxa; unfold gm; rw [tm, if_pos rfl]
    · intro w hw
      have := hw _ List.mem_cons_self; dsimp only at this
      rw [tm, if_neg]
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ m ih =>
    intro s hm hpc h5 h6 h22
    obtain ⟨u, k, st1, hk, upc, u5, ru, um⟩ := zf_iter s (0x5b8000 + 8 * (m + 1)) hpc
      (by rw [h5]; congr 1) h6 h22 (by omega) (by omega) (by omega)
    rw [if_neg (by omega)] at hk; subst hk
    rw [if_neg (by omega)] at upc
    rw [if_neg (by omega)] at u5
    obtain ⟨t, st2, tpc, t5, rt, tz, tout⟩ := ih u (by omega) upc u5 ((ru .x6 (by decide)).trans h6) ((ru .x22 (by decide)).trans h22)
    refine ⟨t, by have h := st1.trans st2; rwa [show 4 + (4 * (m + 1) + 1) = 4 * (m + 1 + 1) + 1 by omega] at h,
      tpc, t5, ru.trans rt (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro x hxlo hxhi hx8
      by_cases hxa : x = 0x5b8000 + 8 * (m + 1)
      · subst hxa
        unfold gm
        rw [tout _ (by intro rng hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl; omega), um, if_pos rfl]
      · exact tz x hxlo (by omega) hx8
    · intro w hw
      have := hw _ List.mem_cons_self; dsimp only at this
      rw [tout w (by intro rng hr; simp at hr; rcases hr with rfl; omega), um, if_neg]
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega

/-- The fused zero loop (`[19..23]`): zeroes `[0x5b8000, 0x610000)` then `[0x110000, 0x130000)`. -/
private theorem nat_zero_fused (s : MachineState) (hpc : s.pc = nuP 19)
    (h5 : s.getReg .x5 = 0x610000#64) (h6 : s.getReg .x6 = 0x5b8000#64) (h22 : s.getReg .x22 = 0x110000#64) :
    ∃ t, Steps emuSignImage s 245761 245761 t ∧ t.pc = nuP 24 ∧
      RegsPreserved [.x5] s t ∧ Zr t 0x110000 0x130000 ∧ Zr t 0x5b8000 0x610000 ∧
      (∀ w : Word, (w.toNat < 0x110000 ∨ 0x130000 ≤ w.toNat) → (w.toNat < 0x5b8000 ∨ 0x610000 ≤ w.toNat) →
        t.getMem w = s.getMem w) := by
  obtain ⟨u, st1, upc, u5, ru, uz, uout⟩ := zf_phase1 45055 s (by decide) hpc (by rw [h5]) h6 h22
  obtain ⟨t, st2, tpc, rt, tz, tout⟩ := zf_phase2 16383 u (by decide) upc (by rw [u5])
    ((ru .x6 (by decide)).trans h6) ((ru .x22 (by decide)).trans h22)
  refine ⟨t, st1.trans st2, tpc, ru.trans rt (fun _ h => h) (fun _ h => h), tz, ?_, ?_⟩
  · intro x hxlo hxhi hx8
    unfold gm
    rw [tout _ (by intro rng hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl; omega)]
    exact uz x hxlo hxhi hx8
  · intro w h1 h2
    rw [tout w (by intro rng hr; simp at hr; rcases hr with rfl; omega), uout w (by intro rng hr; simp at hr; rcases hr with rfl; omega)]

/-- Native prologue (`NAT_CODE_ms_search_u[0..28]`) for retryable tables (`T.w 0 3 = 1#64`). -/
theorem nat_pro_emu {T : Tab} (hT : TabOK T) (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    (hfl : T.w 0 3 = 1#64) {s : MachineState}
    (hpc : s.pc = NAT_PC_ms_search_u)
    (huops : UopsAt s) (hcb0 : s.getMem SG_CB_REGS = 0#64)
    (hs1 : s.getReg .x9 = SG_VM_REGS) (hs4 : s.getReg .x20 = SG_PC_S4_BASE)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 T.tb)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 T.hp)
    (ha2 : s.getReg .x12 = T.x2)
    (hhead : T.w 0 0 = BitVec.ofNat 64 T.tip0 ∧ T.w 0 1 = BitVec.ofNat 64 T.R ∧
      T.w 0 2 = if T.few then 127#64 else 0#64)
    (htab : ∀ d < 2 + T.extra, ∀ k < 8, s.getMem (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) = T.w d k)
    (hinp : Staged T s) :
    ∃ t, Steps emuSignImage s 245782 245782 t ∧
      t.pc = nuP 26 ∧ Env T t ∧ AtJ T t 1 0 ∧ U1HostInv t ∧
      t.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC ∧
      t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb ∧
      Zr t 0x110000 0x130000 ∧ Zr t 0x5b8000 0x610000 ∧
      (∀ w : Word, SafeWord w →
        (∀ rng ∈ [(T.F, T.F + 112), (0x110000, 0x130000), (0x5b8000, 0x610000)],
          w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → t.getMem w = s.getMem w) ∧
      (∀ w : Word, ¬SafeWord w → (w.toNat < 0xfd9000 ∨ 0xfd9130 ≤ w.toNat) → t.getMem w = s.getMem w) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_HI = 0xfe0000 := by decide
  have hVL : VM_LO = 0xfd0000 := by decide
  have hF := hT.F
  have htb := hT.tb
  have htb_ne : ∀ o, o < 32 →
      BitVec.ofNat 64 (T.tb + o) ≠ 0xfd9118#64 ∧ BitVec.ofNat 64 (T.tb + o) ≠ 0xfd9128#64 ∧
      BitVec.ofNat 64 (T.tb + o) ≠ BitVec.ofNat 64 T.F ∧
      BitVec.ofNat 64 (T.tb + o) ≠ BitVec.ofNat 64 (T.F + 104) := by
    intro o ho
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      intro h; have h' := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at h'; simp only [BitVec.toNat_ofNat] at h'; omega)
  have ht24 : s.getMem (BitVec.ofNat 64 T.tb + 24#64) = 1#64 := by
    rw [ad8, show T.tb + 24 = T.tb + 64 * 0 + 8 * 3 by omega, htab 0 (by omega) 3 (by decide), hfl]
  -- 1. nuProA [0..7]
  have sA := nu_steps 0 8 nuProA (by decide) s (hpc.trans (by decide)) (by
    simp only [Result.obligs, nuProA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha0, ad8]
    exact ok_nat (T.tb + 24) 8 (by omega) (by omega))
  set s1 := nuProA.res.toState s
  have p1 : s1.pc = nuP 8 := by
    simp only [s1, Result.toState_pc, nuProA.res, E.eval, BinOp.eval, CmpOp.eval, ha0, ht24]; decide
  have r1_sp : s1.getReg .x2 = BitVec.ofNat 64 T.F := by
    change s.getReg .x2 + 18446744073709551472#64 = _
    rw [hsp, bv_sub_const (c := 144) (by omega) (by omega) (by decide), Nat.add_sub_cancel]
  have r1_7 : s1.getReg .x7 = SG_CB_EXIT_PC := by
    simp only [s1, Result.toState_getReg, nuProA.res, RegFile.get, E.eval]
  have r1_k : RegsPreserved [.x2, .x5, .x6, .x7] s s1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, s1.getMem a =
      if a = 0xfd9128#64 then SG_PC_S4_BASE
      else if a = 0xfd9118#64 then SG_VM_REGS
      else s.getMem a := fun a => by
    simp only [s1, Result.toState_getMem, nuProA.res, memEval, Addr.eval, E.eval, hs1, hs4]
  have h1_a0 : s1.getReg .x10 = BitVec.ofNat 64 T.tb := (r1_k .x10 (by decide)).trans ha0
  have h1_a1 : s1.getReg .x11 = BitVec.ofNat 64 T.hp := (r1_k .x11 (by decide)).trans ha1
  have h1_a2 : s1.getReg .x12 = T.x2 := (r1_k .x12 (by decide)).trans ha2
  -- 2a. nuProB0 [8..9]
  have sB0 := nu_steps 8 2 nuProB0 (by decide) s1 p1 (by
    simp only [Result.obligs, nuProB0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      r1_sp, BitVec.add_zero, ad8]
    exact ⟨ok_nat (T.F + 104) 8 (by omega) (by omega), ok_nat T.F 8 hF.1 (by omega)⟩)
  set s2a := nuProB0.res.toState s1
  have p2a : s2a.pc = nuP 10 := by simp only [s2a, Result.toState_pc, nuProB0.res, E.eval]; decide
  have r2a_k : RegsPreserved [] s1 s2a := SymState.regsPreserved rfl s1 _
  have m2a : ∀ a, s2a.getMem a =
      if a = BitVec.ofNat 64 (T.F + 104) then BitVec.ofNat 64 T.tb
      else if a = BitVec.ofNat 64 T.F then SG_CB_EXIT_PC
      else s1.getMem a := fun a => by
    simp only [s2a, Result.toState_getMem, nuProB0.res, memEval, Addr.eval, E.eval,
      r1_sp, r1_7, h1_a0, BitVec.add_zero, ad8]
  have h2a_a0 : s2a.getReg .x10 = BitVec.ofNat 64 T.tb := (r2a_k .x10 (by simp)).trans h1_a0
  have h2a_a1 : s2a.getReg .x11 = BitVec.ofNat 64 T.hp := (r2a_k .x11 (by simp)).trans h1_a1
  have h2a_a2 : s2a.getReg .x12 = T.x2 := (r2a_k .x12 (by simp)).trans h1_a2
  -- 2b. nuProB1 [10..18]
  have sB1 := nu_steps 10 9 nuProB1 (by decide) s2a p2a (by
    simp only [Result.obligs, nuProB1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      h2a_a0, BitVec.add_zero, ad8]
    exact ⟨ok_nat (T.tb + 16) 8 (by omega) (by omega),
           ok_nat (T.tb + 8) 8 (by omega) (by omega),
           ok_nat T.tb 8 htb.1 (by omega)⟩)
  set s2 := nuProB1.res.toState s2a
  have p2 : s2.pc = nuP 19 := by simp only [s2, Result.toState_pc, nuProB1.res, E.eval]; decide
  have m2 : ∀ a, s2.getMem a =
      if a = BitVec.ofNat 64 (T.F + 104) then BitVec.ofNat 64 T.tb
      else if a = BitVec.ofNat 64 T.F then SG_CB_EXIT_PC
      else s1.getMem a := fun a => (SymState.memEq_of_nil rfl s2a _ a).trans (m2a a)
  have h2_k : RegsPreserved [.x5, .x6, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s1 s2 :=
    r2a_k.trans (SymState.regsPreserved rfl s2a _) (by simp) (fun _ h => h)
  have h2_sp : s2.getReg .x2 = BitVec.ofNat 64 T.F := (h2_k .x2 (by decide)).trans r1_sp
  have h2_s1 : s2.getReg .x9 = BitVec.ofNat 64 T.tb := by
    simp only [s2, Result.toState_getReg, nuProB1.res, RegFile.get, E.eval, BinOp.eval, h2a_a0, BitVec.add_zero]
  have h2_s2 : s2.getReg .x18 = T.x2 := by
    simp only [s2, Result.toState_getReg, nuProB1.res, RegFile.get, E.eval, BinOp.eval, h2a_a2, BitVec.add_zero]
  have h2_s3 : s2.getReg .x19 = BitVec.ofNat 64 T.hp := by
    simp only [s2, Result.toState_getReg, nuProB1.res, RegFile.get, E.eval, BinOp.eval, h2a_a1, BitVec.add_zero]
  have h2_s4 : s2.getReg .x20 = BitVec.ofNat 64 T.tip0 := by
    have hne := htb_ne 0 (by decide)
    simp only [s2, Result.toState_getReg, nuProB1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      h2a_a0, BitVec.add_zero, Nat.add_zero] at hne ⊢
    rw [m2a, if_neg hne.2.2.2, if_neg hne.2.2.1, m1, if_neg hne.2.1, if_neg hne.1,
      show T.tb = T.tb + 64 * 0 + 8 * 0 by omega, htab 0 (by omega) 0 (by decide), hhead.1]
  have h2_s5 : s2.getReg .x21 = BitVec.ofNat 64 T.R := by
    have hne := htb_ne 8 (by decide)
    simp only [s2, Result.toState_getReg, nuProB1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h2a_a0, ad8] at hne ⊢
    rw [m2a, if_neg hne.2.2.2, if_neg hne.2.2.1, m1, if_neg hne.2.1, if_neg hne.1,
      show T.tb + 8 = T.tb + 64 * 0 + 8 * 1 by omega, htab 0 (by omega) 1 (by decide), hhead.2.1]
  have h2_s6 : s2.getReg .x22 = 0x110000#64 := by
    simp only [s2, Result.toState_getReg, nuProB1.res, RegFile.get, E.eval]
  have h2_s7 : s2.getReg .x23 = if T.few then 127#64 else 0#64 := by
    have hne := htb_ne 16 (by decide)
    simp only [s2, Result.toState_getReg, nuProB1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h2a_a0, ad8] at hne ⊢
    rw [m2a, if_neg hne.2.2.2, if_neg hne.2.2.1, m1, if_neg hne.2.1, if_neg hne.1,
      show T.tb + 16 = T.tb + 64 * 0 + 8 * 2 by omega, htab 0 (by omega) 2 (by decide), hhead.2.2]
  have h2_t0 : s2.getReg .x5 = 0x610000#64 := by
    simp only [s2, Result.toState_getReg, nuProB1.res, RegFile.get, E.eval]
  have h2_t1 : s2.getReg .x6 = 0x5b8000#64 := by
    simp only [s2, Result.toState_getReg, nuProB1.res, RegFile.get, E.eval]
  have sB := sB0.trans sB1
  -- 3. Fused zero loop: [0x5b8000, 0x610000) then [0x110000, 0x130000)
  obtain ⟨s5, st5, p5, r5_k, z3, z5, m35⟩ := nat_zero_fused s2 p2 h2_t0 h2_t1 h2_s6
  -- 6. nuProC [27..28] -> nuP 26
  have sC := nu_steps 24 2 nuProC (by decide) s5 p5 (by simp [Result.obligs, nuProC.res, Oblig.all])
  set s6 := nuProC.res.toState s5
  have p6 : s6.pc = nuP 26 := by simp only [s6, Result.toState_pc, nuProC.res, E.eval]; decide
  have r6_k : RegsPreserved [.x8, .x24] s5 s6 := SymState.regsPreserved rfl s5 _
  have m6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil rfl s5 _
  have r_keep : ∀ reg ∈ ([.x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] : List Reg),
      s6.getReg reg = s2.getReg reg := fun reg hr => by
    rw [r6_k reg (by revert hr; cases reg <;> decide),
        r5_k reg (by revert hr; cases reg <;> decide)]
  have hmem_comb : ∀ w : Word,
      (w.toNat < 0x110000 ∨ 0x130000 ≤ w.toNat) → (w.toNat < 0x5b8000 ∨ 0x610000 ≤ w.toNat) →
      s6.getMem w = s2.getMem w := fun w h1 h2 => by
    rw [m6, m35 w h1 h2]
  have hmem_safe : ∀ w : Word, SafeWord w →
      (∀ rng ∈ [(T.F, T.F + 112), (0x110000, 0x130000), (0x5b8000, 0x610000)],
        w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → s6.getMem w = s.getMem w := by
    intro w hw hnot
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hnot
    rw [hmem_comb w hnot.2.1 hnot.2.2, m2,
      if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hnot; omega),
      if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hnot; omega),
      m1,
      if_neg (by rintro rfl; unfold SafeWord at hw; simp only [BitVec.toNat_ofNat] at hw; omega),
      if_neg (by rintro rfl; unfold SafeWord at hw; simp only [BitVec.toNat_ofNat] at hw; omega)]
  have hmem_vm : ∀ w : Word, ¬SafeWord w → (w.toNat < 0xfd9000 ∨ 0xfd9130 ≤ w.toNat) →
      s6.getMem w = s.getMem w := by
    intro w hns hout
    unfold SafeWord at hns
    rw [hmem_comb w (by omega) (by omega), m2,
      if_neg (by rintro rfl; simp only [BitVec.toNat_ofNat] at hns; omega),
      if_neg (by rintro rfl; simp only [BitVec.toNat_ofNat] at hns; omega),
      m1,
      if_neg (by rintro rfl; simp only [BitVec.toNat_ofNat] at hout; omega),
      if_neg (by rintro rfl; simp only [BitVec.toNat_ofNat] at hout; omega)]
  have st_all : Steps emuSignImage s 245782 245782 s6 := by
    have h := ((sA.trans sB).trans st5).trans sC
    simpa only [nuProA.res, nuProB0.res, nuProB1.res, nuProC.res] using h
  refine ⟨s6, st_all,
    p6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem_safe, hmem_vm⟩
  · refine ⟨(r_keep .x2 (by decide)).trans h2_sp,
      (r_keep .x18 (by decide)).trans h2_s2,
      (r_keep .x19 (by decide)).trans h2_s3,
      (r_keep .x20 (by decide)).trans h2_s4,
      (r_keep .x21 (by decide)).trans h2_s5,
      (r_keep .x22 (by decide)).trans h2_s6,
      (r_keep .x23 (by decide)).trans h2_s7, ?_, ?_⟩
    · intro d hd k hk
      have hlt : T.tb + 64 * d + 8 * k < 2 ^ 64 := by omega
      have hsf : SafeWord (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) :=
        Or.inr (by rw [bv_ofNat_toNat_of_lt hlt]; omega)
      rw [hmem_safe _ hsf (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
          bv_ofNat_toNat_of_lt hlt]; omega)]
      exact htab d hd k hk
    · have hhp := hT.hp; have htip := hT.tip0
      exact hinp.frame hT fun a hlo hhi =>
        hmem_safe _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (show a < 2 ^ 64 by omega)]; omega)) (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            bv_ofNat_toNat_of_lt (show a < 2 ^ 64 by omega)]; omega)
  · refine ⟨(s6.getReg .x25).toNat, ⟨⟨?_, ?_⟩, ?_, by simp⟩, fun h => absurd rfl h⟩
    · simp only [s6, Result.toState_getReg, nuProC.res, RegFile.get, E.eval]
    · rw [r_keep .x9 (by decide), h2_s1]; unfold Tab.row; rw [show Nat.log2 1 = 0 by decide]; simp
    · simp only [s6, Result.toState_getReg, nuProC.res, RegFile.get, E.eval, BinOp.eval,
        r5_k .x22 (by decide), h2_s6]; rfl
  · refine ⟨fun idx u hidx hu => ?_, ?_, ?_, ?_⟩
    · have hlt : (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat < 0xfd9000 := by
        simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hns : ¬SafeWord (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) := by
        unfold SafeWord VM_LO VM_HI; simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact (hmem_vm _ hns (Or.inl hlt)).trans (huops idx u hidx hu)
    · rw [hmem_comb SG_CB_REGS (by decide) (by decide), m2,
        if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega),
        if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega),
        m1, if_neg (by decide), if_neg (by decide)]
      exact hcb0
    · rw [hmem_comb 0xfd9118#64 (by decide) (by decide), m2,
        if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega),
        if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega),
        m1]; rfl
    · rw [hmem_comb 0xfd9128#64 (by decide) (by decide), m2,
        if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega),
        if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega),
        m1]; rfl
  · rw [hmem_comb (BitVec.ofNat 64 T.F) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), m2,
      if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega),
      if_pos rfl]
  · rw [hmem_comb (BitVec.ofNat 64 (T.F + 104)) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), m2, if_pos rfl]
  · intro a halo hahi ha8
    unfold gm; rw [m6]; exact z3 a halo hahi ha8
  · intro a halo hahi ha8
    unfold gm; rw [m6]; exact z5 a halo hahi ha8

/-! ### 4. Core loop blocks: `chk`, `look`, `down`, `pop`, `jpre` -/

/-- Check node `i` (`[123..134]`): loads `s8 = Tab.sa i`, `s9 = *(s8) = n`;
    if `i ≥ T.tip0` branches to `nuP 65` (`4` steps);
    else if `n ≥ T.cap i` falls through to `NAT_PC_ms_u_fail` (`≤ 12` steps);
    else jumps to `nuP 26` (`≤ 12` steps). -/
theorem nat_chk_emu {T : Tab} (hT : TabOK T) (hno412 : T.tip0 ≠ 412)
    {s : MachineState} {i n : Nat} (hpc : s.pc = nuP 120) (hE : Env T s)
    (hi : T.Nd i) (hA : AtN T s i)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n)
    (hn16 : n < 2 ^ 16) :
    ∃ t k, k ≤ 12 ∧ Steps emuSignImage s k k t ∧
      AtS T t i n ∧
      t.pc = (if T.tip0 ≤ i then nuP 65 else if T.cap i ≤ n then NAT_PC_ms_u_fail else nuP 26) ∧
      RegsPreserved [.x5, .x6, .x17, .x24, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have htip := hT.tip0
  have hi1 : 2 ≤ i := hi.1
  have hi2 : i < 2 * T.tip0 := hi.2
  have hsa : s.getReg .x22 + (s.getReg .x8 <<< 5) = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1, bv_shl5 i (by omega), ad8]; rfl
  have s0 := nu_steps 120 4 nuChk0 (by decide) s hpc (by
    simp only [Result.obligs, nuChk0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, show (5#64 : Word).toNat % 64 = 5 from rfl, hsa]
    exact ok_nat (Tab.sa i) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega))
  set u1 := nuChk0.res.toState s
  have r1_k : RegsPreserved [.x5, .x24, .x25] s u1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have h1_s8 : u1.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) := by
    simp only [u1, Result.toState_getReg, nuChk0.res, RegFile.get, E.eval, BinOp.eval,
      show (5#64 : Word).toNat % 64 = 5 from rfl, hsa]
  have h1_s9 : u1.getReg .x25 = BitVec.ofNat 64 n := by
    simp only [u1, Result.toState_getReg, nuChk0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      BitVec.add_zero, show (5#64 : Word).toNat % 64 = 5 from rfl, hsa, hn]
  have h1_atS : AtS T u1 i n := ⟨⟨(r1_k .x8 (by decide)).trans hA.1, (r1_k .x9 (by decide)).trans hA.2⟩, h1_s8, h1_s9⟩
  have p1 : u1.pc = if T.tip0 ≤ i then nuP 65 else nuP 124 := by
    simp only [u1, Result.toState_pc, nuChk0.res, E.eval, CmpOp.eval, hA.1, hE.s4,
      BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not,
      bv_ofNat_toNat_of_lt (show i < 2 ^ 64 by omega),
      bv_ofNat_toNat_of_lt (show T.tip0 < 2 ^ 64 by omega)]
    by_cases hle : T.tip0 ≤ i
    · rw [if_pos (by omega), if_pos hle]; decide
    · rw [if_neg (by omega), if_neg hle]; decide
  by_cases hle : T.tip0 ≤ i
  · rw [if_pos hle] at p1
    exact ⟨u1, 4, by decide, s0, h1_atS, by rw [if_pos hle]; exact p1, r1_k.mono (by decide), m1⟩
  · rw [if_neg hle] at p1
    have hrow := hT.depth i hi
    have htb := hT.tb
    have hrow16_ok : accessValid (u1.getReg .x9 + 16#64) 8 = true := by
      rw [h1_atS.1.2, ad8]; exact ok_nat (T.row i + 16) 8 (by unfold Tab.row; omega) (by unfold Tab.row; omega)
    have hrow16_val : u1.getMem (u1.getReg .x9 + 16#64) = T.w i.log2 2 := by
      rw [m1, h1_atS.1.2, ad8]; exact rowW hT hE hi (k := 2) (by decide)
    have s1 := nu_steps 124 6 nuChk1 (by decide) u1 p1 (by
      simp only [Result.obligs, nuChk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact hrow16_ok)
    set u2 := nuChk1.res.toState u1
    have r2_k : RegsPreserved [.x5, .x6, .x17] u1 u2 := SymState.regsPreserved rfl u1 _
    have m2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (m1 a)
    have h2_t1 : u2.getReg .x6 = T.w i.log2 2 := by
      simp only [u2, Result.toState_getReg, nuChk1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hrow16_val]
    have hcond : ((u1.getReg .x20 + 18446744073709550624#64) |||
        ((u1.getReg .x8 + 18446744073709551120#64) >>> 4) = 0#64) ↔
        (T.tip0 = 992 ∧ 496 ≤ i ∧ i < 512) := by
      rw [r1_k .x20 (by decide), hE.s4, h1_atS.1.1]
      exact fix992_zero_iff htip.2 (by omega)
    have hcapW : T.capW i = BitVec.ofNat 64 (T.cap i) := (hT.cap i hi).1
    have hcap_lt : T.cap i < 2 ^ 16 := by
      have hr := (hT.cap i hi).2.2; unfold Tab.room at hr; rw [if_pos (by omega)] at hr; omega
    have hnp : ¬T.packed i := fun hp => hno412 hp.1
    obtain ⟨u3, k3, hk3, st3, p3, t1_eq, r3_k, m3⟩ :
        ∃ u3 k3, k3 ≤ 7 ∧ Steps emuSignImage u1 k3 k3 u3 ∧ u3.pc = nuP 131 ∧
          u3.getReg .x6 = BitVec.ofNat 64 (T.cap i) ∧
          RegsPreserved [.x5, .x6, .x17] u1 u3 ∧ ∀ a, u3.getMem a = s.getMem a := by
      by_cases h992 : T.tip0 = 992 ∧ 496 ≤ i ∧ i < 512
      · have p2 : u2.pc = nuP 130 := by
          simp only [u2, Result.toState_pc, nuChk1.res, E.eval, BinOp.eval, CmpOp.eval,
            show (4#64 : Word).toNat % 64 = 4 from rfl, bne_iff_ne, ne_eq, hcond.mpr h992, not_true_eq_false, ite_false]
          decide
        have s2 := nu_steps 130 1 nuChk1o (by decide) u2 p2 (by simp [Result.obligs, nuChk1o.res, Oblig.all])
        set u3 := nuChk1o.res.toState u2
        have ht1 : BitVec.ofNat 64 (T.cap i) = 9#64 := by
          rw [← hcapW]; unfold Tab.capW; rw [if_neg hnp, if_pos h992]; rfl
        refine ⟨u3, 7, le_rfl, s1.trans s2, by simp [u3, Result.toState_pc, nuChk1o.res, E.eval]; decide,
          by rw [ht1]; simp [u3, Result.toState_getReg, nuChk1o.res, RegFile.get, E.eval, BinOp.eval],
          r2_k.trans (SymState.regsPreserved (clob := [.x6]) rfl u2 _) (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m2 a)⟩
      · have p2 : u2.pc = nuP 131 := by
          have hne0 : ((u1.getReg .x20 + 18446744073709550624#64) |||
              ((u1.getReg .x8 + 18446744073709551120#64) >>> 4)) ≠ 0#64 := fun h => h992 (hcond.mp h)
          simp only [u2, Result.toState_pc, nuChk1.res, E.eval, BinOp.eval, CmpOp.eval,
            show (4#64 : Word).toNat % 64 = 4 from rfl, bne_iff_ne, ne_eq, hne0, not_false_eq_true, ite_true]
          decide
        have ht1 : T.w i.log2 2 = BitVec.ofNat 64 (T.cap i) := by
          rw [← hcapW]; unfold Tab.capW; rw [if_neg hnp, if_neg h992]
        exact ⟨u2, 6, by decide, s1, p2, h2_t1.trans ht1, r2_k, m2⟩
    have s4 := nu_steps 131 1 nuChk2 (by decide) u3 p3 (by simp [Result.obligs, nuChk2.res, Oblig.all])
    set u4 := nuChk2.res.toState u3
    have r4_k : RegsPreserved [] u3 u4 := SymState.regsPreserved rfl u3 _
    have r_all : RegsPreserved [.x5, .x6, .x17, .x24, .x25] s u4 :=
      (r1_k.trans r3_k (by decide) (by decide)).trans r4_k (fun _ h => h) (by simp)
    have u3_s9 : u3.getReg .x25 = BitVec.ofNat 64 n := (r3_k .x25 (by decide)).trans h1_s9
    have p4 : u4.pc = if T.cap i ≤ n then NAT_PC_ms_u_fail else nuP 26 := by
      simp only [u4, Result.toState_pc, nuChk2.res, E.eval, CmpOp.eval, u3_s9, t1_eq,
        BitVec.ult, decide_eq_true_eq,
        bv_ofNat_toNat_of_lt (show n < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show T.cap i < 2 ^ 64 by omega)]
      by_cases hge : T.cap i ≤ n
      · rw [if_neg (by omega), if_pos hge]; try decide
      · rw [if_pos (by omega), if_neg hge]; try decide
    refine ⟨u4, 4 + k3 + 1, by omega, (s0.trans st3).trans s4,
      ⟨⟨(r_all .x8 (by decide)).trans hA.1, (r_all .x9 (by decide)).trans hA.2⟩,
       (r4_k .x24 (by simp)).trans ((r3_k .x24 (by decide)).trans h1_s8),
       (r4_k .x25 (by simp)).trans u3_s9⟩,
      by rw [if_neg hle]; exact p4, r_all,
      fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (m3 a)⟩

/-- The two register values shared by descent and queue removal. -/
def QueueBits (s : MachineState) (i : Nat) : Prop :=
  s.getReg .x7 = s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) ∧
  s.getReg .x5 = (s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) &&& 1#64)

/-- Queue head check (`[29..32]`, 4 steps): if `*(sa i + 24) = 0` -> `nuP 117`, else -> `nuP 30`. -/
theorem nat_look_emu {T : Tab} (hT : TabOK T) {s : MachineState} {i n hd : Nat}
    (hpc : s.pc = nuP 26) (h1 : 1 ≤ i) (hi : i < T.tip0) (hA : AtS T s i n)
    (hhd : s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 hd) (hhd_lt : hd < 2 ^ 64) :
    ∃ t, Steps emuSignImage s 4 4 t ∧
      t.pc = (if hd = 0 then nuP 117 else nuP 30) ∧
      QueueBits t i ∧ AtS T t i n ∧ RegsPreserved [.x5, .x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have htip := hT.tip0
  have st := nu_steps 26 4 nuLook (by decide) s hpc (by
    simp only [Result.obligs, nuLook.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hA.2.1, ad8]
    exact ⟨ok_nat (Tab.sa i + 8) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega),
           ok_nat (Tab.sa i + 24) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega)⟩)
  set t := nuLook.res.toState s
  have rk : RegsPreserved [.x5, .x7] s t := SymState.regsPreserved rfl s _
  have mq : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have bq : QueueBits t i := by
    constructor <;> rw [mq] <;>
      simp only [t, Result.toState_getReg, nuLook.res, RegFile.get, E.eval, Addr.eval,
        BinOp.eval, hA.2.1, ad8]
  refine ⟨t, st, ?_, bq, ⟨⟨(rk .x8 (by decide)).trans hA.1.1, (rk .x9 (by decide)).trans hA.1.2⟩,
    (rk .x24 (by decide)).trans hA.2.1, (rk .x25 (by decide)).trans hA.2.2⟩,
    rk, SymState.memEq_of_nil rfl s _⟩
  simp only [t, Result.toState_pc, nuLook.res, E.eval, BinOp.eval, CmpOp.eval, hA.2.1, ad8, hhd, beq_iff_eq]
  by_cases h0 : hd = 0
  · subst h0; simp
  · rw [if_neg (ofN_ne hhd_lt (by decide) h0), if_neg h0]

/-- Descend to child `2 * i + st % 2` (`[120..122]`, 3 steps -> `nuP 120`). -/
theorem nat_down_emu {T : Tab} (hT : TabOK T) {s : MachineState} {i n st : Nat}
    (hpc : s.pc = nuP 117) (hb : QueueBits s i) (h1 : 1 ≤ i) (hi : i < T.tip0) (hA : AtS T s i n)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (hst_lt : st < 2 ^ 64) :
    ∃ t, Steps emuSignImage s 3 3 t ∧
      t.pc = nuP 120 ∧ AtN T t (2 * i + st % 2) ∧
      RegsPreserved [.x5, .x8, .x9] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have htip := hT.tip0
  have s0 := nu_steps 117 3 nuDown (by decide) s hpc (by simp [Result.obligs, nuDown.res, Oblig.all])
  set t := nuDown.res.toState s
  have rk : RegsPreserved [.x5, .x8, .x9] s t := SymState.regsPreserved rfl s _
  refine ⟨t, s0, by simp [t, Result.toState_pc, nuDown.res, E.eval]; decide, ⟨?_, ?_⟩,
    rk, SymState.memEq_of_nil rfl s _⟩
  · simp only [t, Result.toState_getReg, nuDown.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hA.1.1, hb.2, hst, bv_and1 st hst_lt, show (1#64 : Word).toNat % 64 = 1 from rfl, shl1, ad8]
  · simp only [t, Result.toState_getReg, nuDown.res, RegFile.get, E.eval, BinOp.eval, hA.1.2, ad8]
    rw [row_kid h1 (Nat.mod_lt _ (by decide))]

/-- Pop top pair `(l, r)` from `WaitAt` (`[33..39]`, `≤ 8` steps):
    if `i = 1` branches to `NAT_PC_u1_offers`, else falls into `nuP 37` with `a0 = l`, `a1 = r`. -/
theorem nat_pop_emu {T : Tab} (hT : TabOK T) {s : MachineState} {i n st x y : Nat}
    (hpc : s.pc = nuP 30 ∧ QueueBits s i) (h1 : 1 ≤ i) (hi : i < T.tip0) (hA : AtS T s i n)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (hst_lt : st < 2 ^ 64)
    (hx : s.getMem (BitVec.ofNat 64 (Tab.sa i + 16)) = BitVec.ofNat 64 x)
    (hy : s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (y + 1))
    (hy_lt : y + 1 < 2 ^ 64) :
    let p := prU st x y
    ∃ t k, k ≤ 8 ∧ Steps emuSignImage s k k t ∧
      t.pc = (if i = 1 then NAT_PC_u1_offers else nuP 37) ∧
      t.getReg .x10 = BitVec.ofNat 64 p.1 ∧ t.getReg .x11 = BitVec.ofNat 64 p.2 ∧
      t.getReg .x5 = BitVec.ofNat 64 (st % 2) ∧
      AtS T t i n ∧ RegsPreserved [.x5, .x6, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro p
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have htip := hT.tip0
  have s0 := nu_steps 30 3 nuPop0 (by decide) s hpc.1 (by
    simp only [Result.obligs, nuPop0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hA.2.1, ad8]
    exact ok_nat (Tab.sa i + 16) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega))
  set u1 := nuPop0.res.toState s
  have r1_k : RegsPreserved [.x10, .x11] s u1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have h1_10 : u1.getReg .x10 = BitVec.ofNat 64 x := by
    simp only [u1, Result.toState_getReg, nuPop0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hA.2.1, ad8, hx]
  have h1_11 : u1.getReg .x11 = BitVec.ofNat 64 y := by
    simp only [u1, Result.toState_getReg, nuPop0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hpc.2.1, hy]
    rw [bv_sub1 (by omega) hy_lt, Nat.add_sub_cancel]
  obtain ⟨u2, k2, hk2, st2, p2, h2_10, h2_11, r2_k, m2⟩ :
      ∃ u2 k2, k2 ≤ 3 ∧ Steps emuSignImage u1 k2 k2 u2 ∧ u2.pc = nuP 35 ∧
        u2.getReg .x10 = BitVec.ofNat 64 p.1 ∧ u2.getReg .x11 = BitVec.ofNat 64 p.2 ∧
        RegsPreserved [.x6, .x10, .x11] u1 u2 ∧ ∀ a, u2.getMem a = s.getMem a := by
    rcases Nat.mod_two_eq_zero_or_one st with hpar | hpar
    · have hp : p = (y, x) := by dsimp only [p, prU]; rw [if_neg (by omega)]
      have pu1 : u1.pc = nuP 33 := by
        simp only [u1, Result.toState_pc, nuPop0.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
          hpc.2.2, hst, bv_and1 st hst_lt, hpar, bne_iff_ne, ne_eq]; decide
      have sSw := nu_steps 33 2 nuPopSw (by decide) u1 pu1 (by simp [Result.obligs, nuPopSw.res, Oblig.all])
      set u2 := nuPopSw.res.toState u1
      refine ⟨u2, 2, by decide, sSw, by simp [u2, Result.toState_pc, nuPopSw.res, E.eval]; decide,
        by
          rw [hp]
          simp only [u2, Result.toState_getReg, nuPopSw.res, RegFile.get, E.eval, BinOp.eval,
            r1_k .x7 (by decide), hpc.2.1, hy]
          rw [bv_sub1 (by omega) hy_lt, Nat.add_sub_cancel],
        by rw [hp]; simp [u2, Result.toState_getReg, nuPopSw.res, RegFile.get, E.eval, BinOp.eval, h1_10],
        SymState.regsPreserved rfl u1 _, fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (m1 a)⟩
    · have hp : p = (x, y) := by dsimp only [p, prU]; rw [if_pos hpar]
      have pu1 : u1.pc = nuP 35 := by
        simp only [u1, Result.toState_pc, nuPop0.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
          hpc.2.2, hst, bv_and1 st hst_lt, hpar, bne_iff_ne, ne_eq]; decide
      exact ⟨u1, 0, by decide, Steps.refl u1, pu1, by rw [hp]; exact h1_10, by rw [hp]; exact h1_11,
        RegsPreserved.refl _ u1, m1⟩
  have s3 := nu_steps 35 2 nuPop1 (by decide) u2 p2 (by simp [Result.obligs, nuPop1.res, Oblig.all])
  set u3 := nuPop1.res.toState u2
  have r3_k : RegsPreserved [.x6] u2 u3 := SymState.regsPreserved rfl u2 _
  have r_all : RegsPreserved [.x5, .x6, .x10, .x11] s u3 :=
    (r1_k.trans r2_k (by decide) (by decide)).trans r3_k (fun _ h => h) (by decide)
  have u2_8 : u2.getReg .x8 = BitVec.ofNat 64 i := (r2_k .x8 (by decide)).trans ((r1_k .x8 (by decide)).trans hA.1.1)
  have p3 : u3.pc = if i = 1 then NAT_PC_u1_offers else nuP 37 := by
    simp only [u3, Result.toState_pc, nuPop1.res, E.eval, CmpOp.eval, u2_8, beq_iff_eq]
    by_cases hi1 : i = 1
    · subst hi1; decide
    · rw [if_neg (ofN_ne (by omega) (by decide) hi1), if_neg hi1]; decide
  refine ⟨u3, 3 + k2 + 2, by omega, (s0.trans st2).trans s3, p3,
    (r3_k .x10 (by decide)).trans h2_10, (r3_k .x11 (by decide)).trans h2_11,
    (r3_k .x5 (by decide)).trans ((r2_k .x5 (by decide)).trans ((r1_k .x5 (by decide)).trans
      (by rw [hpc.2.2, hst, bv_and1 st hst_lt]))),
    ⟨⟨(r_all .x8 (by decide)).trans hA.1.1, (r_all .x9 (by decide)).trans hA.1.2⟩,
     (r_all .x24 (by decide)).trans hA.2.1, (r_all .x25 (by decide)).trans hA.2.2⟩,
    r_all, fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m2 a)⟩

/-- Join preamble (`[40..51]` + `ms_kids_emu`, `≤ 31` steps, `≤ 36` cycles):
    stores `linkPair l r` at `T.F + 128`, computes child entry pointers `a0 = eb(2i)+24l`,
    `a1 = eb(2i+1)+24r`, advances `*(sa i + 24)` to `hd1 ps`, loads `a2 = *(a0)`,
    and branches to `nuP 49` if `T.few ∧ T.tip0 / 4 ≤ i`, else `nuP 52`. -/
theorem nat_jpre_emu {T : Tab} (hT : TabOK T) {s : MachineState}
    {i n st l r : Nat} {ps : List Nat} {esL esR : List PEnt}
    (hpc : s.pc = nuP 37) (hE : Env T s) (h2 : 2 ≤ i) (hi : i < T.tip0) (hA : AtS T s i n)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 r)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (st % 2))
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (hst_lt : st < 2 ^ 64)
    (hEL : EntsAt s (T.eb (2 * i)) esL) (hER : EntsAt s (T.eb (2 * i + 1)) esR)
    (hl : l < esL.length) (hr : r < esR.length)
    (hR1 : esL.length ≤ T.room (2 * i)) (hR2 : esR.length ≤ T.room (2 * i + 1))
    (hCh : Chain 32 s (T.eb (2 * i + st % 2)) ((if st % 2 = 1 then r else l) :: ps)) :
    ∃ t k cyc, k ≤ 31 ∧ cyc ≤ 36 ∧ Steps emuSignImage s k cyc t ∧
      t.pc = (if T.few ∧ T.tip0 / 4 ≤ i then nuP 49 else nuP 52) ∧
      t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * l) ∧
      t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * r) ∧
      t.getReg .x12 = nodeLo0 (esL.getD l default).v ∧
      t.getMem (BitVec.ofNat 64 (T.F + 128)) = linkPair l r ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (hd1 ps) ∧
      AtS T t i n ∧ RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x28, .x29] s t ∧
      MemEqOutside [(T.F + 128, T.F + 136), (Tab.sa i + 24, Tab.sa i + 32)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have htip := hT.tip0
  have hF := hT.F
  have hN0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have hN1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have heb0 := hT.eb (2 * i) hN0
  have heb1 := hT.eb (2 * i + 1) hN1
  have hl16 : l < 2 ^ 16 := lt_of_lt_of_le hl (hR1.trans (hT.cap _ hN0).2.2.le)
  have hr16 : r < 2 ^ 16 := lt_of_lt_of_le hr (hR2.trans (hT.cap _ hN1).2.2.le)
  -- 1. nuJPre0 [40..43] -> NAT_PC_ms_kids
  have s0 := nu_steps 37 4 nuJPre0 (by decide) s hpc (by
    simp only [Result.obligs, nuJPre0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hE.sp, ad8]
    exact ok_nat (T.F + 128) 8 (by omega) (by omega))
  set u1 := nuJPre0.res.toState s
  have p1 : u1.pc = NAT_PC_ms_kids := by simp only [u1, Result.toState_pc, nuJPre0.res, E.eval]
  have r1_k : RegsPreserved [.x1, .x6] s u1 := SymState.regsPreserved rfl s _
  have r1_ra : u1.getReg .x1 = nuP 41 := by simp only [u1, Result.toState_getReg, nuJPre0.res, RegFile.get, E.eval]; decide
  have m1 : ∀ a, u1.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then linkPair l r else s.getMem a := fun a => by
    simp only [u1, Result.toState_getMem, nuJPre0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      show (16#64 : Word).toNat % 64 = 16 from rfl, hE.sp, ad8, h10, h11]
    have hlp : (BitVec.ofNat 64 l ||| (BitVec.ofNat 64 r <<< 16)) = linkPair l r := by
      unfold linkPair; rw [bv_shl16 r (by omega)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : l < 2 ^ 64), Nat.mod_eq_of_lt (by omega : r * 2 ^ 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : l + 2 ^ 16 * r < 2 ^ 64),
        Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hl16, Nat.add_comm]
    rw [hlp]
  have hE1 : Env T u1 := Env.frameP hT hE (fun q hq => r1_k q (by revert hq; cases q <;> decide))
    fun a ha hscr _ => by
      rw [m1, if_neg]; intro heq
      have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this
      exact hscr (Or.inr ⟨by omega, by omega⟩)
  -- 2. ms_kids_emu (12 steps, 21 cycles -> nuP 41)
  obtain ⟨u2, st2, h2_10, h2_11, p2, r2_k, m2⟩ := ms_kids_emu hT p1 hE1 (by omega) hi
    ⟨(r1_k .x8 (by decide)).trans hA.1.1, (r1_k .x9 (by decide)).trans hA.1.2⟩
    ((r1_k .x10 (by decide)).trans h10) ((r1_k .x11 (by decide)).trans h11)
  rw [r1_ra] at p2
  have p2' : u2.pc = nuP 41 := p2.trans (by decide)
  have m12 : ∀ a, u2.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then linkPair l r else s.getMem a :=
    fun a => (m2 a).trans (m1 a)
  have h2_s8 : u2.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) :=
    (r2_k .x24 (by decide)).trans ((r1_k .x24 (by decide)).trans hA.2.1)
  have hne_sa : ∀ o < 32, BitVec.ofNat 64 (Tab.sa i + o) ≠ BitVec.ofNat 64 (T.F + 128) := fun o ho h => by
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold Tab.sa at this; omega
  -- 3. nuJPre1 [44..45] (+ optional [46]) -> nuP 44
  have ebL := heb0.2.2.2
  have ebR := heb1.2.2.2
  have s3 := nu_steps 41 2 nuJPre1 (by decide) u2 p2' (by
    simp only [Result.obligs, nuJPre1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2_11, ad8]
    repeat' apply And.intro
    all_goals first
      | exact ok_nat (T.eb (2 * i + 1) + 24 * r + 20) 2 (by omega) (by omega)
      | exact align8_nat (by omega) (by omega))
  set u3 := nuJPre1.res.toState u2
  have r3_k : RegsPreserved [.x5, .x6] u2 u3 := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have h2_5 : u2.getReg .x5 = BitVec.ofNat 64 (st % 2) :=
    (r2_k .x5 (by decide)).trans ((r1_k .x5 (by decide)).trans h5)
  obtain ⟨u4, k4, hk4, st4, p4, h4_t1, r4_k, m4⟩ :
      ∃ u4 k4, k4 ≤ 1 ∧ Steps emuSignImage u3 k4 k4 u4 ∧ u4.pc = nuP 44 ∧
        u4.getReg .x6 = (UnOp.ld .hu 4).eval
          (u2.getMem (BitVec.ofNat 64 (T.eb (2 * i + st % 2) + 24 * (if st % 2 = 1 then r else l)) + 16#64)) ∧
        RegsPreserved [.x6] u3 u4 ∧ ∀ a, u4.getMem a = u2.getMem a := by
    rcases Nat.mod_two_eq_zero_or_one st with hpar | hpar
    · have pu3 : u3.pc = nuP 43 := by
        simp only [u3, Result.toState_pc, nuJPre1.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
          h2_5, hpar, bne_iff_ne, ne_eq]; decide
      have s4 := nu_steps 43 1 nuJPre1a (by decide) u3 pu3 (by
        simp only [Result.obligs, nuJPre1a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          r3_k .x10 (by decide), h2_10, ad8]
        repeat' apply And.intro
        all_goals first
          | exact ok_nat (T.eb (2 * i) + 24 * l + 20) 2 (by omega) (by omega)
          | exact align8_nat (by omega) (by omega))
      set u4 := nuJPre1a.res.toState u3
      refine ⟨u4, 1, le_rfl, s4, by simp [u4, Result.toState_pc, nuJPre1a.res, E.eval]; decide, ?_,
        SymState.regsPreserved rfl u3 _, fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (m3 a)⟩
      simp [u4, Result.toState_getReg, nuJPre1a.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        r3_k .x10 (by decide), h2_10, hpar, m3]
    · have pu3 : u3.pc = nuP 44 := by
        simp only [u3, Result.toState_pc, nuJPre1.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
          h2_5, hpar, bne_iff_ne, ne_eq]; decide
      refine ⟨u3, 0, by decide, Steps.refl u3, pu3, ?_, RegsPreserved.refl _ u3, m3⟩
      simp [u3, Result.toState_getReg, nuJPre1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        h2_11, hpar]
  -- 4. nuJPre2 [47..49] stores the selected link and dispatches the join.
  set ch := 2 * i + st % 2
  set idx := if st % 2 = 1 then r else l
  have hch_eb : T.eb ch % 8 = 0 ∧ 0x190000 ≤ T.eb ch ∧ T.eb ch + 24 * idx + 24 ≤ srEntHi := by
    have h0 := heb0.2.2.2; have h1 := heb1.2.2.2
    rcases Nat.mod_two_eq_zero_or_one st with hpar | hpar
    · simp only [ch, idx, hpar, Nat.add_zero, zero_ne_one, ite_false]
      exact ⟨heb0.2.1, heb0.2.2.1, by omega⟩
    · simp only [ch, idx, hpar, ite_true]
      exact ⟨heb1.2.1, heb1.2.2.1, by omega⟩
  have h4_10 : u4.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * l) :=
    (r4_k .x10 (by decide)).trans ((r3_k .x10 (by decide)).trans h2_10)
  have h4_s8 : u4.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) :=
    (r4_k .x24 (by decide)).trans ((r3_k .x24 (by decide)).trans h2_s8)
  have h4_s7 : u4.getReg .x23 = if T.few then 127#64 else 0#64 :=
    (r4_k .x23 (by decide)).trans ((r3_k .x23 (by decide)).trans ((r2_k .x23 (by decide)).trans ((r1_k .x23 (by decide)).trans hE.s7)))
  have hne_eb : ∀ a, a < srEntHi → BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (T.F + 128) := fun a ha h => by
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  have hne_eb_sa : ∀ a, 0x190000 ≤ a → a < srEntHi → BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (Tab.sa i + 24) := fun a h1 h2 h => by
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold Tab.sa at this; omega
  have h4_hd : u4.getReg .x6 = BitVec.ofNat 64 (hd1 ps) := by
    rw [h4_t1, ad8, m12, if_neg (hne_eb _ (by omega)), lhu4_eq]
    have hfld : fld 32 s (T.eb ch) idx = hd1 ps := hCh.1
    unfold fld lw at hfld; rw [hfld]
  -- 4a. nuJPre2a stores the selected halfword in the queue.
  have s5a := nu_steps 44 1 nuJPre2a (by decide) u4 p4 (by
    simp only [Result.obligs, nuJPre2a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h4_s8, ad8]
    exact ok_nat (Tab.sa i + 24) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega))
  set u5a := nuJPre2a.res.toState u4
  have p5a : u5a.pc = nuP 45 := by simp only [u5a, Result.toState_pc, nuJPre2a.res, E.eval]; decide
  have r5a_k : RegsPreserved [.x6] u4 u5a := SymState.regsPreserved rfl u4 _
  have m5a : ∀ a, u5a.getMem a =
      if a = BitVec.ofNat 64 (Tab.sa i + 24) then BitVec.ofNat 64 (hd1 ps)
      else u2.getMem a := fun a => by
    simp only [u5a, Result.toState_getMem, nuJPre2a.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h4_s8, ad8, m4, h4_hd]
  have h5a_10 : u5a.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * l) := (r5a_k .x10 (by decide)).trans h4_10
  have h5a_s7 : u5a.getReg .x23 = if T.few then 127#64 else 0#64 := (r5a_k .x23 (by decide)).trans h4_s7
  -- 4b. nuJPre2b [48..49]: `ld a2, 0(a0); beq s7, zero, +24`
  have s5b := nu_steps 45 2 nuJPre2b (by decide) u5a p5a (by
    simp only [Result.obligs, nuJPre2b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      h5a_10, BitVec.add_zero]
    exact ok_nat (T.eb (2 * i) + 24 * l) 8 (by omega) (by omega))
  set u5 := nuJPre2b.res.toState u5a
  have s5 := s5a.trans s5b
  have r5_k : RegsPreserved [.x6, .x12] u4 u5 :=
    r5a_k.trans (SymState.regsPreserved (clob := [.x12]) rfl u5a _) (by decide) (by decide)
  have m5 : ∀ a, u5.getMem a =
      if a = BitVec.ofNat 64 (Tab.sa i + 24) then BitVec.ofNat 64 (hd1 ps)
      else u2.getMem a := fun a => (SymState.memEq_of_nil rfl u5a _ a).trans (m5a a)
  have h5_12 : u5.getReg .x12 = nodeLo0 (esL.getD l default).v := by
    simp only [u5, Result.toState_getReg, nuJPre2b.res, RegFile.get, E.eval, Addr.eval,
      h5a_10, BitVec.add_zero]
    rw [m5a, if_neg (hne_eb_sa _ (by omega) (by omega)), m12, if_neg (hne_eb _ (by omega))]
    exact (hEL l hl).1.1
  have r15_k : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x28, .x29] s u5 := fun q hq => by
    have h5 : q ∉ [Reg.x6, .x12] := by revert hq; cases q <;> decide
    have h4 : q ∉ [Reg.x6] := by revert hq; cases q <;> decide
    have h3 : q ∉ [Reg.x5, .x6] := by revert hq; cases q <;> decide
    have h2 : q ∉ [Reg.x6, .x10, .x11, .x28, .x29] := by revert hq; cases q <;> decide
    have h1 : q ∉ [Reg.x1, .x6] := by revert hq; cases q <;> decide
    exact (r5_k q h5).trans ((r4_k q h4).trans ((r3_k q h3).trans ((r2_k q h2).trans (r1_k q h1))))
  have m15_out : MemEqOutside [(T.F + 128, T.F + 136), (Tab.sa i + 24, Tab.sa i + 32)] s u5 := by
    intro a ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m5, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at ha; omega),
        m12, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]
  have h5_10 : u5.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * l) := (r5_k .x10 (by decide)).trans h4_10
  have h5_11 : u5.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * r) :=
    (r5_k .x11 (by decide)).trans ((r4_k .x11 (by decide)).trans ((r3_k .x11 (by decide)).trans h2_11))
  have h5_F128 : u5.getMem (BitVec.ofNat 64 (T.F + 128)) = linkPair l r := by
    rw [m5, if_neg (hne_sa 24 (by decide)).symm, m12, if_pos rfl]
  have h5_sa24 : u5.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (hd1 ps) := by
    rw [m5, if_pos rfl]
  by_cases hfew : T.few = true
  · have pu5 : u5.pc = nuP 47 := by
      simp only [u5, Result.toState_pc, nuJPre2b.res, E.eval, CmpOp.eval, h5a_s7, hfew, beq_iff_eq]; decide
    have s6 := nu_steps 47 2 nuJPre3 (by decide) u5 pu5 (by simp [Result.obligs, nuJPre3.res, Oblig.all])
    set u6 := nuJPre3.res.toState u5
    have r6_k : RegsPreserved [.x5] u5 u6 := SymState.regsPreserved rfl u5 _
    have m6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
    have h5_8 : u5.getReg .x8 = BitVec.ofNat 64 i := (r15_k .x8 (by decide)).trans hA.1.1
    have h5_20 : u5.getReg .x20 = BitVec.ofNat 64 T.tip0 := (r15_k .x20 (by decide)).trans hE.s4
    have hshr2 : BitVec.ofNat 64 T.tip0 >>> 2 = BitVec.ofNat 64 (T.tip0 / 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega : T.tip0 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : T.tip0 / 4 < 2 ^ 64)]
    have pu6 : u6.pc = if T.tip0 / 4 ≤ i then nuP 49 else nuP 52 := by
      simp only [u6, Result.toState_pc, nuJPre3.res, E.eval, BinOp.eval, CmpOp.eval,
        h5_8, h5_20, show (2#64 : Word).toNat % 64 = 2 from rfl, hshr2, BitVec.ult, decide_eq_true_eq,
        bv_ofNat_toNat_of_lt (show i < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show T.tip0 / 4 < 2 ^ 64 by omega)]
      by_cases hq : T.tip0 / 4 ≤ i
      · rw [if_neg (by omega), if_pos hq]; decide
      · rw [if_pos (by omega), if_neg hq]; decide
    refine ⟨u6, 4 + 12 + 2 + k4 + (1 + 2) + 2, 4 + 21 + 2 + k4 + (1 + 2) + 2, by omega, by omega,
      ((((s0.trans st2).trans s3).trans st4).trans s5).trans s6,
      by simp only [hfew, true_and]; exact pu6,
      (r6_k .x10 (by decide)).trans h5_10, (r6_k .x11 (by decide)).trans h5_11,
      (r6_k .x12 (by decide)).trans h5_12, (m6 _).trans h5_F128, (m6 _).trans h5_sa24,
      ⟨⟨(r6_k .x8 (by decide)).trans ((r15_k .x8 (by decide)).trans hA.1.1),
        (r6_k .x9 (by decide)).trans ((r15_k .x9 (by decide)).trans hA.1.2)⟩,
       (r6_k .x24 (by decide)).trans ((r15_k .x24 (by decide)).trans hA.2.1),
       (r6_k .x25 (by decide)).trans ((r15_k .x25 (by decide)).trans hA.2.2)⟩,
      r15_k.trans r6_k (fun _ h => h) (by decide), fun a ha => (m6 a).trans (m15_out a ha)⟩
  · have pu5 : u5.pc = nuP 52 := by
      simp only [u5, Result.toState_pc, nuJPre2b.res, E.eval, CmpOp.eval, h5a_s7, hfew, beq_iff_eq]; decide
    refine ⟨u5, 4 + 12 + 2 + k4 + (1 + 2), 4 + 21 + 2 + k4 + (1 + 2), by omega, by omega,
      (((s0.trans st2).trans s3).trans st4).trans s5,
      by simp only [hfew, false_and, ite_false]; exact pu5,
      h5_10, h5_11, h5_12, h5_F128, h5_sa24,
      ⟨⟨(r15_k .x8 (by decide)).trans hA.1.1, (r15_k .x9 (by decide)).trans hA.1.2⟩,
       (r15_k .x24 (by decide)).trans hA.2.1, (r15_k .x25 (by decide)).trans hA.2.2⟩,
      r15_k, m15_out⟩

/-! ### 5. Native hash join (`[55..67]`), F-join callback (`[52..54, 66..67]`), Leaf callback (`[68..69]`) -/

/-- Native hash join (`[55..67]`): calls `hashMergePacket_emu` + `houtNodem_emu`, loads `a2 = *(T.F+128)`
    (`linkPair l r`), and jumps to `nuP 67`. (`45` steps, `45 + ORACLE_QUERY_RISCV_CYCLES` cycles, `1` block, `1` call.) -/
theorem nat_hjoin_emu {T : Tab} (hT : TabOK T) {s : MachineState}
    {i n l r kind layer word1 idx1 idx2 step : Nat} {x y : Node}
    (hpc : s.pc = nuP 52) (hE : Env T s) (hi : T.Nd i) (hi_lt : i < T.tip0) (hA : AtS T s i n)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * l))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * r))
    (h12 : s.getReg .x12 = nodeLo0 x)
    (hloL : T.eb (2 * i) + 24 * l + 16 ≤ srEntHi)
    (hloR : T.eb (2 * i + 1) + 24 * r + 16 ≤ srEntHi)
    (hx1 : s.getMem (BitVec.ofNat 64 (T.eb (2 * i) + 24 * l + 8)) = nodeLo1 x)
    (hxb : nodeHiBit x = 0)
    (hy0 : s.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * r)) = nodeLo0 y)
    (hy1 : s.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * r + 8)) = nodeLo1 y)
    (hyb : nodeHiBit y = 0)
    (hhd : T.hdJ i = packHdr0 0 kind layer idx1 idx2 step 0)
    (hw1 : T.x2 = BitVec.ofNat 64 word1)
    (hpair : s.getMem (BitVec.ofNat 64 (T.F + 128)) = linkPair l r) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [x, y]
    SimRun emuSignImage s (hQuery q) 45 (fun t ans c =>
      c.steps ≤ 45 ∧ c.cycles ≤ 45 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1 ∧
      t.pc = nuP 67 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = linkPair l r ∧
      AtS T t i n ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t) := by
  intro q
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := hT.F
  have htb := hT.tb
  have hi1 : 2 ≤ i := hi.1
  have hN0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have hN1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have hdepth := hT.depth i hi
  have heb0 := hT.eb (2 * i) hN0
  have heb1 := hT.eb (2 * i + 1) hN1
  -- 1. nuHJoin0 [55..64] -> NAT_PC_hash_merge_m
  have s0 := nu_steps 52 10 nuHJoin0 (by decide) s hpc (by
    simp only [Result.obligs, nuHJoin0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      h10, h11, hA.1.2, ad8, BitVec.add_zero]
    exact ⟨ok_nat (T.row i + 48) 8 (by unfold Tab.row; omega) (by unfold Tab.row; omega),
           ok_nat (T.eb (2 * i + 1) + 24 * r + 8) 8 (by omega) (by omega),
           ok_nat (T.eb (2 * i + 1) + 24 * r) 8 (by omega) (by omega),
           ok_nat (T.eb (2 * i) + 24 * l + 8) 8 (by omega) (by omega)⟩)
  set u1 := nuHJoin0.res.toState s
  have r1_k : RegsPreserved [.x1, .x5, .x10, .x11, .x13, .x14, .x15, .x16, .x17] s u1 :=
    SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : u1.pc = NAT_PC_hash_merge_m := by simp only [u1, Result.toState_pc, nuHJoin0.res, E.eval]
  have r1_ra : u1.getReg .x1 = nuP 62 := by simp only [u1, Result.toState_getReg, nuHJoin0.res, RegFile.get, E.eval]; decide
  have h1_10 : u1.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0 := by
    simp only [u1, Result.toState_getReg, nuHJoin0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hA.1.1, hA.1.2, ad8, rowW hT hE hi (k := 6) (by decide)]
    exact hhd
  have h1_11 : u1.getReg .x11 = BitVec.ofNat 64 word1 := by
    simp only [u1, Result.toState_getReg, nuHJoin0.res, RegFile.get, E.eval, BinOp.eval, hE.s2, BitVec.add_zero, hw1]
  have h1_12 : u1.getReg .x12 = nodeLo0 x := (r1_k .x12 (by decide)).trans h12
  have h1_13 : u1.getReg .x13 = nodeLo1 x := by
    simp only [u1, Result.toState_getReg, nuHJoin0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h10, ad8, hx1]
  have h1_14 : u1.getReg .x14 = BitVec.ofNat 64 (nodeHiBit x) := by
    rw [hxb]; simp [u1, Result.toState_getReg, nuHJoin0.res, RegFile.get, E.eval, BinOp.eval]
  have h1_15 : u1.getReg .x15 = nodeLo0 y := by
    simp only [u1, Result.toState_getReg, nuHJoin0.res, RegFile.get, E.eval, Addr.eval, h11, BitVec.add_zero, hy0]
  have h1_16 : u1.getReg .x16 = nodeLo1 y := by
    simp only [u1, Result.toState_getReg, nuHJoin0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h11, ad8, hy1]
  have h1_17 : u1.getReg .x17 = BitVec.ofNat 64 (nodeHiBit y) := by
    rw [hyb]; simp [u1, Result.toState_getReg, nuHJoin0.res, RegFile.get, E.eval, BinOp.eval]
  -- 2. hashMergePacket_emu (18 steps, 17 + ORACLE_QUERY_RISCV_CYCLES cycles, 1 block)
  have hm := (hashMergePacket_emu u1 p1 kind layer word1 idx1 idx2 step x y
    h1_10 h1_11 h1_12 h1_13 h1_14 h1_15 h1_16 h1_17).toSimRun
  -- 3. Compose nuHJoin1 [65] + houtNodem_emu (11 steps, 14 cyc) + nuJPost [66..67] (2 steps)
  have hcomb := SimRun.steps_then s0 (hm.then_steps_var (M := 14)
      (Q := fun t ans c =>
        c.steps ≤ 35 ∧ c.cycles ≤ 35 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1 ∧
        t.pc = nuP 67 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧ t.getReg .x12 = linkPair l r ∧
        AtS T t i n ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
        MemEqOutside [(0x1000, 0x1060)] s t)
      fun u2 ans c1 ⟨p2, w0, w8, w16, _, r2_k, m2, _, _, _, r2_12, _, hc1⟩ _ => by
    rw [r1_ra] at p2
    have p2' : u2.pc = nuP 62 := p2.trans (by decide)
    have s1 := nu_steps 62 1 nuHJoin1 (by decide) u2 p2' (by simp [Result.obligs, nuHJoin1.res, Oblig.all])
    set u3 := nuHJoin1.res.toState u2
    have r3_k : RegsPreserved [.x1] u2 u3 := SymState.regsPreserved rfl u2 _
    have m3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
    have p3 : u3.pc = NAT_PC_hout_nodem := by simp only [u3, Result.toState_pc, nuHJoin1.res, E.eval]
    have r3_ra : u3.getReg .x1 = nuP 63 := by simp only [u3, Result.toState_getReg, nuHJoin1.res, RegFile.get, E.eval]; decide
    obtain ⟨u4, st4, p4, h4_10, h4_11, _, r4_k, m4⟩ := houtNodem_emu u3 p3 ans
      ((r3_k .x12 (by decide)).trans r2_12) ((m3 _).trans w0) ((m3 _).trans w8) ((m3 _).trans w16)
    rw [r3_ra] at p4
    have p4' : u4.pc = nuP 63 := p4.trans (by decide)
    have h4_sp : u4.getReg .x2 = BitVec.ofNat 64 T.F :=
      (r4_k .x2 (by decide)).trans ((r3_k .x2 (by decide)).trans ((r2_k .x2 (by decide)).trans ((r1_k .x2 (by decide)).trans hE.sp)))
    have m24 : MemEqOutside [(0x1000, 0x1060)] s u4 := fun a ha =>
      (m4 a).trans ((m3 a).trans ((m2 a (by simpa [hashBufRange] using ha)).trans (m1 a)))
    have s5 := nu_steps 63 2 nuJPost (by decide) u4 p4' (by
      simp only [Result.obligs, nuJPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h4_sp, ad8]
      exact ok_nat (T.F + 128) 8 (by omega) (by omega))
    set u5 := nuJPost.res.toState u4
    have r5_k : RegsPreserved [.x12] u4 u5 := SymState.regsPreserved rfl u4 _
    have m5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
    have r_all : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s u5 := fun q hq => by
      have h5 : q ∉ [Reg.x12] := by revert hq; cases q <;> decide
      have h4 : q ∉ houtNodeC1Clob := by revert hq; cases q <;> decide
      have h3 : q ∉ [Reg.x1] := by revert hq; cases q <;> decide
      have h2 : q ∉ hashMergeMClob := by revert hq; cases q <;> decide
      have h1 : q ∉ [Reg.x1, .x5, .x10, .x11, .x13, .x14, .x15, .x16, .x17] := by revert hq; cases q <;> decide
      exact (r5_k q h5).trans ((r4_k q h4).trans ((r3_k q h3).trans ((r2_k q h2).trans (r1_k q h1))))
    have h5_12 : u5.getReg .x12 = linkPair l r := by
      simp only [u5, Result.toState_getReg, nuJPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h4_sp, ad8]
      rw [m24 _ (by intro rng hr; simp at hr; rcases hr with rfl; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hpair
    refine ⟨14, 17, u5, le_rfl, (s1.trans st4.toSteps).trans s5,
      by simp [hc1, ExecCost.add], by simp [hc1, ExecCost.add]; omega,
      by simp [hc1, ExecCost.add], by simp [hc1, ExecCost.add],
      by simp [u5, Result.toState_pc, nuJPost.res, E.eval]; decide,
      (r5_k .x10 (by decide)).trans h4_10, (r5_k .x11 (by decide)).trans h4_11, h5_12,
      ⟨⟨(r_all .x8 (by decide)).trans hA.1.1, (r_all .x9 (by decide)).trans hA.1.2⟩,
       (r_all .x24 (by decide)).trans hA.2.1, (r_all .x25 (by decide)).trans hA.2.2⟩,
      r_all, fun a ha => (m5 a).trans (m24 a ha)⟩)
  have hs0c : nuHJoin0.res.steps = 10 ∧ nuHJoin0.res.cycles = 10 := by decide
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨c0, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, _, rfl⟩ _
  exact ⟨by simp only [ExecCost.add, hs0c.1]; omega,
    by simp only [ExecCost.add, hs0c.2]; omega,
    by simp only [ExecCost.add, h3],
    by simp only [ExecCost.add, h4], h5, h6, h7, h8, h9, h10, h11⟩

/-- F-join callback (`[52..54, 66..67]`): enters cold VM at `ep = 0x47c0#64` via `cb_ret_bridge`,
    restores `a2 = *(T.F+128)` (`linkPair l r`), and jumps to `nuP 67`. Overhead: `≤ 74` steps/cyc. -/
theorem nat_fjoin_cb {T : Tab} (hT : TabOK T) {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {s : MachineState} {l r : Nat}
    (hpc : s.pc = nuP 49) (hInv : U1HostInv s) (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F)
    (hF_hi : VM_HI ≤ T.F)
    (hrun : HybRunAt SG_CB_REGS (cbGuestInitAt ((nuFJoin.res.toState s)) 0x47c0#64) ideal m
      (fun g1 a c => g1.pc = CB_RET_SLOT ∧ g1.getReg .x2 = BitVec.ofNat 64 T.F ∧
        g1.getMem (BitVec.ofNat 64 (T.F + 128)) = linkPair l r ∧ P g1 a c)) :
    SimRun emuSignImage s ideal (m + 74) (fun t a c =>
      ∃ g1 c_in, P g1 a c_in ∧
        c.steps ≤ c_in.steps + 74 ∧ c.cycles ≤ c_in.cycles + 74 ∧
        c.blocks = c_in.blocks ∧ c.calls = c_in.calls ∧
        t.pc = nuP 67 ∧ U1HostInv t ∧
        t.getReg .x10 = g1.getReg .x10 ∧ t.getReg .x11 = g1.getReg .x11 ∧
        t.getReg .x12 = linkPair l r ∧
        (∀ reg ∈ cbOutRegs, reg ≠ .x12 → t.getReg reg = g1.getReg reg) ∧
        (∀ reg ∈ cbKeepOutRegs, t.getReg reg = s.getReg reg) ∧
        (∀ w : Word, SafeWord w → t.getMem w = g1.getMem w) ∧
        HostVmKeep s t ∧ t.getMem SG_CB_REGS = 0#64) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := hT.F
  have s0 := nu_steps 49 2 nuFJoin (by decide) s hpc (by simp [Result.obligs, nuFJoin.res, Oblig.all])
  set u1 := nuFJoin.res.toState s
  have p1 : u1.pc = NAT_PC_vm_cb_enter := by simp only [u1, Result.toState_pc, nuFJoin.res, E.eval]
  have r1_ra : u1.getReg .x1 = nuP 51 := by simp only [u1, Result.toState_getReg, nuFJoin.res, RegFile.get, E.eval]; decide
  have r1_t0 : u1.getReg .x5 = 1520#64 := by simp only [u1, Result.toState_getReg, nuFJoin.res, RegFile.get, E.eval]
  have r1_k : RegsPreserved [.x1, .x5] s u1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hrun' : HybRunAt SG_CB_REGS (cbGuestInitAt u1 0x47c0#64) ideal m
      (fun g1 a c => g1.pc = CB_RET_SLOT ∧
        (g1.getReg .x2 = BitVec.ofNat 64 T.F ∧ g1.getMem (BitVec.ofNat 64 (T.F + 128)) = linkPair l r ∧ P g1 a c)) :=
    hrun.conseq le_rfl fun g1 a c ⟨hp, hsp1, hlp1, hP⟩ _ => ⟨hp, hsp1, hlp1, hP⟩
  have hbr := cb_ret_bridge (h := u1) (ep := 0x47c0#64) p1 (by rw [r1_t0]; decide)
    (fun idx u hi hu => (m1 _).trans (hInv.uops idx u hi hu))
    ((m1 _).trans hInv.cb0) ((m1 _).trans hInv.s4Base) hrun'
  have hbr2 := hbr.then_steps_var (M := 3)
      (Q := fun t a c =>
        ∃ g1 c_in, P g1 a c_in ∧
          c.steps ≤ c_in.steps + 72 ∧ c.cycles ≤ c_in.cycles + 72 ∧
          c.blocks = c_in.blocks ∧ c.calls = c_in.calls ∧
          t.pc = nuP 67 ∧ U1HostInv t ∧
          t.getReg .x10 = g1.getReg .x10 ∧ t.getReg .x11 = g1.getReg .x11 ∧
          t.getReg .x12 = linkPair l r ∧
          (∀ reg ∈ cbOutRegs, reg ≠ .x12 → t.getReg reg = g1.getReg reg) ∧
          (∀ reg ∈ cbKeepOutRegs, t.getReg reg = s.getReg reg) ∧
          (∀ w : Word, SafeWord w → t.getMem w = g1.getMem w) ∧
          HostVmKeep s t ∧ t.getMem SG_CB_REGS = 0#64)
      fun u2 a c
      ⟨g1, c_in, ⟨hsp1, hlp1, hP⟩, hcs, hcc, hcb, hcl, p2, hout, hkeep, hsafe, hvm, hcb0⟩ _ => by
    rw [r1_ra] at p2
    have p2' : u2.pc = nuP 51 := p2.trans (by decide)
    have s1 := nu_steps 51 1 nuFJmp (by decide) u2 p2' (by simp [Result.obligs, nuFJmp.res, Oblig.all])
    set u3 := nuFJmp.res.toState u2
    have p3 : u3.pc = nuP 63 := by simp only [u3, Result.toState_pc, nuFJmp.res, E.eval]; decide
    have r3_k : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
    have m3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
    have h3_sp : u3.getReg .x2 = BitVec.ofNat 64 T.F := (r3_k .x2 (by simp)).trans ((hout .x2 (by decide)).trans hsp1)
    have s2 := nu_steps 63 2 nuJPost (by decide) u3 p3 (by
      simp only [Result.obligs, nuJPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3_sp, ad8]
      exact ok_nat (T.F + 128) 8 (by omega) (by omega))
    set u4 := nuJPost.res.toState u3
    have r4_k : RegsPreserved [.x12] u3 u4 := SymState.regsPreserved rfl u3 _
    have m4 : ∀ a, u4.getMem a = u2.getMem a := fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (m3 a)
    have hF128_sf : SafeWord (BitVec.ofNat 64 (T.F + 128)) :=
      Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have h4_12 : u4.getReg .x12 = linkPair l r := by
      simp only [u4, Result.toState_getReg, nuJPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h3_sp, ad8]
      rw [m3, hsafe _ hF128_sf, hlp1]
    have hvm_all : HostVmKeep s u4 := fun w hns ho => (m4 w).trans ((hvm w hns ho).trans (m1 w))
    refine ⟨3, 3, u4, le_rfl, s1.trans s2, ⟨g1, c_in, hP,
      by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
      by simp [ExecCost.add, hcb], by simp [ExecCost.add, hcl],
      by simp [u4, Result.toState_pc, nuJPost.res, E.eval]; decide,
      hInv.keep hvm_all ((m4 _).trans hcb0),
      (r4_k .x10 (by decide)).trans ((r3_k .x10 (by simp)).trans (hout .x10 (by decide))),
      (r4_k .x11 (by decide)).trans ((r3_k .x11 (by simp)).trans (hout .x11 (by decide))),
      h4_12,
      fun reg hreg hne => (r4_k reg (by simp [hne])).trans ((r3_k reg (by simp)).trans (hout reg hreg)),
      fun reg hreg => (r4_k reg (by revert hreg; cases reg <;> decide)).trans
        ((r3_k reg (by simp)).trans ((hkeep reg hreg).trans (r1_k reg (by revert hreg; cases reg <;> decide)))),
      fun w hw => (m4 w).trans (hsafe w hw), hvm_all, (m4 _).trans hcb0⟩⟩
  have hs0c : nuFJoin.res.steps = 2 ∧ nuFJoin.res.cycles = 2 := by decide
  refine (SimRun.steps_then s0 hbr2).conseq (by omega) ?_
  rintro t a c ⟨c0, ⟨g1, c_in, hP, hcs, hcc, hcb, hcl, hrest⟩, _, rfl⟩ _
  exact ⟨g1, c_in, hP, by simp [ExecCost.add, hs0c.1]; omega, by simp [ExecCost.add, hs0c.2]; omega,
    by simp [ExecCost.add, hcb], by simp [ExecCost.add, hcl], hrest⟩

/-- Leaf check + callback (`[68..69]`):
    - If `T.R ≤ n`, exits to `NAT_PC_ms_u_fail` (`1` step).
    - If `n < T.R`, calls `cb_ms_htip` -> `cb_ret_bridge` at `ep = SG_PC_ms_htip` -> returns to `nuP 67` (`m + 72` steps). -/
theorem nat_leaf_fail_emu {T : Tab} (hT : TabOK T) {s : MachineState} {n : Nat}
    (hpc : s.pc = nuP 65) (hE : Env T s) (h25 : s.getReg .x25 = BitVec.ofNat 64 n)
    (hn16 : n < 2 ^ 16) (hge : T.R ≤ n) :
    ∃ t, Steps emuSignImage s 1 1 t ∧ t.pc = NAT_PC_ms_u_fail ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := hT.R
  have s0 := nu_steps 65 1 nuLeaf0 (by decide) s hpc (by simp [Result.obligs, nuLeaf0.res, Oblig.all])
  set t := nuLeaf0.res.toState s
  refine ⟨t, s0, ?_, fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp),
    SymState.memEq_of_nil rfl s _⟩
  simp only [t, Result.toState_pc, nuLeaf0.res, E.eval, CmpOp.eval, h25, hE.s5,
    BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not,
    bv_ofNat_toNat_of_lt (show n < 2 ^ 64 by omega),
    bv_ofNat_toNat_of_lt (show T.R < 2 ^ 64 by omega), if_pos (show ¬n < T.R by omega)]

theorem nat_leaf_cb {T : Tab} (hT : TabOK T) {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {s : MachineState} {n : Nat}
    (hpc : s.pc = nuP 65) (hInv : U1HostInv s) (hE : Env T s)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 n) (hlt : n < T.R)
    (hrun : HybRunAt SG_CB_REGS
      (cbGuestInitAt (nuCbTip.res.toState (nuLeaf1.res.toState (nuLeaf0.res.toState s))) SG_PC_ms_htip)
      ideal m (fun g1 a c => g1.pc = CB_RET_SLOT ∧ P g1 a c)) :
    SimRun emuSignImage s ideal (m + 73) (fun t a c =>
      ∃ g1 c_in, P g1 a c_in ∧
        c.steps ≤ c_in.steps + 73 ∧ c.cycles ≤ c_in.cycles + 73 ∧
        c.blocks = c_in.blocks ∧ c.calls = c_in.calls ∧
        t.pc = nuP 67 ∧ U1HostInv t ∧
        (∀ reg ∈ cbOutRegs, t.getReg reg = g1.getReg reg) ∧
        (∀ reg ∈ cbKeepOutRegs, t.getReg reg = s.getReg reg) ∧
        (∀ w : Word, SafeWord w → t.getMem w = g1.getMem w) ∧
        HostVmKeep s t ∧ t.getMem SG_CB_REGS = 0#64) := by
  have hR := hT.R
  have s0 := nu_steps 65 1 nuLeaf0 (by decide) s hpc (by simp [Result.obligs, nuLeaf0.res, Oblig.all])
  set u1 := nuLeaf0.res.toState s
  have p1 : u1.pc = nuP 66 := by
    simp only [u1, Result.toState_pc, nuLeaf0.res, E.eval, CmpOp.eval, h25, hE.s5,
      BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not,
      bv_ofNat_toNat_of_lt (show n < 2 ^ 64 by omega),
      bv_ofNat_toNat_of_lt (show T.R < 2 ^ 64 by omega), if_neg (show ¬¬n < T.R by omega)]; decide
  have r1_k : RegsPreserved [] s u1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have s1 := nu_steps 66 1 nuLeaf1 (by decide) u1 p1 (by simp [Result.obligs, nuLeaf1.res, Oblig.all])
  set u2 := nuLeaf1.res.toState u1
  have p2 : u2.pc = NAT_PC_cb_ms_htip := by simp only [u2, Result.toState_pc, nuLeaf1.res, E.eval]
  have r2_ra : u2.getReg .x1 = nuP 67 := by simp only [u2, Result.toState_getReg, nuLeaf1.res, RegFile.get, E.eval]; decide
  have r2_k : RegsPreserved [.x1] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (m1 a)
  have s2 := symRun_sound nuCbTip codeAt_NAT_cb_ms_htip u2 p2 (by simp [Result.obligs, nuCbTip.res, Oblig.all])
  set u3 := nuCbTip.res.toState u2
  have p3 : u3.pc = NAT_PC_vm_cb_enter := by simp only [u3, Result.toState_pc, nuCbTip.res, E.eval]
  have r3_t0 : u3.getReg .x5 = 18446744073709550186#64 := by simp only [u3, Result.toState_getReg, nuCbTip.res, RegFile.get, E.eval]
  have r3_k : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, u3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m2 a)
  have hbr := cb_ret_bridge (h := u3) (ep := SG_PC_ms_htip) p3 (by rw [r3_t0]; decide)
    (fun idx u hi hu => (m3 _).trans (hInv.uops idx u hi hu))
    ((m3 _).trans hInv.cb0) ((m3 _).trans hInv.s4Base) hrun
  have s012 : Steps emuSignImage s 3 3 u3 := by
    have h := (s0.trans s1).trans s2
    simpa only [nuLeaf0.res, nuLeaf1.res, nuCbTip.res] using h
  refine (SimRun.steps_then s012 hbr).conseq (by omega) ?_
  rintro t a c ⟨c0, ⟨g1, c_in, hP, hcs, hcc, hcb, hcl, pt, hout, hkeep, hsafe, hvm, hcb0⟩, _, rfl⟩ _
  rw [r3_k .x1 (by decide), r2_ra] at pt
  have hvm_all : HostVmKeep s t := fun w hns ho => (hvm w hns ho).trans (m3 w)
  exact ⟨g1, c_in, hP, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add, hcb], by simp [ExecCost.add, hcl],
    pt.trans (by decide), hInv.keep hvm_all hcb0, hout,
    fun reg hreg => (hkeep reg hreg).trans ((r3_k reg (by revert hreg; cases reg <;> decide)).trans
      ((r2_k reg (by revert hreg; cases reg <;> decide)).trans (r1_k reg (by simp)))),
    hsafe, hvm_all, hcb0⟩

/-! ### 6. Unified append + mask + link + sibling-read + climb (`[70..119]`, `nat_put_emu`) -/

/-- Unified native `put` (`[70..119]`, `≤ 63` steps, `≤ 83` cycles):
    appends entry `e` at child `c = 2*p + st%2`, computes bucket mask `2^(T.bt c) - 1`,
    links entry into `T.lb c` via `Lnk.spec`, reads sibling head from `T.lb (2*p + (st+1)%2)`,
    updates parent `p` state `(st+1, es.length, sib_hd)` and `s9 = *(sa p)`, and jumps to `nuP 26`. -/
theorem nat_put_emu {T : Tab} (hT : TabOK T) (hno412 : T.tip0 ≠ 412) (hF_tb : T.F + 144 ≤ T.tb)
    {s : MachineState} {p st n_p rd_d : Nat} {e : PEnt} {es ds : List PEnt}
    (hpc : s.pc = nuP 67) (hE : Env T s)
    (hp1 : 1 ≤ p) (hp2 : p < T.tip0)
    (hA : AtS T s (2 * p + st % 2) es.length)
    (h10 : s.getReg .x10 = nodeLo0 e.v) (h11 : s.getReg .x11 = nodeLo1 e.v)
    (h12 : s.getReg .x12 = linkPair e.li e.ri)
    (hvb : nodeHiBit e.v = 0) (hl16 : e.li < 2 ^ 16) (hr16 : e.ri < 2 ^ 16)
    (hroom : es.length < T.room (2 * p + st % 2))
    (hN : NodeL T s (2 * p + st % 2) es.length es)
    (hD : NodeL T s (2 * p + (st + 1) % 2) rd_d ds)
    (hnp : s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n_p)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st) (hst_lt : st + 1 < 2 ^ 64) :
    let c := 2 * p + st % 2
    let d := 2 * p + (st + 1) % 2
    ∃ t k cyc, k ≤ 63 ∧ cyc ≤ 83 ∧ Steps emuSignImage s k cyc t ∧
      t.pc = nuP 26 ∧
      AtS T t p n_p ∧
      NodeL T t c (es.length + 1) (es ++ [e]) ∧
      NodeL T t d rd_d ds ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n_p ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt T t p (st + 1) ((inB (T.bt d) ds (List.range rd_d) (e.v.toNat % 2 ^ T.bt c)).map
        (fun j => if (st + 1) % 2 = 1 then (es.length, j) else (j, es.length))) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x15, .x17, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(T.F + 112, T.F + 120), (T.eb c, T.eb c + 24 * (es.length + 1)),
        (T.lb c, T.lb c + 8 * 2 ^ T.bt c), (Tab.sa c, Tab.sa c + 8), (Tab.sa p + 8, Tab.sa p + 32)] s t := by
  intro c d
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsrE : srEntHi = 0x58c000 := rfl
  have hsrL : srTabLo = 0x5b8000 := rfl
  have hsrH : srTabHi = 0xdd3000 := rfl
  have hF := hT.F
  have htb := hT.tb
  have htip := hT.tip0
  have hR := hT.R
  have hroom_c : es.length < T.room c := hroom
  have hcN : T.Nd c := ⟨by omega, by omega⟩
  have hdN : T.Nd d := ⟨by omega, by omega⟩
  have hcd_ne : c ≠ d := by omega
  have hcp_ne : c ≠ p := by omega
  have hdp_ne : d ≠ p := by omega
  have hxor : c ^^^ 1 = d := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_xor]
    rcases Nat.mod_two_eq_zero_or_one st with hpar | hpar
    · have hc0 : c = 2 * p := by omega
      have hd1 : d = 2 * p + 1 := by omega
      rw [hc0, hd1]
      cases b with
      | zero => simp [Nat.testBit_zero]
      | succ k => simp [Nat.testBit_succ, show 2 * p / 2 = p by omega, show (2 * p + 1) / 2 = p by omega]
    · have hc1 : c = 2 * p + 1 := by omega
      have hd0 : d = 2 * p := by omega
      rw [hc1, hd0]
      cases b with
      | zero => simp [Nat.testBit_zero]
      | succ k => simp [Nat.testBit_succ, show 2 * p / 2 = p by omega, show (2 * p + 1) / 2 = p by omega]
  have hc_div : c / 2 = p := by omega
  have hcd_log : d.log2 = c.log2 := by
    rw [log2_half (by omega : 2 ≤ c), log2_half (by omega : 2 ≤ d), show d / 2 = p by omega, hc_div]
  have hbt_eq : T.bt d = T.bt c := by rw [← hxor]; exact (hT.bt c hcN).2.1
  have hbt_le : T.bt c ≤ 20 := (hT.bt c hcN).1
  have hdepth := hT.depth c hcN
  have heb := hT.eb c hcN
  have hlb := hT.lb c hcN
  have hlb_d := hT.lb d hdN
  have hcap := hT.cap c hcN
  have hsh := hT.sh c hcN
  have hnp_c : ¬T.packed c := fun hp => hno412 hp.1
  have hnp_d : ¬T.packed d := fun hp => hno412 hp.1
  have hsh_c : T.shift c = T.w c.log2 5 := if_neg hnp_c
  have hsh_d : T.shift d = T.w c.log2 5 := by rw [Tab.shift, if_neg hnp_d, hcd_log]
  have hbi_c : T.bias c 4 = T.w c.log2 4 := by unfold Tab.bias; rw [if_neg hnp_c, zero_add]
  have hbi_d : T.bias d 4 = T.w c.log2 4 := by unfold Tab.bias; rw [if_neg hnp_d, zero_add, hcd_log]
  have hrow_p : T.row c - 64 = T.row p := by
    have h1 := row_kid (T := T) hp1 (Nat.mod_lt st (by decide : 0 < 2))
    change T.row c = T.row p + 64 at h1; omega
  have hlen16 : es.length + 1 < 2 ^ 16 := by
    have hrm_lt : T.room c < 2 ^ 16 := by
      unfold Tab.room; split_ifs
      · have := hcap.2.2; unfold Tab.room at this; rw [if_pos (by assumption)] at this; omega
      · omega
    omega
  -- The child count advances in x5. Register x25 retains the index for the parent.
  have hw0 := rowW hT hE hcN (k := 0) (by decide)
  have hw1 := rowW hT hE hcN (k := 1) (by decide)
  have ha3_eq : s.getMem (s.getReg .x9 + 8#64) * s.getReg .x8 + s.getMem (s.getReg .x9) = BitVec.ofNat 64 (T.eb c) := by
    rw [hA.1.2, hA.1.1, ad8, show T.row c + 8 = T.row c + 8 * 1 by omega, hw1,
      show T.row c = T.row c + 8 * 0 by omega, hw0]; exact heb.1
  have hslot_eq : BitVec.ofNat 64 (T.eb c) + s.getReg .x25 * 24#64 = BitVec.ofNat 64 (T.eb c + 24 * es.length) := by
    rw [hA.2.2, bv_mul24, ad8]
  have s0 := nu_steps 67 14 nuApp (by decide) s hpc (by
    simp only [Result.obligs, nuApp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, hA.1.2, hA.2.1, ad8]
    rw [show s.getMem (BitVec.ofNat 64 (T.row c + 8)) * s.getReg .x8 + s.getMem (BitVec.ofNat 64 (T.row c)) =
      BitVec.ofNat 64 (T.eb c) from by simpa only [hA.1.2, ad8] using ha3_eq, hslot_eq, ad8, ad8]
    exact ⟨ok_nat (Tab.sa c) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega),
           ok_nat (T.eb c + 24 * es.length + 16) 8 (by omega) (by omega),
           ok_nat (T.eb c + 24 * es.length + 8) 8 (by omega) (by omega),
           ok_nat (T.eb c + 24 * es.length) 8 (by omega) (by omega),
           ok_nat (T.row c) 8 (by unfold Tab.row; omega) (by unfold Tab.row; omega),
           ok_nat (T.row c + 8) 8 (by unfold Tab.row; omega) (by unfold Tab.row; omega)⟩)
  set u1 := nuApp.res.toState s
  have r1_k : RegsPreserved [.x5, .x6, .x13, .x29, .x31] s u1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a =
      if a = BitVec.ofNat 64 (Tab.sa c) then BitVec.ofNat 64 (es.length + 1)
      else if a = BitVec.ofNat 64 (T.eb c + 24 * es.length + 16) then linkPair e.li e.ri
      else if a = BitVec.ofNat 64 (T.eb c + 24 * es.length + 8) then nodeLo1 e.v
      else if a = BitVec.ofNat 64 (T.eb c + 24 * es.length) then nodeLo0 e.v
      else s.getMem a := fun a => by
    simp only [u1, Result.toState_getMem, nuApp.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, hA.2.1, hA.2.2, h10, h11, h12, ha3_eq, bv_mul24, ad8]
    rfl
  have h1_a3 : u1.getReg .x13 = BitVec.ofNat 64 (T.eb c) := by
    simp only [u1, Result.toState_getReg, nuApp.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, BitVec.add_zero, ha3_eq]
  have h1_t4 : u1.getReg .x29 = 24#64 := by
    simp only [u1, Result.toState_getReg, nuApp.res, RegFile.get, E.eval]
  have h1_a0 : u1.getReg .x10 = nodeLo0 e.v := (r1_k .x10 (by decide)).trans h10
  have h1_t6 : u1.getReg .x31 = 0#64 := by
    simp only [u1, Result.toState_getReg, nuApp.res, RegFile.get, E.eval]
  have h1_next : u1.getReg .x5 = BitVec.ofNat 64 (es.length + 1) := by
    simp only [u1, Result.toState_getReg, nuApp.res, RegFile.get, E.eval, BinOp.eval, hA.2.2, ad8]
  have hA8_c : s.getReg .x8 = BitVec.ofNat 64 c := hA.1.1
  have p1 : u1.pc = if T.tip0 ≤ c then nuP 87 else nuP 81 := by
    simp only [u1, Result.toState_pc, nuApp.res, E.eval, CmpOp.eval, hA8_c, hE.s4,
      BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not,
      bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega),
      bv_ofNat_toNat_of_lt (show T.tip0 < 2 ^ 64 by omega)]
    by_cases hle : T.tip0 ≤ c
    · rw [if_pos (by omega), if_pos hle]; try decide
    · rw [if_neg (by omega), if_neg hle]; try decide
  have m1_out : MemEqOutside [(T.F + 112, T.F + 120), (T.eb c + 24 * es.length, T.eb c + 24 * (es.length + 1)),
      (Tab.sa c, Tab.sa c + 8)] s u1 := by
    intro a ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m1]
    repeat' rw [if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by (try unfold Tab.sa); omega)] at ha; (try unfold Tab.sa at ha); omega)]
  have h1_tab : ∀ k < 8, u1.getMem (BitVec.ofNat 64 (T.row c + 8 * k)) = T.w c.log2 k := fun k hk => by
    have htbo := (hT.tbo (T.row c + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).2
    have hlt : T.row c + 8 * k < 2 ^ 64 := by unfold Tab.row; omega
    rw [m1_out _ (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        bv_ofNat_toNat_of_lt hlt]
      unfold Tab.row at htbo ⊢; unfold Tab.sa; omega)]
    exact rowW hT hE hcN hk
  -- Read the mask only in the nonzero case.
  obtain ⟨u2, k2, hk2, st2, p2, h2_t6, r2_k, m2⟩ :
      ∃ u2 k2, k2 ≤ 7 ∧ Steps emuSignImage u1 k2 k2 u2 ∧ u2.pc = nuP 87 ∧
        u2.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt c - 1) ∧
        RegsPreserved [.x6, .x17, .x31] u1 u2 ∧ ∀ a, u2.getMem a = u1.getMem a := by
    have hbt_if := (hT.bt c hcN).2.2
    by_cases hle : T.tip0 ≤ c
    · rw [if_pos hle] at p1
      rw [if_neg (by omega : ¬c < T.tip0)] at hbt_if
      exact ⟨u1, 0, by decide, Steps.refl u1, p1, by rw [h1_t6, hbt_if]; rfl, RegsPreserved.refl _ u1, fun _ => rfl⟩
    · rw [if_neg hle] at p1
      rw [if_pos (by omega : c < T.tip0)] at hbt_if
      have h1_9 : u1.getReg .x9 = BitVec.ofNat 64 (T.row c) := (r1_k .x9 (by decide)).trans hA.1.2
      have sM0 := nu_steps 81 5 nuMask0 (by decide) u1 p1 (by simp [Result.obligs, nuMask0.res, Oblig.all])
      set v1 := nuMask0.res.toState u1
      have rv1 : RegsPreserved [.x6, .x17] u1 v1 := SymState.regsPreserved rfl u1 _
      have mv1 : ∀ a, v1.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
      have hcond : ((u1.getReg .x20 + 18446744073709550624#64) |||
          ((u1.getReg .x8 + 18446744073709551120#64) >>> 4) = 0#64) ↔
          (T.tip0 = 992 ∧ 496 ≤ c ∧ c < 512) := by
        rw [r1_k .x20 (by decide), hE.s4, r1_k .x8 (by decide), hA.1.1]
        exact fix992_zero_iff htip.2 (by have := hcN.2; omega)
      by_cases h992 : T.tip0 = 992 ∧ 496 ≤ c ∧ c < 512
      · have pv1 : v1.pc = nuP 87 := by
          simp only [v1, Result.toState_pc, nuMask0.res, E.eval, BinOp.eval, CmpOp.eval,
            show (4#64 : Word).toNat % 64 = 4 from rfl, beq_iff_eq, hcond.mpr h992, ite_true]
          decide
        have hmk : BitVec.ofNat 64 (2 ^ T.bt c - 1) = 0#64 := by
          rw [← hbt_if]; unfold Tab.mask; rw [if_neg hnp_c, if_pos h992]; rfl
        exact ⟨v1, 5, by decide, sM0, pv1, (rv1 .x31 (by decide)).trans (h1_t6.trans hmk.symm),
          rv1.mono (by decide), mv1⟩
      · have pv1 : v1.pc = nuP 86 := by
          have hne0 : ((u1.getReg .x20 + 18446744073709550624#64) |||
              ((u1.getReg .x8 + 18446744073709551120#64) >>> 4)) ≠ 0#64 := fun h => h992 (hcond.mp h)
          simp only [v1, Result.toState_pc, nuMask0.res, E.eval, BinOp.eval, CmpOp.eval,
            show (4#64 : Word).toNat % 64 = 4 from rfl, beq_iff_eq, hne0, ite_false]
          decide
        have h9 : v1.getReg .x9 = BitVec.ofNat 64 (T.row c) := (rv1 .x9 (by decide)).trans h1_9
        have sM1 := nu_steps 86 1 nuMask1 (by decide) v1 pv1 (by
          simp only [Result.obligs, nuMask1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, ad8]
          exact ok_nat (T.row c + 24) 8 (by unfold Tab.row; omega) (by unfold Tab.row; omega))
        set v2 := nuMask1.res.toState v1
        have hmk : T.w c.log2 3 = BitVec.ofNat 64 (2 ^ T.bt c - 1) := by
          rw [← hbt_if]; unfold Tab.mask; rw [if_neg hnp_c, if_neg h992]
        have hv2_t6 : v2.getReg .x31 = T.w c.log2 3 := by
          simp only [v2, Result.toState_getReg, nuMask1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h9, ad8]
          rw [show T.row c + 24 = T.row c + 8 * 3 by omega, mv1]
          exact h1_tab 3 (by decide)
        refine ⟨v2, 6, by decide, sM0.trans sM1, by simp [v2, Result.toState_pc, nuMask1.res, E.eval]; decide,
          hv2_t6.trans hmk, rv1.trans (SymState.regsPreserved (clob := [.x31]) rfl v1 _) (by decide) (by decide),
          fun a => (SymState.memEq_of_nil rfl v1 _ a).trans (mv1 a)⟩
  -- 3. Establish `EntsAt u2 (T.eb c) (es ++ [e])` and `Bkts 32 u2 (T.lb c) (T.eb c) (T.bt c) (es ++ [e]) (List.range es.length)`
  have hget_last : (es ++ [e]).getD es.length default = e := by
    simp [List.getD]
  have hE_u1 : EntsAt u1 (T.eb c) (es ++ [e]) := by
    intro k hk
    rw [List.length_append, List.length_singleton] at hk
    by_cases hkl : k < es.length
    · have hgd : (es ++ [e]).getD k default = es.getD k default := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hkl, List.getD_eq_getElem _ _ hkl]
      rw [hgd]
      have hpre := hN.ents k hkl
      have hne : ∀ o ∈ ([0, 8, 16] : List Nat),
          u1.getMem (BitVec.ofNat 64 (T.eb c + 24 * k + o)) = s.getMem (BitVec.ofNat 64 (T.eb c + 24 * k + o)) := by
        intro o ho
        have ho_lt : o < 24 := by simp at ho; rcases ho with rfl | rfl | rfl <;> omega
        exact m1_out _ (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            bv_ofNat_toNat_of_lt (by omega : T.eb c + 24 * k + o < 2 ^ 64)]
          unfold Tab.sa; omega)
      refine ⟨⟨(hne 0 (by simp)).trans hpre.1.1, (hne 8 (by simp)).trans hpre.1.2.1, hpre.1.2.2⟩,
        by unfold lw; rw [hne 16 (by simp)]; exact hpre.2.1, hpre.2.2⟩
    · have hke : k = es.length := by omega
      subst hke; rw [hget_last]
      have hlo0_eq : u1.getMem (BitVec.ofNat 64 (T.eb c + 24 * es.length)) = nodeLo0 e.v := by
        rw [m1]
        have hne2 : BitVec.ofNat 64 (T.eb c + 24 * es.length) ≠ BitVec.ofNat 64 (Tab.sa c) := by
          intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at this; unfold Tab.sa at this; omega
        have hne3 : BitVec.ofNat 64 (T.eb c + 24 * es.length) ≠ BitVec.ofNat 64 (T.eb c + 24 * es.length + 16) := by
          intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
        have hne4 : BitVec.ofNat 64 (T.eb c + 24 * es.length) ≠ BitVec.ofNat 64 (T.eb c + 24 * es.length + 8) := by
          intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
        rw [if_neg hne2, if_neg hne3, if_neg hne4, if_pos rfl]
      have hlo1_eq : u1.getMem (BitVec.ofNat 64 (T.eb c + 24 * es.length + 8)) = nodeLo1 e.v := by
        rw [m1]
        have hne2 : BitVec.ofNat 64 (T.eb c + 24 * es.length + 8) ≠ BitVec.ofNat 64 (Tab.sa c) := by
          intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at this; unfold Tab.sa at this; omega
        have hne3 : BitVec.ofNat 64 (T.eb c + 24 * es.length + 8) ≠ BitVec.ofNat 64 (T.eb c + 24 * es.length + 16) := by
          intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
        rw [if_neg hne2, if_neg hne3, if_pos rfl]
      have hlp_eq : u1.getMem (BitVec.ofNat 64 (T.eb c + 24 * es.length + 16)) = linkPair e.li e.ri := by
        rw [m1]
        have hne2 : BitVec.ofNat 64 (T.eb c + 24 * es.length + 16) ≠ BitVec.ofNat 64 (Tab.sa c) := by
          intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at this; unfold Tab.sa at this; omega
        rw [if_neg hne2, if_pos rfl]
      refine ⟨⟨hlo0_eq, hlo1_eq, hvb⟩, ?_, hl16, hr16⟩
      unfold lw; rw [hlp_eq]; unfold linkPair
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hE_u2 : EntsAt u2 (T.eb c) (es ++ [e]) := hE_u1.congr fun a _ _ => m2 _
  have hBk_u2 : Bkts 32 u2 (T.lb c) (T.eb c) (T.bt c) (es ++ [e]) (List.range es.length) := by
    have hN_bk : Bkts 32 s (T.lb c) (T.eb c) (T.bt c) es (List.range es.length) := hN.bk
    have hb0 := Bkts.congr (s := s) (t := u2) (n := es.length)
      (fun a ha1 ha2 => (m2 _).trans (m1_out _ (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
          bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64)]
        unfold Tab.sa; omega)))
      (fun a ha1 ha2 => (m2 _).trans (m1_out _ (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
          bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64)]
        unfold Tab.sa; omega)))
      (fun k hk => List.mem_range.mp hk) hN_bk
    intro y hy
    have hin : inB (T.bt c) (es ++ [e]) (List.range es.length) y = inB (T.bt c) es (List.range es.length) y := by
      unfold inB; apply List.filter_congr; intro k hk
      have hkl := List.mem_range.mp hk
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hkl, List.getD_eq_getElem _ _ hkl]
    rw [hin]; exact hb0 y hy
  have hfld0 : fld 32 u2 (T.eb c) es.length = 0 := by
    unfold fld lw; rw [m2, m1]
    have hne2 : BitVec.ofNat 64 (T.eb c + 24 * es.length + 16) ≠ BitVec.ofNat 64 (Tab.sa c) := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at this
      unfold Tab.sa at this; omega
    rw [if_neg hne2, if_pos rfl]; unfold linkPair
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  -- Link the appended entry using the retained low word and index.
  set x := e.v.toNat % 2 ^ T.bt c
  have hx_eq : ((es ++ [e]).getD es.length default).v.toNat % 2 ^ T.bt c = x := by rw [hget_last]
  have hx2 : x < 2 ^ T.bt c := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2_8 : u2.getReg .x8 = BitVec.ofNat 64 c := (r2_k .x8 (by decide)).trans ((r1_k .x8 (by decide)).trans hA.1.1)
  have h2_9 : u2.getReg .x9 = BitVec.ofNat 64 (T.row c) := (r2_k .x9 (by decide)).trans ((r1_k .x9 (by decide)).trans hA.1.2)
  have h2_a3 : u2.getReg .x13 = BitVec.ofNat 64 (T.eb c) := (r2_k .x13 (by decide)).trans h1_a3
  have h2_t4 : u2.getReg .x29 = 24#64 := (r2_k .x29 (by decide)).trans h1_t4
  have h2_a0 : u2.getReg .x10 = nodeLo0 e.v := (r2_k .x10 (by decide)).trans h1_a0
  have h2_w4 : u2.getMem (BitVec.ofNat 64 (T.row c + 32)) = T.w c.log2 4 := (m2 _).trans (h1_tab 4 (by decide))
  have h2_w5 : u2.getMem (BitVec.ofNat 64 (T.row c + 40)) = T.w c.log2 5 := (m2 _).trans (h1_tab 5 (by decide))
  have h2_next : u2.getReg .x5 = BitVec.ofNat 64 (es.length + 1) :=
    (r2_k .x5 (by decide)).trans h1_next
  have ht5_eq : (nodeLo0 e.v &&& BitVec.ofNat 64 (2 ^ T.bt c - 1)) <<< 3 = BitVec.ofNat 64 (8 * x) :=
    bucket_no e.v hbt_le
  have ht1_eq : (BitVec.ofNat 64 c <<< (T.w c.log2 5).toNat) + (T.w c.log2 4 + BitVec.ofNat 64 (8 * x)) =
      BitVec.ofNat 64 (T.lb c + 8 * x) := by
    rw [← BitVec.add_assoc, ← hsh_c, ← hbi_c, hlb.1, ad8]
  have sL0 := nu_steps 87 10 nuLnk0 (by decide) u2 p2 (by
    simp only [Result.obligs, nuLnk0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h2_8, h2_9, h2_a0, h2_t6, ad8, BitVec.add_zero,
      h2_w4, h2_w5, show (3#64 : Word).toNat % 64 = 3 from rfl, ht5_eq, Nat.mod_eq_of_lt hsh, ht1_eq]
    repeat' apply And.intro
    all_goals first
      | exact ok_nat (T.row c + 32) 8 (by unfold Tab.row; omega) (by unfold Tab.row; omega)
      | exact ok_nat (T.row c + 40) 8 (by unfold Tab.row; omega) (by unfold Tab.row; omega)
      | exact ok_nat (T.lb c + 8 * x) 8 (by omega) (by omega)
      | exact ok_nat (T.lb c + 8 * x + 4) 4 (by omega) (by omega)
      | exact align8_nat (by omega) (by omega))
  set u3 := nuLnk0.res.toState u2
  have r3_k : RegsPreserved [.x6, .x7, .x15, .x17, .x30] u2 u3 := SymState.regsPreserved rfl u2 _
  have h3_a5 : u3.getReg .x15 = T.w c.log2 4 + BitVec.ofNat 64 (8 * x) := by
    simp only [u3, Result.toState_getReg, nuLnk0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      h2_9, h2_a0, h2_t6, ad8, BitVec.add_zero, h2_w4,
      show (3#64 : Word).toNat % 64 = 3 from rfl, ht5_eq]
  have h3_t1 : u3.getReg .x6 = BitVec.ofNat 64 (T.lb c + 8 * x) := by
    simp only [u3, Result.toState_getReg, nuLnk0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      h2_8, h2_9, h2_a0, h2_t6, ad8, BitVec.add_zero,
      h2_w4, h2_w5, show (3#64 : Word).toNat % 64 = 3 from rfl, ht5_eq, Nat.mod_eq_of_lt hsh, ht1_eq]
  have h3_next : u3.getReg .x5 = BitVec.ofNat 64 (es.length + 1) :=
    (r3_k .x5 (by decide)).trans h2_next
  have h3_shift : u3.getReg .x17 = T.w c.log2 5 := by
    simp only [u3, Result.toState_getReg, nuLnk0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h2_9, ad8, h2_w5]
  obtain ⟨u4, k4, cyc4, hk4, hcyc4, st4, p4, hLnk, r4_k, m4_out⟩ :
      ∃ u4 k4 cyc4, k4 ≤ 4 ∧ cyc4 ≤ 7 ∧ Steps emuSignImage u3 k4 cyc4 u4 ∧ u4.pc = nuP 102 ∧
        Lnk 32 (T.lb c) (T.eb c) (T.bt c) (es ++ [e]).length es.length x
          (inB (T.bt c) (es ++ [e]) (List.range es.length) x) u2 u4 ∧
        RegsPreserved [.x5, .x10, .x28] u3 u4 ∧
        MemEqOutside [(T.lb c, T.lb c + 8 * 2 ^ T.bt c), (T.eb c, T.eb c + 24 * (es.length + 1))] u2 u4 := by
    obtain ⟨hW_bkt, hCh_bkt⟩ := hBk_u2 x hx2
    have hl_lt : ∀ k ∈ inB (T.bt c) (es ++ [e]) (List.range es.length) x, k < es.length :=
      fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
    generalize hl_eq : inB (T.bt c) (es ++ [e]) (List.range es.length) x = l at hW_bkt hCh_bkt hl_lt ⊢
    have hd1_l : hd1 l < 2 ^ 32 := by have := hd1_lt hl_lt; omega
    have hd1_r : hd1 l.reverse < 2 ^ 32 := by
      have := hd1_lt (l := l.reverse) (n := es.length) (fun k hk => hl_lt k (List.mem_reverse.mp hk)); omega
    have h3_t2 : u3.getReg .x7 = BitVec.ofNat 64 (hd1 l.reverse) := by
      simp only [u3, Result.toState_getReg, nuLnk0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        h2_8, h2_9, h2_a0, h2_t6, ad8, BitVec.add_zero,
        h2_w4, h2_w5, show (3#64 : Word).toNat % 64 = 3 from rfl, ht5_eq, Nat.mod_eq_of_lt hsh, ht1_eq, hW_bkt, lwu4_eq hd1_l hd1_r]
    have m3 : ∀ a, u3.getMem a =
        if a = BitVec.ofNat 64 (T.lb c + 8 * x) then BitVec.ofNat 64 (hd1 l + 2 ^ 32 * (es.length + 1))
        else u2.getMem a := fun a => by
      simp only [u3, Result.toState_getMem, nuLnk0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h2_8, h2_9, h2_next, h2_a0, h2_t6, ad8, BitVec.add_zero,
        h2_w4, h2_w5, show (3#64 : Word).toNat % 64 = 3 from rfl, ht5_eq, Nat.mod_eq_of_lt hsh, ht1_eq, hW_bkt]
      rw [sw_hi_eq hd1_l hd1_r (by omega)]
    have p3 : u3.pc = if hd1 l.reverse = 0 then nuP 97 else nuP 99 := by
      simp only [u3, Result.toState_pc, nuLnk0.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
        h2_8, h2_9, h2_a0, h2_t6, ad8, BitVec.add_zero,
        h2_w4, h2_w5, show (3#64 : Word).toNat % 64 = 3 from rfl, ht5_eq, Nat.mod_eq_of_lt hsh, ht1_eq, hW_bkt, lwu4_eq hd1_l hd1_r, bne_iff_ne, ne_eq]
      by_cases hz : hd1 l.reverse = 0
      · rw [hz, if_pos rfl]; decide
      · rw [if_pos (ofN_ne (by omega) (by decide) hz), if_neg hz]
    rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
    · have p3' : u3.pc = nuP 97 := by rw [p3]; rfl
      have sE := nu_steps 97 2 nuLnkE (by decide) u3 p3' (by
        simp only [Result.obligs, nuLnkE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          h3_t1, BitVec.add_zero]
        exact ⟨align8_nat (by omega) (by omega), ok_nat (T.lb c + 8 * x) 4 (by omega) (by omega)⟩)
      set u4 := nuLnkE.res.toState u3
      have m4 : ∀ a, u4.getMem a =
          if a = BitVec.ofNat 64 (T.lb c + 8 * x) then BitVec.ofNat 64 (es.length + 1 + 2 ^ 32 * (es.length + 1))
          else u2.getMem a := fun a => by
        simp only [u4, Result.toState_getMem, nuLnkE.res, memEval, Addr.eval, E.eval, BinOp.eval,
          h3_t1, h3_next, BitVec.add_zero, m3, if_pos rfl, ite_true, show hd1 [] = 0 from rfl]
        by_cases ha : a = BitVec.ofNat 64 (T.lb c + 8 * x)
        · rw [if_pos ha, if_pos ha, sw_lo_eq (by omega) (by omega)]
        · rw [if_neg ha, if_neg ha, if_neg ha]
      have hne_lb : ∀ a < MEMORY_BYTES, a ≠ T.lb c + 8 * x → u4.getMem (BitVec.ofNat 64 a) = u2.getMem (BitVec.ofNat 64 a) :=
        fun a ha hne => by rw [m4, if_neg (ne' ha.le (by omega) hne)]
      refine ⟨u4, 2, 2, by decide, by decide, sE, by simp [u4, Result.toState_pc, nuLnkE.res, E.eval]; decide,
        ⟨by rw [m4, if_pos rfl]; rfl,
         fun y hy hne => hne_lb _ (by omega) (by omega),
         fun k hk => hne_lb _ (by simp at hk; omega) (by simp at hk; omega),
         fun k hk => hne_lb _ (by simp at hk; omega) (by simp at hk; omega),
         fun k hk => by unfold lw; rw [hne_lb _ (by simp at hk; omega) (by simp at hk; omega)]; simp⟩,
        SymState.regsPreserved (clob := []) rfl u3 _ |>.mono (by simp),
        fun a ha => by
          rw [m4, if_neg]; rintro rfl
          have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; dsimp only at this; omega⟩
    · rw [List.concat_eq_append] at *
      have hz_lt : z < es.length := hl_lt z (by simp)
      have hrev : hd1 (l' ++ [z]).reverse = z + 1 := by simp [hd1]
      have hne0 : hd1 (l' ++ [z]).reverse ≠ 0 := by rw [hrev]; omega
      have p3' : u3.pc = nuP 99 := by rw [p3, if_neg hne0]
      have h3_a3 : u3.getReg .x13 = BitVec.ofNat 64 (T.eb c) := (r3_k .x13 (by decide)).trans h2_a3
      have h3_t4 : u3.getReg .x29 = 24#64 := (r3_k .x29 (by decide)).trans h2_t4
      -- The high word is one-based. Address the 16-bit field four bytes before the next entry.
      have hz_base : u3.getReg .x13 + u3.getReg .x7 * u3.getReg .x29 =
          BitVec.ofNat 64 (T.eb c + 24 * z + 24) := by
        rw [h3_t2, hrev, h3_a3, h3_t4, bv_mul24, ad8]
        congr 1
      have hz_half : BitVec.ofNat 64 (T.eb c + 24 * z + 24) + 18446744073709551612#64 =
          BitVec.ofNat 64 (T.eb c + 24 * z + 20) := by
        rw [bv_sub_const (c := 4) (by omega) (by omega) (by decide)]
        congr 1
      have hz_word : BitVec.ofNat 64 (T.eb c + 24 * z + 24) + 18446744073709551608#64 =
          BitVec.ofNat 64 (T.eb c + 24 * z + 16) := by
        rw [bv_sub_const (c := 8) (by omega) (by omega) (by decide)]
        congr 1
      have sN := nu_steps 99 3 nuLnkN (by decide) u3 p3' (by
        simp only [Result.obligs, nuLnkN.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hz_base, hz_half]
        repeat' apply And.intro
        all_goals first
          | exact ok_nat (T.eb c + 24 * z + 20) 2 (by omega) (by omega)
          | exact align8_nat (by omega) (by omega))
      set u4 := nuLnkN.res.toState u3
      have hne_z_lb : BitVec.ofNat 64 (T.eb c + 24 * z + 16) ≠ BitVec.ofNat 64 (T.lb c + 8 * x) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have hz_mem : u3.getMem (BitVec.ofNat 64 (T.eb c + 24 * z + 16)) = u2.getMem (BitVec.ofNat 64 (T.eb c + 24 * z + 16)) := by
        rw [m3, if_neg hne_z_lb]
      have hfldz0 : fld 32 u2 (T.eb c) z = 0 := by
        have : ∀ {xs : List Nat}, Chain 32 u2 (T.eb c) xs → xs.getLast? = some z → fld 32 u2 (T.eb c) z = 0 := by
          intro xs; induction xs with
          | nil => intro _ h; simp at h
          | cons a xs ih =>
            intro hc hlast
            cases xs with
            | nil => simp at hlast; subst hlast; exact hc.1
            | cons b xs => rw [List.getLast?_cons_cons] at hlast; exact ih hc.2 hlast
        exact this hCh_bkt (by simp)
      have m4 : ∀ a, u4.getMem a =
          if a = BitVec.ofNat 64 (T.eb c + 24 * z + 16) then
            u2.getMem (BitVec.ofNat 64 (T.eb c + 24 * z + 16)) ||| (BitVec.ofNat 64 (es.length + 1) <<< 32)
          else if a = BitVec.ofNat 64 (T.lb c + 8 * x) then
            BitVec.ofNat 64 (hd1 (l' ++ [z]) + 2 ^ 32 * (es.length + 1))
          else u2.getMem a := fun a => by
        simp only [u4, Result.toState_getMem, nuLnkN.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hz_base, hz_word, h3_next, hz_mem, m3]
        rw [sh_link hlen16 hfldz0]
      have hne_both : ∀ a < MEMORY_BYTES, a ≠ T.eb c + 24 * z + 16 → a ≠ T.lb c + 8 * x →
          u4.getMem (BitVec.ofNat 64 a) = u2.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 => by
        rw [m4, if_neg (ne' ha.le (by omega) h1), if_neg (ne' ha.le (by omega) h2)]
      have hhd_app : hd1 ((l' ++ [z]) ++ [es.length]) = hd1 (l' ++ [z]) := by cases l' <;> rfl
      refine ⟨u4, 3, 6, by decide, by decide, sN, by simp [u4, Result.toState_pc, nuLnkN.res, E.eval]; decide,
        ⟨by rw [m4, if_neg hne_z_lb.symm, if_pos rfl, hhd_app],
         fun y hy hne => hne_both _ (by omega) (by omega) (by omega),
         fun k hk => hne_both _ (by simp at hk; omega) (by simp at hk; omega) (by simp at hk; omega),
         fun k hk => hne_both _ (by simp at hk; omega) (by simp at hk; omega) (by simp at hk; omega),
         fun k hk => by
           rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
           by_cases hkz : z = k
           · subst hkz; rw [if_pos rfl]; unfold lw
             rw [m4, if_pos rfl, or_hi32_add hlen16 hfldz0]
           · rw [if_neg (by simp [hkz]), Nat.add_zero]; unfold lw
             rw [hne_both _ (by simp at hk; omega) (by omega) (by simp at hk; omega)]⟩,
        SymState.regsPreserved rfl u3 _,
        fun a ha => by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
          rw [m4, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
                  if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]⟩
  have hLnk' : Lnk 32 (T.lb c) (T.eb c) (T.bt c) (es ++ [e]).length es.length
      (((es ++ [e]).getD es.length default).v.toNat % 2 ^ T.bt c)
      (inB (T.bt c) (es ++ [e]) (List.range es.length) (((es ++ [e]).getD es.length default).v.toNat % 2 ^ T.bt c)) u2 u4 := by
    rwa [hx_eq]
  obtain ⟨hE_u4, hBk_u4, hSF_u4, _⟩ := Lnk.spec hLnk' (Or.inl rfl) hE_u2 (by simp; omega)
    (by simp) (fun k hk => by have := List.mem_range.mp hk; simp; omega) List.nodup_range
    (by simp) hfld0 hBk_u2
  rw [← List.range_succ] at hBk_u4
  -- Climb to the parent, using x17 for the shift and x25 for the entry index.
  have m_s_u4 : MemEqOutside [(T.F + 112, T.F + 120), (T.eb c, T.eb c + 24 * (es.length + 1)),
      (T.lb c, T.lb c + 8 * 2 ^ T.bt c), (Tab.sa c, Tab.sa c + 8)] s u4 := by
    intro a ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4_out a (by simp [ha.2.1, ha.2.2.1]), m2 a, m1_out a (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨ha.1, by omega, ha.2.2.2⟩)]
  have h4_out_own : ∀ a < MEMORY_BYTES, ¬Own T c a → (a < T.F + 112 ∨ T.F + 120 ≤ a) →
      u4.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hno hf =>
    m_s_u4 _ (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64)]
      refine ⟨hf, ?_, ?_, ?_⟩
      · by_contra h; exact hno (Or.inr ⟨hcN, Or.inl ⟨by omega, by omega⟩⟩)
      · by_contra h; exact hno (Or.inr ⟨hcN, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
      · by_contra h; exact hno (Or.inl ⟨by omega, by omega⟩))
  have h4_D : NodeL T u4 d rd_d ds := hD.frameZ hdN fun a ha =>
    h4_out_own a (own_scrZ hT hdN.2 ha).2 (fun h => hcd_ne (hT.sep c d a (by omega) hcN.2 (by omega) hdN.2 h ha))
      (by have := (own_scrZ hT hdN.2 ha).1; unfold Scr at this; omega)
  obtain ⟨hW_sib, hCh_sib⟩ := h4_D.bk x (by rw [hbt_eq]; exact hx2)
  set sib := inB (T.bt d) ds (List.range rd_d) x
  have hsib_lt : ∀ k ∈ sib, k < ds.length := fun k hk => by
    have := List.mem_range.mp (List.mem_filter.mp hk).1; have := h4_D.le; omega
  have hsib_1 : hd1 sib < 2 ^ 32 := by have := hd1_lt hsib_lt; have := h4_D.room; have := (hT.cap d hdN).2.2; omega
  have hsib_2 : hd1 sib.reverse < 2 ^ 32 := by
    have := hd1_lt (l := sib.reverse) (n := ds.length) (fun k hk => hsib_lt k (List.mem_reverse.mp hk))
    have := h4_D.room; have := (hT.cap d hdN).2.2; omega
  have h4_8 : u4.getReg .x8 = BitVec.ofNat 64 c := (r4_k .x8 (by decide)).trans ((r3_k .x8 (by decide)).trans h2_8)
  have h4_9 : u4.getReg .x9 = BitVec.ofNat 64 (T.row c) := (r4_k .x9 (by decide)).trans ((r3_k .x9 (by decide)).trans h2_9)
  have h4_a5 : u4.getReg .x15 = T.w c.log2 4 + BitVec.ofNat 64 (8 * x) := (r4_k .x15 (by decide)).trans h3_a5
  have h4_s6 : u4.getReg .x22 = 0x110000#64 :=
    (r4_k .x22 (by decide)).trans ((r3_k .x22 (by decide)).trans ((r2_k .x22 (by decide)).trans ((r1_k .x22 (by decide)).trans hE.s6)))
  have h4_shift : u4.getReg .x17 = T.w c.log2 5 := (r4_k .x17 (by decide)).trans h3_shift
  have hsib_addr : ((BitVec.ofNat 64 c ^^^ 1#64) <<< (T.w c.log2 5).toNat) + (T.w c.log2 4 + BitVec.ofNat 64 (8 * x)) =
      BitVec.ofNat 64 (T.lb d + 8 * x) := by
    rw [← BitVec.add_assoc, bv_xor1, hxor, ← hsh_d, ← hbi_d, hlb_d.1, ad8]
  have h4_index : u4.getReg .x25 = BitVec.ofNat 64 es.length :=
    (r4_k .x25 (by decide)).trans ((r3_k .x25 (by decide)).trans
      ((r2_k .x25 (by decide)).trans ((r1_k .x25 (by decide)).trans hA.2.2)))
  have h4_sap : ∀ o < 32, u4.getMem (BitVec.ofNat 64 (Tab.sa p + o)) = s.getMem (BitVec.ofNat 64 (Tab.sa p + o)) := fun o ho =>
    h4_out_own _ (by unfold Tab.sa; omega) (fun h => hcp_ne (hT.sep c p _ (by omega) hcN.2 hp1 (by omega) h (Or.inl ⟨by omega, by omega⟩)))
      (by unfold Tab.sa; omega)
  have h4_sap_eq : 0x110000#64 + ((BitVec.ofNat 64 c >>> 1) <<< 5) = BitVec.ofNat 64 (Tab.sa p) := by
    rw [bv_shr1 c (by omega), hc_div, bv_shl5 p (by omega), ad8]; rfl
  have hx2_d : x < 2 ^ T.bt d := by rw [hbt_eq]; exact hx2
  have s5 := nu_steps 102 15 nuUp (by decide) u4 p4 (by
    simp only [Result.obligs, nuUp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
      h4_8, h4_a5, h4_s6, ad8, BitVec.add_zero, h4_shift,
      Nat.mod_eq_of_lt hsh, hsib_addr, h4_sap_eq]
    repeat' apply And.intro
    all_goals first
      | exact ok_nat (T.lb d + 8 * x) 4 (by omega) (by omega)
      | exact align8_nat (by omega) (by omega)
      | exact ok_nat (Tab.sa p + 8) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega)
      | exact ok_nat (Tab.sa p + 16) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega)
      | exact ok_nat (Tab.sa p + 24) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega)
      | exact ok_nat (Tab.sa p) 8 (by unfold Tab.sa; omega) (by unfold Tab.sa; omega))
  set u5 := nuUp.res.toState u4
  have r5_k : RegsPreserved [.x5, .x6, .x8, .x9, .x24, .x25] u4 u5 := SymState.regsPreserved rfl u4 _
  have m5 : ∀ a, u5.getMem a =
      if a = BitVec.ofNat 64 (Tab.sa p + 24) then BitVec.ofNat 64 (hd1 sib)
      else if a = BitVec.ofNat 64 (Tab.sa p + 16) then BitVec.ofNat 64 es.length
      else if a = BitVec.ofNat 64 (Tab.sa p + 8) then BitVec.ofNat 64 (st + 1)
      else u4.getMem a := fun a => by
    simp only [u5, Result.toState_getMem, nuUp.res, memEval, Addr.eval, E.eval, BinOp.eval,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
      h4_8, h4_a5, h4_s6, ad8, BitVec.add_zero, h4_shift,
      Nat.mod_eq_of_lt hsh, hsib_addr, h4_sap_eq, hW_sib, lwu0_eq hsib_1 hsib_2,
      h4_index, h4_sap 8 (by decide), hst]
  have h5_np : u5.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n_p := by
    rw [m5, if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold Tab.sa at this; omega),
            if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold Tab.sa at this; omega),
            if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold Tab.sa at this; omega),
            show u4.getMem (BitVec.ofNat 64 (Tab.sa p)) = s.getMem (BitVec.ofNat 64 (Tab.sa p)) from by simpa using h4_sap 0 (by decide), hnp]
  have h5_s9 : u5.getReg .x25 = BitVec.ofNat 64 n_p := by
    simp only [u5, Result.toState_getReg, nuUp.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, memEval,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
      h4_8, h4_s6, BitVec.add_zero, ad8, h4_sap_eq]
    rw [show u4.getMem (BitVec.ofNat 64 (Tab.sa p)) = s.getMem (BitVec.ofNat 64 (Tab.sa p)) from by simpa using h4_sap 0 (by decide), hnp]
  have h5_c_out : ∀ a, Own T c a → u5.getMem (BitVec.ofNat 64 a) = u4.getMem (BitVec.ofNat 64 a) := fun a ha => by
    have hne : ∀ o, 8 ≤ o → o < 32 → BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (Tab.sa p + o) := fun o ho1 ho2 h => by
      have ha_lt := (own_scrZ hT hcN.2 ha).2
      have h' := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at h'
      exact hcp_ne (hT.sep c p a (by omega) hcN.2 hp1 (by omega) ha (Or.inl ⟨by omega, by omega⟩))
    rw [m5, if_neg (hne 24 (by decide) (by decide)), if_neg (hne 16 (by decide) (by decide)),
            if_neg (hne 8 (by decide) (by decide))]
  have h5_d_out : ∀ a, Own T d a → u5.getMem (BitVec.ofNat 64 a) = u4.getMem (BitVec.ofNat 64 a) := fun a ha => by
    have hne : ∀ o, 8 ≤ o → o < 32 → BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (Tab.sa p + o) := fun o ho1 ho2 h => by
      have ha_lt := (own_scrZ hT hdN.2 ha).2
      have h' := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at h'
      exact hdp_ne (hT.sep d p a (by omega) hdN.2 hp1 (by omega) ha (Or.inl ⟨by omega, by omega⟩))
    rw [m5, if_neg (hne 24 (by decide) (by decide)), if_neg (hne 16 (by decide) (by decide)),
            if_neg (hne 8 (by decide) (by decide))]
  have h5_cnt_c : u4.getMem (BitVec.ofNat 64 (Tab.sa c)) = BitVec.ofNat 64 (es.length + 1) := by
    rw [m4_out _ (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega : Tab.sa c < 2 ^ 64)]
      unfold Tab.sa; omega), m2, m1,
      if_pos rfl]
  have hN_u4 : NodeL T u4 c (es.length + 1) (es ++ [e]) := by
    have h48 : SameF 48 u2 u4 (T.eb c) (es ++ [e]).length := hSF_u4 48 (Or.inr rfl) (by decide)
    refine ⟨by simpa using h5_cnt_c, by simp; omega, by simp, hE_u4, fun j hj hge => by simp at hj; omega, ?_, hBk_u4⟩
    intro j hj
    rw [h48 j hj]
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < es.length
    · have hu2_eq : fld 48 u2 (T.eb c) j = fld 48 s (T.eb c) j := by
        unfold fld lw
        rw [m2, m1_out _ (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            bv_ofNat_toNat_of_lt (by omega : T.eb c + 24 * j + 16 < 2 ^ 64)]
          unfold Tab.sa; omega)]
      rw [hu2_eq]
      rcases hN.us j hjl with h0 | ⟨h1, htw⟩
      · exact Or.inl h0
      · refine Or.inr ⟨h1, ?_⟩
        unfold Twin at htw ⊢
        rw [List.getD_eq_getElem (es ++ [e]) (default : PEnt) (by simp; omega), List.getElem_append_left hjl,
            ← List.getD_eq_getElem es (default : PEnt) hjl, List.map_append, List.count_append]
        omega
    · have hje : j = es.length := by omega
      subst hje
      left
      unfold fld lw; rw [m2, m1]
      have hne2 : BitVec.ofNat 64 (T.eb c + 24 * es.length + 16) ≠ BitVec.ofNat 64 (Tab.sa c) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at this
        unfold Tab.sa at this; omega
      rw [if_neg hne2, if_pos rfl]; unfold linkPair
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have h5_wait : WaitAt T u5 p (st + 1) ((inB (T.bt d) ds (List.range rd_d) (e.v.toNat % 2 ^ T.bt c)).map
      (fun j => if (st + 1) % 2 = 1 then (es.length, j) else (j, es.length))) := by
    refine ⟨es.length, sib, rfl, ?_, ?_, ?_⟩
    · rw [m5, if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold Tab.sa at this; omega),
              if_pos rfl]
    · rw [m5, if_pos rfl]
    · have hch' := Chain.frameZ (n := ds.length) (fun k hk =>
        h5_d_out (T.eb d + 24 * k + 16) (Or.inr ⟨hdN, Or.inl ⟨by omega, by have := h4_D.room; omega⟩⟩)) sib hsib_lt hCh_sib
      have hd_eq : 2 * p + (st + 1) % 2 = d := rfl
      rw [hd_eq]; exact hch'
  have hst_all : Steps emuSignImage s (14 + k2 + 10 + k4 + 15) (20 + k2 + 10 + cyc4 + 15) u5 := by
    have h := (((s0.trans st2).trans sL0).trans st4).trans s5
    simpa only [nuApp.res, nuLnk0.res, nuUp.res] using h
  have hrow_ge : 64 ≤ T.row c := by have := row_kid (T := T) hp1 (Nat.mod_lt st (by decide : 0 < 2)); change T.row c = T.row p + 64 at this; omega
  have hrow_lt : T.row c < 2 ^ 64 := by unfold Tab.row; omega
  have hr_all : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x15, .x17, .x24, .x25, .x28, .x29, .x30, .x31] s u5 := fun q hq => by
    have h5 : q ∉ [Reg.x5, .x6, .x8, .x9, .x24, .x25] := by revert hq; cases q <;> decide
    have h4 : q ∉ [Reg.x5, .x10, .x28] := by revert hq; cases q <;> decide
    have h3 : q ∉ [Reg.x6, .x7, .x15, .x17, .x30] := by revert hq; cases q <;> decide
    have h2 : q ∉ [Reg.x6, .x17, .x31] := by revert hq; cases q <;> decide
    have h1 : q ∉ [Reg.x5, .x6, .x13, .x29, .x31] := by revert hq; cases q <;> decide
    exact (r5_k q h5).trans ((r4_k q h4).trans ((r3_k q h3).trans ((r2_k q h2).trans (r1_k q h1))))
  refine ⟨u5, 14 + k2 + 10 + k4 + 15, 20 + k2 + 10 + cyc4 + 15, by omega, by omega, hst_all,
    by simp [u5, Result.toState_pc, nuUp.res, E.eval]; decide,
    ⟨⟨by simp [u5, Result.toState_getReg, nuUp.res, RegFile.get, E.eval, BinOp.eval, show (1#64 : Word).toNat % 64 = 1 from rfl, h4_8, bv_shr1 c (by omega), hc_div],
      by simp [u5, Result.toState_getReg, nuUp.res, RegFile.get, E.eval, BinOp.eval, h4_9, bv_sub64 hrow_ge hrow_lt, hrow_p]⟩,
     by simp [u5, Result.toState_getReg, nuUp.res, RegFile.get, E.eval, BinOp.eval, show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl, h4_8, h4_s6, h4_sap_eq],
     h5_s9⟩,
    hN_u4.frameZ hcN h5_c_out, h4_D.frameZ hdN h5_d_out, h5_np,
    by rw [m5, if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold Tab.sa at this; omega),
               if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold Tab.sa at this; omega),
               if_pos rfl],
    h5_wait, hr_all,
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m5, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at ha; omega),
              if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at ha; omega),
              if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)] at ha; omega)]
      exact m_s_u4 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1])⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO

