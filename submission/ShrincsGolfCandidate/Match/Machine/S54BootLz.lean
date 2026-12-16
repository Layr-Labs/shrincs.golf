import ShrincsGolfCandidate.Match.Machine.S54BootLzData
import ShrincsGolfCandidate.Match.Machine.S54BootLift

/-! # LZSS Boot Expander Proofs (`S54BootLz`)

Proves `lz_kg_boot_run` (`12,360 B -> 10,956 B`) and `lz_sg_boot_run` (`66,996 B -> 51,672 B`)
for `lzKgImage` and `lzSgImage` over `S54BootLzData`. Strictly kernel-typechecked.
-/

namespace ShrincsGolfCandidate.S2769.Machine.BootLz

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.RodInit (load_ne load_word load_bytes len_bytes dataSt)
open ShrincsGolfCandidate.S2769.BootLift
open ShrincsGolfCandidate.S2769.Machine.BootNtt (W bv_add_inj_nat base_add_4k_even)
open ShrincsGolfCandidate.S2769.Machine.BootDp
open ShrincsGolfCandidate.S2769.Machine.Survive
  (DataAt paddedFoldTable dataSections dataSections_layout RO_FOLD_ODD RO_FOLD_EVEN
   fTables fTables_length offerBytes)
open ShrincsGolfCandidate.S2769.Machine.Survive.Keygen (table_size zeroPairs)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)
open ShrincsGolfCandidate.S2769.Machine.Sr.Packed
open ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

@[simp] private theorem getReg_setByte (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := rfl

private abbrev lzHeadBeqCode : List (BitVec 32) := lzV2Core.take 1
private abbrev lzTagCheckCode : List (BitVec 32) := (lzV2Core.drop 2).take 3
private abbrev lzLitPrepCode : List (BitVec 32) := (lzV2Core.drop 5).take 2
private abbrev lzByteInc5Code : List (BitVec 32) := (lzV2Core.drop 8).take 1
private abbrev lzByteNextCode : List (BitVec 32) := (lzV2Core.drop 10).take 2
private abbrev lzMatPrepCode : List (BitVec 32) := (lzV2Core.drop 14).take 10
private abbrev lzByteInc31Code : List (BitVec 32) := (lzV2Core.drop 25).take 1

shrincs_block lzCopyBlock := symRun {} lzCopyWords 0x1000#64 6
shrincs_block kgLzInit1Block := symRun {} kgLzInit1Code 0x1000#64 6
shrincs_block kgLzInit2Block := symRun {} kgLzInit2Code 0x1000#64 5
shrincs_block sgLzInit1Block := symRun {} sgLzInit1Code 0x1000#64 6
shrincs_block sgLzInit2Block := symRun {} sgLzInit2Code 0x1000#64 5
shrincs_block lzHeadBeqBlock := symRun {} lzHeadBeqCode 0x1000#64 2
shrincs_block lzTagCheckBlock := symRun {} lzTagCheckCode 0x1000#64 4
shrincs_block lzLitPrepBlock := symRun {} lzLitPrepCode 0x1000#64 3
shrincs_block lzByteInc5Block := symRun {} lzByteInc5Code 0x1000#64 2
shrincs_block lzByteNextBlock := symRun {} lzByteNextCode 0x1000#64 3
shrincs_block lzMatPrepBlock := symRun {} lzMatPrepCode 0x1000#64 11
shrincs_block lzByteInc31Block := symRun {} lzByteInc31Code 0x1000#64 2

/-! ### 1. Pure Nat, BitVec, & Memory Helpers -/

theorem drop_cons_of_lt {xs : List Byte} {i : Nat} (hi : i < xs.length) :
    xs.drop i = xs.getD i 0#8 :: xs.drop (i + 1) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons x xs' => rfl
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons x xs' =>
      have hi' : i < xs'.length := by simpa using hi
      simpa using ih hi'

theorem lzLitNat_some_le : ∀ n src acc acc' rest',
    lzLitNat n src acc = some (acc', rest') → n ≤ src.length
  | 0, _, _, _, _, _ => Nat.zero_le _
  | _ + 1, [], _, _, _, h => by simp [lzLitNat] at h
  | k + 1, _ :: xs, _, acc', rest', h =>
    Nat.succ_le_succ (lzLitNat_some_le k xs _ acc' rest' h)

theorem lzCopyNat_eq_slice (dist : Nat) (hdist : 0 < dist) :
    ∀ len ≤ dist, ∀ acc,
      acc * 2 ^ (8 * len) + (acc / 2 ^ (8 * (dist - len))) % 2 ^ (8 * len) =
        lzCopyNat (2 ^ (8 * (dist - 1))) len acc
  | 0, _, acc => by simp [lzCopyNat, Nat.mod_one]
  | len + 1, hle, acc => by
    have ih := lzCopyNat_eq_slice dist hdist len (by omega) (acc * 256 + (acc / 2 ^ (8 * (dist - 1))) % 256)
    set B := (acc / 2 ^ (8 * (dist - 1))) % 256
    set P := 2 ^ (8 * len)
    have hpow_succ : 2 ^ (8 * (len + 1)) = P * 256 := by
      rw [Nat.mul_add, pow_add]; rfl
    have hpow_d : 2 ^ (8 * (dist - len)) = 256 * 2 ^ (8 * (dist - (len + 1))) := by
      have : 8 * (dist - len) = 8 + 8 * (dist - (len + 1)) := by omega
      rw [this, pow_add]; rfl
    have hpow_diff : 2 ^ (8 * (dist - 1)) = 2 ^ (8 * (dist - (len + 1))) * P := by
      have : 8 * (dist - 1) = 8 * (dist - (len + 1)) + 8 * len := by omega
      rw [this, pow_add]
    have hdiv1 : (acc * 256 + B) / 2 ^ (8 * (dist - len)) = acc / 2 ^ (8 * (dist - (len + 1))) := by
      rw [hpow_d, ← Nat.div_div_eq_div_mul, Nat.add_comm (acc * 256) B,
        Nat.add_mul_div_right _ _ (by decide : 0 < 256), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
    have hmod_split :
        (acc / 2 ^ (8 * (dist - (len + 1)))) % (P * 256) =
          B * P + (acc / 2 ^ (8 * (dist - (len + 1)))) % P := by
      rw [Nat.mod_mul, Nat.div_div_eq_div_mul, ← hpow_diff, Nat.mul_comm P B]
      exact Nat.add_comm _ _
    have hnext_eq :
        (acc * 256 + B) * P + ((acc * 256 + B) / 2 ^ (8 * (dist - len))) % P =
          acc * (P * 256) + (acc / 2 ^ (8 * (dist - (len + 1)))) % (P * 256) := by
      rw [hdiv1, hmod_split]; ring
    conv_rhs => rw [lzCopyNat]
    change _ = lzCopyNat (2 ^ (8 * (dist - 1))) len (acc * 256 + B)
    rw [← ih, hpow_succ, hnext_eq]

theorem bytesToNatBE_shift (bs : List Byte) (acc : Nat) :
    bytesToNatBE bs acc = acc * 2 ^ (8 * bs.length) + bytesToNatBE bs 0 := by
  induction bs generalizing acc with
  | nil => simp [bytesToNatBE]
  | cons b bs ih =>
    rw [bytesToNatBE, bytesToNatBE, ih, ih (0 * 256 + b.toNat), Nat.zero_mul, Nat.zero_add,
      List.length_cons, Nat.mul_add, pow_add]
    ring

theorem bytesToNatBE_lt : ∀ bs : List Byte, bytesToNatBE bs 0 < 2 ^ (8 * bs.length)
  | [] => by simp [bytesToNatBE]
  | b :: bs => by
    rw [bytesToNatBE, bytesToNatBE_shift, Nat.zero_mul, Nat.zero_add, List.length_cons, Nat.mul_add, pow_add]
    have hb := b.isLt
    have ih := bytesToNatBE_lt bs
    have hpow : 0 < 2 ^ (8 * bs.length) := by positivity
    change b.toNat * 2 ^ (8 * bs.length) + bytesToNatBE bs 0 < 2 ^ (8 * bs.length) * 2 ^ 8
    nlinarith

theorem bytesToNatBE_byte : ∀ (bs : List Byte) (m : Nat), m < bs.length →
    (bytesToNatBE bs 0 / 2 ^ (8 * (bs.length - 1 - m))) % 256 = (bs.getD m 0#8).toNat
  | [], _, hm => by simp at hm
  | b :: bs, 0, _ => by
    rw [bytesToNatBE, bytesToNatBE_shift, Nat.zero_mul, Nat.zero_add, List.length_cons, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.add_comm (b.toNat * 2 ^ (8 * bs.length)),
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (bytesToNatBE_lt bs),
      Nat.zero_add, Nat.mod_eq_of_lt b.isLt]
    rfl
  | b :: bs, m + 1, hm => by
    have hm' : m < bs.length := by simpa using hm
    have ih := bytesToNatBE_byte bs m hm'
    have heq_len : (b :: bs).length - 1 - (m + 1) = bs.length - 1 - m := by simp; omega
    have hpow : 2 ^ (8 * bs.length) = 2 ^ (8 * (bs.length - 1 - m)) * 2 ^ (8 * (m + 1)) := by
      rw [← pow_add]; congr 1; omega
    have h256_dvd : 256 ∣ b.toNat * 2 ^ (8 * (m + 1)) := by
      have hpow2 : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
        rw [Nat.mul_add, pow_add, Nat.mul_comm]; rfl
      rw [hpow2]; exact ⟨b.toNat * 2 ^ (8 * m), by ring⟩
    rw [bytesToNatBE, bytesToNatBE_shift, Nat.zero_mul, Nat.zero_add, heq_len, hpow,
      show b.toNat * (2 ^ (8 * (bs.length - 1 - m)) * 2 ^ (8 * (m + 1))) =
        (b.toNat * 2 ^ (8 * (m + 1))) * 2 ^ (8 * (bs.length - 1 - m)) by ring,
      Nat.add_comm _ (bytesToNatBE bs 0),
      Nat.add_mul_div_right _ _ (by positivity), Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h256_dvd,
      Nat.add_zero, Nat.mod_mod, ih]
    rfl

theorem getByte_of_dataAt {bs : List Byte} {base : Nat} {s : MachineState}
    (hal : base % 8 = 0) (hbd : base + bs.length < 2 ^ 64)
    (h : DataAt bs base s) {m : Nat} (hm : m < bs.length) :
    s.getByte (W (base + m)) = bs.getD m 0#8 := by
  have hmem := h (m / 8) (by omega)
  have he := getByte_aligned_eq s (W base) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hal)
    (m / 8) (m % 8) (Nat.mod_lt m (by decide)) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  rw [bv_ofNat_toNat_of_lt (by omega), show 8 * (m / 8) + m % 8 = m by omega,
    bv_ofNat_add, hmem, extractByte_bytesToWordLE _ _ (Nat.mod_lt m (by decide))] at he
  rw [he, List.getElem?_take, if_pos (Nat.mod_lt m (by decide)), List.getElem?_drop,
    show 8 * (m / 8) + m % 8 = m by omega, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hm, Option.getD_some, Option.getD_some]

theorem dataAt_of_getByte_eq {bs : List Byte} {base : Nat} {s : MachineState}
    (hal : base % 8 = 0) (hlen8 : bs.length % 8 = 0) (hbd : base + bs.length < 2 ^ 64)
    (h : ∀ m < bs.length, s.getByte (W (base + m)) = bs.getD m 0#8) :
    DataAt bs base s := by
  intro i hi
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hlt8 : k % 8 < 8 := Nat.mod_lt k (by decide)
  have hi7 : 8 * i + k / 8 < bs.length := by omega
  have he := getByte_aligned_eq s (W base) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hal)
    i (k / 8) (by omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_add, h (8 * i + k / 8) hi7] at he
  have hrhs : extractByte (bytesToWordLE ((bs.drop (8 * i)).take 8)) (k / 8) = bs.getD (8 * i + k / 8) 0#8 := by
    rw [extractByte_bytesToWordLE _ _ (by omega), List.getElem?_take, if_pos (by omega),
      List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi7,
      Option.getD_some, Option.getD_some]
  have hb := congrArg (fun b : Byte => b.getLsbD (k % 8)) (he.symm.trans hrhs.symm)
  rw [extractByte_getLsbD, extractByte_getLsbD, show (k / 8) * 8 + k % 8 = k by omega,
    decide_eq_true hlt8, Bool.true_and, Bool.true_and] at hb
  exact hb

theorem bv_ofNat_and_7 {n : Nat} (hn : n < 256) : (W n &&& 7#64) = W (n % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]

theorem bv_ofNat_ushr3_and15 {n : Nat} (hn : n < 256) :
    ((W n >>> 3) &&& 15#64) = W ((n / 8) % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]

theorem bv_ofNat_and_128_bne0 (b : Byte) :
    (((b.zeroExtend 64) &&& 128#64) != 0#64) = decide (128 ≤ b.toNat) := by
  have hb := b.isLt
  have hze : b.zeroExtend 64 = W b.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [hze]
  by_cases h : b.toNat < 128
  · rw [decide_eq_false (by omega)]
    have hz : (W b.toNat &&& 128#64) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi7 : i = 7
      · subst hi7
        have hb7 : (W b.toNat).getLsbD 7 = false := by
          change Nat.testBit ((W b.toNat).toNat) 7 = false
          rw [bv_ofNat_toNat_of_lt (by omega)]; exact Nat.testBit_lt_two_pow h
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hb7, Bool.false_and]
      · have h128 : (128#64 : Word).getLsbD i = false := by
          change Nat.testBit 128 i = false
          rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hi7)
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h128, Bool.and_false]
    rw [hz]; rfl
  · rw [decide_eq_true (by omega), bne_iff_ne]
    intro heq
    have h7 := congrArg (fun x : Word => x.getLsbD 7) heq
    have hb7 : (W b.toNat).getLsbD 7 = true := by
      change Nat.testBit ((W b.toNat).toNat) 7 = true
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, show 2 ^ 7 = 128 from rfl]
      have : b.toNat / 128 = 1 := by omega
      simp [this]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hb7, Bool.true_and] at h7
    exact Bool.false_ne_true (h7.symm.trans rfl)

/-! ### 2. 64-bit Copy Loop & Byte-Level `lzV2Core` Soundness -/

theorem lz_copy_loop_run {im : Image} {loopPc : Word}
    (hcode : CodeAt im loopPc lzCopyWords)
    (srcBase dstBase count : Nat)
    (hs8 : srcBase % 8 = 0) (hd8 : dstBase % 8 = 0) (h1c : 1 ≤ count)
    (hsEnd : srcBase + 8 * count = 0x1000000)
    (hdHi : dstBase + 8 * count ≤ srcBase) :
    ∀ (rem i : Nat) (s : MachineState),
      1 ≤ rem → i + rem = count → s.pc = loopPc →
      s.getReg .x5 = W (srcBase + 8 * i) →
      s.getReg .x6 = W (dstBase + 8 * i) →
      s.getReg .x7 = W 0x1000000 →
      ∃ t, Steps im s (5 * rem) (5 * rem) t ∧
        t.pc = loopPc + 4 * 5 ∧
        t.getReg .x7 = W 0x1000000 ∧
        (∀ j, i ≤ j → j < count → t.getMem (W (dstBase + 8 * j)) = s.getMem (W (srcBase + 8 * j))) ∧
        MemEqOutside [(dstBase + 8 * i, dstBase + 8 * count)] s t := by
  intro rem
  induction rem with
  | zero => intro i s h1; omega
  | succ rem' ih =>
    intro i s _ hsum hp hx5 hx6 hx7
    have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
    have hoblig : lzCopyBlock.res.obligs s := by
      simp only [Result.obligs, lzCopyBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BitVec.add_zero, hx5, hx6]
      exact ⟨accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
    let u := lzCopyBlock.res.st.toState s (lzCopyBlock.res.pc.eval s + (loopPc - 0x1000#64))
    have hrun : Steps im s 5 5 u := symRun_reloc lzCopyBlock (by decide) hcode s hp hoblig
    have hu_dst : u.getMem (W (dstBase + 8 * i)) = s.getMem (W (srcBase + 8 * i)) := by
      simp only [u, SymState.toState_getMem, lzCopyBlock.res, memEval_cons,
        Addr.eval, E.eval, BitVec.add_zero, hx5, hx6, ↓reduceIte]
    have hu_out : MemEqOutside [(dstBase + 8 * i, dstBase + 8 * (i + 1))] s u := by
      apply SymState.memEqOutside
      intro kv hkv a ha
      have h1 := ha _ (List.mem_singleton.mpr rfl)
      simp only [lzCopyBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv
      simp only [Addr.eval, E.eval, BitVec.add_zero, hx6]
      intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : dstBase + 8 * i < 2 ^ 64)] at h1; omega
    have hu7 : u.getReg .x7 = W 0x1000000 := by
      have hr : RegsPreserved [.x5, .x6, .x28] s u := SymState.regsPreserved rfl s _
      exact (hr .x7 (by decide)).trans hx7
    cases rem' with
    | zero =>
      have hlast : srcBase + 8 * i + 8 = 0x1000000 := by omega
      have hbr : (W (srcBase + 8 * i) + 8#64 != W 0x1000000) = false := by
        rw [bv_ofNat_add, hlast, bne_self_eq_false]
      have hupc : u.pc = loopPc + 4 * 5 := by
        have hev : lzCopyBlock.res.pc.eval s =
            if (W (srcBase + 8 * i) + 8#64 != W 0x1000000) = true then 0x1000#64 else 0x1014#64 := by
          simp only [lzCopyBlock.res, E.eval, CmpOp.eval, BinOp.eval, hx5, hx7]
        dsimp only [u]
        rw [SymState.toState_pc, hev, hbr]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq loopPc _ _ rfl
      refine ⟨u, by simpa using hrun, hupc, hu7, ?_, by rwa [show i + 1 = count by omega] at hu_out⟩
      intro j hj1 hj2; obtain rfl : j = i := by omega
      exact hu_dst
    | succ rem'' =>
      have hne_loop : (W (srcBase + 8 * i) + 8#64 != W 0x1000000) = true := by
        rw [bne_iff_ne, bv_ofNat_add]
        intro heq; have hn := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega : srcBase + 8 * i + 8 < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by decide : 0x1000000 < 2 ^ 64)] at hn; omega
      have hupc : u.pc = loopPc := by
        have hev : lzCopyBlock.res.pc.eval s =
            if (W (srcBase + 8 * i) + 8#64 != W 0x1000000) = true then 0x1000#64 else 0x1014#64 := by
          simp only [lzCopyBlock.res, E.eval, CmpOp.eval, BinOp.eval, hx5, hx7]
        dsimp only [u]
        rw [SymState.toState_pc, hev, hne_loop]
        simp only [↓reduceIte]
        exact (bv_reloc_eq loopPc _ _ rfl).trans (BitVec.add_zero _)
      have hu5 : u.getReg .x5 = W (srcBase + 8 * (i + 1)) := by
        simp only [u, SymState.toState_getReg, lzCopyBlock.res, RegFile.get, E.eval, BinOp.eval, hx5]
        rw [show (8#64 : Word) = W 8 from rfl, bv_ofNat_add]; apply congrArg W; omega
      have hu6 : u.getReg .x6 = W (dstBase + 8 * (i + 1)) := by
        simp only [u, SymState.toState_getReg, lzCopyBlock.res, RegFile.get, E.eval, BinOp.eval, hx6]
        rw [show (8#64 : Word) = W 8 from rfl, bv_ofNat_add]; apply congrArg W; omega
      obtain ⟨t, hrun_ih, htpc, ht7, htdst, htout⟩ :=
        ih (i + 1) u (by omega) (by omega) hupc hu5 hu6 hu7
      refine ⟨t, Steps.of_eq (hrun.trans hrun_ih) (by omega) (by omega), htpc, ht7, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjeq : j = i
        · subst hjeq
          have ha_out : ∀ rng ∈ [(dstBase + 8 * (j + 1), dstBase + 8 * count)],
              (W (dstBase + 8 * j)).toNat < rng.1 ∨ rng.2 ≤ (W (dstBase + 8 * j)).toNat := by
            intro rng hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [htout _ ha_out]; exact hu_dst
        · have hs_src : u.getMem (W (srcBase + 8 * j)) = s.getMem (W (srcBase + 8 * j)) := by
            apply hu_out; intro rng hr
            rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [htdst j (by omega) hj2, hs_src]
      · intro a ha
        have h1 := ha _ (List.mem_singleton.mpr rfl)
        have ht := htout a (fun rng hr => by rw [List.mem_singleton.mp hr]; omega)
        have hu := hu_out a (fun rng hr => by rw [List.mem_singleton.mp hr]; omega)
        exact ht.trans hu

def StateBytesAt (s : MachineState) (dstBase outLen acc : Nat) : Prop :=
  acc < 2 ^ (8 * outLen) ∧
  ∀ m < outLen, (s.getByte (W (dstBase + m))).toNat = (acc / 2 ^ (8 * (outLen - 1 - m))) % 256

theorem StateBytesAt.push {s : MachineState} {dstBase outLen acc : Nat} {b : Byte}
    (hbd : dstBase + outLen + 1 ≤ 0x1000000)
    (hs : StateBytesAt s dstBase outLen acc) :
    StateBytesAt (s.setByte (W (dstBase + outLen)) b) dstBase (outLen + 1) (acc * 256 + b.toNat) := by
  have hb := b.isLt
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add, pow_add]
    have := hs.1
    change acc * 256 + b.toNat < 2 ^ (8 * outLen) * 2 ^ 8
    nlinarith
  · intro m hm
    by_cases hmeq : m = outLen
    · subst hmeq
      rw [getByte_setByte_eq, Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, pow_zero, Nat.div_one,
        Nat.mul_comm acc 256, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    · have hm_lt : m < outLen := by omega
      have hne : W (dstBase + m) ≠ W (dstBase + outLen) := by
        intro heq; have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; omega
      rw [getByte_setByte_ne _ _ _ _ hne, hs.2 m hm_lt]
      have hpow : 2 ^ (8 * (outLen + 1 - 1 - m)) = 2 ^ (8 * (outLen - 1 - m)) * 256 := by
        have : 8 * (outLen + 1 - 1 - m) = 8 * (outLen - 1 - m) + 8 := by omega
        rw [this, pow_add]; rfl
      rw [hpow, Nat.mul_comm (2 ^ (8 * (outLen - 1 - m))) 256, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm acc 256, Nat.mul_add_div (by decide : 0 < 256), Nat.div_eq_of_lt hb, Nat.add_zero]

theorem StateBytesAt.of_memEqOutside {s t : MachineState} {dstBase outLen acc : Nat}
    (h : StateBytesAt s dstBase outLen acc) (hbd : dstBase + outLen ≤ 0x1000000)
    (hm : MemEqOutside [(dstBase + outLen, 0x1000000)] s t) :
    StateBytesAt t dstBase outLen acc := by
  refine ⟨h.1, fun m hm_lt => ?_⟩
  have heq : t.getByte (W (dstBase + m)) = s.getByte (W (dstBase + m)) := by
    unfold MachineState.getByte
    congr 1
    apply hm
    intro rng hr
    rw [List.mem_singleton.mp hr, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [heq]; exact h.2 m hm_lt

private theorem lit_copy_loop_run {im : Image} {Q : Word}
    (hc : CodeAt im Q lzV2Core)
    (src : List Byte) (scratchBase dstBase : Nat)
    (hsb : scratchBase + src.length ≤ dstBase) (hd8 : dstBase % 8 = 0) :
    ∀ (len remSrc : Nat) (si outLen acc : Nat) (s : MachineState),
      1 ≤ len → len ≤ remSrc → si + remSrc = src.length →
      dstBase + outLen + len ≤ 0x1000000 →
      s.pc = Q + 28#64 →
      s.getReg .x5 = W (scratchBase + si) →
      s.getReg .x6 = W (dstBase + outLen) →
      s.getReg .x7 = W 0x1000000 →
      s.getReg .x30 = W (dstBase + outLen + len) →
      (∀ j, si ≤ j → j < src.length → s.getByte (W (scratchBase + j)) = src.getD j 0#8) →
      StateBytesAt s dstBase outLen acc →
      ∃ rest' acc' t,
        lzLitNat len (src.drop si) acc = some (acc', rest') ∧
        rest' = src.drop (si + len) ∧
        Steps im s (5 * len) (5 * len) t ∧
        t.pc = Q + 48#64 ∧
        t.getReg .x5 = W (scratchBase + (si + len)) ∧
        t.getReg .x6 = W (dstBase + outLen + len) ∧
        t.getReg .x7 = W 0x1000000 ∧
        (∀ j, si + len ≤ j → j < src.length → t.getByte (W (scratchBase + j)) = src.getD j 0#8) ∧
        StateBytesAt t dstBase (outLen + len) acc' ∧
        MemEqOutside [(dstBase, 0x1000000)] s t := by
  intro len
  induction len with
  | zero => intro _ _ _ _ s h1; omega
  | succ len' ih =>
    intro remSrc si outLen acc s _ hlen_le hsi_sum hbd hpc hx5 hx6 hx7 hx30 hsrc hbytes
    have hsi_lt : si < src.length := by omega
    have hdrop : src.drop si = src.getD si 0#8 :: src.drop (si + 1) := drop_cons_of_lt hsi_lt
    set b := src.getD si 0#8
    have hb_mem : s.getByte (s.getReg .x5 + signExtend12 0#12) = b := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact hsrc si (le_refl _) hsi_lt
    -- idx 7: LBU x29, 0(x5)
    have hf7 : fetch im s = some (.base (.LBU .x29 .x5 0#12)) := by
      rw [CodeAt.fetch_at hc 7 _ rfl s (by rw [hpc])]; rfl
    have hv7 : accessValid (s.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
    have st7 := Steps.of_lbu hf7 hv7
    set s1 := (s.setReg .x29 (b.zeroExtend 64)).setPC (s.pc + 4#64)
    have st7' : Steps im s 1 1 s1 := by rwa [hb_mem] at st7
    have hs1_pc : s1.pc = Q + 32#64 := by dsimp only [s1]; change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have h1_x5 : s1.getReg .x5 = W (scratchBase + si) := by
      simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x5 _ (by decide)]; exact hx5
    have h1_x6 : s1.getReg .x6 = W (dstBase + outLen) := by
      simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x6 _ (by decide)]; exact hx6
    have h1_x7 : s1.getReg .x7 = W 0x1000000 := by
      simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x7 _ (by decide)]; exact hx7
    have h1_x30 : s1.getReg .x30 = W (dstBase + outLen + (len' + 1)) := by
      simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x30 _ (by decide)]; exact hx30
    have h1_x29 : s1.getReg .x29 = b.zeroExtend 64 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
    -- idx 8: ADDI x5, x5, 1
    have hc8 : CodeAt im (Q + 32#64) lzByteInc5Code := by
      simpa [lzByteInc5Code] using CodeAt.sub hc 8 1 (by rw [lzV2Core_length]; decide)
    have hs1_ob : lzByteInc5Block.res.obligs s1 := by simp [Result.obligs, lzByteInc5Block.res, Oblig.all]
    have st8 := symRun_reloc lzByteInc5Block (by decide) hc8 s1 hs1_pc hs1_ob
    set s2 := lzByteInc5Block.res.st.toState s1 (lzByteInc5Block.res.pc.eval s1 + ((Q + 32#64) - 0x1000#64))
    have hs2_pc : s2.pc = Q + 36#64 := by
      simp only [s2, SymState.toState_pc, lzByteInc5Block.res, E.eval]
      exact bv_reloc_off Q _ _ _ rfl
    have hs2_x5 : s2.getReg .x5 = W (scratchBase + (si + 1)) := by
      simp only [s2, SymState.toState_getReg, lzByteInc5Block.res, RegFile.get, E.eval, BinOp.eval,
        h1_x5, show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
      apply congrArg W; omega
    have hs2_x6 : s2.getReg .x6 = W (dstBase + outLen) := by
      simp only [s2, SymState.toState_getReg, lzByteInc5Block.res, RegFile.get, E.eval, h1_x6]
    have hs2_x7 : s2.getReg .x7 = W 0x1000000 := by
      simp only [s2, SymState.toState_getReg, lzByteInc5Block.res, RegFile.get, E.eval, h1_x7]
    have hs2_x30 : s2.getReg .x30 = W (dstBase + outLen + (len' + 1)) := by
      simp only [s2, SymState.toState_getReg, lzByteInc5Block.res, RegFile.get, E.eval, h1_x30]
    have hs2_x29 : (s2.getReg .x29).truncate 8 = b := by
      have h29 : s2.getReg .x29 = b.zeroExtend 64 := by
        simp only [s2, SymState.toState_getReg, lzByteInc5Block.res, RegFile.get, E.eval, h1_x29]
      rw [h29]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
    have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, SymState.toState_getMem, lzByteInc5Block.res, memEval_nil, s1,
        MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- idx 9: SB x6, x29, 0
    have hf9 : fetch im s2 = some (.base (.SB .x6 .x29 0#12)) := by
      rw [CodeAt.fetch_at hc 9 _ rfl s2 (by rw [hs2_pc])]; rfl
    have ha9 : s2.getReg .x6 + signExtend12 0#12 = W (dstBase + outLen) := by
      rw [hs2_x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hv9 : accessValid (s2.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [ha9]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
    have st9 := Steps.of_sb hf9 hv9
    set s3 := (s2.setByte (W (dstBase + outLen)) b).setPC (s2.pc + 4#64)
    have st9' : Steps im s2 1 1 s3 := by rwa [ha9, hs2_x29] at st9
    have hs3_pc : s3.pc = Q + 40#64 := by dsimp only [s3]; change s2.pc + 4#64 = _; rw [hs2_pc, BitVec.add_assoc]; rfl
    -- idx 10..11: ADDI x6, 1; BNE x6, x30, -16
    have hc10 : CodeAt im (Q + 40#64) lzByteNextCode := by
      simpa [lzByteNextCode] using CodeAt.sub hc 10 2 (by rw [lzV2Core_length]; decide)
    have hs3_ob : lzByteNextBlock.res.obligs s3 := by simp [Result.obligs, lzByteNextBlock.res, Oblig.all]
    have st10 := symRun_reloc lzByteNextBlock (by decide) hc10 s3 hs3_pc hs3_ob
    set s4 := lzByteNextBlock.res.st.toState s3 (lzByteNextBlock.res.pc.eval s3 + ((Q + 40#64) - 0x1000#64))
    have hstep5 : Steps im s 5 5 s4 := ((st7'.trans st8).trans st9').trans st10
    have hs4_x5 : s4.getReg .x5 = W (scratchBase + (si + 1)) := by
      simp only [s4, SymState.toState_getReg, lzByteNextBlock.res, RegFile.get, E.eval, s3,
        MachineState.getReg_setPC, getReg_setByte, hs2_x5]
    have hs4_x6 : s4.getReg .x6 = W (dstBase + outLen + 1) := by
      simp only [s4, SymState.toState_getReg, lzByteNextBlock.res, RegFile.get, E.eval, BinOp.eval, s3,
        MachineState.getReg_setPC, getReg_setByte, hs2_x6, show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
    have hs4_x7 : s4.getReg .x7 = W 0x1000000 := by
      simp only [s4, SymState.toState_getReg, lzByteNextBlock.res, RegFile.get, E.eval, s3,
        MachineState.getReg_setPC, getReg_setByte, hs2_x7]
    have hs4_x30 : s4.getReg .x30 = W (dstBase + outLen + (len' + 1)) := by
      simp only [s4, SymState.toState_getReg, lzByteNextBlock.res, RegFile.get, E.eval, s3,
        MachineState.getReg_setPC, getReg_setByte, hs2_x30]
    have hs4_mem_eq : ∀ a, s4.getMem a = (s.setByte (W (dstBase + outLen)) b).getMem a := fun a => by
      simp only [s4, SymState.toState_getMem, lzByteNextBlock.res, memEval_nil, s3, MachineState.getMem_setPC,
        MachineState.setByte, hs2_mem]
      by_cases ha_eq : a = alignToDword (W (dstBase + outLen))
      · rw [ha_eq, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne ha_eq, MachineState.getMem_setMem_ne ha_eq, hs2_mem]
    have hs4_bytes : StateBytesAt s4 dstBase (outLen + 1) (acc * 256 + b.toNat) := by
      have hp' := StateBytesAt.push (b := b) (by omega) hbytes
      refine ⟨hp'.1, fun m hm => ?_⟩
      have hgb : s4.getByte (W (dstBase + m)) = (s.setByte (W (dstBase + outLen)) b).getByte (W (dstBase + m)) := by
        unfold MachineState.getByte; rw [hs4_mem_eq]
      rw [hgb]; exact hp'.2 m hm
    have hs4_out : MemEqOutside [(dstBase, 0x1000000)] s s4 := by
      intro a ha
      have h1 := ha _ (List.mem_singleton.mpr rfl)
      rw [hs4_mem_eq]
      apply getMem_setByte_ne; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega : dstBase + outLen < 2 ^ 64)] at ht
      omega
    have hs4_src : ∀ j, si + 1 ≤ j → j < src.length → s4.getByte (W (scratchBase + j)) = src.getD j 0#8 := fun j hj1 hj2 => by
      have hgb : s4.getByte (W (scratchBase + j)) = s.getByte (W (scratchBase + j)) := by
        unfold MachineState.getByte
        exact congrArg (fun w => extractByte w _)
          (hs4_out _ (fun rng hr => by
            rw [List.mem_singleton.mp hr, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega : scratchBase + j < 2 ^ 64)]
            omega))
      rw [hgb]; exact hsrc j (by omega) hj2
    have hraw : s4.pc =
        (if ((s3.getReg .x6 + 1#64) != s3.getReg .x30) = true then 0xff4#64 else 0x1008#64) +
          ((Q + 40#64) - 0x1000#64) := rfl
    have h3x6 : s3.getReg .x6 + 1#64 = W (dstBase + outLen + 1) := by
      simp only [s3, MachineState.getReg_setPC, getReg_setByte, hs2_x6,
        show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
    have h3x30 : s3.getReg .x30 = W (dstBase + outLen + (len' + 1)) := by
      simp only [s3, MachineState.getReg_setPC, getReg_setByte, hs2_x30]
    rw [h3x6, h3x30] at hraw
    cases len' with
    | zero =>
      have hdone_br : (W (dstBase + outLen + 1) != W (dstBase + outLen + (0 + 1))) = false := by
        rw [Nat.zero_add, bne_self_eq_false]
      have hs4_pc : s4.pc = Q + 48#64 := by
        rw [hraw, hdone_br, if_neg (by decide)]
        exact bv_reloc_off Q _ _ _ rfl
      refine ⟨src.drop (si + 1), acc * 256 + b.toNat, s4, ?_, rfl, hstep5, hs4_pc,
        hs4_x5, hs4_x6, hs4_x7, hs4_src, hs4_bytes, hs4_out⟩
      rw [hdrop, lzLitNat, lzLitNat]
    | succ len'' =>
      have hne_br : (W (dstBase + outLen + 1) != W (dstBase + outLen + (len'' + 1 + 1))) = true := by
        rw [bne_iff_ne]; intro heq; have ht := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at ht; omega
      have hs4_pc : s4.pc = Q + 28#64 := by
        rw [hraw, hne_br, if_pos rfl]
        exact bv_reloc_off Q _ _ _ rfl
      have hs4_x6' : s4.getReg .x6 = W (dstBase + (outLen + 1)) := by
        rw [hs4_x6, Nat.add_assoc]
      have hs4_x30' : s4.getReg .x30 = W (dstBase + (outLen + 1) + (len'' + 1)) := by
        rw [hs4_x30, show dstBase + outLen + (len'' + 1 + 1) = dstBase + (outLen + 1) + (len'' + 1) by omega]
      obtain ⟨rest', acc', t, hlz, hrest, hrun_ih, htpc, ht5, ht6, ht7, htsrc, htbytes, htout⟩ :=
        ih (remSrc - 1) (si + 1) (outLen + 1) (acc * 256 + b.toNat) s4
          (by omega) (by omega) (by omega) (by omega) hs4_pc hs4_x5 hs4_x6' hs4_x7 hs4_x30' hs4_src hs4_bytes
      refine ⟨rest', acc', t, ?_, ?_, Steps.of_eq (hstep5.trans hrun_ih) (by omega) (by omega), htpc,
        ?_, ?_, ht7, ?_, ?_, ?_⟩
      · rw [hdrop, lzLitNat]; exact hlz
      · rw [hrest, show si + 1 + (len'' + 1) = si + (len'' + 1 + 1) by omega]
      · rw [ht5, show si + 1 + (len'' + 1) = si + (len'' + 1 + 1) by omega]
      · rw [ht6, show dstBase + (outLen + 1) + (len'' + 1) = dstBase + outLen + (len'' + 1 + 1) by omega]
      · intro j hj1 hj2; exact htsrc j (by omega) hj2
      · rw [show outLen + (len'' + 1 + 1) = outLen + 1 + (len'' + 1) by omega]; exact htbytes
      · intro a ha
        exact (htout a ha).trans (hs4_out a ha)

private theorem mat_copy_loop_run {im : Image} {Q : Word}
    (hc : CodeAt im Q lzV2Core)
    (src : List Byte) (scratchBase dstBase : Nat)
    (hsb : scratchBase + src.length ≤ dstBase) (hd8 : dstBase % 8 = 0)
    (dist : Nat) (hdist : 0 < dist) :
    ∀ (len si outLen acc : Nat) (s : MachineState),
      1 ≤ len → dist ≤ outLen → dstBase + outLen + len ≤ 0x1000000 →
      s.pc = Q + 96#64 →
      s.getReg .x5 = W (scratchBase + si) →
      s.getReg .x6 = W (dstBase + outLen) →
      s.getReg .x7 = W 0x1000000 →
      s.getReg .x30 = W (dstBase + outLen + len) →
      s.getReg .x31 = W (dstBase + outLen - dist) →
      (∀ j, si ≤ j → j < src.length → s.getByte (W (scratchBase + j)) = src.getD j 0#8) →
      StateBytesAt s dstBase outLen acc →
      ∃ t,
        Steps im s (5 * len) (5 * len) t ∧
        t.pc = Q + 116#64 ∧
        t.getReg .x5 = W (scratchBase + si) ∧
        t.getReg .x6 = W (dstBase + outLen + len) ∧
        t.getReg .x7 = W 0x1000000 ∧
        (∀ j, si ≤ j → j < src.length → t.getByte (W (scratchBase + j)) = src.getD j 0#8) ∧
        StateBytesAt t dstBase (outLen + len) (lzCopyNat (2 ^ (8 * (dist - 1))) len acc) ∧
        MemEqOutside [(dstBase, 0x1000000)] s t := by
  intro len
  induction len with
  | zero => intro _ _ _ s h1; omega
  | succ len' ih =>
    intro si outLen acc s _ hdo hbd hpc hx5 hx6 hx7 hx30 hx31 hsrc hbytes
    set srcIdx := outLen - dist
    have hsrcIdx_lt : srcIdx < outLen := by omega
    have hdist_eq : outLen - 1 - srcIdx = dist - 1 := by omega
    set b := s.getByte (W (dstBase + srcIdx))
    have hb_nat : b.toNat = (acc / 2 ^ (8 * (dist - 1))) % 256 := by
      dsimp only [b]; rw [hbytes.2 srcIdx hsrcIdx_lt, hdist_eq]
    have ha24 : s.getReg .x31 + signExtend12 0#12 = W (dstBase + srcIdx) := by
      rw [hx31, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, show dstBase + outLen - dist = dstBase + srcIdx by omega]
    -- idx 24: LBU x29, 0(x31)
    have hf24 : fetch im s = some (.base (.LBU .x29 .x31 0#12)) := by
      rw [CodeAt.fetch_at hc 24 _ rfl s (by rw [hpc])]; rfl
    have hv24 : accessValid (s.getReg .x31 + signExtend12 0#12) 1 = true := by
      rw [ha24]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
    have st24 := Steps.of_lbu hf24 hv24
    set s1 := (s.setReg .x29 (b.zeroExtend 64)).setPC (s.pc + 4#64)
    have st24' : Steps im s 1 1 s1 := by rwa [ha24] at st24
    have hs1_pc : s1.pc = Q + 100#64 := by dsimp only [s1]; change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have h1_x5 : s1.getReg .x5 = W (scratchBase + si) := by
      simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x5 _ (by decide)]; exact hx5
    have h1_x6 : s1.getReg .x6 = W (dstBase + outLen) := by
      simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x6 _ (by decide)]; exact hx6
    have h1_x7 : s1.getReg .x7 = W 0x1000000 := by
      simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x7 _ (by decide)]; exact hx7
    have h1_x30 : s1.getReg .x30 = W (dstBase + outLen + (len' + 1)) := by
      simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x30 _ (by decide)]; exact hx30
    have h1_x31 : s1.getReg .x31 = W (dstBase + outLen - dist) := by
      simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x31 _ (by decide)]; exact hx31
    have h1_x29 : s1.getReg .x29 = b.zeroExtend 64 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
    -- idx 25: ADDI x31, x31, 1
    have hc25 : CodeAt im (Q + 100#64) lzByteInc31Code := by
      simpa [lzByteInc31Code] using CodeAt.sub hc 25 1 (by rw [lzV2Core_length]; decide)
    have hs1_ob : lzByteInc31Block.res.obligs s1 := by simp [Result.obligs, lzByteInc31Block.res, Oblig.all]
    have st25 := symRun_reloc lzByteInc31Block (by decide) hc25 s1 hs1_pc hs1_ob
    set s2 := lzByteInc31Block.res.st.toState s1 (lzByteInc31Block.res.pc.eval s1 + ((Q + 100#64) - 0x1000#64))
    have hs2_pc : s2.pc = Q + 104#64 := by
      simp only [s2, SymState.toState_pc, lzByteInc31Block.res, E.eval]
      exact bv_reloc_off Q _ _ _ rfl
    have hs2_x5 : s2.getReg .x5 = W (scratchBase + si) := by
      simp only [s2, SymState.toState_getReg, lzByteInc31Block.res, RegFile.get, E.eval, h1_x5]
    have hs2_x6 : s2.getReg .x6 = W (dstBase + outLen) := by
      simp only [s2, SymState.toState_getReg, lzByteInc31Block.res, RegFile.get, E.eval, h1_x6]
    have hs2_x7 : s2.getReg .x7 = W 0x1000000 := by
      simp only [s2, SymState.toState_getReg, lzByteInc31Block.res, RegFile.get, E.eval, h1_x7]
    have hs2_x30 : s2.getReg .x30 = W (dstBase + outLen + (len' + 1)) := by
      simp only [s2, SymState.toState_getReg, lzByteInc31Block.res, RegFile.get, E.eval, h1_x30]
    have hs2_x31 : s2.getReg .x31 = W (dstBase + (outLen + 1) - dist) := by
      simp only [s2, SymState.toState_getReg, lzByteInc31Block.res, RegFile.get, E.eval, BinOp.eval,
        h1_x31, show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
      apply congrArg W; omega
    have hs2_x29 : (s2.getReg .x29).truncate 8 = b := by
      have h29 : s2.getReg .x29 = b.zeroExtend 64 := by
        simp only [s2, SymState.toState_getReg, lzByteInc31Block.res, RegFile.get, E.eval, h1_x29]
      rw [h29]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
    have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, SymState.toState_getMem, lzByteInc31Block.res, memEval_nil, s1,
        MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- idx 26: SB x6, x29, 0
    have hf26 : fetch im s2 = some (.base (.SB .x6 .x29 0#12)) := by
      rw [CodeAt.fetch_at hc 26 _ rfl s2 (by rw [hs2_pc])]; rfl
    have ha26 : s2.getReg .x6 + signExtend12 0#12 = W (dstBase + outLen) := by
      rw [hs2_x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hv26 : accessValid (s2.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [ha26]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
    have st26 := Steps.of_sb hf26 hv26
    set s3 := (s2.setByte (W (dstBase + outLen)) b).setPC (s2.pc + 4#64)
    have st26' : Steps im s2 1 1 s3 := by rwa [ha26, hs2_x29] at st26
    have hs3_pc : s3.pc = Q + 108#64 := by dsimp only [s3]; change s2.pc + 4#64 = _; rw [hs2_pc, BitVec.add_assoc]; rfl
    -- idx 27..28: ADDI x6, 1; BNE x6, x30, -16
    have hc27 : CodeAt im (Q + 108#64) lzByteNextCode := by
      have hsub := CodeAt.sub hc 27 2 (by rw [lzV2Core_length]; decide)
      have h27 : (lzV2Core.drop 27).take 2 = lzByteNextCode := rfl
      rwa [h27] at hsub
    have hs3_ob : lzByteNextBlock.res.obligs s3 := by simp [Result.obligs, lzByteNextBlock.res, Oblig.all]
    have st27 := symRun_reloc lzByteNextBlock (by decide) hc27 s3 hs3_pc hs3_ob
    set s4 := lzByteNextBlock.res.st.toState s3 (lzByteNextBlock.res.pc.eval s3 + ((Q + 108#64) - 0x1000#64))
    have hstep5 : Steps im s 5 5 s4 := ((st24'.trans st25).trans st26').trans st27
    have hs4_x5 : s4.getReg .x5 = W (scratchBase + si) := by
      simp only [s4, SymState.toState_getReg, lzByteNextBlock.res, RegFile.get, E.eval, s3,
        MachineState.getReg_setPC, getReg_setByte, hs2_x5]
    have hs4_x6 : s4.getReg .x6 = W (dstBase + outLen + 1) := by
      simp only [s4, SymState.toState_getReg, lzByteNextBlock.res, RegFile.get, E.eval, BinOp.eval, s3,
        MachineState.getReg_setPC, getReg_setByte, hs2_x6, show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
    have hs4_x7 : s4.getReg .x7 = W 0x1000000 := by
      simp only [s4, SymState.toState_getReg, lzByteNextBlock.res, RegFile.get, E.eval, s3,
        MachineState.getReg_setPC, getReg_setByte, hs2_x7]
    have hs4_x30 : s4.getReg .x30 = W (dstBase + outLen + (len' + 1)) := by
      simp only [s4, SymState.toState_getReg, lzByteNextBlock.res, RegFile.get, E.eval, s3,
        MachineState.getReg_setPC, getReg_setByte, hs2_x30]
    have hs4_x31 : s4.getReg .x31 = W (dstBase + (outLen + 1) - dist) := by
      simp only [s4, SymState.toState_getReg, lzByteNextBlock.res, RegFile.get, E.eval, s3,
        MachineState.getReg_setPC, getReg_setByte, hs2_x31]
    have hs4_mem_eq : ∀ a, s4.getMem a = (s.setByte (W (dstBase + outLen)) b).getMem a := fun a => by
      simp only [s4, SymState.toState_getMem, lzByteNextBlock.res, memEval_nil, s3, MachineState.getMem_setPC,
        MachineState.setByte, hs2_mem]
      by_cases ha_eq : a = alignToDword (W (dstBase + outLen))
      · rw [ha_eq, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne ha_eq, MachineState.getMem_setMem_ne ha_eq, hs2_mem]
    have hs4_bytes : StateBytesAt s4 dstBase (outLen + 1) (acc * 256 + (acc / 2 ^ (8 * (dist - 1))) % 256) := by
      have hp' := StateBytesAt.push (b := b) (by omega) hbytes
      rw [hb_nat] at hp'
      refine ⟨hp'.1, fun m hm => ?_⟩
      have hgb : s4.getByte (W (dstBase + m)) = (s.setByte (W (dstBase + outLen)) b).getByte (W (dstBase + m)) := by
        unfold MachineState.getByte; rw [hs4_mem_eq]
      rw [hgb]; exact hp'.2 m hm
    have hs4_out : MemEqOutside [(dstBase, 0x1000000)] s s4 := by
      intro a ha
      have h1 := ha _ (List.mem_singleton.mpr rfl)
      rw [hs4_mem_eq]
      apply getMem_setByte_ne; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega : dstBase + outLen < 2 ^ 64)] at ht
      omega
    have hs4_src : ∀ j, si ≤ j → j < src.length → s4.getByte (W (scratchBase + j)) = src.getD j 0#8 := fun j hj1 hj2 => by
      have hgb : s4.getByte (W (scratchBase + j)) = s.getByte (W (scratchBase + j)) := by
        unfold MachineState.getByte
        exact congrArg (fun w => extractByte w _)
          (hs4_out _ (fun rng hr => by
            rw [List.mem_singleton.mp hr, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega : scratchBase + j < 2 ^ 64)]
            omega))
      rw [hgb]; exact hsrc j hj1 hj2
    have hraw : s4.pc =
        (if ((s3.getReg .x6 + 1#64) != s3.getReg .x30) = true then 0xff4#64 else 0x1008#64) +
          ((Q + 108#64) - 0x1000#64) := rfl
    have h3x6 : s3.getReg .x6 + 1#64 = W (dstBase + outLen + 1) := by
      simp only [s3, MachineState.getReg_setPC, getReg_setByte, hs2_x6,
        show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
    have h3x30 : s3.getReg .x30 = W (dstBase + outLen + (len' + 1)) := by
      simp only [s3, MachineState.getReg_setPC, getReg_setByte, hs2_x30]
    rw [h3x6, h3x30] at hraw
    cases len' with
    | zero =>
      have hdone_br : (W (dstBase + outLen + 1) != W (dstBase + outLen + (0 + 1))) = false := by
        rw [Nat.zero_add, bne_self_eq_false]
      have hs4_pc : s4.pc = Q + 116#64 := by
        rw [hraw, hdone_br, if_neg (by decide)]
        exact bv_reloc_off Q _ _ _ rfl
      refine ⟨s4, hstep5, hs4_pc, hs4_x5, hs4_x6, hs4_x7, hs4_src, ?_, hs4_out⟩
      simpa [lzCopyNat] using hs4_bytes
    | succ len'' =>
      have hne_br : (W (dstBase + outLen + 1) != W (dstBase + outLen + (len'' + 1 + 1))) = true := by
        rw [bne_iff_ne]; intro heq; have ht := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at ht; omega
      have hs4_pc : s4.pc = Q + 96#64 := by
        rw [hraw, hne_br, if_pos rfl]
        exact bv_reloc_off Q _ _ _ rfl
      have hs4_x6' : s4.getReg .x6 = W (dstBase + (outLen + 1)) := by rw [hs4_x6, Nat.add_assoc]
      have hs4_x30' : s4.getReg .x30 = W (dstBase + (outLen + 1) + (len'' + 1)) := by
        rw [hs4_x30, show dstBase + outLen + (len'' + 1 + 1) = dstBase + (outLen + 1) + (len'' + 1) by omega]
      obtain ⟨t, hrun_ih, htpc, ht5, ht6, ht7, htsrc, htbytes, htout⟩ :=
        ih si (outLen + 1) (acc * 256 + (acc / 2 ^ (8 * (dist - 1))) % 256) s4
          (by omega) (by omega) (by omega) hs4_pc hs4_x5 hs4_x6' hs4_x7 hs4_x30' hs4_x31 hs4_src hs4_bytes
      refine ⟨t, Steps.of_eq (hstep5.trans hrun_ih) (by omega) (by omega), htpc, ht5, ?_, ht7, htsrc, ?_, ?_⟩
      · rw [ht6, show dstBase + (outLen + 1) + (len'' + 1) = dstBase + outLen + (len'' + 1 + 1) by omega]
      · rw [show outLen + (len'' + 1 + 1) = outLen + 1 + (len'' + 1) by omega, lzCopyNat]
        exact htbytes
      · intro a ha
        exact (htout a ha).trans (hs4_out a ha)

private theorem lzDecNat_cons_succ (fuel : Nat) (tag : Byte) (rest : List Byte)
    (acc rem' outLen steps : Nat) :
    lzDecNat (fuel + 1) (tag :: rest) acc (rem' + 1) outLen steps =
      if tag.toNat < 128 then
        let len := tag.toNat + 1
        if rem' + 1 < len then none
        else match lzLitNat len rest acc with
          | none => none
          | some (acc', rest') =>
            lzDecNat fuel rest' acc' (rem' + 1 - len) (outLen + len) (steps + 8 + 5 * len)
      else
        match rest with
        | [] => none
        | lo :: rest' =>
          let dist := ((tag.toNat % 8) * 256 + lo.toNat) + 1
          let len := ((tag.toNat / 8) % 16) + 3
          if rem' + 1 < len ∨ outLen < dist then none
          else
            let acc' :=
              if len ≤ dist then
                let p := 2 ^ (8 * len)
                acc * p + (acc / 2 ^ (8 * (dist - len))) % p
              else
                lzCopyNat (2 ^ (8 * (dist - 1))) len acc
            lzDecNat fuel rest' acc' (rem' + 1 - len) (outLen + len) (steps + 17 + 5 * len) := rfl

private theorem dec_steps_ge : ∀ fuel rest acc rem outLen steps finalAcc totalSteps,
    lzDecNat fuel rest acc rem outLen steps = some (finalAcc, totalSteps) →
    steps < totalSteps
  | _, _, _, 0, _, steps, _, totalSteps, h => by
    simp only [lzDecNat, Option.some.injEq, Prod.mk.injEq] at h; omega
  | 0, _, _, _ + 1, _, _, _, _, h => by simp [lzDecNat] at h
  | _ + 1, [], _, _ + 1, _, _, _, _, h => by simp [lzDecNat] at h
  | fuel + 1, tag :: rest, acc, rem + 1, outLen, steps, finalAcc, totalSteps, h => by
    rw [lzDecNat_cons_succ] at h; dsimp only at h
    by_cases htag : tag.toNat < 128
    · rw [if_pos htag] at h
      by_cases hrem : rem + 1 < tag.toNat + 1
      · rw [if_pos hrem] at h; cases h
      · rw [if_neg hrem] at h
        cases hlit : lzLitNat (tag.toNat + 1) rest acc with
        | none => rw [hlit] at h; cases h
        | some p =>
          rw [hlit] at h
          have hsub := dec_steps_ge fuel p.2 p.1 (rem + 1 - (tag.toNat + 1)) (outLen + (tag.toNat + 1))
            (steps + 8 + 5 * (tag.toNat + 1)) finalAcc totalSteps h
          omega
    · rw [if_neg htag] at h
      cases rest with
      | nil => cases h
      | cons lo rest' =>
        dsimp only at h
        by_cases hbad : rem + 1 < ((tag.toNat / 8) % 16) + 3 ∨ outLen < ((tag.toNat % 8) * 256 + lo.toNat) + 1
        · rw [if_pos hbad] at h; cases h
        · rw [if_neg hbad] at h
          have hsub := dec_steps_ge fuel rest' _ (rem + 1 - (((tag.toNat / 8) % 16) + 3))
            (outLen + (((tag.toNat / 8) % 16) + 3))
            (steps + 17 + 5 * (((tag.toNat / 8) % 16) + 3)) finalAcc totalSteps h
          omega

theorem lz_v2_run {im : Image} {Q : Word}
    (hc : CodeAt im Q lzV2Core)
    (src : List Byte) (scratchBase dstBase : Nat)
    (hsb : scratchBase + src.length ≤ dstBase) (hd8 : dstBase % 8 = 0)
    (hdlo : dstBase < 0x1000000) :
    ∀ (fuel : Nat) (si rem outLen acc steps finalAcc totalSteps : Nat) (s : MachineState),
      outLen + rem = 0x1000000 - dstBase →
      si ≤ src.length →
      lzDecNat fuel (src.drop si) acc rem outLen steps = some (finalAcc, totalSteps) →
      s.pc = Q →
      s.getReg .x5 = W (scratchBase + si) →
      s.getReg .x6 = W (dstBase + outLen) →
      s.getReg .x7 = W 0x1000000 →
      (∀ j, si ≤ j → j < src.length → s.getByte (W (scratchBase + j)) = src.getD j 0#8) →
      StateBytesAt s dstBase outLen acc →
      ∃ t, Steps im s (totalSteps - steps) (totalSteps - steps) t ∧
        t.pc = Q + 120#64 ∧
        StateBytesAt t dstBase (outLen + rem) finalAcc ∧
        MemEqOutside [(dstBase, 0x1000000)] s t := by
  intro fuel
  induction fuel with
  | zero =>
    intro si rem outLen acc steps finalAcc totalSteps s hsum _ hdec hpc _ hx6 hx7 _ hbytes
    cases rem with
    | zero =>
      simp only [lzDecNat, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      have hbeq : (s.getReg .x6 == s.getReg .x7) = true :=
        beq_iff_eq.mpr (by rw [hx6, hx7, show dstBase + outLen = 0x1000000 by omega])
      have hc0 : CodeAt im Q lzHeadBeqCode := by
        simpa [lzHeadBeqCode] using CodeAt.sub hc 0 1 (by rw [lzV2Core_length]; decide)
      let u := lzHeadBeqBlock.res.st.toState s (lzHeadBeqBlock.res.pc.eval s + (Q - 0x1000#64))
      have hrun := symRun_reloc lzHeadBeqBlock (by decide) hc0 s hpc (by simp [Result.obligs, lzHeadBeqBlock.res, Oblig.all])
      have hupc : u.pc = Q + 120#64 := by
        have hev : lzHeadBeqBlock.res.pc.eval s =
            if (s.getReg .x6 == s.getReg .x7) = true then 0x1078#64 else 0x1004#64 := rfl
        dsimp only [u]; rw [SymState.toState_pc, hev, hbeq, if_pos rfl]; exact bv_reloc_eq Q _ _ rfl
      have hmem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      have hst1 : lzHeadBeqBlock.res.steps = 1 := rfl
      have hcy1 : lzHeadBeqBlock.res.cycles = 1 := rfl
      refine ⟨u, Steps.of_eq hrun (by rw [hst1]; omega) (by rw [hcy1]; omega), hupc, ?_, fun a _ => hmem a⟩
      simpa [Nat.add_zero] using StateBytesAt.of_memEqOutside hbytes (by omega) (fun a _ => hmem a)
    | succ => simp [lzDecNat] at hdec
  | succ fuel' ih =>
    intro si rem outLen acc steps finalAcc totalSteps s hsum hsi_le hdec hpc hx5 hx6 hx7 hsrc hbytes
    cases rem with
    | zero =>
      simp only [lzDecNat, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      have hdone : (s.getReg .x6 == s.getReg .x7) = true :=
        beq_iff_eq.mpr (by rw [hx6, hx7, show dstBase + outLen = 0x1000000 by omega])
      have hc0 : CodeAt im Q lzHeadBeqCode := by
        simpa [lzHeadBeqCode] using CodeAt.sub hc 0 1 (by rw [lzV2Core_length]; decide)
      let u := lzHeadBeqBlock.res.st.toState s (lzHeadBeqBlock.res.pc.eval s + (Q - 0x1000#64))
      have hrun := symRun_reloc lzHeadBeqBlock (by decide) hc0 s hpc (by simp [Result.obligs, lzHeadBeqBlock.res, Oblig.all])
      have hupc : u.pc = Q + 120#64 := by
        have hev : lzHeadBeqBlock.res.pc.eval s =
            if (s.getReg .x6 == s.getReg .x7) = true then 0x1078#64 else 0x1004#64 := rfl
        dsimp only [u]; rw [SymState.toState_pc, hev, hdone, if_pos rfl]; exact bv_reloc_eq Q _ _ rfl
      have hmem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      have hst1 : lzHeadBeqBlock.res.steps = 1 := rfl
      have hcy1 : lzHeadBeqBlock.res.cycles = 1 := rfl
      refine ⟨u, Steps.of_eq hrun (by rw [hst1]; omega) (by rw [hcy1]; omega), hupc, ?_, fun a _ => hmem a⟩
      simpa [Nat.add_zero] using StateBytesAt.of_memEqOutside hbytes (by omega) (fun a _ => hmem a)
    | succ rem' =>
      set r := rem' + 1
      have hne_end : (s.getReg .x6 == s.getReg .x7) = false := by
        apply beq_false_of_ne; rw [hx6, hx7]; intro heq
        have ht := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)] at ht; omega
      cases hdrop_eq : src.drop si with
      | nil => rw [hdrop_eq] at hdec; simp only [r, lzDecNat] at hdec; cases hdec
      | cons tag rest =>
        have hsi_lt : si < src.length := by
          by_contra hge
          rw [List.drop_eq_nil_of_le (by omega)] at hdrop_eq; cases hdrop_eq
        have hdrop1 : src.drop (si + 1) = rest := by
          have h := congrArg (List.drop 1) hdrop_eq
          rw [List.drop_drop] at h; exact h
        have htag_eq : src.getD si 0#8 = tag := by
          have hs_e : src[si]? = some tag := by
            have h0 : (src.drop si)[0]? = some tag := by rw [hdrop_eq]; rfl
            rwa [List.getElem?_drop, Nat.add_zero] at h0
          rw [List.getD_eq_getElem?_getD, hs_e, Option.getD_some]
        -- idx 0: BEQ (not taken) -> Q + 4
        have hc0 : CodeAt im Q lzHeadBeqCode := by
          simpa [lzHeadBeqCode] using CodeAt.sub hc 0 1 (by rw [lzV2Core_length]; decide)
        let u0 := lzHeadBeqBlock.res.st.toState s (lzHeadBeqBlock.res.pc.eval s + (Q - 0x1000#64))
        have hr0 := symRun_reloc lzHeadBeqBlock (by decide) hc0 s hpc (by simp [Result.obligs, lzHeadBeqBlock.res, Oblig.all])
        have hu0_pc : u0.pc = Q + 4#64 := by
          have hev : lzHeadBeqBlock.res.pc.eval s =
              if (s.getReg .x6 == s.getReg .x7) = true then 0x1078#64 else 0x1004#64 := rfl
          dsimp only [u0]; rw [SymState.toState_pc, hev, hne_end, if_neg (by decide)]; exact bv_reloc_eq Q _ _ rfl
        have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
        have hu0_r : ∀ rg, u0.getReg rg = s.getReg rg := fun rg =>
          (SymState.regsPreserved rfl s _ : RegsPreserved [] s u0) rg (by simp)
        -- idx 1: LBU x28, 0(x5) -> Q + 8
        have hf1 : fetch im u0 = some (.base (.LBU .x28 .x5 0#12)) := by
          rw [CodeAt.fetch_at hc 1 _ rfl u0 (by rw [hu0_pc])]; rfl
        have ha1 : u0.getReg .x5 + signExtend12 0#12 = W (scratchBase + si) := by
          rw [hu0_r, hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have hv1 : accessValid (u0.getReg .x5 + signExtend12 0#12) 1 = true := by
          rw [ha1]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
        have st1 := Steps.of_lbu hf1 hv1
        have hgb1 : u0.getByte (W (scratchBase + si)) = tag := by
          unfold MachineState.getByte; rw [hu0_mem]; exact (hsrc si (le_refl _) hsi_lt).trans htag_eq
        let u1 := (u0.setReg .x28 (tag.zeroExtend 64)).setPC (u0.pc + 4#64)
        have hr1 : Steps im u0 1 1 u1 := by rwa [ha1, hgb1] at st1
        have hu1_pc : u1.pc = Q + 8#64 := by dsimp only [u1]; change u0.pc + 4#64 = _; rw [hu0_pc, BitVec.add_assoc]; rfl
        have h1_x5 : u1.getReg .x5 = W (scratchBase + si) := by
          simp only [u1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x28 .x5 _ (by decide), hu0_r, hx5]
        have h1_x6 : u1.getReg .x6 = W (dstBase + outLen) := by
          simp only [u1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x28 .x6 _ (by decide), hu0_r, hx6]
        have h1_x7 : u1.getReg .x7 = W 0x1000000 := by
          simp only [u1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x28 .x7 _ (by decide), hu0_r, hx7]
        have h1_x28 : u1.getReg .x28 = tag.zeroExtend 64 := by
          simp only [u1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
        -- idx 2..4: tagCheck -> Q + 20 or Q + 52
        have hc2 : CodeAt im (Q + 8#64) lzTagCheckCode := by
          simpa [lzTagCheckCode] using CodeAt.sub hc 2 3 (by rw [lzV2Core_length]; decide)
        let u2 := lzTagCheckBlock.res.st.toState u1 (lzTagCheckBlock.res.pc.eval u1 + ((Q + 8#64) - 0x1000#64))
        have hr2 := symRun_reloc lzTagCheckBlock (by decide) hc2 u1 hu1_pc (by simp [Result.obligs, lzTagCheckBlock.res, Oblig.all])
        have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => by
          simp only [u2, SymState.toState_getMem, lzTagCheckBlock.res, memEval_nil, u1,
            MachineState.getMem_setPC, MachineState.getMem_setReg, hu0_mem]
        have hu2_x5 : u2.getReg .x5 = W (scratchBase + (si + 1)) := by
          simp only [u2, SymState.toState_getReg, lzTagCheckBlock.res, RegFile.get, E.eval, BinOp.eval,
            h1_x5, show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
          apply congrArg W; omega
        have hu2_x6 : u2.getReg .x6 = W (dstBase + outLen) := by
          simp only [u2, SymState.toState_getReg, lzTagCheckBlock.res, RegFile.get, E.eval, h1_x6]
        have hu2_x7 : u2.getReg .x7 = W 0x1000000 := by
          simp only [u2, SymState.toState_getReg, lzTagCheckBlock.res, RegFile.get, E.eval, h1_x7]
        have hu2_x28 : u2.getReg .x28 = W tag.toNat := by
          simp only [u2, SymState.toState_getReg, lzTagCheckBlock.res, RegFile.get, E.eval, h1_x28]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
        have hraw2 : u2.pc =
            (if ((u1.getReg .x28 &&& 128#64) != 0#64) = true then 0x102c#64 else 0x100c#64) +
              ((Q + 8#64) - 0x1000#64) := by
          simp only [u2, SymState.toState_pc, lzTagCheckBlock.res, E.eval, BinOp.eval, CmpOp.eval]
          rfl
        rw [h1_x28, bv_ofNat_and_128_bne0] at hraw2
        by_cases htag : tag.toNat < 128
        · -- Literal token
          dsimp only [r] at hdec
          rw [hdrop_eq, lzDecNat_cons_succ] at hdec
          dsimp only at hdec
          rw [if_pos htag] at hdec
          set len := tag.toNat + 1
          by_cases hrem : r < len
          · rw [if_pos (show rem' + 1 < len from hrem)] at hdec; cases hdec
          · rw [if_neg (show ¬(rem' + 1 < len) from hrem)] at hdec
            cases hlit : lzLitNat len rest acc with
            | none => rw [hlit] at hdec; cases hdec
            | some p =>
              rcases p with ⟨acc1, rest1⟩
              rw [hlit] at hdec
              have hlen_src : len ≤ src.length - (si + 1) := by
                have hle := lzLitNat_some_le len rest acc acc1 rest1 hlit
                rw [← hdrop1, List.length_drop] at hle; exact hle
              have hu2_pc : u2.pc = Q + 20#64 := by
                rw [hraw2, decide_eq_false (by omega), if_neg (by decide)]
                exact bv_reloc_off Q _ _ _ rfl
              -- idx 5..6: litPrep
              have hc5 : CodeAt im (Q + 20#64) lzLitPrepCode := by
                simpa [lzLitPrepCode] using CodeAt.sub hc 5 2 (by rw [lzV2Core_length]; decide)
              let u3 := lzLitPrepBlock.res.st.toState u2 (lzLitPrepBlock.res.pc.eval u2 + ((Q + 20#64) - 0x1000#64))
              have hr3 := symRun_reloc lzLitPrepBlock (by decide) hc5 u2 hu2_pc (by simp [Result.obligs, lzLitPrepBlock.res, Oblig.all])
              have hu3_pc : u3.pc = Q + 28#64 := by
                simp only [u3, SymState.toState_pc, lzLitPrepBlock.res, E.eval]; exact bv_reloc_off Q _ _ _ rfl
              have hu3_x5 : u3.getReg .x5 = W (scratchBase + (si + 1)) := by
                simp only [u3, SymState.toState_getReg, lzLitPrepBlock.res, RegFile.get, E.eval, hu2_x5]
              have hu3_x6 : u3.getReg .x6 = W (dstBase + outLen) := by
                simp only [u3, SymState.toState_getReg, lzLitPrepBlock.res, RegFile.get, E.eval, hu2_x6]
              have hu3_x7 : u3.getReg .x7 = W 0x1000000 := by
                simp only [u3, SymState.toState_getReg, lzLitPrepBlock.res, RegFile.get, E.eval, hu2_x7]
              have hu3_x30 : u3.getReg .x30 = W (dstBase + outLen + len) := by
                simp only [u3, SymState.toState_getReg, lzLitPrepBlock.res, RegFile.get, E.eval, BinOp.eval,
                  hu2_x6, hu2_x28, show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
                apply congrArg W; omega
              have hu3_mem : ∀ a, u3.getMem a = s.getMem a := fun a => by
                simp only [u3, SymState.toState_getMem, lzLitPrepBlock.res, memEval_nil, hu2_mem]
              have hu3_src : ∀ j, si + 1 ≤ j → j < src.length → u3.getByte (W (scratchBase + j)) = src.getD j 0#8 :=
                fun j hj1 hj2 => by unfold MachineState.getByte; rw [hu3_mem]; exact hsrc j (by omega) hj2
              have hu3_bytes : StateBytesAt u3 dstBase outLen acc := by
                refine ⟨hbytes.1, fun m hm => ?_⟩
                have : u3.getByte (W (dstBase + m)) = s.getByte (W (dstBase + m)) := by
                  unfold MachineState.getByte; rw [hu3_mem]
                rw [this]; exact hbytes.2 m hm
              -- idx 7..11: lit_copy_loop_run
              obtain ⟨rest', acc', u4, hlit', hrest', hr4, hu4_pc, hu4_x5, hu4_x6, hu4_x7, hu4_src, hu4_bytes, hu4_out⟩ :=
                lit_copy_loop_run hc src scratchBase dstBase hsb hd8 len (src.length - (si + 1)) (si + 1) outLen acc u3
                  (by omega) hlen_src (by omega) (by omega) hu3_pc hu3_x5 hu3_x6 hu3_x7 hu3_x30 hu3_src hu3_bytes
              rw [hdrop1, hlit] at hlit'
              simp only [Option.some.injEq, Prod.mk.injEq] at hlit'
              rcases hlit' with ⟨hacc_eq, hrest_eq⟩
              subst hacc_eq; subst hrest_eq
              -- idx 12: JAL x0, -48 -> Q
              have hf12 : fetch im u4 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-48)))) := by
                rw [CodeAt.fetch_at hc 12 _ rfl u4 (by rw [hu4_pc])]; rfl
              let u5 := u4.setPC (u4.pc + signExtend21 (BitVec.ofInt 21 (-48)))
              have hr5 : Steps im u4 1 1 u5 := Steps.of_j hf12
              have hu5_pc : u5.pc = Q := by
                dsimp only [u5]; rw [hu4_pc, BitVec.add_assoc, show (48#64 : Word) + signExtend21 (BitVec.ofInt 21 (-48)) = 0#64 from rfl, BitVec.add_zero]; rfl
              have hu5_mem : ∀ a, u5.getMem a = u4.getMem a := fun _ => MachineState.getMem_setPC
              have hu5_bytes : StateBytesAt u5 dstBase (outLen + len) acc1 := by
                refine ⟨hu4_bytes.1, fun m hm => ?_⟩
                have : u5.getByte (W (dstBase + m)) = u4.getByte (W (dstBase + m)) := by
                  unfold MachineState.getByte; rw [hu5_mem]
                rw [this]; exact hu4_bytes.2 m hm
              have hu5_src : ∀ j, si + 1 + len ≤ j → j < src.length → u5.getByte (W (scratchBase + j)) = src.getD j 0#8 :=
                fun j hj1 hj2 => by unfold MachineState.getByte; rw [hu5_mem]; exact hu4_src j hj1 hj2
              -- ih
              have hst_sub := dec_steps_ge fuel' rest1 acc1 (r - len) (outLen + len) (steps + 8 + 5 * len) finalAcc totalSteps hdec
              obtain ⟨t, hr_ih, ht_pc, ht_bytes, ht_out⟩ :=
                ih (si + 1 + len) (r - len) (outLen + len) acc1 (steps + 8 + 5 * len) finalAcc totalSteps u5
                  (by omega) (by omega) (by rw [← hrest']; exact hdec) hu5_pc
                  (by simpa [u5, Nat.add_assoc] using hu4_x5)
                  (by simpa [u5, Nat.add_assoc] using hu4_x6)
                  (by simpa [u5] using hu4_x7)
                  hu5_src hu5_bytes
              have hb0s : lzHeadBeqBlock.res.steps = 1 := rfl
              have hb0c : lzHeadBeqBlock.res.cycles = 1 := rfl
              have hb2s : lzTagCheckBlock.res.steps = 3 := rfl
              have hb2c : lzTagCheckBlock.res.cycles = 3 := rfl
              have hb3s : lzLitPrepBlock.res.steps = 2 := rfl
              have hb3c : lzLitPrepBlock.res.cycles = 2 := rfl
              have hr_pref : Steps im s (8 + 5 * len) (8 + 5 * len) u5 :=
                Steps.of_eq (((((hr0.trans hr1).trans hr2).trans hr3).trans hr4).trans hr5)
                  (by rw [hb0s, hb2s, hb3s]; omega) (by rw [hb0c, hb2c, hb3c]; omega)
              refine ⟨t, Steps.of_eq (hr_pref.trans hr_ih) (by omega) (by omega), ht_pc, ?_, ?_⟩
              · rw [show outLen + len + (r - len) = outLen + r by omega] at ht_bytes; exact ht_bytes
              · intro a ha
                exact (ht_out a ha).trans ((hu5_mem a).trans ((hu4_out a ha).trans (hu3_mem a)))
        · -- Match token
          dsimp only [r] at hdec
          rw [hdrop_eq, lzDecNat_cons_succ] at hdec
          dsimp only at hdec
          rw [if_neg htag] at hdec
          cases hrest_eq : rest with
          | nil => rw [hrest_eq] at hdec; cases hdec
          | cons lo rest' =>
            rw [hrest_eq] at hdec
            dsimp only at hdec
            set dist := ((tag.toNat % 8) * 256 + lo.toNat) + 1
            set len := ((tag.toNat / 8) % 16) + 3
            by_cases hbad : r < len ∨ outLen < dist
            · rw [if_pos (show rem' + 1 < len ∨ outLen < dist from hbad)] at hdec; cases hdec
            · rw [if_neg (show ¬(rem' + 1 < len ∨ outLen < dist) from hbad)] at hdec
              have hsi1_lt : si + 1 < src.length := by
                have hlen_d : (src.drop (si + 1)).length ≥ 1 := by rw [hdrop1, hrest_eq]; simp
                rw [List.length_drop] at hlen_d; omega
              have hdrop2 : src.drop (si + 2) = rest' := by
                have := congrArg (List.drop 1) hdrop1
                rw [List.drop_drop, hrest_eq] at this; exact this
              have hlo_eq : src.getD (si + 1) 0#8 = lo := by
                have h1 : (src.drop (si + 1))[0]? = some lo := by rw [hdrop1, hrest_eq]; rfl
                rw [List.getElem?_drop, Nat.add_zero] at h1
                rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]
              have hu2_pc : u2.pc = Q + 52#64 := by
                rw [hraw2, decide_eq_true (by omega), if_pos rfl]
                exact bv_reloc_off Q _ _ _ rfl
              -- idx 13: LBU x29, 0(x5) -> Q + 56
              have hf13 : fetch im u2 = some (.base (.LBU .x29 .x5 0#12)) := by
                rw [CodeAt.fetch_at hc 13 _ rfl u2 (by rw [hu2_pc])]; rfl
              have ha13 : u2.getReg .x5 + signExtend12 0#12 = W (scratchBase + (si + 1)) := by
                rw [hu2_x5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
              have hv13 : accessValid (u2.getReg .x5 + signExtend12 0#12) 1 = true := by
                rw [ha13]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
              have st13 := Steps.of_lbu hf13 hv13
              have hgb13 : u2.getByte (W (scratchBase + (si + 1))) = lo := by
                unfold MachineState.getByte; rw [hu2_mem]; exact (hsrc (si + 1) (by omega) hsi1_lt).trans hlo_eq
              let u3 := (u2.setReg .x29 (lo.zeroExtend 64)).setPC (u2.pc + 4#64)
              have hr3 : Steps im u2 1 1 u3 := by rwa [ha13, hgb13] at st13
              have hu3_pc : u3.pc = Q + 56#64 := by dsimp only [u3]; change u2.pc + 4#64 = _; rw [hu2_pc, BitVec.add_assoc]; rfl
              -- idx 14..23: matPrep
              have hc14 : CodeAt im (Q + 56#64) lzMatPrepCode := by
                simpa [lzMatPrepCode] using CodeAt.sub hc 14 10 (by rw [lzV2Core_length]; decide)
              let u4 := lzMatPrepBlock.res.st.toState u3 (lzMatPrepBlock.res.pc.eval u3 + ((Q + 56#64) - 0x1000#64))
              have hr4 := symRun_reloc lzMatPrepBlock (by decide) hc14 u3 hu3_pc (by simp [Result.obligs, lzMatPrepBlock.res, Oblig.all])
              have hu4_pc : u4.pc = Q + 96#64 := by
                simp only [u4, SymState.toState_pc, lzMatPrepBlock.res, E.eval]; exact bv_reloc_off Q _ _ _ rfl
              have h3_x5 : u3.getReg .x5 = W (scratchBase + (si + 1)) := by
                simp only [u3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x5 _ (by decide), hu2_x5]
              have h3_x6 : u3.getReg .x6 = W (dstBase + outLen) := by
                simp only [u3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x6 _ (by decide), hu2_x6]
              have h3_x7 : u3.getReg .x7 = W 0x1000000 := by
                simp only [u3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x7 _ (by decide), hu2_x7]
              have h3_x28 : u3.getReg .x28 = W tag.toNat := by
                simp only [u3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x29 .x28 _ (by decide), hu2_x28]
              have h3_x29 : u3.getReg .x29 = W lo.toNat := by
                dsimp only [u3]
                rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
              have hdist_w : (((((u3.getReg .x28 &&& 7#64) <<< 8) ||| u3.getReg .x29) + 1#64) : Word) = W dist := by
                rw [h3_x28, h3_x29, bv_ofNat_and_7 tag.isLt]
                rw [BitVec.or_comm, bv_or_shift_eq_add lo.isLt (by decide) (by omega),
                  show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
                apply congrArg W; dsimp [dist]; omega
              have hlen_w : ((((u3.getReg .x28 >>> 3) &&& 15#64) + 3#64) : Word) = W len := by
                rw [h3_x28, bv_ofNat_ushr3_and15 tag.isLt, show (3#64 : Word) = W 3 from rfl, bv_ofNat_add]
              have hu4_x5 : u4.getReg .x5 = W (scratchBase + (si + 2)) := by
                simp only [u4, SymState.toState_getReg, lzMatPrepBlock.res, RegFile.get, E.eval, BinOp.eval,
                  h3_x5, show (1#64 : Word) = W 1 from rfl, bv_ofNat_add]
                apply congrArg W; omega
              have hu4_x6 : u4.getReg .x6 = W (dstBase + outLen) := by
                simp only [u4, SymState.toState_getReg, lzMatPrepBlock.res, RegFile.get, E.eval, h3_x6]
              have hu4_x7 : u4.getReg .x7 = W 0x1000000 := by
                simp only [u4, SymState.toState_getReg, lzMatPrepBlock.res, RegFile.get, E.eval, h3_x7]
              have hu4_x30 : u4.getReg .x30 = W (dstBase + outLen + len) := by
                simp only [u4, SymState.toState_getReg, lzMatPrepBlock.res, RegFile.get, E.eval, BinOp.eval]
                rw [show ((3#64 : Word).toNat % 64) = 3 from rfl, BitVec.add_assoc, hlen_w, h3_x6, bv_ofNat_add]
              have hu4_x31 : u4.getReg .x31 = W (dstBase + outLen - dist) := by
                simp only [u4, SymState.toState_getReg, lzMatPrepBlock.res, RegFile.get, E.eval, BinOp.eval]
                rw [show ((8#64 : Word).toNat % 64) = 8 from rfl, hdist_w, h3_x6, bv_ofNat_sub (by omega) (by omega)]
              have hu4_mem : ∀ a, u4.getMem a = s.getMem a := fun a => by
                simp only [u4, SymState.toState_getMem, lzMatPrepBlock.res, memEval_nil, u3,
                  MachineState.getMem_setPC, MachineState.getMem_setReg, hu2_mem]
              have hu4_src : ∀ j, si + 2 ≤ j → j < src.length → u4.getByte (W (scratchBase + j)) = src.getD j 0#8 :=
                fun j hj1 hj2 => by unfold MachineState.getByte; rw [hu4_mem]; exact hsrc j (by omega) hj2
              have hu4_bytes : StateBytesAt u4 dstBase outLen acc := by
                refine ⟨hbytes.1, fun m hm => ?_⟩
                have : u4.getByte (W (dstBase + m)) = s.getByte (W (dstBase + m)) := by
                  unfold MachineState.getByte; rw [hu4_mem]
                rw [this]; exact hbytes.2 m hm
              -- idx 24..28: mat_copy_loop_run
              obtain ⟨u5, hr5, hu5_pc, hu5_x5, hu5_x6, hu5_x7, hu5_src, hu5_bytes, hu5_out⟩ :=
                mat_copy_loop_run hc src scratchBase dstBase hsb hd8 dist (by omega) len (si + 2) outLen acc u4
                  (by dsimp [len]; omega) (by omega) (by omega) hu4_pc hu4_x5 hu4_x6 hu4_x7 hu4_x30 hu4_x31 hu4_src hu4_bytes
              -- idx 29: JAL x0, -116 -> Q
              have hf29 : fetch im u5 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-116)))) := by
                rw [CodeAt.fetch_at hc 29 _ rfl u5 (by rw [hu5_pc])]; rfl
              let u6 := u5.setPC (u5.pc + signExtend21 (BitVec.ofInt 21 (-116)))
              have hr6 : Steps im u5 1 1 u6 := Steps.of_j hf29
              have hu6_pc : u6.pc = Q := by
                dsimp only [u6]; rw [hu5_pc, BitVec.add_assoc, show (116#64 : Word) + signExtend21 (BitVec.ofInt 21 (-116)) = 0#64 from rfl, BitVec.add_zero]; rfl
              have hu6_mem : ∀ a, u6.getMem a = u5.getMem a := fun _ => MachineState.getMem_setPC
              have hacc'_eq :
                  (if len ≤ dist then acc * 2 ^ (8 * len) + (acc / 2 ^ (8 * (dist - len))) % 2 ^ (8 * len)
                   else lzCopyNat (2 ^ (8 * (dist - 1))) len acc) = lzCopyNat (2 ^ (8 * (dist - 1))) len acc := by
                split_ifs with hld
                · exact lzCopyNat_eq_slice dist (by omega) len hld acc
                · rfl
              have hu6_bytes : StateBytesAt u6 dstBase (outLen + len)
                  (if len ≤ dist then acc * 2 ^ (8 * len) + (acc / 2 ^ (8 * (dist - len))) % 2 ^ (8 * len)
                   else lzCopyNat (2 ^ (8 * (dist - 1))) len acc) := by
                rw [hacc'_eq]
                refine ⟨hu5_bytes.1, fun m hm => ?_⟩
                have : u6.getByte (W (dstBase + m)) = u5.getByte (W (dstBase + m)) := by
                  unfold MachineState.getByte; rw [hu6_mem]
                rw [this]; exact hu5_bytes.2 m hm
              have hu6_src : ∀ j, si + 2 ≤ j → j < src.length → u6.getByte (W (scratchBase + j)) = src.getD j 0#8 :=
                fun j hj1 hj2 => by unfold MachineState.getByte; rw [hu6_mem]; exact hu5_src j hj1 hj2
              have hst_sub := dec_steps_ge fuel' rest' _ (r - len) (outLen + len) (steps + 17 + 5 * len) finalAcc totalSteps hdec
              obtain ⟨t, hr_ih, ht_pc, ht_bytes, ht_out⟩ :=
                ih (si + 2) (r - len) (outLen + len) _ (steps + 17 + 5 * len) finalAcc totalSteps u6
                  (by omega) (by omega) (by rw [hdrop2]; exact hdec) hu6_pc
                  (by simpa [u6] using hu5_x5)
                  (by simpa [u6, Nat.add_assoc] using hu5_x6)
                  (by simpa [u6] using hu5_x7)
                  hu6_src hu6_bytes
              have hb0s : lzHeadBeqBlock.res.steps = 1 := rfl
              have hb0c : lzHeadBeqBlock.res.cycles = 1 := rfl
              have hb2s : lzTagCheckBlock.res.steps = 3 := rfl
              have hb2c : lzTagCheckBlock.res.cycles = 3 := rfl
              have hb4s : lzMatPrepBlock.res.steps = 10 := rfl
              have hb4c : lzMatPrepBlock.res.cycles = 10 := rfl
              have hr_pref : Steps im s (17 + 5 * len) (17 + 5 * len) u6 :=
                Steps.of_eq ((((((hr0.trans hr1).trans hr2).trans hr3).trans hr4).trans hr5).trans hr6)
                  (by rw [hb0s, hb2s, hb4s]; omega) (by rw [hb0c, hb2c, hb4c]; omega)
              refine ⟨t, Steps.of_eq (hr_pref.trans hr_ih) (by omega) (by omega), ht_pc, ?_, ?_⟩
              · rw [show outLen + len + (r - len) = outLen + r by omega] at ht_bytes; exact ht_bytes
              · intro a ha
                exact (ht_out a ha).trans ((hu6_mem a).trans ((hu5_out a ha).trans (hu4_mem a)))

/-! ### 3. Wrapped Keygen (`10,956 B`) and Sign (`51,672 B`) Boot Theorems -/

private theorem list_drop_append_add_lz {α : Type _} (l₁ l₂ : List α) (k : Nat) :
    (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

def lzKgImage (oldKg : Image) : Image :=
  ⟨(0x6d80206f#32 :: oldKg.code.tail) ++ BootNtt.kgBootCode ++ kgLzBootCode, kgLzData⟩

theorem lzKgImage_byteSize {oldKg : Image} (hcode : oldKg.code.length = 2254) :
    (lzKgImage oldKg).byteSize = 10956 := by
  unfold lzKgImage Image.byteSize
  have htail : oldKg.code.tail.length = 2253 := by rw [List.length_tail, hcode]
  have hclen : ((0x6d80206f#32 :: oldKg.code.tail) ++ BootNtt.kgBootCode ++ kgLzBootCode).length = 2531 := by
    rw [List.length_append, List.length_append, List.length_cons, htail, BootNtt.kgBootCode_length, kgLzBootCode_length]
  rw [hclen, kgLzData_length]

theorem lzKgImage_dataBase (oldKg : Image) : dataBase (lzKgImage oldKg) = 0xfffcc0 := by
  unfold dataBase lzKgImage
  rw [kgLzData_length]; rfl

theorem lzKgImage_code_eq {oldKg : Image} (hcode : oldKg.code.length = 2254) :
    ∀ i, 1 ≤ i → i < oldKg.code.length → (lzKgImage oldKg).code[i]? = oldKg.code[i]? := by
  intro i hi1 hlt
  unfold lzKgImage
  rw [List.append_assoc, List.getElem?_append_left (by simp only [List.length_cons, List.length_tail]; omega)]
  cases i with
  | zero => omega
  | succ k =>
    match oldKg with
    | ⟨[], _⟩ => simp at hcode
    | ⟨_ :: _, _⟩ => rfl

private theorem lz_kg_boot_run_gen (oldKg : Image) (hold_len : oldKg.code.length = 2254)
    (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (himg : sub.image .keygen = lzKgImage oldKg) :
    let im := lzKgImage oldKg
    let s := initialState sub .keygen sk
    ∃ a k cyc, k ≤ 1136000 ∧ cyc ≤ 1375000 ∧ Steps im s k cyc a ∧
      a.pc = 0x13dc#64 ∧ a.getReg .x2 = W 0xfe4b30 ∧
      DataAt Ntt.data 0xfe4b30 a ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 a ∧
      DataAt (Setup.book 3) 0xfff690 a ∧
      zeroPairs a ∧
      a.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      a.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  intro im s
  have him_db : dataBase im = 0xfffcc0 := lzKgImage_dataBase oldKg
  have him_bound : dataBase im + im.data.length = MEMORY_BYTES := by
    rw [him_db]; change 0xfffcc0 + kgLzData.length = _; rw [kgLzData_length]; rfl
  obtain ⟨hpc0, hsp0, hdata0, hpairs0, hlo0, hhi0⟩ :=
    Survive.Keygen.read_initial sub sk hk himg him_bound (by rw [him_db]; decide)
  -- 1. Word 0 JAL x0, 0x26d8 -> 0x36d8
  have hc0 : CodeAt im 0x1000#64 [0x6d80206f#32] := by
    refine ⟨by decide, by decide, by decide, ⟨oldKg.code.tail ++ BootNtt.kgBootCode ++ kgLzBootCode, ?_⟩⟩
    change (0x6d80206f#32 :: oldKg.code.tail) ++ BootNtt.kgBootCode ++ kgLzBootCode =
      0x6d80206f#32 :: (oldKg.code.tail ++ BootNtt.kgBootCode ++ kgLzBootCode)
    simp only [List.cons_append, List.append_assoc]
  have hf0 : fetch im s = some (.base (.JAL .x0 0x26d8#21)) := by
    rw [CodeAt.fetch_at hc0 0 0x6d80206f#32 rfl s (hpc0.trans (BitVec.add_zero _).symm)]; rfl
  let s1 := s.setPC (s.pc + signExtend21 0x26d8#21)
  have hrun0 : Steps im s 1 1 s1 := Steps.of_j hf0
  have hs1_pc : s1.pc = 0x36d8#64 := by dsimp only [s1]; change s.pc + signExtend21 0x26d8#21 = _; rw [hpc0]; rfl
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun _ => MachineState.getMem_setPC
  -- 2. CodeAt 0x36d8 kgLzBootCode and 0x3338 kgBootCode
  have hcLz : CodeAt im 0x36d8#64 kgLzBootCode := by
    apply CodeAt.of_append (pre := (0x6d80206f#32 :: oldKg.code.tail) ++ BootNtt.kgBootCode) (post := [])
    · rw [List.append_nil]; rfl
    · rw [List.length_append, List.length_cons, List.length_tail, hold_len, BootNtt.kgBootCode_length]; rfl
    · rw [List.length_append, List.length_cons, List.length_tail, hold_len, BootNtt.kgBootCode_length, kgLzBootCode_length]; decide
  have hcI1 : CodeAt im 0x36d8#64 kgLzInit1Code := by
    have hsub := CodeAt.sub hcLz 0 5 (by rw [kgLzBootCode_length]; decide)
    have htake : (kgLzBootCode.drop 0).take 5 = kgLzInit1Code := rfl
    rwa [BitVec.add_zero, htake] at hsub
  have hcCp : CodeAt im 0x36ec#64 lzCopyWords := by
    have hsub := CodeAt.sub hcLz 5 5 (by rw [kgLzBootCode_length]; decide)
    have htake : (kgLzBootCode.drop 5).take 5 = lzCopyWords := rfl
    rw [show (0x36d8#64 : Word) + W (4 * 5) = 0x36ec#64 from rfl, htake] at hsub; exact hsub
  have hcI2 : CodeAt im 0x3700#64 kgLzInit2Code := by
    have hsub := CodeAt.sub hcLz 10 4 (by rw [kgLzBootCode_length]; decide)
    have htake : (kgLzBootCode.drop 10).take 4 = kgLzInit2Code := rfl
    rw [show (0x36d8#64 : Word) + W (4 * 10) = 0x3700#64 from rfl, htake] at hsub; exact hsub
  have hcCore : CodeAt im 0x3710#64 lzV2Core := by
    have hsub := CodeAt.sub hcLz 14 30 (by rw [kgLzBootCode_length]; decide)
    have htake : (kgLzBootCode.drop 14).take 30 = lzV2Core := rfl
    rw [show (0x36d8#64 : Word) + W (4 * 14) = 0x3710#64 from rfl, htake] at hsub; exact hsub
  have hcTail : CodeAt im 0x3788#64 [kgLzTailWord] := by
    have hsub := CodeAt.sub hcLz 44 1 (by rw [kgLzBootCode_length])
    have htake : (kgLzBootCode.drop 44).take 1 = [kgLzTailWord] := rfl
    rw [show (0x36d8#64 : Word) + W (4 * 44) = 0x3788#64 from rfl, htake] at hsub; exact hsub
  -- Run init1 (5) -> copy (520) -> init2 (4) -> lzV2Core (16796) -> tail (1)
  let s2 := kgLzInit1Block.res.st.toState s1 (kgLzInit1Block.res.pc.eval s1 + (0x36d8#64 - 0x1000#64))
  have hrun1 := symRun_reloc kgLzInit1Block (by decide) hcI1 s1 hs1_pc (by simp [Result.obligs, kgLzInit1Block.res, Oblig.all])
  have hs2_pc : s2.pc = 0x36ec#64 := by
    have hev : kgLzInit1Block.res.pc.eval s1 = 0x1014#64 := rfl
    dsimp only [s2]; rw [SymState.toState_pc, hev]; rfl
  have hs2_x5 : s2.getReg .x5 = W (0xfffcc0 + 8 * 0) := by simp only [s2, SymState.toState_getReg, kgLzInit1Block.res, RegFile.get, E.eval]
  have hs2_x6 : s2.getReg .x6 = W (0xfe4b30 + 8 * 0) := by simp only [s2, SymState.toState_getReg, kgLzInit1Block.res, RegFile.get, E.eval]
  have hs2_x7 : s2.getReg .x7 = W 0x1000000 := by simp only [s2, SymState.toState_getReg, kgLzInit1Block.res, RegFile.get, E.eval]
  have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil rfl s1 _ a, hs1_mem]
  obtain ⟨s3, hrunCp, hs3_pc, hs3_x7, hs3_cp, hs3_out⟩ :=
    lz_copy_loop_run hcCp 0xfffcc0 0xfe4b30 104 (by decide) (by decide) (by decide) (by decide) (by decide)
      104 0 s2 (by decide) rfl hs2_pc hs2_x5 hs2_x6 hs2_x7
  let s4 := kgLzInit2Block.res.st.toState s3 (kgLzInit2Block.res.pc.eval s3 + (0x3700#64 - 0x1000#64))
  have hrun2 := symRun_reloc kgLzInit2Block (by decide) hcI2 s3 (by simpa using hs3_pc) (by simp [Result.obligs, kgLzInit2Block.res, Oblig.all])
  have hs4_pc : s4.pc = 0x3710#64 := by
    have hev : kgLzInit2Block.res.pc.eval s3 = 0x1010#64 := rfl
    dsimp only [s4]; rw [SymState.toState_pc, hev]; rfl
  have hs4_x5 : s4.getReg .x5 = W (0xfe4b30 + 0) := by simp only [s4, SymState.toState_getReg, kgLzInit2Block.res, RegFile.get, E.eval]
  have hs4_x6 : s4.getReg .x6 = W (0xfff690 + 0) := by simp only [s4, SymState.toState_getReg, kgLzInit2Block.res, RegFile.get, E.eval]
  have hs4_x7 : s4.getReg .x7 = W 0x1000000 := by
    simp only [s4, SymState.toState_getReg, kgLzInit2Block.res, RegFile.get, E.eval, hs3_x7]
  have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rfl s3 _
  have hs4_src : ∀ j, 0 ≤ j → j < kgLzData.length → s4.getByte (W (0xfe4b30 + j)) = kgLzData.getD j 0#8 := by
    intro j _ hj
    rw [kgLzData_length] at hj
    have he := getByte_aligned_eq s4 (W 0xfe4b30) (by decide) (j / 8) (j % 8) (Nat.mod_lt j (by decide))
      (by rw [bv_ofNat_toNat_of_lt (by decide)]; omega)
    rw [bv_ofNat_toNat_of_lt (by decide), show 8 * (j / 8) + j % 8 = j by omega, bv_ofNat_add, hs4_mem,
      hs3_cp (j / 8) (Nat.zero_le _) (by omega), hs2_mem] at he
    have hd := hdata0 (j / 8) (by change 8 * (j / 8) < kgLzData.length; rw [kgLzData_length]; omega)
    rw [him_db] at hd; change s.getMem (W (0xfffcc0 + 8 * (j / 8))) = bytesToWordLE ((kgLzData.drop (8 * (j / 8))).take 8) at hd
    rw [he, hd, extractByte_bytesToWordLE _ _ (Nat.mod_lt j (by decide)), List.getElem?_take,
      if_pos (Nat.mod_lt j (by decide)), List.getElem?_drop, show 8 * (j / 8) + j % 8 = j by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [kgLzData_length]; omega),
      Option.getD_some, Option.getD_some]
  obtain ⟨s5, hrunCore, hs5_pc, hs5_bytes, hs5_out⟩ :=
    lz_v2_run hcCore kgLzData 0xfe4b30 0xfff690 (by rw [kgLzData_length]; decide) (by decide) (by decide)
      5000 0 2416 0 0 0 (bytesToNatBE kgTargetData 0) 16796 s4 (by decide) (Nat.zero_le _) kg_lz_ok
      hs4_pc hs4_x5 hs4_x6 hs4_x7 hs4_src ⟨by decide, fun m hm => by omega⟩
  have hfTail : fetch im s5 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-1104)))) := by
    rw [CodeAt.fetch_at hcTail 0 _ rfl s5 (by rw [hs5_pc]; decide)]; rfl
  let s6 := s5.setPC (s5.pc + signExtend21 (BitVec.ofInt 21 (-1104)))
  have hrunTail : Steps im s5 1 1 s6 := Steps.of_j hfTail
  have hs6_pc : s6.pc = 0x3338#64 := by dsimp only [s6]; change s5.pc + signExtend21 (BitVec.ofInt 21 (-1104)) = _; rw [hs5_pc]; rfl
  have hs6_mem : ∀ a, s6.getMem a = s5.getMem a := fun _ => MachineState.getMem_setPC
  -- 3. Execute kgBootCode at 0x3338 -> 0x13dc
  have hcBoot : CodeAt im 0x3338#64 BootNtt.kgBootCode := by
    apply CodeAt.of_append (pre := 0x6d80206f#32 :: oldKg.code.tail) (post := kgLzBootCode)
    · simp only [im, lzKgImage, List.cons_append, List.append_assoc]
    · rw [List.length_cons, List.length_tail, hold_len]; rfl
    · rw [List.length_cons, List.length_tail, hold_len, BootNtt.kgBootCode_length]; decide
  have hcNtt : CodeAt im 0x3338#64 (BootNtt.nttSynthCode 0xfe4b30) := by
    have hsub := CodeAt.sub hcBoot 0 199 (by rw [BootNtt.kgBootCode_length]; decide)
    have htake : (BootNtt.kgBootCode.drop 0).take 199 = BootNtt.nttSynthCode 0xfe4b30 := rfl
    rwa [BitVec.add_zero, htake] at hsub
  obtain ⟨u, st_n, cyc_n, hst_n, hcyc_n, hrun_n, hu_pc, _, hu_ntt, hu_out⟩ :=
    BootNtt.ntt_synth_run (Or.inl rfl) hcNtt (by decide) (by decide) hs6_pc
  have hcClean : CodeAt im 0x3654#64 BootNtt.kgCleanupCode := by
    have hsub := CodeAt.sub hcBoot 199 33 (by rw [BootNtt.kgBootCode_length])
    have heqpc : (0x3338#64 : Word) + W (4 * 199) = 0x3654#64 := rfl
    have htake : (BootNtt.kgBootCode.drop 199).take 33 = BootNtt.kgCleanupCode := rfl
    rwa [heqpc, htake] at hsub
  let a := BootNtt.kgCleanupBlock.res.toState u
  have hrunC : Steps im u 33 33 a :=
    symRun_sound BootNtt.kgCleanupBlock hcClean u (by rw [hu_pc]; rfl) (by simp [Result.obligs, BootNtt.kgCleanupBlock.res, Oblig.all])
  have ha_pc : a.pc = 0x13dc#64 := rfl
  have ha_x2 : a.getReg .x2 = W 0xfe4b30 := by
    simp only [a, Result.toState_getReg, BootNtt.kgCleanupBlock.res, RegFile.get, E.eval]
  have ha_mem : ∀ p, a.getMem p = u.getMem p := SymState.memEq_of_nil rfl u _
  have hs6_tgt : DataAt kgTargetData 0xfff690 s6 := by
    refine dataAt_of_getByte_eq (by decide) (by rw [kgTargetData_length]) (by rw [kgTargetData_length]; decide) ?_
    intro m hm
    rw [kgTargetData_length] at hm
    have hgb : s6.getByte (W (0xfff690 + m)) = s5.getByte (W (0xfff690 + m)) := by
      unfold MachineState.getByte; rw [hs6_mem]
    rw [hgb]
    apply BitVec.eq_of_toNat_eq
    rw [hs5_bytes.2 m hm, show 0 + 2416 = kgTargetData.length by rw [kgTargetData_length],
      bytesToNatBE_byte kgTargetData m (by rw [kgTargetData_length]; exact hm)]
  have hu_mem_lo : ∀ p : Word, p.toNat < 0xfe4b30 → u.getMem p = s.getMem p := fun p hp => by
    rw [hu_out p (fun r hr => by rw [List.mem_singleton.mp hr]; omega),
      hs6_mem,
      hs5_out p (fun r hr => by rw [List.mem_singleton.mp hr]; omega),
      hs4_mem,
      hs3_out p (fun r hr => by rw [List.mem_singleton.mp hr]; omega),
      hs2_mem]
  have hu_mem_hi : ∀ p : Word, 0xfff690 ≤ p.toNat → u.getMem p = s6.getMem p := fun p hp =>
    hu_out p (fun r hr => by rw [List.mem_singleton.mp hr]; omega)
  refine ⟨a, 1 + 5 + 520 + 4 + (16796 - 0) + 1 + st_n + 33,
    1 + 5 + 520 + 4 + (16796 - 0) + 1 + cyc_n + 33, by omega, by omega,
    (((((((hrun0.trans hrun1).trans hrunCp).trans hrun2).trans hrunCore).trans hrunTail).trans hrun_n).trans hrunC),
    ha_pc, ha_x2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [ha_mem]; exact hu_ntt i hi
  · intro i hi
    have hb : 0xfff9f0 + 8 * i < 2 ^ 64 := by rw [table_size] at hi; omega
    rw [ha_mem, hu_mem_hi _ (by rw [bv_ofNat_toNat_of_lt hb]; omega)]
    have hd := hs6_tgt (108 + i) (by rw [kgTargetData_length]; rw [table_size] at hi; omega)
    rw [show 0xfff690 + 8 * (108 + i) = 0xfff9f0 + 8 * i by omega] at hd
    unfold kgTargetData at hd
    rw [show 8 * (108 + i) = (Setup.book 3).length + 8 * i by rw [Setup.top_bounds.2.2.2]; omega,
      list_drop_append_add_lz] at hd
    exact hd
  · intro i hi
    have hb : 0xfff690 + 8 * i < 2 ^ 64 := by rw [Setup.top_bounds.2.2.2] at hi; omega
    rw [ha_mem, hu_mem_hi _ (by rw [bv_ofNat_toNat_of_lt hb]; omega)]
    have hd := hs6_tgt i (by rw [kgTargetData_length]; rw [Setup.top_bounds.2.2.2] at hi; omega)
    have hblen : (Setup.book 3).length = 864 := Setup.top_bounds.2.2.2
    unfold kgTargetData at hd
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)] at hd
    exact hd
  · intro n hn hne
    rw [ha_mem, hu_mem_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64)]; omega)]
    exact hpairs0 n hn hne
  · rw [ha_mem, hu_mem_lo 16 (by decide)]; exact hlo0
  · rw [ha_mem, hu_mem_lo 24 (by decide)]; exact hhi0

theorem lz_kg_boot_run (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (himg : sub.image .keygen = lzKgImage (Survive.Keygen.program Survive.Keygen.continuation)) :
    let im := lzKgImage (Survive.Keygen.program Survive.Keygen.continuation)
    let s := initialState sub .keygen sk
    ∃ a k cyc, k ≤ 1136000 ∧ cyc ≤ 1375000 ∧ Steps im s k cyc a ∧
      a.pc = 0x13dc#64 ∧ a.getReg .x2 = W 0xfe4b30 ∧
      DataAt Ntt.data 0xfe4b30 a ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 a ∧
      DataAt (Setup.book 3) 0xfff690 a ∧
      zeroPairs a ∧
      a.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      a.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 :=
  lz_kg_boot_run_gen (Survive.Keygen.program Survive.Keygen.continuation)
    Survive.Keygen.keygen_extent.1 sub sk hk himg

def lzSgImage (oldSg : Image) : Image :=
  ⟨(0x4540b06f#32 :: oldSg.code.tail) ++ BootDp.sgBootCode ++ sgLzBootCode, sgLzData⟩

theorem lzSgImage_byteSize {oldSg : Image} (hc : oldSg.code.length = 11232) :
    (lzSgImage oldSg).byteSize = 51672 := by
  unfold lzSgImage Image.byteSize
  have htail : oldSg.code.tail.length = 11231 := by rw [List.length_tail, hc]
  have hclen : ((0x4540b06f#32 :: oldSg.code.tail) ++ BootDp.sgBootCode ++ sgLzBootCode).length = 11586 := by
    rw [List.length_append, List.length_append, List.length_cons, htail, BootDp.sgBootCode_length, sgLzBootCode_length]
  rw [hclen, sgLzData_length]

theorem lzSgImage_dataBase (oldSg : Image) : dataBase (lzSgImage oldSg) = 0xffeb30 := by
  unfold dataBase lzSgImage
  rw [sgLzData_length]; rfl

theorem lzSgImage_code_eq {oldSg : Image} (hc : 0 < oldSg.code.length) :
    ∀ i, 1 ≤ i → i < oldSg.code.length → (lzSgImage oldSg).code[i]? = oldSg.code[i]? := by
  intro i hi1 hlt
  unfold lzSgImage
  rw [List.append_assoc, List.getElem?_append_left (by simp only [List.length_cons, List.length_tail]; omega)]
  cases i with
  | zero => omega
  | succ k =>
    rcases hcons : oldSg.code with _ | ⟨hd, tl⟩
    · simp [hcons] at hc
    · rfl

private theorem sg_lz_read_initial (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) {im : Image} (himg : sub.image .sign = im)
    (hdb : dataBase im = 0xffeb30) (hdlen : im.data.length = 5328) :
    let s := initialState sub .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = W 0xffeb30 ∧
      DataAt im.data 0xffeb30 s ∧
      (∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0xffeb30 → s.getMem a = 0#64) ∧
      (∀ i < 4, s.getMem (W (8 * i)) = sk.extractLsb' (64 * i) 64) ∧
      (∀ i < 4, s.getMem (W (48 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  let sa := dataSt 0xffeb30 im.data
  let sb := sa.writeBytesAsWords (W 0) (bytes sk)
  let sc := sb.writeBytesAsWords (W 48) (bytes msg)
  have hinit : initialState sub .sign (sk, msg) = sc.setReg .x2 (W 0xffeb30) := by
    have h0 : initialState sub .sign (sk, msg) =
        (((initialMachine.writeBytesAsWords (W (dataBase im)) im.data).writeBytesAsWords
          (W 0) (bytes sk)).writeBytesAsWords (W 48) (bytes msg)).setReg .x2 (W (dataBase im)) := by
      simp only [initialState, himg, inputBuffers, lay, List.foldl_cons, List.foldl_nil]; rfl
    rwa [hdb] at h0
  have keepMsg (q : Word) (hq : q.toNat < 48 ∨ 80 ≤ q.toNat) : sc.getMem q = sb.getMem q :=
    load_ne sb 48 32 _ q (len_bytes msg) (by decide) hq
  have keepSk (q : Word) (hq : q.toNat < 0 ∨ 32 ≤ q.toNat) : sb.getMem q = sa.getMem q :=
    load_ne sa 0 32 _ q (len_bytes sk) (by decide) hq
  dsimp only
  rw [hinit]
  refine ⟨?_, MachineState.getReg_setReg_eq (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sc, sb, sa, dataSt, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    have hi : 80 ≤ (W (0xffeb30 + 8 * j)).toNat := by rw [bv_ofNat_toNat_of_lt (by rw [hdlen] at hj; omega)]; omega
    exact (keepMsg _ (.inr hi)).trans ((keepSk _ (.inr (by omega))).trans
      (load_word im.data j 0xffeb30 initialMachine (by rw [hdlen]; decide) hj))
  · intro q hlo hhi
    exact (keepMsg q (Or.inr (by omega))).trans ((keepSk q (Or.inr (by omega))).trans
      (S2795.Machine.RodInit.data_zero 0xffeb30 5328 im.data q hdlen (by decide) hhi))
  · intro i hi
    have hq := keepMsg (W (8 * i)) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega : 8 * i < 2 ^ 64)]; omega))
    exact hq.trans (by simpa only [Nat.zero_add] using load_bytes sa 0 sk rfl (by decide) i (by omega))
  · intro i hi
    exact load_bytes sb 48 msg rfl (by decide) i (by omega)
  · exact (keepMsg 16 (by decide)).trans ((load_bytes sa 0 sk rfl (by decide) 2 (by decide)).trans (S2795.Machine.RodInit.seed_lo sk))
  · exact (keepMsg 24 (by decide)).trans ((load_bytes sa 0 sk rfl (by decide) 3 (by decide)).trans (S2795.Machine.RodInit.seed_hi sk))

theorem lz_sg_boot_run (oldSg : Image) (hc : oldSg.code.length = 11232) (hd : oldSg.data.length = 322752)
    (hntt : oldSg.data.take 109408 = Ntt.data ++ List.replicate 8 0)
    (hdp : (oldSg.data.drop 117808).take 192512 = sgDpConcat)
    (hmt : sgMidTailData oldSg.data = sgTargetData)
    (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (himg : sub.image .sign = lzSgImage oldSg) :
    let im := lzSgImage oldSg
    let s := initialState sub .sign (sk, msg)
    ∃ a k cyc, k ≤ 1560000 ∧ cyc ≤ 1790000 ∧ Steps im s k cyc a ∧
      a.pc = 0x13dc#64 ∧ a.getReg .x2 = 0xfb1340#64 ∧
      DataAt oldSg.data 0xfb1340 a ∧
      (∀ i < 4, a.getMem (W (8 * i)) = sk.extractLsb' (64 * i) 64) ∧
      (∀ i < 4, a.getMem (W (48 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
      a.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      a.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  intro im s
  have him_db : dataBase im = 0xffeb30 := lzSgImage_dataBase oldSg
  have him_dlen : im.data.length = 5328 := sgLzData_length
  obtain ⟨hpc0, _, hdata0, hzero0, hsk0, hmsg0, hslo0, hshi0⟩ :=
    sg_lz_read_initial sub sk msg lay himg him_db him_dlen
  -- 1. Word 0 JAL x0, 0xb454 -> 0xc454
  have hc0 : CodeAt im 0x1000#64 [0x4540b06f#32] := by
    refine ⟨by decide, by decide, by decide, ⟨oldSg.code.tail ++ sgBootCode ++ sgLzBootCode, ?_⟩⟩
    change (0x4540b06f#32 :: oldSg.code.tail) ++ sgBootCode ++ sgLzBootCode =
      0x4540b06f#32 :: (oldSg.code.tail ++ sgBootCode ++ sgLzBootCode)
    simp only [List.cons_append, List.append_assoc]
  have hf0 : fetch im s = some (.base (.JAL .x0 0xb454#21)) := by
    rw [CodeAt.fetch_at hc0 0 0x4540b06f#32 rfl s (hpc0.trans (BitVec.add_zero _).symm)]; rfl
  let s1 := s.setPC (s.pc + signExtend21 0xb454#21)
  have hrun0 : Steps im s 1 1 s1 := Steps.of_j hf0
  have hs1_pc : s1.pc = 0xc454#64 := by dsimp only [s1]; change s.pc + signExtend21 0xb454#21 = _; rw [hpc0]; rfl
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun _ => MachineState.getMem_setPC
  -- 2. CodeAt 0xc454 sgLzBootCode and 0xbf80 sgBootCode
  have hcLz : CodeAt im 0xc454#64 sgLzBootCode := by
    apply CodeAt.of_append (pre := (0x4540b06f#32 :: oldSg.code.tail) ++ sgBootCode) (post := [])
    · rw [List.append_nil]; rfl
    · rw [List.length_append, List.length_cons, List.length_tail, hc, sgBootCode_length]; rfl
    · rw [List.length_append, List.length_cons, List.length_tail, hc, sgBootCode_length, sgLzBootCode_length]; decide
  have hcI1 : CodeAt im 0xc454#64 sgLzInit1Code := by
    have hsub := CodeAt.sub hcLz 0 5 (by rw [sgLzBootCode_length]; decide)
    have htake : (sgLzBootCode.drop 0).take 5 = sgLzInit1Code := rfl
    rwa [BitVec.add_zero, htake] at hsub
  have hcCp : CodeAt im 0xc468#64 lzCopyWords := by
    have hsub := CodeAt.sub hcLz 5 5 (by rw [sgLzBootCode_length]; decide)
    have htake : (sgLzBootCode.drop 5).take 5 = lzCopyWords := rfl
    rw [show (0xc454#64 : Word) + W (4 * 5) = 0xc468#64 from rfl, htake] at hsub; exact hsub
  have hcI2 : CodeAt im 0xc47c#64 sgLzInit2Code := by
    have hsub := CodeAt.sub hcLz 10 4 (by rw [sgLzBootCode_length]; decide)
    have htake : (sgLzBootCode.drop 10).take 4 = sgLzInit2Code := rfl
    rw [show (0xc454#64 : Word) + W (4 * 10) = 0xc47c#64 from rfl, htake] at hsub; exact hsub
  have hcCore : CodeAt im 0xc48c#64 lzV2Core := by
    have hsub := CodeAt.sub hcLz 14 30 (by rw [sgLzBootCode_length]; decide)
    have htake : (sgLzBootCode.drop 14).take 30 = lzV2Core := rfl
    rw [show (0xc454#64 : Word) + W (4 * 14) = 0xc48c#64 from rfl, htake] at hsub; exact hsub
  have hcTail : CodeAt im 0xc504#64 [sgLzTailWord] := by
    have hsub := CodeAt.sub hcLz 44 1 (by rw [sgLzBootCode_length])
    have htake : (sgLzBootCode.drop 44).take 1 = [sgLzTailWord] := rfl
    rw [show (0xc454#64 : Word) + W (4 * 44) = 0xc504#64 from rfl, htake] at hsub; exact hsub
  let s2 := sgLzInit1Block.res.st.toState s1 (sgLzInit1Block.res.pc.eval s1 + (0xc454#64 - 0x1000#64))
  have hrun1 := symRun_reloc sgLzInit1Block (by decide) hcI1 s1 hs1_pc (by simp [Result.obligs, sgLzInit1Block.res, Oblig.all])
  have hs2_pc : s2.pc = 0xc468#64 := by
    have hev : sgLzInit1Block.res.pc.eval s1 = 0x1014#64 := rfl
    dsimp only [s2]; rw [SymState.toState_pc, hev]; rfl
  have hs2_x5 : s2.getReg .x5 = W (0xffeb30 + 8 * 0) := by simp only [s2, SymState.toState_getReg, sgLzInit1Block.res, RegFile.get, E.eval]
  have hs2_x6 : s2.getReg .x6 = W (0xfb1340 + 8 * 0) := by simp only [s2, SymState.toState_getReg, sgLzInit1Block.res, RegFile.get, E.eval]
  have hs2_x7 : s2.getReg .x7 = W 0x1000000 := by simp only [s2, SymState.toState_getReg, sgLzInit1Block.res, RegFile.get, E.eval]
  have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil rfl s1 _ a, hs1_mem]
  obtain ⟨s3, hrunCp, hs3_pc, hs3_x7, hs3_cp, hs3_out⟩ :=
    lz_copy_loop_run hcCp 0xffeb30 0xfb1340 666 (by decide) (by decide) (by decide) (by decide) (by decide)
      666 0 s2 (by decide) rfl hs2_pc hs2_x5 hs2_x6 hs2_x7
  let s4 := sgLzInit2Block.res.st.toState s3 (sgLzInit2Block.res.pc.eval s3 + (0xc47c#64 - 0x1000#64))
  have hrun2 := symRun_reloc sgLzInit2Block (by decide) hcI2 s3 (by simpa using hs3_pc) (by simp [Result.obligs, sgLzInit2Block.res, Oblig.all])
  have hs4_pc : s4.pc = 0xc48c#64 := by
    have hev : sgLzInit2Block.res.pc.eval s3 = 0x1010#64 := rfl
    dsimp only [s4]; rw [SymState.toState_pc, hev]; rfl
  have hs4_x5 : s4.getReg .x5 = W (0xfb1340 + 0) := by simp only [s4, SymState.toState_getReg, sgLzInit2Block.res, RegFile.get, E.eval]
  have hs4_x6 : s4.getReg .x6 = W (0xffaea0 + 0) := by simp only [s4, SymState.toState_getReg, sgLzInit2Block.res, RegFile.get, E.eval]
  have hs4_x7 : s4.getReg .x7 = W 0x1000000 := by
    simp only [s4, SymState.toState_getReg, sgLzInit2Block.res, RegFile.get, E.eval, hs3_x7]
  have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rfl s3 _
  have hs4_src : ∀ j, 0 ≤ j → j < sgLzData.length → s4.getByte (W (0xfb1340 + j)) = sgLzData.getD j 0#8 := by
    intro j _ hj
    rw [sgLzData_length] at hj
    have he := getByte_aligned_eq s4 (W 0xfb1340) (by decide) (j / 8) (j % 8) (Nat.mod_lt j (by decide))
      (by rw [bv_ofNat_toNat_of_lt (by decide)]; omega)
    rw [bv_ofNat_toNat_of_lt (by decide), show 8 * (j / 8) + j % 8 = j by omega, bv_ofNat_add, hs4_mem,
      hs3_cp (j / 8) (Nat.zero_le _) (by omega), hs2_mem] at he
    have hd := hdata0 (j / 8) (by change 8 * (j / 8) < im.data.length; rw [him_dlen]; omega)
    change s.getMem (W (0xffeb30 + 8 * (j / 8))) = bytesToWordLE ((sgLzData.drop (8 * (j / 8))).take 8) at hd
    rw [he, hd, extractByte_bytesToWordLE _ _ (Nat.mod_lt j (by decide)), List.getElem?_take,
      if_pos (Nat.mod_lt j (by decide)), List.getElem?_drop, show 8 * (j / 8) + j % 8 = j by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [sgLzData_length]; omega),
      Option.getD_some, Option.getD_some]
  obtain ⟨s5, hrunCore, hs5_pc, hs5_bytes, hs5_out⟩ :=
    lz_v2_run hcCore sgLzData 0xfb1340 0xffaea0 (by rw [sgLzData_length]; decide) (by decide) (by decide)
      5000 0 20832 0 0 0 (bytesToNatBE sgTargetData 0) 139156 s4 (by decide) (Nat.zero_le _) sg_lz_ok
      hs4_pc hs4_x5 hs4_x6 hs4_x7 hs4_src ⟨by decide, fun m hm => by omega⟩
  have hfTail : fetch im s5 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-1412)))) := by
    rw [CodeAt.fetch_at hcTail 0 _ rfl s5 (by rw [hs5_pc]; decide)]; rfl
  let s6 := s5.setPC (s5.pc + signExtend21 (BitVec.ofInt 21 (-1412)))
  have hrunTail : Steps im s5 1 1 s6 := Steps.of_j hfTail
  have hs6_pc : s6.pc = 0xbf80#64 := by dsimp only [s6]; change s5.pc + signExtend21 (BitVec.ofInt 21 (-1412)) = _; rw [hs5_pc]; rfl
  have hs6_mem : ∀ a, s6.getMem a = s5.getMem a := fun _ => MachineState.getMem_setPC
  have hs6_tgt : DataAt sgTargetData 0xffaea0 s6 := by
    refine dataAt_of_getByte_eq (by decide) (by rw [sgTargetData_length]) (by rw [sgTargetData_length]; decide) ?_
    intro m hm
    rw [sgTargetData_length] at hm
    have hgb : s6.getByte (W (0xffaea0 + m)) = s5.getByte (W (0xffaea0 + m)) := by
      unfold MachineState.getByte; rw [hs6_mem]
    rw [hgb]
    apply BitVec.eq_of_toNat_eq
    rw [hs5_bytes.2 m hm, show 0 + 20832 = sgTargetData.length by rw [sgTargetData_length],
      bytesToNatBE_byte sgTargetData m (by rw [sgTargetData_length]; exact hm)]
  have hs6_mem_outside : ∀ p : Word,
      (p.toNat < 0xfb1340 ∨ (0xfb1340 + 8 * 666 ≤ p.toNat ∧ p.toNat < 0xffaea0)) →
      s6.getMem p = s.getMem p := fun p hp => by
    rw [hs6_mem,
      hs5_out p (fun r hr => by rw [List.mem_singleton.mp hr]; rcases hp with h | ⟨_, h2⟩ <;> omega),
      hs4_mem,
      hs3_out p (fun r hr => by rw [List.mem_singleton.mp hr]; rcases hp with h | ⟨h1, _⟩ <;> omega),
      hs2_mem]
  -- 3. Execute sgBootCode at 0xbf80 -> 0x13dc
  have hcBoot : CodeAt im 0xbf80#64 sgBootCode := by
    apply CodeAt.of_append (pre := 0x4540b06f#32 :: oldSg.code.tail) (post := sgLzBootCode)
    · simp only [im, lzSgImage, List.cons_append, List.append_assoc]
    · rw [List.length_cons, List.length_tail, hc]; rfl
    · rw [List.length_cons, List.length_tail, hc, sgBootCode_length]; decide
  have hcPre : CodeAt im 0xbf80#64 sgPreCode := by
    have hsub := CodeAt.sub hcBoot 0 77 (by rw [sgBootCode_length]; decide)
    have htake : sgBootCode.take 77 = sgPreCode := by
      rw [sgBootCode, List.append_assoc, List.take_append_of_le_length (by rw [sgPreCode_length]),
        List.take_of_length_le (by rw [sgPreCode_length])]
    rwa [BitVec.add_zero, List.drop_zero, htake] at hsub
  obtain ⟨u1, hrunCopy, hu1_pc, hu1_dst, hu1_src, hu1_out⟩ := sg_copy_run hcPre hs6_pc
  have hzero_dp : ∀ j : Nat, 0xfcdf70 + 8 * j < 0xffcf70 → u1.getMem (W (0xfcdf70 + 8 * j)) = 0#64 := by
    intro j hj
    by_cases hhi : 0xffaea0 ≤ 0xfcdf70 + 8 * j
    · let k := (0xfcdf70 + 8 * j - 0xffaea0) / 8
      have hk : k < 1050 := by omega
      rw [show 0xfcdf70 + 8 * j = 0xffaea0 + 8 * k by omega]
      exact hu1_src k hk
    · rw [hu1_out _ (fun rng hr => by
        rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
        hs6_mem_outside _ (.inr ⟨by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
          by rw [bv_ofNat_toNat_of_lt (by omega)]; omega⟩)]
      exact hzero0 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  obtain ⟨u2, st_dp, cyc_dp, hst_dp, hcyc_dp, hrunDp, hu2_pc, hu2_dp0, hu2_dp1, hu2_dp2, hu2_dp3, hu2_out⟩ :=
    dp_all_run (CodeSlice.of_sgPre hcPre) (by decide) (by decide) hu1_pc hzero_dp
  have hcNtt : CodeAt im 0xc0b4#64 (BootNtt.nttSynthCode 0xfb1340) := by
    have hsub := CodeAt.sub hcBoot 77 199 (by rw [sgBootCode_length]; decide)
    have heqpc : (0xbf80#64 : Word) + W (4 * 77) = 0xc0b4#64 := rfl
    have htake : (sgBootCode.drop 77).take 199 = BootNtt.nttSynthCode 0xfb1340 := by
      have hlen_ntt := BootNtt.nttSynthCode_length 0xfb1340 (Or.inr rfl)
      rw [sgBootCode, List.append_assoc, ← Nat.add_zero 77, ← sgPreCode_length, list_drop_append_add_lz,
        List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rwa [heqpc, htake] at hsub
  obtain ⟨u3, st_n, cyc_n, hst_n, hcyc_n, hrunNtt, hu3_pc, _, hu3_ntt, hu3_out⟩ :=
    BootNtt.ntt_synth_run (Or.inr rfl) hcNtt (by decide) (by decide)
      (by simpa [show (0xbf80#64 : Word) + 4 * 77 = 0xc0b4#64 from rfl] using hu2_pc)
  have hcClean : CodeAt im 0xc3d0#64 sgCleanupCode := by
    have hsub := CodeAt.sub hcBoot 276 33 (by rw [sgBootCode_length])
    have heqpc : (0xbf80#64 : Word) + W (4 * 276) = 0xc3d0#64 := rfl
    have htake : (sgBootCode.drop 276).take 33 = sgCleanupCode := by
      have hl : (sgPreCode ++ BootNtt.nttSynthCode 0xfb1340).length = 276 := by
        rw [List.length_append, sgPreCode_length, BootNtt.nttSynthCode_length 0xfb1340 (Or.inr rfl)]
      rw [sgBootCode, ← Nat.add_zero 276, ← hl, list_drop_append_add_lz, List.drop_zero,
        List.take_of_length_le (by rw [sgCleanupCode_length])]
    rwa [heqpc, htake] at hsub
  let a := sgCleanupBlock.res.toState u3
  have hrunC : Steps im u3 33 33 a :=
    symRun_sound sgCleanupBlock hcClean u3
      (by simpa [show (0xc0b4#64 : Word) + 4 * 199 = 0xc3d0#64 from rfl] using hu3_pc)
      (by simp [Result.obligs, sgCleanupBlock.res, Oblig.all])
  have ha_pc : a.pc = 0x13dc#64 := rfl
  have ha_x2 : a.getReg .x2 = 0xfb1340#64 := by
    simp only [a, Result.toState_getReg, sgCleanupBlock.res, RegFile.get, E.eval]
  have ha_mem : ∀ p, a.getMem p = u3.getMem p := SymState.memEq_of_nil rfl u3 _
  have hu_mem_lo : ∀ p : Word, p.toNat < 0xfb1340 → a.getMem p = s.getMem p := fun p hp => by
    rw [ha_mem,
      hu3_out p (fun r hr => by rw [List.mem_singleton.mp hr]; omega),
      hu2_out p (fun r hr => by rw [List.mem_singleton.mp hr]; omega),
      hu1_out p (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega),
      hs6_mem_outside p (.inl hp)]
  have hs6_mt : ∀ j < 2604, s6.getMem (W (0xffaea0 + 8 * j)) =
      bytesToWordLE (((sgMidTailData oldSg.data).drop (8 * j)).take 8) := fun j hj => by
    rw [hmt]; exact hs6_tgt j (by rw [sgTargetData_length]; omega)
  have hntt_slice {k : Nat} (hk : 8 * k < 109400) :
      (oldSg.data.drop (8 * k)).take 8 = (Ntt.data.drop (8 * k)).take 8 := by
    have ht1 : (oldSg.data.drop (8 * k)).take 8 = ((oldSg.data.take 109408).drop (8 * k)).take 8 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [ht1, hntt, List.drop_append_of_le_length (by rw [Ntt.data_length]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, Ntt.data_length]; omega)]
  have hdp_len0 : (Survive.dpBytes 43 0 11).length = 49152 := by
    rw [Survive.dpBytes, Survive.dpRows_bytes_length, List.length_append, List.length_replicate]; decide
  have hdp_len1 : (Survive.dpBytes 43 2 11).length = 49152 := by
    rw [Survive.dpBytes, Survive.dpRows_bytes_length, List.length_append, List.length_replicate]; decide
  have hdp_len2 : (Survive.dpBytes 54 0 10).length = 45056 := by
    rw [Survive.dpBytes, Survive.dpRows_bytes_length, List.length_append, List.length_replicate]; decide
  have hdp_len3 : (Survive.dpBytes 54 1 11).length = 49152 := by
    rw [Survive.dpBytes, Survive.dpRows_bytes_length, List.length_append, List.length_replicate]; decide
  have hdp_slice {off : Nat} (hoff : off + 8 ≤ 192512) :
      (oldSg.data.drop (117808 + off)).take 8 = (sgDpConcat.drop off).take 8 := by
    have ht1 : (oldSg.data.drop (117808 + off)).take 8 = (((oldSg.data.drop 117808).take 192512).drop off).take 8 := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [ht1, hdp]
  refine ⟨a, (1 + 5 + 3330 + 4 + (139156 - 0) + 1) + 6306 + st_dp + st_n + 33,
    (1 + 5 + 3330 + 4 + (139156 - 0) + 1) + 6306 + cyc_dp + cyc_n + 33,
    by omega, by omega,
    ((((((((hrun0.trans hrun1).trans hrunCp).trans hrun2).trans hrunCore).trans hrunTail).trans hrunCopy).trans hrunDp).trans hrunNtt).trans hrunC,
    ha_pc, ha_x2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hd] at hi
    by_cases h0 : i < 13675
    · rw [ha_mem, hntt_slice (by omega), ← hu3_ntt i (by rw [Ntt.data_length]; omega)]
    · by_cases h1 : i = 13675
      · subst h1
        have hzero_slice : (oldSg.data.drop (8 * 13675)).take 8 = List.replicate 8 0 := by
          have ht1 : (oldSg.data.drop 109400).take 8 = ((oldSg.data.take 109408).drop 109400).take 8 := by
            rw [List.drop_take, List.take_take]; rfl
          rw [show 8 * 13675 = 109400 from rfl, ht1, hntt, ← Ntt.data_length, List.drop_append_length]; rfl
        rw [hzero_slice, show bytesToWordLE (List.replicate 8 0) = 0#64 from rfl,
          ha_mem,
          hu3_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by decide)]; decide),
          hu2_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by decide)]; decide),
          hu1_out _ (fun r hr => by rw [bv_ofNat_toNat_of_lt (by decide)]; simp at hr; rcases hr with rfl | rfl <;> decide),
          hs6_mem_outside _ (.inr ⟨by decide, by decide⟩)]
        exact hzero0 _ (by decide) (by decide)
      · by_cases h2 : i < 14726
        · let j := i - 13676
          have hj : j < 1050 := by omega
          have him_slice : (oldSg.data.drop (8 * i)).take 8 = ((sgMidTailData oldSg.data).drop (8 * j)).take 8 := by
            change (oldSg.data.drop (8 * i)).take 8 = (((oldSg.data.drop 109408).take 8400 ++ oldSg.data.drop 310320).drop (8 * j)).take 8
            have hmid : (oldSg.data.drop (8 * i)).take 8 = (((oldSg.data.drop 109408).take 8400).drop (8 * j)).take 8 := by
              rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
                show 109408 + 8 * j = 8 * i by omega]
            rw [hmid, List.drop_append_of_le_length (by simp only [List.length_take, List.length_drop, hd]; omega),
              List.take_append_of_le_length (by simp only [List.length_drop, List.length_take, hd]; omega)]
          rw [him_slice, ha_mem,
            hu3_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
            hu2_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
            show 0xfb1340 + 8 * i = 0xfcbea0 + 8 * j by omega, hu1_dst j hj]
          exact hs6_mt j (by omega)
        · by_cases h3 : i < 20870
          · let j := i - 14726
            have hslice := hdp_slice (off := 8 * j) (by omega)
            rw [show 117808 + 8 * j = 8 * i by omega] at hslice
            rw [hslice]
            have hsub : (sgDpConcat.drop (8 * j)).take 8 = ((Survive.dpBytes 43 0 11).drop (8 * j)).take 8 := by
              unfold sgDpConcat; simp only [List.append_assoc]
              rw [List.drop_append_of_le_length (by rw [hdp_len0]; omega),
                List.take_append_of_le_length (by simp only [List.length_drop, hdp_len0]; omega)]
            rw [hsub, ha_mem,
              hu3_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
              show 0xfb1340 + 8 * i = 0xfcdf70 + 8 * j by omega]
            exact hu2_dp0 j (by rw [hdp_len0]; omega)
          · by_cases h4 : i < 27014
            · let j := i - 20870
              have hslice := hdp_slice (off := 49152 + 8 * j) (by omega)
              rw [show 117808 + (49152 + 8 * j) = 8 * i by omega] at hslice
              rw [hslice]
              have hsub : (sgDpConcat.drop (49152 + 8 * j)).take 8 = ((Survive.dpBytes 43 2 11).drop (8 * j)).take 8 := by
                unfold sgDpConcat; simp only [List.append_assoc]
                rw [show 49152 + 8 * j = (Survive.dpBytes 43 0 11).length + 8 * j by rw [hdp_len0],
                  list_drop_append_add_lz,
                  List.drop_append_of_le_length (by rw [hdp_len1]; omega),
                  List.take_append_of_le_length (by simp only [List.length_drop, hdp_len1]; omega)]
              rw [hsub, ha_mem,
                hu3_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                show 0xfb1340 + 8 * i = 0xfd9f70 + 8 * j by omega]
              exact hu2_dp1 j (by rw [hdp_len1]; omega)
            · by_cases h5 : i < 32646
              · let j := i - 27014
                have hslice := hdp_slice (off := 98304 + 8 * j) (by omega)
                rw [show 117808 + (98304 + 8 * j) = 8 * i by omega] at hslice
                rw [hslice]
                have hsub : (sgDpConcat.drop (98304 + 8 * j)).take 8 = ((Survive.dpBytes 54 0 10).drop (8 * j)).take 8 := by
                  unfold sgDpConcat; simp only [List.append_assoc]
                  rw [show 98304 + 8 * j = (Survive.dpBytes 43 0 11).length + (49152 + 8 * j) by rw [hdp_len0]; omega,
                    list_drop_append_add_lz,
                    show 49152 + 8 * j = (Survive.dpBytes 43 2 11).length + 8 * j by rw [hdp_len1],
                    list_drop_append_add_lz,
                    List.drop_append_of_le_length (by rw [hdp_len2]; omega),
                    List.take_append_of_le_length (by simp only [List.length_drop, hdp_len2]; omega)]
                rw [hsub, ha_mem,
                  hu3_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                  show 0xfb1340 + 8 * i = 0xfe5f70 + 8 * j by omega]
                exact hu2_dp2 j (by rw [hdp_len2]; omega)
              · by_cases h6 : i < 38790
                · let j := i - 32646
                  have hslice := hdp_slice (off := 143360 + 8 * j) (by omega)
                  rw [show 117808 + (143360 + 8 * j) = 8 * i by omega] at hslice
                  rw [hslice]
                  have hsub : (sgDpConcat.drop (143360 + 8 * j)).take 8 = ((Survive.dpBytes 54 1 11).drop (8 * j)).take 8 := by
                    unfold sgDpConcat; simp only [List.append_assoc]
                    rw [show 143360 + 8 * j = (Survive.dpBytes 43 0 11).length + (94208 + 8 * j) by rw [hdp_len0]; omega,
                      list_drop_append_add_lz,
                      show 94208 + 8 * j = (Survive.dpBytes 43 2 11).length + (45056 + 8 * j) by rw [hdp_len1]; omega,
                      list_drop_append_add_lz,
                      show 45056 + 8 * j = (Survive.dpBytes 54 0 10).length + 8 * j by rw [hdp_len2],
                      list_drop_append_add_lz]
                  rw [hsub, ha_mem,
                    hu3_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                    show 0xfb1340 + 8 * i = 0xff0f70 + 8 * j by omega]
                  exact hu2_dp3 j (by rw [hdp_len3]; omega)
                · let j := i - 38790
                  have hj : j < 1554 := by omega
                  have him_slice : (oldSg.data.drop (8 * i)).take 8 = ((sgMidTailData oldSg.data).drop (8 * (1050 + j))).take 8 := by
                    change (oldSg.data.drop (8 * i)).take 8 =
                      (((oldSg.data.drop 109408).take 8400 ++ oldSg.data.drop 310320).drop (8 * (1050 + j))).take 8
                    have hpre_len : ((oldSg.data.drop 109408).take 8400).length = 8400 := by
                      simp only [List.length_take, List.length_drop, hd]; decide
                    rw [show 8 * (1050 + j) = 8400 + 8 * j by omega]
                    conv_rhs =>
                      rw [List.drop_append, hpre_len, Nat.add_sub_cancel_left,
                        List.drop_eq_nil_of_le (by omega), List.nil_append,
                        List.drop_drop, show 310320 + 8 * j = 8 * i by omega]
                  rw [him_slice, ha_mem,
                    hu3_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                    hu2_out _ (fun r hr => by rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                    hu1_out _ (fun r hr => by
                      rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
                    show 0xfb1340 + 8 * i = 0xffaea0 + 8 * (1050 + j) by omega]
                  exact hs6_mt (1050 + j) (by omega)
  · intro i hi; rw [hu_mem_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega : 8 * i < 2 ^ 64)]; omega)]; exact hsk0 i hi
  · intro i hi; rw [hu_mem_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega : 48 + 8 * i < 2 ^ 64)]; omega)]; exact hmsg0 i hi
  · rw [hu_mem_lo 16 (by decide)]; exact hslo0
  · rw [hu_mem_lo 24 (by decide)]; exact hshi0

end ShrincsGolfCandidate.S2769.Machine.BootLz
