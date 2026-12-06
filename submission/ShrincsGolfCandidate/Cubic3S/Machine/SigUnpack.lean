import ShrincsGolfCandidate.Lib.FracCodec
import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigMem

/-!
# `Cubic3S` (`S = 2,851 B`) Signature Unpacking (`SigUnpack.lean`)

Exact `Steps` and `SimRun` refinement for `VR_CODE_unpack_sig` (`180` insns at
`VR_PC_unpack_sig = 0x13d8#64` in `verifyImage`) ↔ `Cubic3S.Wire.decodeSig`:
- Unpacks `1,161`-bit `SMALL` from `SIG` (`0x50`) into `37` limbs at `ADDR_LIMBS` (`0x1600`).
- Pops `4` HT counters into `ADDR_CTRS` (`0x1340`) and `177` `hi` digits into `NARR[0..176]+16`.
- Checks canonical range (`LIMBS == 0`), extracts `R97` into `NARR[177]`, merges `177` `lo` parts
  into `NARR[0..176]`, and checks trailing `1` pad bit `== 0`.
- Returns `a0 = 0#64` iff `(decodeSig (readBuffer s LAYOUT_SIG S_BYTES)).isSome` (with `CtrsAt` and
  `NarrSigAt` matching the decoded `ParsedSig`), else `a0 = 1#64`.
- Proves exact step (`≤ 27,415`) and cycle (`≤ 38,293 ≤ 45,000`) upper bounds.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.SigMem

/-! ### 1. State Predicates (`CtrsAt`, `NarrSigAt`) & Local `RODATA` Counter Helper -/

def CtrsAt (s : MachineState) (ctrs : Fin D_LAYERS → Nat) : Prop :=
  ∀ l : Fin D_LAYERS,
    s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (ctrs l)

def NarrSigAt (s : MachineState) (p : ParsedSig) : Prop :=
  (∀ k : Fin STEP1_SLOTS, NarrAt s k.val (p.step1 k)) ∧
  (∀ k : Fin CHAIN_SLOTS, NarrAt s (STEP1_SLOTS + k.val) (p.chains k)) ∧
  (∀ k : Fin MERKLE_SLOTS, NarrAt s (STEP1_SLOTS + CHAIN_SLOTS + k.val) (p.merkle k)) ∧
  NarrAt s TOTAL_NODES (p.r.zeroExtend 129)

private def roByte (off : Nat) : BitVec 8 := roData.getD off 0#8
private def roU16  (off : Nat) : BitVec 16 := roByte (off + 1) ++ roByte off
private def roU32  (off : Nat) : BitVec 32 := roU16 (off + 2) ++ roU16 off
private def roU64  (off : Nat) : BitVec 64 := roU32 (off + 4) ++ roU32 off

private theorem getByte_eq_extractByte_of_aligned (s : MachineState) (a : Word) (k : Nat)
    (hal : a.toNat % 8 = 0) (hk : k < 8) (hbound : a.toNat + 8 < 2 ^ 64) :
    s.getByte (a + BitVec.ofNat 64 k) = extractByte (s.getMem a) k := by
  have h := getByte_aligned_eq s a hal 0 k hk (by omega)
  have h1 : BitVec.ofNat 64 (a.toNat + (8 * 0 + k)) = a + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [← h1, h, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]

private theorem roData_getMem {s : MachineState} (h : RoDataAt s) (off : Nat)
    (hal : off % 8 = 0) (hlt : off + 8 ≤ RODATA_LEN) :
    s.getMem (RODATA_BASE + BitVec.ofNat 64 off) = roU64 off := by
  set a := RODATA_BASE + BitVec.ofNat 64 off
  have ha_toNat : a.toNat = RODATA_LO + off := roData_addr_toNat off (by unfold RODATA_LEN at *; omega)
  have ha_al : a.toNat % 8 = 0 := by rw [ha_toNat, RODATA_LO]; omega
  have ha_bd : a.toNat + 8 < 2 ^ 64 := by rw [ha_toNat, RODATA_LO, RODATA_LEN] at *; omega
  have hbyte : ∀ k < 8, extractByte (s.getMem a) k = roByte (off + k) := by
    intro k hk
    rw [← getByte_eq_extractByte_of_aligned s a k ha_al hk ha_bd]
    have haddr : a + BitVec.ofNat 64 k = RODATA_BASE + BitVec.ofNat 64 (off + k) := by
      simp only [a, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold RODATA_LEN at hlt; omega
    rw [haddr]
    exact h (off + k) (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (hbyte (i / 8) (by omega))
  rw [extractByte_getLsbD] at hb
  have hlt8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hdiv : i / 8 * 8 + i % 8 = i := by omega
  simp only [hlt8, decide_true, Bool.true_and, hdiv] at hb
  rw [hb]
  have hk : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
            i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hk with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
    · simp only [roU64, roU32, roU16, BitVec.getLsbD_append]
      have hi' : 8 * (i / 8) ≤ i ∧ i < 8 * (i / 8) + 8 := by omega
      rw [h0] at hi'
      repeat' (split_ifs <;> try omega)
      all_goals (congr 2 <;> omega)

set_option maxRecDepth 200000 in
private theorem ro_htMaxCtr (l : Fin 4) :
    roU64 (400 + 64 * l.val + 0x20) = BitVec.ofNat 64 (htMaxCtr l.val) := by
  fin_cases l <;> decide

private theorem roData_htMaxCtr {s : MachineState} (h : RoDataAt s) (l : Fin 4) :
    s.getMem (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l.val + 32)) =
      BitVec.ofNat 64 (htMaxCtr l.val) := by
  have h1 := roData_getMem h (400 + 64 * l.val + 0x20) (by omega) (by unfold RODATA_LEN; omega)
  rw [h1, ro_htMaxCtr l]

/-! ### 2. `SigBit` ↔ `readBuffer`, `SMALL` Limb Equivalence, and Chunked `FracCodec` -/

theorem readBuffer_sig_getLsbD (s : MachineState) {b : Nat} (hb : b < 8 * S_BYTES) :
    (readBuffer s LAYOUT_SIG S_BYTES).getLsbD b = SigBit s b := by
  rw [readBuffer_getLsbD s LAYOUT_SIG S_BYTES b hb]
  have hdiv : b / 8 = 8 * (b / 64) + (b / 8) % 8 := by omega
  have haddr : BitVec.ofNat 64 (LAYOUT_SIG + b / 8) =
      BitVec.ofNat 64 ((0x50#64 : Word).toNat + (8 * (b / 64) + (b / 8) % 8)) := by
    rw [show (0x50#64 : Word).toNat = LAYOUT_SIG by rfl, ← hdiv]
  rw [haddr, getByte_aligned_eq s 0x50#64 (by decide) (b / 64) ((b / 8) % 8)
    (Nat.mod_lt _ (by decide)) (by unfold S_BYTES at hb; simp; omega)]
  have hlt8 : b % 8 < 8 := Nat.mod_lt b (by decide)
  rw [extractByte_getLsbD]
  simp only [hlt8, decide_true, Bool.true_and]
  have hsig : (0x50#64 : Word) + BitVec.ofNat 64 (8 * (b / 64)) = sigW (b / 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, sigW_toNat (k := b / 64) (by unfold S_BYTES at hb; omega)]
    rw [show (0x50#64 : Word).toNat = 0x50 from rfl, BitVec.toNat_ofNat]
    unfold S_BYTES at hb; omega
  rw [hsig, SigBit]
  congr 1; omega

private theorem testBit_ofLimbs_cons {l : Nat} {ls : List Nat} (hl : l < 2 ^ 32) (b : Nat) :
    (FracCodec.ofLimbs (l :: ls)).testBit b =
      if b < 32 then l.testBit b else (FracCodec.ofLimbs ls).testBit (b - 32) := by
  rw [FracCodec.ofLimbs_cons]
  by_cases hb : b < 32
  · rw [if_pos hb]
    have h1 : (l + 2 ^ 32 * FracCodec.ofLimbs ls) % 2 ^ 32 = l := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    have h2 := Nat.testBit_mod_two_pow (l + 2 ^ 32 * FracCodec.ofLimbs ls) 32 b
    rw [h1] at h2
    rw [h2]; simp [hb]
  · rw [if_neg hb]
    have hexp : b = 32 + (b - 32) := by omega
    conv_lhs => rw [hexp]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ 32), Nat.div_eq_of_lt hl, Nat.zero_add]

theorem testBit_ofLimbs {ls : List Nat} (hok : FracCodec.LimbsOK ls) (b : Nat) :
    (FracCodec.ofLimbs ls).testBit b =
      (decide (b / 32 < ls.length) && (ls.getD (b / 32) 0).testBit (b % 32)) := by
  induction ls generalizing b with
  | nil => simp
  | cons l ls ih =>
    have hl : l < 2 ^ 32 := hok l List.mem_cons_self
    have hok' : FracCodec.LimbsOK ls := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    rw [testBit_ofLimbs_cons hl]
    by_cases hb : b < 32
    · have hd : b / 32 = 0 := Nat.div_eq_of_lt hb
      have hm : b % 32 = b := Nat.mod_eq_of_lt hb
      simp [hb, hd, hm]
    · have hd : b / 32 = (b - 32) / 32 + 1 := by omega
      have hm : b % 32 = (b - 32) % 32 := by omega
      rw [if_neg hb, ih hok' (b - 32), hd, hm]
      simp [List.getD_eq_getElem?_getD]

private theorem testBit_word32_sig (s : MachineState) {w : BitVec 32} {pos n : Nat} (hn : n ≤ 32)
    (hbits : ∀ j < 64, (w.zeroExtend 64).getLsbD j = (decide (j < n) && SigBit s (pos + j)))
    (j : Nat) :
    w.toNat.testBit j = (decide (j < n) && SigBit s (pos + j)) := by
  by_cases hj : j < 32
  · have hb := hbits j (by omega)
    simp only [BitVec.truncate_eq_setWidth, ← BitVec.testBit_toNat] at hb
    exact hb
  · have hlt : w.toNat < 2 ^ 32 := w.isLt
    have h0 : w.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h0]; simp [show ¬ j < n by omega]

theorem ofLimbs_small_eq {s : MachineState} {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls)
    (hlow : ∀ i < 36, ∀ j, (ls.getD i 0).testBit j = (decide (j < 32) && SigBit s (32 * i + j)))
    (htop : ∀ j, (ls.getD 36 0).testBit j = (decide (j < 9) && SigBit s (1152 + j))) :
    FracCodec.ofLimbs ls = ((readBuffer s LAYOUT_SIG S_BYTES).extractLsb' 0 1161).toNat := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_ofLimbs hok b, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  have hlen37 : ls.length = 37 := by rw [hlen]; rfl
  by_cases hb : b < 1161
  · rw [decide_eq_true hb, Bool.true_and, readBuffer_sig_getLsbD s (by unfold S_BYTES; omega)]
    have hlt37 : b / 32 < ls.length := by rw [hlen37]; omega
    rw [decide_eq_true hlt37, Bool.true_and]
    by_cases h36 : b / 32 < 36
    · rw [hlow (b / 32) h36 (b % 32)]
      simp [Nat.mod_lt b (by decide : 0 < 32), show 32 * (b / 32) + b % 32 = b by omega]
    · have heq : b / 32 = 36 := by omega
      rw [heq, htop (b % 32)]
      have hm : b % 32 < 9 := by omega
      simp [hm, show 1152 + b % 32 = b by omega]
  · rw [decide_eq_false hb, Bool.false_and]
    by_cases hlt : b / 32 < ls.length
    · rw [decide_eq_true hlt, Bool.true_and]
      have heq : b / 32 = 36 := by omega
      rw [heq, htop (b % 32)]
      simp [show ¬ (b % 32 < 9) by omega]
    · simp [hlt]

def chunkRadices : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, 141 ^ 4, 141] ++
  List.replicate 34 (67 ^ 5) ++ [67, 67]

theorem chunkRadices_prod : chunkRadices.prod = smallRadices.prod := by
  rw [smallRadices_prod_eq]
  simp only [chunkRadices, List.prod_append, List.prod_cons, List.prod_nil, List.prod_replicate,
    htMaxCtr, STEP1_SLOTS, CHAIN_SLOTS, MERKLE_SLOTS, WIRE_S1, WIRE_HI]
  ring

theorem chunkRadices_pos : ∀ r ∈ chunkRadices, 0 < r := by
  intro r hr
  simp only [chunkRadices, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
    or_false] at hr
  rcases hr with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl)) <;> decide

theorem chunkRadices_le : ∀ r ∈ chunkRadices, r ≤ 2 ^ 32 := by
  intro r hr
  simp only [chunkRadices, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
    or_false] at hr
  rcases hr with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl)) <;> decide

private theorem decode_mod_prod : ∀ (rs : List Nat) (v : Nat),
    FracCodec.decode rs (v % rs.prod) = FracCodec.decode rs v
  | [], _ => rfl
  | r :: rs, v => by
    simp only [FracCodec.decode_cons, List.prod_cons]
    by_cases hr : r = 0
    · subst hr; simp
    · have hm : (v % (r * rs.prod)) % r = v % r := Nat.mod_mod_of_dvd v (dvd_mul_right r rs.prod)
      have hd : (v % (r * rs.prod)) / r = (v / r) % rs.prod := by
        rw [Nat.mul_comm r rs.prod, Nat.mod_mul_left_div_self]
      rw [hm, hd, decode_mod_prod rs (v / r)]

private theorem decode_append : ∀ (rs₁ rs₂ : List Nat) (_hrs₁ : ∀ r ∈ rs₁, 0 < r) (v : Nat),
    FracCodec.decode (rs₁ ++ rs₂) v = FracCodec.decode rs₁ v ++ FracCodec.decode rs₂ (v / rs₁.prod)
  | [], rs₂, _, v => by simp
  | r :: rs₁, rs₂, hrs₁, v => by
    have hrs' : ∀ r' ∈ rs₁, 0 < r' := fun r' hr' => hrs₁ r' (List.mem_cons_of_mem _ hr')
    simp only [List.cons_append, FracCodec.decode_cons, List.prod_cons]
    rw [decode_append rs₁ rs₂ hrs' (v / r), Nat.div_div_eq_div_mul, Nat.mul_comm r rs₁.prod]

theorem decode_chunk_expand (rs₁ rs₂ : List Nat) (hrs₁ : ∀ r ∈ rs₁, 0 < r) (v : Nat) :
    FracCodec.decode (rs₁ ++ rs₂) v =
      FracCodec.decode rs₁ (v % rs₁.prod) ++ FracCodec.decode rs₂ (v / rs₁.prod) := by
  rw [decode_append rs₁ rs₂ hrs₁ v, decode_mod_prod rs₁ v]

theorem smallRadices_split :
    smallRadices =
      [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3] ++
      (List.replicate 4 141 ++ [141] ++
       (List.replicate (34 * 5) 67 ++ [67, 67])) := by
  unfold smallRadices htMaxCtr STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS WIRE_S1 WIRE_HI
  have h1 : List.replicate 5 141 = List.replicate 4 141 ++ [141] := by decide
  have h2 : List.replicate (132 + 40) 67 = List.replicate (34 * 5) 67 ++ [67, 67] := by
    rw [show 132 + 40 = 34 * 5 + 2 by omega, List.replicate_add]; rfl
  rw [h1, h2]
  simp only [List.append_assoc]

private theorem decode_pow_chunk (r k : Nat) :
    ∀ v, FracCodec.decode (List.replicate k r) v =
      List.ofFn fun j : Fin k => (v / r ^ j.val) % r := by
  induction k with
  | zero => intro v; simp
  | succ k ih =>
    intro v
    rw [List.replicate_succ, FracCodec.decode_cons, ih (v / r)]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn, Nat.div_div_eq_div_mul, pow_succ]
        rw [Nat.mul_comm (r ^ i) r]

private theorem nodeOfParts_regs {k H sh rsh : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (hH : H ≤ 2 ^ 64)
    (hk64 : 64 < k) (hsh : sh = k - 64) (hrsh : rsh = 128 - k) (hk128 : k < 128)
    (lo0 : BitVec 64) (lo1_raw : BitVec 64) (hlo1 : lo1_raw.toNat < 2 ^ sh)
    {hi : Nat} (hhi : hi < H) :
    let lo : BitVec k := BitVec.ofNat k (lo0.toNat + lo1_raw.toNat * 2 ^ 64)
    nodeLo0 (ofParts lo hi) = lo0 ∧
    nodeLo1 (ofParts lo hi) = ((BitVec.ofNat 64 hi) <<< sh) ||| lo1_raw ∧
    BitVec.ofNat 64 (nodeHiBit (ofParts lo hi)) = (BitVec.ofNat 64 hi) >>> rsh := by
  intro lo
  have hlo_lt : lo0.toNat + lo1_raw.toNat * 2 ^ 64 < 2 ^ k := by
    have h0 := lo0.isLt
    have hpow : 2 ^ k = 2 ^ sh * 2 ^ 64 := by rw [← pow_add]; congr 1; omega
    rw [hpow]; nlinarith
  have hlo_toNat : lo.toNat = lo0.toNat + lo1_raw.toNat * 2 ^ 64 := by
    simp only [lo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo_lt]
  have hhi_lt : hi < 2 ^ 64 := lt_of_lt_of_le hhi hH
  have hsh_lt : sh < 64 := by omega
  have hrsh_lt : rsh < 64 := by omega
  have hparts : (ofParts lo hi).toNat = lo0.toNat + (lo1_raw.toNat + hi * 2 ^ sh) * 2 ^ 64 := by
    rw [ofParts_toNat hk lo hhi, hlo_toNat]
    have hpow : 2 ^ k = 2 ^ sh * 2 ^ 64 := by rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hparts, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo0.isLt]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hparts, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 64),
      Nat.div_eq_of_lt lo0.isLt, Nat.zero_add]
    rw [BitVec.or_comm, bv_or_shl_toNat lo1_raw (BitVec.ofNat 64 hi) sh hsh_lt hlo1,
      bv_ofNat_toNat_of_lt hhi_lt]
    have hrsh_eq : 64 - sh = rsh := by omega
    rw [hrsh_eq, show (2 : Nat) ^ 64 = 2 ^ sh * 2 ^ rsh by rw [← pow_add]; congr 1; omega]
    have hmod_hi : hi = hi % 2 ^ rsh + (hi / 2 ^ rsh) * 2 ^ rsh := by
      rw [Nat.add_comm, Nat.mul_comm]; exact (Nat.div_add_mod hi (2 ^ rsh)).symm
    have hlt_prod : lo1_raw.toNat + (hi % 2 ^ rsh) * 2 ^ sh < 2 ^ sh * 2 ^ rsh := by
      have hm := Nat.mod_lt hi (by positivity : 0 < 2 ^ rsh)
      nlinarith
    conv_lhs =>
      rw [hmod_hi, Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc,
        Nat.mul_comm (2 ^ rsh) (2 ^ sh), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_prod]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeHiBit_eq_div, hparts, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hhi_lt,
      Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by have := (ofParts lo hi).isLt; omega)]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
    have h64 : (2 : Nat) ^ 64 = 2 ^ sh * 2 ^ rsh := by rw [← pow_add]; congr 1; omega
    rw [h128, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 64),
      Nat.div_eq_of_lt lo0.isLt, Nat.zero_add,
      h64, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ sh),
      Nat.div_eq_of_lt hlo1, Nat.zero_add]

/-! ### 3. Symbolic Blocks & Instruction Decoders for `VR_CODE_unpack_sig` -/

private theorem decode_sw_a2_t0 : decodeInstruction 0x00c2a023#32 = some (.base (.SW .x5 .x12 0#12)) := rfl
private theorem decode_lwu_t2_t0 : decodeInstruction 0x0002e383#32 = some (.base (.LWU .x7 .x5 0#12)) := rfl

private theorem decode_jal_13  : decodeInstruction 0xf89ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1fff88))) := rfl
private theorem decode_jal_24  : decodeInstruction 0xf5dff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1fff5c))) := rfl
private theorem decode_jal_36  : decodeInstruction 0xef1ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffef0))) := rfl
private theorem decode_jal_46  : decodeInstruction 0xec9ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffec8))) := rfl
private theorem decode_jal_60  : decodeInstruction 0xe91ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffe90))) := rfl
private theorem decode_jal_76  : decodeInstruction 0xe51ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffe50))) := rfl
private theorem decode_jal_98  : decodeInstruction 0xdf9ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffdf8))) := rfl
private theorem decode_jal_115 : decodeInstruction 0xdf1ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffdf0))) := rfl
private theorem decode_jal_122 : decodeInstruction 0xdd5ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffdd4))) := rfl
private theorem decode_jal_136 : decodeInstruction 0xd9dff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffd9c))) := rfl
private theorem decode_jal_153 : decodeInstruction 0xd59ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffd58))) := rfl
private theorem decode_jal_166 : decodeInstruction 0xd25ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffd24))) := rfl

private def unpackSigWords : List (BitVec 32) :=
  [0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x00000413#32, 0x00000493#32,
   0x02400913#32, 0x00048513#32, 0x02000593#32, 0xf89ff0ef#32, 0x00241293#32, 0x00001337#32, 0x60030313#32, 0x006282b3#32, 0x00c2a023#32, 0x02048493#32,
   0x00140413#32, 0xfd246ce3#32, 0x00048513#32, 0x00900593#32, 0xf5dff0ef#32, 0x000012b7#32, 0x69028293#32, 0x00c2a023#32, 0x00948493#32, 0x00000413#32,
   0x00400913#32, 0x00641293#32, 0x01000337#32, 0xf0030313#32, 0x006282b3#32, 0x0202b503#32, 0xef1ff0ef#32, 0x00341293#32, 0x00001337#32, 0x34030313#32,
   0x006282b3#32, 0x00a2b023#32, 0x00140413#32, 0xfd2468e3#32, 0x178f2537#32, 0x99150513#32, 0xec9ff0ef#32, 0x00050993#32, 0x00000413#32, 0x00400913#32,
   0x08d00a13#32, 0x0349f3b3#32, 0x0349d9b3#32, 0x00541293#32, 0x00002337#32, 0x006282b3#32, 0x0072b823#32, 0x00140413#32, 0xff2462e3#32, 0x08d00513#32,
   0xe91ff0ef#32, 0x00050993#32, 0x00400413#32, 0x00500913#32, 0x0349f3b3#32, 0x0349d9b3#32, 0x00541293#32, 0x00002337#32, 0x006282b3#32, 0x0072b823#32,
   0x00140413#32, 0xff2462e3#32, 0x00000413#32, 0x04300a13#32, 0x50794537#32, 0x63350513#32, 0xe51ff0ef#32, 0x00050993#32, 0x00000913#32, 0x0349f3b3#32,
   0x0349d9b3#32, 0x00500293#32, 0x025402b3#32, 0x012282b3#32, 0x00528293#32, 0x00529293#32, 0x00002337#32, 0x006282b3#32, 0x0072b823#32, 0x00190913#32,
   0x00500293#32, 0xfc5968e3#32, 0x00140413#32, 0x02200293#32, 0xfa5468e3#32, 0x0af00413#32, 0x0b100913#32, 0x04300513#32, 0xdf9ff0ef#32, 0x00541293#32,
   0x00002337#32, 0x006282b3#32, 0x00a2b823#32, 0x00140413#32, 0xff2462e3#32, 0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x69430313#32, 0x0002e383#32,
   0x0e039863#32, 0x00428293#32, 0xfe62eae3#32, 0x00048513#32, 0x04000593#32, 0xdf1ff0ef#32, 0x000032b7#32, 0x62028293#32, 0x00c2b023#32, 0x04048493#32,
   0x00048513#32, 0x02100593#32, 0xdd5ff0ef#32, 0x000032b7#32, 0x62028293#32, 0x00c2b423#32, 0x0002b823#32, 0x0002bc23#32, 0x02148493#32, 0x00000413#32,
   0x0b100913#32, 0x00541993#32, 0x00002337#32, 0x006989b3#32, 0x00048513#32, 0x04000593#32, 0xd9dff0ef#32, 0x00c9b023#32, 0x04048493#32, 0x00500293#32,
   0x00546c63#32, 0x08900293#32, 0x00546e63#32, 0x03900a13#32, 0x00700a93#32, 0x0180006f#32, 0x03900a13#32, 0x00700a93#32, 0x00c0006f#32, 0x03a00a13#32,
   0x00600a93#32, 0x00048513#32, 0x000a0593#32, 0xd59ff0ef#32, 0x0109b283#32, 0x01429333#32, 0x00c36333#32, 0x0152d3b3#32, 0x0069b423#32, 0x0079b823#32,
   0x0009bc23#32, 0x014484b3#32, 0x00140413#32, 0xf92460e3#32, 0x00048513#32, 0x00100593#32, 0xd25ff0ef#32, 0x00061663#32, 0x00000513#32, 0x0080006f#32,
   0x00100513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32]

set_option maxRecDepth 200000 in
private theorem unpackSigWords_len : unpackSigWords.length = 180 := rfl

set_option maxRecDepth 200000 in
private theorem unpackSigCode_eq : unpackSigCode = unpackSigWords := by decide

private theorem us_sub {image : Image} {base : Word} (hcode : CodeAt image base unpackSigCode)
    (i n : Nat) (h : i + n ≤ 180) :
    CodeAt image (base + BitVec.ofNat 64 (4 * i)) ((unpackSigWords.drop i).take n) :=
  CodeAt.sub (unpackSigCode_eq ▸ hcode) i n (by rw [unpackSigWords_len]; exact h)

private def usBlkPro      : List (BitVec 32) := (unpackSigWords.drop 0).take 11
private def usBlkRL0      : List (BitVec 32) := (unpackSigWords.drop 11).take 2
private def usBlkRL1      : List (BitVec 32) := (unpackSigWords.drop 14).take 4
private def usBlkRL2      : List (BitVec 32) := (unpackSigWords.drop 19).take 3
private def usBlkTop0     : List (BitVec 32) := (unpackSigWords.drop 22).take 2
private def usBlkTop1     : List (BitVec 32) := (unpackSigWords.drop 25).take 2
private def usBlkTop2     : List (BitVec 32) := (unpackSigWords.drop 28).take 3
private def usBlkCtr0     : List (BitVec 32) := (unpackSigWords.drop 31).take 5
private def usBlkCtr1     : List (BitVec 32) := (unpackSigWords.drop 37).take 7
private def usBlkS1C0     : List (BitVec 32) := (unpackSigWords.drop 44).take 2
private def usBlkS1C1     : List (BitVec 32) := (unpackSigWords.drop 47).take 4
private def usBlkS1CLoop  : List (BitVec 32) := (unpackSigWords.drop 51).take 8
private def usBlkS1R0     : List (BitVec 32) := (unpackSigWords.drop 59).take 1
private def usBlkS1R1     : List (BitVec 32) := (unpackSigWords.drop 61).take 3
private def usBlkS1RLoop  : List (BitVec 32) := (unpackSigWords.drop 64).take 8
private def usBlkS1End    : List (BitVec 32) := (unpackSigWords.drop 72).take 2
private def usBlkFC0      : List (BitVec 32) := (unpackSigWords.drop 74).take 2
private def usBlkFC1      : List (BitVec 32) := (unpackSigWords.drop 77).take 2
private def usBlkFin      : List (BitVec 32) := (unpackSigWords.drop 79).take 13
private def usBlkFCNext   : List (BitVec 32) := (unpackSigWords.drop 92).take 3
private def usBlkFRInit   : List (BitVec 32) := (unpackSigWords.drop 95).take 2
private def usBlkFR0      : List (BitVec 32) := (unpackSigWords.drop 97).take 1
private def usBlkFR1      : List (BitVec 32) := (unpackSigWords.drop 99).take 6
private def usBlkZInit    : List (BitVec 32) := (unpackSigWords.drop 105).take 4
private def usBlkZBr      : List (BitVec 32) := (unpackSigWords.drop 110).take 1
private def usBlkZNext    : List (BitVec 32) := (unpackSigWords.drop 111).take 2
private def usBlkR97A     : List (BitVec 32) := (unpackSigWords.drop 113).take 2
private def usBlkR97B     : List (BitVec 32) := (unpackSigWords.drop 116).take 6
private def usBlkR97C     : List (BitVec 32) := (unpackSigWords.drop 123).take 8
private def usBlkRLo0     : List (BitVec 32) := (unpackSigWords.drop 131).take 5
private def usBlkRLoBr1   : List (BitVec 32) := (unpackSigWords.drop 137).take 4
private def usBlkRLoBr2   : List (BitVec 32) := (unpackSigWords.drop 141).take 2
private def usBlkRLoMk    : List (BitVec 32) := (unpackSigWords.drop 143).take 3
private def usBlkRLoS1    : List (BitVec 32) := (unpackSigWords.drop 146).take 3
private def usBlkRLoCh    : List (BitVec 32) := (unpackSigWords.drop 149).take 2
private def usBlkRLoHi    : List (BitVec 32) := (unpackSigWords.drop 151).take 2
private def usBlkRLoStore : List (BitVec 32) := (unpackSigWords.drop 154).take 10
private def usBlkPad0     : List (BitVec 32) := (unpackSigWords.drop 164).take 2
private def usBlkPadBr    : List (BitVec 32) := (unpackSigWords.drop 167).take 1
private def usBlkOk       : List (BitVec 32) := (unpackSigWords.drop 168).take 2
private def usBlkFail     : List (BitVec 32) := (unpackSigWords.drop 170).take 1
private def usBlkEpi      : List (BitVec 32) := (unpackSigWords.drop 171).take 8

set_option maxRecDepth 100000 in shrincs_block usSymPro      := symRun {} usBlkPro      0x1000#64 14
set_option maxRecDepth 100000 in shrincs_block usSymRL0      := symRun {} usBlkRL0      0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymRL1      := symRun {} usBlkRL1      0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block usSymRL2      := symRun {} usBlkRL2      0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymTop0     := symRun {} usBlkTop0     0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymTop1     := symRun {} usBlkTop1     0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymTop2     := symRun {} usBlkTop2     0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymCtr0     := symRun {} usBlkCtr0     0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block usSymCtr1     := symRun {} usBlkCtr1     0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block usSymS1C0     := symRun {} usBlkS1C0     0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymS1C1     := symRun {} usBlkS1C1     0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block usSymS1CLoop  := symRun {} usBlkS1CLoop  0x1000#64 12
set_option maxRecDepth 100000 in shrincs_block usSymS1R0     := symRun {} usBlkS1R0     0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block usSymS1R1     := symRun {} usBlkS1R1     0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymS1RLoop  := symRun {} usBlkS1RLoop  0x1000#64 12
set_option maxRecDepth 100000 in shrincs_block usSymS1End    := symRun {} usBlkS1End    0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymFC0      := symRun {} usBlkFC0      0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymFC1      := symRun {} usBlkFC1      0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymFin      := symRun {} usBlkFin      0x1000#64 16
set_option maxRecDepth 100000 in shrincs_block usSymFCNext   := symRun {} usBlkFCNext   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymFRInit   := symRun {} usBlkFRInit   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymFR0      := symRun {} usBlkFR0      0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block usSymFR1      := symRun {} usBlkFR1      0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block usSymZInit    := symRun {} usBlkZInit    0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block usSymZBr      := symRun {} usBlkZBr      0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block usSymZNext    := symRun {} usBlkZNext    0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymR97A     := symRun {} usBlkR97A     0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymR97B     := symRun {} usBlkR97B     0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block usSymR97C     := symRun {} usBlkR97C     0x1000#64 12
set_option maxRecDepth 100000 in shrincs_block usSymRLo0     := symRun {} usBlkRLo0     0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block usSymRLoBr1   := symRun {} usBlkRLoBr1   0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block usSymRLoBr2   := symRun {} usBlkRLoBr2   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymRLoMk    := symRun {} usBlkRLoMk    0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymRLoS1    := symRun {} usBlkRLoS1    0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymRLoCh    := symRun {} usBlkRLoCh    0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymRLoHi    := symRun {} usBlkRLoHi    0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymRLoStore := symRun {} usBlkRLoStore 0x1000#64 14
set_option maxRecDepth 100000 in shrincs_block usSymPad0     := symRun {} usBlkPad0     0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymPadBr    := symRun {} usBlkPadBr    0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block usSymOk       := symRun {} usBlkOk       0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block usSymFail     := symRun {} usBlkFail     0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block usSymEpi      := symRun {} usBlkEpi      0x1000#64 12

private theorem usIndepPro      : allPcIndep usBlkPro      = true := rfl
private theorem usIndepRL0      : allPcIndep usBlkRL0      = true := rfl
private theorem usIndepRL1      : allPcIndep usBlkRL1      = true := rfl
private theorem usIndepRL2      : allPcIndep usBlkRL2      = true := rfl
private theorem usIndepTop0     : allPcIndep usBlkTop0     = true := rfl
private theorem usIndepTop1     : allPcIndep usBlkTop1     = true := rfl
private theorem usIndepTop2     : allPcIndep usBlkTop2     = true := rfl
private theorem usIndepCtr0     : allPcIndep usBlkCtr0     = true := rfl
private theorem usIndepCtr1     : allPcIndep usBlkCtr1     = true := rfl
private theorem usIndepS1C0     : allPcIndep usBlkS1C0     = true := rfl
private theorem usIndepS1C1     : allPcIndep usBlkS1C1     = true := rfl
private theorem usIndepS1CLoop  : allPcIndep usBlkS1CLoop  = true := rfl
private theorem usIndepS1R0     : allPcIndep usBlkS1R0     = true := rfl
private theorem usIndepS1R1     : allPcIndep usBlkS1R1     = true := rfl
private theorem usIndepS1RLoop  : allPcIndep usBlkS1RLoop  = true := rfl
private theorem usIndepS1End    : allPcIndep usBlkS1End    = true := rfl
private theorem usIndepFC0      : allPcIndep usBlkFC0      = true := rfl
private theorem usIndepFC1      : allPcIndep usBlkFC1      = true := rfl
private theorem usIndepFin      : allPcIndep usBlkFin      = true := rfl
private theorem usIndepFCNext   : allPcIndep usBlkFCNext   = true := rfl
private theorem usIndepFRInit   : allPcIndep usBlkFRInit   = true := rfl
private theorem usIndepFR0      : allPcIndep usBlkFR0      = true := rfl
private theorem usIndepFR1      : allPcIndep usBlkFR1      = true := rfl
private theorem usIndepZInit    : allPcIndep usBlkZInit    = true := rfl
private theorem usIndepZBr      : allPcIndep usBlkZBr      = true := rfl
private theorem usIndepZNext    : allPcIndep usBlkZNext    = true := rfl
private theorem usIndepR97A     : allPcIndep usBlkR97A     = true := rfl
private theorem usIndepR97B     : allPcIndep usBlkR97B     = true := rfl
private theorem usIndepR97C     : allPcIndep usBlkR97C     = true := rfl
private theorem usIndepRLo0     : allPcIndep usBlkRLo0     = true := rfl
private theorem usIndepRLoBr1   : allPcIndep usBlkRLoBr1   = true := rfl
private theorem usIndepRLoBr2   : allPcIndep usBlkRLoBr2   = true := rfl
private theorem usIndepRLoMk    : allPcIndep usBlkRLoMk    = true := rfl
private theorem usIndepRLoS1    : allPcIndep usBlkRLoS1    = true := rfl
private theorem usIndepRLoCh    : allPcIndep usBlkRLoCh    = true := rfl
private theorem usIndepRLoHi    : allPcIndep usBlkRLoHi    = true := rfl
private theorem usIndepRLoStore : allPcIndep usBlkRLoStore = true := rfl
private theorem usIndepPad0     : allPcIndep usBlkPad0     = true := rfl
private theorem usIndepPadBr    : allPcIndep usBlkPadBr    = true := rfl
private theorem usIndepOk       : allPcIndep usBlkOk       = true := rfl
private theorem usIndepFail     : allPcIndep usBlkFail     = true := rfl
private theorem usIndepEpi      : allPcIndep usBlkEpi      = true := rfl

def unpackSigClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29]
private def usBodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x28, .x29]

private theorem usPresPro      : regFilePreserved (.x2 :: usBodyClob) usSymPro.res.st.regs      = true := rfl
private theorem usPresRL0      : regFilePreserved usBodyClob usSymRL0.res.st.regs      = true := rfl
private theorem usPresRL1      : regFilePreserved usBodyClob usSymRL1.res.st.regs      = true := rfl
private theorem usPresRL2      : regFilePreserved usBodyClob usSymRL2.res.st.regs      = true := rfl
private theorem usPresTop0     : regFilePreserved usBodyClob usSymTop0.res.st.regs     = true := rfl
private theorem usPresTop1     : regFilePreserved usBodyClob usSymTop1.res.st.regs     = true := rfl
private theorem usPresTop2     : regFilePreserved usBodyClob usSymTop2.res.st.regs     = true := rfl
private theorem usPresCtr0     : regFilePreserved usBodyClob usSymCtr0.res.st.regs     = true := rfl
private theorem usPresCtr1     : regFilePreserved usBodyClob usSymCtr1.res.st.regs     = true := rfl
private theorem usPresS1C0     : regFilePreserved usBodyClob usSymS1C0.res.st.regs     = true := rfl
private theorem usPresS1C1     : regFilePreserved usBodyClob usSymS1C1.res.st.regs     = true := rfl
private theorem usPresS1CLoop  : regFilePreserved usBodyClob usSymS1CLoop.res.st.regs  = true := rfl
private theorem usPresS1R0     : regFilePreserved usBodyClob usSymS1R0.res.st.regs     = true := rfl
private theorem usPresS1R1     : regFilePreserved usBodyClob usSymS1R1.res.st.regs     = true := rfl
private theorem usPresS1RLoop  : regFilePreserved usBodyClob usSymS1RLoop.res.st.regs  = true := rfl
private theorem usPresS1End    : regFilePreserved usBodyClob usSymS1End.res.st.regs    = true := rfl
private theorem usPresFC0      : regFilePreserved usBodyClob usSymFC0.res.st.regs      = true := rfl
private theorem usPresFC1      : regFilePreserved usBodyClob usSymFC1.res.st.regs      = true := rfl
private theorem usPresFin      : regFilePreserved usBodyClob usSymFin.res.st.regs      = true := rfl
private theorem usPresFCNext   : regFilePreserved usBodyClob usSymFCNext.res.st.regs   = true := rfl
private theorem usPresFRInit   : regFilePreserved usBodyClob usSymFRInit.res.st.regs   = true := rfl
private theorem usPresFR0      : regFilePreserved usBodyClob usSymFR0.res.st.regs      = true := rfl
private theorem usPresFR1      : regFilePreserved usBodyClob usSymFR1.res.st.regs      = true := rfl
private theorem usPresZInit    : regFilePreserved usBodyClob usSymZInit.res.st.regs    = true := rfl
private theorem usPresZBr      : regFilePreserved usBodyClob usSymZBr.res.st.regs      = true := rfl
private theorem usPresZNext    : regFilePreserved usBodyClob usSymZNext.res.st.regs    = true := rfl
private theorem usPresR97A     : regFilePreserved usBodyClob usSymR97A.res.st.regs     = true := rfl
private theorem usPresR97B     : regFilePreserved usBodyClob usSymR97B.res.st.regs     = true := rfl
private theorem usPresR97C     : regFilePreserved usBodyClob usSymR97C.res.st.regs     = true := rfl
private theorem usPresRLo0     : regFilePreserved usBodyClob usSymRLo0.res.st.regs     = true := rfl
private theorem usPresRLoBr1   : regFilePreserved usBodyClob usSymRLoBr1.res.st.regs   = true := rfl
private theorem usPresRLoBr2   : regFilePreserved usBodyClob usSymRLoBr2.res.st.regs   = true := rfl
private theorem usPresRLoMk    : regFilePreserved usBodyClob usSymRLoMk.res.st.regs    = true := rfl
private theorem usPresRLoS1    : regFilePreserved usBodyClob usSymRLoS1.res.st.regs    = true := rfl
private theorem usPresRLoCh    : regFilePreserved usBodyClob usSymRLoCh.res.st.regs    = true := rfl
private theorem usPresRLoHi    : regFilePreserved usBodyClob usSymRLoHi.res.st.regs    = true := rfl
private theorem usPresRLoStore : regFilePreserved usBodyClob usSymRLoStore.res.st.regs = true := rfl
private theorem usPresPad0     : regFilePreserved usBodyClob usSymPad0.res.st.regs     = true := rfl
private theorem usPresPadBr    : regFilePreserved usBodyClob usSymPadBr.res.st.regs    = true := rfl
private theorem usPresOk       : regFilePreserved usBodyClob usSymOk.res.st.regs       = true := rfl
private theorem usPresFail     : regFilePreserved usBodyClob usSymFail.res.st.regs     = true := rfl
private theorem usPresEpi      : regFilePreserved (.x2 :: usBodyClob) usSymEpi.res.st.regs = true := rfl

private theorem usMemRL0    : usSymRL0.res.st.mem    = [] := rfl
private theorem usMemRL1    : usSymRL1.res.st.mem    = [] := rfl
private theorem usMemRL2    : usSymRL2.res.st.mem    = [] := rfl
private theorem usMemTop0   : usSymTop0.res.st.mem   = [] := rfl
private theorem usMemTop1   : usSymTop1.res.st.mem   = [] := rfl
private theorem usMemTop2   : usSymTop2.res.st.mem   = [] := rfl
private theorem usMemCtr0   : usSymCtr0.res.st.mem   = [] := rfl
private theorem usMemS1C0   : usSymS1C0.res.st.mem   = [] := rfl
private theorem usMemS1C1   : usSymS1C1.res.st.mem   = [] := rfl
private theorem usMemS1R0   : usSymS1R0.res.st.mem   = [] := rfl
private theorem usMemS1R1   : usSymS1R1.res.st.mem   = [] := rfl
private theorem usMemS1End  : usSymS1End.res.st.mem  = [] := rfl
private theorem usMemFC0    : usSymFC0.res.st.mem    = [] := rfl
private theorem usMemFC1    : usSymFC1.res.st.mem    = [] := rfl
private theorem usMemFCNext : usSymFCNext.res.st.mem = [] := rfl
private theorem usMemFRInit : usSymFRInit.res.st.mem = [] := rfl
private theorem usMemFR0    : usSymFR0.res.st.mem    = [] := rfl
private theorem usMemZInit  : usSymZInit.res.st.mem  = [] := rfl
private theorem usMemZBr    : usSymZBr.res.st.mem    = [] := rfl
private theorem usMemZNext  : usSymZNext.res.st.mem  = [] := rfl
private theorem usMemR97A   : usSymR97A.res.st.mem   = [] := rfl
private theorem usMemRLo0   : usSymRLo0.res.st.mem   = [] := rfl
private theorem usMemRLoBr2 : usSymRLoBr2.res.st.mem = [] := rfl
private theorem usMemRLoMk  : usSymRLoMk.res.st.mem  = [] := rfl
private theorem usMemRLoS1  : usSymRLoS1.res.st.mem  = [] := rfl
private theorem usMemRLoCh  : usSymRLoCh.res.st.mem  = [] := rfl
private theorem usMemRLoHi  : usSymRLoHi.res.st.mem  = [] := rfl
private theorem usMemPad0   : usSymPad0.res.st.mem   = [] := rfl
private theorem usMemPadBr  : usSymPadBr.res.st.mem  = [] := rfl
private theorem usMemOk     : usSymOk.res.st.mem     = [] := rfl
private theorem usMemFail   : usSymFail.res.st.mem   = [] := rfl
private theorem usMemEpi    : usSymEpi.res.st.mem    = [] := rfl

/-! ### 4. Refinement Helpers, Stack Frame, and Stage-by-Stage Proofs -/

def unpackBodyRanges : List (Nat × Nat) :=
  [(0x1340, 0x1380), (0x1600, 0x1700), (0x2000, 0x3640)]

def unpackSigRanges (sp : Word) : List (Nat × Nat) :=
  (sp.toNat - 64, sp.toNat) :: unpackBodyRanges

private theorem unpackBodyRanges_aligned :
    ∀ rng ∈ unpackBodyRanges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [unpackBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl <;> decide

private theorem memEq_body_to_sig (sp : Word) {s t : MachineState}
    (h : MemEqOutside unpackBodyRanges s t) : MemEqOutside (unpackSigRanges sp) s t := by
  intro a ha; apply h
  intro rng hrng; exact ha rng (List.mem_cons_of_mem _ hrng)

private theorem memEq_stack_to_sig (sp : Word) {s t : MachineState}
    (h : MemEqOutside [(sp.toNat - 64, sp.toNat)] s t) : MemEqOutside (unpackSigRanges sp) s t := by
  intro a ha; apply h
  intro rng hrng
  simp only [List.mem_singleton] at hrng
  subst hrng; exact ha (sp.toNat - 64, sp.toNat) List.mem_cons_self

private theorem memEq_sigBit {s t : MachineState} (hmem : MemEqOutside unpackBodyRanges s t)
    {b : Nat} (hb : b < 8 * S_BYTES) : SigBit t b = SigBit s b := by
  unfold SigBit
  have hw := hmem (sigW (b / 64)) (by
    intro rng hrng
    have hwn : (sigW (b / 64)).toNat = 0x50 + 8 * (b / 64) := by
      unfold sigW; rw [BitVec.toNat_ofNat]; unfold S_BYTES at hb; omega
    rw [hwn]
    simp only [unpackBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    unfold S_BYTES at hb
    rcases hrng with rfl | rfl | rfl <;> omega)
  rw [hw]

private theorem memEq_readBuffer_sig {s t : MachineState} (hmem : MemEqOutside unpackBodyRanges s t) :
    readBuffer t LAYOUT_SIG S_BYTES = readBuffer s LAYOUT_SIG S_BYTES := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hb' : b < 8 * S_BYTES := by unfold S_BYTES at *; omega
  rw [readBuffer_sig_getLsbD t hb', readBuffer_sig_getLsbD s hb', memEq_sigBit hmem hb']

private theorem memEq_roData {s t : MachineState} (hmem : MemEqOutside unpackBodyRanges s t)
    (hro : RoDataAt s) : RoDataAt t := by
  intro off hoff
  have ha := roData_addr_toNat off hoff
  rw [MemEqOutside.getByte hmem unpackBodyRanges_aligned _ (by
    intro rng hrng
    rw [ha]
    simp only [unpackBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    unfold RODATA_LO RODATA_LEN at *
    rcases hrng with rfl | rfl | rfl <;> omega)]
  exact hro off hoff

def unpackRestRanges : List (Nat × Nat) :=
  [(0x1600, 0x1700), (0x2000, 0x3640)]

private theorem memEq_rest_to_body {s t : MachineState}
    (h : MemEqOutside unpackRestRanges s t) : MemEqOutside unpackBodyRanges s t := by
  intro a ha; apply h
  intro rng hrng; exact ha rng (List.mem_cons_of_mem _ hrng)

private theorem memEq_of_limbs {s t : MachineState}
    (h : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) :
    MemEqOutside unpackRestRanges s t := by
  intro a ha; apply h
  exact ha (0x1600, 0x1700) (by simp [unpackRestRanges])

private theorem memEq_of_setWord32_limb {i : Nat} (hi : i < N_LIMBS)
    (s : MachineState) (w : BitVec 32) :
    MemEqOutside unpackBodyRanges s (s.setWord32 (limbA i) w) := by
  intro a ha
  apply getMem_setWord32_ne
  apply limbA_frame (by unfold N_LIMBS SMALL_LIMBS at hi; omega)
  exact ha (0x1600, 0x1700) (by simp [unpackBodyRanges])

private def StackSaved (s0 : MachineState) (sp : Word) (t : MachineState) : Prop :=
  t.getReg .x2 = sp - 64#64 ∧
  t.getMem (sp - 64#64) = s0.getReg .x1 ∧
  t.getMem (sp - 56#64) = s0.getReg .x8 ∧
  t.getMem (sp - 48#64) = s0.getReg .x9 ∧
  t.getMem (sp - 40#64) = s0.getReg .x18 ∧
  t.getMem (sp - 32#64) = s0.getReg .x19 ∧
  t.getMem (sp - 24#64) = s0.getReg .x20 ∧
  t.getMem (sp - 16#64) = s0.getReg .x21

private theorem stackSaved_pres {s0 : MachineState} {sp : Word} (hsp : 0x10000 ≤ sp.toNat)
    {s t : MachineState} (hstk : StackSaved s0 sp s)
    (hreg2 : t.getReg .x2 = s.getReg .x2) (hmem : MemEqOutside unpackBodyRanges s t) :
    StackSaved s0 sp t := by
  obtain ⟨r2, m0, m8, m16, m24, m32, m40, m48⟩ := hstk
  have hsub : ∀ k ≤ 48, ∀ rng ∈ unpackBodyRanges,
      (sp - BitVec.ofNat 64 (64 - k)).toNat < rng.1 ∨ rng.2 ≤ (sp - BitVec.ofNat 64 (64 - k)).toNat := by
    intro k hk rng hrng
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp only [unpackBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> omega
  refine ⟨by rw [hreg2, r2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hmem _ (hsub 0 (by decide))).trans m0
  · exact (hmem _ (hsub 8 (by decide))).trans m8
  · exact (hmem _ (hsub 16 (by decide))).trans m16
  · exact (hmem _ (hsub 24 (by decide))).trans m24
  · exact (hmem _ (hsub 32 (by decide))).trans m32
  · exact (hmem _ (hsub 40 (by decide))).trans m40
  · exact (hmem _ (hsub 48 (by decide))).trans m48

private theorem ctrsAt_of_limbs {s t : MachineState} {ctrs : Fin D_LAYERS → Nat}
    (hc : CtrsAt s ctrs) (h : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) :
    CtrsAt t ctrs := fun l => by
  rw [h _ (by
    rw [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := l.isLt; unfold D_LAYERS at this; omega)]
  exact hc l

private theorem narrAddr_toNat {idx : Nat} (hidx : idx ≤ 178) :
    (narrAddr idx).toNat = 0x2000 + 32 * idx := by
  unfold narrAddr; rw [BitVec.toNat_ofNat]; omega

private theorem narrAddr_off_toNat {idx off : Nat} (hidx : idx ≤ 177) (hoff : off ≤ 24) :
    (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
  rw [BitVec.toNat_add, narrAddr_toNat (by omega), BitVec.toNat_ofNat]; omega

private theorem narrAddr_valid {idx off : Nat} (hidx : idx ≤ 177) (hoff : off ≤ 24) (hal : off % 8 = 0) :
    accessValid (narrAddr idx + BitVec.ofNat 64 off) 8 = true :=
  accessValid_of_nat _ 8 (by rw [narrAddr_off_toNat hidx hoff]; unfold MEMORY_BYTES; omega)
    (by rw [narrAddr_off_toNat hidx hoff]; omega)

private theorem bv_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

private theorem bv32_zeroExtend_toNat (w : BitVec 32) : (w.zeroExtend 64).toNat = w.toNat := by
  change (BitVec.setWidth 64 w).toNat = w.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans w.isLt (by decide))]

private theorem bv32_zeroExtend_eq_zero_iff (w : BitVec 32) :
    ((w.zeroExtend 64) == 0#64) = decide (w.toNat = 0) := by
  by_cases hz : w.toNat = 0
  · have hw0 : w.zeroExtend 64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [bv32_zeroExtend_toNat, hz]; rfl)
    simp [hw0, hz]
  · have hwne : w.zeroExtend 64 ≠ 0#64 := fun h => hz (by
      have h1 := congrArg BitVec.toNat h
      rw [bv32_zeroExtend_toNat] at h1; exact h1)
    cases hb : ((w.zeroExtend 64) == 0#64)
    · simp [hz]
    · exfalso; exact hwne (beq_iff_eq.mp hb)

private theorem ofLimbs_eq_zero_iff : ∀ {ls : List Nat}, FracCodec.LimbsOK ls →
    (FracCodec.ofLimbs ls = 0 ↔ ∀ i < ls.length, ls.getD i 0 = 0)
  | [], _ => by simp
  | l :: ls, hok => by
    have hl : l < 2 ^ 32 := hok l (by simp)
    have hok' : FracCodec.LimbsOK ls := fun x hx => hok x (by simp [hx])
    rw [FracCodec.ofLimbs_cons]
    constructor
    · intro h i hi
      have hl0 : l = 0 := by omega
      have hrs0 : FracCodec.ofLimbs ls = 0 := by omega
      cases i with
      | zero => simpa using hl0
      | succ i =>
        simp only [List.length_cons] at hi
        simpa [List.getD_eq_getElem?_getD] using (ofLimbs_eq_zero_iff hok').mp hrs0 i (by omega)
    · intro h
      have hl0 : l = 0 := by simpa using h 0 (by simp)
      have hrs0 : FracCodec.ofLimbs ls = 0 := (ofLimbs_eq_zero_iff hok').mpr (fun i hi => by
        simpa [List.getD_eq_getElem?_getD] using h (i + 1) (by simp; omega))
      omega

private theorem bv_toNat_lt_of_getLsbD_false (w : Word) {n : Nat} (hn : n < 64)
    (h : ∀ j < 64, n ≤ j → w.getLsbD j = false) : w.toNat < 2 ^ n := by
  have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hmod : w.toNat % 2 ^ n < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ hpow) (Nat.pow_le_pow_right (by decide) (by omega))
  have heq : w = BitVec.ofNat 64 (w.toNat % 2 ^ n) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit_mod_two_pow]
    by_cases hjn : j < n
    · simp [hjn, BitVec.testBit_toNat]
    · simp [hjn, h j hj (by omega)]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod]
  exact Nat.mod_lt _ hpow

private theorem testBit_eq_decide (x j : Nat) :
    x.testBit j = decide ((x / 2 ^ j) % 2 = 1) := by
  rw [← Nat.testBit_zero (x / 2 ^ j)]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

private theorem testBit_add_mul_pow64 (a b j : Nat) (ha : a < 2 ^ 64) :
    (a + b * 2 ^ 64).testBit j = if j < 64 then a.testBit j else b.testBit (j - 64) := by
  by_cases hj : j < 64
  · rw [if_pos hj, testBit_eq_decide, testBit_eq_decide]
    have h64 : (2 : Nat) ^ 64 = (2 ^ (63 - j) * 2) * 2 ^ j := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have h64b : a + b * 2 ^ 64 = a + (b * 2 ^ (63 - j) * 2) * 2 ^ j := by rw [h64]; ring
    rw [h64b, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.add_mul_mod_self_right]
  · rw [if_neg hj, testBit_eq_decide, testBit_eq_decide]
    have hp : (2 : Nat) ^ j = 2 ^ 64 * 2 ^ (j - 64) := by rw [← pow_add]; congr 1; omega
    rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem extractLsb'_split_64 {sig : Bytes S_BYTES} {pos k : Nat}
    (hk64 : 64 < k) (hk128 : k < 128) (_hbd : pos + k ≤ 8 * S_BYTES)
    {lo0 lo1 : Word}
    (h0 : ∀ j < 64, lo0.getLsbD j = sig.getLsbD (pos + j))
    (h1 : ∀ j < 64, lo1.getLsbD j = (decide (j < k - 64) && sig.getLsbD (pos + 64 + j))) :
    lo1.toNat < 2 ^ (k - 64) ∧
    BitVec.ofNat k (lo0.toNat + lo1.toNat * 2 ^ 64) = sig.extractLsb' pos k := by
  have hlt : lo1.toNat < 2 ^ (k - 64) := bv_toNat_lt_of_getLsbD_false lo1 (by omega)
    (fun j hj hge => by rw [h1 j hj]; simp [show ¬ j < k - 64 by omega])
  refine ⟨hlt, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, BitVec.getLsbD_extractLsb',
    decide_eq_true hj, Bool.true_and, testBit_add_mul_pow64 _ _ _ lo0.isLt]
  by_cases hj64 : j < 64
  · rw [if_pos hj64, BitVec.testBit_toNat, h0 j hj64]
  · rw [if_neg hj64, BitVec.testBit_toNat, h1 (j - 64) (by omega)]
    simp [show j - 64 < k - 64 by omega, show pos + 64 + (j - 64) = pos + j by omega]

private theorem getReg_setWord32 (s : MachineState) (a : Word) (w : BitVec 32) (r : Reg) :
    (s.setWord32 a w).getReg r = s.getReg r := rfl

private theorem sp_add_off (sp v : Word) (k : Nat) (hv : v.toNat = 2 ^ 64 - k)
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64) :
    sp + v = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]
  have := sp.isLt; omega

private theorem us_prologue {image : Image} {base : Word} (hcode : CodeAt image base unpackSigCode)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_lo : 0x10000 ≤ (s.getReg .x2).toNat) (hsp_hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0) :
    ∃ t : MachineState, Steps image s 11 11 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 11) ∧
      t.getReg .x8 = 0#64 ∧
      t.getReg .x9 = 0#64 ∧
      t.getReg .x18 = BitVec.ofNat 64 36 ∧
      StackSaved s (s.getReg .x2) t ∧
      RegsPreserved (.x2 :: usBodyClob) s t ∧
      MemEqOutside [( (s.getReg .x2).toNat - 64, (s.getReg .x2).toNat )] s t := by
  obtain ⟨sp, hsp⟩ : ∃ sp, s.getReg .x2 = sp := ⟨_, rfl⟩
  rw [hsp] at hsp_lo hsp_hi hsp8 ⊢
  have hsub : CodeAt image base usBlkPro := by
    change CodeAt image base ((unpackSigWords.drop 0).take 11)
    simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using us_sub hcode 0 11 (by decide)
  have h16 : sp + 0xfffffffffffffff0#64 = sp - 16#64 := sp_add_off sp _ 16 rfl (by decide) (by decide)
  have h24 : sp + 0xffffffffffffffe8#64 = sp - 24#64 := sp_add_off sp _ 24 rfl (by decide) (by decide)
  have h32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := sp_add_off sp _ 32 rfl (by decide) (by decide)
  have h40 : sp + 0xffffffffffffffd8#64 = sp - 40#64 := sp_add_off sp _ 40 rfl (by decide) (by decide)
  have h48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := sp_add_off sp _ 48 rfl (by decide) (by decide)
  have h56 : sp + 0xffffffffffffffc8#64 = sp - 56#64 := sp_add_off sp _ 56 rfl (by decide) (by decide)
  have h64 : sp + 0xffffffffffffffc0#64 = sp - 64#64 := sp_add_off sp _ 64 rfl (by decide) (by decide)
  have hvalSub : ∀ k, 16 ≤ k → k ≤ 64 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk16 hk64 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hobl : usSymPro.res.obligs s := by
    simp only [Result.obligs, usSymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp,
      h16, h24, h32, h40, h48, h56, h64]
    repeat' apply And.intro
    all_goals (apply hvalSub <;> decide)
  have hst : Steps image s 11 11 _ := Steps.of_eq (symRun_reloc usSymPro usIndepPro hsub s hpc hobl) rfl rfl
  set t := usSymPro.res.st.toState s (usSymPro.res.pc.eval s + (base - 0x1000#64)) with ht
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
  have hneSub : ∀ a b : Nat, 16 ≤ a → a ≤ 64 → 16 ≤ b → b ≤ 64 → a ≠ b →
      sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := fun a b ha1 ha2 hb1 hb2 hab =>
    hne _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  have hmem : MemEqOutside [(sp.toNat - 64, sp.toNat)] s t := SymState.memEqOutside s _ (by
    intro kv hkv addr had
    have hdisj := had (sp.toNat - 64, sp.toNat) List.mem_cons_self
    simp only [usSymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hsp, h16, h24, h32, h40, h48, h56, h64];
       exact hne _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)))
  refine ⟨t, hst, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved usPresPro s _, hmem⟩
  · simp only [ht, SymState.toState_pc, usSymPro.res, E.eval]
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 11))
  · simp only [ht, SymState.toState_getReg, usSymPro.res, RegFile.get, E.eval]
  · simp only [ht, SymState.toState_getReg, usSymPro.res, RegFile.get, E.eval]
  · simp only [ht, SymState.toState_getReg, usSymPro.res, RegFile.get, E.eval]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ht, SymState.toState_getReg, usSymPro.res, RegFile.get, E.eval, BinOp.eval, hsp, h64]
    · simp only [ht, SymState.toState_getMem, usSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, usSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, usSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, usSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, usSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, usSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, usSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      rw [ite_true]

private theorem us_epilogue {image : Image} {base : Word} (hcode : CodeAt image base unpackSigCode)
    (s0 t : MachineState) (htpc : t.pc = base + BitVec.ofNat 64 (4 * 171))
    (hsp_lo : 0x10000 ≤ (s0.getReg .x2).toNat) (hsp_hi : (s0.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s0.getReg .x2).toNat % 8 = 0)
    (hstk : StackSaved s0 (s0.getReg .x2) t)
    (hregs : RegsPreserved (.x2 :: usBodyClob) s0 t) :
    ∃ u : MachineState, Steps image t 9 9 u ∧
      u.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      u.getReg .x10 = t.getReg .x10 ∧
      RegsPreserved unpackSigClob s0 u ∧
      (∀ a, u.getMem a = t.getMem a) := by
  obtain ⟨sp, hsp⟩ : ∃ sp, s0.getReg .x2 = sp := ⟨_, rfl⟩
  rw [hsp] at hsp_lo hsp_hi hsp8 hstk
  obtain ⟨hr2, hm0, hm8, hm16, hm24, hm32, hm40, hm48⟩ := hstk
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 171)) usBlkEpi := us_sub hcode 171 8 (by decide)
  have hadd : ∀ k ≤ 48, (sp - 64#64) + BitVec.ofNat 64 k = sp - BitVec.ofNat 64 (64 - k) := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := sp.isLt; omega
  have ha0  : (sp - 64#64) + 0#64  = sp - 64#64 := BitVec.add_zero _
  have ha8  : (sp - 64#64) + 8#64  = sp - 56#64 := by simpa using hadd 8  (by decide)
  have ha16 : (sp - 64#64) + 16#64 = sp - 48#64 := by simpa using hadd 16 (by decide)
  have ha24 : (sp - 64#64) + 24#64 = sp - 40#64 := by simpa using hadd 24 (by decide)
  have ha32 : (sp - 64#64) + 32#64 = sp - 32#64 := by simpa using hadd 32 (by decide)
  have ha40 : (sp - 64#64) + 40#64 = sp - 24#64 := by simpa using hadd 40 (by decide)
  have ha48 : (sp - 64#64) + 48#64 = sp - 16#64 := by simpa using hadd 48 (by decide)
  have hvalSub : ∀ k, 16 ≤ k → k ≤ 64 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk16 hk64 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hobl : usSymEpi.res.obligs t := by
    simp only [Result.obligs, usSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hr2, ha0, ha8, ha16, ha24, ha32, ha40, ha48]
    repeat' apply And.intro
    all_goals (apply hvalSub <;> decide)
  have hst : Steps image t 8 8 _ := Steps.of_eq (symRun_reloc usSymEpi usIndepEpi hsub t htpc hobl) rfl rfl
  set v := usSymEpi.res.st.toState t (usSymEpi.res.pc.eval t + (base + BitVec.ofNat 64 (4 * 171) - 0x1000#64)) with hv
  have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 179) := by
    simp only [hv, SymState.toState_pc, usSymEpi.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 171)) (BitVec.ofNat 64 (4 * 8))
  have hret := Steps.of_ret hcode 179 rfl v hvpc
  have hregsEpi : RegsPreserved (.x2 :: usBodyClob) t v := SymState.regsPreserved usPresEpi t _
  have hv_x1 : v.getReg .x1 = s0.getReg .x1 := by
    simp only [hv, SymState.toState_getReg, usSymEpi.res, RegFile.get, E.eval, hr2, hm0]
  have hv_x2 : v.getReg .x2 = sp := by
    simp only [hv, SymState.toState_getReg, usSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2]
    exact BitVec.sub_add_cancel sp 64#64
  have hv_x8 : v.getReg .x8 = s0.getReg .x8 := by
    simp only [hv, SymState.toState_getReg, usSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha8, hm8]
  have hv_x9 : v.getReg .x9 = s0.getReg .x9 := by
    simp only [hv, SymState.toState_getReg, usSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha16, hm16]
  have hv_x10 : v.getReg .x10 = t.getReg .x10 := by
    simp only [hv, SymState.toState_getReg, usSymEpi.res, RegFile.get, E.eval]
  have hv_x18 : v.getReg .x18 = s0.getReg .x18 := by
    simp only [hv, SymState.toState_getReg, usSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha24, hm24]
  have hv_x19 : v.getReg .x19 = s0.getReg .x19 := by
    simp only [hv, SymState.toState_getReg, usSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha32, hm32]
  have hv_x20 : v.getReg .x20 = s0.getReg .x20 := by
    simp only [hv, SymState.toState_getReg, usSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha40, hm40]
  have hv_x21 : v.getReg .x21 = s0.getReg .x21 := by
    simp only [hv, SymState.toState_getReg, usSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha48, hm48]
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · rw [hv_x1]; rfl
  · rw [MachineState.getReg_setPC, hv_x10]
  · intro r hr; rw [MachineState.getReg_setPC]
    by_cases hr1 : r = .x1; · subst hr1; exact hv_x1
    by_cases hr2' : r = .x2; · subst hr2'; exact hv_x2.trans hsp.symm
    by_cases hr8 : r = .x8; · subst hr8; exact hv_x8
    by_cases hr9 : r = .x9; · subst hr9; exact hv_x9
    by_cases hr18 : r = .x18; · subst hr18; exact hv_x18
    by_cases hr19 : r = .x19; · subst hr19; exact hv_x19
    by_cases hr20 : r = .x20; · subst hr20; exact hv_x20
    by_cases hr21 : r = .x21; · subst hr21; exact hv_x21
    have hnot : r ∉ (.x2 :: usBodyClob) := by
      intro hbad
      simp only [usBodyClob, unpackSigClob, List.mem_cons, List.not_mem_nil, or_false] at hr hbad
      simp_all
    exact (hregsEpi r hnot).trans (hregs r hnot)
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil usMemEpi t _ a

private theorem bv_and_not_one_eq_of_even (w : Word) (heven : w.toNat % 2 = 0) :
    w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and]
  cases j with
  | zero =>
    have h0 : w.getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem (i := 0) hj, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, heven]
      rfl
    rw [h0]; rfl
  | succ j =>
    have h1 : (1#64 : Word).getLsbD (j + 1) = false := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
      rfl
    simp [h1]

private theorem us_call_getBits {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (idx : Nat) (_hidx : idx + 1 ≤ 180) (w : BitVec 32) (off : BitVec 21)
    (hw : unpackSigCode[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : BitVec.ofNat 64 (4 * idx) + signExtend21 off = 0xffffffffffffffbc#64)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (pos n : Nat) (hpos : pos < 2 ^ 20) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState, ∃ k, k ≤ 18 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      (∀ j < 64, (t.getReg .x12).getLsbD j = (decide (j < n) && SigBit s (pos + j))) ∧
      RegsPreserved (.x1 :: getBitsClob) s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hj := Steps.of_jal_ra hf
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hs1
  have hs1pc : s1.pc = base - 0x44#64 := by
    simp only [hs1, hpc]
    change (base + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = base - 0x44#64
    rw [BitVec.add_assoc, htgt, show (0xffffffffffffffbc#64 : Word) = -0x44#64 from rfl,
      ← BitVec.sub_eq_add_neg]
  have hs1_ra : s1.getReg .x1 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hpc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * idx) + 4#64 = BitVec.ofNat 64 (4 * (idx + 1)) from by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    decide
  have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 pos := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x10 _ (by decide), ha0]
  have hs1_a1 : s1.getReg .x11 = BitVec.ofNat 64 n := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x11 _ (by decide), ha1]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
  obtain ⟨t, k, hk, hsub, htpc, hbits, hregs, hmem⟩ :=
    getBits_spec hgb s1 hs1pc pos n hpos hn1 hn hs1_a0 hs1_a1
  have hret_pc : s1.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1_ra]
    apply bv_and_not_one_eq_of_even
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hcode.2.1; omega
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) := htpc.trans hret_pc
  refine ⟨t, k + 1, by omega, Steps.of_eq (hj.trans hsub) (by omega) (by omega), htpc',
    fun j hj => by rw [hbits j hj]; simp only [SigBit, hs1_mem],
    fun r hr => ?_, fun a => (hmem a).trans (hs1_mem a)⟩
  have hr1 : r ≠ .x1 := fun h => hr (by simp [h])
  have hr_gb : r ∉ getBitsClob := fun h => hr (by simp [h])
  rw [hregs r hr_gb]
  rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r _ hr1.symm]

private theorem us_call_divModLimbs {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (idx : Nat) (_hidx : idx + 1 ≤ 180) (w : BitVec 32) (off : BitVec 21)
    (hw : unpackSigCode[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : BitVec.ofNat 64 (4 * idx) + signExtend21 off = 0xffffffffffffff80#64)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ t : MachineState, Steps image s 304 526 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      LimbsAt t (FracCodec.divModLimbs32 D ls).1 ∧
      t.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved (.x1 :: divModLimbsClob) s t ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hj := Steps.of_jal_ra hf
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hs1
  have hs1pc : s1.pc = base - 0x80#64 := by
    simp only [hs1, hpc]
    change (base + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = base - 0x80#64
    rw [BitVec.add_assoc, htgt, show (0xffffffffffffff80#64 : Word) = -0x80#64 from rfl,
      ← BitVec.sub_eq_add_neg]
  have hs1_ra : s1.getReg .x1 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hpc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * idx) + 4#64 = BitVec.ofNat 64 (4 * (idx + 1)) from by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    decide
  have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 D := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x10 _ (by decide), ha0]
  have hs1_limbs : LimbsAt s1 ls := fun i hi => by
    have := hlimbs i hi; simpa [hs1, MachineState.getWord32] using this
  obtain ⟨t, hsub, htpc, htlimbs, hta0, hregs, hmem⟩ :=
    divModLimbs_spec hdm s1 hs1pc D hD0 hD ls hlen hok hs1_limbs hs1_a0
  have hret_pc : s1.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1_ra]
    apply bv_and_not_one_eq_of_even
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hcode.2.1; omega
  refine ⟨t, Steps.of_eq (hj.trans hsub) (by omega) (by omega), htpc.trans hret_pc,
    htlimbs, hta0, fun r hr => ?_, fun wa hwa => hmem wa hwa⟩
  have hr1 : r ≠ .x1 := fun h => hr (by simp [h])
  have hr_dm : r ∉ divModLimbsClob := fun h => hr (by simp [h])
  rw [hregs r hr_dm]
  rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r _ hr1.symm]

private theorem gb_sub_body : ∀ r ∈ (.x1 :: getBitsClob), r ∈ usBodyClob := by
  intro r hr
  simp only [getBitsClob, usBodyClob, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem dm_sub_body : ∀ r ∈ (.x1 :: divModLimbsClob), r ∈ usBodyClob := by
  intro r hr
  simp only [divModLimbsClob, usBodyClob, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem memEq_narr_to_rest {s t : MachineState}
    (h : MemEqOutside [(0x2000, 0x3640)] s t) : MemEqOutside unpackRestRanges s t := by
  intro a ha; apply h; intro rng hrng
  simp only [List.mem_singleton] at hrng; subst hrng
  exact ha (0x2000, 0x3640) (by simp [unpackRestRanges])

private theorem memEq_narr_to_body {s t : MachineState}
    (h : MemEqOutside [(0x2000, 0x3640)] s t) : MemEqOutside unpackBodyRanges s t :=
  memEq_rest_to_body (memEq_narr_to_rest h)

private theorem limbsAt_of_narr_memEq {s t : MachineState} {ls : List Nat}
    (h : MemEqOutside [(0x2000, 0x3640)] s t) (hl : LimbsAt s ls) : LimbsAt t ls := fun i hi => by
  have hi' : i < 37 := by unfold N_LIMBS SMALL_LIMBS at hi; exact hi
  have := hl i hi; unfold MachineState.getWord32
  rw [h _ (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng
    rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
  exact this

private theorem ctrsAt_of_narr_memEq {s t : MachineState} {ctrs : Fin D_LAYERS → Nat}
    (h : MemEqOutside [(0x2000, 0x3640)] s t) (hc : CtrsAt s ctrs) : CtrsAt t ctrs := fun l => by
  rw [h _ (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng
    rw [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := l.isLt; unfold D_LAYERS at this; omega)]
  exact hc l

/-! ### Stage 1 (`us_rlimbs` + top limb): `SIG[0..1161)` → `LIMBS` -/

private theorem testBit_truncate32_of_getBits (s : MachineState) {v : Word} {pos n : Nat}
    (hn : n ≤ 32)
    (hbits : ∀ j < 64, v.getLsbD j = (decide (j < n) && SigBit s (pos + j))) (j : Nat) :
    (v.truncate 32).toNat.testBit j = (decide (j < n) && SigBit s (pos + j)) := by
  apply testBit_word32_sig s hn
  intro k hk
  by_cases hk32 : k < 32
  · have hb := hbits k hk
    simpa [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, hk32] using hb
  · have hkn : ¬ k < n := by omega
    simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk32, hkn]

private theorem us_rlimbs_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 : MachineState) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 36) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x8 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 (32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 36 →
      MemEqOutside unpackBodyRanges s0 s →
      (∀ k < i, ∀ j, (s.getWord32 (limbA k)).toNat.testBit j = (decide (j < 32) && SigBit s0 (32 * k + j))) →
      ∃ t : MachineState, ∃ steps, steps ≤ 28 * (rem + 1) ∧ Steps image s steps steps t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x9 = BitVec.ofNat 64 (32 * 36) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside unpackBodyRanges s t ∧
        (∀ k < 36, ∀ j, (t.getWord32 (limbA k)).toNat.testBit j = (decide (j < 32) && SigBit s0 (32 * k + j))) := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum s hpc hx8 hx9 hx18 hmem0 hprev
    have hi : i = 35 := by omega
    subst hi
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) usBlkRL0 := us_sub hcode 11 2 (by decide)
    have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRL0 usIndepRL0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymRL0.res.st.toState s (usSymRL0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [hs1, SymState.toState_pc, usSymRL0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) (BitVec.ofNat 64 (4 * 2))
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresRL0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemRL0 s _
    obtain ⟨t1, k1, hk1, hst1, ht1pc, ht1bits, hregs1, hmem1⟩ := us_call_getBits hcode hgb 13 (by decide)
      0xf89ff0ef#32 (BitVec.ofNat 21 0x1fff88) rfl decode_jal_13 (by decide) s1 hs1pc (32 * 35) 32
      (by decide) (by decide) (by decide)
      (by simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx9])
      (by simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval])
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 35 := by
      rw [hregs1 .x8 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 (32 * 35) := by
      rw [hregs1 .x9 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 36 := by
      rw [hregs1 .x18 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) usBlkRL1 := us_sub hcode 14 4 (by decide)
    have hst2 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc usSymRL1 usIndepRL1 hsub1 t1 ht1pc trivial) rfl rfl
    set s2 := usSymRL1.res.st.toState t1 (usSymRL1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hs2, SymState.toState_pc, usSymRL1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) (BitVec.ofNat 64 (4 * 4))
    have hregs2 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresRL1 t1 _
    have hmem2 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemRL1 t1 _
    have hs2_5 : s2.getReg .x5 = limbA 35 := by
      simp only [hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, BinOp.eval, ht1_8]
      have h2 : (2#64 : Word).toNat % 64 = 2 := rfl
      rw [h2, bv_ofNat_shl, show (0x1600#64 : Word) = BitVec.ofNat 64 0x1600 from rfl, bv_ofNat_add]
      unfold limbA; congr 1
    have hs2_12 : s2.getReg .x12 = t1.getReg .x12 := by
      simp only [hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval]
    have hsw_f : fetch image s2 = some (.base (.SW .x5 .x12 0#12)) := by
      rw [CodeAt.fetch_at hcode 18 0x00c2a023#32 rfl s2 hs2pc, decode_sw_a2_t0]
    have hsw_v : accessValid (s2.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact limbA_valid (by decide)
    have hst3 := Steps.of_sw hsw_f hsw_v
    set s3 := (s2.setWord32 (s2.getReg .x5 + signExtend12 0#12) ((s2.getReg .x12).truncate 32)).setPC (s2.pc + 4#64) with hs3
    have hs3_addr : s2.getReg .x5 + signExtend12 0#12 = limbA 35 := by
      rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [hs3, hs2pc, BitVec.add_assoc]; rfl
    have hregs3 : RegsPreserved usBodyClob s2 s3 := fun r hr => by simp only [hs3, MachineState.getReg_setPC]; rfl
    have hmem3 : MemEqOutside unpackBodyRanges s2 s3 := by
      intro a ha; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
      exact memEq_of_setWord32_limb (by unfold N_LIMBS SMALL_LIMBS; decide) s2 _ a ha
    have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) usBlkRL2 := us_sub hcode 19 3 (by decide)
    have hst4 : Steps image s3 3 3 _ := Steps.of_eq (symRun_reloc usSymRL2 usIndepRL2 hsub2 s3 hs3pc trivial) rfl rfl
    set s4 := usSymRL2.res.st.toState s3 (usSymRL2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64)) with hs4
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 35 := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_8]
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (32 * 35) := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_18]
    have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 22) := by
      simp only [hs4, SymState.toState_pc, usSymRL2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8, hs3_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (35 + 1 < 36) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) (BitVec.ofNat 64 (4 * 3))
    have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (32 * 36) := by
      simp only [hs4, SymState.toState_getReg, usSymRL2.res, RegFile.get, E.eval, BinOp.eval, hs3_9, bv_ofNat_add]
    have hregs4 : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresRL2 s3 _
    have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemRL2 s3 _
    have hregsAll : RegsPreserved usBodyClob s s4 :=
      (((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregs3 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (fun _ h => h)
    have hmemAll : MemEqOutside unpackBodyRanges s s4 := fun a ha => by
      rw [hmem4 a, hmem3 a ha, hmem2 a, hmem1 a, hmem01 a]
    refine ⟨s4, 2 + k1 + 4 + 1 + 3, by omega,
      Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) (by omega) (by omega),
      hs4pc, hs4_9, hregsAll, hmemAll, fun k hk j => ?_⟩
    have hm4321 : s4.getWord32 (limbA k) = s3.getWord32 (limbA k) := by
      unfold MachineState.getWord32; simp only [hmem4]
    have hm21 : s2.getWord32 (limbA k) = s.getWord32 (limbA k) := by
      unfold MachineState.getWord32; simp only [hmem2, hmem1, hmem01]
    have hm3 : s3.getWord32 (limbA k) =
        (s2.setWord32 (limbA 35) ((s2.getReg .x12).truncate 32)).getWord32 (limbA k) := by
      unfold MachineState.getWord32; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
    rw [hm4321, hm3]
    by_cases hk35 : k = 35
    · subst hk35; rw [getWord32_setWord32_eq, hs2_12]
      apply testBit_truncate32_of_getBits s0 (by decide)
      intro m hm; rw [ht1bits m hm]
      have hmem01' : MemEqOutside unpackBodyRanges s0 s1 := hmem0.trans (fun _ _ => hmem01 _)
      rw [memEq_sigBit hmem01' (by unfold S_BYTES; omega)]
    · rw [getWord32_setWord32_ne s2 _ _ _ (limbA_align (i := 35) (by decide)) (limbA_align (i := k) (by omega))
        (limbA_ne (i := k) (j := 35) (by omega) (by decide) hk35)]
      rw [hm21]
      exact hprev k (by omega) j
  | succ rem ih =>
    intro i hsum s hpc hx8 hx9 hx18 hmem0 hprev
    have hi36 : i < 36 := by omega
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) usBlkRL0 := us_sub hcode 11 2 (by decide)
    have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRL0 usIndepRL0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymRL0.res.st.toState s (usSymRL0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [hs1, SymState.toState_pc, usSymRL0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) (BitVec.ofNat 64 (4 * 2))
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresRL0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemRL0 s _
    obtain ⟨t1, k1, hk1, hst1, ht1pc, ht1bits, hregs1, hmem1⟩ := us_call_getBits hcode hgb 13 (by decide)
      0xf89ff0ef#32 (BitVec.ofNat 21 0x1fff88) rfl decode_jal_13 (by decide) s1 hs1pc (32 * i) 32
      (by omega) (by decide) (by decide)
      (by simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx9])
      (by simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval])
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 i := by
      rw [hregs1 .x8 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 (32 * i) := by
      rw [hregs1 .x9 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 36 := by
      rw [hregs1 .x18 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) usBlkRL1 := us_sub hcode 14 4 (by decide)
    have hst2 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc usSymRL1 usIndepRL1 hsub1 t1 ht1pc trivial) rfl rfl
    set s2 := usSymRL1.res.st.toState t1 (usSymRL1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hs2, SymState.toState_pc, usSymRL1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) (BitVec.ofNat 64 (4 * 4))
    have hregs2 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresRL1 t1 _
    have hmem2 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemRL1 t1 _
    have hs2_5 : s2.getReg .x5 = limbA i := by
      simp only [hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, BinOp.eval, ht1_8]
      have h2 : (2#64 : Word).toNat % 64 = 2 := rfl
      rw [h2, bv_ofNat_shl, show (0x1600#64 : Word) = BitVec.ofNat 64 0x1600 from rfl, bv_ofNat_add]
      unfold limbA; congr 1; omega
    have hs2_12 : s2.getReg .x12 = t1.getReg .x12 := by
      simp only [hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval]
    have hsw_f : fetch image s2 = some (.base (.SW .x5 .x12 0#12)) := by
      rw [CodeAt.fetch_at hcode 18 0x00c2a023#32 rfl s2 hs2pc, decode_sw_a2_t0]
    have hsw_v : accessValid (s2.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact limbA_valid (by omega)
    have hst3 := Steps.of_sw hsw_f hsw_v
    set s3 := (s2.setWord32 (s2.getReg .x5 + signExtend12 0#12) ((s2.getReg .x12).truncate 32)).setPC (s2.pc + 4#64) with hs3
    have hs3_addr : s2.getReg .x5 + signExtend12 0#12 = limbA i := by
      rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [hs3, hs2pc, BitVec.add_assoc]; rfl
    have hregs3 : RegsPreserved usBodyClob s2 s3 := fun r hr => by simp only [hs3, MachineState.getReg_setPC]; rfl
    have hmem3 : MemEqOutside unpackBodyRanges s2 s3 := by
      intro a ha; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
      exact memEq_of_setWord32_limb (by unfold N_LIMBS SMALL_LIMBS; omega) s2 _ a ha
    have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) usBlkRL2 := us_sub hcode 19 3 (by decide)
    have hst4 : Steps image s3 3 3 _ := Steps.of_eq (symRun_reloc usSymRL2 usIndepRL2 hsub2 s3 hs3pc trivial) rfl rfl
    set s4 := usSymRL2.res.st.toState s3 (usSymRL2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64)) with hs4
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 i := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_8]
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (32 * i) := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_18]
    have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [hs4, SymState.toState_pc, usSymRL2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8, hs3_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show i + 1 < 36 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0xffffffffffffffe0#64
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (i + 1) := by
      simp only [hs4, SymState.toState_getReg, usSymRL2.res, RegFile.get, E.eval, BinOp.eval, hs3_8, bv_ofNat_add]
    have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (32 * (i + 1)) := by
      simp only [hs4, SymState.toState_getReg, usSymRL2.res, RegFile.get, E.eval, BinOp.eval, hs3_9, bv_ofNat_add]
      congr 1
    have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs4, SymState.toState_getReg, usSymRL2.res, RegFile.get, E.eval, hs3_18]
    have hregs4 : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresRL2 s3 _
    have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemRL2 s3 _
    have hregsHead : RegsPreserved usBodyClob s s4 :=
      (((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregs3 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (fun _ h => h)
    have hmemHead : MemEqOutside unpackBodyRanges s s4 := fun a ha => by
      rw [hmem4 a, hmem3 a ha, hmem2 a, hmem1 a, hmem01 a]
    have hs4_prev : ∀ k < i + 1, ∀ j, (s4.getWord32 (limbA k)).toNat.testBit j =
        (decide (j < 32) && SigBit s0 (32 * k + j)) := by
      intro k hk j
      have hm43 : s4.getWord32 (limbA k) = s3.getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hmem4]
      have hm21 : s2.getWord32 (limbA k) = s.getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hmem2, hmem1, hmem01]
      have hm3 : s3.getWord32 (limbA k) =
          (s2.setWord32 (limbA i) ((s2.getReg .x12).truncate 32)).getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
      rw [hm43, hm3]
      by_cases hki : k = i
      · subst hki; rw [getWord32_setWord32_eq, hs2_12]
        apply testBit_truncate32_of_getBits s0 (by decide)
        intro m hm; rw [ht1bits m hm]
        have hmem01' : MemEqOutside unpackBodyRanges s0 s1 := hmem0.trans (fun _ _ => hmem01 _)
        rw [memEq_sigBit hmem01' (by unfold S_BYTES; omega)]
      · rw [getWord32_setWord32_ne s2 _ _ _ (limbA_align (i := i) (by omega)) (limbA_align (i := k) (by omega))
          (limbA_ne (i := k) (j := i) (by omega) (by omega) hki)]
        rw [hm21]; exact hprev k (by omega) j
    obtain ⟨t, ktail, hktail, hstTail, htpc, ht9, hregsTail, hmemTail, hfin⟩ :=
      ih (i + 1) (by omega) s4 hs4pc hs4_8 hs4_9 hs4_18 (hmem0.trans hmemHead) hs4_prev
    exact ⟨t, (2 + k1 + 4 + 1 + 3) + ktail, by omega,
      Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hstTail) (by omega) (by omega),
      htpc, ht9, hregsHead.trans hregsTail (fun _ h => h) (fun _ h => h), hmemHead.trans hmemTail, hfin⟩

private theorem us_stage1 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 11))
    (hx8 : s.getReg .x8 = 0#64) (hx9 : s.getReg .x9 = 0#64) (hx18 : s.getReg .x18 = BitVec.ofNat 64 36)
    (hmem0 : MemEqOutside unpackBodyRanges s0 s) :
    ∃ t : MachineState, ∃ steps, steps ≤ 1034 ∧ Steps image s steps steps t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
      t.getReg .x8 = 0#64 ∧
      t.getReg .x9 = BitVec.ofNat 64 1161 ∧
      t.getReg .x18 = BitVec.ofNat 64 4 ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside unpackBodyRanges s t ∧
      ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt t ls ∧
        FracCodec.ofLimbs ls = ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' 0 1161).toNat := by
  obtain ⟨u, kloop, hkloop, hloop, hupc, hu9, hregsL, hmemL, hlow⟩ :=
    us_rlimbs_loop hcode hgb s0 35 0 (by decide) s hpc hx8 hx9 hx18 hmem0 (fun _ hk => by omega)
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) usBlkTop0 := us_sub hcode 22 2 (by decide)
  have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymTop0 usIndepTop0 hsub0 u hupc trivial) rfl rfl
  set u1 := usSymTop0.res.st.toState u (usSymTop0.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 24) := by
    simp only [hu1, SymState.toState_pc, usSymTop0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) (BitVec.ofNat 64 (4 * 2))
  have hregs0 : RegsPreserved usBodyClob u u1 := SymState.regsPreserved usPresTop0 u _
  have hmem01 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil usMemTop0 u _
  obtain ⟨t1, kt1, hkt1, hst1, ht1pc, ht1bits, hregs1, hmem1⟩ := us_call_getBits hcode hgb 24 (by decide)
    0xf5dff0ef#32 (BitVec.ofNat 21 0x1fff5c) rfl decode_jal_24 (by decide) u1 hu1pc 1152 9
    (by decide) (by decide) (by decide)
    (by simp only [hu1, SymState.toState_getReg, usSymTop0.res, RegFile.get, E.eval, hu9])
    (by simp only [hu1, SymState.toState_getReg, usSymTop0.res, RegFile.get, E.eval])
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1152 := by
    rw [hregs1 .x9 (by decide)]; simp only [hu1, SymState.toState_getReg, usSymTop0.res, RegFile.get, E.eval, hu9]
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) usBlkTop1 := us_sub hcode 25 2 (by decide)
  have hst2 : Steps image t1 2 2 _ := Steps.of_eq (symRun_reloc usSymTop1 usIndepTop1 hsub1 t1 ht1pc trivial) rfl rfl
  set s2 := usSymTop1.res.st.toState t1 (usSymTop1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 27) := by
    simp only [hs2, SymState.toState_pc, usSymTop1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) (BitVec.ofNat 64 (4 * 2))
  have hregs2 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresTop1 t1 _
  have hmem2 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemTop1 t1 _
  have hs2_5 : s2.getReg .x5 = limbA 36 := by
    simp only [hs2, SymState.toState_getReg, usSymTop1.res, RegFile.get, E.eval]; rfl
  have hs2_12 : s2.getReg .x12 = t1.getReg .x12 := by
    simp only [hs2, SymState.toState_getReg, usSymTop1.res, RegFile.get, E.eval]
  have hsw_f : fetch image s2 = some (.base (.SW .x5 .x12 0#12)) := by
    rw [CodeAt.fetch_at hcode 27 0x00c2a023#32 rfl s2 hs2pc, decode_sw_a2_t0]
  have hsw_v : accessValid (s2.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact limbA_valid (by decide)
  have hst3 := Steps.of_sw hsw_f hsw_v
  set s3 := (s2.setWord32 (s2.getReg .x5 + signExtend12 0#12) ((s2.getReg .x12).truncate 32)).setPC (s2.pc + 4#64) with hs3
  have hs3_addr : s2.getReg .x5 + signExtend12 0#12 = limbA 36 := by
    rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 28) := by
    simp only [hs3, hs2pc, BitVec.add_assoc]; rfl
  have hregs3 : RegsPreserved usBodyClob s2 s3 := fun r hr => by simp only [hs3, MachineState.getReg_setPC]; rfl
  have hmem3 : MemEqOutside unpackBodyRanges s2 s3 := by
    intro a ha; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
    exact memEq_of_setWord32_limb (by unfold N_LIMBS SMALL_LIMBS; decide) s2 _ a ha
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) usBlkTop2 := us_sub hcode 28 3 (by decide)
  have hst4 : Steps image s3 3 3 _ := Steps.of_eq (symRun_reloc usSymTop2 usIndepTop2 hsub2 s3 hs3pc trivial) rfl rfl
  set t := usSymTop2.res.st.toState s3 (usSymTop2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64)) with ht
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 1152 := by
    simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymTop1.res, RegFile.get, E.eval, ht1_9]
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * 31) := by
    simp only [ht, SymState.toState_pc, usSymTop2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) (BitVec.ofNat 64 (4 * 3))
  have ht8 : t.getReg .x8 = 0#64 := by simp only [ht, SymState.toState_getReg, usSymTop2.res, RegFile.get, E.eval]
  have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [ht, SymState.toState_getReg, usSymTop2.res, RegFile.get, E.eval, BinOp.eval, hs3_9, bv_ofNat_add]
  have ht18 : t.getReg .x18 = BitVec.ofNat 64 4 := by
    simp only [ht, SymState.toState_getReg, usSymTop2.res, RegFile.get, E.eval]
  have hregs4 : RegsPreserved usBodyClob s3 t := SymState.regsPreserved usPresTop2 s3 _
  have hmem4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil usMemTop2 s3 _
  have hregsAll : RegsPreserved usBodyClob s t :=
    ((((hregsL.trans hregs0 (fun _ h => h) (fun _ h => h)).trans hregs1 (fun _ h => h) gb_sub_body).trans
      hregs2 (fun _ h => h) (fun _ h => h)).trans hregs3 (fun _ h => h) (fun _ h => h)).trans
      hregs4 (fun _ h => h) (fun _ h => h)
  have hmemAll : MemEqOutside unpackBodyRanges s t := fun a ha => by
    rw [hmem4 a, hmem3 a ha, hmem2 a, hmem1 a, hmem01 a, hmemL a ha]
  let ls : List Nat := List.ofFn fun i : Fin N_LIMBS => (t.getWord32 (limbA i.val)).toNat
  have hlen : ls.length = N_LIMBS := by simp [ls]
  have hok : FracCodec.LimbsOK ls := by
    intro x hx; obtain ⟨idx, _, rfl⟩ := List.getElem_of_mem hx
    simp only [ls, List.getElem_ofFn]; exact lt_of_lt_of_eq (t.getWord32 _).isLt (by decide)
  have hlimbs : LimbsAt t ls := fun i hi => by
    simp [ls, List.getD_eq_getElem?_getD, hi]
  have ht_low : ∀ i < 36, ∀ j, (ls.getD i 0).testBit j = (decide (j < 32) && SigBit s0 (32 * i + j)) := by
    intro i hi j
    have hm43 : t.getWord32 (limbA i) = s3.getWord32 (limbA i) := by
      unfold MachineState.getWord32; simp only [hmem4]
    have hm21 : s2.getWord32 (limbA i) = u.getWord32 (limbA i) := by
      unfold MachineState.getWord32; simp only [hmem2, hmem1, hmem01]
    have hm3 : s3.getWord32 (limbA i) =
        (s2.setWord32 (limbA 36) ((s2.getReg .x12).truncate 32)).getWord32 (limbA i) := by
      unfold MachineState.getWord32; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
    rw [← hlimbs i (by unfold N_LIMBS SMALL_LIMBS; omega), hm43, hm3,
      getWord32_setWord32_ne s2 _ _ _ (limbA_align (i := 36) (by decide)) (limbA_align (i := i) (by omega))
        (limbA_ne (i := i) (j := 36) (by omega) (by decide) (by omega)),
      hm21]
    exact hlow i hi j
  have ht_top : ∀ j, (ls.getD 36 0).testBit j = (decide (j < 9) && SigBit s0 (1152 + j)) := by
    intro j
    have hm43 : t.getWord32 (limbA 36) = s3.getWord32 (limbA 36) := by
      unfold MachineState.getWord32; simp only [hmem4]
    have hm3 : s3.getWord32 (limbA 36) =
        (s2.setWord32 (limbA 36) ((s2.getReg .x12).truncate 32)).getWord32 (limbA 36) := by
      unfold MachineState.getWord32; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
    rw [← hlimbs 36 (by unfold N_LIMBS SMALL_LIMBS; decide), hm43, hm3, getWord32_setWord32_eq, hs2_12]
    apply testBit_truncate32_of_getBits s0 (by decide)
    intro m hm; rw [ht1bits m hm]
    have hmem01' : MemEqOutside unpackBodyRanges s0 u1 := (hmem0.trans hmemL).trans (fun _ _ => hmem01 _)
    rw [memEq_sigBit hmem01' (by unfold S_BYTES; omega)]
  exact ⟨t, kloop + 2 + kt1 + 2 + 1 + 3, by omega,
    Steps.of_eq (((((hloop.trans hst0).trans hst1).trans hst2).trans hst3).trans hst4) (by omega) (by omega),
    htpc, ht8, ht9, ht18, hregsAll, hmemAll, ls, hlen, hok, hlimbs,
    ofLimbs_small_eq hlen hok ht_low ht_top⟩

/-! ### Stage 2 (`us_ctr`): pop `4` HT counters into `ADDR_CTRS` -/

private theorem getD_decode_split (rs₁ : List Nat) (r : Nat) (rs₂ : List Nat)
    (hrs₁ : ∀ x ∈ rs₁, 0 < x) (v : Nat) :
    (FracCodec.decode (rs₁ ++ r :: rs₂) v).getD rs₁.length 0 = (v / rs₁.prod) % r := by
  rw [decode_append rs₁ (r :: rs₂) hrs₁ v, FracCodec.decode_cons]
  have hlen : (FracCodec.decode rs₁ v).length = rs₁.length := by
    induction rs₁ generalizing v with
    | nil => rfl
    | cons _ _ ih => rw [FracCodec.decode_cons, List.length_cons, ih (fun x hx => hrs₁ x (by simp [hx])), List.length_cons]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

private theorem decode_smallRadices_take (n : Nat) :
    ∀ x ∈ smallRadices.take n, 0 < x := by
  intro x hx; exact smallRadices_pos x (List.mem_of_mem_take hx)

private theorem ctr_addr_toNat {l : Nat} (hl : l < 4) :
    ((BitVec.ofNat 64 l <<< 3) + 0x1340#64).toNat = 0x1340 + 8 * l := by
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem memEq_of_sd_ctrs {l : Nat} (hl : l < 4) (_s : MachineState) (_v : Word) :
    ∀ wa : Word, (∀ rng ∈ unpackBodyRanges, wa.toNat < rng.1 ∨ rng.2 ≤ wa.toNat) →
      wa ≠ (BitVec.ofNat 64 l <<< 3) + 0x1340#64 := by
  intro wa hwa heq
  have h1 := hwa (0x1340, 0x1380) (by simp [unpackBodyRanges])
  rw [heq, ctr_addr_toNat hl] at h1; omega

private theorem smallRadices_len : smallRadices.length = 181 := by
  rw [smallRadices_split]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]

private theorem smallRadices_getElem_ctr {l : Nat} (hl : l < 4) :
    smallRadices[l]'(by rw [smallRadices_len]; omega) = htMaxCtr l := by
  simp only [smallRadices_split, List.append_assoc]
  rw [List.getElem_append_left (by simp only [List.length_cons, List.length_nil]; omega)]
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl' with rfl | rfl | rfl | rfl <;> rfl

private theorem smallRadices_getElem_s1 {i : Nat} (hi4 : 4 ≤ i) (hi9 : i < 9) :
    smallRadices[i]'(by rw [smallRadices_len]; omega) = 141 := by
  simp only [smallRadices_split, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [show ([htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3] : List Nat).length = 4 from rfl]
  by_cases h : i - 4 < 4
  · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact h), List.getElem_replicate]
  · have heq : i - 4 = 4 := by omega
    rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate, heq, Nat.sub_self, List.cons_append, List.getElem_cons_zero]

private theorem smallRadices_getElem_hi {i : Nat} (hi9 : 9 ≤ i) (hi181 : i < 181) :
    smallRadices[i]'(by rw [smallRadices_len]; omega) = 67 := by
  simp only [smallRadices_split, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [show ([htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3] : List Nat).length = 4 from rfl]
  rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
  simp only [List.length_replicate]
  rw [List.getElem_append_right (by simp only [List.length_singleton]; omega)]
  simp only [List.length_singleton]
  by_cases h : i - 4 - 4 - 1 < 34 * 5
  · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact h), List.getElem_replicate]
  · rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate]
    have hidx : i - 4 - 4 - 1 - 34 * 5 = 0 ∨ i - 4 - 4 - 1 - 34 * 5 = 1 := by omega
    rcases hidx with heq | heq <;> (simp only [heq]; rfl)

private theorem getD_decode_smallRadices {i : Nat} (hi : i < 181) (v : Nat) :
    (FracCodec.decode smallRadices v).getD i 0 =
      (v / (smallRadices.take i).prod) % smallRadices[i]'(by rw [smallRadices_len]; omega) := by
  have hlen : i < smallRadices.length := by rw [smallRadices_len]; omega
  have hsplit : smallRadices = smallRadices.take i ++ smallRadices[i]'hlen :: smallRadices.drop (i + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have htake : (smallRadices.take i).length = i := List.length_take_of_le (by omega)
  conv_lhs => rw [hsplit]
  simpa [htake] using getD_decode_split (smallRadices.take i) (smallRadices[i]'hlen)
    (smallRadices.drop (i + 1)) (decode_smallRadices_take i) v

private theorem smallRadices_take_prod_succ {i : Nat} (hi : i < 181) :
    (smallRadices.take (i + 1)).prod =
      (smallRadices.take i).prod * smallRadices[i]'(by rw [smallRadices_len]; omega) := by
  have hlen : i < smallRadices.length := by rw [smallRadices_len]; omega
  rw [List.take_succ_eq_append_getElem hlen, List.prod_append, List.prod_singleton]

private theorem smallRadices_take_prod_add (i m : Nat) (him : i + m ≤ 181)
    {r : Nat} (hr : ∀ j (hj : j < m), smallRadices[i + j]'(by rw [smallRadices_len]; omega) = r) :
    (smallRadices.take (i + m)).prod = (smallRadices.take i).prod * r ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, smallRadices_take_prod_succ (by omega), ih (by omega) (fun j hj => hr j (by omega)),
      hr m (by omega), pow_succ, Nat.mul_assoc]

private theorem mod_pow_div_pow_mod (v r m j : Nat) (_hr : 0 < r) (hj : j < m) :
    ((v % r ^ m) / r ^ j) % r = (v / r ^ j) % r := by
  have h1 := congrArg (fun l : List Nat => l.getD j 0) (decode_mod_prod (List.replicate m r) v)
  rw [List.prod_replicate, decode_pow_chunk r m, decode_pow_chunk r m] at h1
  simpa [List.getD_eq_getElem?_getD, hj] using h1

private theorem htMaxCtr_bounds {l : Nat} (hl : l < 4) : 0 < htMaxCtr l ∧ htMaxCtr l ≤ 2 ^ 32 := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem ctr_ro_addr {l : Nat} (hl : l < 4) :
    (BitVec.ofNat 64 l <<< 6) + 0xffff20#64 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat,
    roData_addr_toNat _ (by unfold RODATA_LEN; omega)]
  unfold RODATA_LO; simp; omega

private theorem ctr_ro_valid {l : Nat} (hl : l < 4) :
    accessValid (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 32)) 8 = true :=
  accessValid_of_nat _ 8
    (by rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; unfold RODATA_LO MEMORY_BYTES; omega)
    (by rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; unfold RODATA_LO; omega)

private theorem ctr_out_addr {l : Nat} (_hl : l < 4) :
    (BitVec.ofNat 64 l <<< 3) + 0x1340#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * l) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_add, ADDR_CTRS]
  simp; omega

private theorem ctr_out_valid {l : Nat} (hl : l < 4) :
    accessValid (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) 8 = true :=
  accessValid_of_nat _ 8
    (by rw [ADDR_CTRS, BitVec.toNat_add]; unfold MEMORY_BYTES; simp; omega)
    (by rw [ADDR_CTRS, BitVec.toNat_add]; simp)

private theorem us_ctr_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) :
    ∀ (rem l : Nat) (_hsum : l + (rem + 1) = 4) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 31) →
      s.getReg .x8 = BitVec.ofNat 64 l →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x18 = BitVec.ofNat 64 4 →
      RoDataAt s →
      ls.length = N_LIMBS →
      FracCodec.LimbsOK ls →
      LimbsAt s ls →
      FracCodec.ofLimbs ls = smallVal / (smallRadices.take l).prod →
      (∀ k < l, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD k 0)) →
      ∃ t : MachineState, ∃ ls', Steps image s (316 * (rem + 1)) (538 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 44) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
        FracCodec.ofLimbs ls' = smallVal / (smallRadices.take 4).prod ∧
        (∀ k < 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD k 0)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside unpackBodyRanges s t := by
  intro rem
  induction rem with
  | zero =>
    intro l hsum ls s hpc hx8 hx9 hx18 hro hlen hok hlimbs hof hprev
    have hl : l = 3 := by omega
    subst hl
    have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) usBlkCtr0 := us_sub hcode 31 5 (by decide)
    have hobl0 : usSymCtr0.res.obligs s := by
      simp only [Result.obligs, usSymCtr0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr (by decide : 3 < 4)]
      exact ctr_ro_valid (l := 3) (by decide)
    have hst0 : Steps image _ 5 5 _ := Steps.of_eq (symRun_reloc usSymCtr0 usIndepCtr0 hsub0 s hpc hobl0) rfl rfl
    set s1 := usSymCtr0.res.st.toState s (usSymCtr0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [hs1, SymState.toState_pc, usSymCtr0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) (BitVec.ofNat 64 (4 * 5))
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (htMaxCtr 3) := by
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr (by decide : 3 < 4)]
      exact roData_htMaxCtr hro ⟨3, by decide⟩
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresCtr0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemCtr0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    have hD := htMaxCtr_bounds (by decide : 3 < 4)
    obtain ⟨t1, hst1, ht1pc, ht1_limbs, ht1_10, hregs1, hmem1⟩ :=
      us_call_divModLimbs hcode hdm 36 (by decide) 0xef1ff0ef#32 (BitVec.ofNat 21 0x1ffef0)
        rfl decode_jal_36 (by decide) s1 hs1pc (htMaxCtr 3) hD.1 hD.2 ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec hD.1 ls
    have hok' := (FracCodec.divModLimbs32_ok hD.1 hD.2 hok).1
    have hlen' : (FracCodec.divModLimbs32 (htMaxCtr 3) ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 3 := by
      rw [hregs1 .x8 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by
      rw [hregs1 .x9 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 4 := by
      rw [hregs1 .x18 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) usBlkCtr1 := us_sub hcode 37 7 (by decide)
    have hobl1 : usSymCtr1.res.obligs t1 := by
      simp only [Result.obligs, usSymCtr1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [ctr_out_addr (by decide : 3 < 4)]
      exact ctr_out_valid (l := 3) (by decide)
    have hst2 : Steps image _ 7 7 _ := Steps.of_eq (symRun_reloc usSymCtr1 usIndepCtr1 hsub1 t1 ht1pc hobl1) rfl rfl
    set t := usSymCtr1.res.st.toState t1 (usSymCtr1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 44) := by
      simp only [ht, SymState.toState_pc, usSymCtr1.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (3 + 1 < 4) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) (BitVec.ofNat 64 (4 * 7))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymCtr1.res, RegFile.get, E.eval, ht1_9]
    have hregs2 : RegsPreserved usBodyClob t1 t := SymState.regsPreserved usPresCtr1 t1 _
    have hmem2 : MemEqOutside unpackBodyRanges t1 t := SymState.memEqOutside t1 _ (by
      intro kv hkv addr had
      simp only [usSymCtr1.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      exact memEq_of_sd_ctrs (by decide : 3 < 4) t1 0#64 addr had)
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem_limbs : ∀ wa : Word, 0x1600 ≤ wa.toNat → wa.toNat < 0x1700 → t.getMem wa = t1.getMem wa := fun wa hlo hhi => by
      simp only [ht, SymState.toState_getMem, usSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [if_neg (hne wa ((BitVec.ofNat 64 3 <<< 3) + 0x1340#64) (by rw [ctr_addr_toNat (by decide : 3 < 4)]; omega))]
    have ht_limbs : LimbsAt t (FracCodec.divModLimbs32 (htMaxCtr 3) ls).1 := fun i hi => by
      have := ht1_limbs i hi
      have hi' : i < N_LIMBS := hlen' ▸ hi
      unfold N_LIMBS SMALL_LIMBS at hi'
      unfold MachineState.getWord32
      rw [hmem_limbs _
        (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)
        (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
      exact this
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 (htMaxCtr 3) ls).1 = smallVal / (smallRadices.take 4).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul, ← smallRadices_getElem_ctr (by decide : 3 < 4),
        ← smallRadices_take_prod_succ (i := 3) (by decide)]
    have hctrs : ∀ k < 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD k 0) := by
      intro k hk
      simp only [ht, SymState.toState_getMem, usSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [ctr_out_addr (by decide : 3 < 4)]
      by_cases hk3 : k = 3
      · subst hk3
        rw [if_pos rfl, ht1_10, hqr.2, hof, getD_decode_smallRadices (by decide : 3 < 181),
          smallRadices_getElem_ctr (by decide)]
      · have hne_k : ADDR_CTRS + BitVec.ofNat 64 (8 * k) ≠ ADDR_CTRS + BitVec.ofNat 64 (8 * 3) := by
          rw [← ctr_out_addr hk, ← ctr_out_addr (by decide : 3 < 4)]
          exact hne _ _ (by rw [ctr_addr_toNat hk, ctr_addr_toNat (by decide : 3 < 4)]; omega)
        rw [if_neg hne_k]
        have hmem1_k : t1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) = s1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) := by
          apply hmem1; rw [← ctr_out_addr hk, ctr_addr_toNat hk]; omega
        rw [hmem1_k, hmem01 _]
        exact hprev k (by omega)
    have hmem01' : MemEqOutside unpackBodyRanges s s1 := fun a _ => hmem01 a
    have hmemAll : MemEqOutside unpackBodyRanges s t :=
      (hmem01'.trans (memEq_rest_to_body (memEq_of_limbs hmem1))).trans hmem2
    exact ⟨t, (FracCodec.divModLimbs32 (htMaxCtr 3) ls).1,
      Steps.of_eq ((hst0.trans hst1).trans hst2) (by omega) (by omega),
      htpc, ht9, hlen', hok', ht_limbs, hof', hctrs,
      (hregs0.trans hregs1 (fun _ h => h) dm_sub_body).trans hregs2 (fun _ h => h) (fun _ h => h),
      hmemAll⟩
  | succ rem ih =>
    intro l hsum ls s hpc hx8 hx9 hx18 hro hlen hok hlimbs hof hprev
    have hl4 : l < 4 := by omega
    have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) usBlkCtr0 := us_sub hcode 31 5 (by decide)
    have hobl0 : usSymCtr0.res.obligs s := by
      simp only [Result.obligs, usSymCtr0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr hl4]
      exact ctr_ro_valid (l := l) hl4
    have hst0 : Steps image _ 5 5 _ := Steps.of_eq (symRun_reloc usSymCtr0 usIndepCtr0 hsub0 s hpc hobl0) rfl rfl
    set s1 := usSymCtr0.res.st.toState s (usSymCtr0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [hs1, SymState.toState_pc, usSymCtr0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) (BitVec.ofNat 64 (4 * 5))
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) := by
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr hl4]
      exact roData_htMaxCtr hro ⟨l, hl4⟩
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresCtr0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemCtr0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    have hD := htMaxCtr_bounds hl4
    obtain ⟨t1, hst1, ht1pc, ht1_limbs, ht1_10, hregs1, hmem1⟩ :=
      us_call_divModLimbs hcode hdm 36 (by decide) 0xef1ff0ef#32 (BitVec.ofNat 21 0x1ffef0)
        rfl decode_jal_36 (by decide) s1 hs1pc (htMaxCtr l) hD.1 hD.2 ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec hD.1 ls
    have hok' := (FracCodec.divModLimbs32_ok hD.1 hD.2 hok).1
    have hlen' : (FracCodec.divModLimbs32 (htMaxCtr l) ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 l := by
      rw [hregs1 .x8 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by
      rw [hregs1 .x9 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 4 := by
      rw [hregs1 .x18 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) usBlkCtr1 := us_sub hcode 37 7 (by decide)
    have hobl1 : usSymCtr1.res.obligs t1 := by
      simp only [Result.obligs, usSymCtr1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [ctr_out_addr hl4]
      exact ctr_out_valid (l := l) hl4
    have hst2 : Steps image _ 7 7 _ := Steps.of_eq (symRun_reloc usSymCtr1 usIndepCtr1 hsub1 t1 ht1pc hobl1) rfl rfl
    set s2 := usSymCtr1.res.st.toState t1 (usSymCtr1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 31) := by
      simp only [hs2, SymState.toState_pc, usSymCtr1.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show l + 1 < 4 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) 0xffffffffffffffe8#64
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 (l + 1) := by
      simp only [hs2, SymState.toState_getReg, usSymCtr1.res, RegFile.get, E.eval, BinOp.eval, ht1_8, bv_ofNat_add]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymCtr1.res, RegFile.get, E.eval, ht1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 4 := by
      simp only [hs2, SymState.toState_getReg, usSymCtr1.res, RegFile.get, E.eval, ht1_18]
    have hregs2 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresCtr1 t1 _
    have hmem2 : MemEqOutside unpackBodyRanges t1 s2 := SymState.memEqOutside t1 _ (by
      intro kv hkv addr had
      simp only [usSymCtr1.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      exact memEq_of_sd_ctrs hl4 t1 0#64 addr had)
    have hmem01' : MemEqOutside unpackBodyRanges s s1 := fun a _ => hmem01 a
    have hmemHead : MemEqOutside unpackBodyRanges s s2 :=
      (hmem01'.trans (memEq_rest_to_body (memEq_of_limbs hmem1))).trans hmem2
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem_limbs : ∀ wa : Word, 0x1600 ≤ wa.toNat → wa.toNat < 0x1700 → s2.getMem wa = t1.getMem wa := fun wa hlo hhi => by
      simp only [hs2, SymState.toState_getMem, usSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [if_neg (hne wa ((BitVec.ofNat 64 l <<< 3) + 0x1340#64) (by rw [ctr_addr_toNat hl4]; omega))]
    have hs2_limbs : LimbsAt s2 (FracCodec.divModLimbs32 (htMaxCtr l) ls).1 := fun i hi => by
      have := ht1_limbs i hi
      have hi' : i < N_LIMBS := hlen' ▸ hi
      unfold N_LIMBS SMALL_LIMBS at hi'
      unfold MachineState.getWord32
      rw [hmem_limbs _
        (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)
        (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
      exact this
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 (htMaxCtr l) ls).1 = smallVal / (smallRadices.take (l + 1)).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul, ← smallRadices_getElem_ctr hl4,
        ← smallRadices_take_prod_succ (by omega : l < 181)]
    have hctrs : ∀ k < l + 1, s2.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD k 0) := by
      intro k hk
      simp only [hs2, SymState.toState_getMem, usSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [ctr_out_addr hl4]
      by_cases hkl : k = l
      · subst hkl
        rw [if_pos rfl, ht1_10, hqr.2, hof, getD_decode_smallRadices (by omega),
          smallRadices_getElem_ctr hl4]
      · have hne_k : ADDR_CTRS + BitVec.ofNat 64 (8 * k) ≠ ADDR_CTRS + BitVec.ofNat 64 (8 * l) := by
          rw [← ctr_out_addr (by omega : k < 4), ← ctr_out_addr hl4]
          exact hne _ _ (by rw [ctr_addr_toNat (by omega : k < 4), ctr_addr_toNat hl4]; omega)
        rw [if_neg hne_k]
        have hmem1_k : t1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) = s1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) := by
          apply hmem1; rw [← ctr_out_addr (by omega : k < 4), ctr_addr_toNat (by omega : k < 4)]; omega
        rw [hmem1_k, hmem01 _]
        exact hprev k (by omega)
    obtain ⟨t, ls', htail, htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_ctrs, hregsTail, hmemTail⟩ :=
      ih (l + 1) (by omega) _ s2 hs2pc hs2_8 hs2_9 hs2_18 (memEq_roData hmemHead hro)
        hlen' hok' hs2_limbs hof' hctrs
    exact ⟨t, ls', Steps.of_eq (((hst0.trans hst1).trans hst2).trans htail) (by omega) (by omega),
      htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_ctrs,
      ((hregs0.trans hregs1 (fun _ h => h) dm_sub_body).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregsTail (fun _ h => h) (fun _ h => h),
      hmemHead.trans hmemTail⟩

/-! ### Stage 3 (`us_s1c` + `us_s1rem`): `STEP1_SLOTS = 5` `hi` digits into `NARR[0..4]+16` -/

private theorem memEq_of_sd_narr {idx : Nat} (hidx : idx < 177) :
    ∀ wa : Word, (∀ rng ∈ [(0x2000, 0x3640)], wa.toNat < rng.1 ∨ rng.2 ≤ wa.toNat) →
      wa ≠ (BitVec.ofNat 64 idx <<< 5) + 0x2010#64 := by
  intro wa hwa heq
  have h1 := hwa (0x2000, 0x3640) List.mem_cons_self
  have hn : ((BitVec.ofNat 64 idx <<< 5) + 0x2010#64).toNat = 0x2000 + 32 * idx + 16 := by
    rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat]
    simp; omega
  rw [heq, hn] at h1; omega

private theorem narr16_addr_eq {idx : Nat} (hidx : idx < 177) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2010#64 = narrAddr idx + 16#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat, narrAddr_off_toNat (by omega) (by decide)]
  simp; omega

private theorem fin_narr16_addr_eq {c j : Nat} (hc : c < 34) (hj : j < 5) :
    (((BitVec.ofNat 64 c * 5#64 + BitVec.ofNat 64 j) + 5#64) <<< 5) + 0x2010#64 =
      narrAddr (5 + 5 * c + j) + 16#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    narrAddr_off_toNat (by omega) (by decide)]
  simp; omega

private theorem memEq_of_sd_fin {c j : Nat} (hc : c < 34) (hj : j < 5) :
    ∀ wa : Word, (∀ rng ∈ [(0x2000, 0x3640)], wa.toNat < rng.1 ∨ rng.2 ≤ wa.toNat) →
      wa ≠ (((BitVec.ofNat 64 c * 5#64 + BitVec.ofNat 64 j) + 5#64) <<< 5) + 0x2010#64 := by
  intro wa hwa heq
  have h1 := hwa (0x2000, 0x3640) List.mem_cons_self
  have heq' : wa = narrAddr (5 + 5 * c + j) + 16#64 := heq.trans (fin_narr16_addr_eq hc hj)
  rw [heq', narrAddr_off_toNat (by omega) (by decide)] at h1; omega

private theorem us_s1c_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (smallVal : Nat) :
    ∀ (rem j : Nat) (_hsum : j + (rem + 1) = 4) (v_cur : Nat) (_hv : v_cur < 141 ^ (rem + 1)) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 51) →
      s.getReg .x8 = BitVec.ofNat 64 j →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x18 = BitVec.ofNat 64 4 →
      s.getReg .x19 = BitVec.ofNat 64 v_cur →
      s.getReg .x20 = BitVec.ofNat 64 141 →
      (∀ m < rem + 1, (v_cur / 141 ^ m) % 141 = (FracCodec.decode smallRadices smallVal).getD (4 + j + m) 0) →
      (∀ k < j, s.getMem (narrAddr k + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0)) →
      ∃ t : MachineState, Steps image s (8 * (rem + 1)) (14 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 59) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        t.getReg .x20 = BitVec.ofNat 64 141 ∧
        (∀ k < 4, t.getMem (narrAddr k + 16#64) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside [(0x2000, 0x3640)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum v_cur hv s hpc hx8 hx9 hx18 hx19 hx20 hdig hprev
    have hj : j = 3 := by omega
    subst hj
    have hv64 : v_cur < 2 ^ 64 := lt_trans hv (by decide)
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) usBlkS1CLoop := us_sub hcode 51 8 (by decide)
    have hobl : usSymS1CLoop.res.obligs s := by
      simp only [Result.obligs, usSymS1CLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, h5, narr16_addr_eq (by decide : 3 < 177)]
      exact narrAddr_valid (by decide) (by decide) (by decide)
    have hst : Steps image _ 8 14 _ := Steps.of_eq (symRun_reloc usSymS1CLoop usIndepS1CLoop hsub s hpc hobl) rfl rfl
    set t := usSymS1CLoop.res.st.toState s (usSymS1CLoop.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [ht, SymState.toState_pc, usSymS1CLoop.res, E.eval, BinOp.eval, CmpOp.eval, hx8, hx18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (3 + 1 < 4) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) (BitVec.ofNat 64 (4 * 8))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx9]
    have ht20 : t.getReg .x20 = BitVec.ofNat 64 141 := by
      simp only [ht, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx20]
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem : MemEqOutside [(0x2000, 0x3640)] s t := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      simp only [usSymS1CLoop.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx8, h5]
      exact memEq_of_sd_narr (by decide : 3 < 177) addr had)
    have hnarr : ∀ k < 4, t.getMem (narrAddr k + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0) := by
      intro k hk
      simp only [ht, SymState.toState_getMem, usSymS1CLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx19, hx20, h5, narr16_addr_eq (by decide : 3 < 177)]
      by_cases hk3 : k = 3
      · subst hk3
        rw [if_pos rfl, rv64_remu_ofNat' v_cur 141 hv64 (by decide) (by decide)]
        have := hdig 0 (by decide); exact congrArg (BitVec.ofNat 64) (by simpa using this)
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by decide) (by decide)]; omega))]
        exact hprev k (by omega)
    exact ⟨t, hst, htpc, ht9, ht20, hnarr,
      SymState.regsPreserved usPresS1CLoop s _, hmem⟩
  | succ rem ih =>
    intro j hsum v_cur hv s hpc hx8 hx9 hx18 hx19 hx20 hdig hprev
    have hj4 : j < 4 := by omega
    have hv64 : v_cur < 2 ^ 64 := lt_trans hv (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : rem + 2 ≤ 4)) (by decide))
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) usBlkS1CLoop := us_sub hcode 51 8 (by decide)
    have hobl : usSymS1CLoop.res.obligs s := by
      simp only [Result.obligs, usSymS1CLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, h5, narr16_addr_eq (by omega : j < 177)]
      exact narrAddr_valid (by omega) (by decide) (by decide)
    have hst : Steps image _ 8 14 _ := Steps.of_eq (symRun_reloc usSymS1CLoop usIndepS1CLoop hsub s hpc hobl) rfl rfl
    set s1 := usSymS1CLoop.res.st.toState s (usSymS1CLoop.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 51) := by
      simp only [hs1, SymState.toState_pc, usSymS1CLoop.res, E.eval, BinOp.eval, CmpOp.eval, hx8, hx18]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show j + 1 < 4 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) 0#64
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (j + 1) := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, BinOp.eval, hx8, bv_ofNat_add]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx9]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 4 := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx18]
    have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (v_cur / 141) := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, BinOp.eval, hx19, hx20]
      exact rv64_divu_ofNat' v_cur 141 hv64 (by decide) (by decide)
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 141 := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx20]
    have hregs1 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresS1CLoop s _
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem1 : MemEqOutside [(0x2000, 0x3640)] s s1 := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      simp only [usSymS1CLoop.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx8, h5]
      exact memEq_of_sd_narr (by omega : j < 177) addr had)
    have hnarr1 : ∀ k < j + 1, s1.getMem (narrAddr k + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0) := by
      intro k hk
      simp only [hs1, SymState.toState_getMem, usSymS1CLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx19, hx20, h5, narr16_addr_eq (by omega : j < 177)]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, rv64_remu_ofNat' v_cur 141 hv64 (by decide) (by decide)]
        have := hdig 0 (by omega); exact congrArg (BitVec.ofNat 64) (by simpa using this)
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
        exact hprev k (by omega)
    have hv' : v_cur / 141 < 141 ^ (rem + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm, ← pow_succ']; exact hv
    have hdig' : ∀ m < rem + 1, ((v_cur / 141) / 141 ^ m) % 141 =
        (FracCodec.decode smallRadices smallVal).getD (4 + (j + 1) + m) 0 := by
      intro m hm
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 141 (141 ^ m), ← pow_succ]
      simpa [Nat.add_assoc, show j + 1 + m = j + (m + 1) by omega] using hdig (m + 1) (by omega)
    obtain ⟨t, htail, htpc, ht9, ht20, hnarr, hregsTail, hmemTail⟩ :=
      ih (j + 1) (by omega) (v_cur / 141) hv' s1 hs1pc hs1_8 hs1_9 hs1_18 hs1_19 hs1_20 hdig' hnarr1
    exact ⟨t, Steps.of_eq (hst.trans htail) (by omega) (by omega), htpc, ht9, ht20, hnarr,
      hregs1.trans hregsTail (fun _ h => h) (fun _ h => h), hmem1.trans hmemTail⟩

private theorem us_stage3 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) (ls : List Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 44))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 1161)
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (hof : FracCodec.ofLimbs ls = smallVal / (smallRadices.take 4).prod) :
    ∃ t : MachineState, ∃ ls', Steps image s 660 1134 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 74) ∧
      t.getReg .x8 = 0#64 ∧
      t.getReg .x9 = BitVec.ofNat 64 1161 ∧
      t.getReg .x20 = BitVec.ofNat 64 67 ∧
      ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = smallVal / (smallRadices.take 9).prod ∧
      (∀ k < 5, t.getMem (narrAddr k + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0)) ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside unpackRestRanges s t := by
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  -- Part A: s1c (141^4)
  have hsubC0 : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) usBlkS1C0 := us_sub hcode 44 2 (by decide)
  have hstC0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymS1C0 usIndepS1C0 hsubC0 s hpc trivial) rfl rfl
  set s1 := usSymS1C0.res.st.toState s (usSymS1C0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 44) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 46) := by
    simp only [hs1, SymState.toState_pc, usSymS1C0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 44)) (BitVec.ofNat 64 (4 * 2))
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, usSymS1C0.res, RegFile.get, E.eval, hx9]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (141 ^ 4) := by
    simp only [hs1, SymState.toState_getReg, usSymS1C0.res, RegFile.get, E.eval]; rfl
  have hregsC0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresS1C0 s _
  have hmemC0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemS1C0 s _
  have hs1_limbs : LimbsAt s1 ls := fun i hi => by
    have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmemC0]; exact this
  obtain ⟨t1, hdm1, ht1pc, ht1_limbs, ht1_10, hregsDm1, hmemDm1⟩ :=
    us_call_divModLimbs hcode hdm 46 (by decide) 0xec9ff0ef#32 (BitVec.ofNat 21 0x1ffec8)
      rfl decode_jal_46 (by decide) s1 hs1pc (141 ^ 4) (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
  have hqr1 := FracCodec.divModLimbs32_spec (by decide : 0 < 141 ^ 4) ls
  have hok1 := (FracCodec.divModLimbs32_ok (by decide : 0 < 141 ^ 4) (by decide : 141 ^ 4 ≤ 2 ^ 32) hok).1
  have hlen1 : (FracCodec.divModLimbs32 (141 ^ 4) ls).1.length = N_LIMBS := by simp [hlen]
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm1 .x9 (by decide), hs1_9]
  have hsubC1 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) usBlkS1C1 := us_sub hcode 47 4 (by decide)
  have hstC1 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc usSymS1C1 usIndepS1C1 hsubC1 t1 ht1pc trivial) rfl rfl
  set s2 := usSymS1C1.res.st.toState t1 (usSymS1C1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 47) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 51) := by
    simp only [hs2, SymState.toState_pc, usSymS1C1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) (BitVec.ofNat 64 (4 * 4))
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 0 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval, ht1_9]
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 4 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval]
  have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 (FracCodec.divModLimbs32 (141 ^ 4) ls).2 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval, ht1_10]
  have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 141 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval]
  have hregsC1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresS1C1 t1 _
  have hmemC1 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemS1C1 t1 _
  have hs2_limbs : LimbsAt s2 (FracCodec.divModLimbs32 (141 ^ 4) ls).1 := fun i hi => by
    have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmemC1]; exact this
  have hv_cur1 : (FracCodec.divModLimbs32 (141 ^ 4) ls).2 < 141 ^ 4 := by
    rw [hqr1.2]; exact Nat.mod_lt _ (by decide)
  have hdig1 : ∀ m < 4, ((FracCodec.divModLimbs32 (141 ^ 4) ls).2 / 141 ^ m) % 141 =
      (FracCodec.decode smallRadices smallVal).getD (4 + 0 + m) 0 := by
    intro m hm
    rw [hqr1.2, hof, mod_pow_div_pow_mod _ 141 4 m (by decide) hm,
      Nat.div_div_eq_div_mul, ← smallRadices_take_prod_add 4 m (by omega)
        (fun j hj => smallRadices_getElem_s1 (by omega) (by omega)),
      getD_decode_smallRadices (by omega), smallRadices_getElem_s1 (by omega) (by omega)]
  obtain ⟨s3, hloopC, hs3pc, hs3_9, hs3_20, hs3_narr, hregsLoopC, hmemLoopC⟩ :=
    us_s1c_loop hcode smallVal 3 0 (by decide) _ hv_cur1 s2 hs2pc hs2_8 hs2_9 hs2_18 hs2_19 hs2_20 hdig1 (fun _ h => by omega)
  have hs3_limbs : LimbsAt s3 (FracCodec.divModLimbs32 (141 ^ 4) ls).1 :=
    limbsAt_of_narr_memEq hmemLoopC hs2_limbs
  -- Part B: s1rem (141)
  have hsubR0 : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) usBlkS1R0 := us_sub hcode 59 1 (by decide)
  have hstR0 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymS1R0 usIndepS1R0 hsubR0 s3 hs3pc trivial) rfl rfl
  set s4 := usSymS1R0.res.st.toState s3 (usSymS1R0.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 59) - 0x1000#64)) with hs4
  have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 60) := by
    simp only [hs4, SymState.toState_pc, usSymS1R0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 59)) (BitVec.ofNat 64 (4 * 1))
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs4, SymState.toState_getReg, usSymS1R0.res, RegFile.get, E.eval, hs3_9]
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 141 := by
    simp only [hs4, SymState.toState_getReg, usSymS1R0.res, RegFile.get, E.eval]
  have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 141 := by
    simp only [hs4, SymState.toState_getReg, usSymS1R0.res, RegFile.get, E.eval, hs3_20]
  have hregsR0 : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresS1R0 s3 _
  have hmemR0 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemS1R0 s3 _
  have hs4_limbs : LimbsAt s4 (FracCodec.divModLimbs32 (141 ^ 4) ls).1 := fun i hi => by
    have := hs3_limbs i hi; unfold MachineState.getWord32; simp only [hmemR0]; exact this
  obtain ⟨t2, hdm2, ht2pc, ht2_limbs, ht2_10, hregsDm2, hmemDm2⟩ :=
    us_call_divModLimbs hcode hdm 60 (by decide) 0xe91ff0ef#32 (BitVec.ofNat 21 0x1ffe90)
      rfl decode_jal_60 (by decide) s4 hs4pc 141 (by decide) (by decide) _ hlen1 hok1 hs4_limbs hs4_10
  have hqr2 := FracCodec.divModLimbs32_spec (by decide : 0 < 141) (FracCodec.divModLimbs32 (141 ^ 4) ls).1
  have hok2 := (FracCodec.divModLimbs32_ok (by decide : 0 < 141) (by decide : 141 ≤ 2 ^ 32) hok1).1
  have hlen2 : (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).1.length = N_LIMBS := by simp [hlen]
  have ht2_9 : t2.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm2 .x9 (by decide), hs4_9]
  have ht2_20 : t2.getReg .x20 = BitVec.ofNat 64 141 := by rw [hregsDm2 .x20 (by decide), hs4_20]
  have hsubR1 : CodeAt image (base + BitVec.ofNat 64 (4 * 61)) usBlkS1R1 := us_sub hcode 61 3 (by decide)
  have hstR1 : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymS1R1 usIndepS1R1 hsubR1 t2 ht2pc trivial) rfl rfl
  set s5 := usSymS1R1.res.st.toState t2 (usSymS1R1.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 61) - 0x1000#64)) with hs5
  have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 64) := by
    simp only [hs5, SymState.toState_pc, usSymS1R1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 61)) (BitVec.ofNat 64 (4 * 3))
  have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 4 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval]
  have hs5_9 : s5.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval, ht2_9]
  have hs5_18 : s5.getReg .x18 = BitVec.ofNat 64 5 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval]
  have hs5_19 : s5.getReg .x19 = BitVec.ofNat 64 (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).2 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval, ht2_10]
  have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 141 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval, ht2_20]
  have hregsR1 : RegsPreserved usBodyClob t2 s5 := SymState.regsPreserved usPresS1R1 t2 _
  have hmemR1 : ∀ a, s5.getMem a = t2.getMem a := SymState.memEq_of_nil usMemS1R1 t2 _
  have hsubRLoop : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) usBlkS1RLoop := us_sub hcode 64 8 (by decide)
  have hoblRLoop : usSymS1RLoop.res.obligs s5 := by
    simp only [Result.obligs, usSymS1RLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs5_8, h5, narr16_addr_eq (by decide : 4 < 177)]
    exact narrAddr_valid (by decide) (by decide) (by decide)
  have hstRLoop : Steps image _ 8 14 _ := Steps.of_eq (symRun_reloc usSymS1RLoop usIndepS1RLoop hsubRLoop s5 hs5pc hoblRLoop) rfl rfl
  set s6 := usSymS1RLoop.res.st.toState s5 (usSymS1RLoop.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 64) - 0x1000#64)) with hs6
  have hs6pc : s6.pc = base + BitVec.ofNat 64 (4 * 72) := by
    simp only [hs6, SymState.toState_pc, usSymS1RLoop.res, E.eval, BinOp.eval, CmpOp.eval, hs5_8, hs5_18]
    rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
    simp only [show ¬ (4 + 1 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 64)) (BitVec.ofNat 64 (4 * 8))
  have hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs6, SymState.toState_getReg, usSymS1RLoop.res, RegFile.get, E.eval, hs5_9]
  have hregsRLoop : RegsPreserved usBodyClob s5 s6 := SymState.regsPreserved usPresS1RLoop s5 _
  have hmemRLoop : MemEqOutside [(0x2000, 0x3640)] s5 s6 := SymState.memEqOutside s5 _ (by
    intro kv hkv addr had
    simp only [usSymS1RLoop.res, List.mem_singleton] at hkv
    subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hs5_8, h5]
    exact memEq_of_sd_narr (by decide : 4 < 177) addr had)
  have hsubEnd : CodeAt image (base + BitVec.ofNat 64 (4 * 72)) usBlkS1End := us_sub hcode 72 2 (by decide)
  have hstEnd : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymS1End usIndepS1End hsubEnd s6 hs6pc trivial) rfl rfl
  set t := usSymS1End.res.st.toState s6 (usSymS1End.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 72) - 0x1000#64)) with ht
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * 74) := by
    simp only [ht, SymState.toState_pc, usSymS1End.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 72)) (BitVec.ofNat 64 (4 * 2))
  have ht8 : t.getReg .x8 = 0#64 := by simp only [ht, SymState.toState_getReg, usSymS1End.res, RegFile.get, E.eval]
  have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [ht, SymState.toState_getReg, usSymS1End.res, RegFile.get, E.eval, hs6_9]
  have ht20 : t.getReg .x20 = BitVec.ofNat 64 67 := by
    simp only [ht, SymState.toState_getReg, usSymS1End.res, RegFile.get, E.eval]
  have hregsEnd : RegsPreserved usBodyClob s6 t := SymState.regsPreserved usPresS1End s6 _
  have hmemEnd : ∀ a, t.getMem a = s6.getMem a := SymState.memEq_of_nil usMemS1End s6 _
  have hsteps := ((((((((hstC0.trans hdm1).trans hstC1).trans hloopC).trans hstR0).trans hdm2).trans hstR1).trans hstRLoop).trans hstEnd)
  have ht_limbs : LimbsAt t (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).1 := by
    have hs5_limbs : LimbsAt s5 _ := fun i hi => by
      have := ht2_limbs i hi; unfold MachineState.getWord32; simp only [hmemR1]; exact this
    have hs6_limbs : LimbsAt s6 _ := limbsAt_of_narr_memEq hmemRLoop hs5_limbs
    exact fun i hi => by have := hs6_limbs i hi; unfold MachineState.getWord32; simp only [hmemEnd]; exact this
  have hof1 : FracCodec.ofLimbs (FracCodec.divModLimbs32 (141 ^ 4) ls).1 = smallVal / (smallRadices.take 8).prod := by
    rw [hqr1.1, hof, Nat.div_div_eq_div_mul, ← smallRadices_take_prod_add 4 4 (by omega)
      (fun j hj => smallRadices_getElem_s1 (by omega) (by omega))]
  have hof2 : FracCodec.ofLimbs (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).1 =
      smallVal / (smallRadices.take 9).prod := by
    rw [hqr2.1, hof1, Nat.div_div_eq_div_mul, ← smallRadices_getElem_s1 (i := 8) (by decide) (by decide),
      ← smallRadices_take_prod_succ (i := 8) (by decide)]
  have hv_rem2 : (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).2 < 141 := by
    rw [hqr2.2]; exact Nat.mod_lt _ (by decide)
  have hv_rem2_64 : (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).2 < 2 ^ 64 :=
    lt_trans hv_rem2 (by decide)
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
  have hnarr : ∀ k < 5, t.getMem (narrAddr k + 16#64) =
      BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0) := by
    intro k hk
    rw [hmemEnd]
    simp only [hs6, SymState.toState_getMem, usSymS1RLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs5_8, hs5_19, hs5_20, h5, narr16_addr_eq (by decide : 4 < 177)]
    by_cases hk4 : k = 4
    · subst hk4
      rw [if_pos rfl, rv64_remu_ofNat' _ 141 hv_rem2_64 (by decide) (by decide),
        Nat.mod_eq_of_lt hv_rem2, hqr2.2, hof1, getD_decode_smallRadices (by decide : 8 < 181),
        smallRadices_getElem_s1 (by decide) (by decide)]
    · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by decide) (by decide)]; omega))]
      rw [hmemR1, hmemDm2 _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmemR0]
      exact hs3_narr k (by omega)
  have hregsAll : RegsPreserved usBodyClob s t :=
    (((((((hregsC0.trans hregsDm1 (fun _ h => h) dm_sub_body).trans hregsC1 (fun _ h => h) (fun _ h => h)).trans
      hregsLoopC (fun _ h => h) (fun _ h => h)).trans hregsR0 (fun _ h => h) (fun _ h => h)).trans
      hregsDm2 (fun _ h => h) dm_sub_body).trans hregsR1 (fun _ h => h) (fun _ h => h)).trans
      hregsRLoop (fun _ h => h) (fun _ h => h)).trans hregsEnd (fun _ h => h) (fun _ h => h)
  have hmemC0' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmemC0 a
  have hmemR1' : MemEqOutside unpackRestRanges t2 s5 := fun a _ => hmemR1 a
  have hmemAll : MemEqOutside unpackRestRanges s t :=
    (((((hmemC0'.trans (memEq_of_limbs hmemDm1)).trans
      (fun a _ => hmemC1 a)).trans (memEq_narr_to_rest hmemLoopC)).trans
      (fun a _ => hmemR0 a)).trans (memEq_of_limbs hmemDm2)).trans
      ((hmemR1'.trans (memEq_narr_to_rest hmemRLoop)).trans (fun a _ => hmemEnd a))
  exact ⟨t, _, Steps.of_eq hsteps (by omega) (by omega), htpc, ht8, ht9, ht20, hlen2, hok2, ht_limbs, hof2,
    hnarr, hregsAll, hmemAll⟩

/-! ### Stage 4 (`us_fchunk` + `us_frem`): `172` `hi` digits into `NARR[5..176]+16` -/

private theorem us_fin_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (smallVal c : Nat) (hc : c < 34) :
    ∀ (rem j : Nat) (_hsum : j + (rem + 1) = 5) (v_cur : Nat) (_hv : v_cur < 67 ^ (rem + 1)) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 79) →
      s.getReg .x8 = BitVec.ofNat 64 c →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x18 = BitVec.ofNat 64 j →
      s.getReg .x19 = BitVec.ofNat 64 v_cur →
      s.getReg .x20 = BitVec.ofNat 64 67 →
      (∀ m < rem + 1, (v_cur / 67 ^ m) % 67 =
        (FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + j + m) 0) →
      (∀ k < j, s.getMem (narrAddr (5 + 5 * c + k) + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + k) 0)) →
      ∃ t : MachineState, Steps image s (13 * (rem + 1)) (22 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 92) ∧
        t.getReg .x8 = BitVec.ofNat 64 c ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        t.getReg .x20 = BitVec.ofNat 64 67 ∧
        (∀ k < 5, t.getMem (narrAddr (5 + 5 * c + k) + 16#64) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + k) 0)) ∧
        (∀ idx < 5 + 5 * c, t.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside [(0x2000, 0x3640)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum v_cur hv s hpc hx8 hx9 hx18 hx19 hx20 hdig hprev
    have hj : j = 4 := by omega
    subst hj
    have hv64 : v_cur < 2 ^ 64 := lt_trans hv (by decide)
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) usBlkFin := us_sub hcode 79 13 (by decide)
    have hobl : usSymFin.res.obligs s := by
      simp only [Result.obligs, usSymFin.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc (by decide : 4 < 5)]
      exact narrAddr_valid (by omega) (by decide) (by decide)
    have hst : Steps image _ 13 22 _ := Steps.of_eq (symRun_reloc usSymFin usIndepFin hsub s hpc hobl) rfl rfl
    set t := usSymFin.res.st.toState s (usSymFin.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 92) := by
      simp only [ht, SymState.toState_pc, usSymFin.res, E.eval, BinOp.eval, CmpOp.eval, hx18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (4 + 1 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 79)) (BitVec.ofNat 64 (4 * 13))
    have ht8 : t.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [ht, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx8]
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx9]
    have ht20 : t.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [ht, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx20]
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem : MemEqOutside [(0x2000, 0x3640)] s t := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      simp only [usSymFin.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl]
      exact memEq_of_sd_fin hc (by decide : 4 < 5) addr had)
    have hnarr : ∀ k < 5, t.getMem (narrAddr (5 + 5 * c + k) + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + k) 0) := by
      intro k hk
      simp only [ht, SymState.toState_getMem, usSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, hx19, hx20, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc (by decide : 4 < 5)]
      by_cases hk4 : k = 4
      · subst hk4
        rw [if_pos rfl, rv64_remu_ofNat' v_cur 67 hv64 (by decide) (by decide)]
        have := hdig 0 (by decide); exact congrArg (BitVec.ofNat 64) (by simpa using this)
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
        exact hprev k (by omega)
    have hkeep : ∀ idx < 5 + 5 * c, t.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64) := by
      intro idx hidx
      simp only [ht, SymState.toState_getMem, usSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc (by decide : 4 < 5)]
      rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
    exact ⟨t, hst, htpc, ht8, ht9, ht20, hnarr, hkeep,
      SymState.regsPreserved usPresFin s _, hmem⟩
  | succ rem ih =>
    intro j hsum v_cur hv s hpc hx8 hx9 hx18 hx19 hx20 hdig hprev
    have hj5 : j < 5 := by omega
    have hv64 : v_cur < 2 ^ 64 := lt_trans hv (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : rem + 2 ≤ 5)) (by decide))
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) usBlkFin := us_sub hcode 79 13 (by decide)
    have hobl : usSymFin.res.obligs s := by
      simp only [Result.obligs, usSymFin.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc hj5]
      exact narrAddr_valid (by omega) (by decide) (by decide)
    have hst : Steps image _ 13 22 _ := Steps.of_eq (symRun_reloc usSymFin usIndepFin hsub s hpc hobl) rfl rfl
    set s1 := usSymFin.res.st.toState s (usSymFin.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 79) := by
      simp only [hs1, SymState.toState_pc, usSymFin.res, E.eval, BinOp.eval, CmpOp.eval, hx18]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show j + 1 < 5 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 79)) 0#64
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx9]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (j + 1) := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, BinOp.eval, hx18, bv_ofNat_add]
    have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (v_cur / 67) := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, BinOp.eval, hx19, hx20]
      exact rv64_divu_ofNat' v_cur 67 hv64 (by decide) (by decide)
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx20]
    have hregs1 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFin s _
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem1 : MemEqOutside [(0x2000, 0x3640)] s s1 := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      simp only [usSymFin.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl]
      exact memEq_of_sd_fin hc hj5 addr had)
    have hnarr1 : ∀ k < j + 1, s1.getMem (narrAddr (5 + 5 * c + k) + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + k) 0) := by
      intro k hk
      simp only [hs1, SymState.toState_getMem, usSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, hx19, hx20, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc hj5]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, rv64_remu_ofNat' v_cur 67 hv64 (by decide) (by decide)]
        have := hdig 0 (by omega); exact congrArg (BitVec.ofNat 64) (by simpa using this)
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
        exact hprev k (by omega)
    have hkeep1 : ∀ idx < 5 + 5 * c, s1.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64) := by
      intro idx hidx
      simp only [hs1, SymState.toState_getMem, usSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc hj5]
      rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
    have hv' : v_cur / 67 < 67 ^ (rem + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm, ← pow_succ']; exact hv
    have hdig' : ∀ m < rem + 1, ((v_cur / 67) / 67 ^ m) % 67 =
        (FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + (j + 1) + m) 0 := by
      intro m hm
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 67 (67 ^ m), ← pow_succ]
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hdig (m + 1) (by omega)
    obtain ⟨t, htail, htpc, ht8, ht9, ht20, hnarr, hkeepTail, hregsTail, hmemTail⟩ :=
      ih (j + 1) (by omega) (v_cur / 67) hv' s1 hs1pc hs1_8 hs1_9 hs1_18 hs1_19 hs1_20 hdig' hnarr1
    exact ⟨t, Steps.of_eq (hst.trans htail) (by omega) (by omega), htpc, ht8, ht9, ht20, hnarr,
      fun idx hidx => (hkeepTail idx hidx).trans (hkeep1 idx hidx),
      hregs1.trans hregsTail (fun _ h => h) (fun _ h => h), hmem1.trans hmemTail⟩

private theorem us_fchunk_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) :
    ∀ (rem c : Nat) (_hsum : c + (rem + 1) = 34) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 74) →
      s.getReg .x8 = BitVec.ofNat 64 c →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x20 = BitVec.ofNat 64 67 →
      ls.length = N_LIMBS → FracCodec.LimbsOK ls → LimbsAt s ls →
      FracCodec.ofLimbs ls = smallVal / (smallRadices.take (9 + 5 * c)).prod →
      (∀ idx < 5 + 5 * c, s.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) →
      ∃ t : MachineState, ∃ ls', Steps image s (376 * (rem + 1)) (643 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 95) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
        FracCodec.ofLimbs ls' = smallVal / (smallRadices.take 179).prod ∧
        (∀ idx < 175, t.getMem (narrAddr idx + 16#64) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside unpackRestRanges s t := by
  intro rem
  induction rem with
  | zero =>
    intro c hsum ls s hpc hx8 hx9 hx20 hlen hok hlimbs hof hprev
    have hc : c = 33 := by omega
    subst hc
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) usBlkFC0 := us_sub hcode 74 2 (by decide)
    have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFC0 usIndepFC0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymFC0.res.st.toState s (usSymFC0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 74) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 76) := by
      simp only [hs1, SymState.toState_pc, usSymFC0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 74)) (BitVec.ofNat 64 (4 * 2))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 33 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx9]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (67 ^ 5) := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval]; rfl
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx20]
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFC0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemFC0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    obtain ⟨t1, hdm1, ht1pc, ht1_limbs, ht1_10, hregsDm, hmemDm⟩ :=
      us_call_divModLimbs hcode hdm 76 (by decide) 0xe51ff0ef#32 (BitVec.ofNat 21 0x1ffe50)
        rfl decode_jal_76 (by decide) s1 hs1pc (67 ^ 5) (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec (by decide : 0 < 67 ^ 5) ls
    have hok' := (FracCodec.divModLimbs32_ok (by decide : 0 < 67 ^ 5) (by decide : 67 ^ 5 ≤ 2 ^ 32) hok).1
    have hlen' : (FracCodec.divModLimbs32 (67 ^ 5) ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 33 := by rw [hregsDm .x8 (by decide), hs1_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm .x9 (by decide), hs1_9]
    have ht1_20 : t1.getReg .x20 = BitVec.ofNat 64 67 := by rw [hregsDm .x20 (by decide), hs1_20]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 77)) usBlkFC1 := us_sub hcode 77 2 (by decide)
    have hst1 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFC1 usIndepFC1 hsub1 t1 ht1pc trivial) rfl rfl
    set s2 := usSymFC1.res.st.toState t1 (usSymFC1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 77) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 79) := by
      simp only [hs2, SymState.toState_pc, usSymFC1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 77)) (BitVec.ofNat 64 (4 * 2))
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 33 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_8]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 0 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval]
    have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 (FracCodec.divModLimbs32 (67 ^ 5) ls).2 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_10]
    have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_20]
    have hregs1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresFC1 t1 _
    have hmem12 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemFC1 t1 _
    have hs2_limbs : LimbsAt s2 _ := fun i hi => by
      have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmem12]; exact this
    have hv_cur : (FracCodec.divModLimbs32 (67 ^ 5) ls).2 < 67 ^ 5 := by
      rw [hqr.2]; exact Nat.mod_lt _ (by decide)
    have hdig : ∀ m < 5, ((FracCodec.divModLimbs32 (67 ^ 5) ls).2 / 67 ^ m) % 67 =
        (FracCodec.decode smallRadices smallVal).getD (9 + 5 * 33 + 0 + m) 0 := by
      intro m hm
      rw [hqr.2, hof, mod_pow_div_pow_mod _ 67 5 m (by decide) hm,
        Nat.div_div_eq_div_mul, ← smallRadices_take_prod_add (9 + 5 * 33) m (by omega)
          (fun j hj => smallRadices_getElem_hi (by omega) (by omega)),
        getD_decode_smallRadices (by omega), smallRadices_getElem_hi (by omega) (by omega)]
    obtain ⟨s3, hfin, hs3pc, hs3_8, hs3_9, hs3_20, hs3_cur, hs3_keep, hregsFin, hmemFin⟩ :=
      us_fin_loop hcode smallVal 33 (by decide) 4 0 (by decide) _ hv_cur s2 hs2pc hs2_8 hs2_9 hs2_18 hs2_19 hs2_20
        hdig (fun _ h => by omega)
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 92)) usBlkFCNext := us_sub hcode 92 3 (by decide)
    have hstN : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymFCNext usIndepFCNext hsubN s3 hs3pc trivial) rfl rfl
    set t := usSymFCNext.res.st.toState s3 (usSymFCNext.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 92) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 95) := by
      simp only [ht, SymState.toState_pc, usSymFCNext.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (33 + 1 < 34) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 92)) (BitVec.ofNat 64 (4 * 3))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymFCNext.res, RegFile.get, E.eval, hs3_9]
    have hregsN : RegsPreserved usBodyClob s3 t := SymState.regsPreserved usPresFCNext s3 _
    have hmemN : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil usMemFCNext s3 _
    have ht_limbs : LimbsAt t _ := fun i hi => by
      have := (limbsAt_of_narr_memEq hmemFin hs2_limbs) i hi
      unfold MachineState.getWord32; simp only [hmemN]; exact this
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 (67 ^ 5) ls).1 = smallVal / (smallRadices.take 179).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul,
        show 179 = (9 + 5 * 33) + 5 by decide,
        smallRadices_take_prod_add (9 + 5 * 33) 5 (by decide)
          (fun j hj => smallRadices_getElem_hi (by omega) (by omega))]
    have hnarr : ∀ idx < 175, t.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0) := by
      intro idx hidx; rw [hmemN]
      by_cases h170 : idx < 170
      · rw [hs3_keep idx h170, hmem12, hmemDm _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmem01]
        exact hprev idx h170
      · have heq := hs3_cur (idx - 170) (by omega)
        simpa [show 5 + 5 * 33 + (idx - 170) = idx by omega, show 9 + 5 * 33 + (idx - 170) = 4 + idx by omega] using heq
    have hregsAll : RegsPreserved usBodyClob s t :=
      (((hregs0.trans hregsDm (fun _ h => h) dm_sub_body).trans hregs1 (fun _ h => h) (fun _ h => h)).trans
        hregsFin (fun _ h => h) (fun _ h => h)).trans hregsN (fun _ h => h) (fun _ h => h)
    have hmem01' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmem01 a
    have hmemAll : MemEqOutside unpackRestRanges s t :=
      ((hmem01'.trans (memEq_of_limbs hmemDm)).trans
        (fun a _ => hmem12 a)).trans ((memEq_narr_to_rest hmemFin).trans (fun a _ => hmemN a))
    exact ⟨t, _, Steps.of_eq ((((hst0.trans hdm1).trans hst1).trans hfin).trans hstN) (by omega) (by omega),
      htpc, ht9, hlen', hok', ht_limbs, hof', hnarr, hregsAll, hmemAll⟩
  | succ rem ih =>
    intro c hsum ls s hpc hx8 hx9 hx20 hlen hok hlimbs hof hprev
    have hc34 : c < 34 := by omega
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) usBlkFC0 := us_sub hcode 74 2 (by decide)
    have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFC0 usIndepFC0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymFC0.res.st.toState s (usSymFC0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 74) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 76) := by
      simp only [hs1, SymState.toState_pc, usSymFC0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 74)) (BitVec.ofNat 64 (4 * 2))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx9]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (67 ^ 5) := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval]; rfl
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx20]
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFC0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemFC0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    obtain ⟨t1, hdm1, ht1pc, ht1_limbs, ht1_10, hregsDm, hmemDm⟩ :=
      us_call_divModLimbs hcode hdm 76 (by decide) 0xe51ff0ef#32 (BitVec.ofNat 21 0x1ffe50)
        rfl decode_jal_76 (by decide) s1 hs1pc (67 ^ 5) (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec (by decide : 0 < 67 ^ 5) ls
    have hok' := (FracCodec.divModLimbs32_ok (by decide : 0 < 67 ^ 5) (by decide : 67 ^ 5 ≤ 2 ^ 32) hok).1
    have hlen' : (FracCodec.divModLimbs32 (67 ^ 5) ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 c := by rw [hregsDm .x8 (by decide), hs1_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm .x9 (by decide), hs1_9]
    have ht1_20 : t1.getReg .x20 = BitVec.ofNat 64 67 := by rw [hregsDm .x20 (by decide), hs1_20]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 77)) usBlkFC1 := us_sub hcode 77 2 (by decide)
    have hst1 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFC1 usIndepFC1 hsub1 t1 ht1pc trivial) rfl rfl
    set s2 := usSymFC1.res.st.toState t1 (usSymFC1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 77) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 79) := by
      simp only [hs2, SymState.toState_pc, usSymFC1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 77)) (BitVec.ofNat 64 (4 * 2))
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_8]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 0 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval]
    have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 (FracCodec.divModLimbs32 (67 ^ 5) ls).2 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_10]
    have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_20]
    have hregs1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresFC1 t1 _
    have hmem12 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemFC1 t1 _
    have hs2_limbs : LimbsAt s2 _ := fun i hi => by
      have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmem12]; exact this
    have hv_cur : (FracCodec.divModLimbs32 (67 ^ 5) ls).2 < 67 ^ 5 := by
      rw [hqr.2]; exact Nat.mod_lt _ (by decide)
    have hdig : ∀ m < 5, ((FracCodec.divModLimbs32 (67 ^ 5) ls).2 / 67 ^ m) % 67 =
        (FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + 0 + m) 0 := by
      intro m hm
      rw [hqr.2, hof, mod_pow_div_pow_mod _ 67 5 m (by decide) hm,
        Nat.div_div_eq_div_mul, ← smallRadices_take_prod_add (9 + 5 * c) m (by omega)
          (fun j hj => smallRadices_getElem_hi (by omega) (by omega)),
        getD_decode_smallRadices (by omega), smallRadices_getElem_hi (by omega) (by omega),
        show 9 + 5 * c + m = 9 + 5 * c + 0 + m by omega]
    obtain ⟨s3, hfin, hs3pc, hs3_8, hs3_9, hs3_20, hs3_cur, hs3_keep, hregsFin, hmemFin⟩ :=
      us_fin_loop hcode smallVal c hc34 4 0 (by decide) _ hv_cur s2 hs2pc hs2_8 hs2_9 hs2_18 hs2_19 hs2_20
        hdig (fun _ h => by omega)
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 92)) usBlkFCNext := us_sub hcode 92 3 (by decide)
    have hstN : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymFCNext usIndepFCNext hsubN s3 hs3pc trivial) rfl rfl
    set s4 := usSymFCNext.res.st.toState s3 (usSymFCNext.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 92) - 0x1000#64)) with hs4
    have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 74) := by
      simp only [hs4, SymState.toState_pc, usSymFCNext.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show c + 1 < 34 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 92)) 0xffffffffffffffb8#64
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (c + 1) := by
      simp only [hs4, SymState.toState_getReg, usSymFCNext.res, RegFile.get, E.eval, BinOp.eval, hs3_8, bv_ofNat_add]
    have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs4, SymState.toState_getReg, usSymFCNext.res, RegFile.get, E.eval, hs3_9]
    have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs4, SymState.toState_getReg, usSymFCNext.res, RegFile.get, E.eval, hs3_20]
    have hregsN : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresFCNext s3 _
    have hmemN : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemFCNext s3 _
    have hs4_limbs : LimbsAt s4 _ := fun i hi => by
      have := (limbsAt_of_narr_memEq hmemFin hs2_limbs) i hi
      unfold MachineState.getWord32; simp only [hmemN]; exact this
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 (67 ^ 5) ls).1 =
        smallVal / (smallRadices.take (9 + 5 * (c + 1))).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul,
        show 9 + 5 * (c + 1) = (9 + 5 * c) + 5 by omega,
        smallRadices_take_prod_add (9 + 5 * c) 5 (by omega)
          (fun j hj => smallRadices_getElem_hi (by omega) (by omega))]
    have hnarr4 : ∀ idx < 5 + 5 * (c + 1), s4.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0) := by
      intro idx hidx; rw [hmemN]
      by_cases hprev_idx : idx < 5 + 5 * c
      · rw [hs3_keep idx hprev_idx, hmem12, hmemDm _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmem01]
        exact hprev idx hprev_idx
      · have heq := hs3_cur (idx - (5 + 5 * c)) (by omega)
        simpa [show 5 + 5 * c + (idx - (5 + 5 * c)) = idx by omega,
          show 9 + 5 * c + (idx - (5 + 5 * c)) = 4 + idx by omega] using heq
    have hregsHead : RegsPreserved usBodyClob s s4 :=
      (((hregs0.trans hregsDm (fun _ h => h) dm_sub_body).trans hregs1 (fun _ h => h) (fun _ h => h)).trans
        hregsFin (fun _ h => h) (fun _ h => h)).trans hregsN (fun _ h => h) (fun _ h => h)
    have hmem01' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmem01 a
    have hmemHead : MemEqOutside unpackRestRanges s s4 :=
      ((hmem01'.trans (memEq_of_limbs hmemDm)).trans
        (fun a _ => hmem12 a)).trans ((memEq_narr_to_rest hmemFin).trans (fun a _ => hmemN a))
    obtain ⟨t, ls', htail, htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_narr, hregsTail, hmemTail⟩ :=
      ih (c + 1) (by omega) _ s4 hs4pc hs4_8 hs4_9 hs4_20 hlen' hok' hs4_limbs hof' hnarr4
    exact ⟨t, ls', Steps.of_eq (((((hst0.trans hdm1).trans hst1).trans hfin).trans hstN).trans htail) (by omega) (by omega),
      htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_narr,
      hregsHead.trans hregsTail (fun _ h => h) (fun _ h => h), hmemHead.trans hmemTail⟩

private theorem us_frem_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) :
    ∀ (rem k : Nat) (_hsum : k + (rem + 1) = 2) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 97) →
      s.getReg .x8 = BitVec.ofNat 64 (175 + k) →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x18 = BitVec.ofNat 64 177 →
      ls.length = N_LIMBS → FracCodec.LimbsOK ls → LimbsAt s ls →
      FracCodec.ofLimbs ls = smallVal / (smallRadices.take (179 + k)).prod →
      (∀ idx < 175 + k, s.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) →
      ∃ t : MachineState, ∃ ls', Steps image s (311 * (rem + 1)) (533 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 105) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
        FracCodec.ofLimbs ls' = smallVal / smallRadices.prod ∧
        (∀ idx < 177, t.getMem (narrAddr idx + 16#64) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside unpackRestRanges s t := by
  intro rem
  induction rem with
  | zero =>
    intro k hsum ls s hpc hx8 hx9 hx18 hlen hok hlimbs hof hprev
    have hk : k = 1 := by omega
    subst hk
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 97)) usBlkFR0 := us_sub hcode 97 1 (by decide)
    have hst0 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFR0 usIndepFR0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymFR0.res.st.toState s (usSymFR0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 97) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 98) := by
      simp only [hs1, SymState.toState_pc, usSymFR0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 97)) (BitVec.ofNat 64 (4 * 1))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 176 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx9]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 177 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx18]
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFR0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemFR0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    obtain ⟨t1, hdm, ht1pc, ht1_limbs, ht1_10, hregsDm, hmemDm⟩ :=
      us_call_divModLimbs hcode hdm 98 (by decide) 0xdf9ff0ef#32 (BitVec.ofNat 21 0x1ffdf8)
        rfl decode_jal_98 (by decide) s1 hs1pc 67 (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec (by decide : 0 < 67) ls
    have hok' := (FracCodec.divModLimbs32_ok (by decide : 0 < 67) (by decide : 67 ≤ 2 ^ 32) hok).1
    have hlen' : (FracCodec.divModLimbs32 67 ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 176 := by rw [hregsDm .x8 (by decide), hs1_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm .x9 (by decide), hs1_9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregsDm .x18 (by decide), hs1_18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) usBlkFR1 := us_sub hcode 99 6 (by decide)
    have hobl1 : usSymFR1.res.obligs t1 := by
      simp only [Result.obligs, usSymFR1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        ht1_8, h5, narr16_addr_eq (by decide : 176 < 177)]
      exact narrAddr_valid (by decide) (by decide) (by decide)
    have hst1 : Steps image _ 6 6 _ := Steps.of_eq (symRun_reloc usSymFR1 usIndepFR1 hsub1 t1 ht1pc hobl1) rfl rfl
    set t := usSymFR1.res.st.toState t1 (usSymFR1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 99) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 105) := by
      simp only [ht, SymState.toState_pc, usSymFR1.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (176 + 1 < 177) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 99)) (BitVec.ofNat 64 (4 * 6))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymFR1.res, RegFile.get, E.eval, ht1_9]
    have hregs1 : RegsPreserved usBodyClob t1 t := SymState.regsPreserved usPresFR1 t1 _
    have hmem1 : MemEqOutside [(0x2000, 0x3640)] t1 t := SymState.memEqOutside t1 _ (by
      intro kv hkv addr had
      simp only [usSymFR1.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, ht1_8, h5]
      exact memEq_of_sd_narr (by decide : 176 < 177) addr had)
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have ht_limbs : LimbsAt t _ := limbsAt_of_narr_memEq hmem1 ht1_limbs
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 67 ls).1 = smallVal / smallRadices.prod := by
      have h180 : 179 + 1 = 180 := rfl
      rw [hqr.1, hof, Nat.div_div_eq_div_mul, h180,
        ← smallRadices_getElem_hi (by decide : 9 ≤ 180) (by decide : 180 < 181),
        ← smallRadices_take_prod_succ (i := 180) (by decide),
        List.take_of_length_le (by rw [smallRadices_len])]
    have hnarr : ∀ idx < 177, t.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0) := by
      intro idx hidx
      simp only [ht, SymState.toState_getMem, usSymFR1.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ht1_8, h5, narr16_addr_eq (by decide : 176 < 177)]
      by_cases h176 : idx = 176
      · subst h176
        rw [if_pos rfl, ht1_10, hqr.2, hof, getD_decode_smallRadices (by decide : 180 < 181),
          smallRadices_getElem_hi (by decide) (by decide)]
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by decide) (by decide)]; omega))]
        rw [hmemDm _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmem01]
        exact hprev idx (by omega)
    exact ⟨t, _, Steps.of_eq ((hst0.trans hdm).trans hst1) (by omega) (by omega), htpc, ht9,
      hlen', hok', ht_limbs, hof', hnarr,
      (hregs0.trans hregsDm (fun _ h => h) dm_sub_body).trans hregs1 (fun _ h => h) (fun _ h => h),
      (by
        have hmem01' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmem01 a
        exact (hmem01'.trans (memEq_of_limbs hmemDm)).trans (memEq_narr_to_rest hmem1))⟩
  | succ rem ih =>
    intro k hsum ls s hpc hx8 hx9 hx18 hlen hok hlimbs hof hprev
    have hk0 : k = 0 := by omega
    subst hk0
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 97)) usBlkFR0 := us_sub hcode 97 1 (by decide)
    have hst0 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFR0 usIndepFR0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymFR0.res.st.toState s (usSymFR0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 97) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 98) := by
      simp only [hs1, SymState.toState_pc, usSymFR0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 97)) (BitVec.ofNat 64 (4 * 1))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 175 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx9]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 177 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx18]
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFR0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemFR0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    obtain ⟨t1, hdm, ht1pc, ht1_limbs, ht1_10, hregsDm, hmemDm⟩ :=
      us_call_divModLimbs hcode hdm 98 (by decide) 0xdf9ff0ef#32 (BitVec.ofNat 21 0x1ffdf8)
        rfl decode_jal_98 (by decide) s1 hs1pc 67 (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec (by decide : 0 < 67) ls
    have hok' := (FracCodec.divModLimbs32_ok (by decide : 0 < 67) (by decide : 67 ≤ 2 ^ 32) hok).1
    have hlen' : (FracCodec.divModLimbs32 67 ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 175 := by rw [hregsDm .x8 (by decide), hs1_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm .x9 (by decide), hs1_9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregsDm .x18 (by decide), hs1_18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) usBlkFR1 := us_sub hcode 99 6 (by decide)
    have hobl1 : usSymFR1.res.obligs t1 := by
      simp only [Result.obligs, usSymFR1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        ht1_8, h5, narr16_addr_eq (by decide : 175 < 177)]
      exact narrAddr_valid (by decide) (by decide) (by decide)
    have hst1 : Steps image _ 6 6 _ := Steps.of_eq (symRun_reloc usSymFR1 usIndepFR1 hsub1 t1 ht1pc hobl1) rfl rfl
    set s2 := usSymFR1.res.st.toState t1 (usSymFR1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 99) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 97) := by
      simp only [hs2, SymState.toState_pc, usSymFR1.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show 175 + 1 < 177 by decide, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 99)) 0xfffffffffffffff8#64
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 (175 + 1) := by
      simp only [hs2, SymState.toState_getReg, usSymFR1.res, RegFile.get, E.eval, BinOp.eval, ht1_8, bv_ofNat_add]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymFR1.res, RegFile.get, E.eval, ht1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 177 := by
      simp only [hs2, SymState.toState_getReg, usSymFR1.res, RegFile.get, E.eval, ht1_18]
    have hregs1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresFR1 t1 _
    have hmem1 : MemEqOutside [(0x2000, 0x3640)] t1 s2 := SymState.memEqOutside t1 _ (by
      intro kv hkv addr had
      simp only [usSymFR1.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, ht1_8, h5]
      exact memEq_of_sd_narr (by decide : 175 < 177) addr had)
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hs2_limbs : LimbsAt s2 _ := limbsAt_of_narr_memEq hmem1 ht1_limbs
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 67 ls).1 = smallVal / (smallRadices.take (179 + 1)).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul, Nat.add_zero 179,
        ← smallRadices_getElem_hi (by decide : 9 ≤ 179) (by decide : 179 < 181),
        ← smallRadices_take_prod_succ (i := 179) (by decide)]
    have hnarr2 : ∀ idx < 175 + 1, s2.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0) := by
      intro idx hidx
      simp only [hs2, SymState.toState_getMem, usSymFR1.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ht1_8, h5, narr16_addr_eq (by decide : 175 < 177)]
      by_cases h175 : idx = 175
      · subst h175
        rw [if_pos rfl, ht1_10, hqr.2, hof, getD_decode_smallRadices (by decide : 179 < 181),
          smallRadices_getElem_hi (by decide) (by decide)]
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by decide) (by decide)]; omega))]
        rw [hmemDm _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmem01]
        exact hprev idx (by omega)
    have hrem_zero : rem = 0 := by omega
    subst hrem_zero
    obtain ⟨t, ls', htail, htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_narr, hregsTail, hmemTail⟩ :=
      ih 1 (by decide) _ s2 hs2pc hs2_8 hs2_9 hs2_18 hlen' hok' hs2_limbs hof' hnarr2
    have hregsHead : RegsPreserved usBodyClob s s2 :=
      (hregs0.trans hregsDm (fun _ h => h) dm_sub_body).trans hregs1 (fun _ h => h) (fun _ h => h)
    have hmem01' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmem01 a
    have hmemHead : MemEqOutside unpackRestRanges s s2 :=
      (hmem01'.trans (memEq_of_limbs hmemDm)).trans (memEq_narr_to_rest hmem1)
    exact ⟨t, ls', Steps.of_eq (((hst0.trans hdm).trans hst1).trans htail) (by omega) (by omega),
      htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_narr,
      hregsHead.trans hregsTail (fun _ h => h) (fun _ h => h), hmemHead.trans hmemTail⟩

private theorem us_stage4 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) (ls : List Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 74))
    (hx8 : s.getReg .x8 = 0#64) (hx9 : s.getReg .x9 = BitVec.ofNat 64 1161) (hx20 : s.getReg .x20 = BitVec.ofNat 64 67)
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (hof : FracCodec.ofLimbs ls = smallVal / (smallRadices.take 9).prod)
    (hprev : ∀ idx < 5, s.getMem (narrAddr idx + 16#64) =
      BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) :
    ∃ t : MachineState, ∃ ls', Steps image s 13408 22930 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 105) ∧
      t.getReg .x9 = BitVec.ofNat 64 1161 ∧
      ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = smallVal / smallRadices.prod ∧
      (∀ idx < 177, t.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside unpackRestRanges s t := by
  obtain ⟨u, ls1, hfc, hupc, hu9, hlen1, hok1, hu_limbs, hu_of, hu_narr, hregsFC, hmemFC⟩ :=
    us_fchunk_loop hcode hdm smallVal 33 0 (by decide) ls s hpc hx8 hx9 hx20 hlen hok hlimbs hof hprev
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 95)) usBlkFRInit := us_sub hcode 95 2 (by decide)
  have hstI : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFRInit usIndepFRInit hsubI u hupc trivial) rfl rfl
  set s1 := usSymFRInit.res.st.toState u (usSymFRInit.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 95) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 97) := by
    simp only [hs1, SymState.toState_pc, usSymFRInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 95)) (BitVec.ofNat 64 (4 * 2))
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 175 := by
    simp only [hs1, SymState.toState_getReg, usSymFRInit.res, RegFile.get, E.eval]
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, usSymFRInit.res, RegFile.get, E.eval, hu9]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs1, SymState.toState_getReg, usSymFRInit.res, RegFile.get, E.eval]
  have hregsI : RegsPreserved usBodyClob u s1 := SymState.regsPreserved usPresFRInit u _
  have hmemI : ∀ a, s1.getMem a = u.getMem a := SymState.memEq_of_nil usMemFRInit u _
  have hs1_limbs : LimbsAt s1 ls1 := fun i hi => by
    have := hu_limbs i hi; unfold MachineState.getWord32; simp only [hmemI]; exact this
  obtain ⟨t, ls', hfr, htpc, ht9, hlen', hok', ht_limbs, ht_of, ht_narr, hregsFR, hmemFR⟩ :=
    us_frem_loop hcode hdm smallVal 1 0 (by decide) ls1 s1 hs1pc hs1_8 hs1_9 hs1_18
      hlen1 hok1 hs1_limbs hu_of (fun idx hidx => by rw [hmemI]; exact hu_narr idx hidx)
  exact ⟨t, ls', Steps.of_eq ((hfc.trans hstI).trans hfr) (by omega) (by omega),
    htpc, ht9, hlen', hok', ht_limbs, ht_of, ht_narr,
    (hregsFC.trans hregsI (fun _ h => h) (fun _ h => h)).trans hregsFR (fun _ h => h) (fun _ h => h),
    (hmemFC.trans (fun a _ => hmemI a)).trans hmemFR⟩

/-! ### Stage 5 (`us_zchk`): zero check on `LIMBS[0..36]` -/

private theorem us_zchk_pass {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode) (ls : List Nat)
    (_hlen : ls.length = N_LIMBS) (hzero : ∀ j < 37, ls.getD j 0 = 0) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 37) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 109) →
      s.getReg .x5 = limbA i →
      s.getReg .x6 = limbA 37 →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      LimbsAt s ls →
      ∃ t : MachineState, Steps image s (4 * (rem + 1)) (4 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 113) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        RegsPreserved usBodyClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum s hpc hx5 hx6 hx9 hlimbs
    have hi : i = 36 := by omega
    subst hi
    have hlwu_f : fetch image s = some (.base (.LWU .x7 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 109 0x0002e383#32 rfl s hpc, decode_lwu_t2_t0]
    have hlwu_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by decide)
    have hst0 := Steps.of_lwu hlwu_f hlwu_v
    set s1 := (s.setReg .x7 ((s.getWord32 (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 110) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_7 : s1.getReg .x7 = 0#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      · have hw0 : (s.getWord32 (limbA 36)).toNat = 0 := by
          rw [hlimbs 36 (by unfold N_LIMBS SMALL_LIMBS; decide)]; exact hzero 36 (by decide)
        rw [← beq_iff_eq, bv32_zeroExtend_eq_zero_iff, hw0]; rfl
      · decide
    have hs1_5 : s1.getReg .x5 = limbA 36 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
    have hs1_6 : s1.getReg .x6 = limbA 37 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx9]
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := us_sub hcode 110 1 (by decide)
    have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
    set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 111) := by
      simp only [hs2, SymState.toState_pc, usSymZBr.res, E.eval, CmpOp.eval, hs1_7]
      norm_num; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 1))
    have hs2_5 : s2.getReg .x5 = limbA 36 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_5]
    have hs2_6 : s2.getReg .x6 = limbA 37 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_6]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_9]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) usBlkZNext := us_sub hcode 111 2 (by decide)
    have hst2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymZNext usIndepZNext hsubN s2 hs2pc trivial) rfl rfl
    set t := usSymZNext.res.st.toState s2 (usSymZNext.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 111) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 113) := by
      simp only [ht, SymState.toState_pc, usSymZNext.res, E.eval, BinOp.eval, CmpOp.eval, hs2_5, hs2_6]
      have hult : BitVec.ult (limbA 36 + 4#64) (limbA 37) = false := by
        unfold BitVec.ult; rw [BitVec.toNat_add, limbA_toNat (by decide), limbA_toNat (by decide)]; decide
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 111)) (BitVec.ofNat 64 (4 * 2))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, hs2_9]
    have hregs0 : RegsPreserved usBodyClob s s1 := fun r hr => by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [usBodyClob, h]))]
    have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
    have hregs2 : RegsPreserved usBodyClob s2 t := SymState.regsPreserved usPresZNext s2 _
    have hmem0 : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
    have hmem2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil usMemZNext s2 _
    exact ⟨t, Steps.of_eq ((hst0.trans hst1).trans hst2) (by omega) (by omega), htpc, ht9,
      (hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmem2 a, hmem1 a, hmem0 a]⟩
  | succ rem ih =>
    intro i hsum s hpc hx5 hx6 hx9 hlimbs
    have hi37 : i < 37 := by omega
    have hlwu_f : fetch image s = some (.base (.LWU .x7 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 109 0x0002e383#32 rfl s hpc, decode_lwu_t2_t0]
    have hlwu_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by omega)
    have hst0 := Steps.of_lwu hlwu_f hlwu_v
    set s1 := (s.setReg .x7 ((s.getWord32 (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 110) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_7 : s1.getReg .x7 = 0#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      · have hw0 : (s.getWord32 (limbA i)).toNat = 0 := by
          rw [hlimbs i (by unfold N_LIMBS SMALL_LIMBS; omega)]; exact hzero i hi37
        rw [← beq_iff_eq, bv32_zeroExtend_eq_zero_iff, hw0]; rfl
      · decide
    have hs1_5 : s1.getReg .x5 = limbA i := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
    have hs1_6 : s1.getReg .x6 = limbA 37 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx9]
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := us_sub hcode 110 1 (by decide)
    have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
    set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 111) := by
      simp only [hs2, SymState.toState_pc, usSymZBr.res, E.eval, CmpOp.eval, hs1_7]
      norm_num; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 1))
    have hs2_5 : s2.getReg .x5 = limbA i := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_5]
    have hs2_6 : s2.getReg .x6 = limbA 37 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_6]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_9]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) usBlkZNext := us_sub hcode 111 2 (by decide)
    have hst2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymZNext usIndepZNext hsubN s2 hs2pc trivial) rfl rfl
    set s3 := usSymZNext.res.st.toState s2 (usSymZNext.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 111) - 0x1000#64)) with hs3
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 109) := by
      simp only [hs3, SymState.toState_pc, usSymZNext.res, E.eval, BinOp.eval, CmpOp.eval, hs2_5, hs2_6]
      have hult : BitVec.ult (limbA i + 4#64) (limbA 37) = true := by
        unfold BitVec.ult; rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by decide)]
        simp; omega
      rw [hult]; simp only [↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 111)) 0xfffffffffffffff8#64
    have hs3_5 : s3.getReg .x5 = limbA (i + 1) := by
      simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, BinOp.eval, hs2_5]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by omega)]; simp; omega
    have hs3_6 : s3.getReg .x6 = limbA 37 := by
      simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, hs2_6]
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, hs2_9]
    have hregs0 : RegsPreserved usBodyClob s s1 := fun r hr => by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [usBodyClob, h]))]
    have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
    have hregs2 : RegsPreserved usBodyClob s2 s3 := SymState.regsPreserved usPresZNext s2 _
    have hmem0 : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemZNext s2 _
    have hs3_limbs : LimbsAt s3 ls := fun j hj => by
      have := hlimbs j hj; unfold MachineState.getWord32; simp only [hmem2, hmem1, hmem0]; exact this
    obtain ⟨t, htail, htpc, ht9, hregsTail, hmemTail⟩ :=
      ih (i + 1) (by omega) s3 hs3pc hs3_5 hs3_6 hs3_9 hs3_limbs
    exact ⟨t, Steps.of_eq (((hst0.trans hst1).trans hst2).trans htail) (by omega) (by omega),
      htpc, ht9,
      ((hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregsTail (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemTail a, hmem2 a, hmem1 a, hmem0 a]⟩

private theorem us_zchk_fail {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode) (ls : List Nat) (_hlen : ls.length = N_LIMBS) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 37) (_hne : ∃ j, i ≤ j ∧ j < 37 ∧ ls.getD j 0 ≠ 0) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 109) →
      s.getReg .x5 = limbA i →
      s.getReg .x6 = limbA 37 →
      LimbsAt s ls →
      ∃ t : MachineState, ∃ k, k ≤ 4 * rem + 3 ∧ Steps image s k k t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 171) ∧
        t.getReg .x10 = 1#64 ∧
        RegsPreserved usBodyClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum hne s hpc hx5 hx6 hlimbs
    have hi : i = 36 := by omega
    subst hi
    obtain ⟨j, hj1, hj2, hjne⟩ := hne
    have hj36 : j = 36 := by omega
    subst hj36
    have hlwu_f : fetch image s = some (.base (.LWU .x7 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 109 0x0002e383#32 rfl s hpc, decode_lwu_t2_t0]
    have hlwu_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by decide)
    have hst0 := Steps.of_lwu hlwu_f hlwu_v
    set s1 := (s.setReg .x7 ((s.getWord32 (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 110) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_ne0 : (s1.getReg .x7 != 0#64) = true := by
      rw [bne_iff_ne]; intro heq
      have hb : ((s1.getReg .x7) == 0#64) = true := beq_iff_eq.mpr heq
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] at hb
      · rw [bv32_zeroExtend_eq_zero_iff, hlimbs 36 (by unfold N_LIMBS SMALL_LIMBS; decide)] at hb
        exact absurd (decide_eq_true_eq.mp hb) hjne
      · decide
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := us_sub hcode 110 1 (by decide)
    have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
    set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 170) := by
      rw [hs2]; dsimp only [SymState.toState_pc, usSymZBr.res]
      rw [show E.eval s1 (E.ite CmpOp.ne (.reg .x7) (.c 0#64) (.c 4336#64) (.c 4100#64)) = 4336#64 from by
        simp only [E.eval, CmpOp.eval, hs1_ne0, ↓reduceIte]]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 60))
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) usBlkFail := us_sub hcode 170 1 (by decide)
    have hst2 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFail usIndepFail hsubF s2 hs2pc trivial) rfl rfl
    set t := usSymFail.res.st.toState s2 (usSymFail.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 170) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 171) := by
      simp only [ht, SymState.toState_pc, usSymFail.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 170)) (BitVec.ofNat 64 (4 * 1))
    have ht10 : t.getReg .x10 = 1#64 := by
      simp only [ht, SymState.toState_getReg, usSymFail.res, RegFile.get, E.eval]
    have hregs0 : RegsPreserved usBodyClob s s1 := fun r hr => by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [usBodyClob, h]))]
    have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
    have hregs2 : RegsPreserved usBodyClob s2 t := SymState.regsPreserved usPresFail s2 _
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
    have hmem2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil usMemFail s2 _
    exact ⟨t, 3, by decide, Steps.of_eq ((hst0.trans hst1).trans hst2) (by omega) (by omega),
      htpc, ht10, (hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmem2 a, hmem1 a]; rfl⟩
  | succ rem ih =>
    intro i hsum hne s hpc hx5 hx6 hlimbs
    have hi37 : i < 37 := by omega
    have hlwu_f : fetch image s = some (.base (.LWU .x7 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 109 0x0002e383#32 rfl s hpc, decode_lwu_t2_t0]
    have hlwu_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by omega)
    have hst0 := Steps.of_lwu hlwu_f hlwu_v
    set s1 := (s.setReg .x7 ((s.getWord32 (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 110) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_5 : s1.getReg .x5 = limbA i := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
    have hs1_6 : s1.getReg .x6 = limbA 37 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hregs0 : RegsPreserved usBodyClob s s1 := fun r hr => by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [usBodyClob, h]))]
    by_cases hiz : ls.getD i 0 = 0
    · have hs1_7 : s1.getReg .x7 = 0#64 := by
        rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
          show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        · rw [← beq_iff_eq, bv32_zeroExtend_eq_zero_iff, hlimbs i (by unfold N_LIMBS SMALL_LIMBS; omega), hiz]; rfl
        · decide
      have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := us_sub hcode 110 1 (by decide)
      have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
      set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
      have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 111) := by
        simp only [hs2, SymState.toState_pc, usSymZBr.res, E.eval, CmpOp.eval, hs1_7]
        norm_num; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 1))
      have hs2_5 : s2.getReg .x5 = limbA i := by
        simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_5]
      have hs2_6 : s2.getReg .x6 = limbA 37 := by
        simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_6]
      have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) usBlkZNext := us_sub hcode 111 2 (by decide)
      have hst2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymZNext usIndepZNext hsubN s2 hs2pc trivial) rfl rfl
      set s3 := usSymZNext.res.st.toState s2 (usSymZNext.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 111) - 0x1000#64)) with hs3
      have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 109) := by
        simp only [hs3, SymState.toState_pc, usSymZNext.res, E.eval, BinOp.eval, CmpOp.eval, hs2_5, hs2_6]
        have hult : BitVec.ult (limbA i + 4#64) (limbA 37) = true := by
          unfold BitVec.ult; rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by decide)]
          simp; omega
        rw [hult]; simp only [↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 111)) 0xfffffffffffffff8#64
      have hs3_5 : s3.getReg .x5 = limbA (i + 1) := by
        simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, BinOp.eval, hs2_5]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by omega)]; simp; omega
      have hs3_6 : s3.getReg .x6 = limbA 37 := by
        simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, hs2_6]
      have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
      have hregs2 : RegsPreserved usBodyClob s2 s3 := SymState.regsPreserved usPresZNext s2 _
      have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
      have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemZNext s2 _
      have hs3_limbs : LimbsAt s3 ls := fun k hk => by
        have := hlimbs k hk; unfold MachineState.getWord32; simp only [hmem2, hmem1]; exact this
      obtain ⟨j, hj1, hj2, hjne⟩ := hne
      have hne' : ∃ j, i + 1 ≤ j ∧ j < 37 ∧ ls.getD j 0 ≠ 0 := ⟨j,
        (if heq : j = i then False.elim (hjne (heq ▸ hiz)) else (by omega)), hj2, hjne⟩
      obtain ⟨t, ktail, hktail, htail, htpc, ht10, hregsTail, hmemTail⟩ :=
        ih (i + 1) (by omega) hne' s3 hs3pc hs3_5 hs3_6 hs3_limbs
      exact ⟨t, 4 + ktail, by omega, Steps.of_eq (((hst0.trans hst1).trans hst2).trans htail) (by omega) (by omega),
        htpc, ht10,
        ((hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
          hregsTail (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemTail a, hmem2 a, hmem1 a]; rfl⟩
    · have hs1_ne0 : (s1.getReg .x7 != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have hb : ((s1.getReg .x7) == 0#64) = true := beq_iff_eq.mpr heq
        rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
          show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] at hb
        · rw [bv32_zeroExtend_eq_zero_iff, hlimbs i (by unfold N_LIMBS SMALL_LIMBS; omega)] at hb
          exact absurd (decide_eq_true_eq.mp hb) hiz
        · decide
      have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := us_sub hcode 110 1 (by decide)
      have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
      set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
      have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 170) := by
        rw [hs2]; dsimp only [SymState.toState_pc, usSymZBr.res]
        rw [show E.eval s1 (E.ite CmpOp.ne (.reg .x7) (.c 0#64) (.c 4336#64) (.c 4100#64)) = 4336#64 from by
          simp only [E.eval, CmpOp.eval, hs1_ne0, ↓reduceIte]]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 60))
      have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) usBlkFail := us_sub hcode 170 1 (by decide)
      have hst2 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFail usIndepFail hsubF s2 hs2pc trivial) rfl rfl
      set t := usSymFail.res.st.toState s2 (usSymFail.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 170) - 0x1000#64)) with ht
      have htpc : t.pc = base + BitVec.ofNat 64 (4 * 171) := by
        simp only [ht, SymState.toState_pc, usSymFail.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 170)) (BitVec.ofNat 64 (4 * 1))
      have ht10 : t.getReg .x10 = 1#64 := by
        simp only [ht, SymState.toState_getReg, usSymFail.res, RegFile.get, E.eval]
      have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
      have hregs2 : RegsPreserved usBodyClob s2 t := SymState.regsPreserved usPresFail s2 _
      have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
      have hmem2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil usMemFail s2 _
      exact ⟨t, 3, by omega, Steps.of_eq ((hst0.trans hst1).trans hst2) (by omega) (by omega),
        htpc, ht10,
        (hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmem2 a, hmem1 a]; rfl⟩

/-! ### Stage 6 (`R97`), Stage 7 (`us_rlo`), and Stage 8 (`pad` + return) -/

private theorem r97_nodeAt_regs (sig : Bytes S_BYTES) (lo0 lo1 : Word)
    (h0 : ∀ j < 64, lo0.getLsbD j = sig.getLsbD (1161 + j))
    (h1 : ∀ j < 64, lo1.getLsbD j = (decide (j < 33) && sig.getLsbD (1225 + j))) :
    let r : RVal := sig.extractLsb' 1161 97
    nodeLo0 (r.zeroExtend 129) = lo0 ∧
    nodeLo1 (r.zeroExtend 129) = lo1 ∧
    BitVec.ofNat 64 (nodeHiBit (r.zeroExtend 129)) = 0#64 := by
  intro r
  have hrlt : (r.zeroExtend 129).toNat < 2 ^ 97 := by
    change (BitVec.setWidth 129 r).toNat < 2 ^ 97
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans r.isLt (by decide))]; exact r.isLt
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [h0 j hj]; unfold nodeLo0
    change (BitVec.extractLsb' 0 64 (BitVec.setWidth 129 r)).getLsbD j = _
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    simp [hj, show j < 129 by omega, show j < 97 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [h1 j hj]; unfold nodeLo1
    change (BitVec.extractLsb' 64 64 (BitVec.setWidth 129 r)).getLsbD j = _
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    simp [hj, show 64 + j < 129 by omega]
    by_cases hj33 : j < 33 <;> simp [hj33, show 64 + j < 97 ↔ j < 33 by omega,
      show 1161 + (64 + j) = 1225 + j by omega]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeHiBit_eq_div, Nat.div_eq_of_lt (lt_trans hrlt (by decide))]

private theorem memEval_nil {s : MachineState} {a : Word} : memEval s [] a = s.getMem a := rfl

private theorem memEval_cons_eq {s : MachineState} {k : Addr} {v : E} {ws : SymMem} {a : Word}
    (h : a = k.eval s) : memEval s ((k, v) :: ws) a = v.eval s := if_pos h

private theorem memEval_cons_ne {s : MachineState} {k : Addr} {v : E} {ws : SymMem} {a : Word}
    (h : a ≠ k.eval s) : memEval s ((k, v) :: ws) a = memEval s ws a := if_neg h

private theorem us_stage6 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 113))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 1161)
    (hmem0 : MemEqOutside unpackBodyRanges s0 s) :
    ∃ t : MachineState, ∃ k, k ≤ 52 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 131) ∧
      t.getReg .x8 = 0#64 ∧
      t.getReg .x9 = BitVec.ofNat 64 1258 ∧
      t.getReg .x18 = BitVec.ofNat 64 177 ∧
      NarrAt t TOTAL_NODES (((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' 1161 97).zeroExtend 129) ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside unpackBodyRanges s t ∧
      (∀ idx < 177, t.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64)) ∧
      (∀ l : Fin D_LAYERS, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) =
        s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val))) := by
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 113)) usBlkR97A := us_sub hcode 113 2 (by decide)
  have hstA : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymR97A usIndepR97A hsubA s hpc trivial) rfl rfl
  set s1 := usSymR97A.res.st.toState s (usSymR97A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 113) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 115) := by
    simp only [hs1, SymState.toState_pc, usSymR97A.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 113)) (BitVec.ofNat 64 (4 * 2))
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, usSymR97A.res, RegFile.get, E.eval, hx9]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, usSymR97A.res, RegFile.get, E.eval, hx9]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hs1, SymState.toState_getReg, usSymR97A.res, RegFile.get, E.eval]
  have hregsA : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresR97A s _
  have hmemA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemR97A s _
  obtain ⟨t1, k1, hk1, hgb1, ht1pc, ht1bits, hregs1, hmem1⟩ :=
    us_call_getBits hcode hgb 115 (by decide) 0xdf1ff0ef#32 (BitVec.ofNat 21 0x1ffdf0)
      rfl decode_jal_115 (by decide) s1 hs1pc 1161 64 (by decide) (by decide) (by decide) hs1_10 hs1_11
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregs1 .x9 (by decide), hs1_9]
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 116)) usBlkR97B := us_sub hcode 116 6 (by decide)
  have hoblB : usSymR97B.res.obligs t1 := trivial
  have hstB : Steps image _ 6 6 _ := Steps.of_eq (symRun_reloc usSymR97B usIndepR97B hsubB t1 ht1pc hoblB) rfl rfl
  set s2 := usSymR97B.res.st.toState t1 (usSymR97B.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 116) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 122) := by
    simp only [hs2, SymState.toState_pc, usSymR97B.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 116)) (BitVec.ofNat 64 (4 * 6))
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1225 := by
    simp only [hs2, SymState.toState_getReg, usSymR97B.res, RegFile.get, E.eval, BinOp.eval, ht1_9, bv_ofNat_add]
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 1225 := by
    simp only [hs2, SymState.toState_getReg, usSymR97B.res, RegFile.get, E.eval, BinOp.eval, ht1_9, bv_ofNat_add]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 33 := by
    simp only [hs2, SymState.toState_getReg, usSymR97B.res, RegFile.get, E.eval]
  have hregsB : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresR97B t1 _
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
  have hmemB : MemEqOutside unpackBodyRanges t1 s2 := SymState.memEqOutside t1 _ (by
    intro kv hkv addr had
    simp only [usSymR97B.res, List.mem_singleton] at hkv
    subst hkv; simp only [Addr.eval]
    have h1 := had (0x2000, 0x3640) (by simp [unpackBodyRanges])
    exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega))
  obtain ⟨t2, k2, hk2, hgb2, ht2pc, ht2bits, hregs2, hmem2⟩ :=
    us_call_getBits hcode hgb 122 (by decide) 0xdd5ff0ef#32 (BitVec.ofNat 21 0x1ffdd4)
      rfl decode_jal_122 (by decide) s2 hs2pc 1225 33 (by decide) (by decide) (by decide) hs2_10 hs2_11
  have ht2_9 : t2.getReg .x9 = BitVec.ofNat 64 1225 := by rw [hregs2 .x9 (by decide), hs2_9]
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 123)) usBlkR97C := us_sub hcode 123 8 (by decide)
  have hoblC : usSymR97C.res.obligs t2 := trivial
  have hstC : Steps image _ 8 8 _ := Steps.of_eq (symRun_reloc usSymR97C usIndepR97C hsubC t2 ht2pc hoblC) rfl rfl
  set t := usSymR97C.res.st.toState t2 (usSymR97C.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 123) - 0x1000#64)) with ht
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * 131) := by
    simp only [ht, SymState.toState_pc, usSymR97C.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 123)) (BitVec.ofNat 64 (4 * 8))
  have ht8 : t.getReg .x8 = 0#64 := by simp only [ht, SymState.toState_getReg, usSymR97C.res, RegFile.get, E.eval]
  have ht9 : t.getReg .x9 = BitVec.ofNat 64 1258 := by
    simp only [ht, SymState.toState_getReg, usSymR97C.res, RegFile.get, E.eval, BinOp.eval, ht2_9, bv_ofNat_add]
  have ht18 : t.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [ht, SymState.toState_getReg, usSymR97C.res, RegFile.get, E.eval]
  have hregsC : RegsPreserved usBodyClob t2 t := SymState.regsPreserved usPresR97C t2 _
  have hmemC : MemEqOutside unpackBodyRanges t2 t := SymState.memEqOutside t2 _ (by
    intro kv hkv addr had
    have h1 := had (0x2000, 0x3640) (by simp [unpackBodyRanges])
    simp only [usSymR97C.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
  have hmemA' : MemEqOutside unpackBodyRanges s s1 := fun a _ => hmemA a
  have hmemAll : MemEqOutside unpackBodyRanges s t :=
    (((hmemA'.trans (fun a _ => hmem1 a)).trans hmemB).trans (fun a _ => hmem2 a)).trans hmemC
  have hn0 : ∀ j < 64, (t1.getReg .x12).getLsbD j = (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD (1161 + j) := by
    intro j hj; rw [ht1bits j hj, readBuffer_sig_getLsbD s0 (by unfold S_BYTES; omega)]
    simp only [hj, decide_true, Bool.true_and]
    exact memEq_sigBit (hmem0.trans hmemA') (by unfold S_BYTES; omega)
  have hn1 : ∀ j < 64, (t2.getReg .x12).getLsbD j = (decide (j < 33) && (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD (1225 + j)) := by
    intro j hj; rw [ht2bits j hj]; by_cases hj33 : j < 33
    · simp only [hj33, decide_true, Bool.true_and]
      rw [readBuffer_sig_getLsbD s0 (by unfold S_BYTES; omega)]
      exact memEq_sigBit ((hmem0.trans hmemA').trans ((MemEqOutside.trans (fun a _ => hmem1 a) hmemB)))
        (by unfold S_BYTES; omega)
    · simp [hj33]
  have ⟨e0, e1, e2⟩ := r97_nodeAt_regs (readBuffer s0 LAYOUT_SIG S_BYTES) (t1.getReg .x12) (t2.getReg .x12) hn0 hn1
  have hnarr177 : NarrAt t TOTAL_NODES (((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' 1161 97).zeroExtend 129) := by
    unfold NarrAt NodeAt TOTAL_NODES narrAddr; norm_num
    refine ⟨?_, ?_, ?_⟩
    · simp only [ht, SymState.toState_getMem, usSymR97C.res]
      rw [memEval_cons_ne (by simp only [Addr.eval]; decide),
        memEval_cons_ne (by simp only [Addr.eval]; decide),
        memEval_cons_ne (by simp only [Addr.eval]; decide), memEval_nil, hmem2]
      simp only [hs2, SymState.toState_getMem, usSymR97B.res]
      rw [memEval_cons_eq (by simp only [Addr.eval])]
      simp only [E.eval]; exact e0.symm
    · simp only [ht, SymState.toState_getMem, usSymR97C.res]
      rw [memEval_cons_ne (by simp only [Addr.eval]; decide),
        memEval_cons_ne (by simp only [Addr.eval]; decide),
        memEval_cons_eq (by simp only [Addr.eval]; decide)]
      simp only [E.eval]; exact e1.symm
    · simp only [ht, SymState.toState_getMem, usSymR97C.res]
      rw [memEval_cons_ne (by simp only [Addr.eval]; decide),
        memEval_cons_eq (by simp only [Addr.eval]; decide)]
      simp only [E.eval]; exact e2.symm
  have hkeepN : ∀ idx < 177, t.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64) := by
    intro idx hidx
    have hna : (narrAddr idx + 16#64).toNat = 0x2000 + 32 * idx + 16 := narrAddr_off_toNat (by omega) (by decide)
    simp only [ht, SymState.toState_getMem, usSymR97C.res]
    rw [memEval_cons_ne (hne _ _ (by rw [hna]; simp only [Addr.eval, BitVec.toNat_ofNat]; omega)),
      memEval_cons_ne (hne _ _ (by rw [hna]; simp only [Addr.eval, BitVec.toNat_ofNat]; omega)),
      memEval_cons_ne (hne _ _ (by rw [hna]; simp only [Addr.eval, BitVec.toNat_ofNat]; omega)),
      memEval_nil, hmem2]
    simp only [hs2, SymState.toState_getMem, usSymR97B.res]
    rw [memEval_cons_ne (hne _ _ (by rw [hna]; simp only [Addr.eval, BitVec.toNat_ofNat]; omega)),
      memEval_nil, hmem1, hmemA]
  have hkeepC : ∀ l : Fin D_LAYERS, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) =
      s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) := fun l => by
    have := l.isLt; unfold D_LAYERS at this
    have hctrs_toNat : (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)).toNat = 0x1340 + 8 * l.val := by
      rw [ADDR_CTRS, BitVec.toNat_add, show (0x1340#64 : Word).toNat = 0x1340 from rfl,
        bv_ofNat_toNat_of_lt (by omega : 8 * l.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp only [ht, SymState.toState_getMem, usSymR97C.res]
    rw [memEval_cons_ne (hne _ _ (by rw [hctrs_toNat]; simp only [Addr.eval, BitVec.toNat_ofNat]; omega)),
      memEval_cons_ne (hne _ _ (by rw [hctrs_toNat]; simp only [Addr.eval, BitVec.toNat_ofNat]; omega)),
      memEval_cons_ne (hne _ _ (by rw [hctrs_toNat]; simp only [Addr.eval, BitVec.toNat_ofNat]; omega)),
      memEval_nil, hmem2]
    simp only [hs2, SymState.toState_getMem, usSymR97B.res]
    rw [memEval_cons_ne (hne _ _ (by rw [hctrs_toNat]; simp only [Addr.eval, BitVec.toNat_ofNat]; omega)),
      memEval_nil, hmem1, hmemA]
  have hregsAll : RegsPreserved usBodyClob s t :=
    ((((hregsA.trans hregs1 (fun _ h => h) gb_sub_body).trans hregsB (fun _ h => h) (fun _ h => h)).trans
      hregs2 (fun _ h => h) gb_sub_body).trans hregsC (fun _ h => h) (fun _ h => h))
  exact ⟨t, 2 + k1 + 6 + k2 + 8, by omega,
    Steps.of_eq ((((hstA.trans hgb1).trans hstB).trans hgb2).trans hstC) (by omega) (by omega),
    htpc, ht8, ht9, ht18, hnarr177, hregsAll, hmemAll, hkeepN, hkeepC⟩

private def rloBitPos (i : Nat) : Nat :=
  if i < 5 then 1258 + 121 * i
  else if i < 137 then 1863 + 122 * (i - 5)
  else 17967 + 121 * (i - 137)

private def rloSh (i : Nat) : Nat := if i < 5 then 57 else if i < 137 then 58 else 57
private def rloRsh (i : Nat) : Nat := if i < 5 then 7 else if i < 137 then 6 else 7
private def rloBudget (i : Nat) : Nat := if i < 5 then 60 else if i < 137 then 61 else 62

private theorem rloBitPos_step {i : Nat} (hi : i < 177) :
    rloBitPos (i + 1) = rloBitPos i + 64 + rloSh i := by
  unfold rloBitPos rloSh
  split_ifs <;> omega

private theorem us_rlo_step {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 s : MachineState) (i : Nat) (hi : i < 177)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 131))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 i)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (rloBitPos i))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 177)
    (hmem0 : MemEqOutside unpackBodyRanges s0 s)
    (hiVal : Nat) (hhi_lt : hiVal < (if i < 5 then 141 else 67))
    (hhi_mem : s.getMem (narrAddr i + 16#64) = BitVec.ofNat 64 hiVal) :
    ∃ t : MachineState, ∃ steps, steps ≤ rloBudget i ∧ Steps image s steps steps t ∧
      t.pc = base + BitVec.ofNat 64 (if i + 1 < 177 then 4 * 131 else 4 * 164) ∧
      t.getReg .x8 = BitVec.ofNat 64 (i + 1) ∧
      t.getReg .x9 = BitVec.ofNat 64 (rloBitPos (i + 1)) ∧
      t.getReg .x18 = BitVec.ofNat 64 177 ∧
      NodeAt t (narrAddr i) (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos i) (64 + rloSh i)) hiVal) ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside [(0x2000, 0x3640)] s t ∧
      (∀ idx ≤ 177, idx ≠ i → ∀ off ≤ 24, off % 8 = 0 →
        t.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off)) := by
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hpos_bd : rloBitPos i + (64 + rloSh i) ≤ 8 * S_BYTES := by
    unfold rloBitPos rloSh S_BYTES; split_ifs <;> omega
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 131)) usBlkRLo0 := us_sub hcode 131 5 (by decide)
  have hst0 : Steps image _ 5 5 _ := Steps.of_eq (symRun_reloc usSymRLo0 usIndepRLo0 hsub0 s hpc trivial) rfl rfl
  set s1 := usSymRLo0.res.st.toState s (usSymRLo0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 131) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 136) := by
    simp only [hs1, SymState.toState_pc, usSymRLo0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 131)) (BitVec.ofNat 64 (4 * 5))
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 i := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, hx8]
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (rloBitPos i) := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, hx9]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, hx18]
  have hs1_19 : s1.getReg .x19 = narrAddr i := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, BinOp.eval, hx8, h5]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      narrAddr_toNat (by omega)]; simp; omega
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (rloBitPos i) := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, hx9]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval]
  have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresRLo0 s _
  have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemRLo0 s _
  obtain ⟨t1, k1, hk1, hgb1, ht1pc, ht1bits, hregs1, hmem1⟩ :=
    us_call_getBits hcode hgb 136 (by decide) 0xd9dff0ef#32 (BitVec.ofNat 21 0x1ffd9c)
      rfl decode_jal_136 (by decide) s1 hs1pc (rloBitPos i) 64 (by unfold S_BYTES at hpos_bd; omega) (by decide) (by decide) hs1_10 hs1_11
  have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 i := by rw [hregs1 .x8 (by decide), hs1_8]
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 (rloBitPos i) := by rw [hregs1 .x9 (by decide), hs1_9]
  have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregs1 .x18 (by decide), hs1_18]
  have ht1_19 : t1.getReg .x19 = narrAddr i := by rw [hregs1 .x19 (by decide), hs1_19]
  have ht1_lo0 : ∀ j < 64, (t1.getReg .x12).getLsbD j = (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD (rloBitPos i + j) := by
    intro j hj; rw [ht1bits j hj, readBuffer_sig_getLsbD s0 (by unfold S_BYTES at hpos_bd ⊢; omega)]
    simp only [hj, decide_true, Bool.true_and]
    exact memEq_sigBit (hmem0.trans (fun a _ => hmem01 a)) (by unfold S_BYTES at hpos_bd ⊢; omega)
  have hsubBr1 : CodeAt image (base + BitVec.ofNat 64 (4 * 137)) usBlkRLoBr1 := us_sub hcode 137 4 (by decide)
  have hoblBr1 : usSymRLoBr1.res.obligs t1 := by
    simp only [Result.obligs, usSymRLoBr1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht1_19]
    exact narrAddr_valid (by omega) (by decide : 0 ≤ 24) (by decide)
  have hstBr1 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc usSymRLoBr1 usIndepRLoBr1 hsubBr1 t1 ht1pc hoblBr1) rfl rfl
  set s2 := usSymRLoBr1.res.st.toState t1 (usSymRLoBr1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 137) - 0x1000#64)) with hs2
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 i := by
    simp only [hs2, SymState.toState_getReg, usSymRLoBr1.res, RegFile.get, E.eval, ht1_8]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) := by
    simp only [hs2, SymState.toState_getReg, usSymRLoBr1.res, RegFile.get, E.eval, BinOp.eval, ht1_9, bv_ofNat_add]
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs2, SymState.toState_getReg, usSymRLoBr1.res, RegFile.get, E.eval, ht1_18]
  have hs2_19 : s2.getReg .x19 = narrAddr i := by
    simp only [hs2, SymState.toState_getReg, usSymRLoBr1.res, RegFile.get, E.eval, ht1_19]
  have hregsBr1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresRLoBr1 t1 _
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
  have hmemBr1 : MemEqOutside [(0x2000, 0x3640)] t1 s2 := SymState.memEqOutside t1 _ (by
    intro kv hkv addr had
    simp only [usSymRLoBr1.res, List.mem_singleton] at hkv
    subst hkv; simp only [Addr.eval, E.eval, ht1_19]
    have h1 := had (0x2000, 0x3640) List.mem_cons_self
    exact hne _ _ (by rw [BitVec.add_zero, narrAddr_toNat (by omega)]; omega))
  -- Branch on i < 5 vs 5 <= i < 137 vs 137 <= i < 177 to reach base + 4 * 151 with s4 = rloSh i, s5 = rloRsh i
  have hbranch : ∃ s3 : MachineState, ∃ kbr, kbr ≤ (if i < 5 then 3 else if i < 137 then 4 else 5) ∧
      Steps image s2 kbr kbr s3 ∧
      s3.pc = base + BitVec.ofNat 64 (4 * 151) ∧
      s3.getReg .x8 = BitVec.ofNat 64 i ∧
      s3.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) ∧
      s3.getReg .x18 = BitVec.ofNat 64 177 ∧
      s3.getReg .x19 = narrAddr i ∧
      s3.getReg .x20 = BitVec.ofNat 64 (rloSh i) ∧
      s3.getReg .x21 = BitVec.ofNat 64 (rloRsh i) ∧
      RegsPreserved usBodyClob s2 s3 ∧
      (∀ a, s3.getMem a = s2.getMem a) := by
    by_cases hi5 : i < 5
    · have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 146) := by
        simp only [hs2, SymState.toState_pc, usSymRLoBr1.res, E.eval, CmpOp.eval, ht1_8]
        rw [bv_ult_ofNat (by omega) (by decide), decide_eq_true hi5]
        simp only [↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 137)) (BitVec.ofNat 64 (4 * 9))
      have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 146)) usBlkRLoS1 := us_sub hcode 146 3 (by decide)
      have hstS1 : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymRLoS1 usIndepRLoS1 hsubS1 s2 hs2pc trivial) rfl rfl
      set s3 := usSymRLoS1.res.st.toState s2 (usSymRLoS1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 146) - 0x1000#64)) with hs3
      refine ⟨s3, 3, by simp [hi5], hstS1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved usPresRLoS1 s2 _,
        SymState.memEq_of_nil usMemRLoS1 s2 _⟩
      · simp only [hs3, SymState.toState_pc, usSymRLoS1.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 146)) (BitVec.ofNat 64 (4 * 5))
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, hs2_8]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, hs2_9]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, hs2_18]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, hs2_19]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, rloSh, hi5, ↓reduceIte]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, rloRsh, hi5, ↓reduceIte]
    · have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 141) := by
        simp only [hs2, SymState.toState_pc, usSymRLoBr1.res, E.eval, CmpOp.eval, ht1_8]
        rw [bv_ult_ofNat (by omega) (by decide), decide_eq_false hi5]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 137)) (BitVec.ofNat 64 (4 * 4))
      have hsubBr2 : CodeAt image (base + BitVec.ofNat 64 (4 * 141)) usBlkRLoBr2 := us_sub hcode 141 2 (by decide)
      have hstBr2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRLoBr2 usIndepRLoBr2 hsubBr2 s2 hs2pc trivial) rfl rfl
      set s2b := usSymRLoBr2.res.st.toState s2 (usSymRLoBr2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64)) with hs2b
      have hs2b_8 : s2b.getReg .x8 = BitVec.ofNat 64 i := by
        simp only [hs2b, SymState.toState_getReg, usSymRLoBr2.res, RegFile.get, E.eval, hs2_8]
      have hs2b_9 : s2b.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) := by
        simp only [hs2b, SymState.toState_getReg, usSymRLoBr2.res, RegFile.get, E.eval, hs2_9]
      have hs2b_18 : s2b.getReg .x18 = BitVec.ofNat 64 177 := by
        simp only [hs2b, SymState.toState_getReg, usSymRLoBr2.res, RegFile.get, E.eval, hs2_18]
      have hs2b_19 : s2b.getReg .x19 = narrAddr i := by
        simp only [hs2b, SymState.toState_getReg, usSymRLoBr2.res, RegFile.get, E.eval, hs2_19]
      have hregsBr2 : RegsPreserved usBodyClob s2 s2b := SymState.regsPreserved usPresRLoBr2 s2 _
      have hmemBr2 : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil usMemRLoBr2 s2 _
      by_cases hi137 : i < 137
      · have hs2bpc : s2b.pc = base + BitVec.ofNat 64 (4 * 149) := by
          simp only [hs2b, SymState.toState_pc, usSymRLoBr2.res, E.eval, CmpOp.eval, hs2_8]
          rw [bv_ult_ofNat (by omega) (by decide), decide_eq_true hi137]
          simp only [↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 141)) (BitVec.ofNat 64 (4 * 8))
        have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 149)) usBlkRLoCh := us_sub hcode 149 2 (by decide)
        have hstCh : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRLoCh usIndepRLoCh hsubCh s2b hs2bpc trivial) rfl rfl
        set s3 := usSymRLoCh.res.st.toState s2b (usSymRLoCh.res.pc.eval s2b + (base + BitVec.ofNat 64 (4 * 149) - 0x1000#64)) with hs3
        refine ⟨s3, 4, by simp [hi5, hi137], Steps.of_eq (hstBr2.trans hstCh) (by omega) (by omega),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hregsBr2.trans (SymState.regsPreserved usPresRLoCh s2b _) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil usMemRLoCh s2b _ a, hmemBr2 a]⟩
        · simp only [hs3, SymState.toState_pc, usSymRLoCh.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 149)) (BitVec.ofNat 64 (4 * 2))
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, hs2b_8]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, hs2b_9]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, hs2b_18]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, hs2b_19]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, rloSh, hi5, hi137, ↓reduceIte]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, rloRsh, hi5, hi137, ↓reduceIte]
      · have hs2bpc : s2b.pc = base + BitVec.ofNat 64 (4 * 143) := by
          simp only [hs2b, SymState.toState_pc, usSymRLoBr2.res, E.eval, CmpOp.eval, hs2_8]
          rw [bv_ult_ofNat (by omega) (by decide), decide_eq_false hi137]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 141)) (BitVec.ofNat 64 (4 * 2))
        have hsubMk : CodeAt image (base + BitVec.ofNat 64 (4 * 143)) usBlkRLoMk := us_sub hcode 143 3 (by decide)
        have hstMk : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymRLoMk usIndepRLoMk hsubMk s2b hs2bpc trivial) rfl rfl
        set s3 := usSymRLoMk.res.st.toState s2b (usSymRLoMk.res.pc.eval s2b + (base + BitVec.ofNat 64 (4 * 143) - 0x1000#64)) with hs3
        refine ⟨s3, 5, by simp [hi5, hi137], Steps.of_eq (hstBr2.trans hstMk) (by omega) (by omega),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hregsBr2.trans (SymState.regsPreserved usPresRLoMk s2b _) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil usMemRLoMk s2b _ a, hmemBr2 a]⟩
        · simp only [hs3, SymState.toState_pc, usSymRLoMk.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 143)) (BitVec.ofNat 64 (4 * 8))
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, hs2b_8]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, hs2b_9]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, hs2b_18]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, hs2b_19]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, rloSh, hi5, hi137, ↓reduceIte]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, rloRsh, hi5, hi137, ↓reduceIte]
  obtain ⟨s3, kbr, hkbr, hstBr, hs3pc, hs3_8, hs3_9, hs3_18, hs3_19, hs3_20, hs3_21, hregsBr, hmemBr⟩ := hbranch
  have hsubHi : CodeAt image (base + BitVec.ofNat 64 (4 * 151)) usBlkRLoHi := us_sub hcode 151 2 (by decide)
  have hstHi : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRLoHi usIndepRLoHi hsubHi s3 hs3pc trivial) rfl rfl
  set s4 := usSymRLoHi.res.st.toState s3 (usSymRLoHi.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 151) - 0x1000#64)) with hs4
  have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 153) := by
    simp only [hs4, SymState.toState_pc, usSymRLoHi.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 151)) (BitVec.ofNat 64 (4 * 2))
  have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 i := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_8]
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_9]
  have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_18]
  have hs4_19 : s4.getReg .x19 = narrAddr i := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_19]
  have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (rloSh i) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_20]
  have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 (rloRsh i) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_21]
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 (rloBitPos i + 64) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_9]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (rloSh i) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_20]
  have hregsHi : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresRLoHi s3 _
  have hmemHi : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemRLoHi s3 _
  have hsh_bd : 1 ≤ rloSh i ∧ rloSh i ≤ 64 := by unfold rloSh; split_ifs <;> omega
  obtain ⟨t2, k2, hk2, hgb2, ht2pc, ht2bits, hregs2, hmem2⟩ :=
    us_call_getBits hcode hgb 153 (by decide) 0xd59ff0ef#32 (BitVec.ofNat 21 0x1ffd58)
      rfl decode_jal_153 (by decide) s4 hs4pc (rloBitPos i + 64) (rloSh i) (by unfold S_BYTES at hpos_bd; omega) hsh_bd.1 hsh_bd.2 hs4_10 hs4_11
  have ht2_8 : t2.getReg .x8 = BitVec.ofNat 64 i := by rw [hregs2 .x8 (by decide), hs4_8]
  have ht2_9 : t2.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) := by rw [hregs2 .x9 (by decide), hs4_9]
  have ht2_18 : t2.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregs2 .x18 (by decide), hs4_18]
  have ht2_19 : t2.getReg .x19 = narrAddr i := by rw [hregs2 .x19 (by decide), hs4_19]
  have ht2_20 : t2.getReg .x20 = BitVec.ofNat 64 (rloSh i) := by rw [hregs2 .x20 (by decide), hs4_20]
  have ht2_21 : t2.getReg .x21 = BitVec.ofNat 64 (rloRsh i) := by rw [hregs2 .x21 (by decide), hs4_21]
  have hsubSt : CodeAt image (base + BitVec.ofNat 64 (4 * 154)) usBlkRLoStore := us_sub hcode 154 10 (by decide)
  have hoblSt : usSymRLoStore.res.obligs t2 := by
    simp only [Result.obligs, usSymRLoStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht2_19]
    refine ⟨narrAddr_valid (by omega) (by decide) (by decide), narrAddr_valid (by omega) (by decide) (by decide),
      narrAddr_valid (by omega) (by decide) (by decide)⟩
  have hstSt : Steps image _ 10 10 _ := Steps.of_eq (symRun_reloc usSymRLoStore usIndepRLoStore hsubSt t2 ht2pc hoblSt) rfl rfl
  set t := usSymRLoStore.res.st.toState t2 (usSymRLoStore.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 154) - 0x1000#64)) with ht
  have htpc : t.pc = base + BitVec.ofNat 64 (if i + 1 < 177 then 4 * 131 else 4 * 164) := by
    simp only [ht, SymState.toState_pc, usSymRLoStore.res, E.eval, BinOp.eval, CmpOp.eval, ht2_8, ht2_18]
    rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
    by_cases hi' : i + 1 < 177
    · simp only [hi', decide_true, ↓reduceIte]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 154)) 0xffffffffffffffa4#64
    · simp only [hi', decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 154)) (BitVec.ofNat 64 (4 * 10))
  have ht8 : t.getReg .x8 = BitVec.ofNat 64 (i + 1) := by
    simp only [ht, SymState.toState_getReg, usSymRLoStore.res, RegFile.get, E.eval, BinOp.eval, ht2_8, bv_ofNat_add]
  have ht9 : t.getReg .x9 = BitVec.ofNat 64 (rloBitPos (i + 1)) := by
    simp only [ht, SymState.toState_getReg, usSymRLoStore.res, RegFile.get, E.eval, BinOp.eval, ht2_9, ht2_20, bv_ofNat_add]
    rw [rloBitPos_step hi, Nat.add_assoc]
  have ht18 : t.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [ht, SymState.toState_getReg, usSymRLoStore.res, RegFile.get, E.eval, ht2_18]
  have hregsSt : RegsPreserved usBodyClob t2 t := SymState.regsPreserved usPresRLoStore t2 _
  have hmemSt : MemEqOutside [(0x2000, 0x3640)] t2 t := SymState.memEqOutside t2 _ (by
    intro kv hkv addr had
    have h1 := had (0x2000, 0x3640) List.mem_cons_self
    simp only [usSymRLoStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, ht2_19]; exact hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega)))
  have hmem01' : MemEqOutside [(0x2000, 0x3640)] s s1 := fun a _ => hmem01 a
  have hmemAll : MemEqOutside [(0x2000, 0x3640)] s t :=
    (((((hmem01'.trans (fun a _ => hmem1 a)).trans hmemBr1).trans
      (fun a _ => hmemBr a)).trans (fun a _ => hmemHi a)).trans (fun a _ => hmem2 a)).trans hmemSt
  have ht2_lo1 : ∀ j < 64, (t2.getReg .x12).getLsbD j =
      (decide (j < rloSh i) && (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD (rloBitPos i + 64 + j)) := by
    intro j hj; rw [ht2bits j hj]; by_cases hjsh : j < rloSh i
    · simp only [hjsh, decide_true, Bool.true_and]
      rw [readBuffer_sig_getLsbD s0 (by unfold S_BYTES at hpos_bd ⊢; omega)]
      exact memEq_sigBit (hmem0.trans (memEq_narr_to_body (fun a ha => by
        rw [hmemHi a, hmemBr a, hmemBr1 a ha, hmem1 a, hmem01 a]))) (by unfold S_BYTES at hpos_bd ⊢; omega)
    · simp [hjsh]
  have hk_sh : 64 < 64 + rloSh i ∧ 64 + rloSh i < 128 := by unfold rloSh; split_ifs <;> omega
  have hsplit := extractLsb'_split_64 hk_sh.1 hk_sh.2 hpos_bd ht1_lo0
    (fun j hj => by simpa [show 64 + rloSh i - 64 = rloSh i by omega] using ht2_lo1 j hj)
  have hfit_parts : (if i < 5 then 141 else 67) * 2 ^ (64 + rloSh i) ≤ 2 ^ 129 := by
    unfold rloSh; split_ifs <;> decide
  have hH_le : (if i < 5 then 141 else 67) ≤ 2 ^ 64 := by split_ifs <;> decide
  obtain ⟨en0, en1, en2⟩ := nodeOfParts_regs (sh := rloSh i) (rsh := rloRsh i) hfit_parts hH_le hk_sh.1
    (by omega) (by unfold rloSh rloRsh; split_ifs <;> omega) hk_sh.2
    (t1.getReg .x12) (t2.getReg .x12) (by simpa using hsplit.1) hhi_lt
  have ht2_hi : t2.getMem (narrAddr i + 16#64) = BitVec.ofNat 64 hiVal := by
    rw [hmem2, hmemHi, hmemBr]
    simp only [hs2, SymState.toState_getMem, usSymRLoBr1.res, memEval, Addr.eval, E.eval, ht1_19]
    rw [if_neg (hne _ _ (by rw [BitVec.add_zero, narrAddr_off_toNat (by omega) (by decide), narrAddr_toNat (by omega)]; omega))]
    rw [hmem1, hmem01]; exact hhi_mem
  have hs2_lo0_mem : t2.getMem (narrAddr i) = t1.getReg .x12 := by
    rw [hmem2, hmemHi, hmemBr]
    simp only [hs2, SymState.toState_getMem, usSymRLoBr1.res, memEval, Addr.eval, E.eval, ht1_19,
      BitVec.add_zero, ite_true]
  have hsh_mod : (BitVec.ofNat 64 (rloSh i)).toNat % 64 = rloSh i := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hrsh_mod : (BitVec.ofNat 64 (rloRsh i)).toNat % 64 = rloRsh i := by
    rw [bv_ofNat_toNat_of_lt (by unfold rloRsh; split_ifs <;> omega)]; unfold rloRsh; split_ifs <;> omega
  have hnode : NodeAt t (narrAddr i)
      (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos i) (64 + rloSh i)) hiVal) := by
    rw [← hsplit.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [en0]
      simp only [ht, SymState.toState_getMem, usSymRLoStore.res, memEval, Addr.eval, E.eval, BinOp.eval, ht2_19]
      repeat' rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_toNat (by omega)]; omega))]
      exact hs2_lo0_mem
    · rw [en1]
      simp only [ht, SymState.toState_getMem, usSymRLoStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ht2_19, ht2_20, ht2_hi, hsh_mod]
      repeat' rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
      rw [ite_true]
    · rw [en2]
      simp only [ht, SymState.toState_getMem, usSymRLoStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ht2_19, ht2_21, ht2_hi, hrsh_mod]
      rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega)),
        ite_true]
  have hkeep : ∀ idx ≤ 177, idx ≠ i → ∀ off ≤ 24, off % 8 = 0 →
      t.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off) := by
    intro idx hidx hne_idx off hoff hal
    simp only [ht, SymState.toState_getMem, usSymRLoStore.res, memEval, Addr.eval, E.eval, BinOp.eval, ht2_19]
    repeat' rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat hidx hoff, narrAddr_off_toNat (by omega) (by decide)]; omega))]
    rw [hmem2, hmemHi, hmemBr]
    simp only [hs2, SymState.toState_getMem, usSymRLoBr1.res, memEval, Addr.eval, E.eval, ht1_19]
    rw [if_neg (hne _ _ (by rw [BitVec.add_zero, narrAddr_off_toNat hidx hoff, narrAddr_toNat (by omega)]; omega))]
    rw [hmem1, hmem01]
  have hregsAll : RegsPreserved usBodyClob s t :=
    ((((((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregsBr1 (fun _ h => h) (fun _ h => h)).trans
      hregsBr (fun _ h => h) (fun _ h => h)).trans hregsHi (fun _ h => h) (fun _ h => h)).trans
      hregs2 (fun _ h => h) gb_sub_body).trans hregsSt (fun _ h => h) (fun _ h => h))
  refine ⟨t, 5 + k1 + 4 + kbr + 2 + k2 + 10, by unfold rloBudget; split_ifs at hkbr ⊢ <;> omega,
    Steps.of_eq ((((((hst0.trans hgb1).trans hstBr1).trans hstBr).trans hstHi).trans hgb2).trans hstSt) (by omega) (by omega),
    htpc, ht8, ht9, ht18, hnode, hregsAll, hmemAll, hkeep⟩

private def rloRemBudget (i : Nat) : Nat :=
  if i < 5 then (5 - i) * 60 + 132 * 61 + 40 * 62
  else if i < 137 then (137 - i) * 61 + 40 * 62
  else (177 - i) * 62

private theorem rloRemBudget_step {i : Nat} (hi : i < 177) :
    rloBudget i + rloRemBudget (i + 1) = rloRemBudget i := by
  unfold rloBudget rloRemBudget
  split_ifs <;> omega

private theorem ofParts_extract_congr {sig : Bytes S_BYTES} {p₁ p₂ k₁ k₂ h₁ h₂ : Nat}
    (hp : p₁ = p₂) (hk : k₁ = k₂) (hh : h₁ = h₂) :
    ofParts (sig.extractLsb' p₁ k₁) h₁ = ofParts (sig.extractLsb' p₂ k₂) h₂ := by
  subst hp; subst hk; subst hh; rfl

private theorem rlo_node_eq_sig (sig : Bytes S_BYTES) (ds : List Nat) (i : Nat) (_hi : i < 177) :
    ofParts (sig.extractLsb' (rloBitPos i) (64 + rloSh i)) (ds.getD (4 + i) 0) =
      if _hi5 : i < 5 then
        slotOfParts (sig.extractLsb' (1258 + 121 * i) 121) (ds.getD (4 + i) 0)
      else if _hi137 : i < 137 then
        chainOfParts (sig.extractLsb' (1863 + 122 * (i - 5)) 122) (ds.getD (9 + (i - 5)) 0)
      else
        merkleOfParts (sig.extractLsb' (17967 + 121 * (i - 137)) 121) (ds.getD (141 + (i - 137)) 0) := by
  by_cases h5 : i < 5
  · have hb : rloBitPos i = 1258 + 121 * i := by unfold rloBitPos; rw [if_pos h5]
    have hs : 64 + rloSh i = 121 := by unfold rloSh; rw [if_pos h5]
    rw [dif_pos h5]
    exact ofParts_extract_congr hb hs rfl
  · by_cases h137 : i < 137
    · have hb : rloBitPos i = 1863 + 122 * (i - 5) := by unfold rloBitPos; rw [if_neg h5, if_pos h137]
      have hs : 64 + rloSh i = 122 := by unfold rloSh; rw [if_neg h5, if_pos h137]
      have hd : 4 + i = 9 + (i - 5) := by omega
      rw [dif_neg h5, dif_pos h137]
      exact ofParts_extract_congr hb hs (congrArg (fun k => ds.getD k 0) hd)
    · have hb : rloBitPos i = 17967 + 121 * (i - 137) := by unfold rloBitPos; rw [if_neg h5, if_neg h137]
      have hs : 64 + rloSh i = 121 := by unfold rloSh; rw [if_neg h5, if_neg h137]
      have hd : 4 + i = 141 + (i - 137) := by omega
      rw [dif_neg h5, dif_neg h137]
      exact ofParts_extract_congr hb hs (congrArg (fun k => ds.getD k 0) hd)

private theorem us_rlo_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 : MachineState) (ds : List Nat)
    (hds5 : ∀ i < 5, ds.getD (4 + i) 0 < 141)
    (hds67 : ∀ i, 5 ≤ i → i < 177 → ds.getD (4 + i) 0 < 67) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 177) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 131) →
      s.getReg .x8 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 (rloBitPos i) →
      s.getReg .x18 = BitVec.ofNat 64 177 →
      MemEqOutside unpackBodyRanges s0 s →
      (∀ idx < i, NodeAt s (narrAddr idx)
        (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos idx) (64 + rloSh idx)) (ds.getD (4 + idx) 0))) →
      (∀ idx, i ≤ idx → idx < 177 →
        s.getMem (narrAddr idx + 16#64) = BitVec.ofNat 64 (ds.getD (4 + idx) 0)) →
      ∃ t : MachineState, ∃ steps, steps ≤ rloRemBudget i ∧ Steps image s steps steps t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 164) ∧
        t.getReg .x9 = BitVec.ofNat 64 22807 ∧
        (∀ idx < 177, NodeAt t (narrAddr idx)
          (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos idx) (64 + rloSh idx)) (ds.getD (4 + idx) 0))) ∧
        (∀ off ≤ 24, off % 8 = 0 →
          t.getMem (narrAddr 177 + BitVec.ofNat 64 off) = s.getMem (narrAddr 177 + BitVec.ofNat 64 off)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside [(0x2000, 0x3640)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum s hpc hx8 hx9 hx18 hmem0 hdone hhi
    have hi : i = 176 := by omega
    subst hi
    have hhi_lt : ds.getD (4 + 176) 0 < (if 176 < 5 then 141 else 67) := by
      simpa using hds67 176 (by decide) (by decide)
    obtain ⟨t, k, hk, hst, htpc, _, ht9, _, hnode, hregs, hmem, hkeep⟩ :=
      us_rlo_step hcode hgb s0 s 176 (by decide) hpc hx8 hx9 hx18 hmem0 (ds.getD (4 + 176) 0) hhi_lt
        (hhi 176 (by decide) (by decide))
    refine ⟨t, k, by unfold rloRemBudget at *; simpa [rloBudget] using hk, hst, by simpa using htpc,
      by simpa [rloBitPos] using ht9, fun idx hidx => ?_, hkeep 177 (le_refl 177) (by decide), hregs, hmem⟩
    by_cases h176 : idx = 176
    · subst h176; exact hnode
    · have := hdone idx (by omega)
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hkeep idx (by omega) h176 0 (by decide) (by decide)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
        exact h0.trans this.1
      · exact (hkeep idx (by omega) h176 8 (by decide) (by decide)).trans this.2.1
      · exact (hkeep idx (by omega) h176 16 (by decide) (by decide)).trans this.2.2
  | succ rem ih =>
    intro i hsum s hpc hx8 hx9 hx18 hmem0 hdone hhi
    have hi176 : i + 1 < 177 := by omega
    have hi177 : i < 177 := by omega
    have hhi_lt : ds.getD (4 + i) 0 < (if i < 5 then 141 else 67) := by
      by_cases h5 : i < 5
      · simpa [h5] using hds5 i h5
      · simpa [h5] using hds67 i (by omega) hi177
    obtain ⟨s1, k1, hk1, hst1, hs1pc, hs1_8, hs1_9, hs1_18, hnode, hregs1, hmem1, hkeep⟩ :=
      us_rlo_step hcode hgb s0 s i hi177 hpc hx8 hx9 hx18 hmem0 (ds.getD (4 + i) 0) hhi_lt (hhi i (le_refl i) hi177)
    have hs1pc' : s1.pc = base + BitVec.ofNat 64 (4 * 131) := by simpa [hi176] using hs1pc
    have hdone1 : ∀ idx < i + 1, NodeAt s1 (narrAddr idx)
        (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos idx) (64 + rloSh idx)) (ds.getD (4 + idx) 0)) := by
      intro idx hidx
      by_cases hki : idx = i
      · subst hki; exact hnode
      · have := hdone idx (by omega)
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hkeep idx (by omega) hki 0 (by decide) (by decide)
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
          exact h0.trans this.1
        · exact (hkeep idx (by omega) hki 8 (by decide) (by decide)).trans this.2.1
        · exact (hkeep idx (by omega) hki 16 (by decide) (by decide)).trans this.2.2
    have hhi1 : ∀ idx, i + 1 ≤ idx → idx < 177 →
        s1.getMem (narrAddr idx + 16#64) = BitVec.ofNat 64 (ds.getD (4 + idx) 0) := fun idx h1 h2 =>
      (hkeep idx (by omega) (by omega) 16 (by decide) (by decide)).trans (hhi idx (by omega) h2)
    obtain ⟨t, ktail, hktail, hstTail, htpc, ht9, hnodes, hkeepTail177, hregsTail, hmemTail⟩ :=
      ih (i + 1) (by omega) s1 hs1pc' hs1_8 hs1_9 hs1_18 (hmem0.trans (memEq_narr_to_body hmem1)) hdone1 hhi1
    exact ⟨t, k1 + ktail, by rw [← rloRemBudget_step hi177]; omega,
      Steps.of_eq (hst1.trans hstTail) (by omega) (by omega), htpc, ht9, hnodes,
      fun off hoff hal => (hkeepTail177 off hoff hal).trans (hkeep 177 (le_refl 177) (by omega) off hoff hal),
      hregs1.trans hregsTail (fun _ h => h) (fun _ h => h), hmem1.trans hmemTail⟩

private theorem us_stage8 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 164))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 22807)
    (hmem0 : MemEqOutside unpackBodyRanges s0 s) :
    ∃ t : MachineState, ∃ k, k ≤ 23 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 171) ∧
      t.getReg .x10 = (if (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 = false then 0#64 else 1#64) ∧
      RegsPreserved usBodyClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 164)) usBlkPad0 := us_sub hcode 164 2 (by decide)
  have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymPad0 usIndepPad0 hsub0 s hpc trivial) rfl rfl
  set s1 := usSymPad0.res.st.toState s (usSymPad0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 164) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 166) := by
    simp only [hs1, SymState.toState_pc, usSymPad0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 164)) (BitVec.ofNat 64 (4 * 2))
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 22807 := by
    simp only [hs1, SymState.toState_getReg, usSymPad0.res, RegFile.get, E.eval, hx9]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 1 := by
    simp only [hs1, SymState.toState_getReg, usSymPad0.res, RegFile.get, E.eval]
  have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresPad0 s _
  have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemPad0 s _
  obtain ⟨t1, k1, hk1, hgb1, ht1pc, ht1bits, hregs1, hmem1⟩ :=
    us_call_getBits hcode hgb 166 (by decide) 0xd25ff0ef#32 (BitVec.ofNat 21 0x1ffd24)
      rfl decode_jal_166 (by decide) s1 hs1pc 22807 1 (by decide) (by decide) (by decide) hs1_10 hs1_11
  have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 167)) usBlkPadBr := us_sub hcode 167 1 (by decide)
  have hstBr : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymPadBr usIndepPadBr hsubBr t1 ht1pc trivial) rfl rfl
  set s2 := usSymPadBr.res.st.toState t1 (usSymPadBr.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 167) - 0x1000#64)) with hs2
  have hregsBr : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresPadBr t1 _
  have hmemBr : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemPadBr t1 _
  have hpad_bit : SigBit s1 22807 = (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 := by
    rw [readBuffer_sig_getLsbD s0 (by unfold S_BYTES; decide)]
    exact memEq_sigBit (hmem0.trans (fun a _ => hmem01 a)) (by unfold S_BYTES; decide)
  by_cases hpad : (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 = false
  · have ht1_12 : t1.getReg .x12 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [ht1bits j hj]; cases j with
      | zero => simp [hpad_bit, hpad]
      | succ j => simp
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 168) := by
      simp only [hs2, SymState.toState_pc, usSymPadBr.res, E.eval, CmpOp.eval, ht1_12]
      norm_num; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 167)) (BitVec.ofNat 64 (4 * 1))
    have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 168)) usBlkOk := us_sub hcode 168 2 (by decide)
    have hstOk : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymOk usIndepOk hsubOk s2 hs2pc trivial) rfl rfl
    set t := usSymOk.res.st.toState s2 (usSymOk.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 168) - 0x1000#64)) with ht
    refine ⟨t, 2 + k1 + 1 + 2, by omega, Steps.of_eq (((hst0.trans hgb1).trans hstBr).trans hstOk) (by omega) (by omega),
      ?_, ?_,
      ((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregsBr (fun _ h => h) (fun _ h => h)).trans
        (SymState.regsPreserved usPresOk s2 _) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil usMemOk s2 _ a, hmemBr a, hmem1 a, hmem01 a]⟩
    · simp only [ht, SymState.toState_pc, usSymOk.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 168)) (BitVec.ofNat 64 (4 * 3))
    · rw [if_pos hpad]; simp only [ht, SymState.toState_getReg, usSymOk.res, RegFile.get, E.eval]
  · have htrue : (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 = true := by
      cases hb : (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 <;> simp_all
    have hne0 : (t1.getReg .x12 != 0#64) = true := by
      rw [bne_iff_ne]; intro heq
      have hb0 := congrArg (fun w : Word => w.getLsbD 0) heq
      rw [ht1bits 0 (by decide), hpad_bit, htrue] at hb0; simp at hb0
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 170) := by
      rw [hs2]; dsimp only [SymState.toState_pc, usSymPadBr.res]
      rw [show E.eval t1 (E.ite CmpOp.ne (.reg .x12) (.c 0#64) (.c 4108#64) (.c 4100#64)) = 4108#64 from by
        simp only [E.eval, CmpOp.eval, hne0, ↓reduceIte]]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 167)) (BitVec.ofNat 64 (4 * 3))
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) usBlkFail := us_sub hcode 170 1 (by decide)
    have hstF : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFail usIndepFail hsubF s2 hs2pc trivial) rfl rfl
    set t := usSymFail.res.st.toState s2 (usSymFail.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 170) - 0x1000#64)) with ht
    refine ⟨t, 2 + k1 + 1 + 1, by omega, Steps.of_eq (((hst0.trans hgb1).trans hstBr).trans hstF) (by omega) (by omega),
      ?_, ?_,
      ((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregsBr (fun _ h => h) (fun _ h => h)).trans
        (SymState.regsPreserved usPresFail s2 _) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil usMemFail s2 _ a, hmemBr a, hmem1 a, hmem01 a]⟩
    · simp only [ht, SymState.toState_pc, usSymFail.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 170)) (BitVec.ofNat 64 (4 * 1))
    · rw [if_neg hpad]; simp only [ht, SymState.toState_getReg, usSymFail.res, RegFile.get, E.eval]

/-! ### 5. Top-Level `Steps` / `SimRun` Theorems & `verifyImage` Specialization -/

theorem unpackSig_spec {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_lo : 0x10000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hro : RoDataAt s) :
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 27445 ∧ cyc ≤ 38329 ∧ Steps image s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved unpackSigClob s t ∧
      MemEqOutside (unpackSigRanges (s.getReg .x2)) s t ∧
      RoDataAt t ∧
      (match decodeSig (readBuffer s LAYOUT_SIG S_BYTES) with
       | some p => t.getReg .x10 = 0#64 ∧ CtrsAt t p.ctrsHt ∧ NarrSigAt t p
       | none   => t.getReg .x10 = 1#64) := by
  let sig := readBuffer s LAYOUT_SIG S_BYTES
  let smallVal := (sig.extractLsb' 0 1161).toNat
  -- Prologue
  obtain ⟨s1, hpro, hs1pc, hs1_8, hs1_9, hs1_18, hstk1, hregsPro, hmemPro⟩ :=
    us_prologue hcode s hpc hsp_lo hsp_hi hsp8
  have hro1 : RoDataAt s1 := fun off hoff => by
    have ha := roData_addr_toNat off hoff
    rw [MemEqOutside.getByte hmemPro (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨by omega, hsp8⟩) _ (by
      intro rng hrng
      simp only [List.mem_singleton] at hrng; subst hrng
      rw [ha]; exact Or.inr (by omega))]
    exact hro off hoff
  have hsig1 : readBuffer s1 LAYOUT_SIG S_BYTES = sig := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hb' : b < 8 * S_BYTES := by unfold S_BYTES at *; omega
    rw [readBuffer_sig_getLsbD s1 hb', readBuffer_sig_getLsbD s hb']
    unfold SigBit
    rw [hmemPro (sigW (b / 64)) (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
      have hwn : (sigW (b / 64)).toNat = 0x50 + 8 * (b / 64) := by
        unfold sigW; rw [BitVec.toNat_ofNat]; unfold S_BYTES at hb'; omega
      rw [hwn]; exact Or.inl (by unfold S_BYTES at hb'; omega))]
  -- Stage 1..4 on `s1` (`MemEqOutside unpackBodyRanges s1 _`)
  obtain ⟨s2, k1, hk1, hst1, hs2pc, hs2_8, hs2_9, hs2_18, hregs1, hmem1, ls1, hlen1, hok1, hlimbs1, hof1⟩ :=
    us_stage1 hcode hgb s1 s1 hs1pc hs1_8 hs1_9 hs1_18 (MemEqOutside.refl _ _)
  rw [hsig1] at hof1
  have hof1' : FracCodec.ofLimbs ls1 = smallVal / (smallRadices.take 0).prod := by
    rw [List.take_zero, List.prod_nil, Nat.div_one]; exact hof1
  obtain ⟨s3, ls2, hst2, hs3pc, hs3_9, hlen2, hok2, hlimbs2, hof2, hctrs2, hregs2, hmem2⟩ :=
    us_ctr_loop hcode hdm smallVal 3 0 (by decide) ls1 s2 hs2pc hs2_8 hs2_9 hs2_18
      (memEq_roData hmem1 hro1) hlen1 hok1 hlimbs1 hof1' (fun _ h => by omega)
  obtain ⟨s4, ls3, hst3, hs4pc, hs4_8, hs4_9, hs4_20, hlen3, hok3, hlimbs3, hof3, hnarr3, hregs3, hmem3⟩ :=
    us_stage3 hcode hdm smallVal ls2 s3 hs3pc hs3_9 hlen2 hok2 hlimbs2 hof2
  obtain ⟨s5, ls4, hst4, hs5pc, hs5_9, hlen4, hok4, hlimbs4, hof4, hnarr4, hregs4, hmem4⟩ :=
    us_stage4 hcode hdm smallVal ls3 s4 hs4pc hs4_8 hs4_9 hs4_20 hlen3 hok3 hlimbs3 hof3 hnarr3
  have hmem15 : MemEqOutside unpackBodyRanges s1 s5 :=
    ((hmem1.trans hmem2).trans (memEq_rest_to_body hmem3)).trans (memEq_rest_to_body hmem4)
  have hregs15 : RegsPreserved usBodyClob s1 s5 :=
    (((hregs1.trans hregs2 (fun _ h => h) (fun _ h => h)).trans hregs3 (fun _ h => h) (fun _ h => h)).trans
      hregs4 (fun _ h => h) (fun _ h => h))
  -- ZInit (`105..108`)
  have hsubZI : CodeAt image (base + BitVec.ofNat 64 (4 * 105)) usBlkZInit := us_sub hcode 105 4 (by decide)
  have hstZI : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc usSymZInit usIndepZInit hsubZI s5 hs5pc trivial) rfl rfl
  set s6 := usSymZInit.res.st.toState s5 (usSymZInit.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 105) - 0x1000#64)) with hs6
  have hs6pc : s6.pc = base + BitVec.ofNat 64 (4 * 109) := by
    simp only [hs6, SymState.toState_pc, usSymZInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 105)) (BitVec.ofNat 64 (4 * 4))
  have hs6_5 : s6.getReg .x5 = limbA 0 := by
    simp only [hs6, SymState.toState_getReg, usSymZInit.res, RegFile.get, E.eval]; rfl
  have hs6_6 : s6.getReg .x6 = limbA 37 := by
    simp only [hs6, SymState.toState_getReg, usSymZInit.res, RegFile.get, E.eval]; rfl
  have hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs6, SymState.toState_getReg, usSymZInit.res, RegFile.get, E.eval, hs5_9]
  have hregsZI : RegsPreserved usBodyClob s5 s6 := SymState.regsPreserved usPresZInit s5 _
  have hmemZI : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemZInit s5 _
  have hlimbs6 : LimbsAt s6 ls4 := fun i hi => by
    have := hlimbs4 i hi; unfold MachineState.getWord32; simp only [hmemZI]; exact this
  have hmem16 : MemEqOutside unpackBodyRanges s1 s6 := hmem15.trans (fun a _ => hmemZI a)
  have hregs16 : RegsPreserved usBodyClob s1 s6 := hregs15.trans hregsZI (fun _ h => h) (fun _ h => h)
  by_cases hfit : smallVal < smallRadices.prod
  · -- Range fits: `us_zchk` passes -> Stage 6 -> Stage 7 -> Stage 8 -> Epilogue
    have hq0 : FracCodec.ofLimbs ls4 = 0 := by rw [hof4, Nat.div_eq_zero_iff]; exact Or.inr hfit
    have hzero4 : ∀ j < 37, ls4.getD j 0 = 0 := by
      have := (ofLimbs_eq_zero_iff hok4).mp hq0
      simpa [hlen4, N_LIMBS, SMALL_LIMBS] using this
    obtain ⟨s7, hzp, hs7pc, hs7_9, hregsZP, hmemZP⟩ :=
      us_zchk_pass hcode ls4 hlen4 hzero4 36 0 (by decide) s6 hs6pc hs6_5 hs6_6 hs6_9 hlimbs6
    have hmem17 : MemEqOutside unpackBodyRanges s1 s7 := hmem16.trans (fun a _ => hmemZP a)
    have hregs17 : RegsPreserved usBodyClob s1 s7 := hregs16.trans hregsZP (fun _ h => h) (fun _ h => h)
    obtain ⟨s8, k6, hk6, hst6, hs8pc, hs8_8, hs8_9, hs8_18, hnarr177, hregs6, hmem6, hkeepN, hkeepC⟩ :=
      us_stage6 hcode hgb s1 s7 hs7pc hs7_9 hmem17
    have hmem18 : MemEqOutside unpackBodyRanges s1 s8 := hmem17.trans hmem6
    have hregs18 : RegsPreserved usBodyClob s1 s8 := hregs17.trans hregs6 (fun _ h => h) (fun _ h => h)
    -- `ds` properties from `FracCodec.decodeChecked smallRadices smallVal = some ds`
    let ds := FracCodec.decode smallRadices smallVal
    have hval_ds : FracCodec.valid smallRadices ds = true := FracCodec.valid_decode hfit
    have hds_valid := (valid_iff_getD smallRadices ds).mp hval_ds
    have hds_len : ds.length = 181 := hds_valid.1.trans smallRadices_len
    have hds5 : ∀ i < 5, ds.getD (4 + i) 0 < 141 := fun i hi => by
      have hlt := hds_valid.2 (4 + i) (by rw [hds_len]; omega)
      have hr : smallRadices.getD (4 + i) 0 = 141 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [smallRadices_len]; omega),
          Option.getD_some, smallRadices_getElem_s1 (by omega) (by omega)]
      exact hr ▸ hlt
    have hds67 : ∀ i, 5 ≤ i → i < 177 → ds.getD (4 + i) 0 < 67 := fun i h5 hi => by
      have hlt := hds_valid.2 (4 + i) (by rw [hds_len]; omega)
      have hr : smallRadices.getD (4 + i) 0 = 67 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [smallRadices_len]; omega),
          Option.getD_some, smallRadices_getElem_hi (by omega) (by omega)]
      exact hr ▸ hlt
    have hs8_hi : ∀ idx < 177, s8.getMem (narrAddr idx + 16#64) = BitVec.ofNat 64 (ds.getD (4 + idx) 0) := by
      intro idx hidx
      rw [hkeepN idx hidx, hmemZP, hmemZI, hnarr4 idx hidx]
    obtain ⟨s9, k7, hk7, hst7, hs9pc, hs9_9, hnodes9, hkeep177, hregs7, hmem7⟩ :=
      us_rlo_loop hcode hgb s1 ds hds5 hds67 176 0 (by decide) s8 hs8pc hs8_8
        (by simpa [rloBitPos] using hs8_9) hs8_18 hmem18 (fun _ h => by omega) (fun idx _ hidx => hs8_hi idx hidx)
    have hmem19 : MemEqOutside unpackBodyRanges s1 s9 := hmem18.trans (memEq_narr_to_body hmem7)
    have hregs19 : RegsPreserved usBodyClob s1 s9 := hregs18.trans hregs7 (fun _ h => h) (fun _ h => h)
    obtain ⟨s10, k8, hk8, hst8, hs10pc, hs10_10, hregs8, hmem8⟩ :=
      us_stage8 hcode hgb s1 s9 hs9pc hs9_9 hmem19
    have hmem110 : MemEqOutside unpackBodyRanges s1 s10 := hmem19.trans (fun a _ => hmem8 a)
    have hregs110 : RegsPreserved usBodyClob s1 s10 := hregs19.trans hregs8 (fun _ h => h) (fun _ h => h)
    have hstk10 : StackSaved s (s.getReg .x2) s10 :=
      stackSaved_pres hsp_lo hstk1 (hregs110 .x2 (by decide)) hmem110
    have hregsFull : RegsPreserved (.x2 :: usBodyClob) s s10 :=
      hregsPro.trans hregs110 (fun _ h => h) (fun r hr => List.mem_cons_of_mem _ hr)
    obtain ⟨t, hepi, htpc, ht10, hregsAll, hmemEpi⟩ :=
      us_epilogue hcode s s10 hs10pc hsp_lo hsp_hi hsp8 hstk10 hregsFull
    have hmemAll : MemEqOutside (unpackSigRanges (s.getReg .x2)) s t :=
      ((memEq_stack_to_sig (s.getReg .x2) hmemPro).trans (memEq_body_to_sig _ hmem110)).trans
        (fun a _ => hmemEpi a)
    have hro_t : RoDataAt t := by
      have hro10 := memEq_roData hmem110 hro1
      intro off hoff; rw [MemEqOutside.getByte (ranges := []) (fun a _ => hmemEpi a) (fun _ h => by cases h) _ (fun _ h => by cases h)]
      exact hro10 off hoff
    have hstepsAll := ((((((((hpro.trans hst1).trans hst2).trans hst3).trans hst4).trans hstZI).trans hzp).trans hst6).trans hst7).trans (hst8.trans hepi)
    refine ⟨t, 11 + k1 + 1264 + 660 + 13408 + 4 + 148 + k6 + k7 + k8 + 9,
      11 + k1 + 2152 + 1134 + 22930 + 4 + 148 + k6 + k7 + k8 + 9,
      by have : rloRemBudget 0 = 10832 := (by decide); omega,
      by have : rloRemBudget 0 = 10832 := (by decide); omega,
      Steps.of_eq hstepsAll (by omega) (by omega), htpc, hregsAll, hmemAll, hro_t, ?_⟩
    have hdc : FracCodec.decodeChecked smallRadices smallVal = some ds := by
      simp [FracCodec.decodeChecked, hfit, ds]
    have hctrs_toNat : ∀ l : Fin D_LAYERS, (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)).toNat = 0x1340 + 8 * l.val := fun l => by
      have := l.isLt; unfold D_LAYERS at this
      rw [ADDR_CTRS, BitVec.toNat_add, show (0x1340#64 : Word).toNat = 0x1340 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hpad : sig.getLsbD 22807 = false
    · have hdec_some : decodeSig sig = some {
          r      := sig.extractLsb' 1161 97
          ctrsHt := fun l => ds.getD l.val 0
          step1  := fun k => slotOfParts (sig.extractLsb' (1258 + 121 * k.val) 121) (ds.getD (4 + k.val) 0)
          chains := fun k => chainOfParts (sig.extractLsb' (1863 + 122 * k.val) 122) (ds.getD (9 + k.val) 0)
          merkle := fun k => merkleOfParts (sig.extractLsb' (17967 + 121 * k.val) 121) (ds.getD (141 + k.val) 0) } := by
        unfold decodeSig; rw [if_pos hpad, show (sig.extractLsb' 0 1161).toNat = smallVal from rfl, hdc]
      rw [show readBuffer s LAYOUT_SIG S_BYTES = sig from rfl, hdec_some]
      refine ⟨by rw [ht10, hs10_10, hsig1, if_pos hpad], fun l => ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmemEpi, hmem8]
        rw [hmem7 _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          rw [hctrs_toNat l]; have := l.isLt; unfold D_LAYERS at this; omega)]
        rw [hkeepC l, hmemZP, hmemZI]
        rw [hmem4 _ (fun rng hrng => by
          simp only [unpackRestRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rw [hctrs_toNat l]; have := l.isLt; unfold D_LAYERS at this
          rcases hrng with rfl | rfl <;> omega)]
        rw [hmem3 _ (fun rng hrng => by
          simp only [unpackRestRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rw [hctrs_toNat l]; have := l.isLt; unfold D_LAYERS at this
          rcases hrng with rfl | rfl <;> omega)]
        exact hctrs2 l.val l.isLt
      · intro k
        have hn := hnodes9 k.val (by have := k.isLt; unfold STEP1_SLOTS at *; omega)
        have heq := rlo_node_eq_sig sig ds k.val (by have := k.isLt; unfold STEP1_SLOTS at *; omega)
        simp only [show k.val < 5 from k.isLt, ↓reduceDIte] at heq
        rw [hsig1, heq] at hn
        refine ⟨?_, ?_, ?_⟩
        · rw [hmemEpi, hmem8]; exact hn.1
        · rw [hmemEpi, hmem8]; exact hn.2.1
        · rw [hmemEpi, hmem8]; exact hn.2.2
      · intro k
        have hn := hnodes9 (5 + k.val) (by have := k.isLt; unfold CHAIN_SLOTS at *; omega)
        have heq := rlo_node_eq_sig sig ds (5 + k.val) (by have := k.isLt; unfold CHAIN_SLOTS at *; omega)
        simp only [show ¬ 5 + k.val < 5 by omega, show 5 + k.val < 137 by have := k.isLt; unfold CHAIN_SLOTS at *; omega,
          ↓reduceDIte, show 5 + k.val - 5 = k.val by omega] at heq
        rw [hsig1, heq] at hn
        unfold STEP1_SLOTS
        refine ⟨?_, ?_, ?_⟩
        · rw [hmemEpi, hmem8]; exact hn.1
        · rw [hmemEpi, hmem8]; exact hn.2.1
        · rw [hmemEpi, hmem8]; exact hn.2.2
      · intro k
        have hn := hnodes9 (137 + k.val) (by have := k.isLt; unfold MERKLE_SLOTS at *; omega)
        have heq := rlo_node_eq_sig sig ds (137 + k.val) (by have := k.isLt; unfold MERKLE_SLOTS at *; omega)
        simp only [show ¬ 137 + k.val < 5 by omega, show ¬ 137 + k.val < 137 by omega,
          ↓reduceDIte, show 137 + k.val - 137 = k.val by omega] at heq
        rw [hsig1, heq] at hn
        unfold STEP1_SLOTS CHAIN_SLOTS
        refine ⟨?_, ?_, ?_⟩
        · rw [hmemEpi, hmem8]; exact hn.1
        · rw [hmemEpi, hmem8]; exact hn.2.1
        · rw [hmemEpi, hmem8]; exact hn.2.2
      · have hn : NarrAt s9 TOTAL_NODES ((sig.extractLsb' 1161 97).zeroExtend 129) := by
          rw [← hsig1]
          refine ⟨?_, ?_, ?_⟩
          · simpa [TOTAL_NODES, BitVec.add_zero] using (hkeep177 0 (by decide) (by decide)).trans hnarr177.1
          · exact (hkeep177 8 (by decide) (by decide)).trans hnarr177.2.1
          · exact (hkeep177 16 (by decide) (by decide)).trans hnarr177.2.2
        refine ⟨?_, ?_, ?_⟩
        · rw [hmemEpi, hmem8]; exact hn.1
        · rw [hmemEpi, hmem8]; exact hn.2.1
        · rw [hmemEpi, hmem8]; exact hn.2.2
    · have hdec_none : decodeSig sig = none := by unfold decodeSig; rw [if_neg hpad]
      rw [show readBuffer s LAYOUT_SIG S_BYTES = sig from rfl, hdec_none]
      rw [ht10, hs10_10, hsig1, if_neg hpad]
  · -- Range overflow: `us_zchk_fail` -> Epilogue
    have hq_ne : FracCodec.ofLimbs ls4 ≠ 0 := by
      rw [hof4]; intro h0; rw [Nat.div_eq_zero_iff] at h0
      rcases h0 with h0 | hlt
      · have := smallRadices_pos; have hprod : 0 < smallRadices.prod := FracCodec.prod_pos this; omega
      · exact hfit hlt
    have hne_exists : ∃ j, 0 ≤ j ∧ j < 37 ∧ ls4.getD j 0 ≠ 0 := by
      by_contra hnone
      have hz : ∀ j < ls4.length, ls4.getD j 0 = 0 := fun j hj => by
        by_contra hj0; exact hnone ⟨j, by omega, by rw [hlen4] at hj; exact hj, hj0⟩
      exact hq_ne ((ofLimbs_eq_zero_iff hok4).mpr hz)
    obtain ⟨s7, kzf, hkzf, hzf, hs7pc, hs7_10, hregsZF, hmemZF⟩ :=
      us_zchk_fail hcode ls4 hlen4 36 0 (by decide) hne_exists s6 hs6pc hs6_5 hs6_6 hlimbs6
    have hmem17 : MemEqOutside unpackBodyRanges s1 s7 := hmem16.trans (fun a _ => hmemZF a)
    have hregs17 : RegsPreserved usBodyClob s1 s7 := hregs16.trans hregsZF (fun _ h => h) (fun _ h => h)
    have hstk7 : StackSaved s (s.getReg .x2) s7 :=
      stackSaved_pres hsp_lo hstk1 (hregs17 .x2 (by decide)) hmem17
    have hregsFull : RegsPreserved (.x2 :: usBodyClob) s s7 :=
      hregsPro.trans hregs17 (fun _ h => h) (fun r hr => List.mem_cons_of_mem _ hr)
    obtain ⟨t, hepi, htpc, ht10, hregsAll, hmemEpi⟩ :=
      us_epilogue hcode s s7 hs7pc hsp_lo hsp_hi hsp8 hstk7 hregsFull
    have hmemAll : MemEqOutside (unpackSigRanges (s.getReg .x2)) s t :=
      ((memEq_stack_to_sig (s.getReg .x2) hmemPro).trans (memEq_body_to_sig _ hmem17)).trans
        (fun a _ => hmemEpi a)
    have hro_t : RoDataAt t := by
      have hro7 := memEq_roData hmem17 hro1
      intro off hoff; rw [MemEqOutside.getByte (ranges := []) (fun a _ => hmemEpi a) (fun _ h => by cases h) _ (fun _ h => by cases h)]
      exact hro7 off hoff
    have hstepsAll := ((((((hpro.trans hst1).trans hst2).trans hst3).trans hst4).trans hstZI).trans hzf).trans hepi
    have hdc : FracCodec.decodeChecked smallRadices smallVal = none := by
      simp [FracCodec.decodeChecked, hfit]
    have hdec_none : decodeSig sig = none := by
      unfold decodeSig
      by_cases hp : sig.getLsbD 22807 = false
      · rw [if_pos hp, show (sig.extractLsb' 0 1161).toNat = smallVal from rfl, hdc]
      · rw [if_neg hp]
    refine ⟨t, 11 + k1 + 1264 + 660 + 13408 + 4 + kzf + 9,
      11 + k1 + 2152 + 1134 + 22930 + 4 + kzf + 9, by omega, by omega,
      Steps.of_eq hstepsAll (by omega) (by omega), htpc, hregsAll, hmemAll, hro_t, ?_⟩
    rw [show readBuffer s LAYOUT_SIG S_BYTES = sig from rfl, hdec_none, ht10, hs7_10]

theorem unpackSig_simRun {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_lo : 0x10000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hro : RoDataAt s) :
    SimRun image s (pure (decodeSig (readBuffer s LAYOUT_SIG S_BYTES))) 27445
      (fun t out c =>
        c.steps ≤ 27445 ∧ c.cycles ≤ 38329 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved unpackSigClob s t ∧
        MemEqOutside (unpackSigRanges (s.getReg .x2)) s t ∧
        RoDataAt t ∧
        (match out with
         | some p => t.getReg .x10 = 0#64 ∧ CtrsAt t p.ctrsHt ∧ NarrSigAt t p
         | none   => t.getReg .x10 = 1#64)) := by
  obtain ⟨t, k, cyc, hk, hcyc, hst, htpc, hregs, hmem, hro_t, hout⟩ :=
    unpackSig_spec hcode hgb hdm s hpc hsp_lo hsp_hi hsp8 hro
  exact (SimRun.of_steps_val (decodeSig (readBuffer s LAYOUT_SIG S_BYTES)) hst).conseq hk
    (fun u out c ⟨hu, ho, hc⟩ _ => by
      subst hu ho hc
      exact ⟨hk, hcyc, rfl, rfl, htpc, hregs, hmem, hro_t, hout⟩)

theorem unpackSig_verify_spec
    (s : MachineState) (hpc : s.pc = VR_PC_unpack_sig)
    (hsp_lo : 0x10000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hro : RoDataAt s) :
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 27445 ∧ cyc ≤ 38329 ∧ cyc ≤ 45000 ∧ Steps verifyImage s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved unpackSigClob s t ∧
      MemEqOutside (unpackSigRanges (s.getReg .x2)) s t ∧
      RoDataAt t ∧
      (match decodeSig (readBuffer s LAYOUT_SIG S_BYTES) with
       | some p => t.getReg .x10 = 0#64 ∧ CtrsAt t p.ctrsHt ∧ NarrSigAt t p
       | none   => t.getReg .x10 = 1#64) := by
  have hgb : CodeAt verifyImage (VR_PC_unpack_sig - 0x44#64) getBitsCode := by
    rw [show VR_PC_unpack_sig - 0x44#64 = VR_PC_get_bits from rfl]
    exact codeAt_VR_get_bits
  have hdm : CodeAt verifyImage (VR_PC_unpack_sig - 0x80#64) divModLimbsCode := by
    rw [show VR_PC_unpack_sig - 0x80#64 = VR_PC_divmod_limbs from rfl]
    exact codeAt_VR_divmod_limbs
  obtain ⟨t, k, cyc, hk, hcyc, hst, htpc, hregs, hmem, hro_t, hout⟩ :=
    unpackSig_spec codeAt_VR_unpack_sig hgb hdm s hpc hsp_lo hsp_hi hsp8 hro
  exact ⟨t, k, cyc, hk, hcyc, by omega, hst, htpc, hregs, hmem, hro_t, hout⟩

end ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack

