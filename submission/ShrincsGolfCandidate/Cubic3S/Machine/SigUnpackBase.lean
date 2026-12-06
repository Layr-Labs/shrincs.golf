import ShrincsGolfCandidate.Lib.FracCodec
import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackBlocksA
import ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackBlocksB

/-!
# `Cubic3S` signature unpacking: pure lemmas and shared helpers (`SigUnpackBase.lean`)

Split of the former monolithic `SigUnpack.lean`; the literal RV64IM blocks live in the generated
`SigUnpackBlocksA` / `SigUnpackBlocksB` (`tools/lean_emit_v2.py`, sha256-pinned to `Images.lean`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack

theorem us_toNat_ofNat (n k : Nat) : (BitVec.ofNat n k).toNat = k % 2 ^ n := BitVec.toNat_ofNat n k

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
open ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackBlocks


/-! ### 1. State Predicates (`CtrsAt`, `NarrSigAt`) & Local `RODATA` Counter Helper -/

def CtrsAt (s : MachineState) (ctrs : Fin D_LAYERS → Nat) : Prop :=
  ∀ l : Fin D_LAYERS,
    s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (ctrs l)

def NarrSigAt (s : MachineState) (p : ParsedSig) : Prop :=
  (∀ k : Fin STEP1_SLOTS, NarrAt s k.val (p.step1 k)) ∧
  (∀ k : Fin CHAIN_SLOTS, NarrAt s (STEP1_SLOTS + k.val) (p.chains k)) ∧
  (∀ k : Fin MERKLE_SLOTS, NarrAt s (STEP1_SLOTS + CHAIN_SLOTS + k.val) (p.merkle k)) ∧
  NarrAt s TOTAL_NODES (p.r.zeroExtend 129)

def roByte (off : Nat) : BitVec 8 := roData.getD off 0#8
def roU16  (off : Nat) : BitVec 16 := roByte (off + 1) ++ roByte off
def roU32  (off : Nat) : BitVec 32 := roU16 (off + 2) ++ roU16 off
def roU64  (off : Nat) : BitVec 64 := roU32 (off + 4) ++ roU32 off

theorem getByte_eq_extractByte_of_aligned (s : MachineState) (a : Word) (k : Nat)
    (hal : a.toNat % 8 = 0) (hk : k < 8) (hbound : a.toNat + 8 < 2 ^ 64) :
    s.getByte (a + BitVec.ofNat 64 k) = extractByte (s.getMem a) k := by
  have h := getByte_aligned_eq s a hal 0 k hk (by omega)
  have h1 : BitVec.ofNat 64 (a.toNat + (8 * 0 + k)) = a + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [← h1, h, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]

theorem roData_getMem {s : MachineState} (h : RoDataAt s) (off : Nat)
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
      repeat' (split_ifs with h1 h2 h3 <;> try omega)
      all_goals (congr 2 <;> omega)

set_option maxRecDepth 90000 in
theorem ro_htMaxCtr (l : Fin 4) :
    roU64 (400 + 64 * l.val + 0x20) = BitVec.ofNat 64 (htMaxCtr l.val) := by
  fin_cases l <;> decide

theorem roData_htMaxCtr {s : MachineState} (h : RoDataAt s) (l : Fin 4) :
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

theorem testBit_ofLimbs_cons {l : Nat} {ls : List Nat} (hl : l < 2 ^ 32) (b : Nat) :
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

theorem testBit_word32_sig (s : MachineState) {w : BitVec 32} {pos n : Nat} (hn : n ≤ 32)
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

theorem decode_mod_prod : ∀ (rs : List Nat) (v : Nat),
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

theorem decode_append : ∀ (rs₁ rs₂ : List Nat) (_hrs₁ : ∀ r ∈ rs₁, 0 < r) (v : Nat),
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

theorem decode_pow_chunk (r k : Nat) :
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

theorem nodeOfParts_regs {k H sh rsh : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (hH : H ≤ 2 ^ 64)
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
    simp only [lo, us_toNat_ofNat, Nat.mod_eq_of_lt hlo_lt]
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

theorem decode_sw_a2_t0 : decodeInstruction 0x00c2a023#32 = some (.base (.SW .x5 .x12 0#12)) := rfl
theorem decode_lwu_t2_t0 : decodeInstruction 0x0002e383#32 = some (.base (.LWU .x7 .x5 0#12)) := rfl

def unpackSigClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29]

/-! ### 4. Refinement Helpers, Stack Frame, and Stage-by-Stage Proofs -/

def unpackBodyRanges : List (Nat × Nat) :=
  [(0x1340, 0x1380), (0x1600, 0x1700), (0x2000, 0x3640)]

def unpackSigRanges (sp : Word) : List (Nat × Nat) :=
  (sp.toNat - 64, sp.toNat) :: unpackBodyRanges

theorem unpackBodyRanges_aligned :
    ∀ rng ∈ unpackBodyRanges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [unpackBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl <;> decide

theorem memEq_body_to_sig (sp : Word) {s t : MachineState}
    (h : MemEqOutside unpackBodyRanges s t) : MemEqOutside (unpackSigRanges sp) s t := by
  intro a ha; apply h
  intro rng hrng; exact ha rng (List.mem_cons_of_mem _ hrng)

theorem memEq_stack_to_sig (sp : Word) {s t : MachineState}
    (h : MemEqOutside [(sp.toNat - 64, sp.toNat)] s t) : MemEqOutside (unpackSigRanges sp) s t := by
  intro a ha; apply h
  intro rng hrng
  simp only [List.mem_singleton] at hrng
  subst hrng; exact ha (sp.toNat - 64, sp.toNat) List.mem_cons_self

theorem memEq_sigBit {s t : MachineState} (hmem : MemEqOutside unpackBodyRanges s t)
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

theorem memEq_readBuffer_sig {s t : MachineState} (hmem : MemEqOutside unpackBodyRanges s t) :
    readBuffer t LAYOUT_SIG S_BYTES = readBuffer s LAYOUT_SIG S_BYTES := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hb' : b < 8 * S_BYTES := by unfold S_BYTES at *; omega
  rw [readBuffer_sig_getLsbD t hb', readBuffer_sig_getLsbD s hb', memEq_sigBit hmem hb']

theorem memEq_roData {s t : MachineState} (hmem : MemEqOutside unpackBodyRanges s t)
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

theorem memEq_rest_to_body {s t : MachineState}
    (h : MemEqOutside unpackRestRanges s t) : MemEqOutside unpackBodyRanges s t := by
  intro a ha; apply h
  intro rng hrng; exact ha rng (List.mem_cons_of_mem _ hrng)

theorem memEq_of_limbs {s t : MachineState}
    (h : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) :
    MemEqOutside unpackRestRanges s t := by
  intro a ha; apply h
  exact ha (0x1600, 0x1700) (by simp [unpackRestRanges])

theorem memEq_of_setWord32_limb {i : Nat} (hi : i < N_LIMBS)
    (s : MachineState) (w : BitVec 32) :
    MemEqOutside unpackBodyRanges s (s.setWord32 (limbA i) w) := by
  intro a ha
  apply getMem_setWord32_ne
  apply limbA_frame (by unfold N_LIMBS SMALL_LIMBS at hi; omega)
  exact ha (0x1600, 0x1700) (by simp [unpackBodyRanges])

def StackSaved (s0 : MachineState) (sp : Word) (t : MachineState) : Prop :=
  t.getReg .x2 = sp - 64#64 ∧
  t.getMem (sp - 64#64) = s0.getReg .x1 ∧
  t.getMem (sp - 56#64) = s0.getReg .x8 ∧
  t.getMem (sp - 48#64) = s0.getReg .x9 ∧
  t.getMem (sp - 40#64) = s0.getReg .x18 ∧
  t.getMem (sp - 32#64) = s0.getReg .x19 ∧
  t.getMem (sp - 24#64) = s0.getReg .x20 ∧
  t.getMem (sp - 16#64) = s0.getReg .x21

theorem stackSaved_pres {s0 : MachineState} {sp : Word} (hsp : 0x10000 ≤ sp.toNat)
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

theorem ctrsAt_of_limbs {s t : MachineState} {ctrs : Fin D_LAYERS → Nat}
    (hc : CtrsAt s ctrs) (h : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) :
    CtrsAt t ctrs := fun l => by
  rw [h _ (by
    rw [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := l.isLt; unfold D_LAYERS at this; omega)]
  exact hc l

theorem narrAddr_toNat {idx : Nat} (hidx : idx ≤ 178) :
    (narrAddr idx).toNat = 0x2000 + 32 * idx := by
  unfold narrAddr; rw [BitVec.toNat_ofNat]; omega

theorem narrAddr_off_toNat {idx off : Nat} (hidx : idx ≤ 177) (hoff : off ≤ 24) :
    (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
  rw [BitVec.toNat_add, narrAddr_toNat (by omega), BitVec.toNat_ofNat]; omega

theorem narrAddr_valid {idx off : Nat} (hidx : idx ≤ 177) (hoff : off ≤ 24) (hal : off % 8 = 0) :
    accessValid (narrAddr idx + BitVec.ofNat 64 off) 8 = true :=
  accessValid_of_nat _ 8 (by rw [narrAddr_off_toNat hidx hoff]; unfold MEMORY_BYTES; omega)
    (by rw [narrAddr_off_toNat hidx hoff]; omega)

theorem bv_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem bv32_zeroExtend_toNat (w : BitVec 32) : (w.zeroExtend 64).toNat = w.toNat := by
  change (BitVec.setWidth 64 w).toNat = w.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans w.isLt (by decide))]

theorem bv32_zeroExtend_eq_zero_iff (w : BitVec 32) :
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

theorem ofLimbs_eq_zero_iff : ∀ {ls : List Nat}, FracCodec.LimbsOK ls →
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

theorem bv_toNat_lt_of_getLsbD_false (w : Word) {n : Nat} (hn : n < 64)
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

theorem testBit_eq_decide (x j : Nat) :
    x.testBit j = decide ((x / 2 ^ j) % 2 = 1) := by
  rw [← Nat.testBit_zero (x / 2 ^ j)]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

theorem testBit_add_mul_pow64 (a b j : Nat) (ha : a < 2 ^ 64) :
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

theorem extractLsb'_split_64 {sig : Bytes S_BYTES} {pos k : Nat}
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

theorem getReg_setWord32 (s : MachineState) (a : Word) (w : BitVec 32) (r : Reg) :
    (s.setWord32 a w).getReg r = s.getReg r := rfl

theorem sp_add_off (sp v : Word) (k : Nat) (hv : v.toNat = 2 ^ 64 - k)
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64) :
    sp + v = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]
  have := sp.isLt; omega

theorem us_prologue {image : Image} {base : Word} (hcode : CodeAt image base unpackSigCode)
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
    simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using usBlkPro_at hcode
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

theorem us_epilogue {image : Image} {base : Word} (hcode : CodeAt image base unpackSigCode)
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
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 171)) usBlkEpi := usBlkEpi_at hcode
  have hadd : ∀ k ≤ 48, (sp - 64#64) + BitVec.ofNat 64 k = sp - BitVec.ofNat 64 (64 - k) := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, us_toNat_ofNat]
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

theorem bv_and_not_one_eq_of_even (w : Word) (heven : w.toNat % 2 = 0) :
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

theorem us_call_getBits {image : Image} {base : Word}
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
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, us_toNat_ofNat]; omega]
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

theorem us_call_divModLimbs {image : Image} {base : Word}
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
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, us_toNat_ofNat]; omega]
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

theorem gb_sub_body : ∀ r ∈ (.x1 :: getBitsClob), r ∈ usBodyClob := by
  intro r hr
  simp only [getBitsClob, usBodyClob, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem dm_sub_body : ∀ r ∈ (.x1 :: divModLimbsClob), r ∈ usBodyClob := by
  intro r hr
  simp only [divModLimbsClob, usBodyClob, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem memEq_narr_to_rest {s t : MachineState}
    (h : MemEqOutside [(0x2000, 0x3640)] s t) : MemEqOutside unpackRestRanges s t := by
  intro a ha; apply h; intro rng hrng
  simp only [List.mem_singleton] at hrng; subst hrng
  exact ha (0x2000, 0x3640) (by simp [unpackRestRanges])

theorem memEq_narr_to_body {s t : MachineState}
    (h : MemEqOutside [(0x2000, 0x3640)] s t) : MemEqOutside unpackBodyRanges s t :=
  memEq_rest_to_body (memEq_narr_to_rest h)

theorem limbsAt_of_narr_memEq {s t : MachineState} {ls : List Nat}
    (h : MemEqOutside [(0x2000, 0x3640)] s t) (hl : LimbsAt s ls) : LimbsAt t ls := fun i hi => by
  have hi' : i < 37 := by unfold N_LIMBS SMALL_LIMBS at hi; exact hi
  have := hl i hi; unfold MachineState.getWord32
  rw [h _ (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng
    rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
  exact this

theorem ctrsAt_of_narr_memEq {s t : MachineState} {ctrs : Fin D_LAYERS → Nat}
    (h : MemEqOutside [(0x2000, 0x3640)] s t) (hc : CtrsAt s ctrs) : CtrsAt t ctrs := fun l => by
  rw [h _ (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng
    rw [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := l.isLt; unfold D_LAYERS at this; omega)]
  exact hc l


end ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack
