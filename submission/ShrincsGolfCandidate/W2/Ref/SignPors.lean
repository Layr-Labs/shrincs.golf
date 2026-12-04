import ShrincsGolfCandidate.W2.Ref.SignBlocks
import ShrincsGolfCandidate.W2.Ref.SignFors
import ShrincsGolfCandidate.W2.Ref.SignHtDriver
import ShrincsGolfCandidate.W2.Ref.PorsCheck

/-!
# Wave 3 (`S = 3,987 B`) Sign Refinement — `procPorsSign` (`idx 202..389`)

Proves exact `OracleComp HashSpec` refinement and universal step/cycle ceilings for
`W2.Prog.Sign.porsSignCode` (`idx 202..389`, 188 instructions) matching `W2.Spec.forsSign`:
1. `exec_porsPairLoop` (`211..298` -> `299`): `65,536` iterations matching `porsGenPairs`
   (`196,608` compressions), harvesting the `9` sorted leaf secrets into `PORS_VALS[0..9)` on the
   fly and populating `PORS_BUF_BASE[0..2^17)`.
2. `exec_porsOctLoop` (`311..337` -> `338`): pure-step Octopus sibling harvest matching `octStep`,
   copying each sibling from `PORS_BUF_BASE` to `sigPtr` and updating `PORS_IDXS` in-place.
3. `exec_porsFoldPairs` (`346..370` -> `371`) & `exec_porsFoldLevels` (`309..374` -> `375`):
   17-level in-place Merkle fold matching `porsFoldLevels` (`131,071` compressions).
4. `exec_porsPadLoop` (`377..384` -> `385`) & `exec_porsSign` (`202..389` -> `ret`):
   zero-padding remaining `94 - authUsed` auth slots to `0x704 = ADDR_SIGNATURE + OFF_HT_L0`,
   proving `ForsSigBytesLoaded forsSig` and returning `(lo64 root, hi64 root)` in `(a0, a1)` with
   exact `FORS_SIGN_COMPRESSIONS = 327,679` compressions.
-/

namespace ShrincsGolfCandidate.W2.Ref.SignPors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolfCandidate.W2.Ref
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks
open ShrincsGolfCandidate.W2.Ref.SignBlocks
open ShrincsGolfCandidate.W2.Ref.SignFors
open ShrincsGolfCandidate.W2.Ref.SignHtDriver

set_option maxHeartbeats 800000

/-! ### 1. Arithmetic, header-packing, and memory invariants -/

private theorem ofNat64_ne_of_ne' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a : Word) ≠ BitVec.ofNat 64 b := by
  intro h
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact hne h'

private theorem toNat_ofNat64_lt {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a : Word).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private theorem accessValid8_ofNat {a : Nat} (hal : a % 8 = 0) (hrng : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  unfold accessValid rangeValid
  rw [toNat_ofNat64_lt (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hrng, hal⟩

private theorem add_ofNat_eq {a b c : Nat} (h : a + b = c) :
    (BitVec.ofNat 64 a : Word) + BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  rw [← BitVec.ofNat_add, h]

private theorem shl_ofNat {n k : Nat} (hk : k < 64) (h : n * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 n : Word) <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hn : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)) h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

private theorem shr1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n : Word) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]

private theorem and1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n : Word) &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64)]
  change n &&& 1 = n % 2
  rw [Nat.and_one_is_mod]

private theorem xor1_eq_ite (n : Nat) :
    (n ^^^ 1) = (if n % 2 == 0 then n + 1 else n - 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero =>
    simp only [Nat.testBit_xor, Nat.testBit_zero]
    by_cases h : n % 2 = 0
    · simp [h, Nat.add_mod]
    · have h1 : n % 2 = 1 := by omega
      simp [h1, show (n - 1) % 2 = 0 by omega]
  | succ k =>
    have h1k : (1 : Nat).testBit (k + 1) = false := by rw [Nat.testBit_succ]; simp
    rw [Nat.testBit_xor, h1k, Bool.xor_false, Nat.testBit_succ]
    by_cases h : n % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte, Nat.testBit_succ, show (n + 1) / 2 = n / 2 by omega]
    · have h1 : n % 2 = 1 := by omega
      simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.testBit_succ,
        show (n - 1) / 2 = n / 2 by omega]

private theorem xor1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n : Word) ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : n ^^^ 1 < 2 ^ 64 := by
    have := xor1_eq_ite n
    by_cases h : n % 2 = 0 <;> simp [h] at this <;> omega
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem readWords_eq_of_getElem (s : MachineState) (ws : List Word) (base : Word)
    (h : ∀ i (hi : i < ws.length), s.getMem (base + BitVec.ofNat 64 (8 * i)) = ws[i]'hi) :
    s.readWords base ws.length = ws := by
  refine List.ext_getElem (readWords_length s base ws.length) fun i hi _ => ?_
  rw [readWords_getElem s base ws.length i (by rwa [readWords_length] at hi)]
  exact h i (by rwa [readWords_length] at hi)

private theorem hashArgsValid_of_regs {s : MachineState} {src len dst : Word}
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = len) (h12 : s.getReg .x12 = dst)
    (hv : (decide (src.toNat % 8 = 0) && decide (0 < len.toNat ∧ len.toNat % 64 = 0) &&
           rangeValid src len.toNat && decide (dst.toNat % 8 = 0) && rangeValid dst 32) = true) :
    hashArgumentsValid s = true := by
  simp only [hashArgumentsValid, h10, h11, h12]; exact hv

private theorem hdrW1_porsLeaf_eq (idx : Nat) (hidx : idx < 2 ^ 17) :
    (BitVec.ofNat 64 idx : Word) = hdrW1 (addr16 (idx % 2 ^ 16)) (addr16 (idx / 2 ^ 16)) 0 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hdrW1, addr16, BitVec.getLsbD_ofNat, BitVec.getLsbD_cast, getLsbD_leCat,
    hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · simp only [h16, ↓reduceIte, show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow,
      decide_true, Bool.true_and]
  · by_cases h32 : i < 32
    · have hge : ¬ (i < 16) := h16
      have hsub : i - 16 < 16 := by omega
      simp only [hge, ↓reduceIte, hsub, Nat.testBit_div_two_pow, decide_true, Bool.true_and]
      rw [show i - 16 + 16 = i by omega]
    · have h0 : idx.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by omega) (by omega : 17 ≤ i)))
      by_cases h48 : i < 48
      · simp [h16, h32, h0, show ¬ (i - 16 < 16) by omega, show i - 16 - 16 < 16 by omega]
      · simp [h16, h32, h0, show ¬ (i - 16 < 16) by omega, show ¬ (i - 16 - 16 < 16) by omega]

private theorem hdrW1_porsNode_eq (height nodeIdx : Nat) (hh : height < 2 ^ 16) (hn : nodeIdx < 2 ^ 16) :
    ((BitVec.ofNat 64 nodeIdx <<< 16) ||| BitVec.ofNat 64 height : Word) =
      hdrW1 (addr16 height) (addr16 nodeIdx) 0 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hdrW1, addr16, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · simp [h16]
  · have hh0 : height.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ i)))
    by_cases h32 : i < 32
    · simp [h16, hh0, show i - 16 < 16 by omega, show i - 16 < 64 by omega]
    · have hn0 : nodeIdx.testBit (i - 16) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ i - 16)))
      by_cases h48 : i < 48
      · simp [h16, hh0, hn0, show ¬ (i - 16 < 16) by omega, show i - 16 - 16 < 16 by omega]
      · simp [h16, hh0, hn0, show ¬ (i - 16 < 16) by omega, show ¬ (i - 16 - 16 < 16) by omega]

private theorem sub1_ofNat_eq {a : Nat} (ha : 0 < a) :
    (BitVec.ofNat 64 a : Word) + 18446744073709551615#64 = BitVec.ofNat 64 (a - 1) := by
  have hm : (18446744073709551615#64 : Word) = (-1#64 : Word) := by decide
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [hm, Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.add_assoc,
    show (BitVec.ofNat 64 1 : Word) + (-1#64) = 0#64 by decide, BitVec.add_zero, Nat.add_sub_cancel]

private theorem charge_eq' {e : Execution} {c1 c2 k1 k2 : Nat} (hc : c1 = c2) (hk : k1 = k2) :
    e.charge c1 k1 = e.charge c2 k2 := by subst hc; subst hk; rfl

/-- Region outside all memory written by `procPorsSign` (preserving `msg`, `sk`, `rc[20]`,
`SIGN_SCRATCH`, and caller stack above `sp`). -/
def OutsidePorsMem (spVal : Nat) (a : Word) : Prop :=
  a.toNat < 0x94 ∨ (0x3000 ≤ a.toNat ∧ a.toNat < 0x4000) ∨ spVal ≤ a.toNat

/-- `PORS_BUF_BASE[0 .. len)` stores `nodes idx` as `(lo64, hi64)` pairs. -/
def PorsBufAt (len : Nat) (nodes : Nat → Bytes 16) (s : MachineState) : Prop :=
  ∀ idx < len,
    s.getMem (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * idx)) = lo64 (nodes idx) ∧
    s.getMem (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * idx + 8)) = hi64 (nodes idx)

/-- In-place fold buffer invariant: `[0 .. j)` holds `out`, `[2 * j .. 2 * width)` holds `nodes`. -/
def PorsBufInPlace (j width : Nat) (out nodes : Nat → Bytes 16) (s : MachineState) : Prop :=
  (∀ idx < j,
    s.getMem (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * idx)) = lo64 (out idx) ∧
    s.getMem (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * idx + 8)) = hi64 (out idx)) ∧
  (∀ idx, 2 * j ≤ idx → idx < 2 * width →
    s.getMem (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * idx)) = lo64 (nodes idx) ∧
    s.getMem (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * idx + 8)) = hi64 (nodes idx))

/-- On-the-fly `skVal` harvest cursor invariant during `porsPairLoop`. -/
def HarvInv (sorted : List Nat) (p k : Nat) (sks : Nat → Bytes 16) (s : MachineState) : Prop :=
  k ≤ 9 ∧
  (∀ i (hi : i < k), sorted.getD i 0 < 2 * p) ∧
  (k < 9 → 2 * p ≤ sorted.getD k 0) ∧
  (∀ i < k,
    s.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i)) = lo64 (sks (sorted.getD i 0)) ∧
    s.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i + 8)) = hi64 (sks (sorted.getD i 0)))

/-- `PORS_IDXS[start .. start + xs.length)` holds `xs`. -/
def PorsIdxsSliceAt (start : Nat) (xs : List Nat) (s : MachineState) : Prop :=
  ∀ j (hj : j < xs.length),
    s.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (start + j))) = BitVec.ofNat 64 (xs[j]'hj)

/-- Auth sibling bytes written at `0x124 + 16 * j` for `j < authList.length`. -/
def PorsAuthListLoaded (authList : List (Bytes 16)) (s : MachineState) : Prop :=
  ∀ j (hj : j < authList.length), ∀ k < 16,
    s.getByte (BitVec.ofNat 64 (0x124 + 16 * j + k)) = (authList[j]'hj).extractLsb' (8 * k) 8

/-- Full PORS+FP signature bytes at `ADDR_SIGNATURE + OFF_FORS` (`0x94 .. 0x704`). -/
def ForsSigBytesLoaded (fors : ForsSig) (s : MachineState) : Prop :=
  ∀ i < FORS_BYTES,
    s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_FORS + i)) =
      (encodeForsSig fors).extractLsb' (8 * i) 8

theorem forsSigBytesLoaded_of_parts (fors : ForsSig) (s : MachineState)
    (hsk : ∀ t : Fin 9, ∀ k < 16,
      s.getByte (BitVec.ofNat 64 (0x94 + 16 * t.val + k)) = (fors.skVals t).extractLsb' (8 * k) 8)
    (hauth : ∀ j : Fin PORS_MAX_AUTH, ∀ k < 16,
      s.getByte (BitVec.ofNat 64 (0x124 + 16 * j.val + k)) = (fors.auth j).extractLsb' (8 * k) 8) :
    ForsSigBytesLoaded fors s := by
  intro i hi
  have hOF : OFF_FORS = 20 := rfl
  have hAS : ADDR_SIGNATURE = 0x80 := rfl
  have hFB : FORS_BYTES = 1648 := rfl
  have hPK : PORS_K = 9 := rfl
  have hMA : PORS_MAX_AUTH = 94 := rfl
  by_cases h144 : i < 144
  · let t : Fin 9 := ⟨i / 16, by omega⟩
    have h1 := hsk t (i % 16) (by omega)
    have haddr : 0x94 + 16 * t.val + i % 16 = ADDR_SIGNATURE + OFF_FORS + i := by dsimp [t]; omega
    rw [haddr] at h1; rw [h1]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hcat := extractLsb'_leCatVec fors.skVals t
    have hbit := congrArg (fun v : Bytes 16 => v.getLsbD (8 * (i % 16) + b)) hcat
    simp only [encodeForsSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      hb, decide_true, Bool.true_and] at hbit ⊢
    rw [if_pos (by omega), ← hbit]
    have hlt128 : 8 * (i % 16) + b < 128 := by omega
    have heq : t.val * 128 + (8 * (i % 16) + b) = 8 * i + b := by dsimp [t]; omega
    simp [hlt128, heq]
  · let j : Fin PORS_MAX_AUTH := ⟨(i - 144) / 16, by omega⟩
    have h1 := hauth j ((i - 144) % 16) (by omega)
    have haddr : 0x124 + 16 * j.val + (i - 144) % 16 = ADDR_SIGNATURE + OFF_FORS + i := by dsimp [j]; omega
    rw [haddr] at h1; rw [h1]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hcat := extractLsb'_leCatVec fors.auth j
    have hbit := congrArg (fun v : Bytes 16 => v.getLsbD (8 * ((i - 144) % 16) + b)) hcat
    simp only [encodeForsSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      hb, decide_true, Bool.true_and] at hbit ⊢
    rw [if_neg (by omega), ← hbit]
    have hlt128 : 8 * ((i - 144) % 16) + b < 128 := by omega
    have heq : j.val * 128 + (8 * ((i - 144) % 16) + b) = 8 * i + b - PORS_K * 128 := by dsimp [j]; omega
    simp [hlt128, heq]

/-! ### 2. Phase 1 (`exec_porsPairLoop`, `idx 211..298` -> `299`): `porsGenPairs` -/

def S_PORS_PAIR_ITER : Nat :=
  1 + blkPorsPairPrf.res.steps + 1 + blkPorsPairPostPrf.res.steps +
  (1 + blkPorsHarv0Chk.res.steps + 1 + blkPorsHarv0Store.res.steps) +
  (blkPorsHarv1Pre.res.steps + 1 + blkPorsHarv1Chk.res.steps + 1 + blkPorsHarv1Store.res.steps) +
  blkPorsLeaf0Pre.res.steps + 1 + blkPorsLeaf1Pre.res.steps + 1 + blkPorsPairNext.res.steps

def C_PORS_PAIR_ITER : Nat :=
  1 + blkPorsPairPrf.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkPorsPairPostPrf.res.cycles +
  (1 + blkPorsHarv0Chk.res.cycles + 1 + blkPorsHarv0Store.res.cycles) +
  (blkPorsHarv1Pre.res.cycles + 1 + blkPorsHarv1Chk.res.cycles + 1 + blkPorsHarv1Store.res.cycles) +
  blkPorsLeaf0Pre.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
  blkPorsLeaf1Pre.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkPorsPairNext.res.cycles

def S_PORS_GEN_MAX (rem : Nat) : Nat := rem * S_PORS_PAIR_ITER + 1
def C_PORS_GEN_MAX (rem : Nat) : Nat := rem * C_PORS_PAIR_ITER + 1

private theorem harv_step_helper {sorted : List Nat} {idx val0 val1 : Nat}
    (hlen : sorted.length = 9) (hss : sorted.Pairwise (· < ·))
    (k : Nat) (hk : k ≤ 9) (hprev : ∀ i < k, sorted.getD i 0 < idx)
    (hnext : k < 9 → idx ≤ sorted.getD k 0) :
    (k < 9 ∧ sorted.getD k 0 = idx →
      (k + 1 ≤ 9) ∧
      (∀ i < k + 1, sorted.getD i 0 < idx + 1) ∧
      (k + 1 < 9 → idx + 1 ≤ sorted.getD (k + 1) 0)) ∧
    (¬ (k < 9 ∧ sorted.getD k 0 = idx) →
      (k ≤ 9) ∧
      (∀ i < k, sorted.getD i 0 < idx + 1) ∧
      (k < 9 → idx + 1 ≤ sorted.getD k 0)) := by
  have hget : ∀ i (hi : i < 9), sorted.getD i 0 = sorted[i]'(by omega) := fun i hi => by
    simp [List.getD_eq_getElem?_getD, show i < sorted.length by omega]
  have hlt_pw : ∀ i j (hi : i < 9) (hj : j < 9), i < j → sorted.getD i 0 < sorted.getD j 0 := by
    intro i j hi hj hij
    rw [hget i hi, hget j hj]
    exact List.pairwise_iff_getElem.mp hss i j (by omega) (by omega) hij
  constructor
  · rintro ⟨hk9, heq⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      by_cases hik : i < k
      · exact Nat.lt_succ_of_lt (hprev i hik)
      · have : i = k := by omega
        subst this; omega
    · intro hk1
      have := hlt_pw k (k + 1) hk9 hk1 (by omega)
      omega
  · intro hnot
    refine ⟨hk, fun i hi => Nat.lt_succ_of_lt (hprev i hi), ?_⟩
    intro hk9
    have hle := hnext hk9
    have hne : sorted.getD k 0 ≠ idx := fun h => hnot ⟨hk9, h⟩
    omega

/-- Execute one single-slot harvest check (`237..248` for `2*p` or `250..261` for `2*p+1`). -/
private theorem exec_harv0 {sorted : List Nat} {s0Val : Bytes 16} {p k : Nat} {sks : Nat → Bytes 16}
    (hlen : sorted.length = 9) (hss : sorted.Pairwise (· < ·))
    (hsorted_lt : ∀ x ∈ sorted, x < 2 ^ 17)
    (hp : p < 65536)
    (s : MachineState)
    (hpc : s.pc = pcAt 237)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs3 : s.getReg s3 = BitVec.ofNat 64 k)
    (hs4 : s.getReg s4 = 9#64)
    (ht5 : s.getReg t5 = BitVec.ofNat 64 (2 * p))
    (hcur0 : s.getMem 0x21A0#64 = lo64 s0Val)
    (hcur1 : s.getMem 0x21A8#64 = hi64 s0Val)
    (hidxs : PorsIdxsAt s sorted)
    (hharv : HarvInv sorted p k sks s) :
    let sks1 : Nat → Bytes 16 := fun idx => if idx == 2 * p then s0Val else sks idx
    ∃ c k1 s', c ≤ 1 + blkPorsHarv0Chk.res.steps + 1 + blkPorsHarv0Store.res.steps ∧
      Steps signImage s c c s' ∧
      s'.pc = pcAt IDX_porsSkipHarv0 ∧
      s'.getReg s3 = BitVec.ofNat 64 k1 ∧
      (∀ r, r ≠ s3 → r ≠ t0 → r ≠ t1 → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, (a.toNat < ADDR_PORS_VALS ∨ ADDR_PORS_VALS + 144 ≤ a.toNat) → s'.getMem a = s.getMem a) ∧
      (k1 ≤ 9 ∧ (∀ i < k1, sorted.getD i 0 < 2 * p + 1) ∧ (k1 < 9 → 2 * p + 1 ≤ sorted.getD k1 0) ∧
        (∀ i < k1,
          s'.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i)) = lo64 (sks1 (sorted.getD i 0)) ∧
          s'.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i + 8)) = hi64 (sks1 (sorted.getD i 0)))) := by
  intro sks1
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
  have hPV : ADDR_PORS_VALS = 0x2480 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hk_le, hprev, hnext, hvals⟩ := hharv
  have hstep_h := harv_step_helper (idx := 2 * p) (val0 := 0) (val1 := 0) hlen hss k hk_le hprev hnext
  have hf237 : fetch signImage s = some (.base (.BGEU s3 s4 (rel13 35 47))) :=
    fetch_sign (i := 237) hpc rfl
  by_cases hk9 : k < 9
  · have hult : BitVec.ult (s.getReg s3) (s.getReg s4) = true := by
      rw [hs3, hs4, BitVec.ult_eq_decide, toNat_ofNat64_lt (by omega), toNat_ofNat64_lt (by omega)]
      exact decide_eq_true hk9
    have st237 : Steps signImage s 1 1 (s.setPC (pcAt 238)) :=
      (step_bgeu_not_taken hf237 hult).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 238)
    have hchk_obl : ∀ o ∈ blkPorsHarv0Chk.res.st.obl, o.holds st1 := by
      intro o ho
      simp only [blkPorsHarv0Chk.res, List.mem_singleton] at ho; subst ho
      simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, st1, getReg_setPC, hs3, hgp, hS,
        show (3#64 : Word).toNat % 64 = 3 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 3 < 2 ^ 64),
        ← BitVec.ofNat_add]
      exact accessValid8_ofNat (by omega) (by omega)
    have hblkChk := (pathRun_sound cfgNA signImage (pcAt 241) st1 10 (pcAt 238) stGpS11
      blkPorsHarv0Chk.res blkPorsHarv0Chk hchk_obl).1
    rw [stGpS11_toState_eq st1 (pcAt 238) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblkChk
    set st2 := blkPorsHarv0Chk.res.toState st1
    have hidx_k : sorted.getD k 0 = sorted[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show k < sorted.length by omega]
    have hsk_lt : sorted.getD k 0 < 2 ^ 17 := by
      rw [hidx_k]; exact hsorted_lt _ (List.getElem_mem _)
    have h2_t1 : st2.getReg t1 = BitVec.ofNat 64 (sorted.getD k 0) := by
      simp only [st2, blkPorsHarv0Chk.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
        Addr.eval, memEval, st1, getReg_setPC, getMem_setPC, hs3, hgp, hS,
        show (3#64 : Word).toNat % 64 = 3 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 3 < 2 ^ 64),
        ← BitVec.ofNat_add]
      have ha : BitVec.ofNat 64 (k * 2 ^ 3 + 8192 + 1056) = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * k) :=
        congrArg (BitVec.ofNat 64) (by omega)
      rw [ha]; exact hidxs.2 ⟨k, hk9⟩
    have h2_t5 : st2.getReg t5 = BitVec.ofNat 64 (2 * p) := (show st2.getReg t5 = st1.getReg t5 from rfl).trans ((getReg_setPC ..).trans ht5)
    have h2_pc : st2.pc = pcAt 241 := rfl
    have hf241 : fetch signImage st2 = some (.base (.BNE t1 t5 (rel13 39 47))) :=
      fetch_sign (i := 241) h2_pc rfl
    by_cases hmatch : sorted.getD k 0 = 2 * p
    · have st241 : Steps signImage st2 1 1 (st2.setPC (pcAt 242)) :=
        (step_bne_not_taken hf241 (by rw [h2_t1, h2_t5, hmatch])).of_state_eq (by rw [h2_pc]; rfl)
      set st3 := st2.setPC (pcAt 242)
      have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_setPC ..).trans rfl
      have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_setPC ..).trans rfl
      have h3_s3 : st3.getReg s3 = BitVec.ofNat 64 k := (getReg_setPC ..).trans ((show st2.getReg s3 = st1.getReg s3 from rfl).trans ((getReg_setPC ..).trans hs3))
      have hst_obl : ∀ o ∈ blkPorsHarv0Store.res.st.obl, o.holds st3 := by
        intro o ho
        simp only [blkPorsHarv0Store.res, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, h3_s3, h3_gp, hS,
            show (4#64 : Word).toNat % 64 = 4 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64),
            ← BitVec.ofNat_add]
          first
            | exact accessValid8_ofNat (by omega) (by omega)
            | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega)
      have hblkSt := (pathRun_sound cfgNA signImage (pcAt IDX_porsSkipHarv0) st3 15 (pcAt 242) stGpS11
        blkPorsHarv0Store.res blkPorsHarv0Store hst_obl).1
      rw [stGpS11_toState_eq st3 (pcAt 242) rfl h3_gp h3_s11] at hblkSt
      set st4 := blkPorsHarv0Store.res.toState st3
      have h3_mem : ∀ a, st3.getMem a = s.getMem a := fun a =>
        (getMem_setPC (s := st2) (a := a)).trans ((show st2.getMem a = st1.getMem a from rfl).trans (getMem_setPC (s := s) (a := a)))
      have h4_frame : ∀ a : Word, a ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * k) →
          a ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * k + 8) → st4.getMem a = s.getMem a := by
        intro a h0 h8
        rw [Result.toState_getMem_frame blkPorsHarv0Store.res st3 a (by
          simp only [blkPorsHarv0Store.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl)
          · simp only [Addr.eval, E.eval, BinOp.eval, h3_s3, h3_gp, hS,
              show (4#64 : Word).toNat % 64 = 4 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64),
              ← BitVec.ofNat_add]
            rw [show k * 2 ^ 4 + 8192 + 1160 = ADDR_PORS_VALS + 16 * k + 8 by clear * - hPV; omega]; exact h8
          · simp only [Addr.eval, E.eval, BinOp.eval, h3_s3, h3_gp, hS,
              show (4#64 : Word).toNat % 64 = 4 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64),
              ← BitVec.ofNat_add]
            rw [show k * 2 ^ 4 + 8192 + 1152 = ADDR_PORS_VALS + 16 * k by clear * - hPV; omega]; exact h0), h3_mem]
      obtain ⟨hk1_le, hprev1, hnext1⟩ := hstep_h.1 ⟨hk9, hmatch⟩
      refine ⟨1 + blkPorsHarv0Chk.res.steps + 1 + blkPorsHarv0Store.res.steps, k + 1, st4, le_refl _,
        Steps.of_eq (Steps.trans st237 (Steps.trans hblkChk (Steps.trans st241 hblkSt)))
          (by simp [blkPorsHarv0Chk.res, blkPorsHarv0Store.res])
          (by simp [blkPorsHarv0Chk.res, blkPorsHarv0Store.res]),
        rfl, ?_, ?_, ?_, ⟨hk1_le, hprev1, hnext1, ?_⟩⟩
      · simp only [st4, blkPorsHarv0Store.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, h3_s3, ← BitVec.ofNat_add]
      · intro r hr3 hrt0 hrt1
        cases r <;> first | exact absurd rfl hr3 | exact absurd rfl hrt0 | exact absurd rfl hrt1 | exact hgp.symm | exact hs11.symm | rfl
      · intro a ha
        exact h4_frame a
          (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at ha; omega)
          (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at ha; omega)
      · intro i hi
        by_cases hik : i < k
        · have hne_idx : sorted.getD i 0 ≠ 2 * p := by have := hprev i hik; omega
          have hsk1 : sks1 (sorted.getD i 0) = sks (sorted.getD i 0) := by
            simp only [sks1, beq_false_of_ne hne_idx, Bool.false_eq_true, ↓reduceIte]
          rw [hsk1, h4_frame _ (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)) (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            h4_frame _ (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)) (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))]
          exact hvals i hik
        · have hik' : i = k := by omega
          rw [hik']
          have hsk1 : sks1 (sorted.getD k 0) = s0Val := by
            simp only [sks1, hmatch, beq_self_eq_true, ↓reduceIte]
          rw [hsk1]
          constructor
          · simp only [st4, blkPorsHarv0Store.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              h3_s3, h3_gp, hS, show (4#64 : Word).toNat % 64 = 4 by decide,
              shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64), ← BitVec.ofNat_add]
            rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
              if_pos (congrArg (BitVec.ofNat 64) (by omega)), h3_mem]
            exact hcur0
          · simp only [st4, blkPorsHarv0Store.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              h3_s3, h3_gp, hS, show (4#64 : Word).toNat % 64 = 4 by decide,
              shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64), ← BitVec.ofNat_add]
            rw [if_pos (congrArg (BitVec.ofNat 64) (by omega)), h3_mem]
            exact hcur1
    · have st241 : Steps signImage st2 1 1 (st2.setPC (pcAt IDX_porsSkipHarv0)) :=
        (step_bne_taken hf241 (by rw [h2_t1, h2_t5]; exact ofNat64_ne_of_ne' (by omega) (by omega) hmatch)).of_state_eq
          (by rw [h2_pc, show pcAt 241 + signExtend13 (rel13 39 47) = pcAt IDX_porsSkipHarv0 by decide])
      obtain ⟨hk1_le, hprev1, hnext1⟩ := hstep_h.2 (fun h => hmatch h.2)
      refine ⟨1 + blkPorsHarv0Chk.res.steps + 1, k, st2.setPC (pcAt IDX_porsSkipHarv0), by omega,
        Steps.of_eq (Steps.trans st237 (Steps.trans hblkChk st241)) (by simp [blkPorsHarv0Chk.res]) (by simp [blkPorsHarv0Chk.res]),
        rfl, (getReg_setPC ..).trans ((show st2.getReg s3 = st1.getReg s3 from rfl).trans ((getReg_setPC ..).trans hs3)),
        ?_, fun a _ => (getMem_setPC (s := st2) (a := a)).trans ((show st2.getMem a = st1.getMem a from rfl).trans (getMem_setPC (s := s) (a := a))), ⟨hk1_le, hprev1, hnext1, ?_⟩⟩
      · intro r hr3 hrt0 hrt1
        cases r <;> first | exact absurd rfl hr3 | exact absurd rfl hrt0 | exact absurd rfl hrt1 | exact hgp.symm | exact hs11.symm | rfl
      · intro i hi
        have hne_idx : sorted.getD i 0 ≠ 2 * p := by have := hprev i hi; omega
        have hsk1 : sks1 (sorted.getD i 0) = sks (sorted.getD i 0) := by
          simp only [sks1, beq_false_of_ne hne_idx, Bool.false_eq_true, ↓reduceIte]
        rw [hsk1, getMem_setPC, getMem_setPC, show st2.getMem _ = st1.getMem _ from rfl,
          show st2.getMem _ = st1.getMem _ from rfl, getMem_setPC, getMem_setPC]
        exact hvals i hi
  · have hult : BitVec.ult (s.getReg s3) (s.getReg s4) = false := by
      rw [hs3, hs4, BitVec.ult_eq_decide, toNat_ofNat64_lt (by omega), toNat_ofNat64_lt (by omega)]
      exact decide_eq_false hk9
    have st237 : Steps signImage s 1 1 (s.setPC (pcAt IDX_porsSkipHarv0)) :=
      (step_bgeu_taken hf237 hult).of_state_eq
        (by rw [hpc, show pcAt 237 + signExtend13 (rel13 35 47) = pcAt IDX_porsSkipHarv0 by decide])
    obtain ⟨hk1_le, hprev1, hnext1⟩ := hstep_h.2 (fun h => hk9 h.1)
    refine ⟨1, k, s.setPC (pcAt IDX_porsSkipHarv0), by omega, st237, rfl,
      (getReg_setPC ..).trans hs3, fun _ _ _ _ => getReg_setPC .., fun _ _ => getMem_setPC ..,
      ⟨hk1_le, hprev1, hnext1, ?_⟩⟩
    intro i hi
    have hne_idx : sorted.getD i 0 ≠ 2 * p := by have := hprev i hi; omega
    have hsk1 : sks1 (sorted.getD i 0) = sks (sorted.getD i 0) := by
      simp only [sks1, beq_false_of_ne hne_idx, Bool.false_eq_true, ↓reduceIte]
    rw [hsk1, getMem_setPC, getMem_setPC]
    exact hvals i hi

private theorem exec_harv1 {sorted : List Nat} {s1Val : Bytes 16} {p k : Nat} {sks : Nat → Bytes 16}
    (hlen : sorted.length = 9) (hss : sorted.Pairwise (· < ·))
    (hsorted_lt : ∀ x ∈ sorted, x < 2 ^ 17)
    (hp : p < 65536)
    (s : MachineState)
    (hpc : s.pc = pcAt IDX_porsSkipHarv0)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs3 : s.getReg s3 = BitVec.ofNat 64 k)
    (hs4 : s.getReg s4 = 9#64)
    (ht5 : s.getReg t5 = BitVec.ofNat 64 (2 * p))
    (haux0 : s.getMem 0x21E0#64 = lo64 s1Val)
    (haux1 : s.getMem 0x21E8#64 = hi64 s1Val)
    (hidxs : PorsIdxsAt s sorted)
    (hk_le : k ≤ 9)
    (hprev : ∀ i < k, sorted.getD i 0 < 2 * p + 1)
    (hnext : k < 9 → 2 * p + 1 ≤ sorted.getD k 0)
    (hvals : ∀ i < k,
      s.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i)) = lo64 (sks (sorted.getD i 0)) ∧
      s.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i + 8)) = hi64 (sks (sorted.getD i 0))) :
    let sks2 : Nat → Bytes 16 := fun idx => if idx == 2 * p + 1 then s1Val else sks idx
    ∃ c k2 s', c ≤ blkPorsHarv1Pre.res.steps + 1 + blkPorsHarv1Chk.res.steps + 1 + blkPorsHarv1Store.res.steps ∧
      Steps signImage s c c s' ∧
      s'.pc = pcAt IDX_porsSkipHarv1 ∧
      s'.getReg s3 = BitVec.ofNat 64 k2 ∧
      (∀ r, r ≠ s3 → r ≠ t0 → r ≠ t1 → r ≠ t5 → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, (a.toNat < ADDR_PORS_VALS ∨ ADDR_PORS_VALS + 144 ≤ a.toNat) → s'.getMem a = s.getMem a) ∧
      HarvInv sorted (p + 1) k2 sks2 s' := by
  intro sks2
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
  have hPV : ADDR_PORS_VALS = 0x2480 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hblkP := (pathRun_sound cfgNA signImage (pcAt 250) s 5 (pcAt IDX_porsSkipHarv0) stGpS11
    blkPorsHarv1Pre.res blkPorsHarv1Pre (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_porsSkipHarv0) hpc hgp hs11] at hblkP
  set st0 := blkPorsHarv1Pre.res.toState s
  have h0_t5 : st0.getReg t5 = BitVec.ofNat 64 (2 * p + 1) := by
    simp only [st0, blkPorsHarv1Pre.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, ht5, ← BitVec.ofNat_add]
  have h0_s3 : st0.getReg s3 = BitVec.ofNat 64 k := hs3
  have h0_s4 : st0.getReg s4 = 9#64 := hs4
  have h0_gp : st0.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := rfl
  have h0_s11 : st0.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := rfl
  have hstep_h := harv_step_helper (idx := 2 * p + 1) (val0 := 0) (val1 := 0) hlen hss k hk_le hprev hnext
  have hf250 : fetch signImage st0 = some (.base (.BGEU s3 s4 (rel13 48 60))) :=
    fetch_sign (i := 250) rfl rfl
  by_cases hk9 : k < 9
  · have hult : BitVec.ult (st0.getReg s3) (st0.getReg s4) = true := by
      rw [h0_s3, h0_s4, BitVec.ult_eq_decide, toNat_ofNat64_lt (by omega), toNat_ofNat64_lt (by omega)]
      exact decide_eq_true hk9
    have st250 : Steps signImage st0 1 1 (st0.setPC (pcAt 251)) :=
      (step_bgeu_not_taken hf250 hult).of_state_eq rfl
    set st1 := st0.setPC (pcAt 251)
    have hchk_obl : ∀ o ∈ blkPorsHarv1Chk.res.st.obl, o.holds st1 := by
      intro o ho
      simp only [blkPorsHarv1Chk.res, List.mem_singleton] at ho; subst ho
      simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, st1, getReg_setPC, h0_s3, h0_gp, hS,
        show (3#64 : Word).toNat % 64 = 3 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 3 < 2 ^ 64),
        ← BitVec.ofNat_add]
      exact accessValid8_ofNat (by omega) (by omega)
    have hblkChk := (pathRun_sound cfgNA signImage (pcAt 254) st1 10 (pcAt 251) stGpS11
      blkPorsHarv1Chk.res blkPorsHarv1Chk hchk_obl).1
    rw [stGpS11_toState_eq st1 (pcAt 251) rfl ((getReg_setPC ..).trans h0_gp) ((getReg_setPC ..).trans h0_s11)] at hblkChk
    set st2 := blkPorsHarv1Chk.res.toState st1
    have hidx_k : sorted.getD k 0 = sorted[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show k < sorted.length by omega]
    have hsk_lt : sorted.getD k 0 < 2 ^ 17 := by
      rw [hidx_k]; exact hsorted_lt _ (List.getElem_mem _)
    have h2_t1 : st2.getReg t1 = BitVec.ofNat 64 (sorted.getD k 0) := by
      simp only [st2, blkPorsHarv1Chk.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
        Addr.eval, memEval, st1, getReg_setPC, getMem_setPC, h0_s3, h0_gp, hS,
        show (3#64 : Word).toNat % 64 = 3 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 3 < 2 ^ 64),
        ← BitVec.ofNat_add]
      have ha : BitVec.ofNat 64 (k * 2 ^ 3 + 8192 + 1056) = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * k) :=
        congrArg (BitVec.ofNat 64) (by omega)
      rw [ha]; exact hidxs.2 ⟨k, hk9⟩
    have h2_t5 : st2.getReg t5 = BitVec.ofNat 64 (2 * p + 1) := (show st2.getReg t5 = st1.getReg t5 from rfl).trans ((getReg_setPC ..).trans h0_t5)
    have h2_pc : st2.pc = pcAt 254 := rfl
    have hf254 : fetch signImage st2 = some (.base (.BNE t1 t5 (rel13 52 60))) :=
      fetch_sign (i := 254) h2_pc rfl
    by_cases hmatch : sorted.getD k 0 = 2 * p + 1
    · have st254 : Steps signImage st2 1 1 (st2.setPC (pcAt 255)) :=
        (step_bne_not_taken hf254 (by rw [h2_t1, h2_t5, hmatch])).of_state_eq (by rw [h2_pc]; rfl)
      set st3 := st2.setPC (pcAt 255)
      have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_setPC ..).trans rfl
      have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_setPC ..).trans rfl
      have h3_s3 : st3.getReg s3 = BitVec.ofNat 64 k := (getReg_setPC ..).trans ((show st2.getReg s3 = st1.getReg s3 from rfl).trans ((getReg_setPC ..).trans h0_s3))
      have hst_obl : ∀ o ∈ blkPorsHarv1Store.res.st.obl, o.holds st3 := by
        intro o ho
        simp only [blkPorsHarv1Store.res, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, h3_s3, h3_gp, hS,
            show (4#64 : Word).toNat % 64 = 4 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64),
            ← BitVec.ofNat_add]
          first
            | exact accessValid8_ofNat (by omega) (by omega)
            | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega)
      have hblkSt := (pathRun_sound cfgNA signImage (pcAt IDX_porsSkipHarv1) st3 15 (pcAt 255) stGpS11
        blkPorsHarv1Store.res blkPorsHarv1Store hst_obl).1
      rw [stGpS11_toState_eq st3 (pcAt 255) rfl h3_gp h3_s11] at hblkSt
      set st4 := blkPorsHarv1Store.res.toState st3
      have h3_mem : ∀ a, st3.getMem a = s.getMem a := fun a =>
        (getMem_setPC (s := st2) (a := a)).trans ((show st2.getMem a = st1.getMem a from rfl).trans
          ((getMem_setPC (s := st0) (a := a)).trans (show st0.getMem a = s.getMem a from rfl)))
      have h4_frame : ∀ a : Word, a ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * k) →
          a ≠ BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * k + 8) → st4.getMem a = s.getMem a := by
        intro a h0 h8
        rw [Result.toState_getMem_frame blkPorsHarv1Store.res st3 a (by
          simp only [blkPorsHarv1Store.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl)
          · simp only [Addr.eval, E.eval, BinOp.eval, h3_s3, h3_gp, hS,
              show (4#64 : Word).toNat % 64 = 4 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64),
              ← BitVec.ofNat_add]
            rw [show k * 2 ^ 4 + 8192 + 1160 = ADDR_PORS_VALS + 16 * k + 8 by clear * - hPV; omega]; exact h8
          · simp only [Addr.eval, E.eval, BinOp.eval, h3_s3, h3_gp, hS,
              show (4#64 : Word).toNat % 64 = 4 by decide, shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64),
              ← BitVec.ofNat_add]
            rw [show k * 2 ^ 4 + 8192 + 1152 = ADDR_PORS_VALS + 16 * k by clear * - hPV; omega]; exact h0), h3_mem]
      obtain ⟨hk1_le, hprev1, hnext1⟩ := hstep_h.1 ⟨hk9, hmatch⟩
      refine ⟨blkPorsHarv1Pre.res.steps + 1 + blkPorsHarv1Chk.res.steps + 1 + blkPorsHarv1Store.res.steps,
        k + 1, st4, le_refl _,
        Steps.of_eq (Steps.trans hblkP (Steps.trans st250 (Steps.trans hblkChk (Steps.trans st254 hblkSt))))
          (by simp [blkPorsHarv1Pre.res, blkPorsHarv1Chk.res, blkPorsHarv1Store.res])
          (by simp [blkPorsHarv1Pre.res, blkPorsHarv1Chk.res, blkPorsHarv1Store.res]),
        rfl, ?_, ?_, ?_, ⟨hk1_le, fun i hi => by have := hprev1 i hi; omega, fun h => by have := hnext1 h; omega, ?_⟩⟩
      · simp only [st4, blkPorsHarv1Store.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, h3_s3, ← BitVec.ofNat_add]
      · intro r hr3 hrt0 hrt1 hrt5
        cases r <;> first | exact absurd rfl hr3 | exact absurd rfl hrt0 | exact absurd rfl hrt1 | exact absurd rfl hrt5 | exact hgp.symm | exact hs11.symm | rfl
      · intro a ha
        exact h4_frame a
          (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at ha; omega)
          (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at ha; omega)
      · intro i hi
        by_cases hik : i < k
        · have hne_idx : sorted.getD i 0 ≠ 2 * p + 1 := by have := hprev i hik; omega
          have hsk2 : sks2 (sorted.getD i 0) = sks (sorted.getD i 0) := by
            simp only [sks2, beq_false_of_ne hne_idx, Bool.false_eq_true, ↓reduceIte]
          rw [hsk2, h4_frame _ (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)) (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            h4_frame _ (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)) (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))]
          exact hvals i hik
        · have hik' : i = k := by omega
          rw [hik']
          have hsk2 : sks2 (sorted.getD k 0) = s1Val := by
            simp only [sks2, hmatch, beq_self_eq_true, ↓reduceIte]
          rw [hsk2]
          constructor
          · simp only [st4, blkPorsHarv1Store.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              h3_s3, h3_gp, hS, show (4#64 : Word).toNat % 64 = 4 by decide,
              shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64), ← BitVec.ofNat_add]
            rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
              if_pos (congrArg (BitVec.ofNat 64) (by omega)), h3_mem]
            exact haux0
          · simp only [st4, blkPorsHarv1Store.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              h3_s3, h3_gp, hS, show (4#64 : Word).toNat % 64 = 4 by decide,
              shl_ofNat (by omega) (by omega : k * 2 ^ 4 < 2 ^ 64), ← BitVec.ofNat_add]
            rw [if_pos (congrArg (BitVec.ofNat 64) (by omega)), h3_mem]
            exact haux1
    · have st254 : Steps signImage st2 1 1 (st2.setPC (pcAt IDX_porsSkipHarv1)) :=
        (step_bne_taken hf254 (by rw [h2_t1, h2_t5]; exact ofNat64_ne_of_ne' (by omega) (by omega) hmatch)).of_state_eq
          (by rw [h2_pc, show pcAt 254 + signExtend13 (rel13 52 60) = pcAt IDX_porsSkipHarv1 by decide])
      obtain ⟨hk1_le, hprev1, hnext1⟩ := hstep_h.2 (fun h => hmatch h.2)
      refine ⟨blkPorsHarv1Pre.res.steps + 1 + blkPorsHarv1Chk.res.steps + 1, k,
        st2.setPC (pcAt IDX_porsSkipHarv1), by omega,
        Steps.of_eq (Steps.trans hblkP (Steps.trans st250 (Steps.trans hblkChk st254)))
          (by simp [blkPorsHarv1Pre.res, blkPorsHarv1Chk.res]) (by simp [blkPorsHarv1Pre.res, blkPorsHarv1Chk.res]),
        rfl, (getReg_setPC ..).trans ((show st2.getReg s3 = st1.getReg s3 from rfl).trans ((getReg_setPC ..).trans h0_s3)),
        ?_, fun a _ => (getMem_setPC (s := st2) (a := a)).trans ((show st2.getMem a = st1.getMem a from rfl).trans
              ((getMem_setPC (s := st0) (a := a)).trans (show st0.getMem a = s.getMem a from rfl))),
        ⟨hk1_le, fun i hi => by have := hprev1 i hi; omega, fun h => by have := hnext1 h; omega, ?_⟩⟩
      · intro r hr3 hrt0 hrt1 hrt5
        cases r <;> first | exact absurd rfl hr3 | exact absurd rfl hrt0 | exact absurd rfl hrt1 | exact absurd rfl hrt5 | exact hgp.symm | exact hs11.symm | rfl
      · intro i hi
        have hne_idx : sorted.getD i 0 ≠ 2 * p + 1 := by have := hprev i hi; omega
        have hsk2 : sks2 (sorted.getD i 0) = sks (sorted.getD i 0) := by
          simp only [sks2, beq_false_of_ne hne_idx, Bool.false_eq_true, ↓reduceIte]
        rw [hsk2, getMem_setPC, getMem_setPC, show st2.getMem _ = st1.getMem _ from rfl,
          show st2.getMem _ = st1.getMem _ from rfl, getMem_setPC, getMem_setPC]
        exact hvals i hi
  · have hult : BitVec.ult (st0.getReg s3) (st0.getReg s4) = false := by
      rw [h0_s3, h0_s4, BitVec.ult_eq_decide, toNat_ofNat64_lt (by omega), toNat_ofNat64_lt (by omega)]
      exact decide_eq_false hk9
    have st250 : Steps signImage st0 1 1 (st0.setPC (pcAt IDX_porsSkipHarv1)) :=
      (step_bgeu_taken hf250 hult).of_state_eq
        (by rw [show st0.pc = pcAt 250 from rfl, show pcAt 250 + signExtend13 (rel13 48 60) = pcAt IDX_porsSkipHarv1 by decide])
    obtain ⟨hk1_le, hprev1, hnext1⟩ := hstep_h.2 (fun h => hk9 h.1)
    refine ⟨blkPorsHarv1Pre.res.steps + 1, k, st0.setPC (pcAt IDX_porsSkipHarv1), by omega,
      Steps.of_eq (Steps.trans hblkP st250) (by simp [blkPorsHarv1Pre.res]) (by simp [blkPorsHarv1Pre.res]), rfl,
      (getReg_setPC ..).trans h0_s3, ?_, fun _ _ => getMem_setPC ..,
      ⟨hk1_le, fun i hi => by have := hprev1 i hi; omega, fun h => by have := hnext1 h; omega, ?_⟩⟩
    · intro r hr3 hrt0 hrt1 hrt5
      cases r <;> first | exact absurd rfl hr3 | exact absurd rfl hrt0 | exact absurd rfl hrt1 | exact absurd rfl hrt5 | exact hgp.symm | exact hs11.symm | rfl
    · intro i hi
      have hne_idx : sorted.getD i 0 ≠ 2 * p + 1 := by have := hprev i hi; omega
      have hsk2 : sks2 (sorted.getD i 0) = sks (sorted.getD i 0) := by
        simp only [sks2, beq_false_of_ne hne_idx, Bool.false_eq_true, ↓reduceIte]
      rw [hsk2, getMem_setPC, getMem_setPC]
      exact hvals i hi

theorem exec_porsPairLoop {α : Type} (pos : BitVec 44) (sk : SecretKey) (sorted : List Nat)
    (hlen : sorted.length = 9) (hss : sorted.Pairwise (· < ·))
    (hsorted_lt : ∀ x ∈ sorted, x < 2 ^ 17) (spVal : Nat) (hsp_lo : 0xF00000 ≤ spVal) :
    ∀ (rem p k : Nat) (sks leaves : Nat → Bytes 16) (s : MachineState) (fuel : Nat)
      (kFn : Execution → α) (cont : ((Nat → Bytes 16) × (Nat → Bytes 16)) → OracleComp HashSpec α),
      p + rem = 65536 →
      s.pc = pcAt IDX_porsPairLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg sp = BitVec.ofNat 64 (spVal - 16) →
      s.getReg s0 = BitVec.ofNat 64 p →
      s.getReg s1 = BitVec.ofNat 64 65536 →
      s.getReg s2 = BitVec.ofNat 64 (PORS_BUF_BASE + 32 * p) →
      s.getReg s3 = BitVec.ofNat 64 k →
      s.getReg s4 = 9#64 →
      s.getReg s8 = 0x94#64 →
      s.getReg s10 = posW0Base pos →
      SkLoaded sk s →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      PorsIdxsAt s sorted →
      HarvInv sorted p k sks s →
      PorsBufAt (2 * p) leaves s →
      (∀ (res : (Nat → Bytes 16) × (Nat → Bytes 16)) (s' : MachineState) (fuel' cyc : Nat),
        fuel ≤ fuel' →
        cyc ≤ C_PORS_GEN_MAX rem →
        s'.pc = pcAt IDX_porsGenDone →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        s'.getReg sp = BitVec.ofNat 64 (spVal - 16) →
        s'.getReg s8 = 0x94#64 →
        s'.getReg s10 = posW0Base pos →
        SkLoaded sk s' →
        PorsIdxsAt s' sorted →
        (∀ i : Fin 9,
          s'.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i.val)) = lo64 (res.1 (sorted.getD i.val 0)) ∧
          s'.getMem (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i.val + 8)) = hi64 (res.1 (sorted.getD i.val 0))) →
        PorsBufAt (2 ^ 17) res.2 s' →
        (∀ a : Word, (a.toNat < 0x2000 ∨ (0x3000 ≤ a.toNat ∧ a.toNat < PORS_BUF_BASE) ∨
            PORS_BUF_BASE + 0x200000 ≤ a.toNat) → s'.getMem a = s.getMem a) →
        (fun exec => kFn (exec.charge cyc (3 * rem))) <$> Riscv.execute signImage fuel' s' = cont res) →
      kFn <$> Riscv.execute signImage (fuel + S_PORS_GEN_MAX rem) s =
        (porsGenPairs pos sk rem p sks leaves >>= cont) := by
  intro rem
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hPB : PORS_BUF_BASE = 0x200000 := rfl
  have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
  have hPV : ADDR_PORS_VALS = 0x2480 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction rem with
  | zero =>
    intro p k sks leaves s fuel kFn cont hsum hpc hgp hs11 hsp hs0 hs1 hs2 hs3 hs4 hs8 hs10 hsk hz48 hz56 hidxs hharv hbuf hcont
    have hp_eq : p = 65536 := by omega
    subst hp_eq
    have hf211 : fetch signImage s = some (.base (.BEQ s0 s1 (rel13 9 97))) :=
      fetch_sign (i := IDX_porsPairLoop) hpc rfl
    have st211 : Steps signImage s 1 1 (s.setPC (pcAt IDX_porsGenDone)) :=
      (step_beq_taken hf211 (by rw [hs0, hs1])).of_state_eq
        (by rw [hpc, show pcAt IDX_porsPairLoop + signExtend13 (rel13 9 97) = pcAt IDX_porsGenDone by decide])
    have hk_eq : k = 9 := by
      by_contra hne
      have hk9 : k < 9 := by have := hharv.1; omega
      have hge := hharv.2.2.1 hk9
      have hlt : sorted.getD k 0 < 2 ^ 17 := by
        rw [show sorted.getD k 0 = sorted[k]'(by omega) by simp [List.getD_eq_getElem?_getD, show k < sorted.length by omega]]
        exact hsorted_lt _ (List.getElem_mem _)
      omega
    subst hk_eq
    have hfuel0 : fuel + S_PORS_GEN_MAX 0 = fuel + 1 := by simp [S_PORS_GEN_MAX]
    rw [hfuel0, map_execute_steps st211]
    simp only [porsGenPairs, pure_bind]
    exact hcont (sks, leaves) (s.setPC (pcAt IDX_porsGenDone)) fuel 1 (le_refl _)
      (by simp [C_PORS_GEN_MAX]) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)
      ((getReg_setPC ..).trans hsp) ((getReg_setPC ..).trans hs8) ((getReg_setPC ..).trans hs10)
      ⟨(getMem_setPC ..).trans hsk.1, (getMem_setPC ..).trans hsk.2.1,
       (getMem_setPC ..).trans hsk.2.2.1, (getMem_setPC ..).trans hsk.2.2.2⟩
      ⟨hidxs.1, fun m => (getMem_setPC ..).trans (hidxs.2 m)⟩
      (fun i => ⟨(getMem_setPC ..).trans (hharv.2.2.2 i.val i.isLt).1,
        (getMem_setPC ..).trans (hharv.2.2.2 i.val i.isLt).2⟩)
      (fun idx hidx => ⟨(getMem_setPC ..).trans (hbuf idx hidx).1, (getMem_setPC ..).trans (hbuf idx hidx).2⟩)
      (fun _ _ => getMem_setPC ..)
  | succ rem ih =>
    intro p k sks leaves s fuel kFn cont hsum hpc hgp hs11 hsp hs0 hs1 hs2 hs3 hs4 hs8 hs10 hsk hz48 hz56 hidxs hharv hbuf hcont
    have hp_lt : p < 65536 := by omega
    have hf211 : fetch signImage s = some (.base (.BEQ s0 s1 (rel13 9 97))) :=
      fetch_sign (i := IDX_porsPairLoop) hpc rfl
    have st211 : Steps signImage s 1 1 (s.setPC (pcAt 212)) :=
      (step_beq_not_taken hf211 (by rw [hs0, hs1]; exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).of_state_eq
        (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 212)
    -- 1. blkPorsPairPrf (`212..227`) + ecall qPrf2Pors
    have hblkPrf := (pathRun_sound cfgNA signImage (pcAt 227) st1 25 (pcAt 212) stGpS11
      blkPorsPairPrf.res blkPorsPairPrf (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st1 (pcAt 212) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblkPrf
    set st2 := blkPorsPairPrf.res.toState st1
    have h2_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2030 ≤ a.toNat) → st2.getMem a = s.getMem a := fun a ha => by
      rw [Result.toState_getMem_frame blkPorsPairPrf.res st1 a (by
        simp only [blkPorsPairPrf.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;>
          (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide)), getMem_setPC]
    have h2_in : hashInput st2 = qPrf2Pors (pos48 pos) (addr16 p) sk := by
      rw [hashInput_eq_words st2 0 rfl (by decide) (by rw [show st2.getReg .x10 = 0x2000#64 from rfl]; decide)]
      let ws : List Word :=
        [ hdrW0 TAG_PRF2_PORS 0 (pos48 pos), hdrW1 (addr16 p) 0 0 0,
          sk.extractLsb' 0 64, sk.extractLsb' 64 64, sk.extractLsb' 128 64, sk.extractLsb' 192 64,
          0#64, 0#64 ]
      have hrw : st2.readWords (st2.getReg .x10) (8 * (0 + 1)) = ws := by
        have ha10 : st2.getReg .x10 = 0x2000#64 := rfl
        rw [ha10]; change st2.readWords 0x2000#64 ws.length = ws
        refine readWords_eq_of_getElem st2 ws 0x2000#64 ?_
        intro i hi; change i < 8 at hi; interval_cases i
        · change (st1.getReg s10 ||| 8#64) = _; rw [getReg_setPC, hs10]; exact posW0Base_or_tag pos TAG_PRF2_PORS
        · change st1.getReg s0 = _; rw [getReg_setPC, hs0]; exact w1_1_eq p hp_lt
        · change st1.getMem 0x20#64 = _; rw [getMem_setPC]; exact hsk.1
        · change st1.getMem 0x28#64 = _; rw [getMem_setPC]; exact hsk.2.1
        · change st1.getMem 0x30#64 = _; rw [getMem_setPC]; exact hsk.2.2.1
        · change st1.getMem 0x38#64 = _; rw [getMem_setPC]; exact hsk.2.2.2
        · exact (h2_frame _ (by decide)).trans hz48
        · exact (h2_frame _ (by decide)).trans hz56
      rw [hrw]; exact queryOfWords_qPrf2Pors (pos48 pos) (addr16 p) sk
    have hf227 : fetch signImage st2 = some (.base .ECALL) := fetch_sign (i := 227) rfl rfl
    have h2_hv : hashArgumentsValid st2 = true :=
      hashArgsValid_of_regs (src := 0x2000#64) (len := 64#64) (dst := 0x2180#64) rfl rfl rfl (by decide)
    -- Split fuel for step 1 + blkPrf + ecall
    let S_AFTER_PRF : Nat :=
      blkPorsPairPostPrf.res.steps +
      (1 + blkPorsHarv0Chk.res.steps + 1 + blkPorsHarv0Store.res.steps) +
      (blkPorsHarv1Pre.res.steps + 1 + blkPorsHarv1Chk.res.steps + 1 + blkPorsHarv1Store.res.steps) +
      blkPorsLeaf0Pre.res.steps + 1 + blkPorsLeaf1Pre.res.steps + 1 + blkPorsPairNext.res.steps
    have hfuel1 : fuel + S_PORS_GEN_MAX (rem + 1) =
        (((fuel + S_PORS_GEN_MAX rem + S_AFTER_PRF) + 1) + blkPorsPairPrf.res.steps) + 1 := by
      simp only [S_PORS_GEN_MAX, S_PORS_PAIR_ITER, S_AFTER_PRF]; ring
    rw [hfuel1, map_execute_steps st211, map_execute_steps hblkPrf,
      map_execute_hash _ hf227 rfl h2_hv, h2_in]
    conv_rhs => rw [porsGenPairs]
    simp only [hashPrf2Pors, bind_assoc, bind_map_left]
    refine bind_congr fun prfAns => ?_
    set s0Val := trunc128 prfAns
    set s1Val := prfAns.extractLsb' 128 128
    set st3 := writeHash st2 prfAns
    have h3_pc : st3.pc = pcAt 228 := by rw [SignFors.pc_writeHash]; change pcAt 227 + 4#64 = pcAt 228; decide
    have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (SignFors.getReg_writeHash st2 prfAns gp).trans rfl
    have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (SignFors.getReg_writeHash st2 prfAns s11).trans rfl
    have h3_out := SignFors.getMem_writeHash_2180 st2 prfAns rfl
    have h3_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ (0x2030 ≤ a.toNat ∧ a.toNat < 0x2180) ∨ 0x21A0 ≤ a.toNat) →
        st3.getMem a = s.getMem a := fun a ha =>
      (SignFors.getMem_writeHash_2180_frame st2 prfAns a rfl
        (by rcases ha with h | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr h])).trans
        (h2_frame a (by rcases ha with h | ⟨h, _⟩ | h <;> [exact Or.inl h; exact Or.inr h; exact Or.inr (by omega)]))
    -- 2. blkPorsPairPostPrf (`228..237`)
    have hblkPost := (pathRun_sound cfgNA signImage (pcAt 237) st3 15 (pcAt 228) stGpS11
      blkPorsPairPostPrf.res blkPorsPairPostPrf (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st3 (pcAt 228) h3_pc h3_gp h3_s11] at hblkPost
    set st4 := blkPorsPairPostPrf.res.toState st3
    have h4_reg_keep : ∀ r, r ≠ t0 → r ≠ t5 → r ≠ a0 → r ≠ a1 → r ≠ a2 → st4.getReg r = s.getReg r := by
      intro r ht0 ht5 ha0 ha1 ha2
      have hst4 : st4.getReg r = st3.getReg r := by
        cases r <;> first | exact absurd rfl ht0 | exact absurd rfl ht5 | exact absurd rfl ha0 | exact absurd rfl ha1 | exact absurd rfl ha2 | exact h3_gp.symm | exact h3_s11.symm | rfl
      rw [hst4, SignFors.getReg_writeHash]
      have hst2 : st2.getReg r = st1.getReg r := by
        cases r <;> first | exact absurd rfl ht0 | exact absurd rfl ht5 | exact absurd rfl ha0 | exact absurd rfl ha1 | exact absurd rfl ha2 | exact ((getReg_setPC ..).trans hgp).symm | exact ((getReg_setPC ..).trans hs11).symm | rfl
      rw [hst2, getReg_setPC]
    have h4_t5 : st4.getReg t5 = BitVec.ofNat 64 (2 * p) := by
      change (st3.getReg s0 <<< 1) = _
      rw [SignFors.getReg_writeHash, show st2.getReg s0 = st1.getReg s0 from rfl, getReg_setPC, hs0,
        shl_ofNat (by omega) (by omega : p * 2 ^ 1 < 2 ^ 64)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h4_cur0 : st4.getMem 0x21A0#64 = lo64 s0Val := by
      simp only [st4, blkPorsPairPostPrf.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial, h3_out.1]
      exact (lo64_trunc128 prfAns).symm
    have h4_cur1 : st4.getMem 0x21A8#64 = hi64 s0Val := by
      simp only [st4, blkPorsPairPostPrf.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [if_neg (by decide), if_neg (by decide), if_pos trivial, h3_out.2.1]
      exact (hi64_trunc128 prfAns).symm
    have h4_aux0 : st4.getMem 0x21E0#64 = lo64 s1Val := by
      simp only [st4, blkPorsPairPostPrf.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [if_neg (by decide), if_pos trivial, h3_out.2.2.1]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [lo64, s1Val, BitVec.getLsbD_extractLsb', hi, Nat.zero_add, show i < 8 * 16 by omega, decide_true, Bool.true_and]
    have h4_aux1 : st4.getMem 0x21E8#64 = hi64 s1Val := by
      simp only [st4, blkPorsPairPostPrf.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [if_pos trivial, h3_out.2.2.2]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [hi64, s1Val, BitVec.getLsbD_extractLsb', hi, show 64 + i < 128 by omega, decide_true, Bool.true_and,
        show 128 + (64 + i) = 192 + i by omega]
    have h4_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ (0x2030 ≤ a.toNat ∧ a.toNat < 0x2180) ∨ 0x2200 ≤ a.toNat) →
        st4.getMem a = s.getMem a := fun a ha => by
      rw [Result.toState_getMem_frame blkPorsPairPostPrf.res st3 a (by
        simp only [blkPorsPairPostPrf.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl) <;>
          (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))]
      exact h3_frame a (by rcases ha with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega)))
    -- 3. Harvest 0 (`237..248`) & Harvest 1 (`249..261`)
    obtain ⟨cH0, k1, st5, hcH0, hst5, h5_pc, h5_s3, h5_reg, h5_mem, h5_harv⟩ :=
      exec_harv0 hlen hss hsorted_lt hp_lt st4 rfl rfl rfl
        ((h4_reg_keep s3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3)
        ((h4_reg_keep s4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4)
        h4_t5 h4_cur0 h4_cur1
        ⟨hidxs.1, fun m => (h4_frame _ (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by have := m.isLt; omega)]; omega)))).trans (hidxs.2 m)⟩
        ⟨hharv.1, hharv.2.1, hharv.2.2.1, fun i hi =>
          ⟨(h4_frame _ (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by have := hharv.1; omega)]; omega)))).trans (hharv.2.2.2 i hi).1,
           (h4_frame _ (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by have := hharv.1; omega)]; omega)))).trans (hharv.2.2.2 i hi).2⟩⟩
    let sks1 : Nat → Bytes 16 := fun idx => if idx == 2 * p then s0Val else sks idx
    obtain ⟨cH1, k2, st6, hcH1, hst6, h6_pc, h6_s3, h6_reg, h6_mem, h6_harv⟩ :=
      exec_harv1 (sks := sks1) hlen hss hsorted_lt hp_lt st5 h5_pc
        ((h5_reg gp (by decide) (by decide) (by decide)).trans rfl)
        ((h5_reg s11 (by decide) (by decide) (by decide)).trans rfl)
        h5_s3
        ((h5_reg s4 (by decide) (by decide) (by decide)).trans ((h4_reg_keep s4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4))
        ((h5_reg t5 (by decide) (by decide) (by decide)).trans h4_t5)
        ((h5_mem _ (Or.inl (by decide))).trans h4_aux0)
        ((h5_mem _ (Or.inl (by decide))).trans h4_aux1)
        ⟨hidxs.1, fun m => (h5_mem _ (Or.inl (by rw [toNat_ofNat64_lt (by have := m.isLt; omega)]; omega))).trans
          ((h4_frame _ (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by have := m.isLt; omega)]; omega)))).trans (hidxs.2 m))⟩
        h5_harv.1 h5_harv.2.1 h5_harv.2.2.1 h5_harv.2.2.2
    have h6_reg_keep : ∀ r, r ≠ s3 → r ≠ t0 → r ≠ t1 → r ≠ t5 → r ≠ a0 → r ≠ a1 → r ≠ a2 →
        st6.getReg r = s.getReg r := fun r h3 h0 h1 h5 ha0 ha1 ha2 =>
      (h6_reg r h3 h0 h1 h5).trans ((h5_reg r h3 h0 h1).trans (h4_reg_keep r h0 h5 ha0 ha1 ha2))
    have h6_mem_out : ∀ a : Word,
        (a.toNat < 0x2000 ∨ (0x2030 ≤ a.toNat ∧ a.toNat < 0x2180) ∨
         (0x2200 ≤ a.toNat ∧ a.toNat < ADDR_PORS_VALS) ∨ ADDR_PORS_VALS + 144 ≤ a.toNat) →
        st6.getMem a = s.getMem a := fun a ha => by
      have ho : a.toNat < ADDR_PORS_VALS ∨ ADDR_PORS_VALS + 144 ≤ a.toNat := by
        rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inl h; exact Or.inr h]
      rw [h6_mem a ho, h5_mem a ho]
      exact h4_frame a (by rcases ha with h | h | ⟨h, _⟩ | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inr (Or.inr (by omega)))
    -- 4. blkPorsLeaf0Pre (`262..276`) + ecall qPorsLeaf(2*p)
    have hblkL0 := (pathRun_sound cfgNA signImage (pcAt 276) st6 20 (pcAt IDX_porsSkipHarv1) stGpS11
      blkPorsLeaf0Pre.res blkPorsLeaf0Pre (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st6 (pcAt IDX_porsSkipHarv1) h6_pc
      ((h6_reg_keep gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgp)
      ((h6_reg_keep s11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs11)] at hblkL0
    set st7 := blkPorsLeaf0Pre.res.toState st6
    have h7_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2030 ≤ a.toNat) → st7.getMem a = st6.getMem a := fun a ha =>
      Result.toState_getMem_frame blkPorsLeaf0Pre.res st6 a (by
        simp only [blkPorsLeaf0Pre.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;>
          (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))
    have h7_in : hashInput st7 = qPorsLeaf (pos48 pos) (addr16 ((2 * p) % 2 ^ 16)) (addr16 ((2 * p) / 2 ^ 16)) s0Val := by
      rw [hashInput_eq_words st7 0 rfl (by decide) (by rw [show st7.getReg .x10 = 0x2000#64 from rfl]; decide)]
      let ws : List Word :=
        [ hdrW0 TAG_PORS_LEAF 0 (pos48 pos), hdrW1 (addr16 ((2 * p) % 2 ^ 16)) (addr16 ((2 * p) / 2 ^ 16)) 0 0,
          lo64 s0Val, hi64 s0Val, 0#64, 0#64, 0#64, 0#64 ]
      have hrw : st7.readWords (st7.getReg .x10) (8 * (0 + 1)) = ws := by
        have ha10 : st7.getReg .x10 = 0x2000#64 := rfl
        rw [ha10]; change st7.readWords 0x2000#64 ws.length = ws
        refine readWords_eq_of_getElem st7 ws 0x2000#64 ?_
        intro i hi; change i < 8 at hi; interval_cases i
        · change (st6.getReg s10 ||| 9#64) = _
          rw [h6_reg_keep s10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs10]
          exact posW0Base_or_tag pos TAG_PORS_LEAF
        · change (st6.getReg s0 <<< 1) = _
          rw [h6_reg_keep s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0,
            shl_ofNat (by omega) (by omega : p * 2 ^ 1 < 2 ^ 64),
            show p * 2 ^ 1 = 2 * p by omega]
          exact hdrW1_porsLeaf_eq (2 * p) (by omega)
        · change st6.getMem 0x21A0#64 = _; rw [h6_mem _ (Or.inl (by decide)), h5_mem _ (Or.inl (by decide))]; exact h4_cur0
        · change st6.getMem 0x21A8#64 = _; rw [h6_mem _ (Or.inl (by decide)), h5_mem _ (Or.inl (by decide))]; exact h4_cur1
        · rfl
        · rfl
        · exact (h7_frame _ (by decide)).trans ((h6_mem_out _ (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans hz48)
        · exact (h7_frame _ (by decide)).trans ((h6_mem_out _ (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans hz56)
      rw [hrw]; exact queryOfWords_qPorsLeaf (pos48 pos) (addr16 ((2 * p) % 2 ^ 16)) (addr16 ((2 * p) / 2 ^ 16)) s0Val
    have hf276 : fetch signImage st7 = some (.base .ECALL) := fetch_sign (i := 276) rfl rfl
    have h7_hv : hashArgumentsValid st7 = true :=
      hashArgsValid_of_regs (src := 0x2000#64) (len := 64#64) (dst := 0x2180#64) rfl rfl rfl (by decide)
    -- Fuel arithmetic for postPrf + harv0 + harv1 + leaf0Pre + ecall
    let fRemL0 := fuel + S_PORS_GEN_MAX rem + S_AFTER_PRF -
      (blkPorsPairPostPrf.res.steps + cH0 + cH1 + blkPorsLeaf0Pre.res.steps + 1)
    have hfuel2 : fuel + S_PORS_GEN_MAX rem + S_AFTER_PRF =
        ((((fRemL0 + 1) + blkPorsLeaf0Pre.res.steps) + cH1) + cH0) + blkPorsPairPostPrf.res.steps := by
      dsimp only [fRemL0, S_AFTER_PRF]; omega
    rw [hfuel2, map_execute_steps hblkPost, map_execute_steps hst5, map_execute_steps hst6,
      map_execute_steps hblkL0, map_execute_hash _ hf276 rfl h7_hv, h7_in]
    simp only [hashPorsLeaf, bind_assoc, bind_map_left]
    refine bind_congr fun l0Ans => ?_
    set l0 := trunc128 l0Ans
    set st8 := writeHash st7 l0Ans
    have h8_pc : st8.pc = pcAt 277 := by rw [SignFors.pc_writeHash]; change pcAt 276 + 4#64 = pcAt 277; decide
    have h8_gp : st8.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (SignFors.getReg_writeHash st7 l0Ans gp).trans rfl
    have h8_s11 : st8.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (SignFors.getReg_writeHash st7 l0Ans s11).trans rfl
    have h8_s2 : st8.getReg s2 = BitVec.ofNat 64 (PORS_BUF_BASE + 32 * p) :=
      (SignFors.getReg_writeHash st7 l0Ans s2).trans ((show st7.getReg s2 = st6.getReg s2 from rfl).trans
        ((h6_reg_keep s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2))
    have h8_t5 : st8.getReg t5 = BitVec.ofNat 64 (2 * p) := by
      rw [SignFors.getReg_writeHash]
      change (st6.getReg s0 <<< 1) = _
      rw [h6_reg_keep s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0,
        shl_ofNat (by omega) (by omega : p * 2 ^ 1 < 2 ^ 64)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h8_out := SignFors.getMem_writeHash_2180 st7 l0Ans rfl
    have h8_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ (0x2030 ≤ a.toNat ∧ a.toNat < 0x2180) ∨ 0x21A0 ≤ a.toNat) →
        st8.getMem a = st6.getMem a := fun a ha =>
      (SignFors.getMem_writeHash_2180_frame st7 l0Ans a rfl
        (by rcases ha with h | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr h])).trans
        (h7_frame a (by rcases ha with h | ⟨h, _⟩ | h <;> [exact Or.inl h; exact Or.inr h; exact Or.inr (by omega)]))
    -- 5. blkPorsLeaf1Pre (`277..291`) + ecall qPorsLeaf(2*p + 1)
    have hL1_obl : ∀ o ∈ blkPorsLeaf1Pre.res.st.obl, o.holds st8 := by
      intro o ho
      simp only [blkPorsLeaf1Pre.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, h8_s2, h8_gp, hS, hPB, ← BitVec.ofNat_add]
        first
          | exact accessValid8_ofNat (by omega) (by omega)
          | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega)
    have hblkL1 := (pathRun_sound cfgNA signImage (pcAt 291) st8 20 (pcAt 277) stGpS11
      blkPorsLeaf1Pre.res blkPorsLeaf1Pre hL1_obl).1
    rw [stGpS11_toState_eq st8 (pcAt 277) h8_pc h8_gp h8_s11] at hblkL1
    set st9 := blkPorsLeaf1Pre.res.toState st8
    have h9_frame : ∀ a : Word, (a.toNat < 0x2008 ∨ (0x2020 ≤ a.toNat ∧ a.toNat < PORS_BUF_BASE + 32 * p) ∨
        PORS_BUF_BASE + 32 * p + 16 ≤ a.toNat) → st9.getMem a = st8.getMem a := fun a ha =>
      Result.toState_getMem_frame blkPorsLeaf1Pre.res st8 a (by
        simp only [blkPorsLeaf1Pre.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl) <;>
        · simp only [Addr.eval, E.eval, BinOp.eval, h8_s2, h8_gp, hS, hPB, ← BitVec.ofNat_add]
          intro heq; rw [heq, toNat_ofNat64_lt (by omega)] at ha; omega)
    have h9_in : hashInput st9 = qPorsLeaf (pos48 pos) (addr16 ((2 * p + 1) % 2 ^ 16)) (addr16 ((2 * p + 1) / 2 ^ 16)) s1Val := by
      rw [hashInput_eq_words st9 0 rfl (by decide) (by rw [show st9.getReg .x10 = 0x2000#64 from rfl]; decide)]
      let ws : List Word :=
        [ hdrW0 TAG_PORS_LEAF 0 (pos48 pos), hdrW1 (addr16 ((2 * p + 1) % 2 ^ 16)) (addr16 ((2 * p + 1) / 2 ^ 16)) 0 0,
          lo64 s1Val, hi64 s1Val, 0#64, 0#64, 0#64, 0#64 ]
      have hrw : st9.readWords (st9.getReg .x10) (8 * (0 + 1)) = ws := by
        have ha10 : st9.getReg .x10 = 0x2000#64 := rfl
        rw [ha10]; change st9.readWords 0x2000#64 ws.length = ws
        refine readWords_eq_of_getElem st9 ws 0x2000#64 ?_
        intro i hi; change i < 8 at hi; interval_cases i
        · rw [h9_frame _ (Or.inl (by decide)), SignFors.getMem_writeHash_2180_frame st7 l0Ans _ rfl (Or.inl (by decide))]
          change (st6.getReg s10 ||| 9#64) = _
          rw [h6_reg_keep s10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs10]
          exact posW0Base_or_tag pos TAG_PORS_LEAF
        · change (st8.getReg t5 + 1#64) = _
          rw [h8_t5, ← BitVec.ofNat_add]; exact hdrW1_porsLeaf_eq (2 * p + 1) (by omega)
        · simp only [st9, blkPorsLeaf1Pre.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            h8_s2, hPB, ← BitVec.ofNat_add]
          rw [if_neg (by decide), if_pos trivial,
            h8_frame _ (Or.inr (Or.inr (by decide))), h6_mem _ (Or.inl (by decide)), h5_mem _ (Or.inl (by decide))]
          exact h4_aux0
        · simp only [st9, blkPorsLeaf1Pre.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            h8_s2, hPB, ← BitVec.ofNat_add]
          rw [if_pos trivial,
            h8_frame _ (Or.inr (Or.inr (by decide))), h6_mem _ (Or.inl (by decide)), h5_mem _ (Or.inl (by decide))]
          exact h4_aux1
        · rw [h9_frame _ (Or.inr (Or.inl ⟨by decide, by rw [hPB]; have h : (8192#64 + BitVec.ofNat 64 (8 * 4)).toNat = 0x2020 := (by decide); omega⟩)),
            SignFors.getMem_writeHash_2180_frame st7 l0Ans _ rfl (Or.inl (by decide))]; rfl
        · rw [h9_frame _ (Or.inr (Or.inl ⟨by decide, by rw [hPB]; have h : (8192#64 + BitVec.ofNat 64 (8 * 5)).toNat = 0x2028 := (by decide); omega⟩)),
            SignFors.getMem_writeHash_2180_frame st7 l0Ans _ rfl (Or.inl (by decide))]; rfl
        · rw [h9_frame _ (Or.inr (Or.inl ⟨by decide, by rw [hPB]; have h : (8192#64 + BitVec.ofNat 64 (8 * 6)).toNat = 0x2030 := (by decide); omega⟩)),
            h8_frame _ (Or.inr (Or.inl ⟨by decide, by decide⟩)),
            h6_mem_out _ (Or.inr (Or.inl ⟨by decide, by decide⟩))]; exact hz48
        · rw [h9_frame _ (Or.inr (Or.inl ⟨by decide, by rw [hPB]; have h : (8192#64 + BitVec.ofNat 64 (8 * 7)).toNat = 0x2038 := (by decide); omega⟩)),
            h8_frame _ (Or.inr (Or.inl ⟨by decide, by decide⟩)),
            h6_mem_out _ (Or.inr (Or.inl ⟨by decide, by decide⟩))]; exact hz56
      rw [hrw]; exact queryOfWords_qPorsLeaf (pos48 pos) (addr16 ((2 * p + 1) % 2 ^ 16)) (addr16 ((2 * p + 1) / 2 ^ 16)) s1Val
    have hf291 : fetch signImage st9 = some (.base .ECALL) := fetch_sign (i := 291) rfl rfl
    have h9_hv : hashArgumentsValid st9 = true :=
      hashArgsValid_of_regs (src := 0x2000#64) (len := 64#64) (dst := 0x2180#64) rfl rfl rfl (by decide)
    let fRemL1 := fRemL0 - (blkPorsLeaf1Pre.res.steps + 1)
    have hfuel3 : fRemL0 = (fRemL1 + 1) + blkPorsLeaf1Pre.res.steps := by
      dsimp only [fRemL1, fRemL0, S_AFTER_PRF]; omega
    rw [hfuel3, map_execute_steps hblkL1, map_execute_hash _ hf291 rfl h9_hv, h9_in]
    refine bind_congr fun l1Ans => ?_
    set l1 := trunc128 l1Ans
    set st10 := writeHash st9 l1Ans
    have h10_pc : st10.pc = pcAt 292 := by rw [SignFors.pc_writeHash]; change pcAt 291 + 4#64 = pcAt 292; decide
    have h10_gp : st10.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (SignFors.getReg_writeHash st9 l1Ans gp).trans rfl
    have h10_s11 : st10.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (SignFors.getReg_writeHash st9 l1Ans s11).trans rfl
    have h10_s2 : st10.getReg s2 = BitVec.ofNat 64 (PORS_BUF_BASE + 32 * p) :=
      (SignFors.getReg_writeHash st9 l1Ans s2).trans h8_s2
    have h10_out := SignFors.getMem_writeHash_2180 st9 l1Ans rfl
    -- 6. blkPorsPairNext (`292..298` -> `IDX_porsPairLoop`)
    have hN_obl : ∀ o ∈ blkPorsPairNext.res.st.obl, o.holds st10 := by
      intro o ho
      simp only [blkPorsPairNext.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, h10_s2, h10_gp, hS, hPB, ← BitVec.ofNat_add]
        first
          | exact accessValid8_ofNat (by omega) (by omega)
          | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega)
    have hblkN := (pathRun_sound cfgNA signImage (pcAt IDX_porsPairLoop) st10 15 (pcAt 292) stGpS11
      blkPorsPairNext.res blkPorsPairNext hN_obl).1
    rw [stGpS11_toState_eq st10 (pcAt 292) h10_pc h10_gp h10_s11] at hblkN
    set st11 := blkPorsPairNext.res.toState st10
    have h11_frame : ∀ a : Word, (a.toNat < PORS_BUF_BASE + 32 * p + 16 ∨ PORS_BUF_BASE + 32 * p + 32 ≤ a.toNat) →
        st11.getMem a = st10.getMem a := fun a ha =>
      Result.toState_getMem_frame blkPorsPairNext.res st10 a (by
        simp only [blkPorsPairNext.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl) <;>
        · simp only [Addr.eval, E.eval, BinOp.eval, h10_s2, hPB, ← BitVec.ofNat_add]
          intro heq; rw [heq, toNat_ofNat64_lt (by omega)] at ha; omega)
    have h11_mem_nonbuf : ∀ a : Word,
        (a.toNat < 0x2000 ∨ (0x2030 ≤ a.toNat ∧ a.toNat < 0x2180) ∨
         (0x2200 ≤ a.toNat ∧ a.toNat < ADDR_PORS_VALS) ∨
         (ADDR_PORS_VALS + 144 ≤ a.toNat ∧ a.toNat < PORS_BUF_BASE + 32 * p) ∨
         PORS_BUF_BASE + 32 * p + 32 ≤ a.toNat) →
        st11.getMem a = s.getMem a := by
      intro a ha
      have h10_eq : st10.getMem a = st9.getMem a :=
        SignFors.getMem_writeHash_2180_frame st9 l1Ans a rfl
          (by rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega)])
      have h9_eq : st9.getMem a = st8.getMem a :=
        h9_frame a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> [exact Or.inl (by omega); exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inl ⟨by omega, h2⟩); exact Or.inr (Or.inr (by omega))])
      have h8_eq : st8.getMem a = st6.getMem a :=
        h8_frame a (by rcases ha with h | h | ⟨h, _⟩ | ⟨h, _⟩ | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega))])
      rw [h11_frame a (by rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inr h]),
        h10_eq, h9_eq, h8_eq]
      exact h6_mem_out a (by rcases ha with h | h | h | ⟨h, _⟩ | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inr (by omega))))
    -- Re-establish HarvInv & PorsBufAt
    have h11_harv : HarvInv sorted (p + 1) k2
        (fun idx => if idx == 2 * p then s0Val else if idx == 2 * p + 1 then s1Val else sks idx) st11 := by
      have hsk_eq : (fun idx => if idx == 2 * p then s0Val else if idx == 2 * p + 1 then s1Val else sks idx) =
          (fun idx => if idx == 2 * p + 1 then s1Val else if idx == 2 * p then s0Val else sks idx) := by
        funext idx; by_cases h0 : idx = 2 * p
        · subst h0; simp
        · simp [h0]
      rw [hsk_eq]
      refine ⟨h6_harv.1, h6_harv.2.1, h6_harv.2.2.1, fun i hi => ?_⟩
      have ha0 : (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i)).toNat = ADDR_PORS_VALS + 16 * i :=
        toNat_ofNat64_lt (by have := h6_harv.1; omega)
      have ha1 : (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * i + 8)).toNat = ADDR_PORS_VALS + 16 * i + 8 :=
        toNat_ofNat64_lt (by have := h6_harv.1; omega)
      have hkeq : ∀ a : Word, ADDR_PORS_VALS ≤ a.toNat → a.toNat < ADDR_PORS_VALS + 144 → st11.getMem a = st6.getMem a := fun a h1 h2 => by
        rw [h11_frame a (Or.inl (by omega)), SignFors.getMem_writeHash_2180_frame st9 l1Ans a rfl (Or.inr (by omega)),
          h9_frame a (Or.inr (Or.inl ⟨by omega, by omega⟩)), h8_frame a (Or.inr (Or.inr (by omega)))]
      rw [hkeq _ (by omega) (by have := h6_harv.1; omega), hkeq _ (by omega) (by have := h6_harv.1; omega)]
      exact h6_harv.2.2.2 i hi
    have h11_buf : PorsBufAt (2 * (p + 1))
        (fun idx => if idx == 2 * p then l0 else if idx == 2 * p + 1 then l1 else leaves idx) st11 := by
      intro idx hidx
      by_cases h0 : idx = 2 * p
      · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
        have hlo0 : st9.getMem (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * (2 * p))) = lo64 l0 := by
          simp only [st9, blkPorsLeaf1Pre.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            h8_s2, h8_gp, hS, hPB, ← BitVec.ofNat_add]
          rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            if_pos (congrArg (BitVec.ofNat 64) (by omega)), h8_out.1]
          exact (lo64_trunc128 l0Ans).symm
        have hhi0 : st9.getMem (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * (2 * p) + 8)) = hi64 l0 := by
          simp only [st9, blkPorsLeaf1Pre.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            h8_s2, h8_gp, hS, hPB, ← BitVec.ofNat_add]
          rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
            if_pos (congrArg (BitVec.ofNat 64) (by omega)), h8_out.2.1]
          exact (hi64_trunc128 l0Ans).symm
        constructor
        · rw [h11_frame _ (Or.inl (by rw [toNat_ofNat64_lt (by omega)]; omega)),
            SignFors.getMem_writeHash_2180_frame st9 l1Ans _ rfl (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega)), hlo0]
        · rw [h11_frame _ (Or.inl (by rw [toNat_ofNat64_lt (by omega)]; omega)),
            SignFors.getMem_writeHash_2180_frame st9 l1Ans _ rfl (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega)), hhi0]
      · by_cases h1 : idx = 2 * p + 1
        · subst h1; simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          constructor
          · simp only [st11, blkPorsPairNext.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              h10_s2, h10_gp, hS, hPB, ← BitVec.ofNat_add]
            rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
              if_pos (congrArg (BitVec.ofNat 64) (by omega)), h10_out.1]
            exact (lo64_trunc128 l1Ans).symm
          · simp only [st11, blkPorsPairNext.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              h10_s2, h10_gp, hS, hPB, ← BitVec.ofNat_add]
            rw [if_pos (congrArg (BitVec.ofNat 64) (by omega)), h10_out.2.1]
            exact (hi64_trunc128 l1Ans).symm
        · simp only [beq_false_of_ne h0, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
          have hlt2p : idx < 2 * p := by omega
          constructor
          · rw [h11_mem_nonbuf _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [toNat_ofNat64_lt (by omega)]; omega,
              by rw [toNat_ofNat64_lt (by omega)]; omega⟩))))]
            exact (hbuf idx hlt2p).1
          · rw [h11_mem_nonbuf _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [toNat_ofNat64_lt (by omega)]; omega,
              by rw [toNat_ofNat64_lt (by omega)]; omega⟩))))]
            exact (hbuf idx hlt2p).2
    -- Step fuel & cycle charge for one iteration
    let fNext := fRemL1 - blkPorsPairNext.res.steps
    have hfuel4 : fRemL1 = fNext + blkPorsPairNext.res.steps := by
      dsimp only [fNext, fRemL1, fRemL0, S_AFTER_PRF]; omega
    have hfuel_ge : fuel + S_PORS_GEN_MAX rem ≤ fNext := by
      dsimp only [fNext, fRemL1, fRemL0, S_AFTER_PRF]; omega
    rw [hfuel4, map_execute_steps hblkN]
    let cIter := 1 + blkPorsPairPrf.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkPorsPairPostPrf.res.cycles +
      cH0 + cH1 + blkPorsLeaf0Pre.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
      blkPorsLeaf1Pre.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkPorsPairNext.res.cycles
    have hcIter_le : cIter ≤ C_PORS_PAIR_ITER := by
      dsimp only [cIter, C_PORS_PAIR_ITER]
      have h1 : blkPorsHarv0Chk.res.steps = blkPorsHarv0Chk.res.cycles := rfl
      have h2 : blkPorsHarv0Store.res.steps = blkPorsHarv0Store.res.cycles := rfl
      have h3 : blkPorsHarv1Pre.res.steps = blkPorsHarv1Pre.res.cycles := rfl
      have h4 : blkPorsHarv1Chk.res.steps = blkPorsHarv1Chk.res.cycles := rfl
      have h5 : blkPorsHarv1Store.res.steps = blkPorsHarv1Store.res.cycles := rfl
      omega
    have hcharge : (fun exec : Execution =>
        kFn (((((((((((exec.charge blkPorsPairNext.res.cycles 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qPorsLeaf (pos48 pos) (addr16 ((2 * p + 1) % 2 ^ 16)) (addr16 ((2 * p + 1) / 2 ^ 16)) s1Val).blocks)
          (qPorsLeaf (pos48 pos) (addr16 ((2 * p + 1) % 2 ^ 16)) (addr16 ((2 * p + 1) / 2 ^ 16)) s1Val).blocks).charge
          blkPorsLeaf1Pre.res.cycles 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qPorsLeaf (pos48 pos) (addr16 ((2 * p) % 2 ^ 16)) (addr16 ((2 * p) / 2 ^ 16)) s0Val).blocks)
          (qPorsLeaf (pos48 pos) (addr16 ((2 * p) % 2 ^ 16)) (addr16 ((2 * p) / 2 ^ 16)) s0Val).blocks).charge
          blkPorsLeaf0Pre.res.cycles 0).charge cH1 0).charge cH0 0).charge
          blkPorsPairPostPrf.res.cycles 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qPrf2Pors (pos48 pos) (addr16 p) sk).blocks)
          (qPrf2Pors (pos48 pos) (addr16 p) sk).blocks).charge
          blkPorsPairPrf.res.cycles 0).charge 1 0)) =
        (fun exec => kFn (exec.charge cIter 3)) := by
      funext exec; congr 1
      simp only [charge_charge, blocks_qPrf2Pors, blocks_qPorsLeaf, Nat.mul_one, cIter]
      exact charge_eq' (by omega) (by omega)
    rw [hcharge]
    have h11_reg_keep : ∀ r, r ≠ s0 → r ≠ s2 → r ≠ s3 → r ≠ t0 → r ≠ t1 → r ≠ t5 → r ≠ a0 → r ≠ a1 → r ≠ a2 →
        st11.getReg r = s.getReg r := by
      intro r hs0n hs2n hs3n ht0 ht1 ht5 ha0 ha1 ha2
      have h11_10 : st11.getReg r = st10.getReg r := by
        cases r <;> first | exact absurd rfl hs0n | exact absurd rfl hs2n | exact absurd rfl ht0 | exact h10_gp.symm | exact h10_s11.symm | rfl
      rw [h11_10, SignFors.getReg_writeHash]
      have h9_8 : st9.getReg r = st8.getReg r := by
        cases r <;> first | exact absurd rfl ht0 | exact absurd rfl ht5 | exact absurd rfl ha0 | exact absurd rfl ha1 | exact absurd rfl ha2 | exact h8_gp.symm | exact h8_s11.symm | rfl
      rw [h9_8, SignFors.getReg_writeHash]
      have h7_6 : st7.getReg r = st6.getReg r := by
        cases r <;> first | exact absurd rfl ht0 | exact absurd rfl ht5 | exact absurd rfl ha0 | exact absurd rfl ha1 | exact absurd rfl ha2 | exact ((h6_reg_keep gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgp).symm | exact ((h6_reg_keep s11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs11).symm | rfl
      rw [h7_6]; exact h6_reg_keep r hs3n ht0 ht1 ht5 ha0 ha1 ha2
    have h11_s0 : st11.getReg s0 = BitVec.ofNat 64 (p + 1) := by
      change st10.getReg s0 + 1#64 = _
      have h10_s0 : st10.getReg s0 = BitVec.ofNat 64 p :=
        (SignFors.getReg_writeHash st9 l1Ans s0).trans ((show st9.getReg s0 = st8.getReg s0 from rfl).trans
          ((SignFors.getReg_writeHash st7 l0Ans s0).trans ((show st7.getReg s0 = st6.getReg s0 from rfl).trans
            ((h6_reg_keep s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs0))))
      rw [h10_s0, ← BitVec.ofNat_add]
    have h11_s2 : st11.getReg s2 = BitVec.ofNat 64 (PORS_BUF_BASE + 32 * (p + 1)) := by
      change st10.getReg s2 + 32#64 = _
      rw [h10_s2, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have h11_s3 : st11.getReg s3 = BitVec.ofNat 64 k2 :=
      (show st11.getReg s3 = st10.getReg s3 from rfl).trans ((SignFors.getReg_writeHash st9 l1Ans s3).trans
        ((show st9.getReg s3 = st8.getReg s3 from rfl).trans ((SignFors.getReg_writeHash st7 l0Ans s3).trans
          ((show st7.getReg s3 = st6.getReg s3 from rfl).trans h6_s3))))
    rw [show fNext = (fNext - S_PORS_GEN_MAX rem) + S_PORS_GEN_MAX rem by omega]
    refine ih (p + 1) k2
      (fun idx => if idx == 2 * p then s0Val else if idx == 2 * p + 1 then s1Val else sks idx)
      (fun idx => if idx == 2 * p then l0 else if idx == 2 * p + 1 then l1 else leaves idx)
      st11 (fNext - S_PORS_GEN_MAX rem) (fun exec => kFn (exec.charge cIter 3)) cont
      (by omega) rfl rfl rfl
      ((h11_reg_keep sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp)
      h11_s0
      ((h11_reg_keep s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1)
      h11_s2 h11_s3
      ((h11_reg_keep s4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4)
      ((h11_reg_keep s8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs8)
      ((h11_reg_keep s10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs10)
      ⟨(h11_mem_nonbuf _ (Or.inl (by decide))).trans hsk.1, (h11_mem_nonbuf _ (Or.inl (by decide))).trans hsk.2.1,
       (h11_mem_nonbuf _ (Or.inl (by decide))).trans hsk.2.2.1, (h11_mem_nonbuf _ (Or.inl (by decide))).trans hsk.2.2.2⟩
      ((h11_mem_nonbuf _ (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans hz48)
      ((h11_mem_nonbuf _ (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans hz56)
      ⟨hidxs.1, fun m => (h11_mem_nonbuf _ (Or.inr (Or.inr (Or.inl ⟨by rw [toNat_ofNat64_lt (by have := m.isLt; omega)]; omega,
        by rw [toNat_ofNat64_lt (by have := m.isLt; omega)]; omega⟩)))).trans (hidxs.2 m)⟩
      h11_harv h11_buf ?_
    intro res s' fuel' cyc' hf' hcyc' hpc' hgp' hs11' hsp' hs8' hs10' hsk' hidxs' hvals' hbuf' hfr'
    have hch2 : (fun exec : Execution => kFn ((exec.charge cyc' (3 * rem)).charge cIter 3)) =
        (fun exec : Execution => kFn (exec.charge (cIter + cyc') (3 * (rem + 1)))) := by
      funext exec; congr 1; simp only [charge_charge]; exact charge_eq' (by omega) (by omega)
    rw [hch2]
    exact hcont res s' fuel' (cIter + cyc') (by omega)
      (by simp only [C_PORS_GEN_MAX, Nat.add_mul, Nat.one_mul] at hcyc' ⊢; omega)
      hpc' hgp' hs11' hsp' hs8' hs10' hsk' hidxs' hvals' hbuf'
      (fun a ha => (hfr' a ha).trans (h11_mem_nonbuf a (by
        rcases ha with h | ⟨h1, h2⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

/-! ### 3. Phase 2a (`exec_porsOctLoop`, `idx 311..337` -> `338`): pure-step `octStep` harvest -/

private theorem exec_porsOctLoop {width : Nat} {nodes : Nat → Bytes 16} (hw_le : width ≤ 65536) :
    ∀ (n : Nat) (rem done : List Nat) (inIdx outIdx curLen authIdx : Nat) (s : MachineState),
      rem.length ≤ n → rem ≠ [] →
      outIdx ≤ inIdx → inIdx + rem.length = curLen → curLen ≤ 9 →
      done.length = outIdx →
      (∀ x ∈ rem, x < 2 * width) →
      authIdx + (octStep rem).2.length ≤ PORS_MAX_AUTH →
      s.pc = pcAt IDX_porsOctLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s2 = BitVec.ofNat 64 curLen →
      s.getReg s3 = BitVec.ofNat 64 (PORS_MAX_AUTH - authIdx) →
      s.getReg s4 = BitVec.ofNat 64 inIdx →
      s.getReg s5 = BitVec.ofNat 64 outIdx →
      s.getReg s7 = BitVec.ofNat 64 PORS_BUF_BASE →
      s.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * authIdx) →
      PorsIdxsSliceAt 0 done s →
      PorsIdxsSliceAt inIdx rem s →
      PorsBufAt (2 * width) nodes s →
      ∃ c s', c ≤ 150 * (octStep rem).1.length ∧
        Steps signImage s c c s' ∧
        s'.pc = pcAt 338 ∧
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
        s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
        s'.getReg s3 = BitVec.ofNat 64 (PORS_MAX_AUTH - (authIdx + (octStep rem).2.length)) ∧
        s'.getReg s5 = BitVec.ofNat 64 (outIdx + (octStep rem).1.length) ∧
        s'.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * (authIdx + (octStep rem).2.length)) ∧
        (∀ r, r ≠ s3 → r ≠ s4 → r ≠ s5 → r ≠ s6 → r ≠ s8 →
          r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ ra →
          s'.getReg r = s.getReg r) ∧
        PorsIdxsSliceAt 0 (done ++ (octStep rem).1) s' ∧
        (∀ j (hj : j < (octStep rem).2.length), ∀ k < 16,
          s'.getByte (BitVec.ofNat 64 (0x124 + 16 * (authIdx + j) + k)) =
            (nodes ((octStep rem).2[j]'hj)).extractLsb' (8 * k) 8) ∧
        (∀ a : Word, (a.toNat < 0x124 + 16 * authIdx ∨
            (0x124 + 16 * (authIdx + (octStep rem).2.length) ≤ a.toNat ∧ a.toNat < ADDR_PORS_IDXS) ∨
            ADDR_PORS_IDXS + 72 ≤ a.toNat) → s'.getByte a = s.getByte a) ∧
        (∀ wa : Word, wa.toNat % 8 = 0 →
            (wa.toNat + 8 ≤ 0x124 + 16 * authIdx ∨
            (0x124 + 16 * (authIdx + (octStep rem).2.length) ≤ wa.toNat ∧ wa.toNat < ADDR_PORS_IDXS) ∨
            ADDR_PORS_IDXS + 72 ≤ wa.toNat) → s'.getMem wa = s.getMem wa) := by
  intro n
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
  have hPB : PORS_BUF_BASE = 0x200000 := rfl
  have hMA : PORS_MAX_AUTH = 94 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction n with
  | zero => intro rem _ _ _ _ _ _ hlen hne; cases rem <;> simp at hlen hne
  | succ n' ih =>
    intro rem done inIdx outIdx curLen authIdx s hlen hne hout_le hsum hcur_le hdone_len hrem_lt hauth_le
      hpc hgp hs11 hs2 hs3 hs4 hs5 hs7 hs8 hdone hrem hbuf
    rcases rem with _ | ⟨x, remTail⟩
    · exact absurd rfl hne
    have hx_lt : x < 2 * width := hrem_lt x List.mem_cons_self
    -- 1. blkPorsOctHead (`311..315`)
    have hHead_obl : ∀ o ∈ blkPorsOctHead.res.st.obl, o.holds s := by
      intro o ho; simp only [blkPorsOctHead.res, List.mem_singleton] at ho; subst ho
      simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs4, hgp, hS,
        show (3#64 : Word).toNat % 64 = 3 by decide, shl_ofNat (by omega) (by omega : inIdx * 2 ^ 3 < 2 ^ 64),
        ← BitVec.ofNat_add]
      exact accessValid8_ofNat (by omega) (by omega)
    have hblkH := (pathRun_sound cfgNA signImage (pcAt 315) s 10 (pcAt IDX_porsOctLoop) stGpS11
      blkPorsOctHead.res blkPorsOctHead hHead_obl).1
    rw [stGpS11_toState_eq s (pcAt IDX_porsOctLoop) hpc hgp hs11] at hblkH
    set sH := blkPorsOctHead.res.toState s
    have hH_t0 : sH.getReg t0 = BitVec.ofNat 64 (SCRATCH_BASE + 8 * inIdx) := by
      simp only [sH, blkPorsOctHead.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs4, hgp, hS,
        show (3#64 : Word).toNat % 64 = 3 by decide, shl_ofNat (by omega) (by omega : inIdx * 2 ^ 3 < 2 ^ 64),
        ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hH_s6 : sH.getReg s6 = BitVec.ofNat 64 x := by
      simp only [sH, blkPorsOctHead.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
        Addr.eval, memEval, hs4, hgp, hS,
        show (3#64 : Word).toNat % 64 = 3 by decide, shl_ofNat (by omega) (by omega : inIdx * 2 ^ 3 < 2 ^ 64),
        ← BitVec.ofNat_add]
      rw [show BitVec.ofNat 64 (inIdx * 2 ^ 3 + 8192 + 1056) = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (inIdx + 0)) from
        congrArg (BitVec.ofNat 64) (by omega)]
      exact hrem 0 (by simp)
    have hH_t2 : sH.getReg t2 = BitVec.ofNat 64 (x % 2) := by
      have hraw : sH.getReg t2 = sH.getReg s6 &&& 1#64 := rfl
      rw [hraw, hH_s6]; exact and1_ofNat (by omega)
    have hH_mem : ∀ a, sH.getMem a = s.getMem a := fun _ => rfl
    -- Shared helper `hstore`: from `pcAt IDX_porsOctStore` (`332`) to `pcAt 338`
    have hstore : ∀ (s332 : MachineState) (nextRem : List Nat) (nextInIdx nextAuthIdx : Nat)
        (hsib : List Nat),
        nextRem.length ≤ n' →
        outIdx + 1 ≤ nextInIdx → nextInIdx + nextRem.length = curLen →
        nextAuthIdx + (octStep nextRem).2.length ≤ PORS_MAX_AUTH →
        authIdx ≤ nextAuthIdx → nextAuthIdx = authIdx + hsib.length →
        (octStep (x :: remTail)).1 = x / 2 :: (octStep nextRem).1 →
        (octStep (x :: remTail)).2 = hsib ++ (octStep nextRem).2 →
        s332.pc = pcAt IDX_porsOctStore →
        s332.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s332.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        s332.getReg s2 = BitVec.ofNat 64 curLen →
        s332.getReg s3 = BitVec.ofNat 64 (PORS_MAX_AUTH - nextAuthIdx) →
        s332.getReg s4 = BitVec.ofNat 64 nextInIdx →
        s332.getReg s5 = BitVec.ofNat 64 outIdx →
        s332.getReg s6 = BitVec.ofNat 64 x →
        s332.getReg s7 = BitVec.ofNat 64 PORS_BUF_BASE →
        s332.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * nextAuthIdx) →
        (∀ r, r ≠ s3 → r ≠ s4 → r ≠ s5 → r ≠ s6 → r ≠ s8 →
          r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ ra →
          s332.getReg r = s.getReg r) →
        PorsIdxsSliceAt 0 done s332 →
        PorsIdxsSliceAt nextInIdx nextRem s332 →
        PorsBufAt (2 * width) nodes s332 →
        (∀ x' ∈ nextRem, x' < 2 * width) →
        (∀ j (hj : j < hsib.length), ∀ k < 16,
          s332.getByte (BitVec.ofNat 64 (0x124 + 16 * (authIdx + j) + k)) =
            (nodes (hsib[j]'hj)).extractLsb' (8 * k) 8) →
        (∀ a : Word, (a.toNat < 0x124 + 16 * authIdx ∨ 0x124 + 16 * nextAuthIdx ≤ a.toNat) →
          s332.getByte a = s.getByte a) →
        (∀ wa : Word, wa.toNat % 8 = 0 →
          (wa.toNat + 8 ≤ 0x124 + 16 * authIdx ∨ 0x124 + 16 * nextAuthIdx ≤ wa.toNat) →
          s332.getMem wa = s.getMem wa) →
        ∃ c s', c ≤ 6 + 150 * (octStep nextRem).1.length ∧
          Steps signImage s332 c c s' ∧
          s'.pc = pcAt 338 ∧
          s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
          s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
          s'.getReg s3 = BitVec.ofNat 64 (PORS_MAX_AUTH - (authIdx + (octStep (x :: remTail)).2.length)) ∧
          s'.getReg s5 = BitVec.ofNat 64 (outIdx + (octStep (x :: remTail)).1.length) ∧
          s'.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * (authIdx + (octStep (x :: remTail)).2.length)) ∧
          (∀ r, r ≠ s3 → r ≠ s4 → r ≠ s5 → r ≠ s6 → r ≠ s8 →
            r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ ra →
            s'.getReg r = s.getReg r) ∧
          PorsIdxsSliceAt 0 (done ++ (octStep (x :: remTail)).1) s' ∧
          (∀ j (hj : j < (octStep (x :: remTail)).2.length), ∀ k < 16,
            s'.getByte (BitVec.ofNat 64 (0x124 + 16 * (authIdx + j) + k)) =
              (nodes ((octStep (x :: remTail)).2[j]'hj)).extractLsb' (8 * k) 8) ∧
          (∀ a : Word, (a.toNat < 0x124 + 16 * authIdx ∨
              (0x124 + 16 * (authIdx + (octStep (x :: remTail)).2.length) ≤ a.toNat ∧ a.toNat < ADDR_PORS_IDXS) ∨
              ADDR_PORS_IDXS + 72 ≤ a.toNat) → s'.getByte a = s.getByte a) ∧
          (∀ wa : Word, wa.toNat % 8 = 0 →
              (wa.toNat + 8 ≤ 0x124 + 16 * authIdx ∨
              (0x124 + 16 * (authIdx + (octStep (x :: remTail)).2.length) ≤ wa.toNat ∧ wa.toNat < ADDR_PORS_IDXS) ∨
              ADDR_PORS_IDXS + 72 ≤ wa.toNat) → s'.getMem wa = s.getMem wa) := by
      intro s332 nextRem nextInIdx nextAuthIdx hsib hnr_len hout1 hnsum hnauth hauth_inc hauth_eq
        hoct1 hoct2 hpc332 hgp332 hs11_332 hs2_332 hs3_332 hs4_332 hs5_332 hs6_332 hs7_332 hs8_332
        hreg332 hdone332 hrem332 hbuf332 hnr_lt hsib_bytes hbyte332 hmem332
      have hSt_obl : ∀ o ∈ blkPorsOctStore.res.st.obl, o.holds s332 := by
        intro o ho; simp only [blkPorsOctStore.res, List.mem_singleton] at ho; subst ho
        simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs5_332, hgp332, hS,
          show (3#64 : Word).toNat % 64 = 3 by decide, shl_ofNat (by omega) (by omega : outIdx * 2 ^ 3 < 2 ^ 64),
          ← BitVec.ofNat_add]
        exact accessValid8_ofNat (by omega) (by omega)
      have hblkSt := (pathRun_sound cfgNA signImage (pcAt 337) s332 10 (pcAt IDX_porsOctStore) stGpS11
        blkPorsOctStore.res blkPorsOctStore hSt_obl).1
      rw [stGpS11_toState_eq s332 (pcAt IDX_porsOctStore) hpc332 hgp332 hs11_332] at hblkSt
      set s337 := blkPorsOctStore.res.toState s332
      have h337_mem_ne : ∀ wa : Word, wa ≠ BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * outIdx) →
          s337.getMem wa = s332.getMem wa := fun wa hne =>
        Result.toState_getMem_frame blkPorsOctStore.res s332 wa (by
          simp only [blkPorsOctStore.res, List.mem_singleton, forall_eq]
          simp only [Addr.eval, E.eval, BinOp.eval, hs5_332, hgp332, hS,
            show (3#64 : Word).toNat % 64 = 3 by decide, shl_ofNat (by omega) (by omega : outIdx * 2 ^ 3 < 2 ^ 64),
            ← BitVec.ofNat_add]
          rw [show outIdx * 2 ^ 3 + 8192 + 1056 = ADDR_PORS_IDXS + 8 * outIdx by clear * - hPI; omega]
          exact hne)
      have h337_done' : PorsIdxsSliceAt 0 (done ++ [x / 2]) s337 := by
        intro j hj
        simp only [List.length_append, List.length_singleton, Nat.zero_add] at hj ⊢
        by_cases hjo : j < outIdx
        · rw [List.getElem_append_left (by omega),
            h337_mem_ne _ (ofNat64_ne_of_ne' (by clear * - hjo hPI hout_le hsum hcur_le; omega) (by clear * - hPI hout_le hsum hcur_le; omega) (by clear * - hjo hPI; omega))]
          simpa [Nat.zero_add] using hdone332 j (by omega)
        · have hjeq : j = outIdx := by omega
          subst hjeq
          rw [List.getElem_append_right (by omega)]
          simp only [hdone_len, Nat.sub_self, List.getElem_cons_zero]
          simp only [s337, blkPorsOctStore.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hs5_332, hs6_332, hgp332, hS, show (3#64 : Word).toNat % 64 = 3 by decide,
            show (1#64 : Word).toNat % 64 = 1 by decide,
            shl_ofNat (by clear * - hdone_len hout_le hsum hcur_le; omega) (by clear * - hdone_len hout_le hsum hcur_le; omega : j * 2 ^ 3 < 2 ^ 64), ← BitVec.ofNat_add]
          rw [if_pos (congrArg (BitVec.ofNat 64) (by clear * - hPI; omega)), shr1_ofNat (by clear * - hx_lt hw_le; omega)]
      have h337_s4 : s337.getReg s4 = BitVec.ofNat 64 nextInIdx := hs4_332
      have h337_s2 : s337.getReg s2 = BitVec.ofNat 64 curLen := hs2_332
      have h337_s5 : s337.getReg s5 = BitVec.ofNat 64 (outIdx + 1) := by
        simp only [s337, blkPorsOctStore.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs5_332, ← BitVec.ofNat_add]
      have hf337 : fetch signImage s337 = some (.base (.BLTU s4 s2 (rel13 135 109))) :=
        fetch_sign (i := 337) rfl rfl
      have h337_byte_out : ∀ a : Word, (a.toNat < ADDR_PORS_IDXS ∨ ADDR_PORS_IDXS + 72 ≤ a.toNat) →
          s337.getByte a = s332.getByte a := fun a ha =>
        getByte_eq_of_getMem_eq (h337_mem_ne _ (by
          intro h; have ht := congrArg BitVec.toNat h
          rw [alignToDword_toNat, toNat_ofNat64_lt (by omega)] at ht; omega))
      cases nextRem with
      | nil =>
        have hni_eq : nextInIdx = curLen := by simp at hnsum; omega
        have hult : BitVec.ult (s337.getReg s4) (s337.getReg s2) = false := by
          rw [h337_s4, h337_s2, hni_eq, BitVec.ult_eq_decide]; exact decide_eq_false (Nat.lt_irrefl _)
        have st337 : Steps signImage s337 1 1 (s337.setPC (pcAt 338)) :=
          (step_bltu_not_taken hf337 hult).of_state_eq rfl
        have hoct1' : (octStep (x :: remTail)).1 = [x / 2] := by simpa [octStep] using hoct1
        have hoct2' : (octStep (x :: remTail)).2 = hsib := by simpa [octStep] using hoct2
        refine ⟨blkPorsOctStore.res.steps + 1, s337.setPC (pcAt 338), by simp [blkPorsOctStore.res],
          Steps.of_eq (Steps.trans hblkSt st337) (by decide) (by decide), rfl,
          (getReg_setPC ..).trans rfl, (getReg_setPC ..).trans rfl,
          by rw [hoct2', ← hauth_eq, getReg_setPC]; exact hs3_332,
          by rw [hoct1', List.length_singleton, getReg_setPC]; exact h337_s5,
          by rw [hoct2', ← hauth_eq, getReg_setPC]; exact hs8_332,
          fun r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra => by
            rw [getReg_setPC]
            have h1 : s337.getReg r = s332.getReg r := by
              cases r <;> first | exact absurd rfl hr5 | exact absurd rfl hr6 | exact absurd rfl ht0 | exact hgp332.symm | exact hs11_332.symm | rfl
            rw [h1]; exact hreg332 r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra,
          by rw [hoct1']; exact fun j hj => (getMem_setPC ..).trans (h337_done' j hj),
          fun j hj k hk => by
            rw [getByte_setPC, h337_byte_out _ (Or.inl (by rw [toNat_ofNat64_lt (by rw [hoct2'] at hj; omega)]; rw [hoct2'] at hj; omega))]
            have hj' : j < hsib.length := by rwa [← hoct2']
            have hget : (octStep (x :: remTail)).2[j]'hj = hsib[j]'hj' := by simp [hoct2']
            rw [hget]; exact hsib_bytes j hj' k hk,
          fun a ha => by
            rw [getByte_setPC, h337_byte_out a (by rcases ha with h | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr h])]
            exact hbyte332 a (by rw [hoct2', ← hauth_eq] at ha; rcases ha with h | ⟨h, _⟩ | h <;> [exact Or.inl h; exact Or.inr h; exact Or.inr (by omega)]),
          fun wa hwa ha => by
            rw [getMem_setPC, h337_mem_ne wa (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at ha; omega)]
            exact hmem332 wa hwa (by rw [hoct2', ← hauth_eq] at ha; rcases ha with h | ⟨h, _⟩ | h <;> [exact Or.inl h; exact Or.inr h; exact Or.inr (by omega)])⟩
      | cons z zs =>
        have hni_lt : nextInIdx < curLen := by simp at hnsum; omega
        have hult : BitVec.ult (s337.getReg s4) (s337.getReg s2) = true := by
          rw [h337_s4, h337_s2, BitVec.ult_eq_decide, toNat_ofNat64_lt (by omega), toNat_ofNat64_lt (by omega)]
          exact decide_eq_true hni_lt
        have st337 : Steps signImage s337 1 1 (s337.setPC (pcAt IDX_porsOctLoop)) :=
          (step_bltu_taken hf337 hult).of_state_eq
            (by rw [show s337.pc = pcAt 337 from rfl, show pcAt 337 + signExtend13 (rel13 135 109) = pcAt IDX_porsOctLoop by decide])
        set sRec := s337.setPC (pcAt IDX_porsOctLoop)
        obtain ⟨cRec, sFin, hcRec, hstRec, hF_pc, hF_gp, hF_s11, hF_s3, hF_s5, hF_s8, hF_reg, hF_idxs, hF_auth, hF_byte, hF_mem⟩ :=
          ih (z :: zs) (done ++ [x / 2]) nextInIdx (outIdx + 1) curLen nextAuthIdx sRec
            hnr_len (List.cons_ne_nil z zs) hout1 hnsum hcur_le (by simp [hdone_len]) hnr_lt hnauth
            rfl ((getReg_setPC ..).trans rfl) ((getReg_setPC ..).trans rfl)
            ((getReg_setPC ..).trans h337_s2) ((getReg_setPC ..).trans hs3_332)
            ((getReg_setPC ..).trans h337_s4) ((getReg_setPC ..).trans h337_s5)
            ((getReg_setPC ..).trans hs7_332) ((getReg_setPC ..).trans hs8_332)
            (fun j hj => (getMem_setPC ..).trans (h337_done' j hj))
            (fun j hj => (getMem_setPC ..).trans ((h337_mem_ne _ (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hrem332 j hj)))
            (fun idx hidx =>
              ⟨(getMem_setPC ..).trans ((h337_mem_ne _ (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hbuf332 idx hidx).1),
               (getMem_setPC ..).trans ((h337_mem_ne _ (ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).trans (hbuf332 idx hidx).2)⟩)
        have hlen_oct1 : (octStep (x :: remTail)).1.length = 1 + (octStep (z :: zs)).1.length := by rw [hoct1]; simp; omega
        have hlen_oct2 : authIdx + (octStep (x :: remTail)).2.length = nextAuthIdx + (octStep (z :: zs)).2.length := by
          rw [hoct2, List.length_append]; omega
        refine ⟨blkPorsOctStore.res.steps + 1 + cRec, sFin, by simp [blkPorsOctStore.res]; omega,
          Steps.of_eq (Steps.trans hblkSt (Steps.trans st337 hstRec))
            (by simp [blkPorsOctStore.res]; omega) (by simp [blkPorsOctStore.res]; omega),
          hF_pc, hF_gp, hF_s11,
          by rw [hlen_oct2]; exact hF_s3,
          by rw [hlen_oct1, ← Nat.add_assoc]; exact hF_s5,
          by rw [hlen_oct2]; exact hF_s8,
          fun r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra => by
            rw [hF_reg r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra, getReg_setPC]
            have h1 : s337.getReg r = s332.getReg r := by
              cases r <;> first | exact absurd rfl hr5 | exact absurd rfl hr6 | exact absurd rfl ht0 | exact hgp332.symm | exact hs11_332.symm | rfl
            rw [h1]; exact hreg332 r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra,
          by rw [hoct1, List.append_cons]; exact hF_idxs,
          fun j hj k hk => by
            by_cases hjs : j < hsib.length
            · have hlt : (BitVec.ofNat 64 (0x124 + 16 * (authIdx + j) + k)).toNat < 0x124 + 16 * nextAuthIdx := by
                rw [toNat_ofNat64_lt (by omega)]; omega
              rw [hF_byte _ (Or.inl hlt), getByte_setPC, h337_byte_out _ (Or.inl (by omega))]
              have hget : (octStep (x :: remTail)).2[j]'hj = hsib[j]'hjs := by
                simp only [hoct2]; exact List.getElem_append_left hjs
              rw [hget]; exact hsib_bytes j hjs k hk
            · have hj2 : j - hsib.length < (octStep (z :: zs)).2.length := by
                rw [hoct2, List.length_append] at hj; omega
              have hget : (octStep (x :: remTail)).2[j]'hj = (octStep (z :: zs)).2[j - hsib.length]'hj2 := by
                simp only [hoct2]; exact List.getElem_append_right (by omega)
              rw [hget, show authIdx + j = nextAuthIdx + (j - hsib.length) by omega]
              exact hF_auth (j - hsib.length) hj2 k hk,
          fun a ha => by
            rw [hF_byte a (by rw [hlen_oct2] at ha; rcases ha with h | h | h; exact Or.inl (by omega); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)),
              getByte_setPC, h337_byte_out a (by rcases ha with h | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr h])]
            exact hbyte332 a (by rw [hlen_oct2] at ha; rcases ha with h | ⟨h, _⟩ | h <;> [exact Or.inl h; exact Or.inr (by omega); exact Or.inr (by omega)]),
          fun wa hwa ha => by
            rw [hF_mem wa hwa (by rw [hlen_oct2] at ha; rcases ha with h | h | h; exact Or.inl (by omega); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)),
              getMem_setPC, h337_mem_ne wa (by intro h; rw [h, toNat_ofNat64_lt (by omega)] at ha; omega)]
            exact hmem332 wa hwa (by rw [hlen_oct2] at ha; rcases ha with h | ⟨h, _⟩ | h <;> [exact Or.inl h; exact Or.inr (by omega); exact Or.inr (by omega)])⟩
    -- Shared helper `hemit`: from `pcAt IDX_porsOctEmit` (`323`) -> `hstore`
    have hemit : ∀ (s323 : MachineState),
        (octStep (x :: remTail)).1 = x / 2 :: (octStep remTail).1 →
        (octStep (x :: remTail)).2 = (x ^^^ 1) :: (octStep remTail).2 →
        s323.pc = pcAt IDX_porsOctEmit →
        s323.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s323.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        s323.getReg s2 = BitVec.ofNat 64 curLen →
        s323.getReg s3 = BitVec.ofNat 64 (PORS_MAX_AUTH - authIdx) →
        s323.getReg s4 = BitVec.ofNat 64 inIdx →
        s323.getReg s5 = BitVec.ofNat 64 outIdx →
        s323.getReg s6 = BitVec.ofNat 64 x →
        s323.getReg s7 = BitVec.ofNat 64 PORS_BUF_BASE →
        s323.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * authIdx) →
        (∀ r, r ≠ s3 → r ≠ s4 → r ≠ s5 → r ≠ s6 → r ≠ s8 →
          r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ ra →
          s323.getReg r = s.getReg r) →
        (∀ a, s323.getMem a = s.getMem a) →
        ∃ c s', c ≤ 130 + 150 * (octStep remTail).1.length ∧
          Steps signImage s323 c c s' ∧
          s'.pc = pcAt 338 ∧
          s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
          s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
          s'.getReg s3 = BitVec.ofNat 64 (PORS_MAX_AUTH - (authIdx + (octStep (x :: remTail)).2.length)) ∧
          s'.getReg s5 = BitVec.ofNat 64 (outIdx + (octStep (x :: remTail)).1.length) ∧
          s'.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * (authIdx + (octStep (x :: remTail)).2.length)) ∧
          (∀ r, r ≠ s3 → r ≠ s4 → r ≠ s5 → r ≠ s6 → r ≠ s8 →
            r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ ra →
            s'.getReg r = s.getReg r) ∧
          PorsIdxsSliceAt 0 (done ++ (octStep (x :: remTail)).1) s' ∧
          (∀ j (hj : j < (octStep (x :: remTail)).2.length), ∀ k < 16,
            s'.getByte (BitVec.ofNat 64 (0x124 + 16 * (authIdx + j) + k)) =
              (nodes ((octStep (x :: remTail)).2[j]'hj)).extractLsb' (8 * k) 8) ∧
          (∀ a : Word, (a.toNat < 0x124 + 16 * authIdx ∨
              (0x124 + 16 * (authIdx + (octStep (x :: remTail)).2.length) ≤ a.toNat ∧ a.toNat < ADDR_PORS_IDXS) ∨
              ADDR_PORS_IDXS + 72 ≤ a.toNat) → s'.getByte a = s.getByte a) ∧
          (∀ wa : Word, wa.toNat % 8 = 0 →
              (wa.toNat + 8 ≤ 0x124 + 16 * authIdx ∨
              (0x124 + 16 * (authIdx + (octStep (x :: remTail)).2.length) ≤ wa.toNat ∧ wa.toNat < ADDR_PORS_IDXS) ∨
              ADDR_PORS_IDXS + 72 ≤ wa.toNat) → s'.getMem wa = s.getMem wa) := by
      intro s323 ho1 ho2 hpc323 hgp323 hs11_323 hs2_323 hs3_323 hs4_323 hs5_323 hs6_323 hs7_323 hs8_323 hreg323 hmem323
      have hauth_lt : authIdx < PORS_MAX_AUTH := by rw [ho2, List.length_cons] at hauth_le; omega
      have hsib_lt : (x ^^^ 1) < 2 * width := by
        rw [xor1_eq_ite]; by_cases h : x % 2 = 0 <;> simp [h] <;> omega
      have hblkEC := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) s323 15 (pcAt IDX_porsOctEmit) stGpS11
        blkPorsOctEmitCall.res blkPorsOctEmitCall (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq s323 (pcAt IDX_porsOctEmit) hpc323 hgp323 hs11_323] at hblkEC
      set sEC := blkPorsOctEmitCall.res.toState s323
      have hEC_a0 : sEC.getReg a0 = BitVec.ofNat 64 (0x124 + 16 * authIdx) := hs8_323
      have hEC_a1 : sEC.getReg a1 = BitVec.ofNat 64 (PORS_BUF_BASE + 16 * (x ^^^ 1)) := by
        have hx64 : x < 2 ^ 64 := by omega
        have hs4 : (x ^^^ 1) * 2 ^ 4 < 2 ^ 64 := by omega
        simp only [sEC, blkPorsOctEmitCall.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
          hs6_323, hs7_323, hPB, show (4#64 : Word).toNat % 64 = 4 by decide,
          xor1_ofNat hx64, shl_ofNat (by decide : 4 < 64) hs4, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hEC_a2 : sEC.getReg a2 = 16#64 := rfl
      have hEC_ra : sEC.getReg ra = pcAt 329 := rfl
      obtain ⟨sM, hmM, hM_pc, hM_reg, hM_cp, hM_fr⟩ :=
        procMemcpyBytes_spec codeAt_sign_memcpyBytes 16 sEC rfl hEC_a2
          (by rw [hEC_a0, toNat_ofNat64_lt (by omega)]; omega)
          (by rw [hEC_a1, toNat_ofNat64_lt (by omega)]; omega)
          (Or.inl (by rw [hEC_a0, hEC_a1, toNat_ofNat64_lt (by omega), toNat_ofNat64_lt (by omega)]; omega))
          (by rw [hEC_ra]; decide)
      have hM_gp : sM.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
        (hM_reg gp (by decide) (by decide) (by decide) (by decide)).trans rfl
      have hM_s11 : sM.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
        (hM_reg s11 (by decide) (by decide) (by decide) (by decide)).trans rfl
      have hblkEP := (pathRun_sound cfgNA signImage (pcAt IDX_porsOctStore) sM 10 (pcAt 329) stGpS11
        blkPorsOctEmitPost.res blkPorsOctEmitPost (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq sM (pcAt 329) (hM_pc.trans hEC_ra) hM_gp hM_s11] at hblkEP
      set sEP := blkPorsOctEmitPost.res.toState sM
      have hEP_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 →
          (wa.toNat + 8 ≤ 0x124 + 16 * authIdx ∨ 0x124 + 16 * (authIdx + 1) ≤ wa.toNat) →
          sEP.getMem wa = s.getMem wa := by
        intro wa hwa hout
        have h264 : wa.toNat + 8 ≤ 2 ^ 64 := by have := wa.isLt; omega
        change sM.getMem wa = s.getMem wa
        rw [SignHtDriver.getMem_eq_of_getByte_eq hwa h264 (fun k hk => by
          have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact hM_fr _ (by rw [hEC_a0, toNat_ofNat64_lt (by omega), hto]; omega)),
          show sEC.getMem wa = s323.getMem wa from rfl, hmem323 wa]
      have hEP_byte_out : ∀ a : Word, (a.toNat < 0x124 + 16 * authIdx ∨ 0x124 + 16 * (authIdx + 1) ≤ a.toNat) →
          sEP.getByte a = s.getByte a := fun a ha => by
        change sM.getByte a = s.getByte a
        rw [hM_fr a (by rw [hEC_a0, toNat_ofNat64_lt (by omega)]; omega)]
        exact getByte_eq_of_getMem_eq (hmem323 _)
      have hEP_sib : ∀ j (hj : j < [x ^^^ 1].length), ∀ k < 16,
          sEP.getByte (BitVec.ofNat 64 (0x124 + 16 * (authIdx + j) + k)) =
            (nodes ([x ^^^ 1][j]'hj)).extractLsb' (8 * k) 8 := by
        intro j hj k hk
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simp only [Nat.add_zero, List.getElem_cons_zero]
        change sM.getByte _ = _
        have ha : BitVec.ofNat 64 (0x124 + 16 * authIdx + k) = sEC.getReg a0 + BitVec.ofNat 64 k := by
          rw [hEC_a0, ← BitVec.ofNat_add]
        rw [ha, hM_cp k hk, hEC_a1, ← BitVec.ofNat_add]
        have hsrc_eq : sEC.getByte (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * (x ^^^ 1) + k)) =
            s.getByte (BitVec.ofNat 64 (PORS_BUF_BASE + 16 * (x ^^^ 1) + k)) :=
          getByte_eq_of_getMem_eq (hmem323 _)
        rw [hsrc_eq]
        exact getByte_bytes16_of_lohi s (PORS_BUF_BASE + 16 * (x ^^^ 1)) (nodes (x ^^^ 1))
          (by omega) (by omega) (hbuf (x ^^^ 1) hsib_lt).1 (hbuf (x ^^^ 1) hsib_lt).2 k hk
      obtain ⟨cSt, sFin, hcSt, hstSt, hrest⟩ :=
        hstore sEP remTail (inIdx + 1) (authIdx + 1) [x ^^^ 1]
          (by simp at hlen; omega) (by omega) (by simp at hsum; omega)
          (by rw [ho2, List.length_cons] at hauth_le; omega) (by omega) (by simp)
          ho1 ho2 rfl rfl rfl
          ((hM_reg s2 (by decide) (by decide) (by decide) (by decide)).trans hs2_323)
          (by simp only [sEP, blkPorsOctEmitPost.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
                hM_reg s3 (by decide) (by decide) (by decide) (by decide), show sEC.getReg s3 = s323.getReg s3 from rfl,
                hs3_323, sub1_ofNat_eq (by omega : 0 < PORS_MAX_AUTH - authIdx)]
              exact congrArg (BitVec.ofNat 64) (by omega))
          (by simp only [sEP, blkPorsOctEmitPost.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
                hM_reg s4 (by decide) (by decide) (by decide) (by decide), show sEC.getReg s4 = s323.getReg s4 from rfl,
                hs4_323, ← BitVec.ofNat_add])
          ((hM_reg s5 (by decide) (by decide) (by decide) (by decide)).trans hs5_323)
          ((hM_reg s6 (by decide) (by decide) (by decide) (by decide)).trans hs6_323)
          ((hM_reg s7 (by decide) (by decide) (by decide) (by decide)).trans hs7_323)
          (by simp only [sEP, blkPorsOctEmitPost.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
                hM_reg s8 (by decide) (by decide) (by decide) (by decide), show sEC.getReg s8 = s323.getReg s8 from rfl,
                hs8_323, ← BitVec.ofNat_add]
              exact congrArg (BitVec.ofNat 64) (by omega))
          (fun r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra => by
            have h1 : sEP.getReg r = sM.getReg r := by
              cases r <;> first | exact absurd rfl hr3 | exact absurd rfl hr4 | exact absurd rfl hr8 | exact hM_gp.symm | exact hM_s11.symm | rfl
            rw [h1, hM_reg r ha0 ha1 ha2 ht0]
            have h2 : sEC.getReg r = s323.getReg r := by
              cases r <;> first | exact absurd rfl ha0 | exact absurd rfl ha1 | exact absurd rfl ha2 | exact absurd rfl ht0 | exact absurd rfl hra | exact hgp323.symm | exact hs11_323.symm | rfl
            rw [h2]; exact hreg323 r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra)
          (fun j hj => (hEP_mem_out _ (by rw [toNat_ofNat64_lt (by omega)]; omega)
            (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))).trans (hdone j hj))
          (fun j hj => (hEP_mem_out _ (by rw [toNat_ofNat64_lt (by simp at hsum; omega)]; omega)
            (Or.inr (by rw [toNat_ofNat64_lt (by simp at hsum; omega)]; omega))).trans (by
              have h := hrem (j + 1) (by simp; omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 j] using h))
          (fun idx hidx =>
            ⟨(hEP_mem_out _ (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))).trans (hbuf idx hidx).1,
             (hEP_mem_out _ (by rw [toNat_ofNat64_lt (by omega)]; omega)
              (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))).trans (hbuf idx hidx).2⟩)
          (fun x' hx' => hrem_lt x' (List.mem_cons_of_mem _ hx'))
          hEP_sib hEP_byte_out hEP_mem_out
      exact ⟨blkPorsOctEmitCall.res.steps + (7 * 16 + 2) + blkPorsOctEmitPost.res.steps + cSt, sFin,
        by simp [blkPorsOctEmitCall.res, blkPorsOctEmitPost.res]; omega,
        Steps.of_eq (Steps.trans hblkEC (Steps.trans hmM (Steps.trans hblkEP hstSt)))
          (by simp [blkPorsOctEmitCall.res, blkPorsOctEmitPost.res]; omega)
          (by simp [blkPorsOctEmitCall.res, blkPorsOctEmitPost.res]; omega), hrest⟩
    -- 2. Dispatch `315`: `bne t2 zero (rel13 113 121)`
    have hf315 : fetch signImage sH = some (.base (.BNE t2 zero (rel13 113 121))) :=
      fetch_sign (i := 315) rfl rfl
    by_cases heven : x % 2 = 0
    · have st315 : Steps signImage sH 1 1 (sH.setPC (pcAt 316)) :=
        (step_bne_not_taken hf315 (by rw [hH_t2, heven, getReg_zero])).of_state_eq rfl
      set s316 := sH.setPC (pcAt 316)
      have hf316 : fetch signImage s316 = some (.base (.ADDI t3 s4 1#12)) := fetch_sign (i := 316) rfl rfl
      have st316 : Steps signImage s316 1 1 ((s316.setReg t3 (BitVec.ofNat 64 (inIdx + 1))).setPC (pcAt 317)) :=
        (step_addi hf316).of_state_eq
          (by simp only [s316, getReg_setPC, show sH.getReg s4 = s.getReg s4 from rfl, hs4,
                show signExtend12 1#12 = 1#64 by decide, ← BitVec.ofNat_add, pc_setPC']; rfl)
      set s317 := (s316.setReg t3 (BitVec.ofNat 64 (inIdx + 1))).setPC (pcAt 317)
      have hf317 : fetch signImage s317 = some (.base (.BGEU t3 s2 (rel13 115 121))) :=
        fetch_sign (i := 317) rfl rfl
      cases remTail with
      | nil =>
        have hin1 : inIdx + 1 = curLen := by simp at hsum; omega
        have st317 : Steps signImage s317 1 1 (s317.setPC (pcAt IDX_porsOctEmit)) :=
          (step_bgeu_taken hf317 (by
            simp only [s317, s316, getReg_setPC, getReg_setReg_eq (by decide : t3 ≠ .x0),
              getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s2), show sH.getReg s2 = s.getReg s2 from rfl,
              hs2, hin1, BitVec.ult_eq_decide]; exact decide_eq_false (Nat.lt_irrefl _))).of_state_eq
            (by rw [show s317.pc = pcAt 317 from rfl, show pcAt 317 + signExtend13 (rel13 115 121) = pcAt IDX_porsOctEmit by decide])
        have ho1 : (octStep [x]).1 = [x / 2] := by simp [octStep]
        have ho2 : (octStep [x]).2 = [x ^^^ 1] := by simp [octStep, xor1_eq_ite, heven]
        obtain ⟨cE, sFin, hcE, hstE, hrest⟩ :=
          hemit (s317.setPC (pcAt IDX_porsOctEmit)) (by simpa [octStep] using ho1) (by simpa [octStep] using ho2)
            rfl (by simp [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ gp)]; rfl)
            (by simp [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s11)]; rfl)
            (by simp [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s2)]; exact hs2)
            (by simp [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s3)]; exact hs3)
            (by simp [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s4)]; exact hs4)
            (by simp [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s5)]; exact hs5)
            (by simp [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s6)]; exact hH_s6)
            (by simp [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s7)]; exact hs7)
            (by simp [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s8)]; exact hs8)
            (fun r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra => by
              simp only [s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm ht3)]
              cases r <;> first | exact absurd rfl hr6 | exact absurd rfl ht0 | exact absurd rfl ht2 | exact hgp.symm | exact hs11.symm | rfl)
            (fun _ => by simp [s317, s316, getMem_setPC, getMem_setReg, hH_mem])
        exact ⟨blkPorsOctHead.res.steps + 3 + cE, sFin, by simp [blkPorsOctHead.res, octStep] at hcE ⊢; omega,
          Steps.of_eq (Steps.trans hblkH (Steps.trans st315 (Steps.trans st316 (Steps.trans st317 hstE))))
            (by simp [blkPorsOctHead.res]; omega) (by simp [blkPorsOctHead.res]; omega), hrest⟩
      | cons y rest =>
        have hin1_lt : inIdx + 1 < curLen := by simp at hsum; omega
        have st317 : Steps signImage s317 1 1 (s317.setPC (pcAt 318)) :=
          (step_bgeu_not_taken hf317 (by
            simp only [s317, s316, getReg_setPC, getReg_setReg_eq (by decide : t3 ≠ .x0),
              getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s2), show sH.getReg s2 = s.getReg s2 from rfl,
              hs2, BitVec.ult_eq_decide]
            rw [toNat_ofNat64_lt (by omega), toNat_ofNat64_lt (by omega)]
            exact decide_eq_true hin1_lt)).of_state_eq rfl
        set s318 := s317.setPC (pcAt 318)
        have hy_lt : y < 2 * width := hrem_lt y (List.mem_cons_of_mem _ List.mem_cons_self)
        have h318_t0 : s318.getReg t0 = BitVec.ofNat 64 (SCRATCH_BASE + 8 * inIdx) := by
          simp only [s318, s317, s316, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t0)]; exact hH_t0
        have h318_addr : s318.getReg t0 + signExtend12 0x428#12 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (inIdx + 1)) := by
          rw [h318_t0, show signExtend12 0x428#12 = 0x428#64 by decide, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
        have hf318 : fetch signImage s318 = some (.base (.LD t4 t0 0x428#12)) := fetch_sign (i := 318) rfl rfl
        have st318 : Steps signImage s318 1 1 ((s318.setReg t4 (BitVec.ofNat 64 y)).setPC (pcAt 319)) :=
          (Asm.step_ld hf318
            (by rw [h318_addr]; exact accessValid8_ofNat (by omega) (by omega))).of_state_eq
            (by rw [h318_addr]; simp only [s318, s317, s316, getMem_setPC, getMem_setReg, hH_mem]
                rw [show s.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (inIdx + 1))) = BitVec.ofNat 64 y from hrem 1 (by simp)]
                rfl)
        set s319 := (s318.setReg t4 (BitVec.ofNat 64 y)).setPC (pcAt 319)
        have hf319 : fetch signImage s319 = some (.base (.ADDI t5 s6 1#12)) := fetch_sign (i := 319) rfl rfl
        have st319 : Steps signImage s319 1 1 ((s319.setReg t5 (BitVec.ofNat 64 (x + 1))).setPC (pcAt 320)) :=
          (step_addi hf319).of_state_eq
            (by simp only [s319, s318, s317, s316, getReg_setPC,
                  getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ s6), getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ s6),
                  hH_s6, show signExtend12 1#12 = 1#64 by decide, ← BitVec.ofNat_add]; rfl)
        set s320 := (s319.setReg t5 (BitVec.ofNat 64 (x + 1))).setPC (pcAt 320)
        have hf320 : fetch signImage s320 = some (.base (.BNE t4 t5 (rel13 118 121))) :=
          fetch_sign (i := 320) rfl rfl
        have h320_keep : ∀ r, r ≠ t3 → r ≠ t4 → r ≠ t5 → s320.getReg r = sH.getReg r := fun r h3 h4 h5 => by
          simp only [s320, s319, s318, s317, s316, getReg_setPC,
            getReg_setReg_ne _ _ _ _ (Ne.symm h5), getReg_setReg_ne _ _ _ _ (Ne.symm h4),
            getReg_setReg_ne _ _ _ _ (Ne.symm h3)]
        by_cases hpair : y = x + 1
        · -- Even sibling pair! `320` not taken, `321`: `inIdx += 2`, `322`: `j porsOctStore`
          have st320 : Steps signImage s320 1 1 (s320.setPC (pcAt 321)) :=
            (step_bne_not_taken hf320 (by
              simp only [s320, s319, getReg_setPC, getReg_setReg_eq (by decide : t5 ≠ .x0),
                getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t4), getReg_setReg_eq (by decide : t4 ≠ .x0), hpair])).of_state_eq rfl
          set s321 := s320.setPC (pcAt 321)
          have hf321 : fetch signImage s321 = some (.base (.ADDI s4 s4 2#12)) := fetch_sign (i := 321) rfl rfl
          have st321 : Steps signImage s321 1 1 ((s321.setReg s4 (BitVec.ofNat 64 (inIdx + 2))).setPC (pcAt 322)) :=
            (step_addi hf321).of_state_eq
              (by simp only [s321, getReg_setPC, h320_keep s4 (by decide) (by decide) (by decide),
                    show sH.getReg s4 = s.getReg s4 from rfl, hs4, show signExtend12 2#12 = 2#64 by decide, ← BitVec.ofNat_add]; rfl)
          set s322 := (s321.setReg s4 (BitVec.ofNat 64 (inIdx + 2))).setPC (pcAt 322)
          have hf322 : fetch signImage s322 = some (.base (.JAL zero (rel21 120 130))) := fetch_sign (i := 322) rfl rfl
          have st322 : Steps signImage s322 1 1 (s322.setPC (pcAt IDX_porsOctStore)) :=
            (step_jal hf322).of_state_eq
              (by simp only [s322, setReg_zero, pc_setPC',
                    show pcAt 322 + signExtend21 (rel21 120 130) = pcAt IDX_porsOctStore by decide])
          have hcond : (x % 2 == 0 && y == x + 1) = true := by simp [heven, hpair]
          have ho1 : (octStep (x :: y :: rest)).1 = x / 2 :: (octStep rest).1 := by simp [octStep, hcond]
          have ho2 : (octStep (x :: y :: rest)).2 = [] ++ (octStep rest).2 := by simp [octStep, hcond]
          have h322_mem : ∀ a, (s322.setPC (pcAt IDX_porsOctStore)).getMem a = s.getMem a := fun _ => by
            simp [s322, s321, s320, s319, s318, s317, s316, getMem_setPC, getMem_setReg, hH_mem]
          obtain ⟨cSt, sFin, hcSt, hstSt, hrest⟩ :=
            hstore (s322.setPC (pcAt IDX_porsOctStore)) rest (inIdx + 2) authIdx []
              (by simp at hlen; omega) (by omega) (by simp at hsum; omega)
              (by rw [ho2, List.nil_append] at hauth_le; exact hauth_le) (le_refl _) (by simp)
              ho1 ho2 rfl
              (by simp [s322, s321, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s4 ≠ gp), h320_keep gp (by decide) (by decide) (by decide)]; rfl)
              (by simp [s322, s321, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s4 ≠ s11), h320_keep s11 (by decide) (by decide) (by decide)]; rfl)
              (by simp [s322, s321, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s4 ≠ s2), h320_keep s2 (by decide) (by decide) (by decide)]; exact hs2)
              (by simp [s322, s321, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s4 ≠ s3), h320_keep s3 (by decide) (by decide) (by decide)]; exact hs3)
              (by simp [s322, getReg_setPC, getReg_setReg_eq (by decide : s4 ≠ .x0)])
              (by simp [s322, s321, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s4 ≠ s5), h320_keep s5 (by decide) (by decide) (by decide)]; exact hs5)
              (by simp [s322, s321, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s4 ≠ s6), h320_keep s6 (by decide) (by decide) (by decide)]; exact hH_s6)
              (by simp [s322, s321, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s4 ≠ s7), h320_keep s7 (by decide) (by decide) (by decide)]; exact hs7)
              (by simp [s322, s321, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : s4 ≠ s8), h320_keep s8 (by decide) (by decide) (by decide)]; exact hs8)
              (fun r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra => by
                simp only [s322, s321, getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr4), h320_keep r ht3 ht4 ht5]
                cases r <;> first | exact absurd rfl hr6 | exact absurd rfl ht0 | exact absurd rfl ht2 | exact hgp.symm | exact hs11.symm | rfl)
              (fun j hj => (h322_mem _).trans (hdone j hj))
              (fun j hj => (h322_mem _).trans (by
                have h := hrem (j + 2) (by simp; omega)
                simpa [Nat.add_assoc, Nat.add_comm 2 j] using h))
              (fun idx hidx => ⟨(h322_mem _).trans (hbuf idx hidx).1, (h322_mem _).trans (hbuf idx hidx).2⟩)
              (fun x' hx' => hrem_lt x' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
              (fun _ hj => by simp at hj)
              (fun a _ => getByte_eq_of_getMem_eq (h322_mem _))
              (fun wa _ _ => h322_mem wa)
          exact ⟨blkPorsOctHead.res.steps + 8 + cSt, sFin, by rw [ho1, List.length_cons]; simp [blkPorsOctHead.res]; omega,
            Steps.of_eq (Steps.trans hblkH (Steps.trans st315 (Steps.trans st316 (Steps.trans st317
              (Steps.trans st318 (Steps.trans st319 (Steps.trans st320 (Steps.trans st321 (Steps.trans st322 hstSt)))))))))
              (by simp [blkPorsOctHead.res]; omega) (by simp [blkPorsOctHead.res]; omega), hrest⟩
        · -- Even non-pair -> `IDX_porsOctEmit`
          have st320 : Steps signImage s320 1 1 (s320.setPC (pcAt IDX_porsOctEmit)) :=
            (step_bne_taken hf320 (by
              simp only [s320, s319, getReg_setPC, getReg_setReg_eq (by decide : t5 ≠ .x0),
                getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t4), getReg_setReg_eq (by decide : t4 ≠ .x0)]
              exact ofNat64_ne_of_ne' (by omega) (by omega) hpair)).of_state_eq
              (by rw [show s320.pc = pcAt 320 from rfl, show pcAt 320 + signExtend13 (rel13 118 121) = pcAt IDX_porsOctEmit by decide])
          have hcond : (x % 2 == 0 && y == x + 1) = false := by simp [heven, beq_false_of_ne hpair]
          have ho1 : (octStep (x :: y :: rest)).1 = x / 2 :: (octStep (y :: rest)).1 := by
            simp only [octStep, hcond, Bool.false_eq_true, ↓reduceIte]
          have ho2 : (octStep (x :: y :: rest)).2 = (x ^^^ 1) :: (octStep (y :: rest)).2 := by
            rw [octStep, hcond, if_neg Bool.false_ne_true, xor1_eq_ite]
          obtain ⟨cE, sFin, hcE, hstE, hrest⟩ :=
            hemit (s320.setPC (pcAt IDX_porsOctEmit)) ho1 ho2 rfl
              (by simp [getReg_setPC, h320_keep gp (by decide) (by decide) (by decide)]; rfl)
              (by simp [getReg_setPC, h320_keep s11 (by decide) (by decide) (by decide)]; rfl)
              (by simp [getReg_setPC, h320_keep s2 (by decide) (by decide) (by decide)]; exact hs2)
              (by simp [getReg_setPC, h320_keep s3 (by decide) (by decide) (by decide)]; exact hs3)
              (by simp [getReg_setPC, h320_keep s4 (by decide) (by decide) (by decide)]; exact hs4)
              (by simp [getReg_setPC, h320_keep s5 (by decide) (by decide) (by decide)]; exact hs5)
              (by simp [getReg_setPC, h320_keep s6 (by decide) (by decide) (by decide)]; exact hH_s6)
              (by simp [getReg_setPC, h320_keep s7 (by decide) (by decide) (by decide)]; exact hs7)
              (by simp [getReg_setPC, h320_keep s8 (by decide) (by decide) (by decide)]; exact hs8)
              (fun r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra => by
                simp only [getReg_setPC, h320_keep r ht3 ht4 ht5]
                cases r <;> first | exact absurd rfl hr6 | exact absurd rfl ht0 | exact absurd rfl ht2 | exact hgp.symm | exact hs11.symm | rfl)
              (fun _ => by simp [s320, s319, s318, s317, s316, getMem_setPC, getMem_setReg, hH_mem])
          exact ⟨blkPorsOctHead.res.steps + 6 + cE, sFin, by rw [ho1, List.length_cons]; simp [blkPorsOctHead.res]; omega,
            Steps.of_eq (Steps.trans hblkH (Steps.trans st315 (Steps.trans st316 (Steps.trans st317
              (Steps.trans st318 (Steps.trans st319 (Steps.trans st320 hstE)))))))
              (by simp [blkPorsOctHead.res]; omega) (by simp [blkPorsOctHead.res]; omega), hrest⟩
    · -- Odd `x` -> `315` taken -> `IDX_porsOctEmit`
      have hodd : x % 2 = 1 := by omega
      have st315 : Steps signImage sH 1 1 (sH.setPC (pcAt IDX_porsOctEmit)) :=
        (step_bne_taken hf315 (by rw [hH_t2, hodd, getReg_zero]; decide)).of_state_eq
          (by rw [show sH.pc = pcAt 315 from rfl, show pcAt 315 + signExtend13 (rel13 113 121) = pcAt IDX_porsOctEmit by decide])
      have ho1 : (octStep (x :: remTail)).1 = x / 2 :: (octStep remTail).1 := by
        cases remTail <;> simp [octStep, hodd]
      have ho2 : (octStep (x :: remTail)).2 = (x ^^^ 1) :: (octStep remTail).2 := by
        cases remTail <;> simp [octStep, xor1_eq_ite, hodd]
      obtain ⟨cE, sFin, hcE, hstE, hrest⟩ :=
        hemit (sH.setPC (pcAt IDX_porsOctEmit)) ho1 ho2 rfl
          ((getReg_setPC ..).trans rfl) ((getReg_setPC ..).trans rfl)
          ((getReg_setPC ..).trans hs2) ((getReg_setPC ..).trans hs3)
          ((getReg_setPC ..).trans hs4) ((getReg_setPC ..).trans hs5)
          ((getReg_setPC ..).trans hH_s6) ((getReg_setPC ..).trans hs7) ((getReg_setPC ..).trans hs8)
          (fun r hr3 hr4 hr5 hr6 hr8 ha0 ha1 ha2 ht0 ht2 ht3 ht4 ht5 hra => by
            rw [getReg_setPC]
            cases r <;> first | exact absurd rfl hr6 | exact absurd rfl ht0 | exact absurd rfl ht2 | exact hgp.symm | exact hs11.symm | rfl)
          (fun _ => (getMem_setPC ..).trans (hH_mem _))
      exact ⟨blkPorsOctHead.res.steps + 1 + cE, sFin, by rw [ho1, List.length_cons]; simp [blkPorsOctHead.res]; omega,
        Steps.of_eq (Steps.trans hblkH (Steps.trans st315 hstE))
          (by simp [blkPorsOctHead.res]; omega) (by simp [blkPorsOctHead.res]; omega), hrest⟩

/-! ### 4. Phase 2b (`exec_porsFoldPairs`, `idx 346..370`) & Phase 2 (`exec_porsFoldLevels`, `idx 309..374`) -/

def S_PORS_FOLD_ITER : Nat := 1 + blkPorsFoldPreHash.res.steps + 1 + blkPorsFoldPostHash.res.steps
def C_PORS_FOLD_ITER : Nat := 1 + blkPorsFoldPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkPorsFoldPostHash.res.cycles
def S_PORS_FOLD_PAIRS_MAX (w : Nat) : Nat := w * S_PORS_FOLD_ITER + 1
def C_PORS_FOLD_PAIRS_MAX (w : Nat) : Nat := w * C_PORS_FOLD_ITER + 1

theorem exec_porsFoldPairs {α : Type} (pos : BitVec 44) (height width : Nat)
    (hh_pos : 1 ≤ height) (hh_le : height ≤ 17) (hw_le : width ≤ 65536) (nodes : Nat → Bytes 16) :
    ∀ (rem j : Nat) (out : Nat → Bytes 16) (s : MachineState) (fuel : Nat)
      (kFn : Execution → α) (cont : (Nat → Bytes 16) → OracleComp HashSpec α),
      j + rem = width →
      s.pc = pcAt IDX_porsFoldPair →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s0 = BitVec.ofNat 64 height →
      s.getReg s1 = BitVec.ofNat 64 width →
      s.getReg s4 = BitVec.ofNat 64 j →
      s.getReg s5 = BitVec.ofNat 64 (PORS_BUF_BASE + 32 * j) →
      s.getReg s6 = BitVec.ofNat 64 (PORS_BUF_BASE + 16 * j) →
      s.getMem 0x2000#64 = hdrW0 TAG_PORS_NODE 0 (pos48 pos) →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      PorsBufInPlace j width out nodes s →
      (∀ (nextNodes : Nat → Bytes 16) (s' : MachineState) (fuel' cyc : Nat),
        fuel ≤ fuel' →
        cyc ≤ C_PORS_FOLD_PAIRS_MAX rem →
        s'.pc = pcAt IDX_porsFoldNext →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        (∀ r, r ≠ s4 → r ≠ s5 → r ≠ s6 → r ≠ t0 → r ≠ a0 → r ≠ a1 → r ≠ a2 → s'.getReg r = s.getReg r) →
        PorsBufAt width nextNodes s' →
        (∀ a : Word, (a.toNat < 0x2000 ∨ (0x2200 ≤ a.toNat ∧ a.toNat < PORS_BUF_BASE) ∨
            PORS_BUF_BASE + 16 * width ≤ a.toNat) → s'.getMem a = s.getMem a) →
        (fun exec => kFn (exec.charge cyc rem)) <$> Riscv.execute signImage fuel' s' = cont nextNodes) →
      kFn <$> Riscv.execute signImage (fuel + S_PORS_FOLD_PAIRS_MAX rem) s =
        (porsFoldPairs pos height nodes rem j out >>= cont) := by
  intro rem
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hPB : PORS_BUF_BASE = 0x200000 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction rem with
  | zero =>
    intro j out s fuel kFn cont hsum hpc hgp hs11 hs0 hs1 hs4 hs5 hs6 hw0 hz48 hz56 hbuf hcont
    have hj_eq : j = width := by omega
    subst hj_eq
    have hf346 : fetch signImage s = some (.base (.BEQ s4 s1 (rel13 144 169))) :=
      fetch_sign (i := IDX_porsFoldPair) hpc rfl
    have st346 : Steps signImage s 1 1 (s.setPC (pcAt IDX_porsFoldNext)) :=
      (step_beq_taken hf346 (by rw [hs4, hs1])).of_state_eq
        (by rw [hpc, show pcAt IDX_porsFoldPair + signExtend13 (rel13 144 169) = pcAt IDX_porsFoldNext by decide])
    have hfuel0 : fuel + S_PORS_FOLD_PAIRS_MAX 0 = fuel + 1 := by simp [S_PORS_FOLD_PAIRS_MAX]
    rw [hfuel0, map_execute_steps st346]
    simp only [porsFoldPairs, pure_bind]
    exact hcont out (s.setPC (pcAt IDX_porsFoldNext)) fuel 1 (le_refl _)
      (by simp [C_PORS_FOLD_PAIRS_MAX]) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)
      (fun _ _ _ _ _ _ _ _ => getReg_setPC ..)
      (fun idx hidx => ⟨(getMem_setPC ..).trans (hbuf.1 idx hidx).1, (getMem_setPC ..).trans (hbuf.1 idx hidx).2⟩)
      (fun _ _ => getMem_setPC ..)
  | succ rem ih =>
    intro j out s fuel kFn cont hsum hpc hgp hs11 hs0 hs1 hs4 hs5 hs6 hw0 hz48 hz56 hbuf hcont
    have hj_lt : j < width := by omega
    have hf346 : fetch signImage s = some (.base (.BEQ s4 s1 (rel13 144 169))) :=
      fetch_sign (i := IDX_porsFoldPair) hpc rfl
    have st346 : Steps signImage s 1 1 (s.setPC (pcAt 347)) :=
      (step_beq_not_taken hf346 (by rw [hs4, hs1]; exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).of_state_eq
        (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 347)
    have hPre_obl : ∀ o ∈ blkPorsFoldPreHash.res.st.obl, o.holds st1 := by
      intro o ho
      simp only [blkPorsFoldPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, st1, getReg_setPC, hs5, hgp, hS, hPB, ← BitVec.ofNat_add]
        first
          | exact accessValid8_ofNat (by omega) (by omega)
          | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega)
    have hblkPre := (pathRun_sound cfgNA signImage (pcAt 362) st1 25 (pcAt 347) stGpS11
      blkPorsFoldPreHash.res blkPorsFoldPreHash hPre_obl).1
    rw [stGpS11_toState_eq st1 (pcAt 347) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblkPre
    set st2 := blkPorsFoldPreHash.res.toState st1
    have h2_frame : ∀ a : Word, (a.toNat < 0x2008 ∨ 0x2030 ≤ a.toNat) → st2.getMem a = s.getMem a := fun a ha => by
      rw [Result.toState_getMem_frame blkPorsFoldPreHash.res st1 a (by
        simp only [blkPorsFoldPreHash.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl) <;>
          (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide)), getMem_setPC]
    have h2_in : hashInput st2 = qPorsNode (pos48 pos) (addr16 height) (addr16 j) (nodes (2 * j)) (nodes (2 * j + 1)) := by
      rw [hashInput_eq_words st2 0 rfl (by decide) (by rw [show st2.getReg .x10 = 0x2000#64 from rfl]; decide)]
      let ws : List Word :=
        [ hdrW0 TAG_PORS_NODE 0 (pos48 pos), hdrW1 (addr16 height) (addr16 j) 0 0,
          lo64 (nodes (2 * j)), hi64 (nodes (2 * j)), lo64 (nodes (2 * j + 1)), hi64 (nodes (2 * j + 1)),
          0#64, 0#64 ]
      have hrw : st2.readWords (st2.getReg .x10) (8 * (0 + 1)) = ws := by
        have ha10 : st2.getReg .x10 = 0x2000#64 := rfl
        rw [ha10]; change st2.readWords 0x2000#64 ws.length = ws
        refine readWords_eq_of_getElem st2 ws 0x2000#64 ?_
        intro i hi; change i < 8 at hi; interval_cases i
        · exact (h2_frame _ (by decide)).trans hw0
        · change ((st1.getReg s4 <<< 16) ||| st1.getReg s0) = _
          rw [getReg_setPC, getReg_setPC, hs4, hs0]; exact hdrW1_porsNode_eq height j (by omega) (by omega)
        · dsimp only [ws]; change st1.getMem (st1.getReg s5) = _
          rw [getReg_setPC, hs5, getMem_setPC]
          simpa [show 16 * (2 * j) = 32 * j by omega] using (hbuf.2 (2 * j) (le_refl _) (by omega)).1
        · dsimp only [ws]; change st1.getMem (st1.getReg s5 + 8#64) = _
          rw [getReg_setPC, hs5, ← BitVec.ofNat_add, getMem_setPC]
          simpa [show PORS_BUF_BASE + 16 * (2 * j) + 8 = PORS_BUF_BASE + 32 * j + 8 by omega] using (hbuf.2 (2 * j) (le_refl _) (by omega)).2
        · dsimp only [ws]; change st1.getMem (st1.getReg s5 + 16#64) = _
          rw [getReg_setPC, hs5, ← BitVec.ofNat_add, getMem_setPC]
          simpa [show PORS_BUF_BASE + 16 * (2 * j + 1) = PORS_BUF_BASE + 32 * j + 16 by omega] using
            (hbuf.2 (2 * j + 1) (by omega) (by omega)).1
        · dsimp only [ws]; change st1.getMem (st1.getReg s5 + 24#64) = _
          rw [getReg_setPC, hs5, ← BitVec.ofNat_add, getMem_setPC]
          simpa [show PORS_BUF_BASE + 16 * (2 * j + 1) + 8 = PORS_BUF_BASE + 32 * j + 24 by omega] using
            (hbuf.2 (2 * j + 1) (by omega) (by omega)).2
        · exact (h2_frame _ (by decide)).trans hz48
        · exact (h2_frame _ (by decide)).trans hz56
      rw [hrw]; exact queryOfWords_qPorsNode (pos48 pos) (addr16 height) (addr16 j) (nodes (2 * j)) (nodes (2 * j + 1))
    have hf362 : fetch signImage st2 = some (.base .ECALL) := fetch_sign (i := 362) rfl rfl
    have h2_hv : hashArgumentsValid st2 = true :=
      hashArgsValid_of_regs (src := 0x2000#64) (len := 64#64) (dst := 0x2180#64) rfl rfl rfl (by decide)
    have hfuel1 : fuel + S_PORS_FOLD_PAIRS_MAX (rem + 1) =
        (((fuel + S_PORS_FOLD_PAIRS_MAX rem + blkPorsFoldPostHash.res.steps) + 1) +
          blkPorsFoldPreHash.res.steps) + 1 := by
      simp only [S_PORS_FOLD_PAIRS_MAX, S_PORS_FOLD_ITER]; ring
    rw [hfuel1, map_execute_steps st346, map_execute_steps hblkPre,
      map_execute_hash _ hf362 rfl h2_hv, h2_in]
    conv_rhs => rw [porsFoldPairs]
    simp only [hashPorsNode, bind_assoc, bind_map_left]
    refine bind_congr fun ans => ?_
    set parent := trunc128 ans
    set st3 := writeHash st2 ans
    have h3_pc : st3.pc = pcAt 363 := by rw [SignFors.pc_writeHash]; change pcAt 362 + 4#64 = pcAt 363; decide
    have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (SignFors.getReg_writeHash st2 ans gp).trans rfl
    have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (SignFors.getReg_writeHash st2 ans s11).trans rfl
    have h3_s6 : st3.getReg s6 = BitVec.ofNat 64 (PORS_BUF_BASE + 16 * j) :=
      (SignFors.getReg_writeHash st2 ans s6).trans ((show st2.getReg s6 = st1.getReg s6 from rfl).trans ((getReg_setPC ..).trans hs6))
    have h3_out := SignFors.getMem_writeHash_2180 st2 ans rfl
    have hPost_obl : ∀ o ∈ blkPorsFoldPostHash.res.st.obl, o.holds st3 := by
      intro o ho
      simp only [blkPorsFoldPostHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, h3_s6, h3_gp, hS, hPB, ← BitVec.ofNat_add]
        first
          | exact accessValid8_ofNat (by omega) (by omega)
          | exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega)
    have hblkPost := (pathRun_sound cfgNA signImage (pcAt IDX_porsFoldPair) st3 15 (pcAt 363) stGpS11
      blkPorsFoldPostHash.res blkPorsFoldPostHash hPost_obl).1
    rw [stGpS11_toState_eq st3 (pcAt 363) h3_pc h3_gp h3_s11] at hblkPost
    set st4 := blkPorsFoldPostHash.res.toState st3
    have h4_frame : ∀ a : Word, (a.toNat < PORS_BUF_BASE + 16 * j ∨ PORS_BUF_BASE + 16 * j + 16 ≤ a.toNat) →
        st4.getMem a = st3.getMem a := fun a ha =>
      Result.toState_getMem_frame blkPorsFoldPostHash.res st3 a (by
        simp only [blkPorsFoldPostHash.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl) <;>
        · simp only [Addr.eval, E.eval, BinOp.eval, h3_s6, hPB, ← BitVec.ofNat_add]
          intro heq; rw [heq, toNat_ofNat64_lt (by omega)] at ha; omega)
    have h4_nonbuf : ∀ a : Word,
        (a.toNat < 0x2008 ∨ (0x2030 ≤ a.toNat ∧ a.toNat < 0x2180) ∨
         (0x21A0 ≤ a.toNat ∧ a.toNat < PORS_BUF_BASE + 16 * j) ∨ PORS_BUF_BASE + 16 * j + 16 ≤ a.toNat) →
        st4.getMem a = s.getMem a := fun a ha => by
      rw [h4_frame a (by rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> [exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inl h; exact Or.inr h]),
        SignFors.getMem_writeHash_2180_frame st2 ans a rfl
          (by rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩ | h <;> [exact Or.inl (by omega); exact Or.inl h; exact Or.inr h; exact Or.inr (by omega)]),
        h2_frame a (by rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ | h <;> [exact Or.inl h; exact Or.inr h; exact Or.inr (by omega); exact Or.inr (by omega)])]
    have h4_buf : PorsBufInPlace (j + 1) width (fun idx => if idx == j then parent else out idx) nodes st4 := by
      constructor
      · intro idx hidx
        by_cases hjeq : idx = j
        · subst hjeq; simp only [beq_self_eq_true, ↓reduceIte]
          constructor
          · simp only [st4, blkPorsFoldPostHash.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              h3_s6, h3_gp, hS, hPB, ← BitVec.ofNat_add]
            rw [if_neg (ofNat64_ne_of_ne' (by omega) (by omega) (by omega)),
              if_pos (congrArg (BitVec.ofNat 64) (by omega)), h3_out.1]
            exact (lo64_trunc128 ans).symm
          · simp only [st4, blkPorsFoldPostHash.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
              h3_s6, h3_gp, hS, hPB, ← BitVec.ofNat_add, ↓reduceIte]
            rw [h3_out.2.1]; exact (hi64_trunc128 ans).symm
        · simp only [beq_false_of_ne hjeq, Bool.false_eq_true, ↓reduceIte]
          have hltj : idx < j := by omega
          constructor
          · rw [h4_nonbuf _ (Or.inr (Or.inr (Or.inl ⟨by rw [toNat_ofNat64_lt (by omega)]; omega,
              by rw [toNat_ofNat64_lt (by omega)]; omega⟩)))]
            exact (hbuf.1 idx hltj).1
          · rw [h4_nonbuf _ (Or.inr (Or.inr (Or.inl ⟨by rw [toNat_ofNat64_lt (by omega)]; omega,
              by rw [toNat_ofNat64_lt (by omega)]; omega⟩)))]
            exact (hbuf.1 idx hltj).2
      · intro idx hlo hhi
        constructor
        · rw [h4_nonbuf _ (Or.inr (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))))]
          exact (hbuf.2 idx (by omega) hhi).1
        · rw [h4_nonbuf _ (Or.inr (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega))))]
          exact (hbuf.2 idx (by omega) hhi).2
    rw [map_execute_steps hblkPost]
    have hch : (fun exec : Execution =>
        kFn ((((exec.charge blkPorsFoldPostHash.res.cycles 0).charge
          (ORACLE_QUERY_RISCV_CYCLES * (qPorsNode (pos48 pos) (addr16 height) (addr16 j) (nodes (2 * j)) (nodes (2 * j + 1))).blocks)
          (qPorsNode (pos48 pos) (addr16 height) (addr16 j) (nodes (2 * j)) (nodes (2 * j + 1))).blocks).charge
          blkPorsFoldPreHash.res.cycles 0).charge 1 0)) =
        (fun exec => kFn (exec.charge C_PORS_FOLD_ITER 1)) := by
      funext exec; congr 1
      simp only [charge_charge, blocks_qPorsNode, Nat.mul_one, C_PORS_FOLD_ITER]
      exact charge_eq' (by omega) (by omega)
    rw [hch]
    have h4_reg_keep : ∀ r, r ≠ s4 → r ≠ s5 → r ≠ s6 → r ≠ t0 → r ≠ a0 → r ≠ a1 → r ≠ a2 →
        st4.getReg r = s.getReg r := fun r h4 h5 h6 ht0 ha0 ha1 ha2 => by
      have h1 : st4.getReg r = st3.getReg r := by
        cases r <;> first | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6 | exact absurd rfl ht0 | exact h3_gp.symm | exact h3_s11.symm | rfl
      rw [h1, SignFors.getReg_writeHash]
      have h2 : st2.getReg r = st1.getReg r := by
        cases r <;> first | exact absurd rfl ht0 | exact absurd rfl ha0 | exact absurd rfl ha1 | exact absurd rfl ha2 | exact ((getReg_setPC ..).trans hgp).symm | exact ((getReg_setPC ..).trans hs11).symm | rfl
      rw [h2, getReg_setPC]
    refine ih (j + 1) (fun idx => if idx == j then parent else out idx) st4 fuel
      (fun exec => kFn (exec.charge C_PORS_FOLD_ITER 1)) cont (by omega) rfl rfl rfl
      ((h4_reg_keep s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs0)
      ((h4_reg_keep s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1)
      (by simp only [st4, blkPorsFoldPostHash.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
            st3, SignFors.getReg_writeHash, show st2.getReg s4 = st1.getReg s4 from rfl, st1, getReg_setPC, hs4, ← BitVec.ofNat_add])
      (by simp only [st4, blkPorsFoldPostHash.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
            st3, SignFors.getReg_writeHash, show st2.getReg s5 = st1.getReg s5 from rfl, st1, getReg_setPC, hs5, ← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega))
      (by simp only [st4, blkPorsFoldPostHash.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
            h3_s6, ← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega))
      ((h4_nonbuf _ (Or.inl (by decide))).trans hw0)
      ((h4_nonbuf _ (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans hz48)
      ((h4_nonbuf _ (Or.inr (Or.inl ⟨by decide, by decide⟩))).trans hz56)
      h4_buf ?_
    intro nextNodes s' fuel' cyc' hf' hcyc' hpc' hgp' hs11' hreg' hbuf' hfr'
    have hch2 : (fun exec : Execution => kFn ((exec.charge cyc' rem).charge C_PORS_FOLD_ITER 1)) =
        (fun exec : Execution => kFn (exec.charge (C_PORS_FOLD_ITER + cyc') (rem + 1))) := by
      funext exec; congr 1; simp only [charge_charge]; exact charge_eq' (by omega) (by omega)
    rw [hch2]
    exact hcont nextNodes s' fuel' (C_PORS_FOLD_ITER + cyc') hf'
      (by simp only [C_PORS_FOLD_PAIRS_MAX, Nat.add_mul, Nat.one_mul] at hcyc' ⊢; omega)
      hpc' hgp' hs11'
      (fun r h4 h5 h6 ht0 ha0 ha1 ha2 => (hreg' r h4 h5 h6 ht0 ha0 ha1 ha2).trans (h4_reg_keep r h4 h5 h6 ht0 ha0 ha1 ha2))
      hbuf'
      (fun a ha => (hfr' a ha).trans (h4_nonbuf a (by
        rcases ha with h | ⟨h1, h2⟩ | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (by omega))))))

def S_PORS_LEVEL_OVERHEAD : Nat :=
  blkPorsLevelEnter.res.steps + 1350 + blkPorsFoldPrep.res.steps + blkPorsFoldNext.res.steps + 1
def C_PORS_LEVEL_OVERHEAD : Nat :=
  blkPorsLevelEnter.res.cycles + 1350 + blkPorsFoldPrep.res.cycles + blkPorsFoldNext.res.cycles + 1
def S_PORS_FOLD_MAX : Nat → Nat
  | 0 => 0
  | rem + 1 => S_PORS_LEVEL_OVERHEAD + S_PORS_FOLD_PAIRS_MAX (2 ^ rem) + S_PORS_FOLD_MAX rem
def C_PORS_FOLD_MAX : Nat → Nat
  | 0 => 0
  | rem + 1 => C_PORS_LEVEL_OVERHEAD + C_PORS_FOLD_PAIRS_MAX (2 ^ rem) + C_PORS_FOLD_MAX rem

theorem exec_porsFoldLevels {α : Type} (pos : BitVec 44) (spVal : Nat) :
    ∀ (rem lvl : Nat) (nodes : Nat → Bytes 16) (cur : List Nat) (authAcc : List (Bytes 16))
      (s : MachineState) (fuel : Nat) (kFn : Execution → α)
      (cont : (Bytes 16 × List (Bytes 16)) → OracleComp HashSpec α),
      rem + lvl = 17 → rem > 0 →
      cur ≠ [] → cur.length ≤ 9 →
      (∀ x ∈ cur, x < 2 ^ rem) →
      authAcc.length + octAuthCount rem cur ≤ PORS_MAX_AUTH →
      s.pc = pcAt IDX_porsFoldLevel →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg sp = BitVec.ofNat 64 (spVal - 16) →
      s.getReg s0 = BitVec.ofNat 64 (lvl + 1) →
      s.getReg s1 = BitVec.ofNat 64 (2 ^ (rem - 1)) →
      s.getReg s2 = BitVec.ofNat 64 cur.length →
      s.getReg s3 = BitVec.ofNat 64 (PORS_MAX_AUTH - authAcc.length) →
      s.getReg s7 = BitVec.ofNat 64 PORS_BUF_BASE →
      s.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * authAcc.length) →
      s.getReg s10 = posW0Base pos →
      PorsIdxsSliceAt 0 cur s →
      PorsBufAt (2 ^ rem) nodes s →
      PorsAuthListLoaded authAcc s →
      (∀ (res : Bytes 16 × List (Bytes 16)) (s' : MachineState) (fuel' cyc : Nat),
        fuel ≤ fuel' →
        cyc ≤ C_PORS_FOLD_MAX rem →
        res.2.length = authAcc.length + octAuthCount rem cur →
        s'.pc = pcAt 375 →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        s'.getReg sp = BitVec.ofNat 64 (spVal - 16) →
        s'.getReg s3 = BitVec.ofNat 64 (PORS_MAX_AUTH - res.2.length) →
        s'.getReg s7 = BitVec.ofNat 64 PORS_BUF_BASE →
        s'.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * res.2.length) →
        s'.getMem (BitVec.ofNat 64 PORS_BUF_BASE) = lo64 res.1 →
        s'.getMem (BitVec.ofNat 64 (PORS_BUF_BASE + 8)) = hi64 res.1 →
        PorsAuthListLoaded res.2 s' →
        (∀ a : Word, (a.toNat < 0x124 + 16 * authAcc.length ∨
            (0x3000 ≤ a.toNat ∧ a.toNat < PORS_BUF_BASE) ∨
            PORS_BUF_BASE + 0x200000 ≤ a.toNat) → s'.getByte a = s.getByte a) →
        (∀ wa : Word, wa.toNat % 8 = 0 →
            (wa.toNat + 8 ≤ 0x124 + 16 * authAcc.length ∨
            (0x3000 ≤ wa.toNat ∧ wa.toNat < PORS_BUF_BASE) ∨
            PORS_BUF_BASE + 0x200000 ≤ wa.toNat) → s'.getMem wa = s.getMem wa) →
        (fun exec => kFn (exec.charge cyc (2 ^ rem - 1))) <$> Riscv.execute signImage fuel' s' = cont res) →
      kFn <$> Riscv.execute signImage (fuel + S_PORS_FOLD_MAX rem) s =
        (porsFoldLevels pos rem lvl (2 ^ (rem - 1)) nodes cur authAcc >>= cont) := by
  intro rem
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hPB : PORS_BUF_BASE = 0x200000 := rfl
  have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
  have hMA : PORS_MAX_AUTH = 94 := rfl
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ hpos; omega
  | succ rem' ih =>
    intro lvl nodes cur authAcc s fuel kFn cont hsum _ hcur_ne hcur_le hcur_lt hauth_le
      hpc hgp hs11 hsp hs0 hs1 hs2 hs3 hs7 hs8 hs10 hcur hbuf hauth hcont
    have hw_le : 2 ^ rem' ≤ 65536 := by
      have : 2 ^ rem' ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2w : 2 * 2 ^ rem' = 2 ^ (rem' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hoct_succ : octAuthCount (rem' + 1) cur = (octStep cur).2.length + octAuthCount rem' (octStep cur).1 :=
      octAuthCount_succ rem' cur
    have hnext_le : (octStep cur).1.length ≤ cur.length := octStep_len_le cur
    have hnext_ne : (octStep cur).1 ≠ [] := octStep_nonempty hcur_ne
    have hnext_lt : ∀ x ∈ (octStep cur).1, x < 2 ^ rem' := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := octStep_fst_mem_div hx
      have h1 := hcur_lt y hy
      rw [← h2w] at h1; omega
    -- 1. blkPorsLevelEnter (`309..311`)
    have hblkE := (pathRun_sound cfgNA signImage (pcAt IDX_porsOctLoop) s 10 (pcAt IDX_porsFoldLevel) stGpS11
      blkPorsLevelEnter.res blkPorsLevelEnter (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq s (pcAt IDX_porsFoldLevel) hpc hgp hs11] at hblkE
    set st1 := blkPorsLevelEnter.res.toState s
    -- 2. exec_porsOctLoop (`311..337` -> `338`)
    obtain ⟨cOct, st2, hcOct, hstOct, h2_pc, h2_gp, h2_s11, h2_s3, h2_s5, h2_s8, h2_reg, h2_idxs, h2_sibs, h2_byte, h2_mem⟩ :=
      exec_porsOctLoop hw_le cur.length cur [] 0 0 cur.length authAcc.length st1
        (le_refl _) hcur_ne (le_refl _) (by omega) hcur_le rfl
        (fun x hx => by rw [h2w]; exact hcur_lt x hx) (by rw [hoct_succ] at hauth_le; omega)
        rfl rfl rfl hs2 hs3 rfl rfl hs7 hs8
        (fun _ hj => by simp at hj) hcur (by rw [h2w]; exact hbuf)
    have h2_oct_le : cOct ≤ 1350 := by omega
    have h2_authAcc' : PorsAuthListLoaded (authAcc ++ (octStep cur).2.map nodes) st2 := by
      intro j hj k hk
      simp only [List.length_append, List.length_map] at hj
      by_cases hja : j < authAcc.length
      · rw [List.getElem_append_left hja]
        have hlt : (BitVec.ofNat 64 (0x124 + 16 * j + k)).toNat < 0x124 + 16 * authAcc.length := by
          rw [toNat_ofNat64_lt (by omega)]; omega
        rw [h2_byte _ (Or.inl hlt)]
        exact hauth j hja k hk
      · have hj2 : j - authAcc.length < (octStep cur).2.length := by omega
        rw [List.getElem_append_right (by omega), List.getElem_map]
        simpa [show authAcc.length + (j - authAcc.length) = j by omega] using h2_sibs (j - authAcc.length) hj2 k hk
    -- 3. blkPorsFoldPrep (`338..346`)
    have hblkP := (pathRun_sound cfgNA signImage (pcAt IDX_porsFoldPair) st2 15 (pcAt 338) stGpS11
      blkPorsFoldPrep.res blkPorsFoldPrep (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st2 (pcAt 338) h2_pc h2_gp h2_s11] at hblkP
    set st3 := blkPorsFoldPrep.res.toState st2
    have h3_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ (0x2008 ≤ a.toNat ∧ a.toNat < 0x2030) ∨ 0x2040 ≤ a.toNat) →
        st3.getMem a = st2.getMem a := fun a ha =>
      Result.toState_getMem_frame blkPorsFoldPrep.res st2 a (by
        simp only [blkPorsFoldPrep.res, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl) <;>
          (simp only [Addr.eval]; intro heq; subst heq; revert ha; decide))
    have h3_w0 : st3.getMem 0x2000#64 = hdrW0 TAG_PORS_NODE 0 (pos48 pos) := by
      change (st2.getReg s10 ||| 10#64) = _
      rw [h2_reg s10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact (show st1.getReg s10 = posW0Base pos from hs10) ▸ posW0Base_or_tag pos TAG_PORS_NODE
    have h3_s0 : st3.getReg s0 = BitVec.ofNat 64 (lvl + 1) :=
      (h2_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs0
    have h3_s1 : st3.getReg s1 = BitVec.ofNat 64 (2 ^ rem') :=
      (h2_reg s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by change s.getReg s1 = _; simpa using hs1)
    have h3_s7 : st3.getReg s7 = BitVec.ofNat 64 PORS_BUF_BASE :=
      (h2_reg s7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs7
    have h3_s5 : st3.getReg s5 = BitVec.ofNat 64 (PORS_BUF_BASE + 32 * 0) := by
      change st2.getReg s7 = _; rw [Nat.mul_zero, Nat.add_zero]; exact h3_s7
    have h3_s6 : st3.getReg s6 = BitVec.ofNat 64 (PORS_BUF_BASE + 16 * 0) := by
      change st2.getReg s7 = _; rw [Nat.mul_zero, Nat.add_zero]; exact h3_s7
    -- Split fuel for enter + oct + prep + foldPairs
    let fAfterPairs := fuel + S_PORS_FOLD_MAX (rem' + 1) -
      (blkPorsLevelEnter.res.steps + cOct + blkPorsFoldPrep.res.steps + S_PORS_FOLD_PAIRS_MAX (2 ^ rem'))
    have hfuel1 : fuel + S_PORS_FOLD_MAX (rem' + 1) =
        (((fAfterPairs + S_PORS_FOLD_PAIRS_MAX (2 ^ rem')) + blkPorsFoldPrep.res.steps) + cOct) +
          blkPorsLevelEnter.res.steps := by
      dsimp only [fAfterPairs, S_PORS_FOLD_MAX, S_PORS_LEVEL_OVERHEAD]; omega
    rw [hfuel1, map_execute_steps hblkE, map_execute_steps hstOct, map_execute_steps hblkP]
    conv_rhs => rw [porsFoldLevels]
    simp only [Nat.add_sub_cancel, bind_assoc]
    -- 4. exec_porsFoldPairs (`346..370` -> `371`)
    refine exec_porsFoldPairs pos (lvl + 1) (2 ^ rem') (by omega) (by omega) hw_le nodes
      (2 ^ rem') 0 (fun _ => 0#128) st3 fAfterPairs _ _ (Nat.zero_add _) rfl rfl rfl h3_s0 h3_s1 rfl h3_s5 h3_s6
      h3_w0 rfl rfl
      ⟨fun _ h => by omega, fun idx _ hhi =>
        ⟨(h3_frame _ (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega)))).trans
          ((h2_mem _ (by rw [toNat_ofNat64_lt (by omega)]; omega)
            (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega)))).trans (hbuf idx (by rw [← h2w]; exact hhi)).1),
         (h3_frame _ (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega)))).trans
          ((h2_mem _ (by rw [toNat_ofNat64_lt (by omega)]; omega)
            (Or.inr (Or.inr (by rw [toNat_ofNat64_lt (by omega)]; omega)))).trans (hbuf idx (by rw [← h2w]; exact hhi)).2)⟩⟩
      ?_
    intro nextNodes st4 fuel4 cyc4 hf4 hcyc4 h4_pc h4_gp h4_s11 h4_reg h4_buf h4_fr
    -- 5. blkPorsFoldNext (`371..374`)
    have hblkN := (pathRun_sound cfgNA signImage (pcAt 374) st4 10 (pcAt IDX_porsFoldNext) stGpS11
      blkPorsFoldNext.res blkPorsFoldNext (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st4 (pcAt IDX_porsFoldNext) h4_pc h4_gp h4_s11] at hblkN
    set st5 := blkPorsFoldNext.res.toState st4
    have h5_s0 : st5.getReg s0 = BitVec.ofNat 64 (lvl + 2) := by
      simp only [st5, blkPorsFoldNext.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
        h4_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h3_s0, ← BitVec.ofNat_add]
    have h5_t0 : st5.getReg t0 = 18#64 := rfl
    have h5_s1 : st5.getReg s1 = BitVec.ofNat 64 (2 ^ rem' / 2) := by
      simp only [st5, blkPorsFoldNext.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
        h4_reg s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h3_s1, show (1#64 : Word).toNat % 64 = 1 by decide]
      exact shr1_ofNat (by clear * - hw_le; omega)
    have h5_s2 : st5.getReg s2 = BitVec.ofNat 64 (octStep cur).1.length := by
      change st4.getReg s2 = _
      rw [h4_reg s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      change st2.getReg s5 = _; simpa using h2_s5
    have h5_s3 : st5.getReg s3 = BitVec.ofNat 64 (PORS_MAX_AUTH - (authAcc ++ (octStep cur).2.map nodes).length) := by
      change st4.getReg s3 = _
      rw [h4_reg s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      change st2.getReg s3 = _; simpa [List.length_append, List.length_map] using h2_s3
    have h5_s8 : st5.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * (authAcc ++ (octStep cur).2.map nodes).length) := by
      change st4.getReg s8 = _
      rw [h4_reg s8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      change st2.getReg s8 = _; simpa [List.length_append, List.length_map] using h2_s8
    have h5_sp : st5.getReg sp = BitVec.ofNat 64 (spVal - 16) := by
      change st4.getReg sp = _
      rw [h4_reg sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact (h2_reg sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp
    have h5_s7 : st5.getReg s7 = BitVec.ofNat 64 PORS_BUF_BASE := by
      change st4.getReg s7 = _
      rw [h4_reg s7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h3_s7
    have h5_s10 : st5.getReg s10 = posW0Base pos := by
      change st4.getReg s10 = _
      rw [h4_reg s10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact (h2_reg s10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs10
    have h5_mem_eq : ∀ a : Word, (a.toNat < 0x2000 ∨ (0x2200 ≤ a.toNat ∧ a.toNat < PORS_BUF_BASE) ∨
        PORS_BUF_BASE + 16 * 2 ^ rem' ≤ a.toNat) → st5.getMem a = st2.getMem a := fun a ha => by
      change st4.getMem a = st2.getMem a
      rw [h4_fr a ha, h3_frame a (by rcases ha with h | ⟨h, _⟩ | h; exact Or.inl h; exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by clear * - h hPB; omega)))]
    have h5_auth : PorsAuthListLoaded (authAcc ++ (octStep cur).2.map nodes) st5 := fun j hj k hk => by
      have hlt : (alignToDword (BitVec.ofNat 64 (0x124 + 16 * j + k))).toNat < 0x2000 := by
        simp only [List.length_append, List.length_map] at hj
        rw [alignToDword_toNat, toNat_ofNat64_lt (by clear * - hj hk hauth_le hMA hoct_succ; omega)]
        clear * - hj hk hauth_le hMA hoct_succ; omega
      rw [getByte_eq_of_getMem_eq (h5_mem_eq _ (Or.inl hlt))]
      exact h2_authAcc' j hj k hk
    have h5_byte_out : ∀ a : Word, (a.toNat < 0x124 + 16 * authAcc.length ∨
        (0x3000 ≤ a.toNat ∧ a.toNat < PORS_BUF_BASE) ∨ PORS_BUF_BASE + 0x200000 ≤ a.toNat) →
        st5.getByte a = s.getByte a := fun a ha => by
      have hal : (alignToDword a).toNat < 0x2000 ∨
          (0x2200 ≤ (alignToDword a).toNat ∧ (alignToDword a).toNat < PORS_BUF_BASE) ∨
          PORS_BUF_BASE + 16 * 2 ^ rem' ≤ (alignToDword a).toNat := by
        rw [alignToDword_toNat]
        rcases ha with h | ⟨h1, h2⟩ | h
        · exact Or.inl (by clear * - h hauth_le hMA; omega)
        · exact Or.inr (Or.inl ⟨by clear * - h1; omega, by clear * - h2; omega⟩)
        · exact Or.inr (Or.inr (by clear * - h hw_le hPB; omega))
      rw [getByte_eq_of_getMem_eq (h5_mem_eq _ hal)]
      exact h2_byte a (by
        rcases ha with h | ⟨h1, _⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (by rw [hPI]; clear * - h1; omega))
        · exact Or.inr (Or.inr (by rw [hPI]; rw [hPB] at h; clear * - h; omega)))
    have h5_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 →
        (wa.toNat + 8 ≤ 0x124 + 16 * authAcc.length ∨
        (0x3000 ≤ wa.toNat ∧ wa.toNat < PORS_BUF_BASE) ∨ PORS_BUF_BASE + 0x200000 ≤ wa.toNat) →
        st5.getMem wa = s.getMem wa := fun wa hwa ha => by
      rw [h5_mem_eq wa (by
        rcases ha with h | ⟨h1, h2⟩ | h
        · exact Or.inl (by rw [hMA] at hauth_le; clear * - h hauth_le; omega)
        · exact Or.inr (Or.inl ⟨by clear * - h1; omega, h2⟩)
        · exact Or.inr (Or.inr (by clear * - h hw_le; omega)))]
      exact h2_mem wa hwa (by
        rcases ha with h | ⟨h1, _⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (by rw [hPI]; clear * - h1; omega))
        · exact Or.inr (Or.inr (by rw [hPI]; rw [hPB] at h; clear * - h; omega)))
    have hf374 : fetch signImage st5 = some (.base (.BLTU s0 t0 (rel13 172 107))) :=
      fetch_sign (i := 374) rfl rfl
    have hfuel4_ge : blkPorsFoldNext.res.steps + 1 + S_PORS_FOLD_MAX rem' ≤ fuel4 := by
      dsimp only [fAfterPairs, S_PORS_FOLD_MAX, S_PORS_LEVEL_OVERHEAD] at hf4; omega
    let cLvl := blkPorsLevelEnter.res.cycles + cOct + blkPorsFoldPrep.res.cycles + cyc4 + blkPorsFoldNext.res.cycles + 1
    have hcLvl_le : cLvl ≤ C_PORS_LEVEL_OVERHEAD + C_PORS_FOLD_PAIRS_MAX (2 ^ rem') := by
      dsimp only [cLvl, C_PORS_LEVEL_OVERHEAD]; omega
    cases rem' with
    | zero =>
      have hlvl16 : lvl = 16 := by omega
      subst hlvl16
      have hult : BitVec.ult (st5.getReg s0) (st5.getReg t0) = false := by
        rw [h5_s0, h5_t0]; decide
      have st374 : Steps signImage st5 1 1 (st5.setPC (pcAt 375)) :=
        (step_bltu_not_taken hf374 hult).of_state_eq rfl
      rw [show fuel4 = ((fuel4 - (blkPorsFoldNext.res.steps + 1)) + 1) + blkPorsFoldNext.res.steps by omega,
        map_execute_steps hblkN, map_execute_steps st374]
      simp only [porsFoldLevels, pure_bind]
      have hch : (fun exec : Execution =>
          kFn ((((((exec.charge 1 0).charge blkPorsFoldNext.res.cycles 0).charge cyc4 (2 ^ 0)).charge
            blkPorsFoldPrep.res.cycles 0).charge cOct 0).charge blkPorsLevelEnter.res.cycles 0)) =
          (fun exec => kFn (exec.charge cLvl (2 ^ 1 - 1))) := by
        funext exec; congr 1; simp only [charge_charge, cLvl]; exact charge_eq' (by omega) (by decide)
      rw [hch]
      exact hcont (nextNodes 0, authAcc ++ (octStep cur).2.map nodes) (st5.setPC (pcAt 375))
        (fuel4 - (blkPorsFoldNext.res.steps + 1)) cLvl
        (by dsimp only [fAfterPairs, S_PORS_FOLD_MAX, S_PORS_LEVEL_OVERHEAD] at hf4; omega)
        (by simp only [C_PORS_FOLD_MAX, Nat.add_zero]; exact hcLvl_le)
        (by simp [List.length_append, List.length_map, octAuthCount, octAuthCoords])
        rfl ((getReg_setPC ..).trans rfl) ((getReg_setPC ..).trans rfl)
        ((getReg_setPC ..).trans h5_sp) ((getReg_setPC ..).trans h5_s3)
        ((getReg_setPC ..).trans h5_s7) ((getReg_setPC ..).trans h5_s8)
        ((getMem_setPC ..).trans ((show st5.getMem _ = st4.getMem _ from rfl).trans (by simpa using (h4_buf 0 (by omega)).1)))
        ((getMem_setPC ..).trans ((show st5.getMem _ = st4.getMem _ from rfl).trans (by simpa using (h4_buf 0 (by omega)).2)))
        (fun j hj k hk => (getByte_setPC ..).trans (h5_auth j hj k hk))
        (fun a ha => (getByte_setPC ..).trans (h5_byte_out a ha))
        (fun wa hwa ha => (getMem_setPC ..).trans (h5_mem_out wa hwa ha))
    | succ rem'' =>
      have hlvl_lt : lvl + 2 < 18 := by omega
      have hult : BitVec.ult (st5.getReg s0) (st5.getReg t0) = true := by
        rw [h5_s0, h5_t0, BitVec.ult_eq_decide, toNat_ofNat64_lt (by omega), toNat_ofNat64_lt (by omega)]
        exact decide_eq_true hlvl_lt
      have st374 : Steps signImage st5 1 1 (st5.setPC (pcAt IDX_porsFoldLevel)) :=
        (step_bltu_taken hf374 hult).of_state_eq
          (by rw [show st5.pc = pcAt 374 from rfl, show pcAt 374 + signExtend13 (rel13 172 107) = pcAt IDX_porsFoldLevel by decide])
      rw [show fuel4 = (((fuel4 - (blkPorsFoldNext.res.steps + 1) - S_PORS_FOLD_MAX (rem'' + 1)) +
            S_PORS_FOLD_MAX (rem'' + 1)) + 1) + blkPorsFoldNext.res.steps by omega,
        map_execute_steps hblkN, map_execute_steps st374]
      have hch : (fun exec : Execution =>
          kFn ((((((exec.charge 1 0).charge blkPorsFoldNext.res.cycles 0).charge cyc4 (2 ^ (rem'' + 1))).charge
            blkPorsFoldPrep.res.cycles 0).charge cOct 0).charge blkPorsLevelEnter.res.cycles 0)) =
          (fun exec => kFn (exec.charge cLvl (2 ^ (rem'' + 1)))) := by
        funext exec; congr 1; simp only [charge_charge, cLvl]; exact charge_eq' (by omega) (by omega)
      rw [hch]
      have hdiv2 : 2 ^ (rem'' + 1) / 2 = 2 ^ rem'' := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv2] at h5_s1 ⊢
      refine ih (lvl + 1) nextNodes (octStep cur).1 (authAcc ++ (octStep cur).2.map nodes)
        (st5.setPC (pcAt IDX_porsFoldLevel)) (fuel4 - (blkPorsFoldNext.res.steps + 1) - S_PORS_FOLD_MAX (rem'' + 1))
        (fun exec => kFn (exec.charge cLvl (2 ^ (rem'' + 1)))) cont
        (by omega) (by omega) hnext_ne (by omega) hnext_lt
        (by simp only [List.length_append, List.length_map]; rw [hoct_succ] at hauth_le; omega)
        rfl ((getReg_setPC ..).trans rfl) ((getReg_setPC ..).trans rfl)
        ((getReg_setPC ..).trans h5_sp) ((getReg_setPC ..).trans h5_s0)
        ((getReg_setPC ..).trans (by simpa using h5_s1)) ((getReg_setPC ..).trans h5_s2)
        ((getReg_setPC ..).trans h5_s3) ((getReg_setPC ..).trans h5_s7)
        ((getReg_setPC ..).trans h5_s8) ((getReg_setPC ..).trans h5_s10)
        (fun j hj => (getMem_setPC ..).trans ((h5_mem_eq _ (Or.inr (Or.inl ⟨by rw [toNat_ofNat64_lt (by omega)]; omega,
          by rw [toNat_ofNat64_lt (by omega)]; omega⟩))).trans (by simpa using h2_idxs j hj)))
        (fun idx hidx => ⟨(getMem_setPC ..).trans (h4_buf idx hidx).1, (getMem_setPC ..).trans (h4_buf idx hidx).2⟩)
        (fun j hj k hk => (getByte_setPC ..).trans (h5_auth j hj k hk)) ?_
      intro res s' fuel' cyc' hf' hcyc' hlen' hpc' hgp' hs11' hsp' hs3' hs7' hs8' hr0 hr1 hauth' hbyte' hmem'
      have hpow_sum : 2 ^ (rem'' + 1) + (2 ^ (rem'' + 1) - 1) = 2 ^ (rem'' + 1 + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ (rem'' + 1) := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      have hch2 : (fun exec : Execution =>
          kFn ((exec.charge cyc' (2 ^ (rem'' + 1) - 1)).charge cLvl (2 ^ (rem'' + 1)))) =
          (fun exec => kFn (exec.charge (cLvl + cyc') (2 ^ (rem'' + 1 + 1) - 1))) := by
        funext exec; congr 1; simp only [charge_charge]; exact charge_eq' (by omega) hpow_sum
      rw [hch2]
      exact hcont res s' fuel' (cLvl + cyc')
        (by
          have hle : fuel ≤ fuel4 - (blkPorsFoldNext.res.steps + 1) - S_PORS_FOLD_MAX (rem'' + 1) := by
            dsimp only [fAfterPairs] at hf4
            have hexp : S_PORS_FOLD_MAX (rem'' + 1 + 1) =
                (blkPorsLevelEnter.res.steps + 1350 + blkPorsFoldPrep.res.steps + blkPorsFoldNext.res.steps + 1) +
                S_PORS_FOLD_PAIRS_MAX (2 ^ (rem'' + 1)) + S_PORS_FOLD_MAX (rem'' + 1) := rfl
            rw [hexp] at hf4
            clear * - hf4 h2_oct_le; omega
          exact le_trans hle hf')
        (by
          have hexp : C_PORS_FOLD_MAX (rem'' + 1 + 1) =
              C_PORS_LEVEL_OVERHEAD + C_PORS_FOLD_PAIRS_MAX (2 ^ (rem'' + 1)) + C_PORS_FOLD_MAX (rem'' + 1) := rfl
          rw [hexp]; exact Nat.add_le_add hcLvl_le hcyc')
        (by simp only [List.length_append, List.length_map] at hlen'; rw [hoct_succ]; omega)
        hpc' hgp' hs11' hsp' hs3' hs7' hs8' hr0 hr1 hauth'
        (fun a ha => (hbyte' a (by
          simp only [List.length_append, List.length_map]
          rcases ha with h | h | h; exact Or.inl (by omega); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))).trans
          ((getByte_setPC ..).trans (h5_byte_out a ha)))
        (fun wa hwa ha => (hmem' wa hwa (by
          simp only [List.length_append, List.length_map]
          rcases ha with h | h | h; exact Or.inl (by omega); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))).trans
          ((getMem_setPC ..).trans (h5_mem_out wa hwa ha)))

/-! ### 5. Phase 3 (`exec_porsPadLoop`, `idx 377..384`) & Top-Level `exec_porsSign` (`idx 202..389`) -/

private theorem exec_porsPadLoop :
    ∀ (authRem authIdx : Nat) (s : MachineState),
      authIdx + authRem = PORS_MAX_AUTH →
      s.pc = pcAt IDX_porsPadLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s3 = BitVec.ofNat 64 authRem →
      s.getReg s8 = BitVec.ofNat 64 (0x124 + 16 * authIdx) →
      s.getMem 0x21E0#64 = 0#64 →
      s.getMem 0x21E8#64 = 0#64 →
      ∃ c s', c ≤ 130 * authRem + 1 ∧
        Steps signImage s c c s' ∧
        s'.pc = pcAt IDX_porsSignRet ∧
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
        s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
        s'.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) ∧
        (∀ r, r ≠ s3 → r ≠ s8 → r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ ra → s'.getReg r = s.getReg r) ∧
        (∀ j, authIdx ≤ j → j < PORS_MAX_AUTH → ∀ k < 16,
          s'.getByte (BitVec.ofNat 64 (0x124 + 16 * j + k)) = 0#8) ∧
        (∀ a : Word, (a.toNat < 0x124 + 16 * authIdx ∨ 0x704 ≤ a.toNat) → s'.getByte a = s.getByte a) ∧
        (∀ wa : Word, wa.toNat % 8 = 0 →
          (wa.toNat + 8 ≤ 0x124 + 16 * authIdx ∨ 0x704 ≤ wa.toNat) → s'.getMem wa = s.getMem wa) := by
  intro authRem
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hMA : PORS_MAX_AUTH = 94 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hEND : ADDR_SIGNATURE + OFF_HT_L0 = 0x704 := rfl
  induction authRem with
  | zero =>
    intro authIdx s hsum hpc hgp hs11 hs3 hs8 hz0 hz1
    have ha_eq : authIdx = 94 := by omega
    subst ha_eq
    have hf377 : fetch signImage s = some (.base (.BEQ s3 zero (rel13 175 183))) :=
      fetch_sign (i := IDX_porsPadLoop) hpc rfl
    have st377 : Steps signImage s 1 1 (s.setPC (pcAt IDX_porsSignRet)) :=
      (step_beq_taken hf377 (by rw [hs3, getReg_zero])).of_state_eq
        (by rw [hpc, show pcAt IDX_porsPadLoop + signExtend13 (rel13 175 183) = pcAt IDX_porsSignRet by decide])
    refine ⟨1, s.setPC (pcAt IDX_porsSignRet), by omega, st377, rfl,
      (getReg_setPC ..).trans hgp, (getReg_setPC ..).trans hs11,
      by rw [getReg_setPC, hs8, hEND],
      fun _ _ _ _ _ _ _ _ => getReg_setPC ..,
      fun j h1 h2 => by omega,
      fun _ _ => getByte_setPC .., fun _ _ _ => getMem_setPC ..⟩
  | succ rem ih =>
    intro authIdx s hsum hpc hgp hs11 hs3 hs8 hz0 hz1
    have hf377 : fetch signImage s = some (.base (.BEQ s3 zero (rel13 175 183))) :=
      fetch_sign (i := IDX_porsPadLoop) hpc rfl
    have st377 : Steps signImage s 1 1 (s.setPC (pcAt 378)) :=
      (step_beq_not_taken hf377 (by rw [hs3, getReg_zero]; exact ofNat64_ne_of_ne' (by omega) (by omega) (by omega))).of_state_eq
        (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 378)
    have hblkC := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) st1 10 (pcAt 378) stGpS11
      blkPorsPadCall.res blkPorsPadCall (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st1 (pcAt 378) rfl ((getReg_setPC ..).trans hgp) ((getReg_setPC ..).trans hs11)] at hblkC
    set st2 := blkPorsPadCall.res.toState st1
    have h2_a0 : st2.getReg a0 = BitVec.ofNat 64 (0x124 + 16 * authIdx) :=
      (show st2.getReg a0 = st1.getReg s8 from rfl).trans ((getReg_setPC (s := s) (r := s8)).trans hs8)
    have h2_a1 : st2.getReg a1 = 0x21E0#64 := rfl
    have h2_a2 : st2.getReg a2 = 16#64 := rfl
    have h2_ra : st2.getReg ra = pcAt 382 := rfl
    obtain ⟨sM, hmM, hM_pc, hM_reg, hM_cp, hM_fr⟩ :=
      procMemcpyBytes_spec codeAt_sign_memcpyBytes 16 st2 rfl h2_a2
        (by rw [h2_a0, toNat_ofNat64_lt (by omega)]; omega)
        (by rw [h2_a1]; decide)
        (Or.inl (by rw [h2_a0, h2_a1, toNat_ofNat64_lt (by omega)]; change 0x124 + 16 * authIdx + 16 ≤ 0x21E0; omega))
        (by rw [h2_ra]; decide)
    have hM_gp : sM.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
      (hM_reg gp (by decide) (by decide) (by decide) (by decide)).trans rfl
    have hM_s11 : sM.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
      (hM_reg s11 (by decide) (by decide) (by decide) (by decide)).trans rfl
    have hblkN := (pathRun_sound cfgNA signImage (pcAt IDX_porsPadLoop) sM 10 (pcAt 382) stGpS11
      blkPorsPadNext.res blkPorsPadNext (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq sM (pcAt 382) (hM_pc.trans h2_ra) hM_gp hM_s11] at hblkN
    set st3 := blkPorsPadNext.res.toState sM
    have h3_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 →
        (wa.toNat + 8 ≤ 0x124 + 16 * authIdx ∨ 0x124 + 16 * (authIdx + 1) ≤ wa.toNat) →
        st3.getMem wa = s.getMem wa := fun wa hwa hout => by
      change sM.getMem wa = s.getMem wa
      have h264 : wa.toNat + 8 ≤ 2 ^ 64 := by have := wa.isLt; omega
      rw [SignHtDriver.getMem_eq_of_getByte_eq hwa h264 (fun k hk => by
        have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
          rw [BitVec.toNat_add, toNat_ofNat64_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hM_fr _ (by rw [h2_a0, toNat_ofNat64_lt (by omega), hto]; omega)),
        show st2.getMem wa = st1.getMem wa from rfl, getMem_setPC]
    have h3_byte_out : ∀ a : Word, (a.toNat < 0x124 + 16 * authIdx ∨ 0x124 + 16 * (authIdx + 1) ≤ a.toNat) →
        st3.getByte a = s.getByte a := fun a ha => by
      change sM.getByte a = s.getByte a
      rw [hM_fr a (by rw [h2_a0, toNat_ofNat64_lt (by omega)]; omega)]
      exact getByte_eq_of_getMem_eq ((show st2.getMem _ = st1.getMem _ from rfl).trans (getMem_setPC ..))
    have h3_zero : ∀ k < 16, st3.getByte (BitVec.ofNat 64 (0x124 + 16 * authIdx + k)) = 0#8 := by
      intro k hk
      change sM.getByte _ = 0#8
      have ha : BitVec.ofNat 64 (0x124 + 16 * authIdx + k) = st2.getReg a0 + BitVec.ofNat 64 k := by
        rw [h2_a0, ← BitVec.ofNat_add]
      rw [ha, hM_cp k hk, h2_a1, ← BitVec.ofNat_add]
      have hsrc : st2.getByte (BitVec.ofNat 64 (0x21E0 + k)) = s.getByte (BitVec.ofNat 64 (0x21E0 + k)) :=
        getByte_eq_of_getMem_eq ((show st2.getMem _ = st1.getMem _ from rfl).trans (getMem_setPC ..))
      rw [hsrc, getByte_bytes16_of_lohi s 0x21E0 (0#128) (by decide) (by decide) hz0 hz1 k hk]
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp
    obtain ⟨cRec, sFin, hcRec, hstRec, hF_pc, hF_gp, hF_s11, hF_s8, hF_reg, hF_z, hF_byte, hF_mem⟩ :=
      ih (authIdx + 1) st3 (by omega) rfl rfl rfl
        (by simp only [st3, blkPorsPadNext.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
              hM_reg s3 (by decide) (by decide) (by decide) (by decide), show st2.getReg s3 = st1.getReg s3 from rfl,
              st1, getReg_setPC, hs3, sub1_ofNat_eq (by omega : 0 < rem + 1)]; rfl)
        (by simp only [st3, blkPorsPadNext.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
              hM_reg s8 (by decide) (by decide) (by decide) (by decide), show st2.getReg s8 = st1.getReg s8 from rfl,
              st1, getReg_setPC, hs8, ← BitVec.ofNat_add]
            exact congrArg (BitVec.ofNat 64) (by omega))
        ((h3_mem_out _ (by decide) (Or.inr (by change 0x124 + 16 * (authIdx + 1) ≤ 0x21E0; omega))).trans hz0)
        ((h3_mem_out _ (by decide) (Or.inr (by change 0x124 + 16 * (authIdx + 1) ≤ 0x21E8; omega))).trans hz1)
    refine ⟨1 + blkPorsPadCall.res.steps + (7 * 16 + 2) + blkPorsPadNext.res.steps + cRec, sFin,
      by simp [blkPorsPadCall.res, blkPorsPadNext.res]; omega,
      Steps.of_eq (Steps.trans st377 (Steps.trans hblkC (Steps.trans hmM (Steps.trans hblkN hstRec))))
        (by simp [blkPorsPadCall.res, blkPorsPadNext.res]; omega)
        (by simp [blkPorsPadCall.res, blkPorsPadNext.res]; omega),
      hF_pc, hF_gp, hF_s11, hF_s8,
      fun r hr3 hr8 ha0 ha1 ha2 ht0 hra => by
        rw [hF_reg r hr3 hr8 ha0 ha1 ha2 ht0 hra]
        have h1 : st3.getReg r = sM.getReg r := by
          cases r <;> first | exact absurd rfl hr3 | exact absurd rfl hr8 | exact hM_gp.symm | exact hM_s11.symm | rfl
        rw [h1, hM_reg r ha0 ha1 ha2 ht0]
        have h2 : st2.getReg r = st1.getReg r := by
          cases r <;> first | exact absurd rfl ha0 | exact absurd rfl ha1 | exact absurd rfl ha2 | exact absurd rfl hra | exact ((getReg_setPC ..).trans hgp).symm | exact ((getReg_setPC ..).trans hs11).symm | rfl
        rw [h2, getReg_setPC],
      fun j hj1 hj2 k hk => by
        by_cases hjeq : j = authIdx
        · subst hjeq
          rw [hF_byte _ (Or.inl (by rw [toNat_ofNat64_lt (by omega)]; omega))]
          exact h3_zero k hk
        · exact hF_z j (by omega) hj2 k hk,
      fun a ha => (hF_byte a (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr h)).trans
        (h3_byte_out a (by rcases ha with h | h; exact Or.inl h; exact Or.inr (by omega))),
      fun wa hwa ha => (hF_mem wa hwa (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr h)).trans
        (h3_mem_out wa hwa (by rcases ha with h | h; exact Or.inl h; exact Or.inr (by omega)))⟩

/-- Step and cycle budgets for the entire `procPorsSign` (`idx 202..389`, 188 insns). -/
def S_PORS_SIGN_MAX : Nat :=
  blkPorsEnter.res.steps + S_PORS_GEN_MAX 65536 + blkPorsGenDoneCopy.res.steps + (7 * 144 + 2) +
  blkPorsFoldInit.res.steps + S_PORS_FOLD_MAX 17 + blkPorsPadInit.res.steps + (130 * 94 + 1) +
  blkPorsSignRet.res.steps + 1

def C_PORS_SIGN_MAX : Nat :=
  blkPorsEnter.res.cycles + C_PORS_GEN_MAX 65536 + blkPorsGenDoneCopy.res.cycles + (7 * 144 + 2) +
  blkPorsFoldInit.res.cycles + C_PORS_FOLD_MAX 17 + blkPorsPadInit.res.cycles + (130 * 94 + 1) +
  blkPorsSignRet.res.cycles + 1

/-- **Top-level `procPorsSign` (`idx 202..389`) exact refinement to `W2.Spec.forsSign`.** -/
theorem exec_porsSign {α : Type} (pos : BitVec 44) (idxs : Fin 9 → BitVec 17) (sk : SecretKey)
    (hgood : porsIdxGood idxs = true)
    (s : MachineState) (fuel : Nat) (kFn : Execution → α)
    (cont : Bytes 16 × ForsSig → OracleComp HashSpec α)
    (spVal : Nat) (hsp_lo : 0xF00000 ≤ spVal) (hsp_hi : spVal ≤ MEMORY_BYTES) (hsp_al : spVal % 8 = 0)
    (hpc : s.pc = pcAt IDX_procPorsSign)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hsp : s.getReg sp = BitVec.ofNat 64 spVal)
    (hs8 : s.getReg s8 = 0x94#64)
    (hs10 : s.getReg s10 = posW0Base pos)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hsk : SkLoaded sk s)
    (hidxs : PorsIdxsAt s (porsSorted idxs))
    (hcont : ∀ (root : Bytes 16) (forsSig : ForsSig) (s' : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_PORS_SIGN_MAX →
      s'.pc = s.getReg ra →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s'.getReg sp = BitVec.ofNat 64 spVal →
      s'.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) →
      s'.getReg a0 = lo64 root →
      s'.getReg a1 = hi64 root →
      SkLoaded sk s' →
      ForsSigBytesLoaded forsSig s' →
      (∀ a : Word, OutsidePorsMem spVal a → s'.getByte a = s.getByte a) →
      (∀ wa : Word, wa.toNat % 8 = 0 →
        (wa.toNat + 8 ≤ 0x94 ∨ (0x3000 ≤ wa.toNat ∧ wa.toNat < 0x4000) ∨ spVal ≤ wa.toNat) →
        s'.getMem wa = s.getMem wa) →
      (fun exec => kFn (exec.charge cyc FORS_SIGN_COMPRESSIONS)) <$> Riscv.execute signImage fuel' s' =
        cont (root, forsSig)) :
    kFn <$> Riscv.execute signImage (fuel + S_PORS_SIGN_MAX) s = (forsSign pos idxs sk >>= cont) := by
  set sorted := porsSorted idxs
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hPB : PORS_BUF_BASE = 0x200000 := rfl
  have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
  have hPV : ADDR_PORS_VALS = 0x2480 := rfl
  have hMA : PORS_MAX_AUTH = 94 := rfl
  have hPA : PORS_A = 17 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsorted_len : sorted.length = 9 := porsSorted_length idxs
  have hsorted_lt : ∀ x ∈ sorted, x < 2 ^ 17 := fun _ hx => porsSorted_lt idxs hx
  have hgood' := (porsIdxGood_iff idxs).mp hgood
  have hsorted_ss : sorted.Pairwise (· < ·) :=
    (strictSorted_iff_pairwise_lt sorted).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hgood'.1)
  have hoct_le : octAuthCount 17 sorted ≤ PORS_MAX_AUTH := by simpa [hPA] using hgood'.2
  have hsp_hi' : spVal ≤ 2 ^ 24 := hsp_hi
  have hsp16 : BitVec.ofNat 64 spVal + (18446744073709551600#64 : Word) = BitVec.ofNat 64 (spVal - 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_ofNat64_lt (by clear * - hsp_hi'; omega),
      show (18446744073709551600#64 : Word).toNat = 18446744073709551600 by decide,
      toNat_ofNat64_lt (by clear * - hsp_hi'; omega)]
    clear * - hsp_lo hsp_hi'; omega
  -- 1. blkPorsEnter (`202..211`)
  have hEnt_obl : ∀ o ∈ blkPorsEnter.res.st.obl, o.holds s := by
    intro o ho
    simp only [blkPorsEnter.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Oblig.holds, Addr.eval, E.eval, hsp, hsp16]
      first
        | exact accessValid8_ofNat (by clear * - hsp_al hsp_lo; omega) (by rw [hM]; clear * - hsp_lo hsp_hi'; omega)
        | (intro h; have h' := congrArg BitVec.toNat h
           rw [toNat_ofNat64_lt (by clear * - hsp_hi'; omega)] at h'
           simp at h'; clear * - h' hsp_lo; omega)
  have hblkEnt := (pathRun_sound cfgNA signImage (pcAt IDX_porsPairLoop) s 15 (pcAt IDX_procPorsSign) stGpS11
    blkPorsEnter.res blkPorsEnter hEnt_obl).1
  rw [stGpS11_toState_eq s (pcAt IDX_procPorsSign) hpc hgp hs11] at hblkEnt
  set st1 := blkPorsEnter.res.toState s
  have h1_sp : st1.getReg sp = BitVec.ofNat 64 (spVal - 16) := by
    change s.getReg sp + 18446744073709551600#64 = _; rw [hsp, hsp16]
  have h1_ra_mem : st1.getMem (BitVec.ofNat 64 (spVal - 16)) = s.getReg ra := by
    simp only [st1, blkPorsEnter.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
      hsp, hsp16, ↓reduceIte]
    rw [if_neg (by intro h; have h' := congrArg BitVec.toNat h; rw [toNat_ofNat64_lt (by clear * - hsp_hi hM; omega)] at h'; simp at h'; clear * - h' hsp_lo; omega),
      if_neg (by intro h; have h' := congrArg BitVec.toNat h; rw [toNat_ofNat64_lt (by clear * - hsp_hi hM; omega)] at h'; simp at h'; clear * - h' hsp_lo; omega)]
  have h1_frame : ∀ a : Word, (a.toNat < 0x2030 ∨ (0x2040 ≤ a.toNat ∧ a.toNat < spVal - 16) ∨ spVal ≤ a.toNat) →
      st1.getMem a = s.getMem a := fun a ha =>
    Result.toState_getMem_frame blkPorsEnter.res s a (by
      simp only [blkPorsEnter.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · simp only [Addr.eval]; intro h; rw [h] at ha; simp at ha; clear * - ha hsp_lo; omega
      · simp only [Addr.eval]; intro h; rw [h] at ha; simp at ha; clear * - ha hsp_lo; omega
      · simp only [Addr.eval, E.eval, hsp, hsp16]
        intro h; rw [h, toNat_ofNat64_lt (by clear * - hsp_hi hM; omega)] at ha; clear * - ha hsp_lo; omega)
  -- Split fuel: blkPorsEnter + exec_porsPairLoop + rest
  let S_POST_GEN : Nat :=
    blkPorsGenDoneCopy.res.steps + (7 * 144 + 2) + blkPorsFoldInit.res.steps +
    S_PORS_FOLD_MAX 17 + blkPorsPadInit.res.steps + (130 * 94 + 1) + blkPorsSignRet.res.steps + 1
  have hfuel0 : fuel + S_PORS_SIGN_MAX = ((fuel + S_POST_GEN) + S_PORS_GEN_MAX 65536) + blkPorsEnter.res.steps := by
    dsimp only [S_PORS_SIGN_MAX, S_POST_GEN]
    generalize S_PORS_GEN_MAX 65536 = g; generalize S_PORS_FOLD_MAX 17 = f
    clear * -; omega
  rw [hfuel0, map_execute_steps hblkEnt]
  unfold forsSign porsSignGen
  simp only [hPA, show (17 - 1 : Nat) = 16 by decide, show (2 ^ 16 : Nat) = 65536 by decide, bind_assoc]
  -- 2. exec_porsPairLoop (65536 pairs, 196608 compressions)
  refine exec_porsPairLoop pos sk sorted hsorted_len hsorted_ss hsorted_lt spVal hsp_lo
    65536 0 0 (fun _ => 0#128) (fun _ => 0#128) st1 (fuel + S_POST_GEN)
    (fun exec => kFn (exec.charge blkPorsEnter.res.cycles 0)) _ (Nat.zero_add _)
    rfl rfl rfl h1_sp rfl rfl (by change 0x200000#64 = _; decide) rfl rfl hs8 hs10
    ⟨(h1_frame _ (Or.inl (by decide))).trans hsk.1, (h1_frame _ (Or.inl (by decide))).trans hsk.2.1,
     (h1_frame _ (Or.inl (by decide))).trans hsk.2.2.1, (h1_frame _ (Or.inl (by decide))).trans hsk.2.2.2⟩
    rfl rfl
    ⟨hidxs.1, fun m => (h1_frame _ (Or.inr (Or.inl ⟨by rw [toNat_ofNat64_lt (by have := m.isLt; clear * - this hPI; omega)]; clear * - hPI; omega,
      by rw [toNat_ofNat64_lt (by have := m.isLt; clear * - this hPI; omega)]; have := m.isLt; clear * - this hPI hsp_lo; omega⟩))).trans (hidxs.2 m)⟩
    ⟨by decide, fun _ h => by omega, fun _ => Nat.zero_le _, fun _ h => by omega⟩
    (fun _ h => by omega) ?_
  intro ⟨sks, leaves⟩ st2 fuel2 cyc2 hf2 hcyc2 h2_pc h2_gp h2_s11 h2_sp h2_s8 h2_s10 h2_sk h2_idxs h2_vals h2_buf h2_fr
  -- 3. blkPorsGenDoneCopy (`299..302`) + procMemcpyBytes(144) + blkPorsFoldInit (`303..308`)
  have hblkGC := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) st2 10 (pcAt IDX_porsGenDone) stGpS11
    blkPorsGenDoneCopy.res blkPorsGenDoneCopy (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st2 (pcAt IDX_porsGenDone) h2_pc h2_gp h2_s11] at hblkGC
  set st3 := blkPorsGenDoneCopy.res.toState st2
  have h3_a0 : st3.getReg a0 = 0x94#64 := h2_s8
  have h3_a1 : st3.getReg a1 = BitVec.ofNat 64 ADDR_PORS_VALS := by
    change (0x2000#64 + 0x480#64 : Word) = BitVec.ofNat 64 ADDR_PORS_VALS; decide
  have h3_a2 : st3.getReg a2 = 144#64 := rfl
  have h3_ra : st3.getReg ra = pcAt 303 := rfl
  obtain ⟨sM, hmM, hM_pc, hM_reg, hM_cp, hM_fr⟩ :=
    procMemcpyBytes_spec codeAt_sign_memcpyBytes 144 st3 rfl h3_a2
      (by rw [h3_a0]; decide) (by rw [h3_a1]; decide)
      (Or.inl (by rw [h3_a0, h3_a1]; decide)) (by rw [h3_ra]; decide)
  have hM_gp : sM.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
    (hM_reg gp (by decide) (by decide) (by decide) (by decide)).trans rfl
  have hM_s11 : sM.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    (hM_reg s11 (by decide) (by decide) (by decide) (by decide)).trans rfl
  have hblkFI := (pathRun_sound cfgNA signImage (pcAt IDX_porsFoldLevel) sM 15 (pcAt 303) stGpS11
    blkPorsFoldInit.res blkPorsFoldInit (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq sM (pcAt 303) (hM_pc.trans h3_ra) hM_gp hM_s11] at hblkFI
  set st4 := blkPorsFoldInit.res.toState sM
  have h4_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 →
      (wa.toNat + 8 ≤ 0x94 ∨ 0x124 ≤ wa.toNat) → st4.getMem wa = st2.getMem wa := fun wa hwa hout => by
    change sM.getMem wa = st2.getMem wa
    have h264 : wa.toNat + 8 ≤ 2 ^ 64 := by have hlt := wa.isLt; clear * - hwa hlt; omega
    rw [SignHtDriver.getMem_eq_of_getByte_eq hwa h264 (fun k hk => by
      have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
        rw [BitVec.toNat_add, toNat_ofNat64_lt (by clear * - hk; omega),
          Nat.mod_eq_of_lt (by clear * - h264 hk; omega)]
      exact hM_fr _ (by rw [h3_a0, hto]; change wa.toNat + k < 0x94 ∨ 0x94 + 144 ≤ wa.toNat + k; clear * - hout hk; omega))]
    rfl
  have h4_skVals : ∀ t : Fin 9, ∀ k < 16,
      st4.getByte (BitVec.ofNat 64 (0x94 + 16 * t.val + k)) = (sks (sorted.getD t.val 0)).extractLsb' (8 * k) 8 := by
    intro t k hk
    have ht := t.isLt
    change sM.getByte _ = _
    have ha : BitVec.ofNat 64 (0x94 + 16 * t.val + k) = st3.getReg a0 + BitVec.ofNat 64 (16 * t.val + k) := by
      rw [h3_a0, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by clear * -; omega)
    rw [ha, hM_cp (16 * t.val + k) (by clear * - ht hk; omega), h3_a1, ← BitVec.ofNat_add]
    have hsrc : st3.getByte (BitVec.ofNat 64 (ADDR_PORS_VALS + (16 * t.val + k))) =
        st2.getByte (BitVec.ofNat 64 (ADDR_PORS_VALS + 16 * t.val + k)) := by
      rw [show ADDR_PORS_VALS + (16 * t.val + k) = ADDR_PORS_VALS + 16 * t.val + k by clear * -; omega]; rfl
    rw [hsrc]
    exact getByte_bytes16_of_lohi st2 (ADDR_PORS_VALS + 16 * t.val) (sks (sorted.getD t.val 0))
      (by clear * - ht hPV; omega) (by clear * - hPV; omega) (h2_vals t).1 (h2_vals t).2 k hk
  have h4_s8 : st4.getReg s8 = 0x124#64 := by
    change sM.getReg s8 + 144#64 = _
    rw [hM_reg s8 (by decide) (by decide) (by decide) (by decide), show st3.getReg s8 = st2.getReg s8 from rfl, h2_s8]; decide
  have h4_sp : st4.getReg sp = BitVec.ofNat 64 (spVal - 16) :=
    (hM_reg sp (by decide) (by decide) (by decide) (by decide)).trans h2_sp
  have h4_s10 : st4.getReg s10 = posW0Base pos :=
    (hM_reg s10 (by decide) (by decide) (by decide) (by decide)).trans h2_s10
  have h4_idxs : PorsIdxsSliceAt 0 sorted st4 := fun j hj => by
    have hj9 : j < 9 := by clear * - hj hsorted_len; omega
    rw [h4_mem_out _ (by rw [toNat_ofNat64_lt (by clear * - hj9 hPI; omega)]; clear * - hPI; omega)
      (Or.inr (by rw [toNat_ofNat64_lt (by clear * - hj9 hPI; omega)]; clear * - hPI; omega))]
    have hget : sorted.getD j 0 = sorted[j]'hj := by simp [List.getD_eq_getElem?_getD, hj]
    rw [← hget]; simpa [Nat.zero_add] using h2_idxs.2 ⟨j, hj9⟩
  -- 4. exec_porsFoldLevels (17 levels, 2^17 - 1 = 131071 compressions)
  let S_PRE_FOLD := blkPorsGenDoneCopy.res.steps + (7 * 144 + 2) + blkPorsFoldInit.res.steps
  let fAfterFold := fuel2 - (S_PRE_FOLD + S_PORS_FOLD_MAX 17)
  have hfuel2 : fuel2 = (((fAfterFold + S_PORS_FOLD_MAX 17) + blkPorsFoldInit.res.steps) + (7 * 144 + 2)) +
      blkPorsGenDoneCopy.res.steps := by
    dsimp only [fAfterFold, S_PRE_FOLD, S_POST_GEN] at hf2 ⊢
    generalize S_PORS_FOLD_MAX 17 = f at hf2 ⊢; clear * - hf2; omega
  rw [hfuel2, map_execute_steps hblkGC, map_execute_steps hmM, map_execute_steps hblkFI]
  refine exec_porsFoldLevels pos spVal 17 0 leaves sorted [] st4 fAfterFold _ _
    (by decide) (by decide) (by intro h; rw [h] at hsorted_len; cases hsorted_len) (by clear * - hsorted_len; omega) hsorted_lt
    (by simpa using hoct_le) rfl rfl rfl h4_sp rfl (by change 0x10000#64 = BitVec.ofNat 64 (2 ^ (17 - 1)); decide)
    (by rw [hsorted_len]; rfl) rfl
    (by change 0x200000#64 = _; decide) (by simpa using h4_s8) h4_s10 h4_idxs
    (fun idx hidx => ⟨(h4_mem_out _ (by rw [toNat_ofNat64_lt (by clear * - hidx hPB; omega)]; clear * - hPB; omega)
        (Or.inr (by rw [toNat_ofNat64_lt (by clear * - hidx hPB; omega)]; clear * - hPB; omega))).trans (h2_buf idx hidx).1,
      (h4_mem_out _ (by rw [toNat_ofNat64_lt (by clear * - hidx hPB; omega)]; clear * - hPB; omega)
        (Or.inr (by rw [toNat_ofNat64_lt (by clear * - hidx hPB; omega)]; clear * - hPB; omega))).trans (h2_buf idx hidx).2⟩)
    (fun _ hj => by simp at hj) ?_
  intro ⟨root, authList⟩ st5 fuel5 cyc5 hf5 hcyc5 hauth_len h5_pc h5_gp h5_s11 h5_sp h5_s3 h5_s7 h5_s8 h5_r0 h5_r1 h5_auth h5_byte h5_mem
  simp only [List.length_nil, Nat.zero_add] at hauth_len
  -- 5. blkPorsPadInit (`375..377`) + exec_porsPadLoop (`377..385`) + blkPorsSignRet (`385..389`) + ret
  have hblkPI := (pathRun_sound cfgNA signImage (pcAt IDX_porsPadLoop) st5 10 (pcAt 375) stGpS11
    blkPorsPadInit.res blkPorsPadInit (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st5 (pcAt 375) h5_pc h5_gp h5_s11] at hblkPI
  set st6 := blkPorsPadInit.res.toState st5
  have h6_fr : ∀ a : Word, (a.toNat < 0x21E0 ∨ 0x21F0 ≤ a.toNat) → st6.getMem a = st5.getMem a := fun a ha =>
    Result.toState_getMem_frame blkPorsPadInit.res st5 a (by
      simp only [blkPorsPadInit.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> (simp only [Addr.eval]; intro h; subst h; revert ha; decide))
  obtain ⟨cPad, st7, hcPad, hstPad, h7_pc, h7_gp, h7_s11, h7_s8, h7_reg, h7_z, h7_byte, h7_mem⟩ :=
    exec_porsPadLoop (PORS_MAX_AUTH - authList.length) authList.length st6 (by rw [hauth_len]; clear * - hoct_le hMA; omega)
      rfl rfl rfl h5_s3 h5_s8 rfl rfl
  have h7_sp : st7.getReg sp = BitVec.ofNat 64 (spVal - 16) :=
    (h7_reg sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5_sp
  have h7_s7 : st7.getReg s7 = BitVec.ofNat 64 PORS_BUF_BASE :=
    (h7_reg s7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5_s7
  have hRet_obl : ∀ o ∈ blkPorsSignRet.res.st.obl, o.holds st7 := by
    intro o ho
    simp only [blkPorsSignRet.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;>
    · simp only [Oblig.holds, Addr.eval, E.eval, h7_sp, h7_s7, hPB, BitVec.add_zero, ← BitVec.ofNat_add]
      exact accessValid8_ofNat (by clear * - hsp_al hsp_lo; omega) (by rw [hM]; clear * - hsp_lo hsp_hi'; omega)
  have hblkRet := (pathRun_sound cfgNA signImage (pcAt 389) st7 10 (pcAt IDX_porsSignRet) stGpS11
    blkPorsSignRet.res blkPorsSignRet hRet_obl).1
  rw [stGpS11_toState_eq st7 (pcAt IDX_porsSignRet) h7_pc h7_gp h7_s11] at hblkRet
  set st8 := blkPorsSignRet.res.toState st7
  have h7_mem_hi : ∀ wa : Word, wa.toNat % 8 = 0 → 0x3000 ≤ wa.toNat → wa.toNat < PORS_BUF_BASE → st7.getMem wa = s.getMem wa := fun wa hwa h1 h2 => by
    rw [h7_mem wa hwa (Or.inr (by clear * - h1; omega)), h6_fr wa (Or.inr (by clear * - h1; omega)),
      h5_mem wa hwa (Or.inr (Or.inl ⟨h1, h2⟩)), h4_mem_out wa hwa (Or.inr (by clear * - h1; omega)),
      h2_fr wa (Or.inr (Or.inl ⟨h1, h2⟩)), h1_frame wa (Or.inr (Or.inl ⟨by clear * - h1; omega, by clear * - h2 hPB hsp_lo; omega⟩))]
  have h7_ra_val : st7.getMem (BitVec.ofNat 64 (spVal - 16)) = s.getReg ra := by
    have hto : (BitVec.ofNat 64 (spVal - 16)).toNat = spVal - 16 := toNat_ofNat64_lt (by clear * - hsp_hi hM; omega)
    rw [h7_mem _ (by rw [hto]; clear * - hsp_al hsp_lo; omega) (Or.inr (by rw [hto]; clear * - hsp_lo; omega)),
      h6_fr _ (Or.inr (by rw [hto]; clear * - hsp_lo; omega)),
      h5_mem _ (by rw [hto]; clear * - hsp_al hsp_lo; omega) (Or.inr (Or.inr (by rw [hto]; clear * - hsp_lo hPB; omega))),
      h4_mem_out _ (by rw [hto]; clear * - hsp_al hsp_lo; omega) (Or.inr (by rw [hto]; clear * - hsp_lo; omega)),
      h2_fr _ (Or.inr (Or.inr (by rw [hto]; clear * - hsp_lo hPB; omega))), h1_ra_mem]
  have h8_ra : st8.getReg ra = s.getReg ra := by
    change st7.getMem (st7.getReg sp) = _; rw [h7_sp, h7_ra_val]
  have h8_sp : st8.getReg sp = BitVec.ofNat 64 spVal := by
    change st7.getReg sp + 16#64 = _; rw [h7_sp, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by clear * - hsp_lo; omega)
  have h8_a0 : st8.getReg a0 = lo64 root := by
    change st7.getMem (st7.getReg s7) = _
    have hto : (BitVec.ofNat 64 PORS_BUF_BASE).toNat = PORS_BUF_BASE := toNat_ofNat64_lt (by clear * - hPB; omega)
    rw [h7_s7, h7_mem _ (by rw [hto]; clear * - hPB; omega) (Or.inr (by rw [hto]; clear * - hPB; omega)),
      h6_fr _ (Or.inr (by rw [hto]; clear * - hPB; omega)), h5_r0]
  have h8_a1 : st8.getReg a1 = hi64 root := by
    change st7.getMem (st7.getReg s7 + 8#64) = _
    have hto : (BitVec.ofNat 64 (PORS_BUF_BASE + 8)).toNat = PORS_BUF_BASE + 8 := toNat_ofNat64_lt (by clear * - hPB; omega)
    rw [h7_s7, ← BitVec.ofNat_add, h7_mem _ (by rw [hto]; clear * - hPB; omega) (Or.inr (by rw [hto]; clear * - hPB; omega)),
      h6_fr _ (Or.inr (by rw [hto]; clear * - hPB; omega)), h5_r1]
  have hf389 : fetch signImage st8 = some (.base (.JALR zero ra 0#12)) := fetch_sign (i := 389) rfl rfl
  have st389 : Steps signImage st8 1 1 (st8.setPC (s.getReg ra)) :=
    (step_jalr hf389).of_state_eq (by
      rw [setReg_zero, h8_ra, signExtend12_zero, BitVec.add_zero]
      have hclear : (s.getReg ra &&& ~~~1#64) = s.getReg ra := by
        apply BitVec.eq_of_toNat_eq
        have hlt := (s.getReg ra).isLt
        rw [BitVec.toNat_and, show (~~~1#64 : Word).toNat = 2 ^ 64 - 2 by decide]
        have hev : (s.getReg ra).toNat % 2 = 0 := hra
        have h1 : (s.getReg ra).toNat &&& (2 ^ 64 - 2) = (s.getReg ra).toNat := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and]
          by_cases hi0 : i = 0
          · subst hi0; simp [Nat.testBit_zero, hev]
          · by_cases hi64 : i < 64
            · have htb : (2 ^ 64 - 2).testBit i = true := by
                have h2 : (2 ^ 64 - 2 : Nat) = 2 * (2 ^ 63 - 1) := by decide
                cases i with
                | zero => exact absurd rfl hi0
                | succ i' =>
                  rw [Nat.testBit_succ, h2, Nat.mul_div_cancel_left _ (by decide), Nat.testBit_two_pow_sub_one]
                  exact decide_eq_true (by clear * - hi64; omega)
              rw [htb, Bool.and_true]
            · have : (s.getReg ra).toNat.testBit i = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by clear * - hi64; omega)))
              simp [this]
        exact h1
      rw [hclear])
  set sEnd := st8.setPC (s.getReg ra)
  let cTail := blkPorsPadInit.res.cycles + cPad + blkPorsSignRet.res.cycles + 1
  have hfuel5_ge_full : fuel + (blkPorsPadInit.res.steps + (130 * 94 + 1) + blkPorsSignRet.res.steps + 1) ≤ fuel5 := by
    have hsp : S_POST_GEN = (S_PRE_FOLD + S_PORS_FOLD_MAX 17) +
        (blkPorsPadInit.res.steps + (130 * 94 + 1) + blkPorsSignRet.res.steps + 1) := by
      change (S_PRE_FOLD + S_PORS_FOLD_MAX 17 + blkPorsPadInit.res.steps + (130 * 94 + 1) + blkPorsSignRet.res.steps + 1) = _
      omega
    have hsub : fuel + (blkPorsPadInit.res.steps + (130 * 94 + 1) + blkPorsSignRet.res.steps + 1) ≤ fAfterFold := by
      change _ ≤ fuel2 - (S_PRE_FOLD + S_PORS_FOLD_MAX 17)
      rw [hsp] at hf2
      have hle : fuel + (blkPorsPadInit.res.steps + (130 * 94 + 1) + blkPorsSignRet.res.steps + 1) +
          (S_PRE_FOLD + S_PORS_FOLD_MAX 17) ≤ fuel2 := by
        rw [Nat.add_assoc, Nat.add_comm (blkPorsPadInit.res.steps + (130 * 94 + 1) + blkPorsSignRet.res.steps + 1)]
        exact hf2
      exact Nat.le_sub_of_add_le hle
    exact le_trans hsub hf5
  have hcPad_le : cPad ≤ 130 * 94 + 1 := by rw [hMA] at hcPad; clear * - hcPad; omega
  have hfuel5_ge : blkPorsPadInit.res.steps + cPad + blkPorsSignRet.res.steps + 1 ≤ fuel5 := by
    have h1 : blkPorsPadInit.res.steps + cPad + blkPorsSignRet.res.steps + 1 ≤
        fuel + (blkPorsPadInit.res.steps + (130 * 94 + 1) + blkPorsSignRet.res.steps + 1) := by
      clear * - hcPad_le; omega
    exact le_trans h1 hfuel5_ge_full
  rw [show fuel5 = (((((fuel5 - (blkPorsPadInit.res.steps + cPad + blkPorsSignRet.res.steps + 1)) + 1) +
        blkPorsSignRet.res.steps) + cPad) + blkPorsPadInit.res.steps) by clear * - hfuel5_ge; omega,
    map_execute_steps hblkPI, map_execute_steps hstPad, map_execute_steps hblkRet, map_execute_steps st389]
  simp only [pure_bind]
  let cTot := blkPorsEnter.res.cycles + cyc2 + blkPorsGenDoneCopy.res.cycles + (7 * 144 + 2) +
    blkPorsFoldInit.res.cycles + cyc5 + cTail
  have hcomp_eq : 3 * 65536 + (2 ^ 17 - 1) = FORS_SIGN_COMPRESSIONS := by decide
  have hch_all : (fun exec : Execution =>
      kFn ((((((((((exec.charge 1 0).charge blkPorsSignRet.res.cycles 0).charge cPad 0).charge
        blkPorsPadInit.res.cycles 0).charge cyc5 (2 ^ 17 - 1)).charge blkPorsFoldInit.res.cycles 0).charge
        (7 * 144 + 2) 0).charge blkPorsGenDoneCopy.res.cycles 0).charge cyc2 (3 * 65536)).charge
        blkPorsEnter.res.cycles 0)) =
      (fun exec => kFn (exec.charge cTot FORS_SIGN_COMPRESSIONS)) := by
    funext exec; congr 1; simp only [charge_charge, cTot, cTail]
    exact charge_eq' (by clear * -; omega) (by rw [← hcomp_eq]; clear * -; omega)
  rw [hch_all]
  let forsSig : ForsSig := ⟨fun i => sks (sorted.getD i.val 0), fun j => authList.getD j.val 0#128⟩
  have hEnd_mem_out : ∀ wa : Word, wa.toNat % 8 = 0 →
      (wa.toNat + 8 ≤ 0x94 ∨ (0x3000 ≤ wa.toNat ∧ wa.toNat < 0x4000) ∨ spVal ≤ wa.toNat) →
      sEnd.getMem wa = s.getMem wa := fun wa hwa ha => by
    rw [getMem_setPC]; change st7.getMem wa = s.getMem wa
    rcases ha with h | ⟨h1, h2⟩ | h
    · rw [h7_mem wa hwa (Or.inl (by clear * - h; omega)), h6_fr wa (Or.inl (by clear * - h; omega)),
        h5_mem wa hwa (Or.inl (by clear * - h; omega)), h4_mem_out wa hwa (Or.inl h),
        h2_fr wa (Or.inl (by clear * - h; omega)), h1_frame wa (Or.inl (by clear * - h; omega))]
    · exact h7_mem_hi wa hwa h1 (by clear * - h2 hPB; omega)
    · rw [h7_mem wa hwa (Or.inr (by clear * - h hsp_lo; omega)), h6_fr wa (Or.inr (by clear * - h hsp_lo; omega)),
        h5_mem wa hwa (Or.inr (Or.inr (by clear * - h hsp_lo hPB; omega))), h4_mem_out wa hwa (Or.inr (by clear * - h hsp_lo; omega)),
        h2_fr wa (Or.inr (Or.inr (by clear * - h hsp_lo hPB; omega))), h1_frame wa (Or.inr (Or.inr h))]
  have hEnd_byte_out : ∀ a : Word, OutsidePorsMem spVal a → sEnd.getByte a = s.getByte a := fun a ha => by
    rw [getByte_setPC]; change st7.getByte a = s.getByte a
    rcases ha with h | ⟨h1, h2⟩ | h
    · rw [h7_byte a (Or.inl (by clear * - h; omega)), getByte_eq_of_getMem_eq (h6_fr _ (Or.inl (by rw [alignToDword_toNat]; clear * - h; omega))),
        h5_byte a (Or.inl (by clear * - h; omega))]
      change sM.getByte a = s.getByte a
      rw [hM_fr a (Or.inl (by rw [h3_a0]; exact h))]
      exact getByte_eq_of_getMem_eq ((h2_fr _ (Or.inl (by rw [alignToDword_toNat]; clear * - h; omega))).trans
        (h1_frame _ (Or.inl (by rw [alignToDword_toNat]; clear * - h; omega))))
    · exact getByte_eq_of_getMem_eq (h7_mem_hi _ (by rw [alignToDword_toNat]; omega)
        (by rw [alignToDword_toNat]; clear * - h1; omega) (by rw [alignToDword_toNat]; clear * - h2 hPB; omega))
    · rw [h7_byte a (Or.inr (by clear * - h hsp_lo; omega)), getByte_eq_of_getMem_eq (h6_fr _ (Or.inr (by rw [alignToDword_toNat]; clear * - h hsp_lo; omega))),
        h5_byte a (Or.inr (Or.inr (by clear * - h hsp_lo hPB; omega)))]
      exact getByte_eq_of_getMem_eq ((h4_mem_out _ (by rw [alignToDword_toNat]; omega)
        (Or.inr (by rw [alignToDword_toNat]; clear * - h hsp_lo; omega))).trans
        ((h2_fr _ (Or.inr (Or.inr (by rw [alignToDword_toNat]; clear * - h hsp_lo hPB; omega)))).trans
          (h1_frame _ (Or.inr (Or.inr (by rw [alignToDword_toNat]; clear * - h hsp_al; omega))))))
  have hEnd_fors : ForsSigBytesLoaded forsSig sEnd := by
    apply forsSigBytesLoaded_of_parts forsSig sEnd
    · intro t k hk
      have ht := t.isLt
      have hlt : (BitVec.ofNat 64 (0x94 + 16 * t.val + k)).toNat < 0x124 := by
        rw [toNat_ofNat64_lt (by clear * - ht hk; omega)]; clear * - ht hk; omega
      rw [getByte_setPC]; change st7.getByte _ = _
      rw [h7_byte _ (Or.inl (by clear * - hlt; omega)),
        getByte_eq_of_getMem_eq (h6_fr _ (Or.inl (by rw [alignToDword_toNat]; clear * - hlt; omega))),
        h5_byte _ (Or.inl (by clear * - hlt; omega))]
      exact h4_skVals t k hk
    · intro j k hk
      have hj := j.isLt
      rw [getByte_setPC]; change st7.getByte _ = _
      by_cases hja : j.val < authList.length
      · have hget : authList.getD j.val 0#128 = authList[j.val]'hja := by simp [List.getD_eq_getElem?_getD, hja]
        rw [show forsSig.auth j = authList[j.val]'hja from hget,
          h7_byte _ (Or.inl (by rw [toNat_ofNat64_lt (by clear * - hj hk hMA; omega)]; clear * - hja hk; omega)),
          getByte_eq_of_getMem_eq (h6_fr _ (Or.inl (by rw [alignToDword_toNat, toNat_ofNat64_lt (by clear * - hj hk hMA; omega)]; clear * - hj hk hMA; omega)))]
        exact h5_auth j.val hja k hk
      · have hget : authList.getD j.val 0#128 = 0#128 := by simp [List.getD_eq_getElem?_getD, hja]
        rw [show forsSig.auth j = 0#128 from hget, h7_z j.val (by clear * - hja; omega) hj k hk]
        apply BitVec.eq_of_getLsbD_eq; intro b hb; simp
  exact hcont root forsSig sEnd (fuel5 - (blkPorsPadInit.res.steps + cPad + blkPorsSignRet.res.steps + 1)) cTot
    (Nat.le_sub_of_add_le (le_trans (by clear * - hcPad_le; omega) hfuel5_ge_full))
    (by
      have hc1 : cTot ≤ blkPorsEnter.res.cycles + C_PORS_GEN_MAX 65536 + blkPorsGenDoneCopy.res.cycles + (7 * 144 + 2) +
          blkPorsFoldInit.res.cycles + C_PORS_FOLD_MAX 17 + blkPorsPadInit.res.cycles + (130 * 94 + 1) +
          blkPorsSignRet.res.cycles + 1 := by
        dsimp only [cTot, cTail]
        have h1 := Nat.add_le_add_left hcyc2 blkPorsEnter.res.cycles
        have h2 := Nat.add_le_add h1 hcyc5
        have h3 := Nat.add_le_add h2 hcPad_le
        clear * - hcyc2 hcyc5 hcPad_le; omega
      exact hc1)
    rfl ((getReg_setPC ..).trans rfl) ((getReg_setPC ..).trans rfl)
    ((getReg_setPC ..).trans h8_sp) ((getReg_setPC ..).trans h7_s8)
    ((getReg_setPC ..).trans h8_a0) ((getReg_setPC ..).trans h8_a1)
    ⟨hEnd_mem_out _ (by decide) (Or.inl (by decide)) |>.trans hsk.1,
     hEnd_mem_out _ (by decide) (Or.inl (by decide)) |>.trans hsk.2.1,
     hEnd_mem_out _ (by decide) (Or.inl (by decide)) |>.trans hsk.2.2.1,
     hEnd_mem_out _ (by decide) (Or.inl (by decide)) |>.trans hsk.2.2.2⟩
    hEnd_fors hEnd_byte_out hEnd_mem_out

end ShrincsGolfCandidate.W2.Ref.SignPors

#print axioms ShrincsGolfCandidate.W2.Ref.SignPors.exec_porsSign
