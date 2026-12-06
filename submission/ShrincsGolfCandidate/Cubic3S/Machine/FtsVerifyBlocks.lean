import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.RunChain

/-!
# `Cubic3S` FTS Bottom-Up Verifier Refinement (`FtsVerify.lean`)

Exact `SimRun` refinement for `VR_CODE_fts_ver_all` (`276` insns at `VR_PC_fts_ver_all = 0x1884#64`)
against `ftsVerifyLocal` (definitionally equal to `Cubic3S.Scheme.ftsVerifyM`):
- Terminal `SdT2` (`row 16`, `L = 2`, `CAPS_TERM = (7, 7, 11)`): leaf guard (`thr = 1`) +
  `H_fts_leaf` + edge climb `j = 1, 0` (`thr = 0`).
- `16` identical seedless `L = 3` rows (`s = 15` down to `0`, `PHYS_MID = (7, 7, 7)`):
  `chainNodeOf` everywhere except `(s = 0, j = 0)` which reduces with `merkleNodeOf`.
- Upper `u = 3` Merkle (`row 17`): levels `k = 0, 1` via `hash_pair` + `merkleNodeOf`,
  merged root `(childL, childR)` written to `ADDR_CHILD = 0x1380` via `store_child`,
  and `pos` returned in `tp` (`.x4`).
- Exact oracle block count `c.blocks = 543` (`= FTS_VERIFY_BLOCKS`), `c.calls = 543`,
  and tight RV64 cycle bound `c.cycles ≤ 135000`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.FtsVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire hiding mkQuery packWords unpackWord packWords_toNat unpackWord_packWords
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain

/-! ============================================================================
    1. Local `RODATA` Readers & FTS Codebooks (definitionally aligned with `Codebook`)
    ============================================================================ -/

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
    exact h (off + k) (by unfold RODATA_LEN at *; omega)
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
    · have hi' : 8 * (i / 8) ≤ i ∧ i < 8 * (i / 8) + 8 := by omega
      rw [h0] at hi' ⊢
      simp only [roU64, roU32, roU16, BitVec.getLsbD_append]
      split_ifs <;> first | omega | (congr 1; omega)

theorem roData_getWord32 {s : MachineState} (h : RoDataAt s) (off : Nat)
    (hal : off % 4 = 0) (hlt : off + 4 ≤ RODATA_LEN) :
    s.getWord32 (RODATA_BASE + BitVec.ofNat 64 off) = roU32 off := by
  set a := RODATA_BASE + BitVec.ofNat 64 off
  have ha_toNat : a.toNat = RODATA_LO + off := roData_addr_toNat off (by unfold RODATA_LEN at *; omega)
  set off8 := (off / 8) * 8
  have hoff8_al : off8 % 8 = 0 := by omega
  have hoff8_lt : off8 + 8 ≤ RODATA_LEN := by unfold RODATA_LEN at *; omega
  have hmem := roData_getMem h off8 hoff8_al hoff8_lt
  have halign : alignToDword a = RODATA_BASE + BitVec.ofNat 64 off8 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, ha_toNat, roData_addr_toNat off8 (by unfold RODATA_LEN at *; omega)]
    unfold RODATA_LO; omega
  unfold MachineState.getWord32
  rw [halign, hmem, byteOffset_eq, ha_toNat]
  have hcase : off = off8 ∨ off = off8 + 4 := by omega
  rcases hcase with h0 | h0
  · rw [h0]
    have hbo : (RODATA_LO + off8) % 8 / 4 = 0 := by unfold RODATA_LO; omega
    rw [hbo]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractWord32_getLsbD]; simp only [hi, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add, roU64, BitVec.getLsbD_append, ↓reduceIte]
  · rw [h0]
    have hbo : (RODATA_LO + (off8 + 4)) % 8 / 4 = 1 := by unfold RODATA_LO; omega
    rw [hbo]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractWord32_getLsbD]
    simp only [hi, decide_true, Bool.true_and, Nat.one_mul, roU64, BitVec.getLsbD_append]
    have hnot : ¬ (32 + i < 32) := by omega
    simp [hnot, show 32 + i - 32 = i by omega]

abbrev Cw3 := Fin 3 → Nat

def enumCw3 (c0 c1 c2 w : Nat) : List (Nat × Nat × Nat) :=
  (List.range (c0 + 1)).flatMap fun d0 =>
    (List.range (c1 + 1)).flatMap fun d1 =>
      if d0 + d1 ≤ w ∧ w - (d0 + d1) ≤ c2 then [(d0, d1, w - (d0 + d1))] else []

def cbMidList  : List (Nat × Nat × Nat) := enumCw3 CAPS_MID_0 CAPS_MID_1 CAPS_MID_2 W_MID
def cbTermList : List (Nat × Nat × Nat) := enumCw3 CAPS_TERM_0 CAPS_TERM_1 CAPS_TERM_2 W_TERM

theorem cbMidList_length  : cbMidList.length = N_MID   := by decide
theorem cbTermList_length : cbTermList.length = N_TERM := by decide

def tupleToCw3 (t : Nat × Nat × Nat) : Cw3
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2

def decodeMidCw (r : Fin N_MID) : Cw3 :=
  tupleToCw3 (cbMidList.get ⟨r.val, by rw [cbMidList_length]; exact r.isLt⟩)

def decodeTermCw (r : Fin N_TERM) : Cw3 :=
  tupleToCw3 (cbTermList.get ⟨r.val, by rw [cbTermList_length]; exact r.isLt⟩)

def packCw3 (c : Cw3) : BitVec 32 :=
  BitVec.ofNat 32 (c 0 + c 1 * 2 ^ 8 + c 2 * 2 ^ 16)

set_option maxRecDepth 200000 in
theorem roU32_cbMid (r : Fin N_MID) :
    roU32 (4 * r.val) = packCw3 (decodeMidCw r) := by
  fin_cases r <;> decide

set_option maxRecDepth 200000 in
theorem roU32_cbTerm (r : Fin N_TERM) :
    roU32 (160 + 4 * r.val) = packCw3 (decodeTermCw r) := by
  fin_cases r <;> decide

theorem decodeMidCw_bounds (r : Fin N_MID) :
    decodeMidCw r 0 ≤ CAPS_MID_0 ∧ decodeMidCw r 1 ≤ CAPS_MID_1 ∧
    decodeMidCw r 2 ≤ CAPS_MID_2 ∧ decodeMidCw r 0 + decodeMidCw r 1 + decodeMidCw r 2 = W_MID := by
  revert r; decide

theorem decodeTermCw_bounds (r : Fin N_TERM) :
    decodeTermCw r 0 ≤ CAPS_TERM_0 ∧ decodeTermCw r 1 ≤ CAPS_TERM_1 ∧
    decodeTermCw r 2 ≤ CAPS_TERM_2 ∧ decodeTermCw r 0 + decodeTermCw r 1 + decodeTermCw r 2 = W_TERM := by
  revert r; decide

/-! ============================================================================
    2. Local Ideal FTS Verifier Spec (`rfl`-aligned with `Scheme.ftsVerifyM`)
    ============================================================================ -/

def ftsGuardRed (isTermLeaf : Bool) (st : Nat) (ans : BitVec 256) : Node :=
  if isTermLeaf ∧ st = 0 then step1NodeOf ans else chainNodeOf ans

def ftsGuardChainM (pos s j who idx : Nat) (isTermLeaf : Bool) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← HashSpec.query (wireFtsGuard pos s j who idx start nd)
      ftsGuardChainM pos s j who idx isTermLeaf (start + 1) steps (ftsGuardRed isTermLeaf start ans)

def ftsMidStep (path53 : Nat) (s : Nat) : Nat × Nat :=
  let curP := path53 / 2 ^ (2 + 3 * (15 - s))
  (curP % 8, (curP / 8) % W_FULL)

def ftsVerifyMidLocal (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID) (p : ParsedSig) :
    Nat → Node → OracleComp HashSpec Node
  | 0, cur => pure cur
  | rem + 1, cur => do
      let s := rem
      let step := 15 - s
      let (leaf, who) := ftsMidStep path53 s
      let cw := if hs : s < R_MID then decodeMidCw (midRanks ⟨s, hs⟩) else decodeMidCw ⟨0, by decide⟩
      let cbase := 2 + 3 * step
      let slot (off : Nat) : Node := if h : cbase + off < CHAIN_SLOTS then p.chains ⟨cbase + off, h⟩ else 0
      let cur2 ← ftsGuardChainM pos s 2 who leaf false 0 PHYS_MID_2 cur
      let sib2 ← ftsGuardChainM pos s 2 who (leaf ^^^ 1) false (PHYS_MID_2 - cw 2) (cw 2) (slot 0)
      let (l2, r2) := if leaf % 2 = 0 then (cur2, sib2) else (sib2, cur2)
      let cur ← pure (chainNodeOf (← HashSpec.query (wireFtsNode pos s 2 who (leaf / 2) l2 r2)))
      let i1 := leaf / 2
      let cur1 ← ftsGuardChainM pos s 1 who i1 false 0 PHYS_MID_1 cur
      let sib1 ← ftsGuardChainM pos s 1 who (i1 ^^^ 1) false (PHYS_MID_1 - cw 1) (cw 1) (slot 1)
      let (l1, r1) := if i1 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
      let cur ← pure (chainNodeOf (← HashSpec.query (wireFtsNode pos s 1 who (i1 / 2) l1 r1)))
      let i0 := i1 / 2
      let cur0 ← ftsGuardChainM pos s 0 who i0 false 0 PHYS_MID_0 cur
      let sib0 ← ftsGuardChainM pos s 0 who (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
      let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
      let ans0 ← HashSpec.query (wireFtsNode pos s 0 who 0 l0 r0)
      let nxt := if s = 0 then merkleNodeOf ans0 else chainNodeOf ans0
      ftsVerifyMidLocal pos path53 midRanks p rem nxt

def ftsVerifyLocal (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID) (termRank : Fin N_TERM)
    (p : ParsedSig) : OracleComp HashSpec (Node × Node) := do
  let x15 := path53 % 4
  let who15 := (path53 / 4) % W_FULL
  let cwT := decodeTermCw termRank
  let gtop ← ftsGuardChainM pos S_TERM 2 who15 x15 true (CAPS_TERM_2 - cwT 2) (cwT 2) (p.step1 ⟨4, by decide⟩)
  let cur := chainNodeOf (← HashSpec.query (wireFtsLeaf pos who15 x15 gtop))
  let cur1 ← ftsGuardChainM pos S_TERM 1 who15 x15 false 0 CAPS_TERM_1 cur
  let sib1 ← ftsGuardChainM pos S_TERM 1 who15 (x15 ^^^ 1) false (CAPS_TERM_1 - cwT 1) (cwT 1) (p.chains ⟨0, by decide⟩)
  let (l1, r1) := if x15 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
  let cur := chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 1 who15 (x15 / 2) l1 r1))
  let i0 := x15 / 2
  let cur0 ← ftsGuardChainM pos S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur
  let sib0 ← ftsGuardChainM pos S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
  let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
  let cur := chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 0 l0 r0))
  let cur ← ftsVerifyMidLocal pos path53 midRanks p R_MID cur
  let u0 := path53 / 2 ^ 50
  let s0 := p.merkle ⟨0, by decide⟩
  let (ul0, ur0) := if u0 % 2 = 0 then (cur, s0) else (s0, cur)
  let cur := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 0 0 (u0 / 2) ul0 ur0))
  let s1 := p.merkle ⟨1, by decide⟩
  let (ul1, ur1) := if (u0 / 2) % 2 = 0 then (cur, s1) else (s1, cur)
  let cur := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 1 0 (u0 / 4) ul1 ur1))
  let s2 := p.merkle ⟨2, by decide⟩
  pure (if (u0 / 4) % 2 = 0 then (cur, s2) else (s2, cur))

def w0FtsGuard (s j who idx : Nat) : Nat :=
  TAG_FTS_GUARD + s * 2 ^ 8 + j * 2 ^ 13 + who * 2 ^ 16 + idx * 2 ^ 26

def w0FtsNode (s j who pidx : Nat) : Nat :=
  TAG_FTS_NODE + s * 2 ^ 8 + j * 2 ^ 13 + who * 2 ^ 24 + pidx * 2 ^ 36

theorem chainComp_eq_ftsGuardChainM (pos s j who idx : Nat) (isTermLeaf : Bool) :
    ∀ start steps nd,
      chainComp (w0FtsGuard s j who idx) pos (if isTermLeaf then 1 else 0) start steps nd =
      ftsGuardChainM pos s j who idx isTermLeaf start steps nd := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _; rfl
  | succ steps ih =>
    intro nd
    simp only [chainComp, ftsGuardChainM]
    have hq : ∀ (hp : 1 ≤ 1), mkQuery 1 hp (fun k =>
        match k with
        | 0 => BitVec.ofNat 64 (w0FtsGuard s j who idx + start * 2 ^ 32 + nodeHiBit nd * 2 ^ 40)
        | 1 => BitVec.ofNat 64 pos
        | 2 => nodeLo0 nd
        | 3 => nodeLo1 nd
        | _ => 0) = wireFtsGuard pos s j who idx start nd := by
      intro hp
      apply mkQuery_congr; intro k _
      rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega with
        rfl | rfl | rfl | rfl | hk
      · simp only [w0FtsGuard]
      · rfl
      · rfl
      · rfl
      · rfl
    refine congr (congrArg Bind.bind (congrArg (fun q => liftM (OracleSpec.query q)) (hq _)))
      (funext fun ans => ?_)
    have hred : (if start < (if isTermLeaf then 1 else 0) then step1NodeOf ans else chainNodeOf ans) =
        ftsGuardRed isTermLeaf start ans := by
      unfold ftsGuardRed
      cases isTermLeaf
      · simp
      · by_cases hs : start = 0 <;> simp [hs]
    rw [hred]
    exact ih (start + 1) _

theorem pairQuery_eq_wireFtsNode (pos s j who pidx : Nat) (lt rt : Node) :
    pairQuery (w0FtsNode s j who pidx) pos lt rt = wireFtsNode pos s j who pidx lt rt := by
  apply mkQuery_congr; intro k _
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | hk
  · simp only [w0FtsNode]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-! ============================================================================
    3. State Predicates & General BitVec / Frame Helpers
    ============================================================================ -/

def DigFtsAt (s : MachineState) (pos path53 : Nat) : Prop :=
  pos < 2 ^ 37 ∧ path53 < 2 ^ 53 ∧
  s.getMem ADDR_DIG >>> 27 = BitVec.ofNat 64 pos ∧
  (s.getMem (ADDR_DIG + 8#64) <<< 11) >>> 11 = BitVec.ofNat 64 path53

theorem DigFtsAt.of_words (s : MachineState) (w0 w1 : BitVec 64)
    (hw0 : s.getMem ADDR_DIG = w0) (hw1 : s.getMem (ADDR_DIG + 8#64) = w1) :
    DigFtsAt s (w0.toNat / 2 ^ 27) (w1.toNat % 2 ^ 53) := by
  refine ⟨by have := w0.isLt; omega, Nat.mod_lt _ (by decide), ?_, ?_⟩
  · rw [hw0]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := w0.isLt; omega)]
  · rw [hw1]; apply BitVec.eq_of_toNat_eq
    have hmod : w1.toNat % 2 ^ 53 < 2 ^ 64 :=
      lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod, Nat.shiftRight_eq_div_pow]
    have h64 : (2 : Nat) ^ 64 = 2 ^ 53 * 2 ^ 11 := by decide
    have hm : (w1.toNat * 2 ^ 11) % 2 ^ 64 = (w1.toNat % 2 ^ 53) * 2 ^ 11 := by
      rw [h64, Nat.mul_mod_mul_right]
    rw [hm, Nat.mul_div_cancel _ (by decide)]

def FtsRanksAt (s : MachineState) (midRanks : Fin R_MID → Fin N_MID) (termRank : Fin N_TERM) : Prop :=
  (∀ r : Fin R_MID, s.getByte (ADDR_RANKS + BitVec.ofNat 64 r.val) = BitVec.ofNat 8 (midRanks r).val) ∧
  s.getByte (ADDR_RANKS + 16#64) = BitVec.ofNat 8 termRank.val

def FtsNarrAt (s : MachineState) (p : ParsedSig) : Prop :=
  NarrAt s 4 (p.step1 ⟨4, by decide⟩) ∧
  (∀ i : Fin 50, NarrAt s (5 + i.val) (p.chains ⟨i.val, by unfold CHAIN_SLOTS; omega⟩)) ∧
  (∀ i : Fin 3, NarrAt s (137 + i.val) (p.merkle ⟨i.val, by unfold MERKLE_SLOTS; omega⟩))

def ftsMemRanges (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (sp.toNat - 64, sp.toNat)]

def ftsWorkRanges : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0)]

def ftsVerClob : List Reg :=
  [.x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

def FtsSavedFrame (s u : MachineState) (sp : Word) : Prop :=
  let sp' := sp + 0xffffffffffffffc0#64
  u.getReg .x2 = sp' ∧
  u.getMem sp' = s.getReg .x1 ∧
  u.getMem (sp' + 8#64) = s.getReg .x8 ∧
  u.getMem (sp' + 16#64) = s.getReg .x9 ∧
  u.getMem (sp' + 24#64) = s.getReg .x18 ∧
  u.getMem (sp' + 32#64) = s.getReg .x19 ∧
  u.getMem (sp' + 40#64) = s.getReg .x20 ∧
  u.getMem (sp' + 48#64) = s.getReg .x21

theorem memEqOutside_mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (hsub : ∀ x ∈ r₁, ∃ y ∈ r₂, y.1 ≤ x.1 ∧ x.2 ≤ y.2) (h : MemEqOutside r₁ s t) :
    MemEqOutside r₂ s t := by
  intro a ha
  apply h a
  intro x hx
  obtain ⟨y, hy, hlo, hhi⟩ := hsub x hx
  have := ha y hy
  omega

theorem memEqOutside_work_to_fts {sp : Word} {s t : MachineState}
    (h : MemEqOutside ftsWorkRanges s t) : MemEqOutside (ftsMemRanges sp) s t :=
  memEqOutside_mono (fun x hx => by
    simp only [ftsWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨(0x1000, 0x1040), by simp [ftsMemRanges], le_rfl, le_rfl⟩
    · exact ⟨(0x1200, 0x1220), by simp [ftsMemRanges], le_rfl, le_rfl⟩
    · exact ⟨(0x1380, 0x13C0), by simp [ftsMemRanges], le_rfl, le_rfl⟩) h

theorem memEqOutside_buf_to_work {s t : MachineState}
    (h : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t) : MemEqOutside ftsWorkRanges s t :=
  memEqOutside_mono (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨(0x1000, 0x1040), by simp [ftsWorkRanges], le_rfl, le_rfl⟩
    · exact ⟨(0x1200, 0x1220), by simp [ftsWorkRanges], le_rfl, le_rfl⟩) h

theorem memEqOutside_child_to_work {s t : MachineState}
    (h : MemEqOutside [(0x1380, 0x13C0)] s t) : MemEqOutside ftsWorkRanges s t :=
  memEqOutside_mono (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact ⟨(0x1380, 0x13C0), by simp [ftsWorkRanges], le_rfl, le_rfl⟩) h

theorem roData_of_work {s t : MachineState} (hro : RoDataAt s)
    (hm : MemEqOutside ftsWorkRanges s t) : RoDataAt t :=
  hro.of_memEqOutside hm (fun rng hrng => by
    simp only [ftsWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> (unfold RODATA_LO; omega))

theorem ranks_of_work {s t : MachineState} {mr : Fin R_MID → Fin N_MID} {tr : Fin N_TERM}
    (hr : FtsRanksAt s mr tr) (hm : MemEqOutside ftsWorkRanges s t) : FtsRanksAt t mr tr := by
  have hget : ∀ b : Nat, b < 17 → t.getByte (ADDR_RANKS + BitVec.ofNat 64 b) = s.getByte (ADDR_RANKS + BitVec.ofNat 64 b) := by
    intro b hb
    apply hm.getByte
    · intro rng hrng
      simp only [ftsWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> decide
    intro rng hrng
    have h1 : (ADDR_RANKS : Word).toNat = 0x1280 := rfl
    have hto : (ADDR_RANKS + BitVec.ofNat 64 b).toNat = 0x1280 + b := by
      rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega)]
    simp only [ftsWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> omega
  refine ⟨fun r => ?_, ?_⟩
  · rw [hget r.val (by have := r.isLt; unfold R_MID at *; omega)]; exact hr.1 r
  · simpa using (hget 16 (by decide)).trans hr.2

theorem narr_of_work {s t : MachineState} {p : ParsedSig}
    (hn : FtsNarrAt s p) (hm : MemEqOutside ftsWorkRanges s t) : FtsNarrAt t p := by
  have hslot : ∀ idx (hidx : idx < 180) (nd : Node), NarrAt s idx nd → NarrAt t idx nd := by
    intro idx hidx nd hnd
    have ha : ∀ off : Nat, off ≤ 16 →
        t.getMem (narrAddr idx + BitVec.ofNat 64 off) =
        s.getMem (narrAddr idx + BitVec.ofNat 64 off) := by
      intro off hoff
      apply hm
      intro rng hrng
      have hge : (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
        simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [ftsWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> omega
    exact ⟨by simpa only [BitVec.add_zero] using (ha 0 (by decide)).trans (by simpa only [BitVec.add_zero] using hnd.1),
           (ha 8 (by decide)).trans hnd.2.1,
           (ha 16 (by decide)).trans hnd.2.2⟩
  exact ⟨hslot 4 (by decide) _ hn.1,
         fun i => hslot (5 + i.val) (by omega) _ (hn.2.1 i),
         fun i => hslot (137 + i.val) (by omega) _ (hn.2.2 i)⟩

theorem spSub64_off_toNat {sp : Word} (hsp : 0x10000 + 64 ≤ sp.toNat) (off : Nat) (hoff : off ≤ 56) :
    ((sp + 0xffffffffffffffc0#64) + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off := by
  have h1 : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp + 0xffffffffffffffc0#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_add]
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have hval : (0xffffffffffffffc0#64 : Word).toNat = 18446744073709551552 := rfl
    rw [hval]
    omega
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem savedFrame_of_work {s u v : MachineState} {sp : Word}
    (hsp : 0x10000 + 64 ≤ sp.toNat)
    (hf : FtsSavedFrame s u sp) (hreg2 : v.getReg .x2 = u.getReg .x2)
    (hm : MemEqOutside ftsWorkRanges u v) : FtsSavedFrame s v sp := by
  have hge : ∀ off : Nat, off ≤ 56 →
      v.getMem (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off) =
      u.getMem (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    apply hm
    intro rng hrng
    have hto := spSub64_off_toNat hsp off hoff
    simp only [ftsWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> omega
  refine ⟨hreg2.trans hf.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [BitVec.add_zero] using (hge 0 (by decide)).trans (by simpa only [BitVec.add_zero] using hf.2.1)
  · exact (hge 8 (by decide)).trans hf.2.2.1
  · exact (hge 16 (by decide)).trans hf.2.2.2.1
  · exact (hge 24 (by decide)).trans hf.2.2.2.2.1
  · exact (hge 32 (by decide)).trans hf.2.2.2.2.2.1
  · exact (hge 40 (by decide)).trans hf.2.2.2.2.2.2.1
  · exact (hge 48 (by decide)).trans hf.2.2.2.2.2.2.2

theorem writeHash_memEqOutside (s : MachineState) (ans : BitVec 256)
    (h12 : s.getReg .x12 = ADDR_HOUT) :
    MemEqOutside ftsWorkRanges s (writeHash s ans) := by
  intro a ha
  apply writeHash_getMem_ne s ans a
  all_goals
    have hdisj := ha (0x1200, 0x1220) (by simp [ftsWorkRanges])
    rw [h12, ADDR_HOUT]
    intro heq
    have h := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    omega

theorem bv_shr_ofNat {n k : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv_and_mask_ofNat {n m k : Nat} (hn : n < 2 ^ 64) (hm : m = 2 ^ k - 1) (hk : k ≤ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 m = BitVec.ofNat 64 (n % 2 ^ k) := by
  subst hm
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn]
  have hlt : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt n (by positivity)) (Nat.pow_le_pow_right (by decide) hk))]

theorem bv_xor_one_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by decide)]
  have hlt : n ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow hn (by decide : 1 < 2 ^ 64)
  exact (Nat.mod_eq_of_lt hlt).symm

theorem packCw3_zeroExtend (cw : Cw3) (h0 : cw 0 ≤ 12) (h1 : cw 1 ≤ 12) (h2 : cw 2 ≤ 12) :
    (packCw3 cw).zeroExtend 64 = BitVec.ofNat 64 (cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16) := by
  have hlt32 : cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16 < 2 ^ 32 := by omega
  apply BitVec.eq_of_toNat_eq
  unfold packCw3
  change (BitVec.setWidth 64 _).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
    Nat.mod_eq_of_lt (by omega)]

theorem cw3_byte_extract (cw : Cw3) (h0 : cw 0 ≤ 12) (h1 : cw 1 ≤ 12) (h2 : cw 2 ≤ 12)
    (j : Nat) (hj : j < 3) :
    ((BitVec.ofNat 64 (cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16)) >>> ((BitVec.ofNat 64 j <<< 3).toNat % 64)) &&& 0xff#64 =
    BitVec.ofNat 64 (cw ⟨j, hj⟩) := by
  have hlt0 : cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16 < 2 ^ 64 := by omega
  have hpow8 : (2 : Nat) ^ 8 = 256 := rfl
  have hpow8 : (2 : Nat) ^ 8 = 256 := rfl
  have hpow16 : (2 : Nat) ^ 16 = 65536 := rfl
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · change (BitVec.ofNat 64 _ >>> 0) &&& 0xff#64 = _
    rw [bv_shr_ofNat hlt0, Nat.pow_zero, Nat.div_one,
      bv_and_mask_ofNat hlt0 (k := 8) (by decide) (by decide),
      show (⟨0, hj⟩ : Fin 3) = 0 from Fin.ext rfl]
    congr 1; omega
  · change (BitVec.ofNat 64 _ >>> 8) &&& 0xff#64 = _
    have hlt1 : (cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16) / 2 ^ 8 < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hlt0
    rw [bv_shr_ofNat hlt0,
      bv_and_mask_ofNat hlt1 (k := 8) (by decide) (by decide),
      show (⟨1, hj⟩ : Fin 3) = 1 from Fin.ext rfl, hpow8, hpow16]
    congr 1; omega
  · change (BitVec.ofNat 64 _ >>> 16) &&& 0xff#64 = _
    have hlt2 : (cw 0 + cw 1 * 2 ^ 8 + cw 2 * 2 ^ 16) / 2 ^ 16 < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hlt0
    rw [bv_shr_ofNat hlt0,
      bv_and_mask_ofNat hlt2 (k := 8) (by decide) (by decide),
      show (⟨2, hj⟩ : Fin 3) = 2 from Fin.ext rfl, hpow8, hpow16]
    congr 1; omega

theorem w0FtsGuard_bv (s j who idx : Nat)
    (hs : s < 32) (hj : j < 8) (hwho : who < 512) (hidx : idx < 8) :
    (((((BitVec.ofNat 64 TAG_FTS_GUARD) ||| (BitVec.ofNat 64 s <<< 8)) |||
      (BitVec.ofNat 64 j <<< 13)) ||| (BitVec.ofNat 64 who <<< 16)) |||
      (BitVec.ofNat 64 idx <<< 26)) =
    BitVec.ofNat 64 (w0FtsGuard s j who idx) := by
  unfold w0FtsGuard; unfold TAG_FTS_GUARD
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp13 : (2 : Nat) ^ 13 = 8192 := rfl
  have hp16 : (2 : Nat) ^ 16 = 65536 := rfl
  have hp26 : (2 : Nat) ^ 26 = 67108864 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]

theorem w0FtsNode_bv (s j who pidx : Nat)
    (hs : s < 32) (hj : j < 8) (hwho : who < 512) (hpidx : pidx < 8) :
    (((((BitVec.ofNat 64 TAG_FTS_NODE) ||| (BitVec.ofNat 64 s <<< 8)) |||
      (BitVec.ofNat 64 j <<< 13)) ||| (BitVec.ofNat 64 who <<< 24)) |||
      (BitVec.ofNat 64 pidx <<< 36)) =
    BitVec.ofNat 64 (w0FtsNode s j who pidx) := by
  unfold w0FtsNode; unfold TAG_FTS_NODE
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp13 : (2 : Nat) ^ 13 = 8192 := rfl
  have hp24 : (2 : Nat) ^ 24 = 16777216 := rfl
  have hp36 : (2 : Nat) ^ 36 = 68719476736 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]

theorem w0FtsLeaf_bv (who leaf : Nat) (nd : Node)
    (hwho : who < 512) (hleaf : leaf < 4) :
    ((((BitVec.ofNat 64 TAG_FTS_LEAF) ||| (BitVec.ofNat 64 who <<< 8)) |||
      (BitVec.ofNat 64 leaf <<< 20)) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< 40)) =
    BitVec.ofNat 64 (TAG_FTS_LEAF + who * 2 ^ 8 + leaf * 2 ^ 20 + nodeHiBit nd * 2 ^ 40) := by
  have hb : nodeHiBit nd < 2 := by unfold nodeHiBit; split_ifs <;> omega
  unfold TAG_FTS_LEAF
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp20 : (2 : Nat) ^ 20 = 1048576 := rfl
  have hp40 : (2 : Nat) ^ 40 = 1099511627776 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]

theorem bge_zero_sub_one_true {n : Nat} (hn : 1 ≤ n) (hn16 : n < 16) :
    (!BitVec.slt (BitVec.ofNat 64 n + 0xffffffffffffffff#64) 0#64) = true := by
  rcases show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ============================================================================
    4. Concrete-PC Code Slices, `shrincs_block`s, and `jal` Call Helpers
    ============================================================================ -/

def ftsVerAllWords : List (BitVec 32) :=
  [0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x000012b7#32, 0x24028293#32, 0x0002b203#32, 0x01b25213#32, 0x0082bb83#32, 0x00bb9b93#32, 0x00bbdb93#32, 0x003bf413#32, 0x002bdb93#32, 0x1ffbf493#32, 0x000012b7#32, 0x28028293#32, 0x0102c283#32, 0x00229293#32, 0x01000337#32, 0xe1030313#32, 0x006282b3#32, 0x0002e903#32, 0x00400513#32, 0x9e9ff0ef#32, 0x01095693#32, 0x0ff6f693#32, 0x00b00613#32, 0x40d60633#32, 0x00005537#32, 0x00350513#32, 0x01049293#32, 0x00556533#32, 0x01a41293#32, 0x00556533#32, 0x00020593#32, 0x00100893#32, 0x8a9ff0ef#32, 0x00001337#32, 0x00500293#32, 0x00849393#32, 0x0072e2b3#32, 0x01441393#32, 0x0072e2b3#32, 0x02881393#32, 0x0072e2b3#32, 0x00533023#32, 0x00433423#32, 0x00e33823#32, 0x00f33c23#32, 0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00030513#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000293#32, 0x00000073#32, 0x07900513#32, 0x08600593#32, 0x809ff0ef#32, 0x00100993#32, 0x00700d93#32, 0x00001537#32, 0x00350513#32, 0x00d99293#32, 0x00556533#32, 0x01049293#32, 0x00556533#32, 0x01a41293#32, 0x00556533#32, 0x00020593#32, 0x00000613#32, 0x000d8693#32, 0x00000893#32, 0x809ff0ef#32, 0x00070c13#32, 0x00078c93#32, 0x00080d13#32, 0x00600513#32, 0x41350533#32, 0x8fdff0ef#32, 0x00399293#32, 0x005956b3#32, 0x0ff6f693#32, 0x40dd8633#32, 0x00144313#32, 0x00001537#32, 0x00350513#32, 0x00d99293#32, 0x00556533#32, 0x01049293#32, 0x00556533#32, 0x01a31293#32, 0x00556533#32, 0x00020593#32, 0x00000893#32, 0xfb0ff0ef#32, 0x00147293#32, 0x02029063#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32, 0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x0100006f#32, 0x000c0e13#32, 0x000c8e93#32, 0x000d0f13#32, 0x00145413#32, 0x00001537#32, 0x00450513#32, 0x00d99293#32, 0x00556533#32, 0x01849293#32, 0x00556533#32, 0x02441293#32, 0x00556533#32, 0x00020593#32, 0x811ff0ef#32, 0x07900513#32, 0x08600593#32, 0xf0cff0ef#32, 0x00098663#32, 0xfff98993#32, 0xf01ff06f#32, 0x00f00a13#32, 0x00700a93#32, 0x007bf413#32, 0x003bdb93#32, 0x1ffbf493#32, 0x000012b7#32, 0x28028293#32, 0x014282b3#32, 0x0002c283#32, 0x00229293#32, 0x01000337#32, 0xd7030313#32, 0x006282b3#32, 0x0002e903#32, 0x00200993#32, 0x00700d93#32, 0x00300513#32, 0x008a1293#32, 0x00556533#32, 0x00d99293#32, 0x00556533#32, 0x01049293#32, 0x00556533#32, 0x01a41293#32, 0x00556533#32, 0x00020593#32, 0x00000613#32, 0x000d8693#32, 0x00000893#32, 0xec4ff0ef#32, 0x00070c13#32, 0x00078c93#32, 0x00080d13#32, 0x000a8513#32, 0xfbcff0ef#32, 0x001a8a93#32, 0x00399293#32, 0x005956b3#32, 0x0ff6f693#32, 0x40dd8633#32, 0x00144313#32, 0x00300513#32, 0x008a1293#32, 0x00556533#32, 0x00d99293#32, 0x00556533#32, 0x01049293#32, 0x00556533#32, 0x01a31293#32, 0x00556533#32, 0x00020593#32, 0x00000893#32, 0xe68ff0ef#32, 0x00147293#32, 0x02029063#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32, 0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x0100006f#32, 0x000c0e13#32, 0x000c8e93#32, 0x000d0f13#32, 0x00145413#32, 0x00400513#32, 0x008a1293#32, 0x00556533#32, 0x00d99293#32, 0x00556533#32, 0x01849293#32, 0x00556533#32, 0x02441293#32, 0x00556533#32, 0x00020593#32, 0xec4ff0ef#32, 0x08600593#32, 0x00098a63#32, 0x07900513#32, 0xdbcff0ef#32, 0xfff98993#32, 0xef5ff06f#32, 0x07900513#32, 0x000a1463#32, 0x07800513#32, 0xda4ff0ef#32, 0xfffa0a13#32, 0xea0a54e3#32, 0x00000993#32, 0x00070c13#32, 0x00078c93#32, 0x00080d13#32, 0x08998513#32, 0xeccff0ef#32, 0x001bf293#32, 0x02029063#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32, 0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x0100006f#32, 0x000c0e13#32, 0x000c8e93#32, 0x000d0f13#32, 0x001bdb93#32, 0x00001537#32, 0x10450513#32, 0x00d99293#32, 0x00556533#32, 0x024b9293#32, 0x00556533#32, 0x00020593#32, 0xe28ff0ef#32, 0x07800513#32, 0x08600593#32, 0xd24ff0ef#32, 0x00198993#32, 0x00200293#32, 0xf859e2e3#32, 0x00070c13#32, 0x00078c93#32, 0x00080d13#32, 0x08b00513#32, 0xe4cff0ef#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32, 0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x001bf513#32, 0xe68ff0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32]

set_option maxRecDepth 200000 in
theorem VR_CODE_fts_ver_all_eq : VR_CODE_fts_ver_all = ftsVerAllWords := by decide

theorem codeAt_fts : CodeAt verifyImage VR_PC_fts_ver_all ftsVerAllWords := by
  rw [← VR_CODE_fts_ver_all_eq]; exact codeAt_VR_fts_ver_all

def fvCode (lo len : Nat) : List (BitVec 32) := (ftsVerAllWords.drop lo).take len

theorem word_add_eq_iff (sp c1 c2 : Word) : (sp + c1 = sp + c2) ↔ (c1 = c2) :=
  ⟨fun h => by simpa [BitVec.add_comm, BitVec.add_sub_cancel] using congrArg (· - sp) h, fun h => h ▸ rfl⟩

set_option maxRecDepth 200000 in
theorem fv_len_w : ftsVerAllWords.length = 276 := rfl

theorem fv_code_sub {lo len : Nat} (h : lo + len ≤ 276) :
    CodeAt verifyImage (0x1884#64 + BitVec.ofNat 64 (4 * lo)) (fvCode lo len) := by
  have hlen : lo + len ≤ ftsVerAllWords.length := by rw [fv_len_w]; exact h
  exact CodeAt.sub codeAt_fts lo len hlen

theorem ret_pc_even (idx : Nat) :
    ((0x1884#64 + BitVec.ofNat 64 (4 * idx)) + 4#64) &&& ~~~1#64 =
    (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + 4#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases i with
  | zero =>
    have h1 : (1#64 : Word).getLsbD 0 = true := rfl
    have h0 : ((0x1884#64 + BitVec.ofNat 64 (4 * idx)) + 4#64).getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero,
        BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        decide_eq_false_iff_not]
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      omega
    rw [h1, h0]; rfl
  | succ k =>
    have hb : (1#64 : Word).getLsbD (k + 1) = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)),
        Bool.and_false]
    simp only [hb, Bool.not_false, Bool.and_true, hi, decide_true]

theorem jal_step {idx : Nat} {w : BitVec 32} {off : BitVec 21} {tgt : Word}
    (hw : ftsVerAllWords[idx]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = 0x1884#64 + BitVec.ofNat 64 (4 * idx))
    (htgt : (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = tgt) :
    Steps verifyImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC tgt) := by
  have hf : fetch verifyImage s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at codeAt_fts idx w hw s (by simpa [VR_PC_fts_ver_all] using hpc), hd]
  have := Steps.of_jal_ra hf
  simpa [hpc, htgt] using this

theorem call_readNarr {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hw : ftsVerAllWords[idx]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = VR_PC_read_narr)
    (s : MachineState) (hpc : s.pc = 0x1884#64 + BitVec.ofNat 64 (4 * idx))
    (ni : Nat) (hni : ni < 180) (nd : Node) (hna : NarrAt s ni nd)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ni) :
    ∃ t : MachineState,
      Steps verifyImage s 8 8 t ∧
      t.pc = (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + 4#64 ∧
      t.getReg .x14 = nodeLo0 nd ∧
      t.getReg .x15 = nodeLo1 nd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x1 :: readNarrClob) s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have h1 := jal_step hw hd s hpc htgt
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC VR_PC_read_narr with hs1
  have hs1pc : s1.pc = VR_PC_read_narr := rfl
  have hs1a0 : s1.getReg .x10 = BitVec.ofNat 64 ni := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0]
  obtain ⟨t, h2, htpc, h14, h15, h16, hregs2, hmem2⟩ :=
    readNarr_spec codeAt_VR_read_narr s1 hs1pc ni hni hs1a0
  refine ⟨t, h1.trans h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htpc, hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    exact ret_pc_even idx
  · simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using h14.trans hna.1
  · simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using h15.trans hna.2.1
  · simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using h16.trans hna.2.2
  · have hr1 : RegsPreserved (.x1 :: readNarrClob) s s1 :=
      (setReg_regsPreserved (clob := .x1 :: readNarrClob) (by decide) s _).trans
        (setPC_regsPreserved [] _ _) (by decide) (by decide)
    exact hr1.trans hregs2 (by decide) (fun r hr => List.mem_cons_of_mem _ hr)
  · intro a; simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using hmem2 a

theorem call_houtRed_chain {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hw : ftsVerAllWords[idx]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = VR_PC_hout_red)
    (s : MachineState) (hpc : s.pc = 0x1884#64 + BitVec.ofNat 64 (4 * idx))
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (ha0 : s.getReg .x10 = 121#64) (ha1 : s.getReg .x11 = 134#64) :
    ∃ t : MachineState,
      Steps verifyImage s 16 19 t ∧
      t.pc = (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + 4#64 ∧
      t.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      RegsPreserved (.x1 :: houtRedClob) s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have h1 := jal_step hw hd s hpc htgt
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC VR_PC_hout_red with hs1
  obtain ⟨t, h2, htpc, h14, h15, h16, hregs2, hmem2⟩ :=
    houtRed_chain_spec codeAt_VR_hout_red s1 rfl ans
      (by simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using hm0)
      (by simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using hm8)
      (by simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using hm16)
      (by rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x11 _ (by decide), ha1])
  refine ⟨t, h1.trans h2, ?_, h14, h15, h16, ?_, ?_⟩
  · rw [htpc, hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    exact ret_pc_even idx
  · have hr1 : RegsPreserved (.x1 :: houtRedClob) s s1 :=
      (setReg_regsPreserved (clob := .x1 :: houtRedClob) (by decide) s _).trans
        (setPC_regsPreserved [] _ _) (by decide) (by decide)
    exact hr1.trans hregs2 (by decide) (fun r hr => List.mem_cons_of_mem _ hr)
  · intro a; simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using hmem2 a

theorem call_houtRed_merkle {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hw : ftsVerAllWords[idx]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = VR_PC_hout_red)
    (s : MachineState) (hpc : s.pc = 0x1884#64 + BitVec.ofNat 64 (4 * idx))
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (ha0 : s.getReg .x10 = 120#64) (ha1 : s.getReg .x11 = 134#64) :
    ∃ t : MachineState,
      Steps verifyImage s 16 19 t ∧
      t.pc = (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + 4#64 ∧
      t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved (.x1 :: houtRedClob) s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have h1 := jal_step hw hd s hpc htgt
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC VR_PC_hout_red with hs1
  obtain ⟨t, h2, htpc, h14, h15, h16, hregs2, hmem2⟩ :=
    houtRed_merkle_spec codeAt_VR_hout_red s1 rfl ans
      (by simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using hm0)
      (by simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using hm8)
      (by simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using hm16)
      (by rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x11 _ (by decide), ha1])
  refine ⟨t, h1.trans h2, ?_, h14, h15, h16, ?_, ?_⟩
  · rw [htpc, hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    exact ret_pc_even idx
  · have hr1 : RegsPreserved (.x1 :: houtRedClob) s s1 :=
      (setReg_regsPreserved (clob := .x1 :: houtRedClob) (by decide) s _).trans
        (setPC_regsPreserved [] _ _) (by decide) (by decide)
    exact hr1.trans hregs2 (by decide) (fun r hr => List.mem_cons_of_mem _ hr)
  · intro a; simpa only [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg] using hmem2 a

theorem call_storeChild {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hw : ftsVerAllWords[idx]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = VR_PC_store_child)
    (s : MachineState) (hpc : s.pc = 0x1884#64 + BitVec.ofNat 64 (4 * idx))
    (cur sib : Node) (isRight : Bool)
    (ha0 : s.getReg .x10 = if isRight then 1#64 else 0#64)
    (hc0 : s.getReg .x14 = nodeLo0 cur) (hc1 : s.getReg .x15 = nodeLo1 cur)
    (hc2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hs0 : s.getReg .x28 = nodeLo0 sib) (hs1 : s.getReg .x29 = nodeLo1 sib)
    (hs2 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit sib)) :
    ∃ t : MachineState,
      Steps verifyImage s 11 11 t ∧
      t.pc = (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + 4#64 ∧
      ChildAt t (if isRight then sib else cur) (if isRight then cur else sib) ∧
      RegsPreserved (.x1 :: storeChildClob) s t ∧
      MemEqOutside ftsWorkRanges s t := by
  have h1 := jal_step hw hd s hpc htgt
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC VR_PC_store_child with hs1_def
  obtain ⟨t, h2, htpc, hch, hregs2, hmem2⟩ :=
    storeChild_spec codeAt_VR_store_child s1 rfl cur sib isRight
      (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x14 _ (by decide), hc0])
      (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x15 _ (by decide), hc1])
      (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x16 _ (by decide), hc2])
      (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x28 _ (by decide), hs0])
      (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x29 _ (by decide), hs1])
      (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x30 _ (by decide), hs2])
  refine ⟨t, h1.trans h2, ?_, hch, ?_, ?_⟩
  · rw [htpc, hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    exact ret_pc_even idx
  · have hr1 : RegsPreserved (.x1 :: storeChildClob) s s1 :=
      (setReg_regsPreserved (clob := .x1 :: storeChildClob) (by decide) s _).trans
        (setPC_regsPreserved [] _ _) (by decide) (by decide)
    exact hr1.trans hregs2 (by decide) (fun r hr => List.mem_cons_of_mem _ hr)
  · exact memEqOutside_child_to_work (fun a ha => by simpa only [hs1_def, MachineState.getMem_setPC, MachineState.getMem_setReg] using hmem2 a ha)

theorem call_runChain {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hw : ftsVerAllWords[idx]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = VR_PC_run_chain)
    (s : MachineState) (hpc : s.pc = 0x1884#64 + BitVec.ofNat 64 (4 * idx))
    (pos s_row j who chIdx : Nat) (isTermLeaf : Bool) (start steps : Nat) (x : Node)
    (hw0 : w0FtsGuard s_row j who chIdx < 2 ^ 32)
    (hst : start + steps < 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard s_row j who chIdx))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 pos)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 start)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 steps)
    (ha4 : s.getReg .x14 = nodeLo0 x) (ha5 : s.getReg .x15 = nodeLo1 x)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit x))
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (if isTermLeaf then 1 else 0)) :
    SimRun verifyImage s (ftsGuardChainM pos s_row j who chIdx isTermLeaf start steps x) (13 + 28 * steps)
      (fun t y c =>
        t.pc = (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + 4#64 ∧
        t.getReg .x14 = nodeLo0 y ∧
        t.getReg .x15 = nodeLo1 y ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit y) ∧
        RegsPreserved (.x1 :: runChainClob) s t ∧
        MemEqOutside ftsWorkRanges s t ∧
        c.steps ≤ 13 + 28 * steps ∧
        c.cycles ≤ 13 + (30 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧
        c.calls = steps) := by
  have h1 := jal_step hw hd s hpc htgt
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC VR_PC_run_chain with hs1_def
  have hrc := runChain_spec codeAt_VR_run_chain s1 rfl
    (w0FtsGuard s_row j who chIdx) pos start steps (if isTermLeaf then 1 else 0)
    hw0 hst (by split_ifs <;> decide) x
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x11 _ (by decide), ha1])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x12 _ (by decide), ha2])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x13 _ (by decide), ha3])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x14 _ (by decide), ha4])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x15 _ (by decide), ha5])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x16 _ (by decide), ha6])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x17 _ (by decide), ha7])
  rw [chainComp_eq_ftsGuardChainM] at hrc
  refine (SimRun.steps_then h1 hrc).conseq (by omega) ?_
  rintro t y _ ⟨c', ⟨htpc, h14, h15, h16, hregs2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
  have hr1 : RegsPreserved (.x1 :: runChainClob) s s1 :=
    (setReg_regsPreserved (clob := .x1 :: runChainClob) (by decide) s _).trans
      (setPC_regsPreserved [] _ _) (by decide) (by decide)
  refine ⟨?_, h14, h15, h16, hr1.trans hregs2 (by decide) (fun r hr => List.mem_cons_of_mem _ hr),
    memEqOutside_buf_to_work (fun a ha => by simpa only [hs1_def, MachineState.getMem_setPC, MachineState.getMem_setReg] using hmem2 a ha),
    ?_, ?_, by simp only [ExecCost.add, hblk2, Nat.zero_add], by simp only [ExecCost.add, hcal2, Nat.zero_add]⟩
  · rw [htpc, hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    exact ret_pc_even idx
  · change 1 + c'.steps ≤ 13 + 28 * steps; omega
  · change 1 + c'.cycles ≤ 13 + (30 + ORACLE_QUERY_RISCV_CYCLES) * steps; omega

theorem call_hashPair {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hw : ftsVerAllWords[idx]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = VR_PC_hash_pair)
    (s : MachineState) (hpc : s.pc = 0x1884#64 + BitVec.ofNat 64 (4 * idx))
    (pos s_row j who pidx : Nat) (lt rt : Node)
    (hw0 : w0FtsNode s_row j who pidx < 2 ^ 40)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (w0FtsNode s_row j who pidx))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 pos)
    (hl0 : s.getReg .x14 = nodeLo0 lt) (hl1 : s.getReg .x15 = nodeLo1 lt)
    (hl2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit lt))
    (hr0 : s.getReg .x28 = nodeLo0 rt) (hr1 : s.getReg .x29 = nodeLo1 rt)
    (hr2 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit rt)) :
    SimRun verifyImage s (HashSpec.query (wireFtsNode pos s_row j who pidx lt rt)) 21
      (fun t ans c =>
        t.pc = (0x1884#64 + BitVec.ofNat 64 (4 * idx)) + 4#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved (.x1 :: hashPairClob) s t ∧
        MemEqOutside ftsWorkRanges s t ∧
        c = ⟨21, 20 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have h1 := jal_step hw hd s hpc htgt
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC VR_PC_hash_pair with hs1_def
  have hhp := hashPair_spec codeAt_VR_hash_pair s1 rfl
    (w0FtsNode s_row j who pidx) pos hw0 lt rt
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x11 _ (by decide), ha1])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x14 _ (by decide), hl0])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x15 _ (by decide), hl1])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x16 _ (by decide), hl2])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x28 _ (by decide), hr0])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x29 _ (by decide), hr1])
    (by rw [hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x30 _ (by decide), hr2])
  rw [pairQuery_eq_wireFtsNode] at hhp
  refine (SimRun.steps_then h1 hhp).conseq (by omega) ?_
  rintro t ans _ ⟨c', ⟨htpc, hm0, hm8, hm16, hm24, hregs2, hmem2, rfl⟩, -, rfl⟩ _
  have hr1 : RegsPreserved (.x1 :: hashPairClob) s s1 :=
    (setReg_regsPreserved (clob := .x1 :: hashPairClob) (by decide) s _).trans
      (setPC_regsPreserved [] _ _) (by decide) (by decide)
  refine ⟨?_, hm0, hm8, hm16, hm24,
    hr1.trans hregs2 (by decide) (fun r hr => List.mem_cons_of_mem _ hr),
    memEqOutside_buf_to_work (fun a ha => by simpa only [hs1_def, MachineState.getMem_setPC, MachineState.getMem_setReg] using hmem2 a ha),
    rfl⟩
  · rw [htpc, hs1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    exact ret_pc_even idx

/-! ### Symbolic Blocks for `VR_CODE_fts_ver_all` (`0x1884#64`, `276` insns) -/

set_option maxRecDepth 100000 in shrincs_block fvSymPro0a       := symRun {} (fvCode 0 8)    0x1884#64 11
set_option maxRecDepth 100000 in shrincs_block fvSymPro0b       := symRun {} (fvCode 8 12)   0x18a4#64 15
set_option maxRecDepth 100000 in shrincs_block fvSymPro1        := symRun {} (fvCode 21 4)   0x18d8#64 7
set_option maxRecDepth 100000 in shrincs_block fvSymPro2        := symRun {} (fvCode 26 1)   0x18ec#64 4
set_option maxRecDepth 100000 in shrincs_block fvSymTLeafSetup  := symRun {} (fvCode 28 12)  0x18f4#64 15
set_option maxRecDepth 100000 in shrincs_block fvSymTLeafPre    := symRun {} (fvCode 41 21)  0x1928#64 24
set_option maxRecDepth 100000 in shrincs_block fvSymTLeafPost   := symRun {} (fvCode 63 2)   0x1980#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymTEdgeInit   := symRun {} (fvCode 66 1)   0x198c#64 4
set_option maxRecDepth 100000 in shrincs_block fvSymTermJ0      := symRun {} (fvCode 67 13)  0x1990#64 16
set_option maxRecDepth 100000 in shrincs_block fvSymTermJ1      := symRun {} (fvCode 81 5)   0x19c8#64 8
set_option maxRecDepth 100000 in shrincs_block fvSymTermJ2      := symRun {} (fvCode 87 15)  0x19e0#64 18
set_option maxRecDepth 100000 in shrincs_block fvSymTermOrdBr   := symRun {} (fvCode 103 2)  0x1a20#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymTermOrdEven := symRun {} (fvCode 105 7)  0x1a28#64 10
set_option maxRecDepth 100000 in shrincs_block fvSymTermOrdOdd  := symRun {} (fvCode 112 3)  0x1a44#64 6
set_option maxRecDepth 100000 in shrincs_block fvSymTermMerge   := symRun {} (fvCode 115 10) 0x1a50#64 13
set_option maxRecDepth 100000 in shrincs_block fvSymTermPostHp  := symRun {} (fvCode 126 2)  0x1a7c#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymTermChk     := symRun {} (fvCode 129 1)  0x1a88#64 4
set_option maxRecDepth 100000 in shrincs_block fvSymTermDec     := symRun {} (fvCode 130 2)  0x1a8c#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymMidInit     := symRun {} (fvCode 132 2)  0x1a94#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymRowHead0    := symRun {} (fvCode 134 6)  0x1a9c#64 9
set_option maxRecDepth 100000 in shrincs_block fvSymRowHead1    := symRun {} (fvCode 141 4)  0x1ab8#64 7
set_option maxRecDepth 100000 in shrincs_block fvSymRowHead2    := symRun {} (fvCode 146 1)  0x1acc#64 4
set_option maxRecDepth 100000 in shrincs_block fvSymMidJ0       := symRun {} (fvCode 147 14) 0x1ad0#64 17
set_option maxRecDepth 100000 in shrincs_block fvSymMidJ1       := symRun {} (fvCode 162 4)  0x1b0c#64 7
set_option maxRecDepth 100000 in shrincs_block fvSymMidJ2       := symRun {} (fvCode 167 17) 0x1b20#64 20
set_option maxRecDepth 100000 in shrincs_block fvSymMidOrdBr    := symRun {} (fvCode 185 2)  0x1b68#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymMidOrdEven  := symRun {} (fvCode 187 7)  0x1b70#64 10
set_option maxRecDepth 100000 in shrincs_block fvSymMidOrdOdd   := symRun {} (fvCode 194 3)  0x1b8c#64 6
set_option maxRecDepth 100000 in shrincs_block fvSymMidMerge    := symRun {} (fvCode 197 11) 0x1b98#64 14
set_option maxRecDepth 100000 in shrincs_block fvSymMidPostHp   := symRun {} (fvCode 209 2)  0x1bc8#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymMidJPost    := symRun {} (fvCode 211 1)  0x1bd0#64 4
set_option maxRecDepth 100000 in shrincs_block fvSymMidJDec     := symRun {} (fvCode 213 2)  0x1bd8#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymMidRootBr   := symRun {} (fvCode 215 2)  0x1be0#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymMidRootS0   := symRun {} (fvCode 217 1)  0x1be8#64 4
set_option maxRecDepth 100000 in shrincs_block fvSymRowNext     := symRun {} (fvCode 219 2)  0x1bf0#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymUInit       := symRun {} (fvCode 221 1)  0x1bf8#64 4
set_option maxRecDepth 100000 in shrincs_block fvSymU0          := symRun {} (fvCode 222 4)  0x1bfc#64 7
set_option maxRecDepth 100000 in shrincs_block fvSymUOrdBr      := symRun {} (fvCode 227 2)  0x1c10#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymUOrdEven    := symRun {} (fvCode 229 7)  0x1c18#64 10
set_option maxRecDepth 100000 in shrincs_block fvSymUOrdOdd     := symRun {} (fvCode 236 3)  0x1c34#64 6
set_option maxRecDepth 100000 in shrincs_block fvSymUMerge      := symRun {} (fvCode 239 8)  0x1c40#64 11
set_option maxRecDepth 100000 in shrincs_block fvSymUPostHp     := symRun {} (fvCode 248 2)  0x1c64#64 5
set_option maxRecDepth 100000 in shrincs_block fvSymUNext       := symRun {} (fvCode 251 3)  0x1c70#64 6
set_option maxRecDepth 100000 in shrincs_block fvSymFinal0      := symRun {} (fvCode 254 4)  0x1c7c#64 7
set_option maxRecDepth 100000 in shrincs_block fvSymFinal1      := symRun {} (fvCode 259 7)  0x1c90#64 10
set_option maxRecDepth 100000 in shrincs_block fvSymEpi         := symRun {} (fvCode 267 8)  0x1cb0#64 11

def fvCallNoNodeClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28, .x29, .x30, .x31]
def fvCallClob : List Reg := .x14 :: .x15 :: .x16 :: fvCallNoNodeClob
def fvPro0bTailClob : List Reg := [.x4, .x5, .x6, .x8, .x9, .x10, .x18, .x23]
def fvProClob : List Reg := .x2 :: fvPro0bTailClob
def fvLoopClob : List Reg :=
  [.x8, .x9, .x18, .x19, .x20, .x21, .x23, .x24, .x25, .x26, .x27] ++ fvCallClob
def fvLoopAllClob : List Reg := .x2 :: .x4 :: fvLoopClob

theorem fvPresPro0a       : regFilePreserved [.x2] fvSymPro0a.res.st.regs = true := rfl
theorem fvPresPro0b       : regFilePreserved [.x4, .x5, .x6, .x8, .x9, .x23] fvSymPro0b.res.st.regs = true := rfl
theorem fvPresPro1        : regFilePreserved [.x5, .x6] fvSymPro1.res.st.regs = true := rfl
theorem fvPresPro2        : regFilePreserved [.x10] fvSymPro2.res.st.regs = true := rfl
theorem fvPresTLeafSetup  : regFilePreserved fvCallNoNodeClob fvSymTLeafSetup.res.st.regs = true := rfl
theorem fvPresTLeafPre    : regFilePreserved fvCallClob fvSymTLeafPre.res.st.regs = true := rfl
theorem fvPresTLeafPost   : regFilePreserved fvCallClob fvSymTLeafPost.res.st.regs = true := rfl
theorem fvPresTEdgeInit   : regFilePreserved [.x19] fvSymTEdgeInit.res.st.regs = true := rfl
theorem fvPresTermJ0      : regFilePreserved (.x27 :: fvCallNoNodeClob) fvSymTermJ0.res.st.regs = true := rfl
theorem fvPresTermJ1      : regFilePreserved [.x10, .x24, .x25, .x26] fvSymTermJ1.res.st.regs = true := rfl
theorem fvPresTermJ2      : regFilePreserved fvCallNoNodeClob fvSymTermJ2.res.st.regs = true := rfl
theorem fvPresTermOrdBr   : regFilePreserved [.x5] fvSymTermOrdBr.res.st.regs = true := rfl
theorem fvPresTermOrdEven : regFilePreserved [.x14, .x15, .x16, .x28, .x29, .x30] fvSymTermOrdEven.res.st.regs = true := rfl
theorem fvPresTermOrdOdd  : regFilePreserved [.x28, .x29, .x30] fvSymTermOrdOdd.res.st.regs = true := rfl
theorem fvPresTermMerge   : regFilePreserved [.x5, .x8, .x10, .x11] fvSymTermMerge.res.st.regs = true := rfl
theorem fvPresTermPostHp  : regFilePreserved [.x10, .x11] fvSymTermPostHp.res.st.regs = true := rfl
theorem fvPresTermChk     : regFilePreserved [] fvSymTermChk.res.st.regs = true := rfl
theorem fvPresTermDec     : regFilePreserved [.x19] fvSymTermDec.res.st.regs = true := rfl
theorem fvPresMidInit     : regFilePreserved [.x20, .x21] fvSymMidInit.res.st.regs = true := rfl
theorem fvPresRowHead0    : regFilePreserved [.x5, .x8, .x9, .x23] fvSymRowHead0.res.st.regs = true := rfl
theorem fvPresRowHead1    : regFilePreserved [.x5, .x6] fvSymRowHead1.res.st.regs = true := rfl
theorem fvPresRowHead2    : regFilePreserved [.x19] fvSymRowHead2.res.st.regs = true := rfl
theorem fvPresMidJ0       : regFilePreserved (.x27 :: fvCallNoNodeClob) fvSymMidJ0.res.st.regs = true := rfl
theorem fvPresMidJ1       : regFilePreserved [.x10, .x24, .x25, .x26] fvSymMidJ1.res.st.regs = true := rfl
theorem fvPresMidJ2       : regFilePreserved (.x21 :: fvCallNoNodeClob) fvSymMidJ2.res.st.regs = true := rfl
theorem fvPresMidOrdBr    : regFilePreserved [.x5] fvSymMidOrdBr.res.st.regs = true := rfl
theorem fvPresMidOrdEven  : regFilePreserved [.x14, .x15, .x16, .x28, .x29, .x30] fvSymMidOrdEven.res.st.regs = true := rfl
theorem fvPresMidOrdOdd   : regFilePreserved [.x28, .x29, .x30] fvSymMidOrdOdd.res.st.regs = true := rfl
theorem fvPresMidMerge    : regFilePreserved [.x5, .x8, .x10, .x11] fvSymMidMerge.res.st.regs = true := rfl
theorem fvPresMidPostHp   : regFilePreserved [.x10, .x11] fvSymMidPostHp.res.st.regs = true := rfl
theorem fvPresMidJPost    : regFilePreserved [.x10] fvSymMidJPost.res.st.regs = true := rfl
theorem fvPresMidJDec     : regFilePreserved [.x19] fvSymMidJDec.res.st.regs = true := rfl
theorem fvPresMidRootBr   : regFilePreserved [.x10] fvSymMidRootBr.res.st.regs = true := rfl
theorem fvPresMidRootS0   : regFilePreserved [.x10] fvSymMidRootS0.res.st.regs = true := rfl
theorem fvPresRowNext     : regFilePreserved [.x20] fvSymRowNext.res.st.regs = true := rfl
theorem fvPresUInit       : regFilePreserved [.x19] fvSymUInit.res.st.regs = true := rfl
theorem fvPresU0          : regFilePreserved [.x10, .x24, .x25, .x26] fvSymU0.res.st.regs = true := rfl
theorem fvPresUOrdBr      : regFilePreserved [.x5] fvSymUOrdBr.res.st.regs = true := rfl
theorem fvPresUOrdEven    : regFilePreserved [.x14, .x15, .x16, .x28, .x29, .x30] fvSymUOrdEven.res.st.regs = true := rfl
theorem fvPresUOrdOdd     : regFilePreserved [.x28, .x29, .x30] fvSymUOrdOdd.res.st.regs = true := rfl
theorem fvPresUMerge      : regFilePreserved [.x5, .x10, .x11, .x23] fvSymUMerge.res.st.regs = true := rfl
theorem fvPresUPostHp     : regFilePreserved [.x10, .x11] fvSymUPostHp.res.st.regs = true := rfl
theorem fvPresUNext       : regFilePreserved [.x5, .x19] fvSymUNext.res.st.regs = true := rfl
theorem fvPresFinal0      : regFilePreserved [.x10, .x24, .x25, .x26] fvSymFinal0.res.st.regs = true := rfl
theorem fvPresFinal1      : regFilePreserved [.x10, .x14, .x15, .x16, .x28, .x29, .x30] fvSymFinal1.res.st.regs = true := rfl
theorem fvPresEpi         : regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] fvSymEpi.res.st.regs = true := rfl

theorem fvMemPro0b       : fvSymPro0b.res.st.mem       = [] := rfl
theorem fvMemPro1        : fvSymPro1.res.st.mem        = [] := rfl
theorem fvMemPro2        : fvSymPro2.res.st.mem        = [] := rfl
theorem fvMemTLeafSetup  : fvSymTLeafSetup.res.st.mem  = [] := rfl
theorem fvMemTLeafPost   : fvSymTLeafPost.res.st.mem   = [] := rfl
theorem fvMemTEdgeInit   : fvSymTEdgeInit.res.st.mem   = [] := rfl
theorem fvMemTermJ0      : fvSymTermJ0.res.st.mem      = [] := rfl
theorem fvMemTermJ1      : fvSymTermJ1.res.st.mem      = [] := rfl
theorem fvMemTermJ2      : fvSymTermJ2.res.st.mem      = [] := rfl
theorem fvMemTermOrdBr   : fvSymTermOrdBr.res.st.mem   = [] := rfl
theorem fvMemTermOrdEven : fvSymTermOrdEven.res.st.mem = [] := rfl
theorem fvMemTermOrdOdd  : fvSymTermOrdOdd.res.st.mem  = [] := rfl
theorem fvMemTermMerge   : fvSymTermMerge.res.st.mem   = [] := rfl
theorem fvMemTermPostHp  : fvSymTermPostHp.res.st.mem  = [] := rfl
theorem fvMemTermChk     : fvSymTermChk.res.st.mem     = [] := rfl
theorem fvMemTermDec     : fvSymTermDec.res.st.mem     = [] := rfl
theorem fvMemMidInit     : fvSymMidInit.res.st.mem     = [] := rfl
theorem fvMemRowHead0    : fvSymRowHead0.res.st.mem    = [] := rfl
theorem fvMemRowHead1    : fvSymRowHead1.res.st.mem    = [] := rfl
theorem fvMemRowHead2    : fvSymRowHead2.res.st.mem    = [] := rfl
theorem fvMemMidJ0       : fvSymMidJ0.res.st.mem       = [] := rfl
theorem fvMemMidJ1       : fvSymMidJ1.res.st.mem       = [] := rfl
theorem fvMemMidJ2       : fvSymMidJ2.res.st.mem       = [] := rfl
theorem fvMemMidOrdBr    : fvSymMidOrdBr.res.st.mem    = [] := rfl
theorem fvMemMidOrdEven  : fvSymMidOrdEven.res.st.mem  = [] := rfl
theorem fvMemMidOrdOdd   : fvSymMidOrdOdd.res.st.mem   = [] := rfl
theorem fvMemMidMerge    : fvSymMidMerge.res.st.mem    = [] := rfl
theorem fvMemMidPostHp   : fvSymMidPostHp.res.st.mem   = [] := rfl
theorem fvMemMidJPost    : fvSymMidJPost.res.st.mem    = [] := rfl
theorem fvMemMidJDec     : fvSymMidJDec.res.st.mem     = [] := rfl
theorem fvMemMidRootBr   : fvSymMidRootBr.res.st.mem   = [] := rfl
theorem fvMemMidRootS0   : fvSymMidRootS0.res.st.mem   = [] := rfl
theorem fvMemRowNext     : fvSymRowNext.res.st.mem     = [] := rfl
theorem fvMemUInit       : fvSymUInit.res.st.mem       = [] := rfl
theorem fvMemU0          : fvSymU0.res.st.mem          = [] := rfl
theorem fvMemUOrdBr      : fvSymUOrdBr.res.st.mem      = [] := rfl
theorem fvMemUOrdEven    : fvSymUOrdEven.res.st.mem    = [] := rfl
theorem fvMemUOrdOdd     : fvSymUOrdOdd.res.st.mem     = [] := rfl
theorem fvMemUMerge      : fvSymUMerge.res.st.mem      = [] := rfl
theorem fvMemUPostHp     : fvSymUPostHp.res.st.mem     = [] := rfl
theorem fvMemUNext       : fvSymUNext.res.st.mem       = [] := rfl
theorem fvMemFinal0      : fvSymFinal0.res.st.mem      = [] := rfl
theorem fvMemFinal1      : fvSymFinal1.res.st.mem      = [] := rfl
theorem fvMemEpi         : fvSymEpi.res.st.mem         = [] := rfl


end ShrincsGolfCandidate.Cubic3S.Machine.FtsVerify
