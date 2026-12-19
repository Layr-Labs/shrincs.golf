-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version, for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
-- Modified 2026-12-19 (Yukon, verify L): one parameter block for both parities (x26 = plain chains, x31 = row stride, x23 = table base) and one mask loop; `coverage_run` takes 89 (even) / 92 (odd) steps.
-- Modified 2026-12-16. Share verifier preparation and initialize the chain and pair cursors.
-- Modified 2026-12-16. Read the nine coverage masks in a loop with biased cursors.
-- Modified 2026-12-16. Share verifier chain setup across both schedules and relink both loops.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.S54F.Correct

/-! The built-image sibling predicate remains available for PkJoin. -/
namespace ShrincsGolfCandidate.S2769.Machine.HtVer

export ShrincsGolfCandidate.S2769.Machine.Survive.HtVer (ofNat_valid)

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000
/-- The code reads the node `sib` next to `cur` from address `A`. -/
def Sib (s : MachineState) (A : Nat) (cur sib : Node) : Prop :=
  if A = mnodeA 36 then
    ∃ u, TopSlot s u ∧ u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX ∧ sib = topJoin (pkSumIn s) u cur
  else s.getMem (BitVec.ofNat 64 A) ||| (s.getMem (BitVec.ofNat 64 (A + 24)) &&& nodeLo0 cur) = nodeLo0 sib ∧ s.getMem (BitVec.ofNat 64 (A + 8)) = nodeLo1 sib ∧ nodeHiBit sib = 0

theorem slot_hi {n : Nat} (hn : n < 2) (h : 0#64 = BitVec.ofNat 64 n) : n = 0 := by
  interval_cases n
  · rfl
  · exact absurd h (by decide)

end ShrincsGolfCandidate.S2769.Machine.HtVer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

theorem leafAt_lt (q : HTPos) (l : Nat) (hl : l < 4) : q.leafAt l < htN l := by
  interval_cases l
  exacts [q.lf0.isLt, q.lf1.isLt, q.lf2.isLt, q.lf3.isLt]

theorem shallow_le (l lf : Nat) (hl : l < 4) (hlf : lf < htN l) : shallow l lf ≤ l % 2 := by
  unfold shallow
  split_ifs with h
  · interval_cases l <;> simp only [htN, htDeep] at h hlf <;> omega
  · omega

/-- Slots of layer `l`: one after another, up to slot 36 for the top sibling of layer 3. -/
theorem lay_slots (q : HTPos) (l : Nat) (hl : l < 4) :
    if l = 3 then laySlot q l + (pathLen l (q.leafAt l) - 2) = 36 else laySlot q l + (pathLen l (q.leafAt l) - 2) < 36 ∧ laySlot q (l + 1) = laySlot q l + (pathLen l (q.leafAt l) - 2) + 1 := by
  have h0 := shallow_le 0 _ (by decide) (leafAt_lt q 0 (by decide))
  have h1 := shallow_le 1 _ (by decide) (leafAt_lt q 1 (by decide))
  have h2 := shallow_le 2 _ (by decide) (leafAt_lt q 2 (by decide))
  have h3 := shallow_le 3 _ (by decide) (leafAt_lt q 3 (by decide))
  have e1 : shallow 1 q.lf1.val = shallow 1 (q.leafAt 1) := rfl
  have e3 : shallow 3 q.lf3.val = shallow 3 (q.leafAt 3) := rfl
  interval_cases l <;> simp only [laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, htHeight, e1, e3] <;> simp <;> omega


/-! ### Halfword entries of the nine absorbing chains -/

def tabBase (l : Fin 4) := if l.val % 2 = 0 then RO_FOLD_EVEN else RO_FOLD_ODD

theorem tabBounds (l : Fin 4) :
    (tabBase l) % 8 = 0 ∧ RO_FOLD_ODD ≤ tabBase l ∧ tabBase l + 9 * (4 * htW l) ≤ MEMORY_BYTES := by
  fin_cases l <;> decide

private def field (x : Nat) : List Byte := [BitVec.ofNat 8 x, BitVec.ofNat 8 (x/256)]

def payload (r : S54F.Row) (i d : Nat) :=
  if d = 0 then 0 else pairA (r.schedule (r.plain+i) (d-1)) + 8

private def cell (r : S54F.Row) (i d : Nat) :=
  field (payload r i d) ++ field (foldPrefixMask r (r.plain+i) d)

private theorem flat_length (f : Nat → List Byte) {w : Nat} (h : ∀ i, (f i).length = w) (xs : List Nat) :
    (xs.flatMap f).length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem flat_at (f : Nat → List Byte) {w : Nat} (h : ∀ i, (f i).length = w)
    (xs : List Nat) {i j : Nat} (hi : i < xs.length) (hj : j < w) :
    (xs.flatMap f)[i*w+j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by rw [h]; omega)]; rfl
    | succ i =>
      rw [Nat.succ_mul, List.getElem?_append_right (by rw [h]; omega), h,
        show i*w+w+j-w = i*w+j by omega, ih (by simp at hi; omega)]
      rfl

private theorem rowLength (r : S54F.Row) (i : Nat) : (foldTableRow r i).length = htW r.layer * 4 := by
  change ((List.range (htW r.layer)).flatMap (cell r i)).length = _
  rw [flat_length _ (w := 4) (fun _ => rfl), List.length_range]

private theorem table_at (r : S54F.Row) {i d k : Nat} (hi : i < 9) (hd : d < htW r.layer) (hk : k < 4) :
    (paddedFoldTable r)[i*(htW r.layer*4)+d*4+k]? = (cell r i d)[k]? := by
  have ha : d*4+k < htW r.layer*4 := by omega
  have hb : i*(htW r.layer*4) + (d*4+k) < 9*(htW r.layer*4) := by
    have := Nat.mul_le_mul_right (htW r.layer*4) hi
    rw [Nat.succ_mul] at this
    omega
  rw [Nat.add_assoc, paddedFoldTable, foldTable, List.getElem?_append_left (by
    rw [flat_length _ (rowLength r), List.length_range]; exact hb),
    flat_at _ (rowLength r) _ (by simpa) ha, List.getElem_range]
  change ((List.range (htW r.layer)).flatMap (cell r i))[d*4+k]? = _
  rw [flat_at _ (w := 4) (fun _ => rfl) _ (by simpa) hk, List.getElem_range]

private theorem half_bytes (s : MachineState) (a : Nat) (he : a % 2 = 0) (ha : a+1 < 2^64) :
    (s.getHalfword (BitVec.ofNat 64 a)).toNat =
      (s.getByte (BitVec.ofNat 64 a)).toNat + 256*(s.getByte (BitVec.ofNat 64 (a+1))).toNat := by
  have eq : alignToDword (BitVec.ofNat 64 (a+1)) = alignToDword (BitVec.ofNat 64 a) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by omega)]
    omega
  simp only [MachineState.getHalfword, MachineState.getByte, eq, byteOffset_eq, bv_ofNat_toNat_of_lt ha,
    bv_ofNat_toNat_of_lt (show a < 2^64 by omega), extractByte, extractHalfword, BitVec.truncate,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (a+1)%8 = a%8+1 by omega]
  rcases (show a%8 = 0 ∨ a%8 = 2 ∨ a%8 = 4 ∨ a%8 = 6 by omega) with e|e|e|e <;> rw [e] <;> omega

private theorem prefix_lt (r : S54F.Row) (i d : Nat) :
    foldPrefixMask r (r.plain+i) d < 2^16 := by
  induction d with
  | zero => rw [foldPrefixMask]; decide
  | succ d ih =>
    rw [foldPrefixMask, Nat.one_shiftLeft]
    apply Nat.or_lt_two_pow ih
    apply Nat.pow_lt_pow_right (by decide)
    have := (r.earlier (c := r.plain+i) (by omega) d).1
    have := r.shape.1
    omega

private theorem payload_lt (r : S54F.Row) (i d : Nat) : payload r i d < 2^16 := by
  have := (r.earlier (c := r.plain+i) (by omega) (d-1)).1
  have := r.shape.1
  unfold payload pairA
  split <;> omega

def tabOffset (l : Fin 4) (i d : Nat) := i*(htW l*4)+d*4

/-- Each address gives the payload of the next pair and the coverage through this digit. -/
theorem fold_entry {s : MachineState} (ro : RodataAt s) (l : Fin 4) {i d : Nat}
    (hi : i < 9) (hd : d < htW l) :
    let a := tabBase l + tabOffset l i d
    let r := S54F.package91 l
    (s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64 = BitVec.ofNat 64 (payload r i d) ∧
    (s.getHalfword (BitVec.ofNat 64 (a+2))).zeroExtend 64 =
      BitVec.ofNat 64 (foldPrefixMask r (r.plain+i) d) := by
  intro a r
  have x : (tabBase l, paddedFoldTable r) ∈ dataSections := by
    have ht : 1-l.val%2 < dataSections.length := by fin_cases l <;> decide +kernel
    have eq := foldTable_link l
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] at eq
    exact (show dataSections[1-l.val%2] = _ from eq) ▸ List.getElem_mem ht
  have data := ro.section x
  have b := tabBounds l
  have addr : a+4 ≤ MEMORY_BYTES ∧ a%2 = 0 := by
    have := Nat.mul_le_mul_right (htW l*4) hi
    rw [Nat.succ_mul] at this
    unfold a tabOffset
    rw [← Nat.mul_assoc]
    rw [Nat.mul_comm 4] at b
    rw [← Nat.mul_assoc] at this
    omega
  have mem : MEMORY_BYTES = 2^24 := rfl
  have read (k : Nat) (hk : k < 4) :
      s.getByte (BitVec.ofNat 64 (a+k)) = ((cell r i d)[k]?).getD 0 := by
    have h := table_at r hi hd hk
    have hlen : tabOffset l i d+k < (paddedFoldTable r).length := by
      by_contra! hbad
      have hn := List.getElem?_eq_none hbad
      rw [show tabOffset l i d = i*(htW r.layer*4)+d*4 from rfl, h] at hn
      rw [List.getElem?_eq_getElem (by exact hk)] at hn
      contradiction
    rw [show a+k = tabBase l + (tabOffset l i d+k) by unfold a; omega, DataAt.byte data b.1 hlen
      (by unfold a at addr; omega)]
    exact congrArg (fun z : Option Byte => z.getD 0) h
  have h0 := read 0 (by decide)
  rw [Nat.add_zero] at h0
  have h1 := read 1 (by decide)
  have h2 := read 2 (by decide)
  have h3 := read 3 (by decide)
  have low := payload_lt r i d
  have high := prefix_lt r i d
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, half_bytes s a addr.2 (by omega), h0, h1]
    change ((BitVec.ofNat 8 (payload r i d)).toNat + 256*(BitVec.ofNat 8 (payload r i d / 256)).toNat)%2^64 = _
    simp only [BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, half_bytes s (a+2) (by omega) (by omega), h2, show a+2+1 = a+3 by omega, h3]
    change ((BitVec.ofNat 8 (foldPrefixMask r (r.plain+i) d)).toNat +
      256*(BitVec.ofNat 8 (foldPrefixMask r (r.plain+i) d / 256)).toNat)%2^64 = _
    simp only [BitVec.toNat_ofNat]; omega

/-! ### Layer parameters and the nine mask loads -/

abbrev row91 (l : Fin 4) := S54F.package91 l
def foldPC (i : Nat) := VF_PC_fold + BitVec.ofNat 64 (4*i)

theorem succPC (j : Nat) : foldPC j + 4#64 = foldPC (j+1) := by
  rw [foldPC, foldPC, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]

def slice (i n : Nat) := (foldWords.drop i).take n

theorem run_piece {i n : Nat} {r : Result}
    (sym : symRun {} (slice i n) (foldPC i) n = some r)
    (bound : i+n ≤ 126) (s : MachineState) (pc : s.pc = foldPC i) (ob : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound sym (CodeAt.sub codeAt_fold i n (by rw [foldWords_length]; exact bound)) s pc ob

/-- The digit of chain `plain + i` and the table row of absorbing chain `i`. -/
def digCursor (l : Fin 4) (i : Nat) : Word := ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+i))
def rowCursor (l : Fin 4) (i : Nat) : Word := BitVec.ofNat 64 (tabBase l + i*(htW l*4))
def maskIndex (i : Nat) := if i = 9 then 26 else 18

shrincs_block maskLoad := symRun {} (slice 18 3) (foldPC 18) 3
shrincs_block maskTail := symRun {} (slice 22 4) (foldPC 22) 4

abbrev maskRegs : List Reg := [.x6,.x10,.x22,.x28]

private theorem mask_one (l : Fin 4) (i d : Nat) (hi : i < 9) (hd : d < htW l)
    (s : MachineState) (pc : s.pc = foldPC (maskIndex i))
    (ro : RodataAt s) (h6 : s.getReg .x6 = digCursor l i) (h10 : s.getReg .x10 = rowCursor l i)
    (h16 : s.getReg .x16 = digCursor l 9) (h31 : s.getReg .x31 = BitVec.ofNat 64 (htW l*4))
    (dig : s.getMem (digCursor l i) = BitVec.ofNat 64 d) :
    ∃ t, Steps verifyImage s 8 8 t ∧ t.pc = foldPC (maskIndex (i+1)) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = digCursor l (i+1) ∧ t.getReg .x10 = rowCursor l (i+1) ∧
      t.getReg .x22 = s.getReg .x22 ||| BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain+i) d) := by
  have hp := (row91 l).shape
  have b := tabBounds l
  have mem : MEMORY_BYTES = 2^24 := rfl
  have hwid : htW l ≤ 54 := by fin_cases l <;> decide
  rw [maskIndex,if_neg (by omega : i ≠ 9)] at pc
  have cur : digCursor l i = BitVec.ofNat 64 (0x1260 + 8*((row91 l).plain+i)) := by
    rw [digCursor, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
  have st := run_piece maskLoad (by decide) s pc (by
    simp only [Result.obligs, maskLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, h6, cur]
    exact ofNat_valid (by omega) (by omega))
  let u := maskLoad.res.toState s
  have ru : RegsPreserved maskRegs s u := SymState.regsPreserved rfl s _
  have addr : u.getReg .x28 + signExtend12 (BitVec.ofNat 12 2) =
      BitVec.ofNat 64 (tabBase l + tabOffset l i d + 2) := by
    simp only [u, Result.toState_getReg, maskLoad.res, RegFile.get, RegFile.set, E.eval, BinOp.eval,
      Addr.toE_eval, Addr.eval, BitVec.reduceToNat, Nat.reduceMod, BitVec.add_zero]
    rw [h6, dig, h10, rowCursor, bv_shl_ofNat_eq d 2 (by decide) (by omega), bv_ofNat_add,
      show signExtend12 (BitVec.ofNat 12 2) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]
    congr 1
    unfold tabOffset
    omega
  have acc : accessValid (u.getReg .x28 + signExtend12 (BitVec.ofNat 12 2)) 2 = true := by
    have := Nat.mul_le_mul_right (htW l*4) hi
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm 4] at b
    rw [addr]
    unfold tabOffset
    rw [← Nat.mul_assoc] at this ⊢
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let z := BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain+i) d)
  let v := (u.setReg .x28 z).setPC (u.pc+4)
  have su : Steps verifyImage u 1 1 v := by
    have hf : fetch verifyImage u = some (.base (.LHU .x28 .x28 (BitVec.ofNat 12 2))) :=
      (CodeAt.fetch_at codeAt_fold 21 0x002e5e03#32 rfl u rfl).trans rfl
    have step : ordinaryStep u (.base (.LHU .x28 .x28 (BitVec.ofNat 12 2))) = some v := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, acc, ↓reduceIte, execInstrBr]
      rw [addr, (fold_entry (s := u) (fun j hj => ro j hj) l hi hd).2]
    exact Steps.step hf step (Steps.refl _)
  have pv : v.pc = foldPC 22 := succPC 21
  let t := maskTail.res.toState v
  have sv : Steps verifyImage v 4 4 t := run_piece maskTail (by decide) v pv trivial
  have rv : RegsPreserved maskRegs u v := setReg_regsPreserved (clob := maskRegs) (rd := .x28) (by decide) u z
  have rt : RegsPreserved maskRegs v t := SymState.regsPreserved rfl v _
  have inc : s.getReg .x6 + 8#64 = digCursor l (i+1) := by
    rw [h6, digCursor, digCursor, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
      show 8*((row91 l).plain+i)+8 = 8*((row91 l).plain+(i+1)) by ring]
  have adv : s.getReg .x10 + BitVec.ofNat 64 (htW l*4) = rowCursor l (i+1) := by
    rw [h10, rowCursor, rowCursor, bv_ofNat_add, Nat.succ_mul i (htW l*4), Nat.add_assoc]
  refine ⟨t, (st.trans su).trans sv, ?_, (ru.trans rv (c := maskRegs) (by decide) (by decide)).trans rt
    (by decide) (by decide), fun _ => rfl, inc, ?_, rfl⟩
  · change (if (s.getReg .x6 + 8#64 != s.getReg .x16) = true then foldPC 18 else foldPC 26) = _
    rw [inc, h16, maskIndex]
    by_cases e : i + 1 = 9
    · rw [if_pos e, e]; simp
    · rw [if_neg e]
      have dc (j : Nat) : digCursor l j = BitVec.ofNat 64 (0x1260 + 8*((row91 l).plain+j)) := by
        rw [digCursor, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
      have ne : digCursor l (i+1) ≠ digCursor l 9 := by
        rw [dc, dc]
        exact ofNat_ne (by omega) (by omega) (by omega)
      simp [ne]
  · change s.getReg .x10 + s.getReg .x31 = _
    rw [h31, adv]

/-- Register x22 after reading the first n prefix masks. -/
def scanMask (r : S54F.Row) (ds : List Nat) : Nat → Word
  | 0 => 0
  | n+1 => scanMask r ds n |||
      BitVec.ofNat 64 (foldPrefixMask r (r.plain+n) (ds.getD (r.plain+n) 0))

private theorem scan_bit (r : S54F.Row) (ds : List Nat) (p : Nat) (hp : p < 64) (n : Nat) :
    (scanMask r ds n).getLsbD p = true ↔
      ∃ c < r.plain+n, r.plain ≤ c ∧ ∃ j < ds.getD c 0, r.schedule c j = p := by
  have extra (k : Nat) (P : Nat → Prop) :
      ((∃ i < k, P i) ∨ P k) ↔ ∃ i < k+1, P i := by
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact Or.inl ⟨i,hi,h⟩
      · exact Or.inr h
  have pref (c d : Nat) : (foldPrefixMask r c d).testBit p = true ↔
      ∃ j < d, r.schedule c j = p := by
    induction d with
    | zero => simp [foldPrefixMask]
    | succ d ih =>
      rw [foldPrefixMask,Nat.testBit_or,Bool.or_eq_true,ih,Nat.one_shiftLeft,
        Nat.testBit_two_pow,decide_eq_true_eq]
      exact extra d (fun j => r.schedule c j = p)
  induction n with
  | zero => simp [scanMask]; omega
  | succ n ih =>
    rw [scanMask,BitVec.getLsbD_or,BitVec.getLsbD_ofNat,decide_eq_true hp,Bool.true_and,
      Bool.or_eq_true]
    refine Iff.trans (or_congr ih (pref _ _)) ?_
    rw [Nat.add_succ,← extra,and_iff_right (Nat.le_add_right r.plain n)]

theorem mask_scan (l : Fin 4) (ds : List Nat) (ok : WotsOK l ds)
    (s : MachineState) (pc : s.pc = foldPC (maskIndex 0)) (ro : RodataAt s)
    (h6 : s.getReg .x6 = digCursor l 0) (h10 : s.getReg .x10 = rowCursor l 0)
    (h16 : s.getReg .x16 = digCursor l 9) (h31 : s.getReg .x31 = BitVec.ofNat 64 (htW l*4))
    (h22 : s.getReg .x22 = 0#64) (dig : WDigs s ds (htL l)) (n : Nat) (hn : n ≤ 9) :
    ∃ t, Steps verifyImage s (8*n) (8*n) t ∧ t.pc = foldPC (maskIndex n) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = digCursor l n ∧ t.getReg .x10 = rowCursor l n ∧
      t.getReg .x22 = scanMask (row91 l) ds n := by
  induction n with
  | zero => exact ⟨s, Steps.refl s, pc, RegsPreserved.refl _ _, fun _ => rfl, h6, h10, h22⟩
  | succ i ih =>
    obtain ⟨u,st,pu,ru,mu,u6,u10,u22⟩ := ih (by omega)
    have len : (row91 l).plain + 9 = htL l := (row91 l).shape.2.1
    have hc : (row91 l).plain+i < htL l := by omega
    have hd := ((Bud.wots_cut l.isLt ds).mp ok).2.1 _ hc
    obtain ⟨t, su, pt, rt, mt, t6, t10, t22⟩ := mask_one l i _ (by omega) (hd.trans_le (Nat.sub_le _ _)) u pu
      (fun j hj => (mu _).trans (ro j hj)) u6 u10 ((ru .x16 (by decide)).trans h16)
      ((ru .x31 (by decide)).trans h31) ((mu _).trans (dig _ hc))
    rw [Nat.mul_succ]
    refine ⟨t, st.trans su, pt, ru.trans rt (by decide) (by decide), fun a => (mt a).trans (mu a), t6, t10, ?_⟩
    rw [t22, u22, scanMask]

/-! ### Parameters before the first mask load -/

shrincs_block b96 := symRun { noAlias := true } (sl 96 1) (pcv 96) 60
shrincs_block params := symRun {} (slice 0 11) (foldPC 0) 11
shrincs_block oddParams := symRun {} (slice 11 3) (foldPC 11) 3
shrincs_block maskSetup := symRun {} (slice 14 4) (foldPC 14) 4

abbrev coverRegs : List Reg := [.x5,.x6,.x7,.x10,.x16,.x20,.x21,.x22,.x23,.x26,.x28,.x31]

def required (l : Fin 4) := 2^((row91 l).m+3)-1
/-- Steps from `pcv 96` to the first mask load. -/
def initSteps (l : Fin 4) : Nat := if l.val % 2 = 0 then 16 else 19

structure Params (l : Fin 4) (t : MachineState) : Prop where
  x7 : t.getReg .x7 = BitVec.ofNat 64 (required l)
  x20 : t.getReg .x20 = ADDR_WOTS_DIGS
  x22 : t.getReg .x22 = 0#64
  x23 : t.getReg .x23 = BitVec.ofNat 64 (tabBase l)
  x26 : t.getReg .x26 = BitVec.ofNat 64 (row91 l).plain
  x31 : t.getReg .x31 = BitVec.ofNat 64 (htW l*4)

syntax "pv_tac" : tactic
macro_rules
  | `(tactic| pv_tac) => `(tactic| (simp (config := {zetaDelta := true}) only [Result.toState_getReg, Result.toState_pc, params.res, oddParams.res,
      RegFile.get, RegFile.set, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, Addr.toE_eval] <;> first | rfl | decide | (apply BitVec.eq_of_toNat_eq; simp [tabBase, RO_FOLD_ODD, RO_FOLD_EVEN, required, htW])))

theorem fold_init (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hF : Fr s0 s) (hR : LR s0 l tree lf s) (hp : s.pc = pcv 96) :
    ∃ t, Steps verifyImage s (initSteps l) (initSteps l) t ∧ t.pc = foldPC (maskIndex 0) ∧
      RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ Params l t ∧
      t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      t.getReg .x6 = digCursor l 0 ∧ t.getReg .x10 = rowCursor l 0 ∧ t.getReg .x16 = digCursor l 9 := by
  have st := stp b96 (by decide) s hp trivial
  let s1 := b96.res.toState s
  have r1 : RegsPreserved coverRegs s s1 := SymState.regsPreserved rfl _ _
  have x8 : s1.getReg .x8 = BitVec.ofNat 64 l.val := (r1 .x8 (by decide)).trans hR.x8
  have x9 : s1.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128*l.val) := (r1 .x9 (by decide)).trans hR.x9
  have ptr : s1.getReg .x9 + 112#64 = BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*14) := by
    rw [x9]; exact bv_ofNat_add _ _
  have sp := run_piece params (by decide) s1 rfl (by
    simp only [Result.obligs, params.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    rw [ptr]; exact ofNat_valid (by omega) (by omega))
  let u := params.res.toState s1
  have ru : RegsPreserved coverRegs s1 u := SymState.regsPreserved rfl _ _
  have u21 : u.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
    change s1.getMem (s1.getReg .x9 + 112#64) = _
    rw [ptr]
    exact (V.row hF l.isLt 14 (by decide))
  -- odd layers take the three parameter words at 11
  have mid : ∃ v k, Steps verifyImage u k k v ∧ k + 16 = initSteps l ∧ v.pc = foldPC 14 ∧
      RegsPreserved coverRegs u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ Params l v ∧
      v.getReg .x21 = u.getReg .x21 := by
    have h8 : u.getReg .x8 = BitVec.ofNat 64 l.val := (ru .x8 (by decide)).trans x8
    have e8 : s1.getReg .x8 = BitVec.ofNat 64 l.val := x8
    unfold initSteps
    fin_cases l
    · have pu : u.pc = foldPC 14 := by simp only [u, Result.toState_pc, params.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, e8]; decide
      exact ⟨u, 0, Steps.refl u, rfl, pu, RegsPreserved.refl _ _, fun _ => rfl,
        ⟨by pv_tac, by pv_tac, by pv_tac, by pv_tac, by simp only [u, Result.toState_getReg, params.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, e8]; decide, by pv_tac⟩, rfl⟩
    · have pu : u.pc = foldPC 11 := by simp only [u, Result.toState_pc, params.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, e8]; decide
      let v := oddParams.res.toState u
      exact ⟨v, 3, run_piece oddParams (by decide) u pu trivial, rfl, rfl, SymState.regsPreserved rfl _ _, fun _ => rfl,
        ⟨by pv_tac, by pv_tac, by pv_tac, by pv_tac, by simp only [v, u, Result.toState_getReg, params.res, oddParams.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, e8]; decide, by pv_tac⟩, rfl⟩
    · have pu : u.pc = foldPC 14 := by simp only [u, Result.toState_pc, params.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, e8]; decide
      exact ⟨u, 0, Steps.refl u, rfl, pu, RegsPreserved.refl _ _, fun _ => rfl,
        ⟨by pv_tac, by pv_tac, by pv_tac, by pv_tac, by simp only [u, Result.toState_getReg, params.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, e8]; decide, by pv_tac⟩, rfl⟩
    · have pu : u.pc = foldPC 11 := by simp only [u, Result.toState_pc, params.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, e8]; decide
      let v := oddParams.res.toState u
      exact ⟨v, 3, run_piece oddParams (by decide) u pu trivial, rfl, rfl, SymState.regsPreserved rfl _ _, fun _ => rfl,
        ⟨by pv_tac, by pv_tac, by pv_tac, by pv_tac, by simp only [v, u, Result.toState_getReg, params.res, oddParams.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, e8]; decide, by pv_tac⟩, rfl⟩
  obtain ⟨v, k, sv, hk, pv, rv, mv, pa, v21⟩ := mid
  have sw := run_piece maskSetup (by decide) v pv trivial
  let w := maskSetup.res.toState v
  have rw' : RegsPreserved [.x6,.x10,.x16] v w := SymState.regsPreserved rfl _ _
  have w6 : w.getReg .x6 = digCursor l 0 := by
    simp only [w, Result.toState_getReg, maskSetup.res, RegFile.get, RegFile.set, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod]
    rw [pa.x26, pa.x20, bv_shl_ofNat_eq _ 3 (by decide) (by have := (row91 l).shape.1; omega), digCursor,
      BitVec.add_comm, show (row91 l).plain * 2^3 = 8*((row91 l).plain+0) by ring]
  have total : Steps verifyImage s (1 + 11 + k + 4) (1 + 11 + k + 4) w := ((st.trans sp).trans sv).trans sw
  have hk' : 1 + 11 + k + 4 = initSteps l := by omega
  refine ⟨w, hk' ▸ total, rfl,
    ((r1.trans ru (c := coverRegs) (by decide) (by decide)).trans rv (c := coverRegs) (by decide) (by decide)).trans rw' (by decide) (by decide),
    fun a => (mv a).trans rfl, ⟨(rw' .x7 (by decide)).trans pa.x7, (rw' .x20 (by decide)).trans pa.x20,
      (rw' .x22 (by decide)).trans pa.x22, (rw' .x23 (by decide)).trans pa.x23,
      (rw' .x26 (by decide)).trans pa.x26, (rw' .x31 (by decide)).trans pa.x31⟩,
    ((rw' .x21 (by decide)).trans v21).trans u21, w6, ?_, ?_⟩
  · change v.getReg .x23 = _
    rw [pa.x23, rowCursor, Nat.zero_mul, Nat.add_zero]
  · have e : w.getReg .x16 = w.getReg .x6 + 72#64 := by
      simp only [w, Result.toState_getReg, maskSetup.res, RegFile.get, RegFile.set, E.eval, BinOp.eval]
    rw [e, w6, digCursor, digCursor, BitVec.add_assoc, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, bv_ofNat_add,
      show 8*((row91 l).plain+0)+72 = 8*((row91 l).plain+9) by ring]

def coveredPC := foldPC 27

theorem mask_covers (l : Fin 4) (ds : List Nat) (ok : WotsOK l ds) :
    scanMask (row91 l) ds 9 = BitVec.ofNat 64 (required l) ↔ Fold.FoldOK l ds := by
  rw [Fold.FoldOK, Fold.row_fin, S54F.Row.covers_iff ((wotsOK_iff l _).mp ok).2]
  have small : (row91 l).m + 3 ≤ 64 := by fin_cases l <;> decide
  have target (p : Nat) (hp : p < 64) :
      (BitVec.ofNat 64 (required l)).getLsbD p = decide (p < (row91 l).m+3) := by
    rw [required,BitVec.getLsbD_ofNat,decide_eq_true hp,Bool.true_and,Nat.testBit_two_pow_sub_one]
  constructor
  · intro eq p hp
    have h := hp.trans_le small
    apply (scan_bit (row91 l) ds p h 9).mp
    rw [eq,target p h,decide_eq_true hp]
  · intro cov
    apply BitVec.eq_of_getLsbD_eq
    intro p hp
    rw [target p hp]
    by_cases h : p < (row91 l).m+3
    · rw [decide_eq_true h]
      exact (scan_bit _ _ _ hp _).mpr (cov p h)
    · rw [decide_eq_false h,Bool.eq_false_iff]
      intro bit
      obtain ⟨c,_,lo,j,_,rfl⟩ := (scan_bit _ _ _ hp _).mp bit
      exact h ((row91 l).earlier lo j).1

shrincs_block maskTest := symRun {} (slice 26 1) (foldPC 26) 1

/-- Steps from `pcv 96` through the coverage test. -/
def coverSteps (l : Fin 4) : Nat := initSteps l + 73

/-- The parameters, the nine scheduled prefixes and the coverage test. Failure goes directly
to the common layer rejection code. -/
theorem coverage_run (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hF : Fr s0 s) (hR : LR s0 l tree lf s) (hp : s.pc = pcv 96)
    {ds : List Nat} (ok : WotsOK l ds) (dig : WDigs s ds (htL l)) :
    ∃ t, Steps verifyImage s (coverSteps l) (coverSteps l) t ∧
      t.pc = (if Fold.FoldOK l ds then coveredPC else pcv 240) ∧
      RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x20 = ADDR_WOTS_DIGS ∧ t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      t.getReg .x23 = BitVec.ofNat 64 (tabBase l) ∧ t.getReg .x26 = BitVec.ofNat 64 (row91 l).plain ∧
      t.getReg .x31 = BitVec.ofNat 64 (htW l*4) := by
  obtain ⟨u,st,pu,ru,mu,pa,u21,u6,u10,u16⟩ := fold_init V l hF hR hp
  obtain ⟨v,su,pv,rv,mv,_,_,v22⟩ := mask_scan l ds ok u pu
    (fun j hj => (mu _).trans (V.rodata hF j hj)) u6 u10 u16 pa.x31 pa.x22
    (fun i hi => (mu _).trans (dig i hi)) 9 le_rfl
  have sv := run_piece maskTest (by decide) v pv trivial
  let w := maskTest.res.toState v
  have pw : w.pc = if Fold.FoldOK l ds then coveredPC else pcv 240 := by
    change (if (v.getReg .x22 != v.getReg .x7) = true then pcv 240 else foldPC 27) = _
    rw [v22, (rv .x7 (by decide)).trans pa.x7]
    by_cases h : Fold.FoldOK l ds
    · rw [if_pos h, (mask_covers l ds ok).mpr h]; simp [coveredPC]
    · rw [if_neg h]
      have ne : scanMask (row91 l) ds 9 ≠ BitVec.ofNat 64 (required l) := fun e => h ((mask_covers l ds ok).mp e)
      simp [ne]
  have rw' : RegsPreserved [] v w := SymState.regsPreserved rfl _ _
  have rr : RegsPreserved coverRegs s w :=
    (ru.trans (rv.mono (c₂ := coverRegs) (by decide)) (c := coverRegs) (by decide) (by decide)).trans rw' (by decide) (by decide)
  have keep (r : Reg) (h : r ∉ maskRegs) : w.getReg r = u.getReg r := (rw' r (by simp)).trans (rv r h)
  refine ⟨w, by unfold coverSteps; exact (st.trans su).trans sv, pw, rr, fun a => (mv a).trans (mu a),
    (keep .x20 (by decide)).trans pa.x20, (keep .x21 (by decide)).trans u21,
    (keep .x23 (by decide)).trans pa.x23, (keep .x26 (by decide)).trans pa.x26,
    (keep .x31 (by decide)).trans pa.x31⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
