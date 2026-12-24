-- Modified 2026-12-18 by Kasimir. Verify the 448-step clipped row and use paired middle ranks.
-- Modified 2026-12-17. Use the 144-word verifier fold from yukonautominer PR 1012 (a058aedc, submission 775fe7aa) at 0x2cdc.
-- Modified 2026-12-16. Share verifier preparation and initialize the chain and pair cursors.
-- Modified 2026-12-16. Read the nine coverage masks in a loop with biased cursors.
-- Modified 2026-12-16. Share verifier chain setup across both schedules and relink both loops.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.S54F.Correct
set_option debug.skipKernelTC true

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

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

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


abbrev row91 (l : Fin 4) : S54F.Row :=
  ⟨l,[12,2,1,0].getD l 0,[448,398,443,398].getD l 0⟩

theorem row_fin (l : Fin 4) : PairedVerify.row l = row91 l := by
  fin_cases l <;> rfl

theorem paired_word (l : Fin 4) (ds : List Nat) :
    PairedVerify.WotsOK l ds ↔ ds.length = (row91 l).size ∧
      (row91 l).Valid (fun i => ds.getD i 0) := by
  rw [PairedVerify.WotsOK,row_fin]

private theorem table_shared (l : Fin 4) :
    paddedFoldTable (S54F.package91 l) = paddedFoldTable (row91 l) := by
  have pm (c d : Nat) :
      foldPrefixMask (S54F.package91 l) c d = foldPrefixMask (row91 l) c d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [foldPrefixMask,foldPrefixMask,ih] <;> rfl
  have rt (i : Nat) : foldTableRow (S54F.package91 l) i = foldTableRow (row91 l) i := by
    unfold foldTableRow
    dsimp only
    apply List.flatMap_congr
    intro d _
    rw [pm] <;> rfl
  have all : foldTable (S54F.package91 l) = foldTable (row91 l) := by
    rw [foldTable,foldTable,funext rt]
  rw [paddedFoldTable,paddedFoldTable,all]

/-- Each address gives the payload of the next pair and the coverage through this digit. -/
theorem fold_entry {s : MachineState} (ro : RodataAt s) (l : Fin 4) {i d : Nat}
    (hi : i < 9) (hd : d < htW l) :
    let a := tabBase l + tabOffset l i d
    let r := row91 l
    (s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64 = BitVec.ofNat 64 (payload r i d) ∧
    (s.getHalfword (BitVec.ofNat 64 (a+2))).zeroExtend 64 =
      BitVec.ofNat 64 (foldPrefixMask r (r.plain+i) d) := by
  intro a r
  have x : (tabBase l, paddedFoldTable r) ∈ dataSections := by
    have ht : 1-l.val%2 < dataSections.length := by fin_cases l <;> decide +kernel
    have eq := foldTable_link l
    rw [table_shared] at eq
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

/-! ### Nine mask loads in the looped verifier body -/


def foldPC (i : Nat) := VF_PC_fold + BitVec.ofNat 64 (4*i)
def initSteps (l : Fin 4) : Nat := if l.val % 2 = 0 then 16 else 19
def coveredPC (_ : Fin 4) := foldPC 29

private def slice (i n : Nat) := (foldWords.drop i).take n

private theorem run_piece {i n : Nat} {r : Result}
    (sym : symRun {} (slice i n) (foldPC i) n = some r)
    (bound : i+n ≤ 144) (s : MachineState) (pc : s.pc = foldPC i) (ob : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound sym (CodeAt.sub codeAt_fold i n (by rw [foldWords_length]; exact bound)) s pc ob

private theorem succPC (j : Nat) : foldPC j + 4#64 = foldPC (j+1) := by
  rw [foldPC, foldPC, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]

shrincs_block b96 := symRun { noAlias := true } (sl 96 1) (pcv 96) 60
shrincs_block s1Head := symRun {} (slice 0 10) (foldPC 0) 10
shrincs_block s1Odd := symRun {} (slice 10 3) (foldPC 10) 3
shrincs_block s1Init := symRun {} (slice 13 5) (foldPC 13) 5
shrincs_block maskLoad := symRun {} (slice 18 3) (foldPC 18) 3
shrincs_block maskStep := symRun {} (slice 22 5) (foldPC 22) 5
shrincs_block maskTest := symRun {} (slice 27 1) (foldPC 27) 1
shrincs_block maskRej := symRun {} (slice 28 1) (foldPC 28) 1

private theorem lhu_mask_word : foldWords[21]? = some 0x00035383#32 := rfl

abbrev maskRegs : List Reg := [.x6,.x7,.x10,.x11,.x12,.x22]
abbrev coverRegs : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x14,.x17,.x20,.x21,.x22,.x23]

private def required (l : Fin 4) := 2^((row91 l).m+3)-1

private theorem mask_one (l : Fin 4) (i d : Nat) (hi : i < 9) (hd : d < htW l)
    (s : MachineState) (pc : s.pc = foldPC 18)
    (ro : RodataAt s)
    (h10 : s.getReg .x10 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+i)))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (tabBase l + i*(htW l*4) + 2))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (9 - i))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (htW l*4))
    (dig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+i))) = BitVec.ofNat 64 d) :
    ∃ t, Steps verifyImage s 9 9 t ∧ t.pc = (if i + 1 = 9 then foldPC 27 else foldPC 18) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+(i+1))) ∧
      t.getReg .x11 = BitVec.ofNat 64 (tabBase l + (i+1)*(htW l*4) + 2) ∧
      t.getReg .x12 = BitVec.ofNat 64 (9 - (i+1)) ∧
      t.getReg .x22 = s.getReg .x22 ||| BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain+i) d) := by
  have hp := (row91 l).shape
  have b := tabBounds l
  have mem : MEMORY_BYTES = 2^24 := rfl
  have hwid : htW l ≤ 54 := by fin_cases l <;> decide
  have st := run_piece maskLoad (by decide) s pc (by
    simp only [Result.obligs, maskLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, h10, and_true]
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
    exact ofNat_valid (by omega) (by omega))
  let u := maskLoad.res.toState s
  have ru : RegsPreserved maskRegs s u := SymState.regsPreserved rfl s _
  have addr : u.getReg .x6 = BitVec.ofNat 64 (tabBase l + tabOffset l i d + 2) := by
    simp only [u, Result.toState_getReg, maskLoad.res, RegFile.get, E.eval, BinOp.eval,
      Addr.toE_eval, Addr.eval, BitVec.add_zero, h10, dig, h11, BitVec.reduceToNat, Nat.reduceMod]
    rw [bv_shl_ofNat_eq d 2 (by decide) (by omega), bv_ofNat_add]
    congr 1; unfold tabOffset; omega
  have acc : accessValid (u.getReg .x6 + signExtend12 0#12) 2 = true := by
    have := Nat.mul_le_mul_right (htW l*4) hi
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm 4] at b
    rw [addr, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    unfold tabOffset
    rw [← Nat.mul_assoc] at this ⊢
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let z := BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain+i) d)
  let v := (u.setReg .x7 z).setPC (u.pc+4)
  have su : Steps verifyImage u 1 1 v := by
    have hf : fetch verifyImage u = some (.base (.LHU .x7 .x6 0#12)) :=
      (CodeAt.fetch_at codeAt_fold 21 _ lhu_mask_word u rfl).trans rfl
    have step : ordinaryStep u (.base (.LHU .x7 .x6 0#12)) = some v := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, acc, ↓reduceIte, execInstrBr]
      rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, addr,
        (fold_entry (s := u) (fun j hj => ro j hj) l hi hd).2]
    exact Steps.step hf step (Steps.refl _)
  have pv : v.pc = foldPC 22 := succPC 21
  have rv : RegsPreserved maskRegs u v := setReg_regsPreserved (clob := maskRegs) (rd := .x7) (by decide) u z
  have sv := run_piece maskStep (by decide) v pv trivial
  let t := maskStep.res.toState v
  have rt : RegsPreserved maskRegs v t := SymState.regsPreserved rfl v _
  have v10 : v.getReg .x10 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+i)) := h10
  have v11 : v.getReg .x11 = BitVec.ofNat 64 (tabBase l + i*(htW l*4) + 2) := h11
  have v12 : v.getReg .x12 = BitVec.ofNat 64 (9 - i) := h12
  have v14 : v.getReg .x14 = BitVec.ofNat 64 (htW l*4) := h14
  have v22 : v.getReg .x22 = s.getReg .x22 := rfl
  have t12 : t.getReg .x12 = BitVec.ofNat 64 (9 - (i+1)) := by
    simp only [t, Result.toState_getReg, maskStep.res, RegFile.get, E.eval, BinOp.eval, v12]
    rw [show 9 - i = (9 - (i + 1)) + 1 by omega]
    exact bv_add_neg_one (by omega)
  refine ⟨t, (st.trans su).trans sv, ?_,
    (ru.trans rv (c := maskRegs) (by decide) (by decide)).trans rt (by decide) (by decide),
    fun _ => rfl, ?_, ?_, t12, ?_⟩
  · have h12' : v.getReg .x12 + 18446744073709551615#64 = BitVec.ofNat 64 (9 - (i+1)) := t12
    simp only [t, Result.toState_pc, maskStep.res, E.eval, BinOp.eval, CmpOp.eval, h12', bne_iff_ne]
    by_cases h9 : i + 1 = 9
    · rw [if_pos h9, show 9 - (i + 1) = 0 by omega]; rfl
    · rw [if_neg h9, if_pos (ofNat_ne (b := 0) (by omega) (by decide) (by omega))]; rfl
  · simp only [t, Result.toState_getReg, maskStep.res, RegFile.get, E.eval, BinOp.eval, v10]
    rw [BitVec.add_assoc, bv_ofNat_add, show 8 * ((row91 l).plain + i) + 8 = 8 * ((row91 l).plain + (i + 1)) by omega]
  · simp only [t, Result.toState_getReg, maskStep.res, RegFile.get, E.eval, BinOp.eval, v11, v14]
    rw [bv_ofNat_add]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
  · simp only [t, Result.toState_getReg, maskStep.res, RegFile.get, E.eval, BinOp.eval, v22]; rfl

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

theorem mask_scan (l : Fin 4) (ds : List Nat) (ok : PairedVerify.WotsOK l ds)
    (s : MachineState) (pc : s.pc = foldPC 18) (ro : RodataAt s)
    (h10 : s.getReg .x10 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*(row91 l).plain))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (tabBase l + 2))
    (h12 : s.getReg .x12 = 9#64)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (htW l*4))
    (h22 : s.getReg .x22 = 0#64) (dig : WDigs s ds (htL l)) (n : Nat) (hn : n ≤ 9) :
    ∃ t, Steps verifyImage s (9*n) (9*n) t ∧
      t.pc = (if n = 9 then foldPC 27 else foldPC 18) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+n)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (tabBase l + n*(htW l*4) + 2) ∧
      t.getReg .x12 = BitVec.ofNat 64 (9 - n) ∧
      t.getReg .x22 = scanMask (row91 l) ds n := by
  induction n with
  | zero =>
    exact ⟨s, Steps.refl s, pc, RegsPreserved.refl _ _, fun _ => rfl, h10, by simpa using h11, h12, h22⟩
  | succ i ih =>
    obtain ⟨u,st,pu,ru,mu,u10,u11,u12,u22⟩ := ih (by omega)
    rw [if_neg (by omega)] at pu
    have len : (row91 l).plain + 9 = htL l := (row91 l).shape.2.1
    have hc : (row91 l).plain+i < htL l := by omega
    have hd := PairedVerify.digit_lt l.isLt ok hc
    obtain ⟨t, su, pt, rt, mt, t10, t11, t12, t22⟩ := mask_one l i _ hn hd u pu
      (fun j hj => (mu _).trans (ro j hj)) u10 u11 u12
      ((ru .x14 (by decide)).trans h14) ((mu _).trans (dig _ hc))
    rw [Nat.mul_succ]
    refine ⟨t, st.trans su, pt, ru.trans rt (by decide) (by decide), fun a => (mt a).trans (mu a),
      t10, t11, t12, ?_⟩
    rw [t22, u22, scanMask]

theorem fold_init (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hF : Fr s0 s) (hR : LR s0 l tree lf s) (hp : s.pc = pcv 96) :
    ∃ t, Steps verifyImage s (initSteps l) (initSteps l) t ∧ t.pc = foldPC 18 ∧
      RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x1 = BitVec.ofNat 64 (row91 l).plain ∧
      t.getReg .x10 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*(row91 l).plain) ∧
      t.getReg .x11 = BitVec.ofNat 64 (tabBase l + 2) ∧
      t.getReg .x12 = 9#64 ∧
      t.getReg .x14 = BitVec.ofNat 64 (htW l*4) ∧
      t.getReg .x17 = BitVec.ofNat 64 (required l) ∧
      t.getReg .x20 = ADDR_WOTS_DIGS ∧ t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      t.getReg .x22 = 0#64 ∧ t.getReg .x23 = BitVec.ofNat 64 (tabBase l) := by
  have st0 := stp b96 (by decide) s hp trivial
  let u0 := b96.res.toState s
  have ru0 : RegsPreserved coverRegs s u0 := SymState.regsPreserved rfl s _
  have ptr : u0.getReg .x9 + 112#64 = BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*14) := by
    rw [show u0.getReg .x9 = s.getReg .x9 from rfl, hR.x9]; exact bv_ofNat_add _ _
  have st1 := run_piece s1Head (by decide) u0 rfl (by
    simp only [Result.obligs, s1Head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr, and_true]
    exact ofNat_valid (by omega) (by omega))
  let u1 := s1Head.res.toState u0
  have ru1 : RegsPreserved coverRegs u0 u1 := SymState.regsPreserved rfl u0 _
  have u1_x21 : u1.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
    change u0.getMem (u0.getReg .x9 + 112#64) = _
    rw [ptr]; exact V.row hF l.isLt 14 (by decide)
  have u1_x1 : u1.getReg .x1 = BitVec.ofNat 64 (row91 l).plain := by
    change (s.getReg .x8 &&& 1#64) + 12#64 = _
    rw [hR.x8]; fin_cases l <;> rfl
  have u1_pc : u1.pc = if l.val % 2 = 0 then foldPC 13 else foldPC 10 := by
    change (if ((s.getReg .x8 &&& 1#64) == 0#64) = true then foldPC 13 else foldPC 10) = _
    rw [hR.x8]; fin_cases l <;> rfl
  have idr : ∀ r ∈ coverRegs, r ∈ coverRegs := fun _ h => h
  have finish (v : MachineState) (st : Steps verifyImage s (initSteps l - 5) (initSteps l - 5) v)
      (pv : v.pc = foldPC 13) (rv : RegsPreserved coverRegs s v) (mv : ∀ a, v.getMem a = s.getMem a)
      (v1 : v.getReg .x1 = BitVec.ofNat 64 (row91 l).plain)
      (v14 : v.getReg .x14 = BitVec.ofNat 64 (htW l*4))
      (v17 : v.getReg .x17 = BitVec.ofNat 64 (required l))
      (v20 : v.getReg .x20 = ADDR_WOTS_DIGS)
      (v21 : v.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)))
      (v23 : v.getReg .x23 = BitVec.ofNat 64 (tabBase l)) :
      ∃ t, Steps verifyImage s (initSteps l) (initSteps l) t ∧ t.pc = foldPC 18 ∧
        RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
        t.getReg .x1 = BitVec.ofNat 64 (row91 l).plain ∧
        t.getReg .x10 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*(row91 l).plain) ∧
        t.getReg .x11 = BitVec.ofNat 64 (tabBase l + 2) ∧
        t.getReg .x12 = 9#64 ∧
        t.getReg .x14 = BitVec.ofNat 64 (htW l*4) ∧
        t.getReg .x17 = BitVec.ofNat 64 (required l) ∧
        t.getReg .x20 = ADDR_WOTS_DIGS ∧ t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
        t.getReg .x22 = 0#64 ∧ t.getReg .x23 = BitVec.ofNat 64 (tabBase l) := by
    have si := run_piece s1Init (by decide) v pv trivial
    let t := s1Init.res.toState v
    have rt : RegsPreserved coverRegs v t := SymState.regsPreserved rfl v _
    have hsum : initSteps l - 5 + 5 = initSteps l := by unfold initSteps; split <;> decide
    refine ⟨t, Steps.of_eq (st.trans si) hsum hsum, rfl, rv.trans rt idr idr, mv,
      v1, ?_, ?_, rfl, v14, v17, v20, v21, rfl, v23⟩
    · simp only [t, Result.toState_getReg, s1Init.res, RegFile.get, E.eval, BinOp.eval, v1, v20]
      fin_cases l <;> rfl
    · simp only [t, Result.toState_getReg, s1Init.res, RegFile.get, E.eval, BinOp.eval, v23]
      fin_cases l <;> rfl
  by_cases hev : l.val % 2 = 0
  · rw [if_pos hev] at u1_pc
    have hsub : initSteps l - 5 = 11 := by unfold initSteps; rw [if_pos hev]
    refine finish u1 (Steps.of_eq (st0.trans st1) (by rw [hsub]; rfl) (by rw [hsub]; rfl)) u1_pc (ru0.trans ru1 idr idr)
      (fun _ => rfl) u1_x1 ?_ ?_ rfl u1_x21 ?_
    all_goals fin_cases l <;> simp at hev <;> rfl
  · rw [if_neg hev] at u1_pc
    have st2 := run_piece s1Odd (by decide) u1 u1_pc trivial
    let u2 := s1Odd.res.toState u1
    have ru2 : RegsPreserved coverRegs u1 u2 := SymState.regsPreserved rfl u1 _
    have hsub : initSteps l - 5 = 14 := by unfold initSteps; rw [if_neg hev]
    refine finish u2 (Steps.of_eq ((st0.trans st1).trans st2) (by rw [hsub]; rfl) (by rw [hsub]; rfl)) rfl
      ((ru0.trans ru1 idr idr).trans ru2 idr idr) (fun _ => rfl) u1_x1 ?_ ?_ rfl u1_x21 ?_
    · change 172#64 = _; fin_cases l <;> simp at hev <;> rfl
    · change 1023#64 = _; fin_cases l <;> simp at hev <;> rfl
    · change (0xff42a0#64 + 18446744073709550064#64) = _; fin_cases l <;> simp at hev <;> rfl

theorem mask_covers (l : Fin 4) (ds : List Nat) (ok : PairedVerify.WotsOK l ds) :
    scanMask (row91 l) ds 9 = BitVec.ofNat 64 (required l) ↔ PairedVerify.FoldOK l ds := by
  rw [PairedVerify.FoldOK, row_fin, S54F.Row.covers_iff ((paired_word l _).mp ok).2]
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

/-- After the rank decoder, the shared mask loop tests all nine scheduled prefixes.
Failure goes directly to the common layer rejection code. -/
theorem coverage_run (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hF : Fr s0 s) (hR : LR s0 l tree lf s) (hp : s.pc = pcv 96)
    {ds : List Nat} (ok : PairedVerify.WotsOK l ds) (dig : WDigs s ds (htL l)) :
    ∃ t, Steps verifyImage s (if PairedVerify.FoldOK l ds then initSteps l + 82 else initSteps l + 83)
        (if PairedVerify.FoldOK l ds then initSteps l + 82 else initSteps l + 83) t ∧
      t.pc = (if PairedVerify.FoldOK l ds then coveredPC l else pcv 240) ∧
      RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x1 = BitVec.ofNat 64 (row91 l).plain ∧
      t.getReg .x20 = ADDR_WOTS_DIGS ∧ t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      t.getReg .x23 = BitVec.ofNat 64 (tabBase l) := by
  obtain ⟨u,st,pu,ru,mu,u1,u10,u11,u12,u14,u17,u20,u21,u22,u23⟩ := fold_init V l hF hR hp
  obtain ⟨v,su,pv,rv,mv,_,_,_,v22⟩ := mask_scan l ds ok u pu
    (fun j hj => (mu _).trans (V.rodata hF j hj)) u10 u11 u12 u14 u22
    (fun i hi => (mu _).trans (dig i hi)) 9 le_rfl
  rw [if_pos rfl] at pv
  have sv := run_piece maskTest (by decide) v pv trivial
  let w := maskTest.res.toState v
  have v17 : v.getReg .x17 = BitVec.ofNat 64 (required l) := (rv .x17 (by decide)).trans u17
  have pw : w.pc = if PairedVerify.FoldOK l ds then coveredPC l else foldPC 28 := by
    change (if (v.getReg .x22 == v.getReg .x17) = true then coveredPC l else foldPC 28) = _
    simp only [v22, v17, beq_iff_eq, mask_covers l ds ok]
  have rw' : RegsPreserved coverRegs v w := SymState.regsPreserved rfl _ _
  have rw : RegsPreserved coverRegs s w :=
    (ru.trans rv (c := coverRegs) (by decide) (by decide)).trans rw' (by decide) (by decide)
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (mv a).trans (mu a)
  have w1 : w.getReg .x1 = BitVec.ofNat 64 (row91 l).plain := (rv .x1 (by decide)).trans u1
  have w20 : w.getReg .x20 = ADDR_WOTS_DIGS := (rv .x20 (by decide)).trans u20
  have w21 : w.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := (rv .x21 (by decide)).trans u21
  have w23 : w.getReg .x23 = BitVec.ofNat 64 (tabBase l) := (rv .x23 (by decide)).trans u23
  split_ifs at pw ⊢
  · exact ⟨w, Steps.of_eq ((st.trans su).trans sv) (by change initSteps l + 9*9 + 1 = _; omega)
      (by change initSteps l + 9*9 + 1 = _; omega), pw, rw, mw, w1, w20, w21, w23⟩
  · have sw := run_piece maskRej (by decide) w pw trivial
    have rr : RegsPreserved coverRegs w (maskRej.res.toState w) := SymState.regsPreserved rfl _ _
    exact ⟨_, Steps.of_eq (((st.trans su).trans sv).trans sw)
      (by change initSteps l + 9*9 + 1 + 1 = _; omega)
      (by change initSteps l + 9*9 + 1 + 1 = _; omega), rfl,
      rw.trans rr (by decide) (by decide), mw, w1, w20, w21, w23⟩


end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
