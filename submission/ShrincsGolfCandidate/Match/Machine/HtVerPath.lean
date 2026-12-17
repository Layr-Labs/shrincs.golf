-- Modified 2026-12-17 (Yukon, link V1): verifier fold rolled into counted pair/mask loops (829 -> 214 words), after ty-perbole's PR 1006 (submission d31e404c); fold code and proofs adapted from their files; base Yukon link U3 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-16. Share verifier preparation and initialize the chain and pair cursors.
-- Modified 2026-12-16. Read the nine coverage masks in a loop with biased cursors.
-- Modified 2026-12-16. Share verifier chain setup across both schedules and relink both loops.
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

/-! ### Nine mask loads in each verifier loop -/

abbrev row91 (l : Fin 4) := S54F.package91 l
def startIndex (l : Fin 4) : Nat := if l.val % 2 = 0 then 4 else 23
def foldPC (i : Nat) := VF_PC_fold + BitVec.ofNat 64 (4*i)
private def scanHead (l : Fin 4) := startIndex l + 7
def maskIndex (l : Fin 4) (i : Nat) := if i = 9 then startIndex l + 15 else scanHead l

-- Bias the digit cursor by nine words and the table cursor by nine rows.
-- Their final values are the two pointers required by chain setup.
def digCursor (i : Nat) : Word := BitVec.ofNat 64 (0x1218 + 8*i)
def rowCursor (l : Fin 4) (i : Nat) : Word :=
  BitVec.ofNat 64 (tabBase l - 9*(htW l*4) + i*(htW l*4))

private def digitAddr (l : Fin 4) : Addr :=
  ⟨some (.reg .x5), BitVec.ofNat 64 (8*((row91 l).plain+9))⟩

private def maskResult (l : Fin 4) : Result :=
  let src := digitAddr l
  let ptr := E.bin .add (.bin .sll src.toE.ld (.c 2#64)) (.reg .x23)
  ⟨⟨RegFile.init.set .x6 ptr, [], [.valid src 8]⟩,
    .c (foldPC (scanHead l + 3)), .fuel, 3, 3⟩

private def maskTail (l : Fin 4) : Result :=
  let cur := E.bin .add (.reg .x5) (.c 8#64)
  let row := E.bin .add (.reg .x23) (.c (BitVec.ofNat 64 (htW l*4)))
  let r := RegFile.init.set .x22 (.bin .or (.reg .x22) (.reg .x7))
  ⟨⟨(r.set .x5 cur).set .x23 row, [], []⟩,
    .ite .ne cur (.reg .x20) (.c (foldPC (scanHead l))) (.c (foldPC (startIndex l + 15))), .branch, 4, 4⟩

private def maskChecked (l : Fin 4) :=
  let j := scanHead l
  let off := 9*(htW l*4)+2
  symRun {} ((foldWords.drop j).take 3) (foldPC j) 3 = some (maskResult l) ∧
  (∃ w, foldWords[j+3]? = some w ∧
    decodeInstruction w = some (.base (.LHU .x7 .x6 (BitVec.ofNat 12 off)))) ∧
  signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off ∧
  symRun {} ((foldWords.drop (j+4)).take 4) (foldPC (j+4)) 4 = some (maskTail l)

private theorem checked (l : Fin 4) : maskChecked l := by
  fin_cases l <;> exact ⟨rfl, ⟨_,rfl,rfl⟩, rfl, rfl⟩

private theorem succPC (j : Nat) : foldPC j + 4#64 = foldPC (j+1) := by
  rw [foldPC, foldPC, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]

abbrev maskRegs : List Reg := [.x5,.x6,.x7,.x22,.x23]

private theorem mask_one (l : Fin 4) (i d : Nat) (hi : i < 9) (hd : d < htW l)
    (s : MachineState) (pc : s.pc = foldPC (maskIndex l i))
    (ro : RodataAt s) (h20 : s.getReg .x20 = ADDR_WOTS_DIGS)
    (h5 : s.getReg .x5 = digCursor i) (h23 : s.getReg .x23 = rowCursor l i)
    (dig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+i))) = BitVec.ofNat 64 d) :
    ∃ t, Steps verifyImage s 8 8 t ∧ t.pc = foldPC (maskIndex l (i+1)) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x5 = digCursor (i+1) ∧ t.getReg .x23 = rowCursor l (i+1) ∧
      t.getReg .x22 = s.getReg .x22 ||| BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain+i) d) := by
  obtain ⟨c1, ⟨w, hw, dec⟩, ext, last⟩ := checked l
  have hp := (row91 l).shape
  have b := tabBounds l
  have mem : MEMORY_BYTES = 2^24 := rfl
  have hwid : htW l ≤ 54 := by fin_cases l <;> decide
  have bound : scanHead l + 3 ≤ foldWords.length := by
    rw [foldWords_length]; fin_cases l <;> decide
  rw [maskIndex,if_neg (by omega : i ≠ 9)] at pc
  have ptr : s.getReg .x5 + BitVec.ofNat 64 (8*((row91 l).plain+9)) =
      ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+i)) := by
    rw [h5,digCursor, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl,
      bv_ofNat_add,bv_ofNat_add]
    congr 1
    omega
  have st := symRun_sound c1 (CodeAt.sub codeAt_fold (scanHead l) 3 bound) s pc (by
    change accessValid (s.getReg .x5 + BitVec.ofNat 64 (8*((row91 l).plain+9))) 8 = true
    rw [ptr, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
    exact ofNat_valid (by omega) (by omega))
  let u := (maskResult l).toState s
  have ru : RegsPreserved maskRegs s u := SymState.regsPreserved rfl s _
  have addr : u.getReg .x6 + signExtend12 (BitVec.ofNat 12 (9*(htW l*4)+2)) =
      BitVec.ofNat 64 (tabBase l + tabOffset l i d + 2) := by
    simp only [u, Result.toState_getReg, maskResult, RegFile.get, RegFile.set, E.eval, BinOp.eval, Addr.toE_eval, digitAddr, Addr.eval, BitVec.reduceToNat, Nat.reduceMod]
    have enough : 9*(htW l*4) ≤ tabBase l := by fin_cases l <;> decide
    rw [ptr, dig, h23, rowCursor, ext, bv_shl_ofNat_eq d 2 (by decide) (by omega), bv_ofNat_add, bv_ofNat_add]
    congr 1
    unfold tabOffset
    omega
  have acc : accessValid (u.getReg .x6 + signExtend12 (BitVec.ofNat 12 (9*(htW l*4)+2))) 2 = true := by
    have := Nat.mul_le_mul_right (htW l*4) hi
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm 4] at b
    rw [addr]
    unfold tabOffset
    rw [← Nat.mul_assoc] at this ⊢
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let z := BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain+i) d)
  let v := (u.setReg .x7 z).setPC (u.pc+4)
  have su : Steps verifyImage u 1 1 v := by
    have hf := (CodeAt.fetch_at codeAt_fold _ w hw u rfl).trans dec
    have step : ordinaryStep u (.base (.LHU .x7 .x6 (BitVec.ofNat 12 (9*(htW l*4)+2)))) = some v := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, acc, ↓reduceIte, execInstrBr]
      rw [addr, (fold_entry (s := u) (fun j hj => ro j hj) l hi hd).2]
    exact Steps.step hf step (Steps.refl _)
  have pv : v.pc = foldPC (scanHead l+4) := succPC (scanHead l+3)
  let t := (maskTail l).toState v
  have sv : Steps verifyImage v 4 4 t :=
    symRun_sound last (CodeAt.sub codeAt_fold (scanHead l+4) 4
      (by rw [foldWords_length]; fin_cases l <;> decide)) v pv trivial
  have rv : RegsPreserved maskRegs u v := setReg_regsPreserved (clob := maskRegs) (rd := .x7) (by decide) u z
  have rt : RegsPreserved maskRegs v t := SymState.regsPreserved rfl v _
  have inc : s.getReg .x5 + 8#64 = digCursor (i+1) := by
    change s.getReg .x5 + BitVec.ofNat 64 8 = digCursor (i+1)
    rw [h5,digCursor,digCursor,bv_ofNat_add]
    congr 1
  have adv : s.getReg .x23 + BitVec.ofNat 64 (htW l*4) = rowCursor l (i+1) := by
    rw [h23,rowCursor,rowCursor,bv_ofNat_add,Nat.succ_mul i (htW l*4),Nat.add_assoc]
  refine ⟨t, (st.trans su).trans sv, ?_, (ru.trans rv (c := maskRegs) (by decide) (by decide)).trans rt
    (by decide) (by decide), fun _ => rfl, inc, adv, rfl⟩
  change (if (s.getReg .x5 + 8#64 != s.getReg .x20) = true then foldPC (scanHead l)
    else foldPC (startIndex l + 15)) = _
  rw [inc,h20]
  interval_cases i <;> rfl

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
    (s : MachineState) (pc : s.pc = foldPC (maskIndex l 0)) (ro : RodataAt s)
    (h20 : s.getReg .x20 = ADDR_WOTS_DIGS) (h5 : s.getReg .x5 = digCursor 0) (h23 : s.getReg .x23 = rowCursor l 0)
    (h22 : s.getReg .x22 = 0#64) (dig : WDigs s ds (htL l)) (n : Nat) (hn : n ≤ 9) :
    ∃ t, Steps verifyImage s (8*n) (8*n) t ∧ t.pc = foldPC (maskIndex l n) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x5 = digCursor n ∧ t.getReg .x23 = rowCursor l n ∧
      t.getReg .x22 = scanMask (row91 l) ds n := by
  induction n with
  | zero => exact ⟨s, Steps.refl s, pc, RegsPreserved.refl _ _, fun _ => rfl, h5, h23, h22⟩
  | succ i ih =>
    obtain ⟨u,st,pu,ru,mu,u5,u23,u22⟩ := ih (by omega)
    have len : (row91 l).plain + 9 = htL l := (row91 l).shape.2.1
    have hc : (row91 l).plain+i < htL l := by omega
    have hd := ((Bud.wots_cut l.isLt ds).mp ok).2.1 _ hc
    obtain ⟨t, su, pt, rt, mt, t5, t23, t22⟩ := mask_one l i _ hn (hd.trans_le (Nat.sub_le _ _)) u pu
      (fun j hj => (mu _).trans (ro j hj)) ((ru .x20 (by decide)).trans h20)
      u5 u23 ((mu _).trans (dig _ hc))
    rw [Nat.mul_succ]
    refine ⟨t, st.trans su, pt, ru.trans rt (by decide) (by decide), fun a => (mt a).trans (mu a), t5, t23, ?_⟩
    rw [t22, u22, scanMask]

/-! ### Dispatch and rejection before the first chain -/

private def slice (i n : Nat) := (foldWords.drop i).take n

private theorem run_piece {i n : Nat} {r : Result}
    (sym : symRun {} (slice i n) (foldPC i) n = some r)
    (bound : i+n ≤ 214) (s : MachineState) (pc : s.pc = foldPC i) (ob : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound sym (CodeAt.sub codeAt_fold i n (by rw [foldWords_length]; exact bound)) s pc ob

shrincs_block b96 := symRun { noAlias := true } (sl 96 1) (pcv 96) 60
shrincs_block parity := symRun {} (slice 0 2) (foldPC 0) 2
shrincs_block oddJump := symRun {} (slice 2 1) (foldPC 2) 1
shrincs_block evenJump := symRun {} (slice 3 1) (foldPC 3) 1

abbrev coverRegs : List Reg := [.x5,.x6,.x7,.x20,.x21,.x22,.x23]

theorem fold_dispatch (l : Fin 4) (s : MachineState) (hp : s.pc = pcv 96)
    (hx : s.getReg .x8 = BitVec.ofNat 64 l.val) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = foldPC (startIndex l) ∧
      RegsPreserved coverRegs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := stp b96 (by decide) s hp trivial
  have su := run_piece parity (by decide) (b96.res.toState s) rfl trivial
  let v := parity.res.toState (b96.res.toState s)
  have pv : v.pc = if l.val%2 = 0 then foldPC 3 else foldPC 2 := by
    change (if (s.getReg .x8 &&& 1#64 == 0#64) = true then foldPC 3 else foldPC 2) = _
    rw [hx]; fin_cases l <;> rfl
  have rv : RegsPreserved coverRegs s v := by
    have r : RegsPreserved coverRegs (b96.res.toState s) v := SymState.regsPreserved rfl _ _
    have r0 : RegsPreserved coverRegs s (b96.res.toState s) := SymState.regsPreserved rfl _ _
    exact r0.trans r (by decide) (by decide)
  have idr : ∀ x ∈ coverRegs, x ∈ coverRegs := fun _ h => h
  unfold startIndex
  split_ifs at pv ⊢
  · have step := run_piece evenJump (by decide) v pv trivial
    have rr : RegsPreserved coverRegs v (evenJump.res.toState v) := SymState.regsPreserved rfl v _
    exact ⟨_, (st.trans su).trans step, rfl, rv.trans rr idr idr, fun _ => rfl⟩
  · have step := run_piece oddJump (by decide) v pv trivial
    have rr : RegsPreserved coverRegs v (oddJump.res.toState v) := SymState.regsPreserved rfl v _
    exact ⟨_, (st.trans su).trans step, rfl, rv.trans rr idr idr, fun _ => rfl⟩

private def startResult (l : Fin 4) : Result :=
  let a : Addr := ⟨some (.reg .x9), 112#64⟩
  let r := (RegFile.init.set .x20 (.c ADDR_WOTS_DIGS)).set .x21 a.toE.ld
  ⟨⟨((r.set .x22 (.c 0#64)).set .x23 (.c (rowCursor l 0))).set .x5 (.c (digCursor 0)), [], [.valid a 8]⟩,
    .c (foldPC (maskIndex l 0)), .fuel, 7, 7⟩

private theorem startChecked (l : Fin 4) :
    symRun {} (slice (startIndex l) 7) (foldPC (startIndex l)) 7 = some (startResult l) := by
  fin_cases l <;> rfl

theorem fold_init (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hF : Fr s0 s) (hR : LR s0 l tree lf s) (hp : s.pc = pcv 96) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = foldPC (maskIndex l 0) ∧
      RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x20 = ADDR_WOTS_DIGS ∧ t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      t.getReg .x22 = 0#64 ∧ t.getReg .x5 = digCursor 0 ∧ t.getReg .x23 = rowCursor l 0 := by
  obtain ⟨u,st,pu,ru,mu⟩ := fold_dispatch l s hp hR.x8
  have u9 := (ru .x9 (by decide)).trans hR.x9
  have ptr : u.getReg .x9 + 112#64 = BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*14) := by
    rw [u9]; exact bv_ofNat_add _ _
  have su := run_piece (startChecked l) (by fin_cases l <;> decide) u pu (by
    change accessValid (u.getReg .x9 + 112#64) 8 = true
    rw [ptr]; exact ofNat_valid (by omega) (by omega))
  have rv : RegsPreserved coverRegs u ((startResult l).toState u) := SymState.regsPreserved rfl _ _
  refine ⟨_, st.trans su, rfl, ru.trans rv (by decide) (by decide), mu, rfl, ?_, rfl, rfl, rfl⟩
  change u.getMem (u.getReg .x9 + 112#64) = _
  rw [ptr, mu]
  exact V.row hF l.isLt 14 (by decide)

def coveredPC (l : Fin 4) := foldPC (startIndex l + 18)

private def required (l : Fin 4) := 2^((row91 l).m+3)-1

private def decision (l : Fin 4) : Result :=
  let req := E.c (BitVec.ofNat 64 (required l))
  ⟨⟨RegFile.init.set .x7 req, [], []⟩,
    .ite .eq (.reg .x22) req (.c (coveredPC l)) (.c (foldPC (startIndex l + 17))), .branch, 2, 2⟩

private def reject : Result := ⟨SymState.init, .c (pcv 240), .jump, 1, 1⟩

private theorem testChecked (l : Fin 4) :
    symRun {} (slice (maskIndex l 9) 2) (foldPC (maskIndex l 9)) 2 = some (decision l) ∧
    symRun {} (slice (startIndex l + 17) 1) (foldPC (startIndex l + 17)) 1 = some reject := by
  fin_cases l <;> exact ⟨rfl,rfl⟩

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

/-- After the rank decoder, the two parity bodies test exactly the nine scheduled
prefixes. Failure goes directly to the common layer rejection code. -/
theorem coverage_run (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hF : Fr s0 s) (hR : LR s0 l tree lf s) (hp : s.pc = pcv 96)
    {ds : List Nat} (ok : WotsOK l ds) (dig : WDigs s ds (htL l)) :
    ∃ t, Steps verifyImage s (if Fold.FoldOK l ds then 85 else 86)
        (if Fold.FoldOK l ds then 85 else 86) t ∧
      t.pc = (if Fold.FoldOK l ds then coveredPC l else pcv 240) ∧
      RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x20 = ADDR_WOTS_DIGS ∧ t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      t.getReg .x23 = BitVec.ofNat 64 (tabBase l) := by
  obtain ⟨u,st,pu,ru,mu,u20,u21,u22,u5,u23⟩ := fold_init V l hF hR hp
  obtain ⟨v,su,pv,rv,mv,_,v23,v22⟩ := mask_scan l ds ok u pu
    (fun j hj => (mu _).trans (V.rodata hF j hj)) u20 u5 u23 u22
    (fun i hi => (mu _).trans (dig i hi)) 9 le_rfl
  have sv := run_piece (testChecked l).1 (by fin_cases l <;> decide) v pv trivial
  let w := (decision l).toState v
  have pw : w.pc = if Fold.FoldOK l ds then coveredPC l else foldPC (startIndex l + 17) := by
    change (if (v.getReg .x22 == BitVec.ofNat 64 (required l)) = true then _ else _) = _
    simp only [v22, beq_iff_eq, mask_covers l ds ok, E.eval]
  have rw' : RegsPreserved coverRegs v w := SymState.regsPreserved rfl _ _
  have rw : RegsPreserved coverRegs s w :=
    (ru.trans rv (c := coverRegs) (by decide) (by decide)).trans rw' (by decide) (by decide)
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (mv a).trans (mu a)
  have w20 : w.getReg .x20 = ADDR_WOTS_DIGS := (rv .x20 (by decide)).trans u20
  have w21 : w.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := (rv .x21 (by decide)).trans u21
  have w23 : w.getReg .x23 = BitVec.ofNat 64 (tabBase l) := v23.trans (by fin_cases l <;> rfl)
  split_ifs at pw ⊢
  · exact ⟨w,(st.trans su).trans sv,pw,rw,mw,w20,w21,w23⟩
  · have sw := run_piece (testChecked l).2 (by fin_cases l <;> decide) w pw trivial
    have rr : RegsPreserved coverRegs w (reject.toState w) := SymState.regsPreserved rfl _ _
    exact ⟨_,((st.trans su).trans sv).trans sw,rfl,rw.trans rr (by decide) (by decide),mw,w20,w21,w23⟩


end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
