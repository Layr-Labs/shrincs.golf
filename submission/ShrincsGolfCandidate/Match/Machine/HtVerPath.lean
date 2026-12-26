-- Modified 2026-12-22 (Yukon, HTV: ht_verify rejects go to the fail exit; ours)
-- Modified 2026-12-21 (v234, copy: end pointer for row copies and one final nibble mask in the verifier fold, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 B unchanged, VF_OWN -5,065
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): the fold has 188 words
-- Modified 2026-12-19 (Yukon, F10c: one pair loop for plain and table chains and a short root loop; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10a: one mask loop for both parities in the verifier fold; idea: RKursatV, submission 0ba8e4cd): one mask loop (`maskHead`, `maskTail`, `fold_init`, `coverage_run` 88/93 steps).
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

theorem lay_slots (q : HTPos) (l : Nat) (hl : l < 4) :
    if l = 3 then laySlot q l + (pathLen l (q.leafAt l) - 2) = 36 else laySlot q l + (pathLen l (q.leafAt l) - 2) < 36 ∧ laySlot q (l + 1) = laySlot q l + (pathLen l (q.leafAt l) - 2) + 1 := by
  have h0 := shallow_le 0 _ (by decide) (leafAt_lt q 0 (by decide))
  have h1 := shallow_le 1 _ (by decide) (leafAt_lt q 1 (by decide))
  have h2 := shallow_le 2 _ (by decide) (leafAt_lt q 2 (by decide))
  have h3 := shallow_le 3 _ (by decide) (leafAt_lt q 3 (by decide))
  have e1 : shallow 1 q.lf1.val = shallow 1 (q.leafAt 1) := rfl
  have e3 : shallow 3 q.lf3.val = shallow 3 (q.leafAt 3) := rfl
  interval_cases l <;> simp only [laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, htHeight, e1, e3] <;> simp <;> omega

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

-- (pruned startIndex) Yukon F10a (idea: RKursatV, submission 0ba8e4cd): one mask loop for both parities, from fold word 13;
def foldPC (i : Nat) := VF_PC_fold + BitVec.ofNat 64 (4*i)
private def scanHead (_l : Fin 4) := 23
def maskIndex (l : Fin 4) (i : Nat) := if i = 9 then 31 else scanHead l

def parOf (l : Fin 4) : Nat := (row91 l).plain - 12
def digCursor (l : Fin 4) (i : Nat) : Word := BitVec.ofNat 64 (0x1218 + 8*(parOf l + i))
def rowCursor (l : Fin 4) (i : Nat) : Word :=
  BitVec.ofNat 64 (tabBase l + 2 + i*(htW l*4))
def digEnd (l : Fin 4) : Word := BitVec.ofNat 64 (0x1260 + 8*parOf l)

private def slice (i n : Nat) := (foldWords.drop i).take n

private theorem run_piece {i n : Nat} {r : Result}
    (sym : symRun {} (slice i n) (foldPC i) n = some r)
    (bound : i+n ≤ 170) (s : MachineState) (pc : s.pc = foldPC i) (ob : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound sym (CodeAt.sub codeAt_fold i n (by rw [foldWords_length]; exact bound)) s pc ob

private theorem succPC (j : Nat) : foldPC j + 4#64 = foldPC (j+1) := by
  rw [foldPC, foldPC, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]

shrincs_block maskHead := symRun {} (slice 23 3) (foldPC 23) 3
shrincs_block maskTail := symRun {} (slice 27 4) (foldPC 27) 4

abbrev maskRegs : List Reg := [.x5,.x6,.x22,.x23]

private theorem par_lt (l : Fin 4) : parOf l ≤ 1 := by fin_cases l <;> decide
private theorem plain_eq (l : Fin 4) : (row91 l).plain = 12 + parOf l := by fin_cases l <;> decide

private theorem mask_one (l : Fin 4) (i d : Nat) (hi : i < 9) (hd : d < htW l)
    (s : MachineState) (pc : s.pc = foldPC (maskIndex l i))
    (ro : RodataAt s)
    (h5 : s.getReg .x5 = digCursor l i) (h23 : s.getReg .x23 = rowCursor l i)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (htW l*4)) (h24 : s.getReg .x24 = digEnd l)
    (dig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+i))) = BitVec.ofNat 64 d) :
    ∃ t, Steps verifyImage s 8 8 t ∧ t.pc = foldPC (maskIndex l (i+1)) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x5 = digCursor l (i+1) ∧ t.getReg .x23 = rowCursor l (i+1) ∧
      t.getReg .x22 = s.getReg .x22 ||| BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain+i) d) := by
  have hp := (row91 l).shape
  have b := tabBounds l
  have mem : MEMORY_BYTES = 2^24 := rfl
  have hwid : htW l ≤ 54 := by fin_cases l <;> decide
  have pl := par_lt l
  have pe := plain_eq l
  rw [maskIndex,if_neg (by omega : i ≠ 9)] at pc
  have ptr : s.getReg .x5 + 168#64 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*((row91 l).plain+i)) := by
    rw [h5,digCursor, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl,
      show (168#64 : Word) = BitVec.ofNat 64 168 from rfl, bv_ofNat_add, bv_ofNat_add, pe]
    congr 1
    omega
  have st := run_piece maskHead (by decide) s pc (by
    simp only [Result.obligs, maskHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    rw [ptr, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
    try simp only [and_true]
    exact ofNat_valid (by omega) (by omega))
  let u := maskHead.res.toState s
  have ru : RegsPreserved maskRegs s u := SymState.regsPreserved rfl s _
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (tabBase l + tabOffset l i d + 2) := by
    simp only [u, Result.toState_getReg, maskHead.res, RegFile.get, E.eval, BinOp.eval, Addr.toE_eval, Addr.eval,
      BitVec.reduceToNat, Nat.reduceMod]
    rw [ptr, dig, h23, rowCursor, bv_shl_ofNat_eq d 2 (by decide) (by omega), bv_ofNat_add]
    congr 1
    unfold tabOffset
    omega
  have acc : accessValid (u.getReg .x6 + signExtend12 (0#12)) 2 = true := by
    have := Nat.mul_le_mul_right (htW l*4) hi
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm 4] at b
    rw [show signExtend12 (0#12) = 0#64 from rfl, BitVec.add_zero, u6]
    unfold tabOffset
    rw [← Nat.mul_assoc] at this ⊢
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let z := BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain+i) d)
  let v := (u.setReg .x6 z).setPC (u.pc+4)
  have pu : u.pc = foldPC 26 := rfl
  have su : Steps verifyImage u 1 1 v := by
    have hf : fetch verifyImage u = some (.base (.LHU .x6 .x6 0#12)) :=
      (CodeAt.fetch_at codeAt_fold 26 _ rfl u pu).trans rfl
    have step : ordinaryStep u (.base (.LHU .x6 .x6 0#12)) = some v := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, acc, ↓reduceIte, execInstrBr]
      rw [show signExtend12 (0#12) = 0#64 from rfl, BitVec.add_zero, u6,
        (fold_entry (s := u) (fun j hj => ro j hj) l hi hd).2]
    exact Steps.step hf step (Steps.refl _)
  have pv : v.pc = foldPC 27 := succPC 26
  let t := maskTail.res.toState v
  have sv : Steps verifyImage v 4 4 t := run_piece maskTail (by decide) v pv trivial
  have rv : RegsPreserved maskRegs u v := setReg_regsPreserved (clob := maskRegs) (rd := .x6) (by decide) u z
  have rt : RegsPreserved maskRegs v t := SymState.regsPreserved rfl v _
  have v5 : v.getReg .x5 = s.getReg .x5 := (rv .x5 |> fun _ => rfl)
  have inc : s.getReg .x5 + 8#64 = digCursor l (i+1) := by
    change s.getReg .x5 + BitVec.ofNat 64 8 = digCursor l (i+1)
    rw [h5,digCursor,digCursor,bv_ofNat_add]
    congr 1
  have adv : s.getReg .x23 + BitVec.ofNat 64 (htW l*4) = rowCursor l (i+1) := by
    rw [h23,rowCursor,rowCursor,bv_ofNat_add,Nat.succ_mul i (htW l*4)]
    congr 1
    omega
  refine ⟨t, (st.trans su).trans sv, ?_, (ru.trans rv (c := maskRegs) (by decide) (by decide)).trans rt
    (by decide) (by decide), fun _ => rfl, ?_, ?_, ?_⟩
  · change (if (v.getReg .x5 + 8#64 != v.getReg .x24) = true then foldPC 23 else foldPC 31) = _
    rw [show v.getReg .x5 = s.getReg .x5 from rfl, show v.getReg .x24 = s.getReg .x24 from rfl, inc, h24]
    by_cases e : i + 1 = 9
    · have h : digCursor l (i+1) = digEnd l := by
        unfold digCursor digEnd; rw [e]; congr 1; omega
      rw [e] at h ⊢
      simp [h, maskIndex]
    · have h : digCursor l (i+1) ≠ digEnd l := by
        unfold digCursor digEnd; intro h
        rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h; omega
      simp [h, maskIndex, e, scanHead]
  · change v.getReg .x5 + 8#64 = _
    exact inc
  · change v.getReg .x23 + v.getReg .x31 = _
    rw [show v.getReg .x31 = s.getReg .x31 from rfl, h31]
    exact adv
  · change v.getReg .x22 ||| v.getReg .x6 = _
    rfl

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
    (s : MachineState) (pc : s.pc = foldPC (maskIndex l 0)) (ro : RodataAt s)
    (h5 : s.getReg .x5 = digCursor l 0) (h23 : s.getReg .x23 = rowCursor l 0)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (htW l*4)) (h24 : s.getReg .x24 = digEnd l)
    (h22 : s.getReg .x22 = 0#64) (dig : WDigs s ds (htL l)) (n : Nat) (hn : n ≤ 9) :
    ∃ t, Steps verifyImage s (8*n) (8*n) t ∧ t.pc = foldPC (maskIndex l n) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x5 = digCursor l n ∧ t.getReg .x23 = rowCursor l n ∧
      t.getReg .x22 = scanMask (row91 l) ds n := by
  induction n with
  | zero => exact ⟨s, Steps.refl s, pc, RegsPreserved.refl _ _, fun _ => rfl, h5, h23, h22⟩
  | succ i ih =>
    obtain ⟨u,st,pu,ru,mu,u5,u23,u22⟩ := ih (by omega)
    have len : (row91 l).plain + 9 = htL l := (row91 l).shape.2.1
    have hc : (row91 l).plain+i < htL l := by omega
    have hd := PairedVerify.digit_lt l.isLt ok hc
    obtain ⟨t, su, pt, rt, mt, t5, t23, t22⟩ := mask_one l i _ hn (hd) u pu
      (fun j hj => (mu _).trans (ro j hj)) u5 u23 ((ru .x31 (by decide)).trans h31)
      ((ru .x24 (by decide)).trans h24) ((mu _).trans (dig _ hc))
    rw [Nat.mul_succ]
    refine ⟨t, st.trans su, pt, ru.trans rt (by decide) (by decide), fun a => (mt a).trans (mu a), t5, t23, ?_⟩
    rw [t22, u22, scanMask]

shrincs_block b96 := symRun { noAlias := true } (sl 93 1) (pcv 93) 60
shrincs_block startA := symRun {} (slice 5 12) (foldPC 5) 12
shrincs_block startOdd := symRun {} (slice 17 5) (foldPC 17) 5
shrincs_block startCur := symRun {} (slice 22 1) (foldPC 22) 1

abbrev coverRegs : List Reg := [.x5,.x6,.x7,.x20,.x21,.x22,.x23,.x24,.x30,.x31]

private def required (l : Fin 4) := 2^((row91 l).m+3)-1

/-- Yukon F10a: the set-up, then (odd layers) the five parity words, then the cursor. -/
def initLen (l : Fin 4) : Nat := if l.val % 2 = 0 then 14 else 19

structure Started (l : Fin 4) (t : MachineState) : Prop where
  pc : t.pc = foldPC (maskIndex l 0)
  x20 : t.getReg .x20 = ADDR_WOTS_DIGS
  x22 : t.getReg .x22 = 0#64
  x5 : t.getReg .x5 = digCursor l 0
  x23 : t.getReg .x23 = rowCursor l 0
  x31 : t.getReg .x31 = BitVec.ofNat 64 (htW l*4)
  x24 : t.getReg .x24 = digEnd l
  x7 : t.getReg .x7 = BitVec.ofNat 64 (required l)
  x30 : t.getReg .x30 = BitVec.ofNat 64 (9*(htW l*4)+2)

set_option maxHeartbeats 800000 in
theorem fold_init (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hF : Fr s0 s) (hR : LR s0 l tree lf s) (hp : s.pc = pcv 93) :
    ∃ t, Steps verifyImage s (initLen l) (initLen l) t ∧
      RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧ Started l t := by
  have st := stp b96 (by decide) s hp trivial
  let u := b96.res.toState s
  have pu : u.pc = foldPC 5 := rfl
  have ru : RegsPreserved coverRegs s u := SymState.regsPreserved rfl _ _
  have u9 : u.getReg .x9 = s.getReg .x9 := rfl
  have u8 : u.getReg .x8 = BitVec.ofNat 64 l.val := hR.x8
  have ptr : u.getReg .x9 + 112#64 = BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*14) := by
    rw [u9, hR.x9]; exact bv_ofNat_add _ _
  have sa := run_piece startA (by decide) u pu (by
    simp only [Result.obligs, startA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, and_true]
    rw [ptr]; exact ofNat_valid (by omega) (by omega))
  let v := startA.res.toState u
  have rv : RegsPreserved coverRegs u v := SymState.regsPreserved rfl _ _
  have v21 : v.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
    change u.getMem (u.getReg .x9 + 112#64) = _
    rw [ptr]
    exact V.row hF l.isLt 14 (by decide)
  have par : (u.getReg .x8 &&& 1#64) = BitVec.ofNat 64 (parOf l) := by
    rw [u8]; fin_cases l <;> rfl
  have pv : v.pc = if parOf l = 0 then foldPC 22 else foldPC 17 := by
    change (if ((u.getReg .x8 &&& 1#64) == 0#64) = true then foldPC 22 else foldPC 17) = _
    rw [par]; fin_cases l <;> rfl
  have mid : ∃ w, Steps verifyImage v (if parOf l = 0 then 0 else 5) (if parOf l = 0 then 0 else 5) w ∧
      w.pc = foldPC 22 ∧ RegsPreserved coverRegs v w ∧ (∀ a, w.getMem a = v.getMem a) ∧
      w.getReg .x21 = v.getReg .x21 ∧ w.getReg .x20 = ADDR_WOTS_DIGS ∧ w.getReg .x22 = 0#64 ∧
      w.getReg .x23 = rowCursor l 0 ∧ w.getReg .x31 = BitVec.ofNat 64 (htW l*4) ∧
      w.getReg .x24 = digEnd l ∧ w.getReg .x7 = BitVec.ofNat 64 (required l) ∧
      w.getReg .x30 = BitVec.ofNat 64 (9*(htW l*4)+2) := by
    by_cases e : parOf l = 0
    · rw [if_pos e] at pv ⊢
      refine ⟨v, Steps.refl v, pv, RegsPreserved.refl _ _, fun _ => rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        simp only [v, Result.toState_getReg, startA.res, RegFile.get, E.eval, BinOp.eval]
        fin_cases l <;> first | rfl | (exfalso; revert e; decide)
    · rw [if_neg e] at pv ⊢
      have so := run_piece startOdd (by decide) v pv trivial
      let w := startOdd.res.toState v
      have rw' : RegsPreserved coverRegs v w := SymState.regsPreserved rfl _ _
      refine ⟨w, so, rfl, rw', fun _ => rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        simp only [w, v, Result.toState_getReg, startOdd.res, startA.res, RegFile.get, E.eval, BinOp.eval]
        fin_cases l <;> first | rfl | (exfalso; revert e; decide)
  obtain ⟨w, sw, pw, rw', mw, w21, w20, w22, w23, w31, w24, w7, w30⟩ := mid
  have sc := run_piece startCur (by decide) w pw trivial
  let t := startCur.res.toState w
  have rt : RegsPreserved coverRegs w t := SymState.regsPreserved rfl _ _
  have t5 : t.getReg .x5 = digCursor l 0 := by
    change w.getReg .x24 + 18446744073709551544#64 = _
    rw [w24, digEnd, digCursor]
    have := par_lt l
    rw [show (18446744073709551544#64 : Word) = BitVec.ofNat 64 (2^64 - 72) from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have len : 1 + 12 + (if parOf l = 0 then 0 else 5) + 1 = initLen l := by
    unfold initLen; fin_cases l <;> rfl
  have idr : ∀ x ∈ coverRegs, x ∈ coverRegs := fun _ h => h
  refine ⟨t, Steps.of_eq (((st.trans sa).trans sw).trans sc) len len,
    ((ru.trans rv idr idr).trans rw' idr idr).trans rt idr idr, fun a => mw a, w21.trans v21,
    ⟨rfl, w20, w22, t5, w23, w31, w24, w7, w30⟩⟩

def coveredPC (_l : Fin 4) := foldPC 33

/-- Yukon F10a: the steps of the whole coverage test (both outcomes). -/
def covLen (l : Fin 4) : Nat := initLen l + 72 + 2

theorem covLen_le (l : Fin 4) : covLen l ≤ 93 := by
  unfold covLen initLen; split <;> omega

shrincs_block decision := symRun {} (slice 31 2) (foldPC 31) 2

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

theorem coverage_run (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hF : Fr s0 s) (hR : LR s0 l tree lf s) (hp : s.pc = pcv 93)
    {ds : List Nat} (ok : PairedVerify.WotsOK l ds) (dig : WDigs s ds (htL l)) :
    ∃ t, Steps verifyImage s (covLen l) (covLen l) t ∧
      t.pc = (if PairedVerify.FoldOK l ds then coveredPC l else 0x21c4#64) ∧
      RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x20 = ADDR_WOTS_DIGS ∧ t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      t.getReg .x23 = BitVec.ofNat 64 (tabBase l) ∧ t.getReg .x31 = BitVec.ofNat 64 (htW l * 4) := by
  obtain ⟨u,st,ru,mu,u21,su0⟩ := fold_init V l hF hR hp
  obtain ⟨v,sv,pv,rv,mv,_,v23,v22⟩ := mask_scan l ds ok u su0.pc
    (fun j hj => (mu _).trans (V.rodata hF j hj)) su0.x5 su0.x23 su0.x31 su0.x24 su0.x22
    (fun i hi => (mu _).trans (dig i hi)) 9 le_rfl
  have sd := run_piece decision (by decide) v pv trivial
  let w := decision.res.toState v
  have pw : w.pc = if PairedVerify.FoldOK l ds then coveredPC l else 0x21c4#64 := by
    change (if (v.getReg .x22 != v.getReg .x7) = true then _ else _) = _
    rw [show v.getReg .x7 = u.getReg .x7 from rv .x7 (by decide), su0.x7, v22]
    by_cases ok' : PairedVerify.FoldOK l ds
    · rw [if_pos ok', (mask_covers l ds ok).mpr ok']; simp [coveredPC] <;> rfl
    · rw [if_neg ok']
      have ne : scanMask (row91 l) ds 9 ≠ BitVec.ofNat 64 (required l) := fun h => ok' ((mask_covers l ds ok).mp h)
      simp [ne] <;> rfl
  have rw' : RegsPreserved coverRegs v w := SymState.regsPreserved rfl _ _
  have idr : ∀ x ∈ coverRegs, x ∈ coverRegs := fun _ h => h
  have rw : RegsPreserved coverRegs s w :=
    (ru.trans rv (c := coverRegs) idr (by decide)).trans rw' idr idr
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (mv a).trans (mu a)
  have w20 : w.getReg .x20 = ADDR_WOTS_DIGS := (rv .x20 (by decide)).trans su0.x20
  have w21 : w.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := (rv .x21 (by decide)).trans u21
  have w23 : w.getReg .x23 = BitVec.ofNat 64 (tabBase l) := by
    change v.getReg .x23 - v.getReg .x30 = _
    rw [v23, show v.getReg .x30 = u.getReg .x30 from rv .x30 (by decide), su0.x30, rowCursor]
    have b := tabBounds l
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hm : MEMORY_BYTES = 2^24 := rfl
    have hwid : htW l ≤ 54 := by fin_cases l <;> decide
    omega
  have len : covLen l = initLen l + 8*9 + 2 := rfl
  have w31 : w.getReg .x31 = BitVec.ofNat 64 (htW l * 4) :=
    show v.getReg .x31 = _ from (rv .x31 (by decide)).trans su0.x31
  exact ⟨w, Steps.of_eq ((st.trans sv).trans sd) len.symm len.symm, pw, rw, mw, w20, w21, w23, w31⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
