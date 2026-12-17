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

/-! ### Nine mask loads in the rolled parity-parameterized coverage loop -/

abbrev row91 (l : Fin 4) := S54F.package91 l
def foldPC (i : Nat) := VF_PC_fold + BitVec.ofNat 64 (4*i)
def coveredPC (_l : Fin 4) := foldPC 29

private def slice (i n : Nat) := (foldWords.drop i).take n

private theorem succPC (j : Nat) : foldPC j + 4#64 = foldPC (j+1) := by
  rw [foldPC, foldPC, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]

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

private def covHeadCode : List (BitVec 32) := [0x00001a37#32, 0x260a0a13#32, 0x0704ba83#32, 0x00ff4bb7#32, 0x00147293#32, 0x00029c63#32]
private def covEvenCode : List (BitVec 32) := [0x2a0b8b93#32, 0x0d800713#32, 0x060a0793#32, 0x1ff00393#32, 0x0140006f#32]
private def covOddCode : List (BitVec 32) := [0xc90b8b93#32, 0x0ac00713#32, 0x068a0793#32, 0x3ff00393#32]
private def covInitCode : List (BitVec 32) := [0x00000b13#32, 0x002b8513#32, 0x00900593#32]
private def covPreCode : List (BitVec 32) := [0x0007b303#32, 0x00231313#32, 0x00a30333#32]
private def covPostCode : List (BitVec 32) := [0x006b6b33#32, 0x00878793#32, 0x00e50533#32, 0xfff58593#32, 0xfe0590e3#32]
private def covBranchCode : List (BitVec 32) := [0x007b0463#32]
private def covRejectCode : List (BitVec 32) := [0xf39fe06f#32]

private theorem run_piece {i n : Nat} {code : List (BitVec 32)} {r : Result}
    (sym : symRun {} code (foldPC i) n = some r)
    (eq : slice i n = code) (bound : i+n ≤ 176)
    (s : MachineState) (pc : s.pc = foldPC i) (ob : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) := by
  have hc := CodeAt.sub codeAt_fold i n (by rw [foldWords_length]; exact bound)
  rw [show (foldWords.drop i).take n = code from eq] at hc
  exact symRun_sound sym hc s pc ob

shrincs_block b96 := symRun { noAlias := true } (sl 96 1) (pcv 96) 60
shrincs_block covHead := symRun {} covHeadCode (foldPC 0) 6
shrincs_block covEven := symRun {} covEvenCode (foldPC 6) 5
shrincs_block covOdd := symRun {} covOddCode (foldPC 11) 4
shrincs_block covInit := symRun {} covInitCode (foldPC 15) 3
shrincs_block covPre := symRun {} covPreCode (foldPC 18) 3
shrincs_block covPost := symRun {} covPostCode (foldPC 22) 5
shrincs_block covBranch := symRun {} covBranchCode (foldPC 27) 1
shrincs_block covReject := symRun {} covRejectCode (foldPC 28) 1

abbrev maskRegs : List Reg := [.x6,.x10,.x11,.x15,.x22]
abbrev coverRegs : List Reg := [.x5,.x6,.x7,.x10,.x11,.x14,.x15,.x20,.x21,.x22,.x23]

private def required (l : Fin 4) := 2^((row91 l).m+3)-1

private theorem eq_covHead : slice 0 6 = covHeadCode := rfl
private theorem eq_covEven : slice 6 5 = covEvenCode := rfl
private theorem eq_covOdd : slice 11 4 = covOddCode := rfl
private theorem eq_covInit : slice 15 3 = covInitCode := rfl
private theorem eq_covPre : slice 18 3 = covPreCode := rfl
private theorem eq_covPost : slice 22 5 = covPostCode := rfl
private theorem eq_covBranch : slice 27 1 = covBranchCode := rfl
private theorem eq_covReject : slice 28 1 = covRejectCode := rfl

private theorem cov_lhu_word :
    foldWords[21]? = some 0x00035303#32 ∧
    decodeInstruction 0x00035303#32 = some (.base (.LHU .x6 .x6 0#12)) := ⟨rfl, rfl⟩

private theorem mask_one (l : Fin 4) (i d : Nat) (hi : i < 9) (hd : d < htW l)
    (s : MachineState) (pc : s.pc = foldPC 18) (ro : RodataAt s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (tabBase l + i * (htW l * 4) + 2))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (9 - i))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (htW l * 4))
    (h15 : s.getReg .x15 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ((row91 l).plain + i)))
    (dig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ((row91 l).plain + i))) = BitVec.ofNat 64 d) :
    ∃ t, Steps verifyImage s 9 9 t ∧
      t.pc = (if i + 1 = 9 then foldPC 27 else foldPC 18) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (tabBase l + (i + 1) * (htW l * 4) + 2) ∧
      t.getReg .x11 = BitVec.ofNat 64 (9 - (i + 1)) ∧
      t.getReg .x15 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ((row91 l).plain + (i + 1))) ∧
      t.getReg .x22 = s.getReg .x22 ||| BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain + i) d) := by
  have hp := (row91 l).shape
  have b := tabBounds l
  have mem : MEMORY_BYTES = 2^24 := rfl
  have hwid : htW l ≤ 54 := by fin_cases l <;> decide
  have st := run_piece covPre eq_covPre (by decide) s pc (by
    change accessValid (s.getReg .x15 + 0#64) 8 = true
    rw [BitVec.add_zero, h15, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
    exact ofNat_valid (by omega) (by omega))
  let u := covPre.res.toState s
  have ru : RegsPreserved [.x6] s u := SymState.regsPreserved rfl s _
  have addr : u.getReg .x6 + signExtend12 0#12 =
      BitVec.ofNat 64 (tabBase l + tabOffset l i d + 2) := by
    simp only [u, Result.toState_getReg, covPre.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, signExtend12]
    rw [show BitVec.signExtend 64 0#12 = 0#64 from rfl, BitVec.add_zero,
      h15, dig, h10, bv_shl_ofNat_eq d 2 (by decide) (by omega), bv_ofNat_add]
    congr 1; unfold tabOffset; omega
  have acc : accessValid (u.getReg .x6 + signExtend12 0#12) 2 = true := by
    have := Nat.mul_le_mul_right (htW l * 4) hi
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm 4] at b
    rw [addr]; unfold tabOffset
    rw [← Nat.mul_assoc] at this ⊢
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let z := BitVec.ofNat 64 (foldPrefixMask (row91 l) ((row91 l).plain + i) d)
  let v := (u.setReg .x6 z).setPC (u.pc + 4)
  have su : Steps verifyImage u 1 1 v := by
    have hf := (CodeAt.fetch_at codeAt_fold 21 _ cov_lhu_word.1 u rfl).trans cov_lhu_word.2
    have step : ordinaryStep u (.base (.LHU .x6 .x6 0#12)) = some v := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, acc, ↓reduceIte, execInstrBr]
      rw [addr, (fold_entry (s := u) (fun j hj => ro j hj) l hi hd).2]
    exact Steps.step hf step (Steps.refl _)
  have pv : v.pc = foldPC 22 := succPC 21
  have sv := run_piece covPost eq_covPost (by decide) v pv trivial
  let t := covPost.res.toState v
  have rv : RegsPreserved [.x6] u v := setReg_regsPreserved (clob := [.x6]) (rd := .x6) (by decide) u z
  have rt : RegsPreserved maskRegs v t := SymState.regsPreserved rfl v _
  have h11v : v.getReg .x11 = BitVec.ofNat 64 (9 - i) := (rv .x11 (by decide)).trans ((ru .x11 (by decide)).trans h11)
  have h10v : v.getReg .x10 = BitVec.ofNat 64 (tabBase l + i * (htW l * 4) + 2) :=
    (rv .x10 (by decide)).trans ((ru .x10 (by decide)).trans h10)
  have h14v : v.getReg .x14 = BitVec.ofNat 64 (htW l * 4) :=
    (rv .x14 (by decide)).trans ((ru .x14 (by decide)).trans h14)
  have h15v : v.getReg .x15 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ((row91 l).plain + i)) :=
    (rv .x15 (by decide)).trans ((ru .x15 (by decide)).trans h15)
  have h22v : v.getReg .x22 = s.getReg .x22 := (rv .x22 (by decide)).trans (ru .x22 (by decide))
  have mu : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have mv : ∀ a, v.getMem a = u.getMem a := fun _ => rfl
  have mt : ∀ a, t.getMem a = v.getMem a := fun _ => rfl
  have hv6 : v.getReg .x6 = z := by simp only [v, MachineState.getReg_setPC]; rfl
  have sub11 : v.getReg .x11 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (9 - (i + 1)) := by
    rw [h11v]; interval_cases i <;> rfl
  refine ⟨t, (st.trans su).trans sv, ?_,
    (ru.trans rv (c := maskRegs) (by decide) (by decide)).trans rt (by decide) (by decide),
    fun a => (mt a).trans ((mv a).trans (mu a)), ?_, ?_, ?_, ?_⟩
  · simp only [t, Result.toState_pc, covPost.res, E.eval, CmpOp.eval, BinOp.eval, sub11]
    interval_cases i <;> rfl
  · simp only [t, Result.toState_getReg, covPost.res, RegFile.get, E.eval, BinOp.eval, h10v, h14v, bv_ofNat_add]
    congr 1; rw [Nat.succ_mul]; omega
  · simp only [t, Result.toState_getReg, covPost.res, RegFile.get, E.eval, BinOp.eval, sub11]
  · simp only [t, Result.toState_getReg, covPost.res, RegFile.get, E.eval, BinOp.eval, h15v]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (8 * ((row91 l).plain + i)) + 8#64 =
      BitVec.ofNat 64 (8 * ((row91 l).plain + (i + 1))) by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 8 * ((row91 l).plain + i) + 8 = 8 * ((row91 l).plain + (i + 1)) by omega]]
  · simp only [t, Result.toState_getReg, covPost.res, RegFile.get, E.eval, BinOp.eval, h22v, hv6, z]

theorem mask_scan (l : Fin 4) (ds : List Nat) (ok : WotsOK l ds)
    (s : MachineState) (pc : s.pc = foldPC 18) (ro : RodataAt s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (tabBase l + 2))
    (h11 : s.getReg .x11 = 9#64)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (htW l * 4))
    (h15 : s.getReg .x15 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (row91 l).plain))
    (h22 : s.getReg .x22 = 0#64) (dig : WDigs s ds (htL l)) (n : Nat) (hn : n ≤ 9) :
    ∃ t, Steps verifyImage s (9*n) (9*n) t ∧
      t.pc = (if n = 9 then foldPC 27 else foldPC 18) ∧
      RegsPreserved maskRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (tabBase l + n * (htW l * 4) + 2) ∧
      t.getReg .x11 = BitVec.ofNat 64 (9 - n) ∧
      t.getReg .x15 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ((row91 l).plain + n)) ∧
      t.getReg .x22 = scanMask (row91 l) ds n := by
  induction n with
  | zero =>
    exact ⟨s, Steps.refl s, by simpa using pc, RegsPreserved.refl _ _, fun _ => rfl,
      by simpa using h10, h11, by simpa using h15, h22⟩
  | succ i ih =>
    obtain ⟨u,st,pu,ru,mu,u10,u11,u15,u22⟩ := ih (by omega)
    rw [if_neg (by omega)] at pu
    have len : (row91 l).plain + 9 = htL l := (row91 l).shape.2.1
    have hc : (row91 l).plain + i < htL l := by omega
    have hd := ((Bud.wots_cut l.isLt ds).mp ok).2.1 _ hc
    obtain ⟨t, su, pt, rt, mt, t10, t11, t15, t22⟩ := mask_one l i _ hn (hd.trans_le (Nat.sub_le _ _)) u pu
      (fun j hj => (mu _).trans (ro j hj)) u10 u11 ((ru .x14 (by decide)).trans h14) u15 ((mu _).trans (dig _ hc))
    rw [Nat.mul_succ]
    refine ⟨t, st.trans su, pt, ru.trans rt (by decide) (by decide), fun a => (mt a).trans (mu a),
      t10, t11, t15, ?_⟩
    rw [t22, u22, scanMask]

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

def covSteps (l : Fin 4) (ok : Bool) : Nat :=
  (if l.val % 2 = 0 then 97 else 96) + (if ok then 0 else 1)

/-- After the rank decoder, the rolled parity-parameterized loop tests the nine scheduled
prefixes. Failure goes directly to the common layer rejection code. -/
theorem coverage_run (V : Env s0 gd p authTop) (l : Fin 4) {s : MachineState} {tree lf : Nat}
    (hF : Fr s0 s) (hR : LR s0 l tree lf s) (hp : s.pc = pcv 96)
    {ds : List Nat} (ok : WotsOK l ds) (dig : WDigs s ds (htL l)) :
    ∃ t, Steps verifyImage s (covSteps l (decide (Fold.FoldOK l ds)))
        (covSteps l (decide (Fold.FoldOK l ds))) t ∧
      t.pc = (if Fold.FoldOK l ds then coveredPC l else pcv 240) ∧
      RegsPreserved coverRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x20 = ADDR_WOTS_DIGS ∧ t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      t.getReg .x23 = BitVec.ofNat 64 (tabBase l) := by
  have st0 := stp b96 (by decide) s hp trivial
  let s1 := b96.res.toState s
  have r0 : RegsPreserved coverRegs s s1 := SymState.regsPreserved rfl s _
  have ptr : s1.getReg .x9 + 112#64 = BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*14) := by
    rw [r0 .x9 (by decide), hR.x9]; exact bv_ofNat_add _ _
  have st1 := run_piece covHead eq_covHead (by decide) s1 rfl (by
    change accessValid (s1.getReg .x9 + 112#64) 8 = true
    rw [ptr]; exact ofNat_valid (by omega) (by omega))
  let s2 := covHead.res.toState s1
  have r1 : RegsPreserved coverRegs s1 s2 := SymState.regsPreserved rfl s1 _
  have r01 : RegsPreserved coverRegs s s2 := r0.trans r1 (by decide) (by decide)
  have s2_20 : s2.getReg .x20 = ADDR_WOTS_DIGS := rfl
  have s2_21 : s2.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
    change s1.getMem (s1.getReg .x9 + 112#64) = _
    rw [ptr]; exact V.row hF l.isLt 14 (by decide)
  have s2_23 : s2.getReg .x23 = 0xff4000#64 := rfl
  have s2_pc : s2.pc = if l.val % 2 = 0 then foldPC 6 else foldPC 11 := by
    simp only [s2, Result.toState_pc, covHead.res, E.eval, CmpOp.eval, BinOp.eval, r0 .x8 (by decide), hR.x8]
    fin_cases l <;> rfl
  have hmid : ∃ s3, Steps verifyImage s2 (if l.val % 2 = 0 then 5 else 4) (if l.val % 2 = 0 then 5 else 4) s3 ∧
      s3.pc = foldPC 15 ∧ RegsPreserved coverRegs s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) ∧
      s3.getReg .x7 = BitVec.ofNat 64 (required l) ∧
      s3.getReg .x14 = BitVec.ofNat 64 (htW l * 4) ∧
      s3.getReg .x15 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (row91 l).plain) ∧
      s3.getReg .x20 = ADDR_WOTS_DIGS ∧
      s3.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧
      s3.getReg .x23 = BitVec.ofNat 64 (tabBase l) := by
    by_cases he : l.val % 2 = 0
    · rw [if_pos he] at s2_pc ⊢
      refine ⟨covEven.res.toState s2, run_piece covEven eq_covEven (by decide) s2 s2_pc trivial, rfl,
        SymState.regsPreserved rfl s2 _, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · fin_cases l <;> first | rfl | exact absurd he (by decide)
      · fin_cases l <;> first | rfl | exact absurd he (by decide)
      · change s2.getReg .x20 + 96#64 = _; rw [s2_20]; fin_cases l <;> first | rfl | exact absurd he (by decide)
      · exact (SymState.regsPreserved (clob := [.x7,.x14,.x15,.x23]) rfl s2 _ .x20 (by decide)).trans s2_20
      · exact (SymState.regsPreserved (clob := [.x7,.x14,.x15,.x23]) rfl s2 _ .x21 (by decide)).trans s2_21
      · change s2.getReg .x23 + 672#64 = _; rw [s2_23]; fin_cases l <;> first | rfl | exact absurd he (by decide)
    · rw [if_neg he] at s2_pc ⊢
      refine ⟨covOdd.res.toState s2, run_piece covOdd eq_covOdd (by decide) s2 s2_pc trivial, rfl,
        SymState.regsPreserved rfl s2 _, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · fin_cases l <;> first | rfl | exact absurd (by decide) he
      · fin_cases l <;> first | rfl | exact absurd (by decide) he
      · change s2.getReg .x20 + 104#64 = _; rw [s2_20]; fin_cases l <;> first | rfl | exact absurd (by decide) he
      · exact (SymState.regsPreserved (clob := [.x7,.x14,.x15,.x23]) rfl s2 _ .x20 (by decide)).trans s2_20
      · exact (SymState.regsPreserved (clob := [.x7,.x14,.x15,.x23]) rfl s2 _ .x21 (by decide)).trans s2_21
      · change s2.getReg .x23 + 0xfffffffffffffc90#64 = _; rw [s2_23]; fin_cases l <;> first | rfl | exact absurd (by decide) he
  obtain ⟨s3, st2, p3, r23, m23, s3_7, s3_14, s3_15, s3_20, s3_21, s3_23⟩ := hmid
  have st3 := run_piece covInit eq_covInit (by decide) s3 p3 trivial
  let s4 := covInit.res.toState s3
  have r34 : RegsPreserved [.x10,.x11,.x22] s3 s4 := SymState.regsPreserved rfl s3 _
  have s4_10 : s4.getReg .x10 = BitVec.ofNat 64 (tabBase l + 2) := by
    change s3.getReg .x23 + 2#64 = _; rw [s3_23, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]
  obtain ⟨v, sv, pv, rv, mv, _, _, _, v22⟩ := mask_scan l ds ok s4 rfl
    (fun j hj => (m23 _).trans (V.rodata hF j hj)) s4_10 rfl
    ((r34 .x14 (by decide)).trans s3_14) ((r34 .x15 (by decide)).trans s3_15) rfl
    (fun i hi => (m23 _).trans (dig i hi)) 9 le_rfl
  rw [if_pos rfl] at pv
  have sb := run_piece covBranch eq_covBranch (by decide) v pv trivial
  let w := covBranch.res.toState v
  have rvw : RegsPreserved coverRegs v w := SymState.regsPreserved rfl v _
  have v7 : v.getReg .x7 = BitVec.ofNat 64 (required l) :=
    (rv .x7 (by decide)).trans ((r34 .x7 (by decide)).trans s3_7)
  have pw : w.pc = if Fold.FoldOK l ds then coveredPC l else foldPC 28 := by
    simp only [w, Result.toState_pc, covBranch.res, E.eval, CmpOp.eval, v22, v7, beq_iff_eq, mask_covers l ds ok]
    rfl
  have r03 : RegsPreserved coverRegs s s3 := r01.trans r23 (by decide) (by decide)
  have r04 : RegsPreserved coverRegs s s4 := r03.trans r34 (by decide) (by decide)
  have r0v : RegsPreserved coverRegs s v := r04.trans rv (by decide) (by decide)
  have r_s_w : RegsPreserved coverRegs s w := r0v.trans rvw (by decide) (by decide)
  have m_s_w : ∀ a, w.getMem a = s.getMem a := fun a => (mv a).trans (m23 a)
  have w20 : w.getReg .x20 = ADDR_WOTS_DIGS :=
    (SymState.regsPreserved (clob := []) rfl v _ .x20 (by decide)).trans
      ((rv .x20 (by decide)).trans ((r34 .x20 (by decide)).trans s3_20))
  have w21 : w.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) :=
    (SymState.regsPreserved (clob := []) rfl v _ .x21 (by decide)).trans
      ((rv .x21 (by decide)).trans ((r34 .x21 (by decide)).trans s3_21))
  have w23 : w.getReg .x23 = BitVec.ofNat 64 (tabBase l) :=
    (SymState.regsPreserved (clob := []) rfl v _ .x23 (by decide)).trans
      ((rv .x23 (by decide)).trans ((r34 .x23 (by decide)).trans s3_23))
  have st_w : Steps verifyImage s ((1 + 6 + (if l.val % 2 = 0 then 5 else 4)) + 3 + 9 * 9 + 1)
      ((1 + 6 + (if l.val % 2 = 0 then 5 else 4)) + 3 + 9 * 9 + 1) w :=
    ((((st0.trans st1).trans st2).trans st3).trans sv).trans sb
  by_cases hok : Fold.FoldOK l ds
  · rw [if_pos hok] at pw ⊢
    have hcnt : (1 + 6 + (if l.val % 2 = 0 then 5 else 4)) + 3 + 9 * 9 + 1 =
        covSteps l (decide (Fold.FoldOK l ds)) := by
      simp only [covSteps, decide_eq_true hok, ↓reduceIte]; split_ifs <;> omega
    rw [hcnt] at st_w
    exact ⟨w, st_w, pw, r_s_w, m_s_w, w20, w21, w23⟩
  · rw [if_neg hok] at pw ⊢
    have sr := run_piece covReject eq_covReject (by decide) w pw trivial
    have st_r : Steps verifyImage s ((1 + 6 + (if l.val % 2 = 0 then 5 else 4)) + 3 + 9 * 9 + 1 + 1)
        ((1 + 6 + (if l.val % 2 = 0 then 5 else 4)) + 3 + 9 * 9 + 1 + 1) (covReject.res.toState w) :=
      st_w.trans sr
    have hcnt : (1 + 6 + (if l.val % 2 = 0 then 5 else 4)) + 3 + 9 * 9 + 1 + 1 =
        covSteps l (decide (Fold.FoldOK l ds)) := by
      simp only [covSteps, decide_eq_false hok, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
    rw [hcnt] at st_r
    have r_w_r : RegsPreserved coverRegs w (covReject.res.toState w) := SymState.regsPreserved rfl w _
    exact ⟨_, st_r, rfl, r_s_w.trans r_w_r (by decide) (by decide), m_s_w,
      (SymState.regsPreserved (clob := []) rfl w _ .x20 (by decide)).trans w20,
      (SymState.regsPreserved (clob := []) rfl w _ .x21 (by decide)).trans w21,
      (SymState.regsPreserved (clob := []) rfl w _ .x23 (by decide)).trans w23⟩


end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
