-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Use the compact read-only data layout. Use the new symmetric table size.
import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.Machine.StrideRun
import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.DigCwModel
set_option debug.skipKernelTC true

/-! # Three-tier fold and legacy `run_fold`, `fold_go`, `fold_buf`, `fold_ok`: proofs of the statements in `FoldSpec.lean`, for any image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-! ### Reading the shared four-byte table and preserving the pair blocks -/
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
variable {tab : Nat}

theorem fold_entry_base {s : MachineState} (l : Fin 4)
    (valid : Site tab l) (data : DataAt (paddedFoldTable (row91 l)) tab s) {i d : Nat}
    (hi : i < 9) (hd : d < htW l) :
    let a := tab + tabOffset l i d
    let r := row91 l
    (s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64 = BitVec.ofNat 64 (payload r i d) ∧
    (s.getHalfword (BitVec.ofNat 64 (a+2))).zeroExtend 64 =
      BitVec.ofNat 64 (foldPrefixMask r (r.plain+i) d) := by
  intro a r
  have b := valid
  unfold Site at b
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
    rw [show a+k = tab + (tabOffset l i d+k) by unfold a; omega, DataAt.byte data b.1 hlen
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
theorem sourceBounds (r : S54F.Row) (c st : Nat) :
    sourceAt r c st % 8 = 0 ∧ sourceAt r c st + 64 ≤ 0x38d0 := by
  unfold sourceAt
  split
  · decide
  next h =>
    have := (r.earlier (c := c) (by omega) (r.top c - 1 - st)).1
    have := r.shape.1
    unfold pairA S54F.Row.ix
    omega

theorem WalkFrame.trans {l : Fin 4} {c : Nat} {s t u : MachineState}
    (h : WalkFrame l c s t) (k : WalkFrame l c t u) : WalkFrame l c s u :=
  ⟨h.1.trans k.1 (fun _ z => z) (fun _ z => z), fun a ha => (k.2 a ha).trans (h.2 a ha)⟩

theorem WalkFrame.mem {l : Fin 4} {c : Nat} {s t : MachineState}
    (h : WalkFrame l c s t) : MemEqOutside chRng s t := by
  intro a ha
  have := ha (0x1000,0x1060) (by simp)
  have := ha (0x3600,0x38d0) (by simp)
  apply h.2
  refine ⟨by omega, fun st => ?_⟩
  have b := (sourceBounds (row91 l) c st).2
  dsimp only
  unfold sourceAt at b ⊢
  simp only [pairA] at b ⊢; split_ifs at b ⊢ <;> omega

theorem WalkFrame.pair {l : Fin 4} {c : Nat} {s t : MachineState} (h : WalkFrame l c s t)
    {i d : Nat} (hi : i < 10) (hd : d = 0 ∨ d = 16 ∨ 40 ≤ d ∧ d ≤ 64) :
    t.getMem (BitVec.ofNat 64 (pairA i + d)) = s.getMem (BitVec.ofNat 64 (pairA i + d)) := by
  apply h.2
  unfold Clean
  rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]
  refine ⟨by unfold pairA; omega, fun st => ?_⟩
  simp only [sourceAt,pairA]
  split <;> omega

theorem WalkFrame.data {l : Fin 4} {c : Nat} {s t : MachineState} (h : WalkFrame l c s t)
    {tree : Nat} {v : S54F.Table} {i : Nat} (hi : i < 10)
    (p : PairAt (row91 l) tree c v i s) : PairAt (row91 l) tree c v i t := by
  refine ⟨(h.pair hi (Or.inr (Or.inl rfl))).trans p.treeWord,?_,?_,?_⟩
  · intro hc
    obtain ⟨e,f⟩ := p.fst hc
    rw [lowAt,show pairA i+40+8=pairA i+48 by omega]
    exact ⟨(h.pair hi (by omega)).trans e,(h.pair hi (by omega)).trans f⟩
  · intro hc
    obtain ⟨e,f⟩ := p.snd hc
    rw [lowAt,show pairA i+56+8=pairA i+64 by omega]
    exact ⟨(h.pair hi (by omega)).trans e,(h.pair hi (by omega)).trans f⟩
  · intro hc
    exact (h.pair hi (Or.inl rfl)).trans (p.bits hc)


theorem table_keep_ro {l : Fin 4} {s t : MachineState}
    (valid : Site tab l) (ro : DataAt (paddedFoldTable (row91 l)) tab s)
    (fr : ∀ a : Word, 0x700000 ≤ a.toNat → t.getMem a = s.getMem a) :
    DataAt (paddedFoldTable (row91 l)) tab t := by
  intro i hi
  have b := valid
  unfold Site at b
  have len : (paddedFoldTable (row91 l)).length ≤ 9 * (htW l*4) + 15 := by
    unfold paddedFoldTable
    rw [List.length_append, List.length_replicate, foldTable, flat_length _ (rowLength _),
      List.length_range]
    change 9*(htW l*4) + _ ≤ _
    omega
  have : RO_FOLD_ODD = 0xff3c90 := rfl
  have : MEMORY_BYTES = 2^24 := rfl
  rw [Nat.mul_comm 4] at b
  refine (fr _ ?_).trans (ro i hi)
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem table_keep_high_base {l : Fin 4} {s t : MachineState}
    (valid : Site tab l) (ro : DataAt (paddedFoldTable (row91 l)) tab s)
    (fr : ∀ a : Word, 0x100000 ≤ a.toNat → t.getMem a = s.getMem a) :
    DataAt (paddedFoldTable (row91 l)) tab t := by
  exact table_keep_ro valid ro fun a ha => fr a (by omega)

theorem WalkFrame.padding {l : Fin 4} {c : Nat} {s t : MachineState}
    (h : WalkFrame l c s t) (i : Nat) (hi : i < 4) :
    t.getMem (BitVec.ofNat 64 (0x1020+8*i)) = s.getMem (BitVec.ofNat 64 (0x1020+8*i)) := by
  apply h.2
  unfold Clean
  rw [bv_ofNat_toNat_of_lt (by omega)]
  refine ⟨by omega,fun st => ?_⟩
  simp only [sourceAt,pairA]
  split <;> omega

/-- Only the tree words and the unpaired slot need initialization in the
pair array. Each first member overwrites the preceding leaf's high bits. -/
theorem BuffersBase.init {l : Fin 4} {tree : Nat} {s : MachineState}
    (ro : DataAt (paddedFoldTable (row91 l)) tab s)
    (tw : s.getMem 0x1008#64 = BitVec.ofNat 64 tree)
    (zeros : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020+8*i)) = 0#64)
    (trees : ∀ i < (row91 l).m+3, s.getMem (BitVec.ofNat 64 (pairA i+16)) = BitVec.ofNat 64 tree)
    (pad : ∀ i < (row91 l).m+3, (row91 l).pad i → lowAt s (pairA i+56) 0) :
    BuffersBase tab l tree 0 (fun _ _ => 0) s := by
  refine ⟨ro,tw,fun _ => zeros,fun i hi =>
    ⟨trees i hi,fun h => False.elim (by omega),?_,fun h => False.elim (by omega)⟩⟩
  intro h
  have hp := h.resolve_right (by omega)
  rw [S54F.Row.pair,if_pos hp]
  exact pad i hi hp

theorem BuffersBase.keep {l : Fin 4} {tree c : Nat} {v : S54F.Table} {s t : MachineState}
    (valid : Site tab l) (b : BuffersBase tab l tree c v s) (h : WalkFrame l c s t) : BuffersBase tab l tree c v t := by
  refine ⟨?_,?_,?_,fun i hi => h.data (by have := (row91 l).shape.1; omega) (b.pairs i hi)⟩
  · exact table_keep_high_base valid b.ro fun a ha => h.mem a (by simp [chRng]; omega)
  · refine (h.2 _ ?_).trans b.treeWord
    refine ⟨by decide,fun st => ?_⟩
    simp only [sourceAt,pairA,BitVec.reduceToNat]
    split <;> omega
  · exact fun hc i hi => (h.padding i hi).trans (b.zeros hc i hi)

theorem lookup_source_base (l : Fin 4) (valid : Site tab l) {c st n : Nat} {s : MachineState}
    (ro : DataAt (paddedFoldTable (row91 l)) tab s) (hc : c < (row91 l).size) (lo : (row91 l).plain ≤ c)
    (height : st + (n+1) = (row91 l).top c) :
    accessValid (pointerBase tab l c (n+1)) 2 = true ∧
    (s.getHalfword (pointerBase tab l c (n+1))).zeroExtend 64 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
    pointerBase tab l c (n+1) + 18446744073709551612#64 = pointerBase tab l c n := by
  have b := valid
  unfold Site at b
  have mem : MEMORY_BYTES = 2^24 := rfl
  have i : c - (row91 l).plain < 9 := by unfold S54F.Row.size at hc; omega
  have k : n+1 < htW l := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width at height
    change st + (n+1) = htW l - _ - 1 at height
    omega
  refine ⟨?_,?_,?_⟩
  · have := Nat.mul_le_mul_right (htW l*4) i
    rw [Nat.succ_mul,← Nat.mul_assoc] at this
    rw [Nat.mul_comm 4] at b
    unfold pointerBase tabOffset
    rw [← Nat.mul_assoc]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · rw [pointerBase,(fold_entry_base l valid ro i k).1,sourceAt,if_neg (by omega)]
    simp only [payload, Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,
      Nat.add_sub_of_le lo,S54F.Row.ix,show (row91 l).top c-1-st=n by omega]
  · have e : pointerBase tab l c (n+1) = pointerBase tab l c n + 4#64 := by
      unfold pointerBase tabOffset
      rw [bv_ofNat_add _ 4]
      congr 1; omega
    rw [e,BitVec.add_assoc]
    exact BitVec.add_zero _

private theorem upper_step (x y z : Node) :
    (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| upperPair y z =
      BitVec.ofNat 64 (hiMaskOf [x,y,z]) <<< 40 := by
  have hm : hiMaskOf [x,y,z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by
    simp [hiMaskOf]; ring
  rw [hm,upperPair]
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  generalize nodeHiBit x = a at *
  generalize nodeHiBit y = b at *
  generalize nodeHiBit z = d at *
  interval_cases a <;> interval_cases b <;> interval_cases d <;> decide

abbrev ptrRegs : List Reg := [.x6,.x7,.x10,.x17]

theorem tail_payload (l : Fin 4) {c tree : Nat} {s : MachineState} {v : S54F.Table}
    (b : BuffersBase tab l tree c v s) (st : Nat) :
    let a := sourceAt (row91 l) c st
    s.getMem (BitVec.ofNat 64 (a+8)) = BitVec.ofNat 64 tree ∧
    ∀ j < 4, s.getMem (BitVec.ofNat 64 (a+32+8*j)) = nodesPayloadWord (siblings (row91 l) v c st) j := by
  dsimp only [sourceAt,siblings]
  split
  next h =>
    refine ⟨b.treeWord,?_⟩
    intro j hj
    exact (b.zeros h j hj).trans (by interval_cases j <;> rfl)
  next h =>
    let i := (row91 l).ix c st
    have e := (row91 l).earlier (c := c) (by omega) ((row91 l).top c-1-st)
    change i < (row91 l).m+3 ∧ (row91 l).left i < c ∧ (¬ (row91 l).pad i → (row91 l).left i+1 < c) at e
    have p := b.pairs i e.1
    obtain ⟨u0,u1⟩ := p.fst e.2.1
    obtain ⟨w0,w1⟩ := p.snd (or_iff_not_imp_left.mpr e.2.2)
    refine ⟨p.treeWord,?_⟩
    intro j hj
    interval_cases j
    exacts [u0,u1,w0,w1]

theorem walk_query (l : Fin 4) {tree lf c st : Nat} {s : MachineState} {v : S54F.Table} {x : Node}
    (hlo : lf < 1024) (x10 : s.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 l) c st))
    (x11 : s.getReg .x11 = 64#64)
    (w0 : s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st)) =
      packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)))
    (w1 : s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st+8)) = BitVec.ofNat 64 tree)
    (w2 : s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st+16)) = nodeLo0 x)
    (w3 : s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st+24)) = nodeLo1 x)
    (tail : ∀ j < 4, s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st+32+8*j)) =
      nodesPayloadWord (siblings (row91 l) v c st) j) :
    hashInput s = (row91 l).query (address tree lf) v c st x := by
  have eq : (row91 l).query (address tree lf) v c st x =
      wireCircuit 1 (by decide) KIND_F_HT l (address tree lf).tree.val lf c st (x :: siblings (row91 l) v c st) := by
    have hl : (address tree lf).leaf.val = lf := Nat.mod_eq_of_lt (by omega)
    rw [S54F.Row.query,hl,siblings]; split <;> rfl
  have ht : BitVec.ofNat 64 (address tree lf).tree.val = BitVec.ofNat 64 tree := by
    change BitVec.ofNat 64 (tree % 2^64) = _
    exact BitVec.eq_of_toNat_eq (by simp)
  have bd := sourceBounds (row91 l) c st
  rw [eq,wireCircuit]
  apply hashInput_eq_mkQuery s _ 1 le_rfl _ x10 x11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact bd.1)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  rw [← ht] at w1
  intro j hj
  rw [bv_ofNat_add]
  change j < 8 at hj
  interval_cases j
  · exact w0
  · exact w1
  · exact w2
  · exact w3
  · exact tail 0 (by decide)
  · exact tail 1 (by decide)
  · exact tail 2 (by decide)
  · exact tail 3 (by decide)

theorem ofNat_valid {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_align8 h8 hhi

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  exact h this
theorem nrKeep {a b d : Reg} {nd : Node} {s t : MachineState} {c : List Reg} (h : NodeRegs s a b d nd) (hr : RegsPreserved c s t)
    (hc : ([a, b, d] : List Reg).all (fun r => !c.contains r) = true) : NodeRegs t a b d nd := by
  have k : ∀ r ∈ ([a, b, d] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by simp)).trans h.1, (k _ (by simp)).trans h.2.1, (k _ (by simp)).trans h.2.2⟩
theorem simMapBind {image : Image} {s : MachineState} {α β : Type} {z : OracleComp HashSpec α}
    {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : SimRun image s z m P) (f : α → β) :
    SimRun image s (z >>= fun x => pure (f x)) m (fun t y k => ∃ a, P t a k ∧ y = f a) := by
  have hh := h.map f
  rw [map_eq_bind_pure_comp] at hh
  exact hh


/-! ### Relocatable body. Plain and absorbing chains differ only in
the four instructions selecting a pair and the branch displacement. -/

variable {image : Image} {base : Word}

/-- The signer inserts a save before each hash and after the last hash.
The backward branch includes the save, while fallthrough reaches its copy.
The ordinary and verifier bodies have no save. -/
def rewind : Option Bool → Word
  | none => 0
  | some top => if top then 44 else 16

def resumePC (base : Word) (mode : Option Bool) (n : Nat) :=
  if n = 0 then base else base - rewind mode

def branchCode (p : Bool) (mode : Option Bool) :=
  (backCode p).take 11 ++ [match mode with
    | none => if p then 0xfa081ee3#32 else 0xfa0816e3#32
    | some false => if p then 0xfa0816e3#32 else 0xf8081ee3#32
    | some true => if p then 0xf80818e3#32 else 0xf80810e3#32]

def bodyCode (p : Bool) (mode : Option Bool) :=
  hiCode ++ (if p then [] else 0x0008d503#32 :: ptrCode) ++
  storeCode ++ [0x00000073#32] ++ branchCode p mode

structure BodyAt (image : Image) (base : Word) (p : Bool) (mode : Option Bool) : Prop where
  hi : CodeAt image base hiCode
  load : p = false → CodeAt image (base+8#64) [0x0008d503#32]
  ptr : p = false → CodeAt image (base+12#64) ptrCode
  store : CodeAt image (storePC base p) storeCode
  hash : CodeAt image (storePC base p + 12#64) [0x00000073#32]
  back : CodeAt image (storePC base p + 16#64) (branchCode p mode)

theorem bodyAt {p : Bool} {mode : Option Bool} (hc : CodeAt image base (bodyCode p mode)) :
    BodyAt image base p mode := by
  cases p
  · refine ⟨?_,fun _ => CodeAt.sub hc 2 1 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode]),fun _ => CodeAt.sub hc 3 3 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode]),
      CodeAt.sub hc 6 3 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode]),?_,?_⟩
    · have h := CodeAt.sub hc 0 2 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode])
      rw [show BitVec.ofNat 64 (4*0) = 0#64 by rfl,BitVec.add_zero] at h
      exact h
    · rw [storePC,BitVec.add_assoc]; exact CodeAt.sub hc 9 1 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode])
    · rw [storePC,BitVec.add_assoc]; exact CodeAt.sub hc 10 12 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode])
  · refine ⟨?_,by simp,by simp,CodeAt.sub hc 2 3 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode]),?_,?_⟩
    · have h := CodeAt.sub hc 0 2 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode])
      rw [show BitVec.ofNat 64 (4*0) = 0#64 by rfl,BitVec.add_zero] at h
      exact h
    · rw [storePC,BitVec.add_assoc]; exact CodeAt.sub hc 5 1 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode])
    · rw [storePC,BitVec.add_assoc]; exact CodeAt.sub hc 6 12 (by simp [bodyCode,hiCode,ptrCode,storeCode,branchCode,backCode])

abbrev LoopAt (image : Image) (base : Word) (p : Bool) := BodyAt image base p none

theorem loopAt {p : Bool} (hc : CodeAt image base (loopCode p)) : LoopAt image base p := by
  apply bodyAt
  cases p <;> exact hc

shrincs_block hiStep := symRun {} hiCode 0x1000#64 2
shrincs_block ptrStep := symRun {} ptrCode 0x1000#64 3
shrincs_block storeStep := symRun {} storeCode 0x1000#64 3
shrincs_block backStep := symRun {} (backCode true) 0x1000#64 12

def branchResult (p : Bool) (mode : Option Bool) : Result :=
  {backStep.res with pc := .ite .ne (backStep.res.st.regs.get .x16) (.c 0#64) (.c ((if p then 0xfe8#64 else 0xfd8#64) - rewind mode)) (.c 0x1030#64)}

theorem branch_checked (p : Bool) (mode : Option Bool) :
    symRun {} (branchCode p mode) 0x1000#64 12 = some (branchResult p mode) := by cases mode <;> cases p <;> first | rfl | rename_i b; cases b <;> rfl
theorem walk_post (l : Fin 4) {c st n lf : Nat} {mode : Option Bool} (code : BodyAt image base (plainAt l c) mode)
    (hst : st+n+1 ≤ (row91 l).top c) {s : MachineState} {ans : BitVec 256}
    (pc : s.pc = storePC base (plainAt l c) + 16#64)
    (x12 : s.getReg .x12 = ADDR_HOUT)
    (x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0)
    (x16 : s.getReg .x16 = BitVec.ofNat 64 (n+1))
    (x25 : s.getReg .x25 = 1#64 <<< 33)
    (x27 : s.getReg .x27 = 135#64) (out : HoutAt s ans) :
    ∃ t, Steps image s 12 15 t ∧ t.pc = loopPC (resumePC base mode n) l c n ∧
      NodeRegs t .x28 .x29 .x30 (chainNodeOf ans) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+1) 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x6,.x13,.x16,.x28,.x29,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have b := (row91 l).shape.2.2.1
  unfold S54F.Row.top S54F.Row.width at hst

  have run := symRun_reloc (branch_checked _ mode) (by cases mode with
    | none => cases plainAt l c <;> rfl
    | some b => cases b <;> cases plainAt l c <;> rfl) code.back s pc (by
    simp only [Result.obligs,branchResult,backStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x12,ADDR_HOUT]
    decide)

  let r := branchResult (plainAt l c) mode
  let t := r.st.toState s (r.pc.eval s + ((storePC base (plainAt l c) + 16#64)-0x1000#64))
  have t16 : t.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [t,r,SymState.toState_getReg,branchResult,backStep.res,RegFile.get,E.eval,BinOp.eval,x16]
    exact bv_add_neg_one (by omega)
  refine ⟨_,run,?_,?_,?_,t16,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · have h16 : (s.getReg .x16 + 18446744073709551615#64) = BitVec.ofNat 64 n := t16
    simp only [Result.toState, SymState.toState_pc, branchResult, backStep.res, RegFile.get,
      E.eval, BinOp.eval, CmpOp.eval, h16, bne_iff_ne, loopPC]
    by_cases hn : n = 0

    · rw [hn,if_pos rfl, if_neg (by simp)]
      simp only [resumePC,if_true]
      unfold storePC exitPC
      cases plainAt l c <;> rw [BitVec.add_assoc base] <;> exact bv_reloc_off base _ _ _ rfl
    · rw [if_pos (ofNat_ne (b := 0) (by omega) (by decide) hn),if_neg hn]
      rw [resumePC, if_neg hn, BitVec.sub_eq_add_neg, BitVec.add_assoc,BitVec.add_comm (-_),← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
      unfold storePC
      cases plainAt l c <;> rw [BitVec.add_assoc base] <;> apply congrArg (fun y : Word => y - rewind mode) <;>
        exact (bv_reloc_off base _ _ 0#64 rfl).trans (BitVec.add_zero base)
  · have a : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 := out 0 (by decide)
    have b : s.getMem (ADDR_HOUT+8#64) = ans.extractLsb' 64 64 := out 1 (by decide)
    have d : s.getMem (ADDR_HOUT+16#64) = ans.extractLsb' 128 64 := out 2 (by decide)
    obtain ⟨e0,e1,e2⟩ := chainNodeOf_parts ans
    refine ⟨?_,?_,?_⟩ <;> simp only [SymState.toState_getReg,branchResult,backStep.res,RegFile.get,E.eval,BinOp.eval,x12,x27,a,b,d]
    exacts [e0.symm,e1.symm,e2.symm]
  · simp only [SymState.toState_getReg,branchResult,backStep.res,RegFile.get,E.eval,BinOp.eval,x13,x25]
    exact packHdr0_add_step _ _ _ _ _ (by omega)

/-- The stores before ECALL leave the tree word and both absorbed endpoints alone. -/

theorem walk_store (code : CodeAt image base storeCode)
    {s : MachineState} {a : Nat} {x : Node} {header : Word}
    (pc : s.pc = base) (ha : a+64 ≤ 0x1000000) (h8 : a%8 = 0)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 a) (x6 : s.getReg .x6 = header)
    (node : NodeRegs s .x28 .x29 .x30 x) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = base+12#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ p, p ≠ BitVec.ofNat 64 a → p ≠ BitVec.ofNat 64 (a+16) → p ≠ BitVec.ofNat 64 (a+24) →
        t.getMem p = s.getMem p) ∧ t.getMem (BitVec.ofNat 64 a) = header ∧
      t.getMem (BitVec.ofNat 64 (a+16)) = nodeLo0 x ∧ t.getMem (BitVec.ofNat 64 (a+24)) = nodeLo1 x := by
  have a16 : BitVec.ofNat 64 a + 16#64 = BitVec.ofNat 64 (a+16) := bv_ofNat_add _ _
  have a24 : BitVec.ofNat 64 a + 24#64 = BitVec.ofNat 64 (a+24) := bv_ofNat_add _ _

  have st := symRun_reloc storeStep rfl code s pc (by
    simp only [Result.obligs,storeStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a16,a24,BitVec.add_zero,x10]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,st,bv_reloc_eq base _ _ rfl,fun r => by cases r <;> rfl,?_,?_,?_,?_⟩
  · intro p h0 h16 h24
    simp only [Result.toState, SymState.toState_getMem,  storeStep.res, memEval, Addr.eval,
      E.eval, a16,a24,BitVec.add_zero,x10,if_neg h0,if_neg h16,if_neg h24]
  all_goals
    simp only [Result.toState, SymState.toState_getMem,  storeStep.res, memEval, Addr.eval,
      E.eval, a16,a24,BitVec.add_zero,x10,x6,node.1,node.2.1,if_true]
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]

theorem walk_prepare (l : Fin 4) (valid : Site tab l) {c st n tree lf : Nat} {s : MachineState} {v : S54F.Table} {x : Node}
    {mode : Option Bool} (code : BodyAt image base (plainAt l c) mode) (hc : c < (row91 l).size) (height : st + (n+1) = (row91 l).top c)
    (b : BuffersBase tab l tree c v s) (h : WalkAtBase tab base l lf c st (n+1) x s) :
    ∃ t k, k = (if plainAt l c then 2 else 6) ∧ Steps image s k k t ∧ t.pc = storePC base (plainAt l c) ∧
      RegsPreserved ptrRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
      t.getReg .x6 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)) ∧
      ((row91 l).plain ≤ c → t.getReg .x17 = pointerBase tab l c n) := by

  have pc : s.pc = base := by simpa [loopPC] using h.pc
  have run := symRun_reloc hiStep rfl code.hi s pc trivial
  let u := hiStep.res.st.toState s (hiStep.res.pc.eval s + (base - 0x1000#64))
  have pu : u.pc = base + 8#64 := bv_reloc_eq base _ _ rfl
  have ru : RegsPreserved ptrRegs s u := SymState.regsPreserved rfl s _
  have u6 : u.getReg .x6 = (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| packHdr0 0 KIND_F_HT l lf c st 0 := by
    rw [← h.regs.2.2,← h.x13]; rfl
  have src := h.src
  by_cases plain : c < (row91 l).plain

  · rw [if_pos plain] at src
    have eq : plainAt l c = true := decide_eq_true plain
    refine ⟨u,2,by rw [eq]; rfl,run,by rw [eq]; exact pu,ru,fun _ => rfl,?_,?_,by omega⟩
    · rw [sourceAt,if_pos plain]; exact src
    · rw [u6,BitVec.or_comm,siblings,if_pos plain,show hiMaskOf [x] = nodeHiBit x by simp [hiMaskOf]]
      exact packHdr0_or_hiMask _ _ _ _ _ _ (by have := nodeHiBit_lt2 x; omega)

  rw [if_neg plain] at src
  have flag : plainAt l c = false := decide_eq_false plain
  have lo : (row91 l).plain ≤ c := by omega
  obtain ⟨acc,load,dec⟩ := lookup_source_base l valid b.ro hc lo height
  let a := sourceAt (row91 l) c st
  let z := (u.setReg .x10 (BitVec.ofNat 64 a)).setPC (u.pc+4)
  have su : Steps image u 1 1 z := by
    have hf : fetch image u = some (.base (.LHU .x10 .x17 0)) :=

      (CodeAt.fetch_at (code.load flag) 0 0x0008d503#32 rfl u (by simpa using pu)).trans rfl
    have us : u.getReg .x17 = pointerBase tab l c (n+1) := src
    have eq : ordinaryStep u (.base (.LHU .x10 .x17 0)) = some z := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,us,show signExtend12 0 = 0#64 from rfl,
        BitVec.add_zero,acc,↓reduceIte,execInstrBr]
      exact congrArg (fun w => some ((u.setReg .x10 w).setPC (u.pc+4))) load
    exact Steps.step hf eq (Steps.refl _)

  have pz : z.pc = base + 12#64 := by
    change u.pc + 4#64 = _
    rw [pu,BitVec.add_assoc]; rfl
  have rz : RegsPreserved ptrRegs u z :=
    setReg_regsPreserved (clob := ptrRegs) (rd := .x10) (by decide) u (BitVec.ofNat 64 a)
  let i := (row91 l).ix c st
  have early := (row91 l).earlier lo ((row91 l).top c-1-st)
  change i < (row91 l).m+3 ∧ (row91 l).left i < c ∧ (¬ (row91 l).pad i → (row91 l).left i+1 < c) at early
  have shape := (row91 l).shape.1
  have addr : z.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA i) := by
    change BitVec.ofNat 64 (sourceAt (row91 l) c st) + _ = _
    rw [sourceAt,if_neg plain,BitVec.ofNat_add,BitVec.add_assoc]; exact BitVec.add_zero _

  have sz := symRun_reloc ptrStep rfl (code.ptr flag) z pz (by
    simp only [Result.obligs,ptrStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,and_true]
    exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))

  let t := ptrStep.res.st.toState z (ptrStep.res.pc.eval z + ((base+12#64)-0x1000#64))
  have pt : t.pc = storePC base (plainAt l c) := by
    rw [flag]; exact bv_reloc_off base _ _ _ (by simp only [ptrStep.res,E.eval]; decide)
  have rt : RegsPreserved ptrRegs z t := SymState.regsPreserved rfl z _
  have sub : ∀ r ∈ ptrRegs, r ∈ ptrRegs := fun _ g => g
  refine ⟨t,6,by rw [flag]; rfl,(run.trans su).trans sz,pt,(ru.trans rz sub sub).trans rt sub sub,fun _ => rfl,rfl,?_,fun _ => ?_⟩
  · have bits := (b.pairs i early.1).bits early.2.1
    have right : (if (row91 l).left i+1 < c then ((row91 l).pair v i).2 else 0) = ((row91 l).pair v i).2 := by
      split
      · rfl
      next hbad => rw [S54F.Row.pair, if_pos (by by_contra hp; exact hbad (early.2.2 hp))]
    rw [right] at bits
    have z6 : z.getReg .x6 = u.getReg .x6 := rfl
    change z.getReg .x6 ||| z.getMem (z.getReg .x10 + 18446744073709551608#64) = _
    have mem : ∀ q, z.getMem q = s.getMem q := fun _ => rfl
    rw [addr,mem,bits,z6,u6,BitVec.or_comm _ (packHdr0 ..),BitVec.or_assoc,upper_step,
      siblings,if_neg plain]
    exact packHdr0_or_hiMask _ _ _ _ _ _ ((hiMaskOf_lt_pow _).trans_le (by exact show 2^3 ≤ 2^24 by decide))
  · have z17 : z.getReg .x17 = pointerBase tab l c (n+1) := src
    rw [← dec,← z17]; rfl

theorem body_step (l : Fin 4) (valid : Site tab l) {c st n tree lf : Nat} {s : MachineState} {v : S54F.Table} {x : Node}
    {mode : Option Bool} (code : BodyAt image base (plainAt l c) mode) (hlo : lf < 1024) (hc : c < (row91 l).size) (height : st + (n+1) = (row91 l).top c)
    (b : BuffersBase tab l tree c v s) (h : WalkAtBase tab base l lf c st (n+1) x s) :
    SimRun image s (hQuery ((row91 l).query (address tree lf) v c st x)) (stepsPer (plainAt l c))
      (fun t ans k => WalkAtBase tab (resumePC base mode n) l lf c (st+1) n (chainNodeOf ans) t ∧ WalkFrame l c s t ∧
        k = ⟨stepsPer (plainAt l c),cyclesPer (plainAt l c),1,1⟩) := by
  obtain ⟨u,j,hj,su,pu,ru,mu,u10,u6,u17⟩ := walk_prepare l valid code hc height b h
  have bd := sourceBounds (row91 l) c st
  obtain ⟨w,sw,pw,rw,mw,w0,w2,w3⟩ := walk_store code.store pu (by omega) bd.1 u10 u6 (nrKeep h.regs ru (by decide))
  let a := sourceAt (row91 l) c st
  have unchanged (d : Nat) (hd : d = 8 ∨ 32 ≤ d ∧ d < 64) :
      w.getMem (BitVec.ofNat 64 (a+d)) = s.getMem (BitVec.ofNat 64 (a+d)) := by
    unfold a
    rw [mw _ (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))
      (ofNat_ne (by omega) (by omega) (by omega)),mu]
  have w10 := (rw .x10).trans u10
  have w11 := (rw .x11).trans ((ru _ (by decide)).trans h.x11)
  have w12 := (rw .x12).trans ((ru _ (by decide)).trans h.x12)
  obtain ⟨treeMem,tail⟩ := tail_payload l b st
  have hq := walk_query l hlo w10 w11 w0 ((unchanged 8 (by omega)).trans treeMem) w2 w3 (v := v) (by
    intro i hi
    rw [Nat.add_assoc,unchanged _ (by omega),← Nat.add_assoc]
    exact tail i hi)
  have hf : fetch image w = some (.base .ECALL) :=
    (CodeAt.fetch_at code.hash 0 0x00000073#32 rfl w (by simpa using pw)).trans decode_ecall
  have hv := hashArgumentsValid_of w _ ADDR_HOUT 1 w10 w11 w12 le_rfl
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact bd.1)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hh := SimRun.of_hash hf ((rw .x5).trans ((ru _ (by decide)).trans h.x5)) hv hq
  refine ((SimRun.steps_then (su.trans sw) hh).then_steps_var (M := 12) ?_).conseq
    (by rw [hj]; cases plainAt l c <;> decide) (fun _ _ _ e _ => e)
  rintro _ ans _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  let z := writeHash w ans

  have pz : z.pc = storePC base (plainAt l c) + 16#64 := by
    rw [show z = writeHash w ans by rfl,writeHash_pc,pw,BitVec.add_assoc]; rfl
  have out : HoutAt z ans := by
    have hw := writeHash_getMem_words w ans
    rw [w12] at hw
    intro i hi
    interval_cases i
    exacts [hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
  have rz (r : Reg) : z.getReg r = u.getReg r := (writeHash_getReg _ _ _).trans (rw r)
  have rs : RegsPreserved ptrRegs s z := fun r hr => (rz r).trans (ru r hr)
  obtain ⟨t,run,pt,node,t13,t16,rt,mt⟩ := walk_post l code (by omega) pz
    ((rs _ (by decide)).trans h.x12) ((rs _ (by decide)).trans h.x13)
    ((rs _ (by decide)).trans h.x16) ((rs _ (by decide)).trans h.x25)
    ((rs _ (by decide)).trans h.x27) out
  have regs : RegsPreserved walkRegs s t := rs.trans rt (by decide) (by decide)
  refine ⟨_,_,_,le_rfl,run,⟨pt,node,(regs _ (by decide)).trans h.x5,(regs _ (by decide)).trans h.x11,
    (regs _ (by decide)).trans h.x12,t13,t16,(regs _ (by decide)).trans h.x25,
    (regs _ (by decide)).trans h.x27,?_⟩,⟨regs,?_⟩,?_⟩
  · split
    · exact (rt _ (by decide)).trans ((rz _).trans (u10.trans (by rw [sourceAt,if_pos (by assumption)])))
    · exact (rt _ (by decide)).trans ((rz _).trans (u17 (by omega)))
  · intro p hp
    have hz : z.getMem p = w.getMem p := by
      have := hp.1
      apply writeHash_getMem_ne <;> rw [w12] <;> rintro rfl <;> revert this <;> decide
    rw [mt,hz,mw,mu]
    all_goals
      have keep := hp.2 st
      dsimp only at keep
      intro eq
      have := congrArg BitVec.toNat eq
      rw [bv_ofNat_toNat_of_lt (by omega)] at this
      omega
  · have one : ((row91 l).query (address tree lf) v c st x).blocks = 1 := by
      unfold S54F.Row.query; split <;> rfl

    rw [hj,one]
    cases plainAt l c <;> rfl

theorem walk_step_base (l : Fin 4) (valid : Site tab l) {c st n tree lf : Nat} {s : MachineState} {v : S54F.Table} {x : Node}
    (code : LoopAt image base (plainAt l c)) (hlo : lf < 1024) (hc : c < (row91 l).size) (height : st + (n+1) = (row91 l).top c)
    (b : BuffersBase tab l tree c v s) (h : WalkAtBase tab base l lf c st (n+1) x s) :
    SimRun image s (hQuery ((row91 l).query (address tree lf) v c st x)) (stepsPer (plainAt l c))
      (fun t ans k => WalkAtBase tab base l lf c (st+1) n (chainNodeOf ans) t ∧ WalkFrame l c s t ∧
        k = ⟨stepsPer (plainAt l c),cyclesPer (plainAt l c),1,1⟩) := by
  have eq : resumePC base none n = base := by unfold resumePC; split <;> simp [rewind,BitVec.sub_eq_add_neg]
  simpa only [eq] using body_step l valid code hlo hc height b h

/-- Both ordinary and absorbing loops implement the exact S54F trace.
The current node may be a field start or an arbitrary sent value. -/
theorem run_chain_base (l : Fin 4) (c : Nat)
    (valid : Site tab l) (link : CodeAt image base (loopCode (plainAt l c))) : RunChainBase tab image base l c := by
  intro tree lf v hlo hc n st height s x b h
  have code := loopAt link
  induction n generalizing st s x with
  | zero =>
    rw [S54F.Row.walkM,Nat.mul_zero]
    refine (SimRun.of_steps_val (fun _ : Nat => x) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨h.pc,h.regs,⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩,by simp⟩
  | succ n ih =>
    rw [S54F.Row.walkM]
    refine ((walk_step_base l valid code hlo hc height b h).bind (fun t a _ ht _ =>
      simMapBind (ih (st+1) (by omega) (b.keep valid ht.2.1) ht.1)
        (fun w i => if i = st then x else w i))).conseq (by rw [Nat.mul_succ,Nat.add_comm]) ?_
    rintro u _ k ⟨t,a,k1,k2,⟨_,f1,rfl⟩,_,⟨w,⟨pu,nu,f2,rfl⟩,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    refine ⟨pu,nu,f1.trans f2,?_⟩
    simp only [ExecCost.add,Nat.mul_succ,Nat.add_comm 1]
    rw [Nat.add_comm (stepsPer _), Nat.add_comm (cyclesPer _)]

/-! ### Full walks for generation. The caller sets x21 to the starts for this
leaf and x9 to its three 24-byte output cells. The table address in x23
uses the verifier layout. No nonce hash is made before the tree search. -/

def insI (op off : Nat) := BitVec.ofNat 32 (op + off*2^20)
def insS (op off : Nat) := BitVec.ofNat 32 (op + (off%32)*2^7 + off/32*2^25)
def beginCode (l : Fin 4) (c : Nat) :=
  let n := (row91 l).top c
  [insI 0xabe03 (24*c), insI 0xabe83 (24*c+8), insI 0xabf03 (24*c+16),
   insI 0x813 n, insI 0x693 c, 0x01c69693#32, 0x0186e6b3#32,
   if plainAt l c then 0x000d0513#32 else
     insI 0xb8893 (tabOffset l (c-(row91 l).plain) n)]

def pairCode (i h : Nat) :=
  let a := 72*i
  [insS 0x01cb3023 (a+40+16*h), insS 0x01db3023 (a+48+16*h), insI 0xf1f13 (41+h)] ++
  (if h = 0 then [] else [insI 0xb3303 a, 0x006f6f33#32]) ++ [insS 0x01eb3023 a]

def rootCode (i : Nat) :=
  [insS 0x01c4b023 (24*i), insS 0x01d4b023 (24*i+8), insS 0x01e4b023 (24*i+16)]

def location (r : Reg) (a : Nat) : Addr := ⟨some (.reg r),BitVec.ofNat 64 a⟩
def pairIndex (r : S54F.Row) (c : Nat) :=
  if c < r.plain then c/2 else r.m+(c-r.plain)/2
def memberIndex (r : S54F.Row) (c : Nat) :=
  if c < r.plain then c%2 else (c-r.plain)%2

def pairResult (i h : Nat) (pc : Word) : Result :=
  let a := location .x22 (72*i)
  let b := location .x22 (72*i+40+16*h)
  let d := location .x22 (72*i+48+16*h)
  let bit := E.bin .sll (.reg .x30) (.c (BitVec.ofNat 64 (41+h)))
  let high := if h = 0 then bit else E.bin .or bit a.toE.ld
  let rs := RegFile.init.set .x30 high
  let rs := if h = 0 then rs else rs.set .x6 a.toE.ld
  ⟨⟨rs,[(a,high),(d,.reg .x29),(b,.reg .x28)],[.valid a 8,.valid d 8,.valid b 8]⟩,
    .c pc,.fuel,4+2*h,4+2*h⟩


def beginResult (l : Fin 4) (c : Nat) : Result :=
  let a := location .x21 (24*c)
  let b := location .x21 (24*c+8)
  let d := location .x21 (24*c+16)
  let n := (row91 l).top c
  let hdr := E.bin .or (.c (BitVec.ofNat 64 c <<< 28)) (.reg .x24)
  let rs := ((RegFile.init.set .x28 a.toE.ld).set .x29 b.toE.ld).set .x30 d.toE.ld
  let rs := (rs.set .x16 (.c (BitVec.ofNat 64 n))).set .x13 hdr
  let rs := if plainAt l c then rs.set .x10 (.reg .x26)
    else rs.set .x17 (addC (.reg .x23) (BitVec.ofNat 64 (tabOffset l (c-(row91 l).plain) n)))
  ⟨⟨rs,[],[.valid d 8,.valid b 8,.valid a 8]⟩,.c 0x1020#64,.fuel,8,8⟩

def rootResult (i : Nat) : Result :=
  let a := location .x9 (24*i)
  let b := location .x9 (24*i+8)
  let d := location .x9 (24*i+16)
  ⟨⟨RegFile.init,[(d,.reg .x30),(b,.reg .x29),(a,.reg .x28)],
    [.valid d 8,.valid b 8,.valid a 8]⟩,.c 0x100c#64,.fuel,3,3⟩

def BeginChecked (l : Fin 4) (c : Nat) : Prop :=
  symRun {} (beginCode l c) 0x1000#64 8 = some (beginResult l c) ∧
  allPcIndep (beginCode l c) = true

def pairPC (h : Nat) := 0x1000#64 + BitVec.ofNat 64 (4*(4+2*h))

def PairChecked (i h : Nat) : Prop :=
  symRun {} (pairCode i h) 0x1000#64 (4+2*h) = some (pairResult i h (pairPC h)) ∧
  allPcIndep (pairCode i h) = true

theorem root_checked (i : Nat) (hi : i < 3) :
    symRun {} (rootCode i) 0x1000#64 3 = some (rootResult i) ∧
    allPcIndep (rootCode i) = true := by
  interval_cases i <;> exact ⟨rfl,rfl⟩

section
set_option Elab.async false
set_option maxHeartbeats 850000

private theorem pair_checked (i h : Nat) (hi : i < 10) (hh : h ≤ 1) : PairChecked i h := by
  interval_cases i <;> interval_cases h <;> exact ⟨rfl,rfl⟩

private theorem check0_0 (c : Nat) (lo : 0 ≤ c) (hi : c < 6) : BeginChecked 0 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check0_6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : BeginChecked 0 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check0_12 (c : Nat) (lo : 12 ≤ c) (hi : c < 18) : BeginChecked 0 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check0_18 (c : Nat) (lo : 18 ≤ c) (hi : c < 21) : BeginChecked 0 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check0 (c : Nat) (hc : c < 21) : BeginChecked 0 c := by
  by_cases a : c < 6
  · exact check0_0 c (by omega) a
  by_cases b : c < 12
  · exact check0_6 c (by omega) b
  by_cases d : c < 18
  · exact check0_12 c (by omega) d
  exact check0_18 c (by omega) hc

private theorem check1_0 (c : Nat) (lo : 0 ≤ c) (hi : c < 6) : BeginChecked 1 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check1_6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : BeginChecked 1 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check1_12 (c : Nat) (lo : 12 ≤ c) (hi : c < 18) : BeginChecked 1 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check1_18 (c : Nat) (lo : 18 ≤ c) (hi : c < 22) : BeginChecked 1 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check1 (c : Nat) (hc : c < 22) : BeginChecked 1 c := by
  by_cases a : c < 6
  · exact check1_0 c (by omega) a
  by_cases b : c < 12
  · exact check1_6 c (by omega) b
  by_cases d : c < 18
  · exact check1_12 c (by omega) d
  exact check1_18 c (by omega) hc

private theorem check2_0 (c : Nat) (lo : 0 ≤ c) (hi : c < 6) : BeginChecked 2 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check2_6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : BeginChecked 2 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check2_12 (c : Nat) (lo : 12 ≤ c) (hi : c < 18) : BeginChecked 2 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check2_18 (c : Nat) (lo : 18 ≤ c) (hi : c < 21) : BeginChecked 2 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check2 (c : Nat) (hc : c < 21) : BeginChecked 2 c := by
  by_cases a : c < 6
  · exact check2_0 c (by omega) a
  by_cases b : c < 12
  · exact check2_6 c (by omega) b
  by_cases d : c < 18
  · exact check2_12 c (by omega) d
  exact check2_18 c (by omega) hc

theorem begin_checked (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) : BeginChecked l c := by
  fin_cases l
  · exact check0 c hc
  · exact check1 c hc
  · exact check2 c hc
  · change c < 22 at hc
    change BeginChecked 3 c
    by_cases h : c < 2
    · interval_cases c <;> exact ⟨rfl,rfl⟩
    have same : (row91 3).top c = (row91 1).top c := by
      change 43 - (if c < 0 then 1 else 0) - 1 = 43 - (if c < 2 then 1 else 0) - 1
      rw [if_neg h,if_neg (by omega)]
    unfold BeginChecked beginCode beginResult
    rw [same]
    exact check1 c hc
end

def genRange (dst : Nat) := (dst,dst+72) :: chRng
def endCode (r : S54F.Row) (c : Nat) :=
  if c < r.plain+6 then pairCode (pairIndex r c) (memberIndex r c)
  else rootCode (c-(r.plain+6))

def piece (l : Fin 4) (c : Nat) :=
  beginCode l c ++ (loopCode (plainAt l c) ++ endCode (row91 l) c)

def codePrefix (l : Fin 4) : Nat → List (BitVec 32)
  | 0 => []
  | c+1 => codePrefix l c ++ piece l c

def leafCode (l : Fin 4) := codePrefix l (row91 l).size
def next (pc : Word) (code : List (BitVec 32)) := pc + BitVec.ofNat 64 (4*code.length)

theorem split_code {a b : List (BitVec 32)} (h : CodeAt image base (a ++ b)) :
    CodeAt image base a ∧ CodeAt image (next base a) b := by
  have left := CodeAt.sub h 0 a.length (by simp)
  have right := CodeAt.sub h a.length b.length (by simp)
  rw [show BitVec.ofNat 64 (4*0) = 0#64 by rfl,BitVec.add_zero,List.drop_zero,List.take_left] at left
  rw [List.drop_left,List.take_length] at right
  exact ⟨left,right⟩

theorem next_append (pc : Word) (a b : List (BitVec 32)) :
    next pc (a ++ b) = next (next pc a) b := by
  simp only [next,List.length_append,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

/-- Initial buffers and fixed registers for the unrolled chains. -/
structure GenAtBase (tab : Nat) (l : Fin 4) (tree lf src dst : Nat) (x : S54F.Sends)
    (c : Nat) (v : S54F.Table) (s : MachineState) : Prop where
  inputs : ∀ i < (row91 l).size, NodeAt s (BitVec.ofNat 64 (src+24*i)) (x i)
  bufs : BuffersBase tab l tree c v s
  zeros : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020+8*i)) = 0#64
  outs : ∀ i < c-((row91 l).plain+6),
    NodeAt s (BitVec.ofNat 64 (dst+24*i)) ((row91 l).endAt v ((row91 l).plain+6+i))
  x5 : s.getReg .x5 = 0#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 dst
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x21 : s.getReg .x21 = BitVec.ofNat 64 src
  x22 : s.getReg .x22 = 0x3600#64
  x23 : s.getReg .x23 = BitVec.ofNat 64 tab
  x24 : s.getReg .x24 = (BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)
  x25 : s.getReg .x25 = 1#64 <<< 33
  x26 : s.getReg .x26 = 0x1000#64
  x27 : s.getReg .x27 = 135#64

abbrev GenAt (l : Fin 4) := GenAtBase (tabBase l) l

structure Space (src dst : Nat) : Prop where
  srcLo : 0x3c000 ≤ src
  srcHi : src+528 ≤ 0xd4000
  src8 : src%8 = 0
  dstLo : 0xd4000 ≤ dst
  dstHi : dst+72 ≤ 0x100000
  dst8 : dst%8 = 0

theorem begin_run {l : Fin 4} {tree lf src dst c : Nat} {s : MachineState}
    {x : S54F.Sends} {v : S54F.Table} (space : Space src dst)
    (hlo : lf < 1024) (hc : c < (row91 l).size) (h : GenAtBase tab l tree lf src dst x c v s)
    (link : CodeAt image base (beginCode l c)) (pc : s.pc = base) :
    ∃ t, Steps image s 8 8 t ∧
      WalkAtBase tab (next base (beginCode l c)) l lf c 0 ((row91 l).top c) (x c) t ∧
      RegsPreserved walkRegs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  have addr (a : Nat) : (location .x21 a).eval s = BitVec.ofNat 64 (src+a) := by
    change s.getReg .x21 + _ = _
    rw [h.x21]; exact bv_ofNat_add _ _
  obtain ⟨sym,ind⟩ := begin_checked l c hc
  have st := symRun_reloc sym ind link s pc (by
    simp only [Result.obligs,beginResult,Oblig.all,Oblig.holds,addr]
    have := space.src8
    have := space.srcHi
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  let r := beginResult l c
  let t := r.st.toState s (r.pc.eval s + (base-0x1000#64))
  have reg : RegsPreserved walkRegs s t := by
    unfold t r beginResult
    split <;> exact SymState.regsPreserved rfl s _
  refine ⟨_,st,⟨?_,?_,(reg _ (by decide)).trans h.x5,(reg _ (by decide)).trans h.x11,
    (reg _ (by decide)).trans h.x12,?_,?_,(reg _ (by decide)).trans h.x25,
    (reg _ (by decide)).trans h.x27,?_⟩,reg,fun _ => rfl⟩
  · rw [loopPC,if_neg nz]; exact bv_reloc_eq base _ _ rfl
  · have inp := h.inputs c hc
    rw [NodeAt,bv_ofNat_add,bv_ofNat_add,Nat.add_assoc,Nat.add_assoc] at inp
    unfold NodeRegs
    simp only [SymState.toState_getReg,beginResult,RegFile.get,RegFile.set]
    split <;> simp only [E.eval,Addr.toE_eval,addr] <;> exact inp
  · have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr
    simp only [SymState.toState_getReg,beginResult,RegFile.get,RegFile.set]
    split <;> simp only [E.eval,BinOp.eval,h.x24] <;> exact hdr
  · simp only [SymState.toState_getReg,beginResult,RegFile.get,RegFile.set]
    split <;> rfl
  · split
    next plain =>
      simp only [SymState.toState_getReg,beginResult,plainAt,decide_eq_true plain,
        if_true,RegFile.get,RegFile.set,E.eval,h.x26]
    next abs =>
      simp only [SymState.toState_getReg,beginResult,plainAt,decide_eq_false abs,
        Bool.false_eq_true,if_false,RegFile.get,RegFile.set,addC_eval,E.eval,h.x23,pointerBase,bv_ofNat_add]


abbrev saveRegs := walkRegs

structure PairWrite (u t : MachineState) (i h : Nat) (x : Node) : Prop where
  mem : ∀ a : Word, a.toNat ≠ pairA i → a.toNat ≠ pairA i+40+16*h → a.toNat ≠ pairA i+48+16*h →
    t.getMem a = u.getMem a
  low : lowAt t (pairA i+40+16*h) x
  bits : t.getMem (BitVec.ofNat 64 (pairA i)) =
    if h = 0 then BitVec.ofNat 64 (nodeHiBit x) <<< 41
    else (BitVec.ofNat 64 (nodeHiBit x) <<< 42) ||| u.getMem (BitVec.ofNat 64 (pairA i))
private theorem pair_write {u : MachineState} {x : Node} {i h : Nat} (hi : i < 10) (hh : h ≤ 1)
    (pc : Word) (x22 : u.getReg .x22 = 0x3600#64) (nd : NodeRegs u .x28 .x29 .x30 x) :
    let r := pairResult i h pc
    r.obligs u ∧ r.steps ≤ 6 ∧ r.cycles = r.steps ∧ RegsPreserved saveRegs u (r.toState u) ∧
      PairWrite u (r.toState u) i h x := by
  have addr (a : Nat) : (location .x22 a).eval u = BitVec.ofNat 64 (0x3600+a) := by
    change u.getReg .x22 + _ = _
    rw [x22]; exact bv_ofNat_add _ _
  have x0 := addr (72*i)
  have x1 := addr (72*i+40+16*h)
  have x2 := addr (72*i+48+16*h)
  rw [← Nat.add_assoc,← Nat.add_assoc] at x1 x2
  refine ⟨?_,by change 4+2*h ≤ 6; omega,rfl,?_,?_,?_,?_⟩
  · simp only [Result.obligs,pairResult,Oblig.all,Oblig.holds,addr]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega)
  · interval_cases h <;> exact SymState.regsPreserved rfl u _
  · intro a ha hb hd
    apply memEval_eq_of_ne
    simp only [pairResult,List.forall_mem_cons,x0,x1,x2,List.not_mem_nil,false_implies,implies_true,and_true]
    unfold pairA at *
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [lowAt,show pairA i+40+16*h+8=pairA i+48+16*h by omega]
    simp only [Result.toState,SymState.toState_getMem,pairResult,memEval,x0,x1,x2,E.eval,nodeLo0,
      nd.1,nd.2.1,pairA,if_true]
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl⟩
  · simp only [Result.toState,SymState.toState_getMem,pairResult,memEval,x0,pairA,if_true]
    interval_cases h <;> simp only [Nat.zero_ne_one,Nat.one_ne_zero,↓reduceIte,E.eval,BinOp.eval,
      Addr.toE_eval,x0,nd.2.2] <;> rfl


structure RootWrite (dst : Nat) (u t : MachineState) (i : Nat) (x : Node) : Prop where
  mem : ∀ a : Word, a.toNat < dst+24*i ∨ dst+24*i+24 ≤ a.toNat → t.getMem a = u.getMem a
  node : NodeAt t (BitVec.ofNat 64 (dst+24*i)) x

def Saved (dst : Nat) (r : S54F.Row) (c : Nat) (u t : MachineState) (x : Node) : Prop :=
  if c < r.plain+6 then PairWrite u t (pairIndex r c) (memberIndex r c) x
  else RootWrite dst u t (c-(r.plain+6)) x

private theorem root_write {src dst i : Nat} {u : MachineState} {x : Node}
    (space : Space src dst) (hi : i < 3) (pc : Word)
    (x9 : u.getReg .x9 = BitVec.ofNat 64 dst) (nd : NodeRegs u .x28 .x29 .x30 x) :
    (rootResult i).obligs u ∧ RootWrite dst u ((rootResult i).st.toState u pc) i x := by
  have addr (a : Nat) : (location .x9 a).eval u = BitVec.ofNat 64 (dst+a) := by
    change u.getReg .x9 + _ = _
    rw [x9]; exact bv_ofNat_add _ _
  have := space.dst8
  have := space.dstHi
  refine ⟨?_,?_,?_⟩
  · simp only [Result.obligs,rootResult,Oblig.all,Oblig.holds,addr]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega)
  · intro a ha
    apply memEval_eq_of_ne
    simp only [rootResult,List.forall_mem_cons,addr,List.not_mem_nil,false_implies,implies_true,and_true]
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [NodeAt,bv_ofNat_add,bv_ofNat_add,Nat.add_assoc,Nat.add_assoc]
    simp only [SymState.toState_getMem,rootResult,memEval,addr,E.eval,nd.1,nd.2.1,nd.2.2,if_true]
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl,trivial⟩

theorem end_run {src dst c : Nat} {r : S54F.Row} {u : MachineState} {x : Node}
    (space : Space src dst) (hc : c < r.size)
    (link : CodeAt image base (endCode r c)) (pc : u.pc = base)
    (x9 : u.getReg .x9 = BitVec.ofNat 64 dst) (x22 : u.getReg .x22 = 0x3600#64)
    (nd : NodeRegs u .x28 .x29 .x30 x) :
    let k := (endCode r c).length
    ∃ t, Steps image u k k t ∧ t.pc = next base (endCode r c) ∧
      RegsPreserved walkRegs u t ∧ Saved dst r c u t x := by
  have := r.shape.1
  unfold S54F.Row.size at hc
  dsimp only [endCode] at link ⊢
  by_cases early : c < r.plain+6
  · rw [if_pos early] at link ⊢
    let i := pairIndex r c
    let h := memberIndex r c
    have hi : i < 10 := by unfold i pairIndex; split <;> omega
    have hh : h ≤ 1 := by unfold h memberIndex; split <;> omega
    obtain ⟨sym,ind⟩ := pair_checked i h hi hh
    let target := pairPC h + (base-0x1000#64)
    obtain ⟨ob,_,_,reg,p⟩ := pair_write hi hh target x22 nd
    have run := symRun_reloc sym ind link u pc ob
    have len : (pairCode i h).length = 4+2*h := by interval_cases h <;> rfl
    refine ⟨_,?_,?_,reg,?_⟩
    · rw [len]; exact run
    · change target = base + BitVec.ofNat 64 (4*(pairCode i h).length)
      rw [len]; exact bv_reloc_eq _ _ _ rfl
    · rw [Saved,if_pos early]; exact p
  · rw [if_neg early] at link ⊢
    let i := c-(r.plain+6)
    have hi : i < 3 := by unfold i; omega
    obtain ⟨sym,ind⟩ := root_checked i hi
    obtain ⟨ob,p⟩ := root_write space hi (0x100c#64+(base-0x1000#64)) x9 nd
    have run := symRun_reloc sym ind link u pc ob
    exact ⟨_,run,bv_reloc_eq base _ _ rfl,SymState.regsPreserved rfl u _,
      by rw [Saved,if_neg early]; exact p⟩

variable {src dst : Nat} {r : S54F.Row} {u t : MachineState} {c tree i : Nat}
    {w : Nat → Node} {v : S54F.Table}

theorem Saved.frame {x : Node} (space : Space src dst) (h : Saved dst r c u t x) (hc : c < r.size) :
    MemEqOutside (genRange dst) u t ∧ t.getMem 0x1008#64 = u.getMem 0x1008#64 ∧
    ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x1020+8*i)) = u.getMem (BitVec.ofNat 64 (0x1020+8*i)) := by
  have := space.dstLo
  have := r.shape.1
  unfold S54F.Row.size at hc
  unfold Saved at h
  split at h
  · have mem := h.mem
    have ix : pairIndex r c < 10 := by unfold pairIndex; split <;> omega
    have hh : memberIndex r c ≤ 1 := by unfold memberIndex; split <;> omega
    simp only [pairA] at mem
    refine ⟨fun a ha => ?_,?_,fun j hj => ?_⟩
    · have := ha (0x3600,0x38d0) (by simp [genRange])
      apply mem <;> omega
    · apply mem <;> simp only [BitVec.reduceToNat] <;> omega
    · apply mem <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · refine ⟨fun a ha => ?_,?_,fun j hj => ?_⟩
    · have := ha (dst,dst+72) (by simp [genRange])
      apply h.mem; omega
    · apply h.mem; simp only [BitVec.reduceToNat]; omega
    · apply h.mem; rw [bv_ofNat_toNat_of_lt (by omega)]; omega

theorem pair_slots (r : S54F.Row) {c i : Nat} (hi : i < r.m+3) :
    (r.left i = c ↔ c < r.plain+6 ∧ pairIndex r c = i ∧ memberIndex r c = 0) ∧
    (¬r.pad i → (r.left i+1 = c ↔ c < r.plain+6 ∧ pairIndex r c = i ∧ memberIndex r c = 1)) ∧
    (c < r.plain+6 → pairIndex r c = i → memberIndex r c = 1 → ¬r.pad i) := by
  have := r.shape.1
  unfold S54F.Row.left S54F.Row.pad pairIndex memberIndex
  split_ifs <;> omega

theorem pair_preserve (space : Space src dst) {x : Node} (hc : c < r.size) (hi : i < r.m+3) (save : Saved dst r c u t x)
    (other : c < r.plain+6 → pairIndex r c ≠ i) :
    ∀ d ≤ 64, t.getMem (BitVec.ofNat 64 (pairA i+d)) = u.getMem (BitVec.ofNat 64 (pairA i+d)) := by
  have := r.shape.1
  intro d hd
  unfold Saved at save
  split at save
  next h =>
    have := other h
    have : memberIndex r c ≤ 1 := by unfold memberIndex; split <;> omega
    apply save.mem <;> unfold pairA <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  next h =>
    apply save.mem; unfold pairA; rw [bv_ofNat_toNat_of_lt (by omega)]
    all_goals
      have := space.dstLo
      have bound : c - (r.plain+6) < 3 := by unfold S54F.Row.size at hc; omega
      omega

set_option maxHeartbeats 480000 in
theorem pair_update (space : Space src dst) (hc : c < r.size) (hi : i < r.m+3) (old : PairAt r tree c v i u)
    (save : Saved dst r c u t (w (r.top c))) : PairAt r tree (c+1) (Function.update v c w) i t := by
  obtain ⟨le,re,pad⟩ := pair_slots (c := c) r hi
  have shape := r.shape.1
  by_cases same : c < r.plain+6 ∧ pairIndex r c = i
  · have wr := save
    rw [Saved,if_pos same.1,same.2] at wr
    have hh : memberIndex r c ≤ 1 := by unfold memberIndex; split <;> omega
    by_cases h : memberIndex r c = 0
    · have eq := le.mpr ⟨same.1,same.2,h⟩
      rw [h] at wr
      have fst : (r.pair (Function.update v c w) i).1 = w (r.top c) := by
        simp [S54F.Row.pair,S54F.Row.endAt,eq]
      refine ⟨?_,fun _ => ?_,?_,fun _ => ?_⟩
      · rw [wr.mem,old.treeWord] <;> unfold pairA <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
      · rw [fst]; exact wr.low
      · intro second
        have hp : r.pad i := second.resolve_right (by omega)
        have before := old.snd (Or.inl hp)
        simp only [S54F.Row.pair,if_pos hp,lowAt] at before ⊢
        rw [wr.mem,wr.mem (BitVec.ofNat 64 (pairA i+56+8))]
        · exact before
        all_goals unfold pairA; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · rw [wr.bits,if_pos rfl,fst,if_neg (by omega),upperPair]
        rw [show (BitVec.ofNat 64 (nodeHiBit 0) <<< 42) = 0#64 by decide,BitVec.or_zero]
    · have one : memberIndex r c = 1 := by omega
      have hp := pad same.1 same.2 one
      have eq := (re hp).mpr ⟨same.1,same.2,one⟩
      rw [one] at wr
      have fst : (r.pair (Function.update v c w) i).1 = (r.pair v i).1 := by
        simp [S54F.Row.pair,S54F.Row.endAt,Function.update_of_ne (show r.left i ≠ c by omega)]
      have snd : (r.pair (Function.update v c w) i).2 = w (r.top c) := by
        simp [S54F.Row.pair,S54F.Row.endAt,if_neg hp,eq]
      refine ⟨?_,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
      · rw [wr.mem,old.treeWord] <;> unfold pairA <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
      · rw [fst,lowAt,wr.mem,wr.mem (BitVec.ofNat 64 (pairA i+40+8))]
        · exact old.fst (by omega)
        all_goals unfold pairA; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · rw [snd]; exact wr.low
      · rw [wr.bits,if_neg (by decide),old.bits (by omega),if_neg (by omega),fst,
          if_pos (by omega),snd,upperPair,upperPair,
          show (BitVec.ofNat 64 (nodeHiBit 0) <<< 42) = 0#64 by decide,BitVec.or_zero,BitVec.or_comm]
  · have other : c < r.plain+6 → pairIndex r c ≠ i := fun h e => same ⟨h,e⟩
    have keep := pair_preserve space hc hi save other
    have ne : r.left i ≠ c := fun eq => same ⟨(le.mp eq).1,(le.mp eq).2.1⟩
    have ne2 : ¬r.pad i → r.left i+1 ≠ c := by
      intro hp eq
      obtain ⟨a,b,_⟩ := (re hp).mp eq
      exact same ⟨a,b⟩
    have pair : r.pair (Function.update v c w) i = r.pair v i := by
      unfold S54F.Row.pair S54F.Row.endAt
      rw [Function.update_of_ne ne]
      split
      · rfl
      next h => rw [Function.update_of_ne (ne2 h)]
    refine ⟨(keep 16 (by decide)).trans old.treeWord,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [pair,lowAt,show pairA i+40+8=pairA i+48 by omega,keep 40 (by decide),keep 48 (by decide)]
      exact old.fst (by omega)
    · rw [pair,lowAt,show pairA i+56+8=pairA i+64 by omega,keep 56 (by decide),keep 64 (by decide)]
      exact old.snd (by by_cases hp : r.pad i; exact Or.inl hp; have h2 := h.resolve_left hp; have := ne2 hp; exact Or.inr (by omega))
    · rw [pair,show pairA i=pairA i+0 by rfl,keep 0 (by decide),Nat.add_zero,old.bits (by omega)]
      by_cases hp : r.pad i
      · simp [S54F.Row.pair,hp]
      · have := ne2 hp
        by_cases before : r.left i+1 < c
        · rw [if_pos before, if_pos (by omega)]
        · rw [if_neg before, if_neg (by omega)]

variable {lf : Nat} {s : MachineState} {x : S54F.Sends} {l : Fin 4}

theorem node_keep {a : Nat} {y : Node} (hi : a+24 ≤ 0x100000)
    (h : NodeAt s (BitVec.ofNat 64 a) y)
    (fr : ∀ b : Word, a ≤ b.toNat → b.toNat < a+24 → t.getMem b = s.getMem b) :
    NodeAt t (BitVec.ofNat 64 a) y := by
  rw [NodeAt,bv_ofNat_add,bv_ofNat_add] at h ⊢
  rw [fr,fr (BitVec.ofNat 64 (a+8)),fr (BitVec.ofNat 64 (a+16))]
  · exact h
  all_goals rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega

theorem GenAtBase.restart (h : GenAtBase tab l tree lf src dst x c v s) :
    BuffersBase tab l tree 0 (fun _ _ => 0) s := by
  refine BuffersBase.init h.bufs.ro h.bufs.treeWord h.zeros
    (fun i hi => (h.bufs.pairs i hi).treeWord) ?_
  intro i hi hp
  have low := (h.bufs.pairs i hi).snd (.inl hp)
  rw [S54F.Row.pair,if_pos hp] at low
  exact low

theorem GenAtBase.advance (valid : Site tab l) (space : Space src dst) (hc : c < (row91 l).size)
    (h : GenAtBase tab l tree lf src dst x c v s)
    (fr : WalkFrame l c s u) (reg : RegsPreserved walkRegs u t)
    (save : Saved dst (row91 l) c u t (w ((row91 l).top c))) :
    GenAtBase tab l tree lf src dst x (c+1) (Function.update v c w) t := by
  have bu := h.bufs.keep valid fr
  obtain ⟨mem,tw,zero⟩ := Saved.frame space save hc
  have rs : RegsPreserved walkRegs s t := fr.1.trans reg (fun _ z => z) (fun _ z => z)
  have := space.srcLo
  have := space.srcHi
  have := space.dstLo
  have := space.dstHi
  have := (row91 l).shape.1
  have bound : c < (row91 l).plain+9 := hc
  refine ⟨?_,⟨?_,tw.trans bu.treeWord,?_,fun i hi =>
    pair_update space hc hi (bu.pairs i hi) save⟩,
    fun i hi => (zero i hi).trans ((fr.padding i hi).trans (h.zeros i hi)),?_,
    (rs _ (by decide)).trans h.x5,(rs _ (by decide)).trans h.x9,
    (rs _ (by decide)).trans h.x11,(rs _ (by decide)).trans h.x12,
    (rs _ (by decide)).trans h.x21,(rs _ (by decide)).trans h.x22,
    (rs _ (by decide)).trans h.x23,(rs _ (by decide)).trans h.x24,
    (rs _ (by decide)).trans h.x25,(rs _ (by decide)).trans h.x26,
    (rs _ (by decide)).trans h.x27⟩
  · intro j hj
    have jlt : j < (row91 l).plain+9 := hj
    apply node_keep (by omega) (h.inputs j hj)
    intro a ha hb
    exact (mem a (by simp [genRange,chRng]; omega)).trans (fr.mem a (by simp [chRng]; omega))
  · exact table_keep_high_base valid bu.ro fun a ha => mem a (by simp [genRange,chRng]; omega)
  · intro hp i hi
    exact (zero i hi).trans (bu.zeros (by omega) i hi)
  · intro i hi
    have late : ¬ c < (row91 l).plain+6 := by omega
    rw [Saved,if_neg late] at save
    unfold S54F.Row.endAt
    by_cases eq : (row91 l).plain+6+i = c
    · rw [eq,Function.update_self,show i = c-((row91 l).plain+6) by omega]
      exact save.node
    rw [Function.update_of_ne eq]
    apply node_keep (by omega) (h.outs i (by omega))
    intro a ha hb
    exact (save.mem a (by omega)).trans (fr.mem a (by simp [chRng]; omega))

def charge (l : Fin 4) (c : Nat) : ExecCost :=
  let n := (row91 l).top c
  let p := plainAt l c
  let m := (endCode (row91 l) c).length
  ⟨8 + stepsPer p*n + m,8 + cyclesPer p*n + m,n,n⟩

def total (l : Fin 4) : Nat → ExecCost
  | 0 => ⟨0,0,0,0⟩
  | c+1 => (total l c).add (charge l c)

theorem piece_run_base (valid : Site tab l) (space : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (link : CodeAt image base (piece l c)) (pc : s.pc = base)
    (h : GenAtBase tab l tree lf src dst x c v s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (charge l c).steps fun t w k =>
      t.pc = next base (piece l c) ∧ GenAtBase tab l tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved walkRegs s t ∧ MemEqOutside (genRange dst) s t ∧ k = charge l c := by
  obtain ⟨start,link'⟩ := split_code link
  obtain ⟨loop,finish⟩ := split_code link'
  obtain ⟨u,st,wu,ru,mu⟩ := begin_run space hlo hc h start pc
  have fr : WalkFrame l c s u := ⟨ru,fun a _ => mu a⟩
  have walk := run_chain_base l c valid loop (tree := tree) hlo hc ((row91 l).top c) 0 (Nat.zero_add _)
    (h.bufs.keep valid fr) wu
  rw [S54F.Row.start,Nat.sub_self]
  refine (SimRun.steps_then st walk).then_steps_var (M := (endCode (row91 l) c).length) ?_
  rintro z w _ ⟨_,⟨pz,node,fz,rfl⟩,_,rfl⟩ _
  have f := fr.trans fz
  have pz' : z.pc = next (next base (beginCode l c)) (loopCode (plainAt l c)) := by
    rw [pz]; cases plainAt l c <;> rfl
  obtain ⟨t,run,pt,rg,out⟩ := end_run space hc finish pz'
    ((f.1 _ (by decide)).trans h.x9) ((f.1 _ (by decide)).trans h.x22) node
  refine ⟨_,_,_,le_rfl,run,?_,h.advance valid space hc f rg out,
    f.1.trans rg (fun _ z => z) (fun _ z => z),?_,?_⟩
  · rw [piece,next_append,next_append]; exact pt
  · exact (f.mem.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp [charge,ExecCost.add]

theorem prefix_run_base (valid : Site tab l) (space : Space src dst) (hlo : lf < 1024)
    (pc : s.pc = base) (h : GenAtBase tab l tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 l).size) (link : CodeAt image base (codePrefix l c)) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (total l c).steps
      fun t v k => t.pc = next base (codePrefix l c) ∧ GenAtBase tab l tree lf src dst x c v t ∧
        RegsPreserved walkRegs s t ∧ MemEqOutside (genRange dst) s t ∧ k = total l c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,total]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simpa [next,codePrefix],h,RegsPreserved.refl _ _,MemEqOutside.refl _ _,rfl⟩
  | succ c ih =>
    rw [codePrefix] at link
    obtain ⟨pre,last⟩ := split_code link
    rw [S54F.Row.runM,codePrefix,next_append,total]
    refine ((ih (by omega) pre).bind (fun t v _ ht _ =>
      simMapBind (piece_run_base valid space hlo hc last ht.1 ht.2.1) (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,r1,m1,rfl⟩,_,⟨w,⟨p,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨p,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

/-- Entire generation body, from the first start load through the last
root store. Only the two scratch regions and the 72-byte output may change. -/
theorem leaf_run_base (valid : Site tab l) {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (h : GenAtBase tab l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (PairedVerify.NewRow.htLeafM l tree lf co false) (total l (row91 l).size).steps fun t y k =>
      t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab l tree 0 (fun _ _ => 0) t ∧ RegsPreserved walkRegs s t ∧
      MemEqOutside (genRange dst) s t ∧ k = total l (row91 l).size := by
  rw [generate_eq]
  refine (simMapBind (prefix_run_base valid space hlo pc h _ le_rfl link) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨p,g,r,m,e⟩,rfl⟩ _
  refine ⟨p,rfl,rfl,?_,g.restart,r,m,e⟩
  intro i hi
  have endAt := g.outs i (by unfold S54F.Row.size; omega)
  interval_cases i <;> exact endAt


/-! The shared locations are still the default for signer and verifier. -/

theorem fold_entry {s : MachineState} (l : Fin 4)
    (data : DataAt (paddedFoldTable (row91 l)) (tabBase l) s) {i d : Nat}
    (hi : i < 9) (hd : d < htW l) :
    let a := tabBase l + tabOffset l i d
    let r := row91 l
    (s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64 = BitVec.ofNat 64 (payload r i d) ∧
    (s.getHalfword (BitVec.ofNat 64 (a+2))).zeroExtend 64 =
      BitVec.ofNat 64 (foldPrefixMask r (r.plain+i) d) :=
  fold_entry_base l (tabBounds l) data hi hd

theorem lookup_source (l : Fin 4) {c st n : Nat} {s : MachineState}
    (ro : DataAt (paddedFoldTable (row91 l)) (tabBase l) s) (hc : c < (row91 l).size) (lo : (row91 l).plain ≤ c)
    (height : st + (n+1) = (row91 l).top c) :
    accessValid (pointer l c (n+1)) 2 = true ∧
    (s.getHalfword (pointer l c (n+1))).zeroExtend 64 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
    pointer l c (n+1) + 18446744073709551612#64 = pointer l c n :=
  lookup_source_base l (tabBounds l) ro hc lo height

theorem Buffers.init {l : Fin 4} {tree : Nat} {s : MachineState}
    (ro : DataAt (paddedFoldTable (row91 l)) (tabBase l) s)
    (tw : s.getMem 0x1008#64 = BitVec.ofNat 64 tree)
    (zeros : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020+8*i)) = 0#64)
    (trees : ∀ i < (row91 l).m+3, s.getMem (BitVec.ofNat 64 (pairA i+16)) = BitVec.ofNat 64 tree)
    (pad : ∀ i < (row91 l).m+3, (row91 l).pad i → lowAt s (pairA i+56) 0) :
    Buffers l tree 0 (fun _ _ => 0) s :=
  BuffersBase.init ro tw zeros trees pad

theorem Buffers.keep {l : Fin 4} {tree c : Nat} {v : S54F.Table} {s t : MachineState}
    (b : Buffers l tree c v s) (h : WalkFrame l c s t) : Buffers l tree c v t :=
  BuffersBase.keep (tabBounds l) b h

theorem walk_step (l : Fin 4) {c st n tree lf : Nat} {s : MachineState} {v : S54F.Table} {x : Node}
    (code : LoopAt image base (plainAt l c)) (hlo : lf < 1024) (hc : c < (row91 l).size) (height : st + (n+1) = (row91 l).top c)
    (b : Buffers l tree c v s) (h : WalkAt base l lf c st (n+1) x s) :
    SimRun image s (hQuery ((row91 l).query (address tree lf) v c st x)) (stepsPer (plainAt l c))
      (fun t ans k => WalkAt base l lf c (st+1) n (chainNodeOf ans) t ∧ WalkFrame l c s t ∧
        k = ⟨stepsPer (plainAt l c),cyclesPer (plainAt l c),1,1⟩) :=
  walk_step_base l (tabBounds l) code hlo hc height b h

theorem run_chain (l : Fin 4) (c : Nat)
    (link : CodeAt image base (loopCode (plainAt l c))) : RunChain image base l c :=
  run_chain_base l c (tabBounds l) link

theorem GenAt.restart (h : GenAt l tree lf src dst x c v s) :
    Buffers l tree 0 (fun _ _ => 0) s :=
  GenAtBase.restart h

theorem GenAt.advance (space : Space src dst) (hc : c < (row91 l).size)
    (h : GenAt l tree lf src dst x c v s)
    (fr : WalkFrame l c s u) (reg : RegsPreserved walkRegs u t)
    (save : Saved dst (row91 l) c u t (w ((row91 l).top c))) :
    GenAt l tree lf src dst x (c+1) (Function.update v c w) t :=
  GenAtBase.advance (tabBounds l) space hc h fr reg save

theorem piece_run (space : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (link : CodeAt image base (piece l c)) (pc : s.pc = base)
    (h : GenAt l tree lf src dst x c v s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (charge l c).steps fun t w k =>
      t.pc = next base (piece l c) ∧ GenAt l tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved walkRegs s t ∧ MemEqOutside (genRange dst) s t ∧ k = charge l c :=
  piece_run_base (tabBounds l) space hlo hc link pc h

theorem prefix_run (space : Space src dst) (hlo : lf < 1024)
    (pc : s.pc = base) (h : GenAt l tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 l).size) (link : CodeAt image base (codePrefix l c)) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (total l c).steps
      fun t v k => t.pc = next base (codePrefix l c) ∧ GenAt l tree lf src dst x c v t ∧
        RegsPreserved walkRegs s t ∧ MemEqOutside (genRange dst) s t ∧ k = total l c :=
  prefix_run_base (tabBounds l) space hlo pc h c hc link

theorem leaf_run {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (h : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (PairedVerify.NewRow.htLeafM l tree lf co false) (total l (row91 l).size).steps fun t y k =>
      t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      Buffers l tree 0 (fun _ _ => 0) t ∧ RegsPreserved walkRegs s t ∧
      MemEqOutside (genRange dst) s t ∧ k = total l (row91 l).size :=
  leaf_run_base (tabBounds l) space hlo link pc h

theorem table_keep_high {l : Fin 4} {s t : MachineState}
    (ro : DataAt (paddedFoldTable (row91 l)) (tabBase l) s)
    (fr : ∀ a : Word, 0x100000 ≤ a.toNat → t.getMem a = s.getMem a) :
    DataAt (paddedFoldTable (row91 l)) (tabBase l) t :=
  table_keep_high_base (tabBounds l) ro fr

set_option maxHeartbeats 600000 in
/-- The keygen image only carries the odd table. -/
theorem leaf_run_keygen {image : Image} {base : Word} {s : MachineState}
    {tree lf src dst : Nat} {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (link : CodeAt image base (leafCode 3)) (pc : s.pc = base)
    (h : GenAtBase 0xfff9f0 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (PairedVerify.NewRow.htLeafM 3 tree lf co false) (total 3 (row91 3).size).steps fun t y k =>
      t.pc = next base (leafCode 3) ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase 0xfff9f0 3 tree 0 (fun _ _ => 0) t ∧ RegsPreserved walkRegs s t ∧
      MemEqOutside (genRange dst) s t ∧ k = total 3 (row91 3).size :=
  leaf_run_base (tab := 0xfff9f0) (l := 3) (co := co) (by unfold Site; decide) space hlo link pc h


/-! ### Signer writes, including the partial final bitmap word -/

namespace Trace
variable {j st n : Nat}
open SFit (activeBase activeCount bitmap cacheEnd points)

def wideCode := [0x01cfb023#32,0x01dfb423#32,0x01efb823#32,0x018f8f93#32]
def packCode := [0x01cfb023#32,0x01dfb423#32,0x004fd313#32,0x006f1333#32,
  0x0067e7b3#32,0x010f8f93#32,0x3ffff313#32,0x00031863#32]
def emitCode := [0x00f73023#32,0x00870713#32,0x00000793#32]
def flushCode := [0x00f73023#32]
def isTop (l : Fin 4) := decide (l.val = 3)
def putCode (l : Fin 4) := if isTop l then packCode ++ emitCode else wideCode
def slab (l : Fin 4) : Nat × Nat :=
  if isTop l then (0x100000,cacheEnd) else (activeBase l,activeBase (l.val+1))
def limit (l : Fin 4) := if isTop l then points else activeCount l
def wide (l : Fin 4) (i : Nat) := activeBase l + 24*i
def dataAddr (i : Nat) := 0x100000 + 16*i
def bitAddr (i : Nat) := bitmap + 8*(i/64)
def W (a : Nat) := BitVec.ofNat 64 a
def acc (s : MachineState) (i j : Nat) :=
  if j/64 = i/64 then s.getReg .x15 else s.getMem (W (bitAddr j))

/-- The incomplete word is in x15. All earlier words have been committed.
Unwritten bits are zero, even when reusing nonzero cache memory. -/
def Cursor (l : Fin 4) (i : Nat) (s : MachineState) : Prop :=
  if isTop l then s.getReg .x31 = W (dataAddr i) ∧ s.getReg .x14 = W (bitAddr i) ∧
    ∀ b : Nat, i%64 ≤ b → (s.getReg .x15).getLsbD b = false
  else s.getReg .x31 = W (wide l i)

def Point (l : Fin 4) (i j : Nat) (s : MachineState) (z : Node) : Prop :=
  if isTop l then lowAt s (dataAddr j) z ∧ (acc s i j).getLsbD (j%64) = z.getLsbD 128
  else NodeAt s (W (wide l j)) z

def putCost (l : Fin 4) (i : Nat) :=
  if isTop l then 8*i + 3*(i/64) else 4*i

abbrev changes : List Reg := [.x6,.x14,.x15,.x31]

shrincs_block wideStep := symRun {} wideCode 0x1000#64 4
shrincs_block packStep := symRun {} packCode 0x1000#64 8
shrincs_block emitStep := symRun {} emitCode 0x1000#64 3
shrincs_block flushStep := symRun {} flushCode 0x1000#64 1

variable {z : Node}

theorem room (l : Fin 4) :
    0x28000 ≤ (slab l).1 ∧ (slab l).2 ≤ 0x700000 ∧
    ((slab l).2 ≤ 0x3c000 ∨ 0x100000 ≤ (slab l).1) := by
  fin_cases l <;> decide

structure Put (l : Fin 4) (i : Nat) (z : Node) (s t : MachineState) : Prop where
  regs : RegsPreserved changes s t
  mem : MemEqOutside [slab l] s t
  cursor : Cursor l (i+1) t
  point : Point l (i+1) i t z
  keep : ∀ j < i, ∀ y, Point l i j s y → Point l (i+1) j t y

theorem wide_run (hl : isTop l = false) (hi : i < limit l)
    (link : CodeAt image base wideCode) (pc : s.pc = base)
    (reg : NodeRegs s .x28 .x29 .x30 z) (cur : Cursor l i s) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = next base wideCode ∧ Put l i z s t := by
  have bound : l.val < 3 := by simp [isTop] at hl; omega
  obtain ⟨eq,al,ub⟩ := SFit.active_room l bound
  simp only [limit,Cursor,hl,Bool.false_eq_true,if_false,W] at cur hi
  have h8 : wide l i % 8 = 0 := by unfold wide; omega
  have lim : wide l i + 24 ≤ activeBase (l.val+1) := by unfold wide; omega
  have a8 : BitVec.ofNat 64 (wide l i) + 8#64 = W (wide l i+8) := bv_ofNat_add _ _
  have a16 : BitVec.ofNat 64 (wide l i) + 16#64 = W (wide l i+16) := bv_ofNat_add _ _
  have run := symRun_reloc wideStep rfl link s pc (by
    simp only [Result.obligs,wideStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,cur,a8,a16,BitVec.add_zero,W]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  let t := wideStep.res.st.toState s (wideStep.res.pc.eval s + (base-0x1000#64))
  have mem (a : Word) (ha : a.toNat < wide l i ∨ wide l i+24 ≤ a.toNat) :
      t.getMem a = s.getMem a := by
    simp only [t,SymState.toState_getMem,wideStep.res,memEval,Addr.eval,E.eval,cur,a8,a16,BitVec.add_zero,W]
    split_ifs with h h h <;> first | rfl | subst a; simp only [BitVec.toNat_ofNat] at ha; omega
  refine ⟨_,run,bv_reloc_eq base _ _ rfl,SymState.regsPreserved rfl s _,?_,?_,?_,?_⟩
  · intro a ha
    apply mem
    have := ha _ (List.mem_singleton_self _)
    simp [slab,hl] at this
    unfold wide; omega
  · simp only [Cursor,hl,Bool.false_eq_true,if_false,SymState.toState_getReg,wideStep.res,
      RegFile.get,E.eval,BinOp.eval,cur,W,bv_ofNat_add]
    unfold wide; congr 1
  · simp only [Point,hl,Bool.false_eq_true,if_false,NodeAt,W,a8,a16,SymState.toState_getMem,
      wideStep.res,memEval,Addr.eval,E.eval,cur,BitVec.add_zero,reg.1,reg.2.1,reg.2.2,if_true]
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl,trivial⟩
  · intro j hj y old
    simp only [Point,hl,Bool.false_eq_true,if_false,W] at old ⊢
    apply node_keep (by unfold wide; omega) old
    intro a ha hb
    exact mem a (by unfold wide at *; omega)

def insertBit (a : Word) (i : Nat) (z : Node) := a ||| (W (nodeHiBit z) <<< (i%64))

theorem insert_bit (a : Word) (i b : Nat) (z : Node) :
    (insertBit a i z).getLsbD b = (a.getLsbD b || (decide (b = i%64) && z.getLsbD 128)) := by
  simp only [insertBit,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft]
  by_cases e : b = i%64
  · subst b
    have := Nat.mod_lt i (by decide : 0 < 64)
    unfold nodeHiBit; cases h : z.getLsbD 128 <;> simp [nodeHiBit,h,this,W]
  have h : (W (nodeHiBit z)).getLsbD (b-i%64) = false ∨ b < i%64 := by
    by_cases lt : b < i%64
    · exact .inr lt
    left
    have n : b-i%64 ≠ 0 := by omega
    unfold nodeHiBit; cases h : z.getLsbD 128 <;> simp [nodeHiBit,h,W,n]
  rcases h with h|h <;> simp [h,e]

theorem boundary (h : i < points) :
    (W (dataAddr i) + 16#64) &&& 1023#64 = 0#64 ↔ (i+1)%64 = 0 := by
  have ub : dataAddr i + 16 ≤ 0x6f2780 := (SFit.cache_room i h).1
  have : bitmap = 0x6f2780 := rfl
  rw [W,bv_ofNat_add,← BitVec.toNat_inj,BitVec.toNat_and,bv_ofNat_toNat_of_lt (by omega)]
  change (dataAddr i + 16) &&& (2^10-1) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold dataAddr; omega

theorem pack_run (hi : i < points) (link : CodeAt image base packCode) (pc : s.pc = base)
    (reg : NodeRegs s .x28 .x29 .x30 z) (cur : s.getReg .x31 = W (dataAddr i)) :
    ∃ t, Steps image s 8 8 t ∧
      t.pc = (if (i+1)%64 = 0 then next base packCode else next base (packCode ++ emitCode)) ∧
      RegsPreserved [.x6,.x15,.x31] s t ∧
      t.getReg .x31 = W (dataAddr (i+1)) ∧
      t.getReg .x15 = insertBit (s.getReg .x15) i z ∧ lowAt t (dataAddr i) z ∧
      MemEqOutside [(dataAddr i,dataAddr i+16)] s t := by
  have ub : dataAddr i + 16 ≤ 0x6f2780 := (SFit.cache_room i hi).1
  have h8 : dataAddr i % 8 = 0 := by unfold dataAddr; omega
  have a8 : W (dataAddr i) + 8#64 = W (dataAddr i+8) := bv_ofNat_add _ _
  unfold W at a8
  have run := symRun_reloc packStep rfl link s pc (by
    simp only [Result.obligs,packStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,cur,a8,BitVec.add_zero,W]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,?_,SymState.regsPreserved rfl s _,?_,?_,?_,?_⟩
  · simp only [SymState.toState_pc,packStep.res,E.eval,BinOp.eval,CmpOp.eval,cur,bne_iff_ne,
      ne_eq,boundary hi]
    split_ifs <;> exact bv_reloc_eq base _ _ rfl
  · change s.getReg .x31 + 16#64 = _
    rw [cur,W,bv_ofNat_add]; rfl
  · have sh : (W (dataAddr i) >>> (4 : Nat)).toNat % 64 = i%64 := by
      rw [BitVec.toNat_ushiftRight,W,bv_ofNat_toNat_of_lt (by omega),Nat.shiftRight_eq_div_pow]
      unfold dataAddr; omega
    change s.getReg .x15 ||| (s.getReg .x30 <<< ((s.getReg .x31 >>> (4 : Nat)).toNat%64)) = _
    rw [cur,sh,reg.2.2]; rfl
  · simp only [lowAt,SymState.toState_getMem,packStep.res,memEval,Addr.eval,E.eval,cur,a8,
      BitVec.add_zero,reg.1,reg.2.1,W,if_true]
    rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,trivial⟩
  · intro a ha
    simp only [List.forall_mem_singleton] at ha
    simp only [SymState.toState_getMem,packStep.res,memEval,Addr.eval,E.eval,cur,a8,BitVec.add_zero,W]
    split_ifs with h h <;> first | rfl | subst a; simp only [BitVec.toNat_ofNat] at ha; omega

theorem emit_run (hi : i < points) (link : CodeAt image base emitCode) (pc : s.pc = base)
    (cur : s.getReg .x14 = W (bitAddr i)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = next base emitCode ∧
      RegsPreserved [.x14,.x15] s t ∧ t.getReg .x14 = W (bitAddr i+8) ∧ t.getReg .x15 = 0 ∧
      t.getMem (W (bitAddr i)) = s.getReg .x15 ∧
      ∀ a, a ≠ W (bitAddr i) → t.getMem a = s.getMem a := by
  have ub : bitAddr i + 8 ≤ 0x6fe5d0 := (SFit.cache_room i hi).2.1
  have h8 : bitAddr i % 8 = 0 := by unfold bitAddr; change (0x6f2780+_)%8 = 0; omega
  have run := symRun_reloc emitStep rfl link s pc (by
    simp only [Result.obligs,emitStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,cur,BitVec.add_zero,W,and_true]
    exact ofNat_valid h8 (by omega))
  refine ⟨_,run,bv_reloc_eq base _ _ rfl,SymState.regsPreserved rfl s _,?_,rfl,?_,?_⟩
  · change s.getReg .x14 + 8#64 = _
    rw [cur]; exact bv_ofNat_add _ _
  · simp only [SymState.toState_getMem,emitStep.res,memEval,Addr.eval,E.eval,cur,BitVec.add_zero,if_true]
  · intro a ha
    simp only [SymState.toState_getMem,emitStep.res,memEval,Addr.eval,E.eval,cur,BitVec.add_zero,if_neg ha]

theorem top_run (hl : isTop l = true) (hi : i < points)
    (link : CodeAt image base (packCode ++ emitCode)) (pc : s.pc = base)
    (reg : NodeRegs s .x28 .x29 .x30 z) (cur : Cursor l i s) :
    ∃ t k, Steps image s k k t ∧ t.pc = next base (packCode ++ emitCode) ∧
      k + putCost l i = putCost l (i+1) ∧ Put l i z s t := by
  rw [Cursor,if_pos hl] at cur
  obtain ⟨p,e⟩ := split_code link
  obtain ⟨u,run,pu,ru,x31,bits,low,mu⟩ := pack_run hi p pc reg cur.1
  have x14 := (ru .x14 (by decide)).trans cur.2.1
  have ub : dataAddr i + 16 ≤ bitmap := (SFit.cache_room i hi).1
  have ub' : bitAddr i + 8 ≤ cacheEnd := (SFit.cache_room i hi).2.1
  have : cacheEnd = 0x6fe5d0 := rfl
  have : bitmap = 0x6f2780 := rfl
  have step :
      ∃ t k, Steps image u k k t ∧ t.pc = next base (packCode ++ emitCode) ∧
        8+k + putCost l i = putCost l (i+1) ∧ RegsPreserved [.x14,.x15] u t ∧
        t.getReg .x14 = W (bitAddr (i+1)) ∧
        (∀ b, (i+1)%64 ≤ b → (t.getReg .x15).getLsbD b = false) ∧
        acc t (i+1) i = u.getReg .x15 ∧ (∀ a, a ≠ W (bitAddr i) → t.getMem a = u.getMem a) := by
    by_cases full : (i+1)%64 = 0
    · rw [if_pos full] at pu
      obtain ⟨t,st,pt,rt,addr,zero,mem,keep⟩ := emit_run hi e pu x14
      refine ⟨t,3,st,by rw [next_append]; exact pt,?_,rt,?_,?_,?_,keep⟩
      · simp only [putCost,hl,if_true]; omega
      · rw [addr,show bitAddr i+8 = bitAddr (i+1) by unfold bitAddr; omega]
      · simp [zero]
      · rw [acc,if_neg (by omega)]; exact mem
    · rw [if_neg full] at pu
      refine ⟨u,0,Steps.refl _,pu,?_,RegsPreserved.refl _ _,?_,?_,?_,fun _ _ => rfl⟩
      · simp only [putCost,hl,if_true]; omega
      · rw [x14,show bitAddr i = bitAddr (i+1) by unfold bitAddr; omega]
      · intro b hb
        rw [bits,insert_bit,cur.2.2 b (by omega),decide_eq_false (show b ≠ i%64 by omega)]
        rfl
      · rw [acc,if_pos (by omega)]
  obtain ⟨t,k,st,pt,cost,rt,a14,free,here,other⟩ := step
  have ba : bitmap ≤ bitAddr i := Nat.le_add_right _ _
  have mem (a : Word) (ha : a.toNat < dataAddr i ∨ dataAddr i+16 ≤ a.toNat)
      (ne : a.toNat ≠ bitAddr i) : t.getMem a = s.getMem a := by
    rw [other _ (by intro eq; apply ne; rw [eq,W,bv_ofNat_toNat_of_lt (by omega)])]
    exact mu a (by simpa using ha)
  have oldBit (j : Nat) (hj : j ≤ i) :
      (acc t (i+1) j).getLsbD (j%64) =
        ((acc s i j).getLsbD (j%64) || (decide (j = i) && z.getLsbD 128)) := by
    by_cases same : j/64 = i/64
    · have eq : acc t (i+1) j = acc t (i+1) i := by simp only [acc,bitAddr,same]
      rw [eq,here,bits,insert_bit,acc,if_pos same]
      simp only [show (j%64 = i%64) = (j=i) by apply propext; omega]
    · have bj : bitmap ≤ bitAddr j ∧ bitAddr j < bitAddr i := by unfold bitAddr; omega
      have bj' : (W (bitAddr j)).toNat = bitAddr j := bv_ofNat_toNat_of_lt (by omega)
      rw [acc,if_neg (by omega),acc,if_neg same,mem _ (by omega) (by omega),
        decide_eq_false (show j ≠ i by omega)]
      simp
  refine ⟨t,8+k,run.trans st,pt,cost,ru.trans rt (by decide) (by decide),?_,?_,?_,?_⟩
  · intro a ha
    simp [slab,hl] at ha
    have : 0x100000 ≤ dataAddr i := Nat.le_add_right _ _
    apply mem <;> omega
  · rw [Cursor,if_pos hl]
    exact ⟨(rt _ (by decide)).trans x31,a14,free⟩
  · rw [Point,if_pos hl,oldBit i le_rfl,acc,if_pos rfl,cur.2.2 _ le_rfl]
    refine ⟨?_,by simp⟩
    rw [lowAt,other _ (ofNat_ne (by omega) (by omega) (by omega)),
      other _ (ofNat_ne (by omega) (by omega) (by omega))]
    exact low
  · intro j hj y old
    rw [Point,if_pos hl] at old ⊢
    rw [oldBit j hj.le,decide_eq_false hj.ne]
    refine ⟨?_,by simpa using old.2⟩
    have earlier : dataAddr j+16 ≤ dataAddr i := by unfold dataAddr; omega
    rw [lowAt,mem,mem (BitVec.ofNat 64 (dataAddr j+8))]
    · exact old.1
    all_goals rw [bv_ofNat_toNat_of_lt (by omega)]; omega

theorem put_run (hi : i < limit l) (link : CodeAt image base (putCode l))
    (pc : s.pc = base) (reg : NodeRegs s .x28 .x29 .x30 z) (cur : Cursor l i s) :
    ∃ t k, Steps image s k k t ∧ t.pc = next base (putCode l) ∧
      k + putCost l i = putCost l (i+1) ∧ Put l i z s t := by
  unfold putCode at link ⊢
  cases h : isTop l with
  | false =>
    rw [if_neg (by simp [h])] at link
    obtain ⟨t,r,p,q⟩ := wide_run h hi link pc reg cur
    exact ⟨t,4,r,p,by simp [putCost,h]; omega,q⟩
  | true =>
    rw [limit,if_pos h] at hi
    rw [if_pos h] at link
    exact top_run h hi link pc reg cur

abbrev clob := [.x14,.x15,.x31] ++ walkRegs
def frame (l : Fin 4) (dst : Nat) := slab l :: genRange dst

/-- Cache indices are global in T3 and local to the selected leaf otherwise. -/
structure Move (l : Fin 4) (dst i j : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved clob s t
  mem : MemEqOutside (frame l dst) s t
  cursor : Cursor l j t
  keep : ∀ a < i, ∀ y, Point l i a s y → Point l j a t y
  le : i ≤ j

theorem Move.trans (a : Move l dst i j s t) (b : Move l dst j n t u) : Move l dst i n s u :=
  ⟨a.regs.trans b.regs (fun _ z => z) (fun _ z => z),a.mem.trans b.mem,b.cursor,
    fun k hk y h => b.keep k (hk.trans_le a.le) y (a.keep k hk y h),a.le.trans b.le⟩

theorem Put.move (q : Put l i z s t) : Move l dst i (i+1) s t :=
  ⟨q.regs.mono (by decide),q.mem.mono (by intro a ha r hr; simp at hr; subst r; exact ha _ (by simp [frame])),
    q.cursor,q.keep,by omega⟩

theorem move_same (sp : Space src dst) (cur : Cursor l i s) (hi : i ≤ limit l)
    (r : RegsPreserved walkRegs s t) (m : MemEqOutside (genRange dst) s t) :
    Move l dst i i s t := by
  refine ⟨r.mono (by decide),m.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr)),?_,?_,le_rfl⟩
  · simp only [Cursor,r .x14 (by decide),r .x15 (by decide),r .x31 (by decide)]
    exact cur
  intro a ha y h
  have := sp.dstLo
  have := sp.dstHi
  by_cases top : isTop l = true
  · rw [limit,if_pos top] at hi
    have d : 0x100000 ≤ dataAddr a := Nat.le_add_right _ _
    have b : 0x100000 ≤ bitAddr a := le_trans (show 0x100000 ≤ bitmap by decide) (Nat.le_add_right _ _)
    have ub : dataAddr a + 16 ≤ 0x6f2780 := (SFit.cache_room a (ha.trans_le hi)).1
    have hb : bitAddr a + 8 ≤ 0x6fe5d0 := (SFit.cache_room a (ha.trans_le hi)).2.1
    simp only [Point,top,if_true,lowAt,acc,W] at h ⊢
    rw [m,m (BitVec.ofNat 64 (dataAddr a+8)),m (BitVec.ofNat 64 (bitAddr a)),r .x15 (by decide)]
    · exact h
    all_goals rw [bv_ofNat_toNat_of_lt (by omega)]; simp [genRange,chRng]; omega
  · rw [limit,if_neg top] at hi
    rw [Point,if_neg top] at h ⊢
    have lb : 0x28000 ≤ activeBase l := Nat.le_add_right _ _
    obtain ⟨eq,_,ub⟩ := SFit.active_room l (by simp [isTop] at top; omega)
    apply node_keep (by unfold wide; omega) h
    intro b hb he
    apply m
    simp only [wide] at hb he
    simp [genRange,chRng]; omega

theorem retain (space : Space src dst) (hc : c ≤ (row91 l).size) (h : GenAt l tree lf src dst x c v s)
    (reg : RegsPreserved clob s t) (mem : MemEqOutside (slab l :: chRng) s t)
    (buf : Buffers l tree c v t)
    (pad : ∀ i < 4, t.getMem (W (0x1020+8*i)) = s.getMem (W (0x1020+8*i))) :
    GenAt l tree lf src dst x c v t := by
  have := room l
  have := space.srcLo
  have := space.srcHi
  have := space.dstLo
  have := space.dstHi
  have := (row91 l).shape.1
  refine ⟨?_,buf,fun i hi => (pad i hi).trans (h.zeros i hi),?_,
    (reg _ (by decide)).trans h.x5,(reg _ (by decide)).trans h.x9,
    (reg _ (by decide)).trans h.x11,(reg _ (by decide)).trans h.x12,
    (reg _ (by decide)).trans h.x21,(reg _ (by decide)).trans h.x22,
    (reg _ (by decide)).trans h.x23,(reg _ (by decide)).trans h.x24,
    (reg _ (by decide)).trans h.x25,(reg _ (by decide)).trans h.x26,
    (reg _ (by decide)).trans h.x27⟩
  · intro j hj
    unfold S54F.Row.size at hj
    apply node_keep (by omega) (h.inputs j hj)
    intro a ha he
    apply mem
    simp [chRng]; omega
  · intro j hj
    have : j < 3 := by unfold S54F.Row.size at hc; omega
    apply node_keep (by omega) (h.outs j hj)
    intro a ha he
    apply mem
    simp [chRng]; omega

theorem Put.retain (q : Put l i z s t) (sp : Space src dst) (hc : c ≤ (row91 l).size)
    (g : GenAt l tree lf src dst x c v s) : GenAt l tree lf src dst x c v t := by
  have := room l
  have keep (a : Nat) (ha : a < 0x28000) : t.getMem (W a) = s.getMem (W a) := by
    apply q.mem
    simp only [List.forall_mem_singleton,W,bv_ofNat_toNat_of_lt (by omega : a < 2^64)]; omega
  apply Trace.retain sp hc g (q.move (dst := dst)).regs (q.mem.mono (by
    intro a h r hr; simp at hr; subst r; exact h _ (by simp))) _ (fun j hj => keep _ (by omega))
  refine ⟨table_keep_ro (tabBounds l) g.bufs.ro (fun a ha => q.mem _ (by simp; omega)),
    (keep 0x1008 (by decide)).trans g.bufs.treeWord,
    fun h j hj => (keep _ (by omega)).trans (g.bufs.zeros h j hj),?_⟩
  intro j hj
  have := (row91 l).shape.1
  have hi : pairA j + 64 < 0x28000 := by unfold pairA; omega
  have old := g.bufs.pairs j hj
  refine ⟨(keep _ (by omega)).trans old.treeWord,?_,?_,fun h => (keep _ (by omega)).trans (old.bits h)⟩
  · intro h
    exact ⟨(keep _ (by omega)).trans (old.fst h).1,(keep _ (by omega)).trans (old.fst h).2⟩
  · intro h
    exact ⟨(keep _ (by omega)).trans (old.snd h).1,(keep _ (by omega)).trans (old.snd h).2⟩

def loop (l : Fin 4) (c : Nat) :=
  putCode l ++ (bodyCode (plainAt l c) (some (isTop l)) ++ putCode l)
def headPC (base : Word) (l : Fin 4) := next base (putCode l)
def entry (base : Word) (l : Fin 4) (n : Nat) := resumePC (headPC base l) (some (isTop l)) n

theorem entry_pos : entry base l (n+1) = base := by
  simp only [entry,resumePC,Nat.succ_ne_zero,if_false,headPC,next,putCode,rewind]
  cases isTop l <;> exact BitVec.add_sub_cancel _ _

theorem advance_walk (q : Put l i z s t)
    (pc : t.pc = headPC base l) (h : WalkAt base l lf c st (n+1) z s) :
    WalkAt (headPC base l) l lf c st (n+1) z t := by
  have r := q.regs
  refine ⟨pc,nrKeep h.regs r (by decide),(r _ (by decide)).trans h.x5,
    (r _ (by decide)).trans h.x11,(r _ (by decide)).trans h.x12,
    (r _ (by decide)).trans h.x13,(r _ (by decide)).trans h.x16,
    (r _ (by decide)).trans h.x25,(r _ (by decide)).trans h.x27,?_⟩
  rw [r .x10 (by decide),r .x17 (by decide)]
  exact h.src

def cost (l : Fin 4) (c i n : Nat) : ExecCost :=
  let d := putCost l (i+n+1) - putCost l i
  ⟨stepsPer (plainAt l c)*n+d,cyclesPer (plainAt l c)*n+d,n,n⟩

theorem put_mono (l : Fin 4) (h : i ≤ j) : putCost l i ≤ putCost l j := by
  unfold putCost; split <;> omega

theorem walk_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (link : CodeAt image base (loop l c))
    (height : st + n = (row91 l).top c) (hi : i+n < limit l)
    (g : GenAt l tree lf src dst x c v s) (cur : Cursor l i s)
    (h : WalkAt (entry base l n) l lf c st n z s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c n st z) (cost l c i n).steps
      fun t a k => t.pc = next base (loop l c) ∧
        NodeRegs t .x28 .x29 .x30 (a ((row91 l).top c)) ∧ GenAt l tree lf src dst x c v t ∧
        Move l dst i (i+n+1) s t ∧ (∀ j ≤ n, Point l (i+n+1) (i+j) t (a (st+j))) ∧
        k = cost l c i n := by
  obtain ⟨first,tail⟩ := split_code link
  obtain ⟨body,last⟩ := split_code tail
  induction n generalizing st s z i with
  | zero =>
    have pc : s.pc = next (headPC base l) (bodyCode (plainAt l c) (some (isTop l))) := by
      rw [h.pc]; unfold loopPC entry resumePC
      rw [if_pos rfl,if_pos rfl]
      cases plainAt l c <;> rfl
    obtain ⟨t,k,run,pt,hk,q⟩ := put_run (i := i) hi last pc h.regs cur
    rw [S54F.Row.walkM]
    refine (SimRun.of_steps_val (fun _ : Nat => z) run).conseq (by simp [cost]; omega) ?_
    rintro u a k' ⟨rfl,rfl,rfl⟩ _
    refine ⟨?_,nrKeep h.regs q.regs (by decide),q.retain sp hc.le g,q.move,?_,?_⟩
    · rw [loop,next_append,next_append]; exact pt
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact q.point
    · simp [cost]; omega
  | succ n ih =>
    rw [entry_pos] at h
    obtain ⟨t,k,run,pt,hk,q⟩ := put_run (by omega : i < limit l) first h.pc h.regs cur
    have gt := q.retain sp hc.le g
    have one := body_step l (tabBounds l) (bodyAt body) hlo hc height gt.bufs (advance_walk q pt h)
    have mid {u : MachineState} (f : WalkFrame l c t u) :
        GenAt l tree lf src dst x c v u ∧ Move l dst (i+1) (i+1) t u :=
      ⟨retain sp hc.le gt (f.1.mono (by decide))
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr))) (BuffersBase.keep (tabBounds l) gt.bufs f) f.padding,
       move_same sp q.cursor (by omega) f.1
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr)))⟩
    have endEq : i+1+n+1 = i+(n+1)+1 := by omega
    have mono := put_mono l (show i+1 ≤ i+1+n+1 by omega)
    rw [S54F.Row.walkM]
    refine ((SimRun.steps_then run one).bind (fun u ans _ hu _ =>
      simMapBind (ih (st := st+1) (i := i+1) (by omega) (by omega)
        (mid hu.choose_spec.1.2.1).1 (mid hu.choose_spec.1.2.1).2.cursor hu.choose_spec.1.1)
        (fun a j => if j = st then z else a j))).conseq
        (by simp only [cost,Nat.mul_succ,endEq] at mono ⊢; omega) ?_
    rintro y _ k' ⟨u,ans,_,_,⟨_,⟨_,f,rfl⟩,_,rfl⟩,_,⟨a,⟨py,ny,gy,m,pts,rfl⟩,rfl⟩,_,rfl⟩ _
    have mu := (mid f).2
    rw [← endEq]
    refine ⟨py,by simpa only [if_neg (show (row91 l).top c ≠ st by omega)] using ny,gy,(q.move.trans mu).trans m,?_,?_⟩
    · rintro (_|j) hj
      · simp only [Nat.add_zero,if_true]
        exact (mu.trans m).keep i (by omega) z q.point
      · dsimp only
        rw [if_neg (by omega),show i+j.succ = i+1+j by omega,show st+j.succ = st+1+j by omega]
        exact pts j (by omega)
    · simp only [cost,ExecCost.add,Nat.mul_succ,endEq,ExecCost.mk.injEq] at mono ⊢
      omega

def chainCode (l : Fin 4) (c : Nat) :=
  beginCode l c ++ (loop l c ++ endCode (row91 l) c)

def prefixCode (l : Fin 4) : Nat → List (BitVec 32)
  | 0 => []
  | c+1 => prefixCode l c ++ chainCode l c

def leafCode (l : Fin 4) := prefixCode l (row91 l).size

def offset (l : Fin 4) : Nat → Nat
  | 0 => 0
  | c+1 => offset l c + (row91 l).top c + 1

theorem offset_mono (l : Fin 4) (h : i ≤ j) : offset l i ≤ offset l j := by
  induction h with
  | refl => exact le_rfl
  | step h ih => rw [offset]; omega

theorem count (l : Fin 4) : offset l (row91 l).size = activeCount l := by
  fin_cases l <;> decide +kernel

theorem width (l : Fin 4) (c : Nat) : (row91 l).top c + 1 = PairedVerify.NewRow.width l c := by
  have hw : htW l = 54 ∨ htW l = 43 := (row91 l).shape.2.2.1
  have cuts : (row91 l).cuts = PairedVerify.NewRow.cuts l := by fin_cases l <;> rfl
  unfold S54F.Row.top S54F.Row.width PairedVerify.NewRow.width
  rw [cuts]
  change htW l - _ - 1 + 1 = _
  split <;> omega

theorem address_eq (l : Fin 4) (c : Nat) :
    offset l c = c*htW l - min c (PairedVerify.NewRow.cuts l) := by
  have hw : htW l = 54 ∨ htW l = 43 := (row91 l).shape.2.2.1
  induction c with
  | zero => simp [offset]
  | succ c ih =>
    rw [offset,Nat.add_assoc,width,ih,Nat.succ_mul,PairedVerify.NewRow.width]
    rcases hw with h|h <;> rw [h] <;> split <;> omega

def price (l : Fin 4) (i c : Nat) : ExecCost :=
  let d := putCost l (i+offset l c) - putCost l i
  (total l c).add ⟨d,d,0,0⟩

def fee (l : Fin 4) (i c : Nat) : ExecCost :=
  let m := (endCode (row91 l) c).length
  ((ExecCost.mk 8 8 0 0).add (cost l c i ((row91 l).top c))).add ⟨m,m,0,0⟩

theorem price_succ (l : Fin 4) (i c : Nat) :
    price l i (c+1) = (price l i c).add (fee l (i+offset l c) c) := by
  have h := put_mono l (show i ≤ i+offset l c by omega)
  have k := put_mono l (show i+offset l c ≤ i+offset l c+(row91 l).top c+1 by omega)
  simp only [price,fee,total,charge,cost,ExecCost.add,offset,← Nat.add_assoc,ExecCost.mk.injEq]
  omega

theorem piece_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (link : CodeAt image base (chainCode l c)) (pc : s.pc = base)
    (hi : i+(row91 l).top c < limit l)
    (g : GenAt l tree lf src dst x c v s) (cur : Cursor l i s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (fee l i c).steps fun t w k =>
      t.pc = next base (chainCode l c) ∧ GenAt l tree lf src dst x (c+1) (Function.update v c w) t ∧
      Move l dst i (i+(row91 l).top c+1) s t ∧
      (∀ j < PairedVerify.NewRow.width l c, Point l (i+(row91 l).top c+1) (i+j) t (w j)) ∧ k = fee l i c := by
  obtain ⟨start,tail⟩ := split_code link
  obtain ⟨body,finish⟩ := split_code tail
  obtain ⟨u,run,wu,ru,mu⟩ := begin_run sp hlo hc g start pc
  have f : WalkFrame l c s u := ⟨ru,fun a _ => mu a⟩
  have gu := retain sp hc.le g (ru.mono (by decide)) (fun a _ => mu a) (BuffersBase.keep (tabBounds l) g.bufs f) f.padding
  have m := move_same sp cur (by omega) ru (fun a _ => mu a)
  have nz : 0 < (row91 l).top c := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  have eq (b : Word) : entry b l ((row91 l).top c) = b := by
    generalize (row91 l).top c = n at *
    cases n
    · omega
    · exact entry_pos
  have walk := walk_run sp hlo hc body (st := 0) (Nat.zero_add _) hi gu m.cursor (by rw [eq]; exact wu)
  rw [S54F.Row.start,Nat.sub_self]
  refine (SimRun.steps_then run walk).then_steps_var (M := (endCode (row91 l) c).length) ?_
  rintro y w k ⟨_,⟨py,node,gy,my,pts,rfl⟩,_,rfl⟩ _
  obtain ⟨t,st,pt,rt,out⟩ := end_run sp hc finish py gy.x9 gy.x22 node
  have mt := move_same sp my.cursor hi rt (Saved.frame sp out hc).1
  refine ⟨_,_,_,le_rfl,st,?_,GenAtBase.advance (tabBounds l) sp hc gy ⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩ rt out,
    (m.trans my).trans mt,?_,rfl⟩
  · rw [chainCode,next_append,next_append]; exact pt
  · intro j hj
    rw [← width] at hj
    exact mt.keep _ (by omega) _ (by simpa using pts j (by omega))

theorem prefix_run (sp : Space src dst) (hlo : lf < 1024)
    (pc : s.pc = base) (g : GenAt l tree lf src dst x 0 (fun _ _ => 0) s)
    (cur : Cursor l i s) (hc : c ≤ (row91 l).size) (hi : i+offset l c ≤ limit l)
    (link : CodeAt image base (prefixCode l c)) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (price l i c).steps
      fun t v k => t.pc = next base (prefixCode l c) ∧ GenAt l tree lf src dst x c v t ∧
        Move l dst i (i+offset l c) s t ∧
        (∀ a < c, ∀ j < PairedVerify.NewRow.width l a, Point l (i+offset l c) (i+offset l a+j) t (v a j)) ∧
        k = price l i c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM]
    have zero : price l i 0 = ⟨0,0,0,0⟩ := by simp [price,total,offset,ExecCost.add]
    rw [zero]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simpa [next,prefixCode],g,⟨RegsPreserved.refl _ _,MemEqOutside.refl _ _,cur,
      fun _ _ _ z => z,le_rfl⟩,fun _ h => False.elim (by omega),rfl⟩
  | succ c ih =>
    rw [prefixCode] at link
    obtain ⟨pre,last⟩ := split_code link
    rw [S54F.Row.runM,prefixCode,next_append,price_succ,offset,← Nat.add_assoc,← Nat.add_assoc]
    rw [offset] at hi
    refine ((ih (by omega) (by omega) pre).bind (fun t v _ h _ =>
      simMapBind (piece_run sp hlo hc last h.1 (by omega) h.2.1 h.2.2.1.cursor)
        (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,m,prev,rfl⟩,_,⟨w,⟨p,g',m',pts,rfl⟩,rfl⟩,_,rfl⟩ _
    refine ⟨p,g',m.trans m',?_,rfl⟩
    intro a ha j hj
    by_cases h : a = c
    · subst a
      rw [Function.update_self]
      exact pts j hj
    rw [Function.update_of_ne h]
    have earlier := offset_mono l (show a+1 ≤ c by omega)
    rw [offset] at earlier
    rw [← width] at hj
    exact m'.keep _ (by omega) _ (prev a (by omega) j (by rwa [width] at hj))

/-- The selected leaf starts at the beginning of its layer's slab.
All T3 leaves share a single bitmap, with no gaps between leaves. -/
def first (l : Fin 4) (lf : Nat) := if isTop l then lf*activeCount l else 0
def afterLeaf (l : Fin 4) (lf : Nat) := first l lf + activeCount l

structure Recorded (l : Fin 4) (lf : Nat) (a : Active) (s : MachineState) : Prop where
  len : a.length = htL l
  size : ∀ c < htL l, (a.getD c []).length = PairedVerify.NewRow.width l c
  point : ∀ c < htL l, ∀ j < PairedVerify.NewRow.width l c,
    Point l (afterLeaf l lf) (first l lf+offset l c+j) s ((a.getD c []).getD j 0)

theorem saved_chain (v : S54F.Table) (hc : c < htL l) :
    (PairedVerify.NewRow.saved l v).getD c [] = (List.range (PairedVerify.NewRow.width l c)).map (v c) := by
  simp [PairedVerify.NewRow.saved,PairedVerify.NewRow.width_eq l.isLt,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hc]

theorem leaf_run {co : List Nat} (sp : Space src dst) (hlo : lf < htN l)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (g : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s)
    (cur : Cursor l (first l lf) s) :
    SimRun image s (PairedVerify.NewRow.htLeafM l tree lf co true) (price l (first l lf) (row91 l).size).steps
      fun t y k => t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧
        (∀ i < 3, NodeAt t (W (dst+24*i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧ Move l dst (first l lf) (afterLeaf l lf) s t ∧
        Recorded l lf y.2 t ∧ k = price l (first l lf) (row91 l).size := by
  have bound : lf < 1024 := hlo.trans_le (by fin_cases l <;> decide)
  have size : (row91 l).size = htL l := (row91 l).shape.2.1
  have hi : first l lf + offset l (row91 l).size ≤ limit l := by
    rw [count,first,limit]
    split
    next h =>
      have : l = 3 := Fin.ext (of_decide_eq_true h)
      subst l
      change lf < 412 at hlo
      change lf*946+946 ≤ 389752
      omega
    · simp
  rw [generate_eq]
  refine (simMapBind (prefix_run sp bound pc g cur le_rfl hi link) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨pt,g',m,p,e⟩,rfl⟩ _
  rw [count] at m p
  refine ⟨pt,rfl,?_,g'.restart,m,⟨?_,?_,?_⟩,e⟩
  · intro j hj
    have nd := g'.outs j (by unfold S54F.Row.size; omega)
    interval_cases j <;> exact nd
  · simp [PairedVerify.NewRow.saved]
  · intro c hc
    change ((PairedVerify.NewRow.saved l v).getD c []).length = _
    rw [saved_chain v hc]; simp
  · intro c hc j hj
    change Point _ _ _ _ (((PairedVerify.NewRow.saved l v).getD c []).getD j 0)
    rw [saved_chain v hc]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,if_true,
      Option.map_some,Option.getD_some]
    exact p c (by omega) j hj

def Cached (s : MachineState) (i : Nat) (z : Node) : Prop :=
  lowAt s (dataAddr i) z ∧ (s.getMem (W (bitAddr i))).getLsbD (i%64) = z.getLsbD 128

/-- After leaf 411 the last 56 bits are still in x15. This store fits
exactly in the cache. No zero initialization of the bitmap is needed. -/
theorem flush_run (link : CodeAt image base flushCode) (pc : s.pc = base)
    (cur : Cursor 3 points s) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = next base flushCode ∧
      RegsPreserved [] s t ∧ MemEqOutside [(cacheEnd-8,cacheEnd)] s t ∧
      (∀ j < points, ∀ y, Point 3 points j s y → Cached t j y) ∧
      ∀ b ≥ 56, (t.getMem (W (cacheEnd-8))).getLsbD b = false := by
  rw [Cursor,if_pos (by decide)] at cur
  have addr : s.getReg .x14 = W (cacheEnd-8) := cur.2.1
  have run := symRun_reloc flushStep rfl link s pc (by
    simp only [Result.obligs,flushStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,BitVec.add_zero]
    decide)
  let t := flushStep.res.st.toState s (flushStep.res.pc.eval s + (base-0x1000#64))
  have mem (a : Word) : t.getMem a =
      if a = W (cacheEnd-8) then s.getReg .x15 else s.getMem a := by
    simp only [t,SymState.toState_getMem,flushStep.res,memEval,Addr.eval,E.eval,addr,BitVec.add_zero]
  have keep (a : Nat) (ha : a < cacheEnd-8) : t.getMem (W a) = s.getMem (W a) := by
    rw [mem,if_neg (show W a ≠ W (cacheEnd-8) from ofNat_ne (by have : cacheEnd = 0x6fe5d0 := rfl; omega) (by decide) ha.ne)]
  refine ⟨_,run,bv_reloc_eq base _ _ rfl,SymState.regsPreserved rfl s _,?_,?_,?_⟩
  · intro a ha
    rw [mem,if_neg (by
      intro e
      subst a
      have := ha _ (List.mem_singleton_self _)
      revert this; decide)]
  · intro j hj y here
    rw [Point,if_pos (by decide)] at here
    have d : dataAddr j+16 ≤ bitmap := (SFit.cache_room j hj).1
    have : bitmap < cacheEnd-8 := by decide
    refine ⟨⟨(keep _ (by omega)).trans here.1.1,(keep _ (by omega)).trans here.1.2⟩,?_⟩
    rw [← here.2,acc]
    split
    next eq =>
      rw [show bitAddr j = cacheEnd-8 by unfold bitAddr; rw [eq]; rfl,mem,if_pos rfl]
    next ne =>
      apply congrArg (fun z : Word => z.getLsbD (j%64))
      apply keep
      change 0x6f2780+8*(j/64) < 0x6fe5d0-8
      change j < 389752 at hj
      change j/64 ≠ 389752/64 at ne
      omega
  · intro b hb
    rw [mem,if_pos rfl]; exact cur.2.2 b hb

theorem Recorded.active {a : Active} (h : Recorded l lf a s) (hl : l.val < 3)
    (hc : c < htL l) (hj : j < PairedVerify.NewRow.width l c) :
    NodeAt s (W (activeBase l + 24*(c*htW l-min c (PairedVerify.NewRow.cuts l)+j))) ((a.getD c []).getD j 0) := by
  have low : isTop l = false := decide_eq_false (by omega)
  simpa only [Point,low,Bool.false_eq_true,if_false,first,Nat.zero_add,wide,address_eq]
    using h.point c hc j hj

theorem Recorded.top {a : Active} (h : Recorded 3 lf a s) (hc : c < 22) (hj : j < 43) :
    Point 3 ((lf+1)*946) ((lf*22+c)*43+j) s ((a.getD c []).getD j 0) := by
  have pt := h.point c hc j (by
    change j < 43 - if c < 0 then 1 else 0
    simpa using hj)
  rw [address_eq] at pt
  change Point 3 (lf*946+946) (lf*946+(c*43-min c 0)+j) s _ at pt
  rwa [show (lf+1)*946 = lf*946+946 by omega,
    show (lf*22+c)*43+j = lf*946+(c*43-min c 0)+j by omega]

end Trace

end Survive.Fold91

/-! ### Legacy blocks -/

private def rfHead : List (BitVec 32) := CODE_run_fold.take 5
private def rfSel : List (BitVec 32) := (CODE_run_fold.drop 5).take 1
private def rfIni : List (BitVec 32) := (CODE_run_fold.drop 6).take 5
private def rfPair : List (BitVec 32) := (CODE_run_fold.drop 11).take 17
private def rfBeq : List (BitVec 32) := (CODE_run_fold.drop 28).take 1
private def rfSet : List (BitVec 32) := (CODE_run_fold.drop 29).take 23
private def rfPre : List (BitVec 32) := (CODE_run_fold.drop 52).take 7
private def rfPost : List (BitVec 32) := (CODE_run_fold.drop 60).take 12
private def rfAdd : List (BitVec 32) := (CODE_run_fold.drop 72).take 1
private def rfEnd : List (BitVec 32) := (CODE_run_fold.drop 73).take 2
private def rfFin : List (BitVec 32) := (CODE_run_fold.drop 75).take 3

shrincs_block rfHeadS := symRun {} rfHead 0x1000#64 8
shrincs_block rfSelS := symRun {} rfSel 0x1000#64 4
shrincs_block rfIniS := symRun {} rfIni 0x1000#64 8
shrincs_block rfPairS := symRun { noAlias := true } rfPair 0x1000#64 20
shrincs_block rfBeqS := symRun {} rfBeq 0x1000#64 4
shrincs_block rfSetS := symRun {} rfSet 0x1000#64 30
shrincs_block rfPreS := symRun {} rfPre 0x1000#64 10
shrincs_block rfPostS := symRun {} rfPost 0x1000#64 16
shrincs_block rfAddS := symRun {} rfAdd 0x1000#64 4
shrincs_block rfEndS := symRun {} rfEnd 0x1000#64 4
shrincs_block rfFinS := symRun {} rfFin 0x1000#64 6
private def fbBody : List (BitVec 32) := CODE_fold_buf.take 6
shrincs_block fbS := symRun {} fbBody 0x1000#64 10
private def foHead : List (BitVec 32) := CODE_fold_ok.take 8
private def foC1a : List (BitVec 32) := (CODE_fold_ok.drop 8).take 2
private def foC1b : List (BitVec 32) := (CODE_fold_ok.drop 10).take 2
private def foC1c : List (BitVec 32) := (CODE_fold_ok.drop 12).take 1
private def foC2a : List (BitVec 32) := (CODE_fold_ok.drop 13).take 2
private def foC2b : List (BitVec 32) := (CODE_fold_ok.drop 15).take 2
private def foC2c : List (BitVec 32) := (CODE_fold_ok.drop 17).take 1
private def foC3a : List (BitVec 32) := (CODE_fold_ok.drop 18).take 2
private def foC3b : List (BitVec 32) := (CODE_fold_ok.drop 20).take 2
private def foC3c : List (BitVec 32) := (CODE_fold_ok.drop 22).take 1
private def foFail : List (BitVec 32) := (CODE_fold_ok.drop 23).take 1
private def foOk : List (BitVec 32) := (CODE_fold_ok.drop 25).take 1
shrincs_block foHeadS := symRun {} foHead 0x1000#64 12
shrincs_block foC1aS := symRun {} foC1a 0x1000#64 4
shrincs_block foC1bS := symRun {} foC1b 0x1000#64 4
shrincs_block foC1cS := symRun {} foC1c 0x1000#64 4
shrincs_block foC2aS := symRun {} foC2a 0x1000#64 4
shrincs_block foC2bS := symRun {} foC2b 0x1000#64 4
shrincs_block foC2cS := symRun {} foC2c 0x1000#64 4
shrincs_block foC3aS := symRun {} foC3a 0x1000#64 4
shrincs_block foC3bS := symRun {} foC3b 0x1000#64 4
shrincs_block foC3cS := symRun {} foC3c 0x1000#64 4
shrincs_block foFailS := symRun {} foFail 0x1000#64 4
shrincs_block foOkS := symRun {} foOk 0x1000#64 4

/-! ### `fold_go`, `fold_buf` -/

theorem foldGo_of {image : Image} {b rc : Word} (h : FoldAt image b rc) : FoldGo image b rc := by
  intro s hpc
  obtain ⟨w, off, hc, hd, hrc⟩ := h.go
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; simp), hd]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := rfl
  refine ⟨_, Steps.of_eq (Steps.step hf hs (Steps.refl _)) rfl rfl, ?_, fun r => MachineState.getReg_setPC .., fun a => MachineState.getMem_setPC ..⟩
  change s.pc + signExtend21 off = rc
  rw [hpc, hrc]

theorem foldBuf_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_buf) : FoldBuf image b := by
  intro s L hpc h7 h22 h10
  have hst := symRun_reloc fbS (by rfl) (show CodeAt image b fbBody by simpa [fbBody] using CodeAt.sub hc 0 6 (by decide)) s hpc (by simp [Result.obligs, fbS.res, Oblig.all])
  set u := fbS.res.st.toState s (fbS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, fbS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hreg : RegsPreserved [.x5, .x6, .x10, .x24] s u := SymState.regsPreserved rfl s _
  refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 6 rfl u hupc)) rfl rfl, ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> decide
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> rfl
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

/-! ### `fold_ok` -/

private theorem foNat (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 18 ∧ foldM l = 9 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 19 ∧ foldM l = 10 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

/-- Return `3` (from `[25]`) or `0` (from `[23]`). -/
private theorem fo_finish {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (P : Prop) [Decidable P]
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * if P then 25 else 23)) :
    ∃ t, Steps image s 2 2 t ∧ (t.getReg .x10 = if P then 3#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  by_cases hP : P
  · rw [if_pos hP] at hpc
    have hst := symRun_reloc foOkS (by rfl) (show CodeAt image _ foOk by simpa [foOk] using CodeAt.sub hc 25 1 (by decide)) s hpc (by simp [Result.obligs, foOkS.res, Oblig.all])
    set u := foOkS.res.st.toState s (foOkS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hu
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 26) := by simp only [hu, SymState.toState_pc, foOkS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hur : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
    refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 26 rfl u hupc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
    · rw [MachineState.getReg_setPC, if_pos hP]; simp [hu, foOkS.res, RegFile.get, E.eval]
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [hur .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hur r hr
    · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [if_neg hP] at hpc
    have hst := symRun_reloc foFailS (by rfl) (show CodeAt image _ foFail by simpa [foFail] using CodeAt.sub hc 23 1 (by decide)) s hpc (by simp [Result.obligs, foFailS.res, Oblig.all])
    set u := foFailS.res.st.toState s (foFailS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hu
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 24) := by simp only [hu, SymState.toState_pc, foFailS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hur : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
    refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 24 rfl u hupc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
    · rw [MachineState.getReg_setPC, if_neg hP]; simp [hu, foFailS.res, RegFile.get, E.eval]
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [hur .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hur r hr
    · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

private theorem bv_geu_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ((!BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = true) ↔ y ≤ x := by
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, Bool.not_eq_true', decide_eq_false_iff_not]; omega

private theorem bv_ltu_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true) ↔ x < y := by
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, decide_eq_true_eq]

/-- Clause 1 (`[8..12]`): `3 ≤ d0 ∨ m - 3 ≤ d2 ∨ m ≤ d1` -> `[13]` else `[23]`. -/
private theorem fo_c1 {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (m d0 d1 d2 : Nat)
    (hm : m = 9 ∨ m = 10) (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 8))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 m) (h7 : s.getReg .x7 = BitVec.ofNat 64 d0)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 d1) (h10 : s.getReg .x10 = BitVec.ofNat 64 d2) :
    ∃ u k, k ≤ 5 ∧ Steps image s k k u ∧ RegsPreserved [.x5] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.pc = b + BitVec.ofNat 64 (4 * if 3 ≤ d0 ∨ m - 3 ≤ d2 ∨ m ≤ d1 then 13 else 23) := by
  have hm3 : (BitVec.ofNat 64 m + 0xfffffffffffffffd#64 : Word) = BitVec.ofNat 64 (m - 3) := by rcases hm with rfl | rfl <;> decide
  have hst1 := symRun_reloc foC1aS (by rfl) (show CodeAt image _ foC1a by simpa [foC1a] using CodeAt.sub hc 8 2 (by decide)) s hpc (by simp [Result.obligs, foC1aS.res, Oblig.all])
  set u1 := foC1aS.res.st.toState s (foC1aS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h1 : 3 ≤ d0
  · refine ⟨u1, 2, by omega, hst1, hr1, hm1, ?_⟩
    rw [if_pos (Or.inl h1)]
    simp only [hu1, SymState.toState_pc, foC1aS.res, E.eval, BinOp.eval, h7, CmpOp.eval]
    rw [if_pos ((bv_geu_iff hd0 (by omega)).2 h1)]; exact bv_reloc_off b _ _ _ rfl
  · have hp1 : u1.pc = b + BitVec.ofNat 64 (4 * 10) := by
      simp only [hu1, SymState.toState_pc, foC1aS.res, E.eval, BinOp.eval, h7, CmpOp.eval]
      rw [if_neg (by rw [bv_geu_iff hd0 (by omega)]; exact h1)]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foC1bS (by rfl) (show CodeAt image _ foC1b by simpa [foC1b] using CodeAt.sub hc 10 2 (by decide)) u1 hp1 (by simp [Result.obligs, foC1bS.res, Oblig.all])
    set u2 := foC1bS.res.st.toState u1 (foC1bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    by_cases h2 : m - 3 ≤ d2
    · refine ⟨u2, 4, by omega, hst1.trans hst2, hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a), ?_⟩
      rw [if_pos (Or.inr (Or.inl h2))]
      simp only [hu2, SymState.toState_pc, foC1bS.res, E.eval, BinOp.eval, hr1 .x10 (by decide), hr1 .x6 (by decide), h10, h6, hm3, CmpOp.eval]
      rw [if_pos ((bv_geu_iff hd2 (by omega)).2 h2)]; exact bv_reloc_off b _ _ _ rfl
    · have hp2 : u2.pc = b + BitVec.ofNat 64 (4 * 12) := by
        simp only [hu2, SymState.toState_pc, foC1bS.res, E.eval, BinOp.eval, hr1 .x10 (by decide), hr1 .x6 (by decide), h10, h6, hm3, CmpOp.eval]
        rw [if_neg (by rw [bv_geu_iff hd2 (by omega)]; exact h2)]; exact bv_reloc_off b _ _ _ rfl
      have hst3 := symRun_reloc foC1cS (by rfl) (show CodeAt image _ foC1c by simpa [foC1c] using CodeAt.sub hc 12 1 (by decide)) u2 hp2 (by simp [Result.obligs, foC1cS.res, Oblig.all])
      set u3 := foC1cS.res.st.toState u2 (foC1cS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 5, le_rfl, (hst1.trans hst2).trans hst3, (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hr3 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hm2 a).trans (hm1 a)), ?_⟩
      simp only [hu3, SymState.toState_pc, foC1cS.res, E.eval, hr2 .x28 (by decide), hr1 .x28 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h28, h6, CmpOp.eval]
      by_cases h3 : m ≤ d1
      · rw [if_pos (Or.inr (Or.inr h3)), if_neg (by rw [bv_ltu_iff hd1 (by omega)]; omega)]; exact bv_reloc_off b _ _ _ rfl
      · rw [if_pos ((bv_ltu_iff hd1 (by omega)).2 (by omega)), if_neg (fun h => h.elim h1 (fun h => h.elim h2 h3))]; exact bv_reloc_off b _ _ _ rfl

/-- Clause 2 (`[13..17]`): `3 ≤ d1 ∨ 6 ≤ d0 ∨ m ≤ d2` -> `[18]` else `[23]`. -/
private theorem fo_c2 {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (m d0 d1 d2 : Nat)
    (hm : m = 9 ∨ m = 10) (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 13))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 m) (h7 : s.getReg .x7 = BitVec.ofNat 64 d0)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 d1) (h10 : s.getReg .x10 = BitVec.ofNat 64 d2) :
    ∃ u k, k ≤ 5 ∧ Steps image s k k u ∧ RegsPreserved [.x5] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.pc = b + BitVec.ofNat 64 (4 * if 3 ≤ d1 ∨ 6 ≤ d0 ∨ m ≤ d2 then 18 else 23) := by
  have hst1 := symRun_reloc foC2aS (by rfl) (show CodeAt image _ foC2a by simpa [foC2a] using CodeAt.sub hc 13 2 (by decide)) s hpc (by simp [Result.obligs, foC2aS.res, Oblig.all])
  set u1 := foC2aS.res.st.toState s (foC2aS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h1 : 3 ≤ d1
  · refine ⟨u1, 2, by omega, hst1, hr1, hm1, ?_⟩
    rw [if_pos (Or.inl h1)]
    simp only [hu1, SymState.toState_pc, foC2aS.res, E.eval, BinOp.eval, h28, CmpOp.eval]
    rw [if_pos ((bv_geu_iff hd1 (by omega)).2 h1)]; exact bv_reloc_off b _ _ _ rfl
  · have hp1 : u1.pc = b + BitVec.ofNat 64 (4 * 15) := by
      simp only [hu1, SymState.toState_pc, foC2aS.res, E.eval, BinOp.eval, h28, CmpOp.eval]
      rw [if_neg (by rw [bv_geu_iff hd1 (by omega)]; exact h1)]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foC2bS (by rfl) (show CodeAt image _ foC2b by simpa [foC2b] using CodeAt.sub hc 15 2 (by decide)) u1 hp1 (by simp [Result.obligs, foC2bS.res, Oblig.all])
    set u2 := foC2bS.res.st.toState u1 (foC2bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    by_cases h2 : 6 ≤ d0
    · refine ⟨u2, 4, by omega, hst1.trans hst2, hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a), ?_⟩
      rw [if_pos (Or.inr (Or.inl h2))]
      simp only [hu2, SymState.toState_pc, foC2bS.res, E.eval, BinOp.eval, hr1 .x7 (by decide), h7, CmpOp.eval]
      rw [if_pos ((bv_geu_iff hd0 (by omega)).2 h2)]; exact bv_reloc_off b _ _ _ rfl
    · have hp2 : u2.pc = b + BitVec.ofNat 64 (4 * 17) := by
        simp only [hu2, SymState.toState_pc, foC2bS.res, E.eval, BinOp.eval, hr1 .x7 (by decide), h7, CmpOp.eval]
        rw [if_neg (by rw [bv_geu_iff hd0 (by omega)]; exact h2)]; exact bv_reloc_off b _ _ _ rfl
      have hst3 := symRun_reloc foC2cS (by rfl) (show CodeAt image _ foC2c by simpa [foC2c] using CodeAt.sub hc 17 1 (by decide)) u2 hp2 (by simp [Result.obligs, foC2cS.res, Oblig.all])
      set u3 := foC2cS.res.st.toState u2 (foC2cS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 5, le_rfl, (hst1.trans hst2).trans hst3, (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hr3 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hm2 a).trans (hm1 a)), ?_⟩
      simp only [hu3, SymState.toState_pc, foC2cS.res, E.eval, hr2 .x10 (by decide), hr1 .x10 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h10, h6, CmpOp.eval]
      by_cases h3 : m ≤ d2
      · rw [if_pos (Or.inr (Or.inr h3)), if_neg (by rw [bv_ltu_iff hd2 (by omega)]; omega)]; exact bv_reloc_off b _ _ _ rfl
      · rw [if_pos ((bv_ltu_iff hd2 (by omega)).2 (by omega)), if_neg (fun h => h.elim h1 (fun h => h.elim h2 h3))]; exact bv_reloc_off b _ _ _ rfl

/-- Clause 3 (`[18..22]`): `m - 6 ≤ d2 ∨ m - 3 ≤ d1 ∨ m ≤ d0` -> `[25]` else `[23]`. -/
private theorem fo_c3 {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (m d0 d1 d2 : Nat)
    (hm : m = 9 ∨ m = 10) (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 m) (h7 : s.getReg .x7 = BitVec.ofNat 64 d0)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 d1) (h10 : s.getReg .x10 = BitVec.ofNat 64 d2) :
    ∃ u k, k ≤ 5 ∧ Steps image s k k u ∧ RegsPreserved [.x5] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.pc = b + BitVec.ofNat 64 (4 * if m - 6 ≤ d2 ∨ m - 3 ≤ d1 ∨ m ≤ d0 then 25 else 23) := by
  have hm6 : (BitVec.ofNat 64 m + 0xfffffffffffffffa#64 : Word) = BitVec.ofNat 64 (m - 6) := by rcases hm with rfl | rfl <;> decide
  have hm3 : (BitVec.ofNat 64 m + 0xfffffffffffffffd#64 : Word) = BitVec.ofNat 64 (m - 3) := by rcases hm with rfl | rfl <;> decide
  have hst1 := symRun_reloc foC3aS (by rfl) (show CodeAt image _ foC3a by simpa [foC3a] using CodeAt.sub hc 18 2 (by decide)) s hpc (by simp [Result.obligs, foC3aS.res, Oblig.all])
  set u1 := foC3aS.res.st.toState s (foC3aS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h1 : m - 6 ≤ d2
  · refine ⟨u1, 2, by omega, hst1, hr1, hm1, ?_⟩
    rw [if_pos (Or.inl h1)]
    simp only [hu1, SymState.toState_pc, foC3aS.res, E.eval, BinOp.eval, h10, h6, hm6, CmpOp.eval]
    rw [if_pos ((bv_geu_iff hd2 (by omega)).2 h1)]; exact bv_reloc_off b _ _ _ rfl
  · have hp1 : u1.pc = b + BitVec.ofNat 64 (4 * 20) := by
      simp only [hu1, SymState.toState_pc, foC3aS.res, E.eval, BinOp.eval, h10, h6, hm6, CmpOp.eval]
      rw [if_neg (by rw [bv_geu_iff hd2 (by omega)]; exact h1)]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foC3bS (by rfl) (show CodeAt image _ foC3b by simpa [foC3b] using CodeAt.sub hc 20 2 (by decide)) u1 hp1 (by simp [Result.obligs, foC3bS.res, Oblig.all])
    set u2 := foC3bS.res.st.toState u1 (foC3bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    by_cases h2 : m - 3 ≤ d1
    · refine ⟨u2, 4, by omega, hst1.trans hst2, hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a), ?_⟩
      rw [if_pos (Or.inr (Or.inl h2))]
      simp only [hu2, SymState.toState_pc, foC3bS.res, E.eval, BinOp.eval, hr1 .x28 (by decide), hr1 .x6 (by decide), h28, h6, hm3, CmpOp.eval]
      rw [if_pos ((bv_geu_iff hd1 (by omega)).2 h2)]; exact bv_reloc_off b _ _ _ rfl
    · have hp2 : u2.pc = b + BitVec.ofNat 64 (4 * 22) := by
        simp only [hu2, SymState.toState_pc, foC3bS.res, E.eval, BinOp.eval, hr1 .x28 (by decide), hr1 .x6 (by decide), h28, h6, hm3, CmpOp.eval]
        rw [if_neg (by rw [bv_geu_iff hd1 (by omega)]; exact h2)]; exact bv_reloc_off b _ _ _ rfl
      have hst3 := symRun_reloc foC3cS (by rfl) (show CodeAt image _ foC3c by simpa [foC3c] using CodeAt.sub hc 22 1 (by decide)) u2 hp2 (by simp [Result.obligs, foC3cS.res, Oblig.all])
      set u3 := foC3cS.res.st.toState u2 (foC3cS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 5, le_rfl, (hst1.trans hst2).trans hst3, (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hr3 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hm2 a).trans (hm1 a)), ?_⟩
      simp only [hu3, SymState.toState_pc, foC3cS.res, E.eval, hr2 .x7 (by decide), hr1 .x7 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h7, h6, CmpOp.eval]
      by_cases h3 : m ≤ d0
      · rw [if_pos (Or.inr (Or.inr h3)), if_pos ((bv_geu_iff hd0 (by omega)).2 h3)]; exact bv_reloc_off b _ _ _ rfl
      · rw [if_neg (by rw [bv_geu_iff hd0 (by omega)]; exact h3), if_neg (fun h => h.elim h1 (fun h => h.elim h2 h3))]; exact bv_reloc_off b _ _ _ rfl

theorem foldOk_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) : FoldOk image b := by
  intro s l ds hpc hl h10 hw hds
  have hN := foNat l hl
  have hst0 := symRun_reloc foHeadS (by rfl) (show CodeAt image b foHead by simpa [foHead] using CodeAt.sub hc 0 8 (by decide)) s hpc (by
    simp only [Result.obligs, foHeadS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h10]
    clear * - hl; interval_cases l <;> decide)
  set u := foHeadS.res.st.toState s (foHeadS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 8) := by
    simp only [hu, SymState.toState_pc, foHeadS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hur : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (foldM l) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    rcases hN with ⟨hL, _, hM, -⟩ | ⟨hL, _, hM, -⟩ <;> (rw [hL, hM]; decide)
  have u7 : u.getReg .x7 = BitVec.ofNat 64 (ds.getD (foldA l) 0) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact (congrArg s.getMem (by rcases hN with ⟨hL, hA, -⟩ | ⟨hL, hA, -⟩ <;> (rw [hL, hA]; decide))).trans (hw (foldA l) (by omega))
  have u28 : u.getReg .x28 = BitVec.ofNat 64 (ds.getD (foldA l + 1) 0) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact (congrArg s.getMem (by rcases hN with ⟨hL, hA, -⟩ | ⟨hL, hA, -⟩ <;> (rw [hL, hA]; decide))).trans (hw (foldA l + 1) (by omega))
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (ds.getD (foldA l + 2) 0) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact (congrArg s.getMem (by rcases hN with ⟨hL, hA, -⟩ | ⟨hL, hA, -⟩ <;> (rw [hL, hA]; decide))).trans (hw (foldA l + 2) (by omega))
  have hm : foldM l = 9 ∨ foldM l = 10 := by omega
  have hd0 := hds (foldA l) (by omega)
  have hd1 := hds (foldA l + 1) (by omega)
  have hd2 := hds (foldA l + 2) (by omega)
  obtain ⟨v1, k1, hk1, st1, rv1, mv1, pv1⟩ := fo_c1 hc (foldM l) _ _ _ hm hd0 hd1 hd2 u hupc u6 u7 u28 u10
  by_cases hC1 : 3 ≤ ds.getD (foldA l) 0 ∨ foldM l - 3 ≤ ds.getD (foldA l + 2) 0 ∨ foldM l ≤ ds.getD (foldA l + 1) 0
  · rw [if_pos hC1] at pv1
    obtain ⟨v2, k2, hk2, st2, rv2, mv2, pv2⟩ := fo_c2 hc (foldM l) _ _ _ hm hd0 hd1 hd2 v1 pv1
      (by rw [rv1 .x6 (by decide), u6]) (by rw [rv1 .x7 (by decide), u7]) (by rw [rv1 .x28 (by decide), u28]) (by rw [rv1 .x10 (by decide), u10])
    by_cases hC2 : 3 ≤ ds.getD (foldA l + 1) 0 ∨ 6 ≤ ds.getD (foldA l) 0 ∨ foldM l ≤ ds.getD (foldA l + 2) 0
    · rw [if_pos hC2] at pv2
      obtain ⟨v3, k3, hk3, st3, rv3, mv3, pv3⟩ := fo_c3 hc (foldM l) _ _ _ hm hd0 hd1 hd2 v2 pv2
        (by rw [rv2 .x6 (by decide), rv1 .x6 (by decide), u6]) (by rw [rv2 .x7 (by decide), rv1 .x7 (by decide), u7])
        (by rw [rv2 .x28 (by decide), rv1 .x28 (by decide), u28]) (by rw [rv2 .x10 (by decide), rv1 .x10 (by decide), u10])
      obtain ⟨t, st4, t10, tpc, rt, mt⟩ := fo_finish hc (foldM l - 6 ≤ ds.getD (foldA l + 2) 0 ∨ foldM l - 3 ≤ ds.getD (foldA l + 1) 0 ∨ foldM l ≤ ds.getD (foldA l) 0) v3 pv3
      have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t :=
        (((hur.trans rv1 (fun _ h => h) (by decide)).trans rv2 (fun _ h => h) (by decide)).trans rv3 (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
      refine ⟨t, 8 + k1 + k2 + k3 + 2, by omega, (((hst0.trans st1).trans st2).trans st3).trans st4, ?_, ?_, hall, fun a => by rw [mt, mv3, mv2, mv1, hum]⟩
      · rw [t10]; apply if_congr _ rfl rfl; exact ⟨fun h3 => ⟨hC1, hC2, h3⟩, fun h => h.2.2⟩
      · rw [tpc, rv3 .x1 (by decide), rv2 .x1 (by decide), rv1 .x1 (by decide), hur .x1 (by decide)]
    · rw [if_neg hC2] at pv2
      obtain ⟨t, st3, t10, tpc, rt, mt⟩ := fo_finish hc False v2 (by simpa using pv2)
      have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t :=
        ((hur.trans rv1 (fun _ h => h) (by decide)).trans rv2 (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
      refine ⟨t, 8 + k1 + k2 + 2, by omega, ((hst0.trans st1).trans st2).trans st3, ?_, ?_, hall, fun a => by rw [mt, mv2, mv1, hum]⟩
      · rw [t10, if_neg id, if_neg (show ¬ legacyFoldCoverage l ds from fun h => hC2 h.2.1)]
      · rw [tpc, rv2 .x1 (by decide), rv1 .x1 (by decide), hur .x1 (by decide)]
  · rw [if_neg hC1] at pv1
    obtain ⟨t, st2, t10, tpc, rt, mt⟩ := fo_finish hc False v1 (by simpa using pv1)
    have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t :=
      (hur.trans rv1 (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
    refine ⟨t, 8 + k1 + 2, by omega, (hst0.trans st1).trans st2, ?_, ?_, hall, fun a => by rw [mt, mv1, hum]⟩
    · rw [t10, if_neg id, if_neg (show ¬ legacyFoldCoverage l ds from fun h => hC1 h.1)]
    · rw [tpc, rv1 .x1 (by decide), hur .x1 (by decide)]

/-! ### The pair blocks -/

/-- One pair block. -/
private def PB (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

private theorem PB.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

private theorem hiMask_bit (es : List Node) (i : Nat) : hiMaskOf es / 2 ^ i % 2 = nodeHiBit (es.getD i 0) := by
  by_cases h : i < es.length
  · rw [hiMaskOf_bit es h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

private theorem hiMask_pair (es : List Node) (p : Nat) : hiMaskOf es / 4 ^ p % 4 = nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2 := by
  have h0 := hiMask_bit es (2 * p)
  have h1 := hiMask_bit es (2 * p + 1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
  rw [show (4 : Nat) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
  simp only [pairOf]; omega

private theorem pair_bits {m : Nat} (hm : m < 2 ^ 64) : ((BitVec.ofNat 64 m &&& 3#64) <<< 41 : Word) = BitVec.ofNat 64 (m % 4 * 2 ^ 41) := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 m &&& 3#64).toNat = m % 4 := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hm]; exact Nat.and_two_pow_sub_one_eq_mod m 2
  rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

private theorem pair_step {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (tree : Nat) (es : List Node) (hes : es.length < 64) (p k : Nat) (hp : p < 10) (hk : k < 10) (s : MachineState)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 11)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (pairA p)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (k + 1)) (h30 : s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p)) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (hm : ∀ i, i = 2 * p ∨ i = 2 * p + 1 → s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) :
    ∃ t, Steps image s 17 17 t ∧ PB t tree es p ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, pairA p + 72)] s t ∧
      t.getReg .x7 = BitVec.ofNat 64 (pairA (p + 1)) ∧ t.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * (p + 1)) ∧ t.getReg .x29 = BitVec.ofNat 64 k ∧
      t.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ (p + 1)) ∧ t.pc = b + BitVec.ofNat 64 (4 * if k = 0 then 28 else 11) := by
  have hH : hiMaskOf es / 4 ^ p < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hst := symRun_reloc rfPairS (by rfl) (show CodeAt image _ rfPair by simpa [rfPair] using CodeAt.sub hc 11 17 (by decide)) s hpc (by
    simp only [Result.obligs, rfPairS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7, h28, pairA]
    interval_cases p <;> decide)
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have m0 := hm (2 * p) (by omega)
  have m1 := hm (2 * p + 1) (by omega)
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hiMask_pair es p
    have e0 := pair_bits hH
    rw [hb] at e0
    simp only [PB, pairOf] at e0 ⊢
    generalize es.getD (2 * p) 0 = A at *
    generalize es.getD (2 * p + 1) 0 = B at *
    generalize hiMaskOf es / 4 ^ p = H at *
    simp only [SymState.toState_getMem, rfPairS.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28, h30, h14]
    interval_cases p <;> simp [pairA] at m0 m1 e0 ⊢ <;> simp_all
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [rfPairS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    simp only [pairA] at h0 h7
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rintro rfl; simp only [Addr.eval, E.eval, h7, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega)
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h7, pairA]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h28]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h29]; exact hdec
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h30]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 _) >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hH, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ p)) (by positivity)) hH)]
  · simp only [SymState.toState_pc, rfPairS.res, E.eval, BinOp.eval, h29, hdec, CmpOp.eval]
    interval_cases k <;> exact bv_reloc_off b _ _ _ rfl

private theorem pair_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (tree M : Nat) (es : List Node) (hes : es.length < 64) (hM : M ≤ 10) :
    ∀ (k p : Nat) (s : MachineState), p + (k + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 11) → s.getReg .x7 = BitVec.ofNat 64 (pairA p) → s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p) →
      s.getReg .x29 = BitVec.ofNat 64 (k + 1) → s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p) → s.getReg .x14 = BitVec.ofNat 64 tree →
      (∀ i < 2 * M, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) →
      ∃ t, Steps image s (17 * (k + 1)) (17 * (k + 1)) t ∧ (∀ q, p ≤ q → q < M → PB t tree es q) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, 0x38d0)] s t ∧
        t.pc = b + BitVec.ofNat 64 (4 * 28) := by
  intro k
  induction k with
  | zero =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨t, hst, hpb, hr, hme, -, -, -, -, hpt⟩ := pair_step hc tree es hes p 0 (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    refine ⟨t, hst, fun q h1 h2 => by obtain rfl : q = p := by omega
                                      exact hpb, hr, hme.mono ?_, hpt⟩
    intro a ha rng hrng
    have h0 := ha _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega
  | succ k ih =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨u, hst, hpb, hr, hme, g7, g28, g29, g30, hpu⟩ := pair_step hc tree es hes p (k + 1) (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    rw [if_neg (by omega)] at hpu
    have hlow : ∀ i < 2 * M, ∀ d, d = 0x1610 ∨ d = 0x1618 → u.getMem (BitVec.ofNat 64 (d + 16 * i)) = s.getMem (BitVec.ofNat 64 (d + 16 * i)) := fun i hi d hd =>
      hme _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [pairA]; omega)
    obtain ⟨t, hst', hpb', hr', hme', hpt⟩ := ih (p + 1) u (by omega) hpu g7 g28 g29 g30 (by rw [hr .x14 (by decide), h14])
      (fun i hi => by rw [hlow i hi _ (Or.inl rfl), hlow i hi _ (Or.inr rfl)]; exact hm i hi)
    refine ⟨t, Steps.of_eq (hst.trans hst') (by ring) (by ring), fun q h1 h2 => ?_, hr.trans hr' (by decide) (by decide), ?_, hpt⟩
    · by_cases h : q = p
      · subst h
        exact hpb.frame fun d hd => hme' _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      · exact hpb' q (by omega) h2
    · refine (hme.mono ?_).trans (hme'.mono ?_) <;>
        (intro a ha rng hrng
         have h0 := ha _ (List.mem_singleton.2 rfl)
         rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega)

/-! ### The steps of an absorbing chain -/

private theorem fold_node (ans : BitVec 256) :
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (rv64_remu (ans.extractLsb' 128 64) 135#64 <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = rv64_remu (ans.extractLsb' 128 64) 135#64 >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

private theorem fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

/-- Header of a step: the stored top bits of the pair, the top bit of the node, and the fixed part. -/
private theorem fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

/-- Registers and pair blocks at the head of the loop, `n` steps before the end. -/
private structure LoopSt (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h5 : s.getReg .x5 = 0#64
  h7 : s.getReg .x7 = 1#64 <<< 33
  h10 : 0 < n → s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8)
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 135#64
  h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)
  h16 : s.getReg .x16 = BitVec.ofNat 64 n
  h17 : s.getReg .x17 = 13832#64
  node : NodeRegs s .x28 .x29 .x30 x
  blk : ∀ p < foldM l, PB s tree es p

/-- Registers that the loop changes. -/
private def lpClob : List Reg := [.x6, .x10, .x13, .x16, .x28, .x29, .x30, .x31]
/-- Memory that a chain changes. -/
private abbrev foldRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x3600, 0x38d0)]

private theorem ix_next {l c st : Nat} (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (h : st + 1 ≤ htW l - 2) :
    (foldIx l c st = 0 → foldIx l c (st + 1) = foldM l - 1) ∧ (foldIx l c st ≠ 0 → foldIx l c (st + 1) = foldIx l c st - 1) := by
  unfold foldIx
  rcases foNat l hl with ⟨hL, hA, h1, h2, -⟩ | ⟨hL, hA, h1, h2, -⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [h2] at h ⊢; rw [h1]; interval_cases c <;> omega)

/-- After the hash call: next node, next header, next pair block. -/
private theorem fold_post {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (l tree lf c st n : Nat) (es : List Node) (ans : BitVec 256) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 60)) (h5 : s.getReg .x5 = 0#64) (h7 : s.getReg .x7 = 1#64 <<< 33) (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0) (h14 : s.getReg .x14 = 135#64)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (n + 1)) (h17 : s.getReg .x17 = 13832#64)
    (hw0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64) (hw1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) (hw2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hblk : ∀ p < foldM l, PB s tree es p) :
    ∃ t k cy, k ≤ 15 ∧ cy ≤ 18 ∧ Steps image s k cy t ∧ LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 75 else 52) ∧
      RegsPreserved lpClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have hst1 := symRun_reloc rfPostS (by rfl) (show CodeAt image _ rfPost by simpa [rfPost] using CodeAt.sub hc 60 12 (by decide)) s hpc (by
    simp only [Result.obligs, rfPostS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12, ADDR_HOUT]; decide)
  set u := rfPostS.res.st.toState s (rfPostS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 60)) - 0x1000#64)) with hu
  have hur : RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u13 : u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h13, h7]
    exact packHdr0_add_step KIND_F_HT l lf c st (by omega)
  have u16 : u.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h16]
    exact bv_add_neg_one (by omega)
  have unode : NodeRegs u .x28 .x29 .x30 (chainNodeOf ans) := by
    obtain ⟨e0, e1, e2⟩ := fold_node ans
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h12, h14, hw0, hw1, hw2]
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  -- the pointer before the last two instructions
  have hmid : ∃ v k, k ≤ 1 ∧ Steps image u k k v ∧ v.pc = b + BitVec.ofNat 64 (4 * 73) ∧ RegsPreserved [.x10] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      v.getReg .x10 = BitVec.ofNat 64 (pairA (if foldIx l c st = 0 then foldM l else foldIx l c st) + 8) := by
    by_cases h0 : foldIx l c st = 0
    · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 72) := by
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h10, h17, h0, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
      have hst2 := symRun_reloc rfAddS (by rfl) (show CodeAt image _ rfAdd by simpa [rfAdd] using CodeAt.sub hc 72 1 (by decide)) u hupc (by simp [Result.obligs, rfAddS.res, Oblig.all])
      refine ⟨_, 1, le_rfl, hst2, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _, ?_⟩
      · simp only [SymState.toState_pc, rfAddS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
      · simp only [SymState.toState_getReg, rfAddS.res, RegFile.get, E.eval, BinOp.eval, hur .x10 (by decide), hur .x15 (by decide), h10, h15, h0, if_true, ← BitVec.ofNat_add, pairA]
        congr 1; ring
    · refine ⟨u, 0, by omega, Steps.refl u, ?_, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      · have hne : BitVec.ofNat 64 (pairA (foldIx l c st) + 8) ≠ 13832#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; simp only [pairA] at this
          have e : (13832#64).toNat = 13832 := rfl
          omega
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h10, h17, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl
      · rw [hur .x10 (by decide), h10, if_neg h0]
  obtain ⟨v, k, hk, hstv, hvpc, hvr, hvm, v10⟩ := hmid
  have hst3 := symRun_reloc rfEndS (by rfl) (show CodeAt image _ rfEnd by simpa [rfEnd] using CodeAt.sub hc 73 2 (by decide)) v hvpc (by simp [Result.obligs, rfEndS.res, Oblig.all])
  set t := rfEndS.res.st.toState v (rfEndS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 73)) - 0x1000#64)) with ht
  have htr : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have htm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hut : RegsPreserved [.x10] u t := hvr.trans htr (fun _ h => h) (fun _ h => h)
  have hall : RegsPreserved lpClob s t := hur.trans hut (by decide) (by decide)
  have hmem : ∀ a, t.getMem a = s.getMem a := fun a => by rw [htm, hvm, hum]
  refine ⟨t, 12 + k + 2, 15 + k + 2, by omega, by omega, (hst1.trans hstv).trans hst3, ⟨?_, ?_, fun hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hall, hmem⟩
  · rw [hall .x5 (by decide), h5]
  · rw [hall .x7 (by decide), h7]
  · simp only [ht, SymState.toState_getReg, rfEndS.res, RegFile.get, E.eval, BinOp.eval, v10]
    have hx := ix_next hl hcA hcL (show st + 1 ≤ htW l - 2 by omega)
    have e : ∀ q q' : Nat, q < 11 → q' + 1 = q → (BitVec.ofNat 64 (pairA q + 8) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (pairA q' + 8) := by
      intro q q' hq hq'; subst hq'
      have : q' < 10 := by omega
      interval_cases q' <;> decide
    by_cases h0 : foldIx l c st = 0
    · rw [if_pos h0, hx.1 h0]; exact e _ _ (by omega) (by omega)
    · rw [if_neg h0, hx.2 h0]; exact e _ _ (by omega) (by omega)
  · rw [hall .x11 (by decide), h11]
  · rw [hall .x12 (by decide), h12]
  · rw [hut .x13 (by decide), u13]
  · rw [hall .x14 (by decide), h14]
  · rw [hall .x15 (by decide), h15]
  · rw [hut .x16 (by decide), u16]
  · rw [hall .x17 (by decide), h17]
  · exact ⟨by rw [hut .x28 (by decide)]; exact unode.1, by rw [hut .x29 (by decide)]; exact unode.2.1, by rw [hut .x30 (by decide)]; exact unode.2.2⟩
  · exact fun p hp => (hblk p hp).frame fun d _ => hmem _
  · simp only [ht, SymState.toState_pc, rfEndS.res, E.eval, hvr .x16 (by decide), u16, CmpOp.eval]
    by_cases h0 : n = 0
    · subst h0; exact bv_reloc_off b _ _ _ rfl
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; exact bv_reloc_off b _ _ _ rfl

private theorem fold_step {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (l tree lf c st n : Nat) (x : Node) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 52)) (h : LoopSt s l tree lf c st (n + 1) x es) :
    SimRun image s (hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))) 23 fun t ans k =>
      LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 75 else 52) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k 25 1 := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have h10 := h.h10 (by omega)
  have hB := h.blk _ hp8
  generalize hP : pairOf es (foldIx l c st) = P at *
  have hp : foldIx l c st < 10 := by omega
  have hst1 := symRun_reloc rfPreS (by rfl) (show CodeAt image _ rfPre by simpa [rfPre] using CodeAt.sub hc 52 7 (by decide)) s hpc (by
    simp only [Result.obligs, rfPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, pairA]
    generalize foldIx l c st = p at hp
    clear * - hp
    interval_cases p <;> decide)
  set u := rfPreS.res.st.toState s (rfPreS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 59) := by
    simp only [hu, SymState.toState_pc, rfPreS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  -- what the block writes
  have hne : ∀ a : Nat, a < 2 ^ 64 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha e1 e2 e3
    rw [hu, SymState.toState_getMem]
    refine memEval_eq_of_ne s _ _ fun kv hkv => ?_
    simp only [rfPreS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, h10, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at this e1 e2 e3; omega)
  have hmo : MemEqOutside foldRng s u := fun a ha => by
    have h1 := ha (0x3600, 0x38d0) (by simp)
    have := hne a.toNat a.isLt (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega)
    simpa using this
  have hf : fetch image u = some (.base .ECALL) := by rw [CodeAt.fetch_at hc 59 0x00000073#32 rfl u hupc, decode_ecall]
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by rw [hur .x10 (by decide), h10]
  have u11 : u.getReg .x11 = 64#64 := by rw [hur .x11 (by decide), h.h11]
  have u12 : u.getReg .x12 = ADDR_HOUT := by rw [hur .x12 (by decide), h.h12]
  have eN : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8)).toNat = pairA (foldIx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ ADDR_HOUT 1 u10 u11 u12 le_rfl (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (by decide) (by decide)
  have hq : hashInput u = wireFold l tree lf c st x P := by
    unfold wireFold wireCircuit
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ u10 u11 (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA]; omega)
    have hk : ∀ a, a < 2 ^ 63 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => hne a (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
    rw [hP] at b0 b2 b3 b4 b5
    intro j hj
    rw [← BitVec.ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos rfl, ← fold_hdr]
      rw [← b0, ← h.node.2.2, ← h.h13]
      have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (foldIx l c st)) := by
        rw [h10]; generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide
      simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, e8, h10]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp
    · exact (hk (pairA (foldIx l c st) + 16) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b1
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · exact (hk (pairA (foldIx l c st) + 40) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b2
    · exact (hk (pairA (foldIx l c st) + 48) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b3
    · exact (hk (pairA (foldIx l c st) + 56) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b4
    · exact (hk (pairA (foldIx l c st) + 64) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b5
  have hhash := SimRun.of_hash hf (by rw [hur .x5 (by decide), h.h5]) hv hq
  refine ((SimRun.steps_then hst1 hhash).then_steps_var (M := 15) ?_).conseq (by decide) fun t a k hp _ => hp
  rintro _ ans k ⟨k', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [u12] at hw
  have hwo : ∀ a : Word, a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat → (writeHash u ans).getMem a = u.getMem a := fun a ha => by
    apply writeHash_getMem_ne u ans a <;> (rw [u12]; rintro rfl; revert ha; decide)
  obtain ⟨t, k, cy, hk, hcy, hst2, hL, hpt, hrt, hmt⟩ := fold_post hc l tree lf c st n es ans hl hcA hcL hst (writeHash u ans) (by rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl)
    (by rw [writeHash_getReg, hur .x5 (by decide), h.h5]) (by rw [writeHash_getReg, hur .x7 (by decide), h.h7]) (by rw [writeHash_getReg, u10]) (by rw [writeHash_getReg, u11])
    (by rw [writeHash_getReg, u12]) (by rw [writeHash_getReg, hur .x13 (by decide), h.h13]) (by rw [writeHash_getReg, hur .x14 (by decide), h.h14])
    (by rw [writeHash_getReg, hur .x15 (by decide), h.h15]) (by rw [writeHash_getReg, hur .x16 (by decide), h.h16]) (by rw [writeHash_getReg, hur .x17 (by decide), h.h17])
    hw.1 hw.2.1 hw.2.2.1
    (fun q hq => (h.blk q hq).frame fun d hd => by
      have e : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
      rw [hwo _ (by rw [e]; simp only [pairA]; omega)]
      exact hne _ (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega))
  refine ⟨k, cy, t, hk, hst2, hL, hpt, ?_, fun a ha => ?_, ?_⟩
  · exact hur.trans ((writeHash_regsPreserved lpClob u ans).trans hrt (fun _ h => h) (fun _ h => h)) (by decide) (fun _ h => h)
  · have h1 := ha (0x1000, 0x1060) (by simp)
    rw [hmt, hwo a (by omega), hmo a ha]
  · simp only [Cost, ExecCost.add, wireFold, wireCircuit, mkQuery_blocks, rfPreS.res]; omega

private theorem fold_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (l tree lf c : Nat) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) :
    ∀ (n st : Nat) (x : Node) (s : MachineState), st + n ≤ htW l - 1 → s.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 75 else 52) → LoopSt s l tree lf c st n x es →
      SimRun image s (foldChainM l tree lf c es st n x) (23 * n) fun t y k =>
        NodeRegs t .x28 .x29 .x30 y ∧ (∀ p < foldM l, PB t tree es p) ∧ t.pc = b + BitVec.ofNat 64 (4 * 75) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k (25 * n) n := by
  intro n
  induction n with
  | zero =>
    intro st x s _ hpc h
    refine (SimRun.of_steps_val x (Steps.refl s)).conseq (by omega) ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.node, h.blk, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [Cost]⟩
  | succ n ih =>
    intro st x s hst hpc h
    rw [if_neg (by omega)] at hpc
    refine ((fold_step hc l tree lf c st n x es hl hcA hcL hst s hpc h).bind fun u ans k hu _ => ih (st + 1) (chainNodeOf ans) u (by omega) hu.2.1 hu.1).conseq (by omega) ?_
    rintro t y k ⟨u, ans, k1, k2, ⟨-, -, hr1, hm1, hk1⟩, -, ⟨hn, hb, hp, hr2, hm2, hk2⟩, -, rfl⟩ _
    refine ⟨hn, hb, hp, hr1.trans hr2 (fun _ h => h) (fun _ h => h), hm1.trans hm2, ?_⟩
    simp only [Cost, ExecCost.add] at *; constructor
    · have := hk1.1; have := hk2.1; rw [Nat.mul_add]; omega
    · omega

/-! ### `run_fold` -/

private theorem hdr_toNat (K l lf c : Nat) : (packHdr0 0 K l lf c 0 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 := by
  unfold packHdr0
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_chain (K l lf c : Nat) (hc : c < 32) : (packHdr0 0 K l lf c 0 0 >>> 28 : Word) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_layer (K l lf c : Nat) : ((packHdr0 0 K l lf c 0 0 >>> 12) &&& 1#64 : Word) = BitVec.ofNat 64 (l % 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem rf_head {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (s : MachineState) (l lf c : Nat) (hl : l < 4) (hcL : c < 32) (hpc : s.pc = b)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = b + BitVec.ofNat 64 (4 * if c < foldA l then 79 else 5) ∧ RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧ u.getReg .x7 = BitVec.ofNat 64 (foldA l) := by
  have hN := foNat l hl
  have hst := symRun_reloc rfHeadS (by rfl) (show CodeAt image b rfHead by simpa [rfHead] using CodeAt.sub hc 0 5 (by decide)) s hpc (by simp [Result.obligs, rfHeadS.res, Oblig.all])
  have e5 := hdr_chain KIND_F_HT l lf c hcL
  have e6 := hdr_layer KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 18#64 : Word) = BitVec.ofNat 64 (foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rfHeadS.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 18#64) then _ else _) + _ = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < foldA l
    · simp only [if_pos h]; exact bv_reloc_eq b _ _ rfl
    · simp only [if_neg h]; exact bv_reloc_eq b _ _ rfl
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 18#64) e6).trans e7

/-- To word 28, with the pair blocks in place. -/
private theorem rf_pairs {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (s : MachineState) (l tree c : Nat) (es : List Node) (hl : l < 4) (hcL : c < 32) (hes : es.length = foldA l)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 5)) (h5 : s.getReg .x5 = BitVec.ofNat 64 c) (h6 : s.getReg .x6 = BitVec.ofNat 64 (l % 2)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (foldA l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree) (hE : if c = foldA l then EndsIn s l es else PairBlk s l tree es) :
    ∃ u k, k + 43 ≤ foldC l c ∧ Steps image s k k u ∧ u.pc = b + BitVec.ofNat 64 (4 * 28) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u ∧ MemEqOutside foldRng s u ∧ ∀ p < foldM l, PB u tree es p := by
  have hN := foNat l hl
  have hst := symRun_reloc rfSelS (by rfl) (show CodeAt image _ rfSel by simpa [rfSel] using CodeAt.sub hc 5 1 (by decide)) s hpc (by simp [Result.obligs, rfSelS.res, Oblig.all])
  set u := rfSelS.res.st.toState s (rfSelS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h : c = foldA l
  · rw [if_pos h] at hE
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, h, CmpOp.eval, bne_self_eq_false, Bool.false_eq_true, if_false]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc rfIniS (by rfl) (show CodeAt image _ rfIni by simpa [rfIni] using CodeAt.sub hc 6 5 (by decide)) u hupc (by simp [Result.obligs, rfIniS.res, Oblig.all])
    set v := rfIniS.res.st.toState u (rfIniS.res.pc.eval u + ((b + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hv
    have hvr : RegsPreserved [.x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
    have hvm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    obtain ⟨t, hst3, hpb, hr, hme, hpt⟩ := pair_loop hc tree (foldM l) es (by omega) (by omega) (foldM l - 1) 0 v (by omega)
      (by simp only [hv, SymState.toState_pc, rfIniS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval]; rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval])
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x6 (by decide), h6]
          clear * - hl; interval_cases l <;> decide)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x24 (by decide), hE.hi, pow_zero, Nat.div_one])
      (by rw [hvr .x14 (by decide), hur .x14 (by decide), h14])
      (fun i hi => by rw [hvm, hum, hvm, hum]; exact hE.mem i hi)
    refine ⟨t, 1 + 5 + 17 * (foldM l - 1 + 1), by rw [foldC, if_pos h]; omega, (hst.trans hst2).trans hst3, hpt, ?_, fun a ha => ?_, fun p hp => hpb p (by omega) hp⟩
    · exact (hur.trans hvr (c := [.x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans hr (by decide) (by decide)
    · have h1 := ha (0x3600, 0x38d0) (by simp)
      rw [hme a (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; exact h1), hvm, hum]
  · rw [if_neg h] at hE
    have hne : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 (foldA l) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
    refine ⟨u, 1, by rw [foldC, if_neg h], hst, ?_, hur.mono (by decide), fun a _ => hum a, fun p hp => PB.frame (hE p hp) fun d _ => hum _⟩
    simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl

private theorem rfSet_ptr (l c st : Nat) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st ≤ htW l - 2) :
    (rv64_remu ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 - BitVec.ofNat 64 st) (BitVec.ofNat 64 (l % 2) + 9#64) * 72#64 + 13832#64 : Word) =
      BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by
  have hN := foNat l hl
  have hc22 : c < 22 := by omega
  have e1 : ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 : Word) = BitVec.ofNat 64 (3 * c + 34) := by
    clear * - hc22; interval_cases c <;> decide
  have e2 : (BitVec.ofNat 64 (l % 2) + 9#64 : Word) = BitVec.ofNat 64 (foldM l) := by
    clear * - hl; interval_cases l <;> decide
  have e3 : rv64_remu (BitVec.ofNat 64 (3 * c + 34 - st)) (BitVec.ofNat 64 (foldM l)) = BitVec.ofNat 64 (foldIx l c st) := by
    have hne : BitVec.ofNat 64 (foldM l) ≠ 0#64 := by
      clear * - hl; interval_cases l <;> decide
    have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    unfold foldIx
    rcases hN with ⟨hL, hA, hM, hW, _⟩ | ⟨hL, hA, hM, hW, _⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [hW] at hst ⊢; rw [hM]; interval_cases c <;> omega)
  rw [e1, e2, bv_ofNat_sub (by omega) (by omega), e3, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, show (13832#64 : Word) = BitVec.ofNat 64 13832 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; unfold pairA; ring

theorem runFoldHigh_of {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) : RunFoldHigh image b := by
  intro s l tree lf c st n x es hpc hl hcA hcL hst hes ha hE
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, u5, u6, u7⟩ := rf_head hc s l lf c hl (by omega) hpc ha.hdr
  rw [if_neg (by omega)] at hupc
  obtain ⟨v, k, hk, hst2, hvpc, hvr, hvm, hvb⟩ := rf_pairs hc u l tree c es hl (by omega) hes hupc u5 u6 u7 (by rw [hur .x14 (by decide), ha.tree]) (by
    split_ifs at hE ⊢
    · exact ⟨fun i hi => by rw [hum, hum]; exact hE.mem i hi, by rw [hur .x24 (by decide)]; exact hE.hi⟩
    · exact fun p hp => PB.frame (hE p hp) fun d _ => hum _)
  have hsv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s v := hur.trans hvr (by decide) (by decide)
  have hmv : MemEqOutside foldRng s v := fun a ha => by rw [hvm a ha, hum]
  have v5 : v.getReg .x5 = BitVec.ofNat 64 c := by rw [hvr .x5 (by decide), u5]
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hvr .x6 (by decide), u6]
  have hst3 := symRun_reloc rfBeqS (by rfl) (show CodeAt image _ rfBeq by simpa [rfBeq] using CodeAt.sub hc 28 1 (by decide)) v hvpc (by simp [Result.obligs, rfBeqS.res, Oblig.all])
  set w := rfBeqS.res.st.toState v (rfBeqS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hw
  have hwr : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have hwm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hsw : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s w := hsv.trans hwr (fun _ h => h) (by decide)
  have hmw : MemEqOutside foldRng s w := fun a ha => by rw [hwm, hmv a ha]
  by_cases h0 : n = 0
  · subst h0
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 78) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
    refine (SimRun.of_steps_val x (((hst1.trans hst2).trans hst3).trans (Steps.of_ret hc 78 rfl w hwpc))).conseq (by simp only [rfBeqS.res]; omega) ?_
    rintro t y k' ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [MachineState.getMem_setPC, hwm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC, hsw .x10 (by decide)]; exact ha.node.1
    · rw [MachineState.getReg_setPC, hsw .x11 (by decide)]; exact ha.node.2.1
    · rw [MachineState.getReg_setPC, hsw .x12 (by decide)]; exact ha.node.2.2
    · change w.getReg .x1 &&& ~~~1#64 = _; rw [hsw .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact (hsw.mono (by decide)) r hr
    · rw [MachineState.getMem_setPC]; exact hmw a ha
    · simp only [Cost, rfBeqS.res]; omega
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 29) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval, beq_iff_eq, if_neg hne]; exact bv_reloc_off b _ _ _ rfl
    have hst4 := symRun_reloc rfSetS (by rfl) (show CodeAt image _ rfSet by simpa [rfSet] using CodeAt.sub hc 29 23 (by decide)) w hwpc (by simp [Result.obligs, rfSetS.res, Oblig.all])
    set z := rfSetS.res.st.toState w (rfSetS.res.pc.eval w + ((b + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hz
    have hzr : RegsPreserved leafClob w z := SymState.regsPreserved rfl w _
    have hzm : ∀ a, z.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have w5 : w.getReg .x5 = BitVec.ofNat 64 c := by rw [hwr .x5 (by decide), v5]
    have w6 : w.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hwr .x6 (by decide), v6]
    have w15 : w.getReg .x15 = BitVec.ofNat 64 st := by rw [hsw .x15 (by decide), ha.st]
    have hL : LoopSt z l tree lf c st n x es := by
      refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [hzm, hwm]⟩ <;>
        simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
      · rfl
      · exact rfSet_ptr l c st hl hcA hcL (by omega)
      · rw [hsw .x13 (by decide), ha.hdr]; exact packHdr0_or_step KIND_F_HT l lf c st (by omega)
      · clear * - hl; interval_cases l <;> decide
      · rw [hsw .x16 (by decide), ha.n]
      · rw [hsw .x10 (by decide)]; exact ha.node.1
      · rw [hsw .x11 (by decide)]; exact ha.node.2.1
      · rw [hsw .x12 (by decide)]; exact ha.node.2.2
    have hrun := fold_loop hc l tree lf c es hl hcA hcL n st x z hst (by
      rw [if_neg h0]; simp only [hz, SymState.toState_pc, rfSetS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl) hL
    refine ((SimRun.steps_then (((hst1.trans hst2).trans hst3).trans hst4) hrun).then_steps_var (M := 4) (Q := fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldC l c + 25 * n) n) ?_).conseq
      (by simp only [rfBeqS.res, rfSetS.res]; omega) fun t a k hp _ => hp
    rintro t y _ ⟨k', ⟨tn, tb, tpc, tr, tm, tk⟩, -, rfl⟩ -
    have hst5 := symRun_reloc rfFinS (by rfl) (show CodeAt image _ rfFin by simpa [rfFin] using CodeAt.sub hc 75 3 (by decide)) t tpc (by simp [Result.obligs, rfFinS.res, Oblig.all])
    set f := rfFinS.res.st.toState t (rfFinS.res.pc.eval t + ((b + BitVec.ofNat 64 (4 * 75)) - 0x1000#64)) with hf
    have hfpc : f.pc = b + BitVec.ofNat 64 (4 * 78) := by
      simp only [hf, SymState.toState_pc, rfFinS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hfr : RegsPreserved [.x10, .x11, .x12] t f := SymState.regsPreserved rfl t _
    have hfm : ∀ a, f.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have hall : RegsPreserved leafClob s f :=
      ((hsw.trans hzr (c := leafClob) (by decide) (fun _ h => h)).trans tr (c := leafClob) (fun _ h => h) (by decide)).trans hfr (fun _ h => h) (by decide)
    refine ⟨4, 4, _, le_rfl, hst5.trans (Steps.of_ret hc 78 rfl f hfpc), ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (tb p hp) fun d _ => by rw [MachineState.getMem_setPC, hfm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.2.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.2.2
    · change f.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hall r hr
    · rw [MachineState.getMem_setPC, hfm, tm a ha, hzm, hmw a ha]
    · simp only [Cost, ExecCost.add, rfBeqS.res, rfSetS.res, Nat.zero_add, Nat.add_zero] at tk ⊢; omega

/-- An ordinary chain. -/
theorem runFoldLow_of {image : Image} {b rc : Word} (h : FoldAt image b rc) : RunFoldLow image b := by
  intro s l tree lf c st n x hpc hl hcA hst ha
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head h.fold s l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hcA] at hupc
  obtain ⟨v, hst2, hvpc, hvr, hvm⟩ := foldGo_of h u hupc
  have hsv : RegsPreserved [.x5, .x6, .x7] s v := fun r hr => by rw [hvr, hur r hr]
  have hrun := runChain_spec h.chain v hvpc KIND_F_HT l lf c tree st n false x hst (by rw [hsv .x10 (by decide)]; exact ha.node.1) (by rw [hsv .x11 (by decide)]; exact ha.node.2.1)
    (by rw [hsv .x12 (by decide)]; exact ha.node.2.2) (by rw [hsv .x13 (by decide), ha.hdr]) (by rw [hsv .x14 (by decide), ha.tree]) (by rw [hsv .x15 (by decide), ha.st])
    (by rw [hsv .x16 (by decide), ha.n]) (by rw [hsv .x17 (by decide), ha.z]; rfl)
  rw [chainIdeal_eq_htChainM] at hrun
  refine (SimRun.steps_then (hst1.trans hst2) hrun).conseq (by omega) ?_
  rintro t y _ ⟨k, ⟨tpc, t0, t1, t2, tr, tm, -, tcy, tb, -⟩, -, rfl⟩ -
  refine ⟨⟨t0, t1, t2⟩, ⟨by rw [tpc, hsv .x1 (by decide)], hsv.trans tr (by decide) (by decide), fun a ha => by rw [tm a ha, hvm, hum]⟩, ?_⟩
  simp only [Cost, ExecCost.add, tb, Nat.zero_add]
  have e : (21 + ORACLE_QUERY_RISCV_CYCLES) * n = 21 * n + ORACLE_QUERY_RISCV_CYCLES * n := by ring
  rw [e] at tcy
  generalize ORACLE_QUERY_RISCV_CYCLES * n = q at *
  omega

end ShrincsGolfCandidate.S2769.Machine
