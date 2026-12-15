import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Ring
import ShrincsGolfCandidate.S2795.Machine.Defs
import ShrincsGolfCandidate.Match.Machine.VmSafe
import Mathlib.Data.Nat.Log

section E1SrSort

/-!
# Tree search: the sort of `ms_twins`, without the machine

Lists of entry numbers, compared by a key. `Runs key w l`: the runs of length `w` of `l` are sorted. A pass of the bottom-up sort turns `Runs key w` into
`Runs key (2 w)`. `tw key l j`: `j` has an equal neighbour in `l`. In a sorted list without repeats that means: another number has the same key (`tw_iff`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

/-- `l` is sorted by `key`. -/
def Srt (key : Nat → Nat) (l : List Nat) : Prop := l.Pairwise fun x y => key x ≤ key y

/-- The merge of the program: the left head, unless the right one is smaller. -/
abbrev mrg (key : Nat → Nat) (l r : List Nat) : List Nat := List.merge l r fun x y => decide (key x ≤ key y)

theorem mrg_nil_left (key : Nat → Nat) (r : List Nat) : mrg key [] r = r := by simp [mrg]
theorem mrg_nil_right (key : Nat → Nat) (l : List Nat) : mrg key l [] = l := by simp [mrg]
theorem mrg_cons (key : Nat → Nat) (x y : Nat) (l r : List Nat) :
    mrg key (x :: l) (y :: r) = if key x ≤ key y then x :: mrg key l (y :: r) else y :: mrg key (x :: l) r := by
  simp [mrg, List.cons_merge_cons]

theorem mrg_perm (key : Nat → Nat) (l r : List Nat) : (mrg key l r).Perm (l ++ r) := List.merge_perm_append _
theorem mrg_length (key : Nat → Nat) (l r : List Nat) : (mrg key l r).length = l.length + r.length := by
  rw [(mrg_perm key l r).length_eq, List.length_append]

theorem mrg_srt {key : Nat → Nat} {l r : List Nat} (hl : Srt key l) (hr : Srt key r) : Srt key (mrg key l r) := by
  have h := List.pairwise_merge (le := fun x y => decide (key x ≤ key y)) (fun a b c => by simp; omega) (fun a b => by simp; omega) l r
    (by simpa [Srt] using hl) (by simpa [Srt] using hr)
  simpa [Srt] using h

/-- Every run of length `w` is sorted. -/
def Runs (key : Nat → Nat) (w : Nat) (l : List Nat) : Prop := ∀ k, Srt key ((l.drop (k * w)).take w)

theorem runs_one (key : Nat → Nat) (l : List Nat) : Runs key 1 l := fun k => by
  rcases h : l.drop (k * 1) with _ | ⟨x, t⟩ <;> simp [Srt]

theorem Runs.srt {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) (hw : l.length ≤ w) : Srt key l := by
  simpa [List.take_of_length_le hw] using h 0

theorem Runs.fst {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) : Srt key (l.take w) := by simpa using h 0
theorem Runs.snd {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) : Srt key ((l.drop w).take w) := by simpa using h 1
theorem Runs.rest {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) : Runs key w (l.drop (2 * w)) := fun k => by
  have := h (k + 2)
  rwa [List.drop_drop, show 2 * w + k * w = (k + 2) * w by ring]

/-- One merged run in front: full, or the last one. -/
theorem Runs.cons {key : Nat → Nat} {w : Nat} {m r : List Nat} (hm : Srt key m) (hr : Runs key w r) (h : m.length = w ∨ m.length ≤ w ∧ r = []) :
    Runs key w (m ++ r) := fun k => by
  rcases h with h | ⟨h, rfl⟩
  · cases k with
    | zero => simpa [← h] using hm
    | succ k =>
      have e : (m ++ r).drop ((k + 1) * w) = r.drop (k * w) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [h, Nat.add_mul]; omega), h, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]; rfl
      rw [e]; exact hr k
  · rw [List.append_nil]
    exact hm.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

/-! ### Twins -/

/-- `j` has an equal neighbour in `l`. -/
def tw (key : Nat → Nat) : List Nat → Nat → Prop
  | x :: y :: r, j => (key x = key y ∧ (j = x ∨ j = y)) ∨ tw key (y :: r) j
  | _, _ => False

instance decTw (key : Nat → Nat) : ∀ l j, Decidable (tw key l j)
  | [], _ => isFalse id
  | [_], _ => isFalse id
  | x :: y :: r, j => by
      have := decTw key (y :: r) j
      unfold tw; infer_instance

theorem tw_mem {key : Nat → Nat} : ∀ {l : List Nat} {j : Nat}, tw key l j → j ∈ l
  | [], _, h => h.elim
  | [_], _, h => h.elim
  | x :: y :: r, j, h => by
      rcases h with ⟨-, rfl | rfl⟩ | h
      · simp
      · simp
      · exact List.mem_cons_of_mem _ (tw_mem h)

/-- **A mark exactly where a value occurs twice.** -/
theorem tw_iff {key : Nat → Nat} : ∀ {l : List Nat}, Srt key l → l.Nodup → ∀ j, tw key l j ↔ j ∈ l ∧ ∃ i ∈ l, i ≠ j ∧ key i = key j
  | [], _, _, j => by simp [tw]
  | [x], _, _, j => by
      simp only [tw, List.mem_singleton, false_iff]
      rintro ⟨rfl, i, rfl, h, -⟩; exact h rfl
  | x :: y :: r, hs, hn, j => by
      have hs' := List.pairwise_cons.mp hs
      have hn' := List.nodup_cons.mp hn
      have ih := tw_iff hs'.2 hn'.2 j
      have hxy : x ≠ y := fun h => hn'.1 (by simp [h])
      -- an entry with the key of `x` forces `y` to have it too
      have hy : ∀ i ∈ y :: r, key i = key x → key y = key x := fun i hi h => by
        have h1 := hs'.1 y (by simp)
        have h2 : key y ≤ key i := by
          rcases List.mem_cons.mp hi with rfl | hi
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs'.2).1 i hi
        omega
      unfold tw
      constructor
      · rintro (⟨h, rfl | rfl⟩ | h)
        · exact ⟨by simp, y, by simp, hxy.symm, h.symm⟩
        · exact ⟨by simp, x, by simp, hxy, h⟩
        · obtain ⟨h1, i, hi, h2, h3⟩ := ih.mp h
          exact ⟨List.mem_cons_of_mem _ h1, i, List.mem_cons_of_mem _ hi, h2, h3⟩
      · rintro ⟨hj, i, hi, hne, hk⟩
        rcases List.mem_cons.mp hj with rfl | hj2
        · have hi' : i ∈ y :: r := (List.mem_cons.mp hi).resolve_left hne
          exact Or.inl ⟨(hy i hi' hk).symm, Or.inl rfl⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · by_cases h : j = y
            · exact Or.inl ⟨by rw [hk, h], Or.inr h⟩
            · exact Or.inr (ih.mpr ⟨hj2, y, by simp, fun e => h e.symm, (hy j hj2 hk.symm).trans hk⟩)
          · exact Or.inr (ih.mpr ⟨hj2, i, hi, hne, hk⟩)

/-- Another of the numbers below `n` has the key of `j`. -/
def Dup (key : Nat → Nat) (n j : Nat) : Prop := ∃ i < n, i ≠ j ∧ key i = key j

instance (key : Nat → Nat) (n j : Nat) : Decidable (Dup key n j) := by unfold Dup; infer_instance

theorem tw_iff_dup {key : Nat → Nat} {n : Nat} {l : List Nat} (hp : l.Perm (List.range n)) (hs : Srt key l) (j : Nat) :
    tw key l j ↔ j < n ∧ Dup key n j := by
  rw [tw_iff hs (hp.nodup_iff.mpr List.nodup_range)]
  simp only [hp.mem_iff, List.mem_range, Dup]

/-- The same in the words of `SearchP.loneP`: the value of `j` does not occur exactly once. -/
theorem dup_iff_count {α : Type} [DecidableEq α] {key : Nat → Nat} {vs : List α} (hk : ∀ i (hi : i < vs.length) j (hj : j < vs.length), key i = key j ↔ vs[i] = vs[j])
    {j : Nat} (hj : j < vs.length) : Dup key vs.length j ↔ vs.count vs[j] ≠ 1 := by
  have h1 : 1 ≤ vs.count vs[j] := List.count_pos_iff.mpr (List.getElem_mem hj)
  have h2 : 2 ≤ vs.count vs[j] ↔ Dup key vs.length j := by
    rw [← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      simp only [List.get_eq_getElem] at ha hb
      by_cases h : a.1 = j
      · exact ⟨b.1, b.2, fun e => by have : a.1 < b.1 := hab; omega, (hk _ b.2 _ hj).mpr hb.symm⟩
      · exact ⟨a.1, a.2, h, (hk _ a.2 _ hj).mpr ha.symm⟩
    · rintro ⟨i, hi, hne, hkk⟩
      have e := (hk i hi j hj).mp hkk
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact ⟨⟨i, hi⟩, ⟨j, hj⟩, h, e.symm, rfl⟩
      · exact ⟨⟨j, hj⟩, ⟨i, hi⟩, h, rfl, e.symm⟩
  rw [← h2]; omega

/-- Some value occurs twice: the list of values is not `Nodup` (`PSt.twins`). -/
theorem exists_dup_iff {α : Type} [DecidableEq α] {key : Nat → Nat} {vs : List α} (hk : ∀ i (hi : i < vs.length) j (hj : j < vs.length), key i = key j ↔ vs[i] = vs[j]) :
    (∃ j < vs.length, Dup key vs.length j) ↔ ¬ vs.Nodup := by
  constructor
  · rintro ⟨j, hj, i, hi, hne, h⟩ hn
    exact hne ((hn.getElem_inj_iff).mp ((hk i hi j hj).mp h))
  · intro h
    by_contra hc
    apply h
    rw [List.nodup_iff_injective_get]
    intro a b hab
    by_contra hne
    exact hc ⟨b.1, b.2, a.1, a.2, fun e => hne (Fin.ext e), (hk _ a.2 _ b.2).mpr hab⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrSort

section E1SrBase

/-!
# Tree search `ms_search` (`match.s`): proof plan and shared predicates

**Goal.** For every table `T` of a tree, `ms_search` simulates `SearchP.searchP`: same hash calls in the same order, same result (a0 = 1 and the chosen tree in
the heap, or a0 = 0), within the own cycles counted by `bound.py`.

**Memory** (node `i` of the heap, 1 = root; depth `d` has row `d` of the table)
* state of `i`, 4 words at `MS_STATE + 32 i`: entries, half-steps made, last read entry, waiting partner + 1 (0: none). Second phase: word 1 = length of the complete list;
* entry `j` of `i`, 3 words at `ebase i + 24 j`: value, value, then four 16-bit fields: left index, right index, `nx` (next + 1 in its bucket), `us` (next + 1
  among the usable entries; a twin has bit 48);
* bucket `x` of `i`, 1 word: first + 1 (low half), last + 1 (high half). Lazy buckets (`nx`) and usable buckets (`us`) are two separate tables;
* `MS_ES`: indices of the used entries. `MS_HL`, `MS_HN`: complete list by left index. `MS_MARK`: known pairs of one left entry. `MS_SA`, `MS_SB`: sort arrays.

**Shared predicates**
* `EntAt s eb j e w`: entry `j` at base `eb` has value `e.v` and last word `w`, with `w % 2^32 = e.li + 2^16 e.ri`;
* `Chain f s eb l`: the field at bit `f` (32 or 48) of the entries in `l` leads through `l` in order and ends with 0. `Bkt f s a eb l`: the bucket word at `a` holds
  first and last of `l`;
* `LazyAt T s i st` for `st : PSt`: entries, counters, the buckets of the entries that the parent has read, and the waiting pairs `q` (the chain from word 3);
  then the same for both children;
* `DoneAt T s i es nF us`: entries `es`, complete length `nF`, and the usable list `us` in the usable buckets of `i`.

**Parts and loop invariants**
1. `ms_twins`. `SrSort` (pure), `SrSortBlk` (blocks), `SrSortRun` (loops). `so_step`: the rest of the output is the merge of the rests of two runs. `so_run`:
   output so far is a permutation with sorted runs of length `2 w`. `so_pass`: `Runs key w` of a permutation, the arrays swapped. `so_twin`: marks of a suffix.
2. Chains. `ms_link` = append to a `Bkt`; walk = `Chain` tail; `ms_base`, `ms_kids`, `ms_append`, `ms_pair`, `ms_next_pair` without its hash, `ms_read`
   (`newP` = the chain of the sibling bucket), `ms_mark` (loop over `MS_HN`).
3. Hash. `ms_hjoin` = `askP`, `ms_htip` = `tipP`, over `hash_merge_m` and `hout_nodem`.
4. Lazy phase. No stack: a node that has made an entry goes on as its parent (`ms_read` halves s0). So the statement is about `m1_look`, by induction on the tree:
   from `m1_look` at node `i` with `LazyAt i`, `SimRun` of `fillP` ends at `m1_pair` of `i` with a waiting pair, or at `m2_start`, with `LazyAt` of the new state.
   Nodes outside `i` unchanged, except that a failed node may stop anywhere below.
5. Second phase at one node. `m2_more` = `moreP`; `m2_x`, `m2_y` = `useP` over `pairsP` (invariant: rest of the left chain, rest of the right chain, `MS_ES` holds
   `out`); `ms_twins` and `m2_use` = `loneP`. Then the walk over the tree: from `m2_down` at `i` to `m2_next` at `i` is `batchP`, by induction on the tree.
6. Frame: `ms_search` entry, clearing loops, `m1_found` (twins of all nodes), `m2_root`, `ms_pick` (parents before children), `ms_ret`.

**Parallel work.** After 1 and 2: prover A takes 3 and 4, prover B takes 5, prover C takes 6. They meet in two statements about the same `LazyAt` and `DoneAt`:
* A to C and B: `SimRun` from `m1_look` at the root with `LazyAt 1 (init)` to `fillP ..`, ending at `m1_found` or `m2_start` with `LazyAt` of both children;
* B to C: `SimRun` from `m2_down` at node `i` with `LazyAt i st` to `batchP c tr k i st`, ending at `m2_next` with `DoneAt i`, children included.
B needs `ms_hjoin` and `ms_htip` only as statements, so A states part 3 first.

All statements are for any image and any base address with `CodeAt image base CODE`. The addresses in `lui` and the targets of calls come with the final images.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

/-- `ms_twins` from `slli a2,s9,3` to its return. Labels: `so_fill` 4, `so_pass` 9, `so_run` 11, `so_mid` 14, `so_end` 17, `so_step` 24, `so_left` 35, `so_right` 38,
`so_put` 40, `so_sorted` 48, `so_twin` 53, `so_ret` 71. -/
def CODE_sort : List (BitVec 32) := [
  0x003c9613#32, 0x10060c63#32, 0x00050293#32, 0x00c50333#32, 0x00d2b023#32, 0x01868693#32, 0x00828293#32, 0xfe62eae3#32, 0x00800713#32, 0x08c77e63#32, 0x00000293#32, 0x00e287b3#32,
  0x00c7e463#32, 0x00060793#32, 0x00e78833#32, 0x00c86463#32, 0x00060813#32, 0x00550333#32, 0x00558e33#32, 0x00080293#32, 0x010586b3#32, 0x00f503b3#32, 0x00038793#32, 0x01050833#32,
  0x00033e83#32, 0x0003bf03#32, 0x02f37863#32, 0x0303f063#32, 0x000eb883#32, 0x000f3f83#32, 0x01f8ea63#32, 0x01f89e63#32, 0x008eb883#32, 0x008f3f83#32, 0x011fe863#32, 0x01de3023#32,
  0x00830313#32, 0x00c0006f#32, 0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xfade6ee3#32, 0xf8c2e2e3#32, 0x00050293#32, 0x00058513#32, 0x00028593#32, 0x00171713#32, 0xf69ff06f#32,
  0x00000893#32, 0x00c50633#32, 0xff860613#32, 0x00100f93#32, 0x030f9f93#32, 0x04c57463#32, 0x00053e83#32, 0x00853f03#32, 0x00850513#32, 0x000eb283#32, 0x000f3303#32, 0xfe6294e3#32,
  0x008eb283#32, 0x008f3303#32, 0xfc629ee3#32, 0x00100893#32, 0x010eb283#32, 0x01f2e2b3#32, 0x005eb823#32, 0x010f3283#32, 0x01f2e2b3#32, 0x005f3823#32, 0xfbdff06f#32, 0x00008067#32]

/-- Address of instruction `i` of a routine at `b`. -/
abbrev ad (b : Word) (i : Nat) : Word := b + BitVec.ofNat 64 (4 * i)

/-- The words at `a`, `a + 8`, .. are the numbers `ps`. -/
def Arr (s : MachineState) (a : Nat) (ps : List Nat) : Prop := ∀ i (h : i < ps.length), s.getMem (BitVec.ofNat 64 (a + 8 * i)) = BitVec.ofNat 64 ps[i]

/-- Value of the 24-byte entry `j` at base `eb` as one number: word 0 first, as the sort compares. -/
def keyAt (s : MachineState) (eb j : Nat) : Nat :=
  (s.getMem (BitVec.ofNat 64 (eb + 24 * j))).toNat * 2 ^ 64 + (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8))).toNat

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBase

section E1SrSortBlk

/-! # Tree search: straight-line blocks of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000

abbrev ss (i n : Nat) : List (BitVec 32) := (CODE_sort.drop i).take n

namespace Compact
/-- `ms_twins` from `slli a2,s9,3` to its return. Labels: `so_fill` 4, `so_pass` 9, `so_run` 11, `so_mid` 14, `so_end` 17, `so_step` 24, `so_left` 35, `so_right` 38,
`so_put` 40, `so_sorted` 48, `so_twin` 51, `so_ret` 65. -/
def CODE_sort : List (BitVec 32) := [
  0x003c9613#32, 0x10060063#32, 0x00050293#32, 0x00c50333#32, 0x00d2b023#32, 0x01868693#32, 0x00828293#32, 0xfe62eae3#32, 0x00800713#32, 0x08c77e63#32, 0x00000293#32, 0x00e287b3#32,
  0x00c7e463#32, 0x00060793#32, 0x00e78833#32, 0x00c86463#32, 0x00060813#32, 0x00550333#32, 0x00558e33#32, 0x00080293#32, 0x010586b3#32, 0x00f503b3#32, 0x00038793#32, 0x01050833#32,
  0x00033e83#32, 0x0003bf03#32, 0x02f37863#32, 0x0303f063#32, 0x000eb883#32, 0x000f3f83#32, 0x01f8ea63#32, 0x01f89e63#32, 0x008eb883#32, 0x008f3f83#32, 0x011fe863#32, 0x01de3023#32,
  0x00830313#32, 0x00c0006f#32, 0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xfade6ee3#32, 0xf8c2e2e3#32, 0x00050293#32, 0x00058513#32, 0x00028593#32, 0x00171713#32, 0xf69ff06f#32,
  0x00000893#32, 0x00c50633#32, 0xff860613#32, 0x02c57c63#32, 0x00053e83#32, 0x00853f03#32, 0x00850513#32, 0x000eb283#32, 0x000f3303#32, 0xfe6294e3#32, 0x008eb283#32, 0x008f3303#32,
  0xfc629ee3#32, 0x00100893#32, 0x011e8b23#32, 0x011f0b23#32, 0xfcdff06f#32, 0x00008067#32]


end Compact

/-- Both versions have the same merge pass. -/
def SortBody (image : Image) (b : Word) : Prop :=
  CodeAt image b CODE_sort ∨ CodeAt image b Compact.CODE_sort

theorem SortBody.piece {image : Image} {b : Word} (hc : SortBody image b) (i n : Nat)
    (h : i+n ≤ CODE_sort.length ∧ i+n ≤ Compact.CODE_sort.length ∧ ss i n = (Compact.CODE_sort.drop i).take n) :
    CodeAt image (ad b i) (ss i n) := by
  rcases hc with h0 | h0
  · exact CodeAt.sub h0 i n h.1
  · rw [h.2.2]
    exact CodeAt.sub h0 i n h.2.1

shrincs_block bA := symRun {} (ss 0 2) 0x1000#64 9
shrincs_block bB := symRun {} (ss 2 2) 0x1000#64 2
shrincs_block bF := symRun {} (ss 4 4) 0x1000#64 9
shrincs_block bG := symRun {} (ss 8 1) 0x1000#64 1
shrincs_block bP := symRun {} (ss 9 1) 0x1000#64 9
shrincs_block bP2 := symRun {} (ss 10 1) 0x1000#64 1
shrincs_block bR1 := symRun {} (ss 11 2) 0x1000#64 9
shrincs_block bR2 := symRun {} (ss 13 1) 0x1000#64 1
shrincs_block bR3 := symRun {} (ss 14 2) 0x1000#64 9
shrincs_block bR4 := symRun {} (ss 16 1) 0x1000#64 1
shrincs_block bR5 := symRun {} (ss 17 7) 0x1000#64 7
shrincs_block bS1 := symRun {} (ss 24 3) 0x1000#64 9
shrincs_block bS2 := symRun {} (ss 27 1) 0x1000#64 9
shrincs_block bS3 := symRun {} (ss 28 3) 0x1000#64 9
shrincs_block bS4 := symRun {} (ss 31 1) 0x1000#64 9
shrincs_block bS5 := symRun {} (ss 32 3) 0x1000#64 9
shrincs_block bL := symRun {} (ss 35 3) 0x1000#64 3
shrincs_block bQ := symRun {} (ss 40 2) 0x1000#64 9
shrincs_block bRt := symRun {} (ss 38 4) 0x1000#64 9
shrincs_block bE := symRun {} (ss 42 1) 0x1000#64 9
shrincs_block bW := symRun {} (ss 43 5) 0x1000#64 5
shrincs_block bT0 := symRun {} (ss 48 5) 0x1000#64 5
shrincs_block bT1 := symRun {} (ss 53 1) 0x1000#64 9
shrincs_block bT2 := symRun {} (ss 54 6) 0x1000#64 9
shrincs_block bT3 := symRun {} (ss 60 3) 0x1000#64 9
shrincs_block bT4 := symRun { noAlias := true } (ss 63 8) 0x1000#64 8

variable {image : Image} {b : Word}

/-- `t` follows `s` after `n` cycles at instruction `p`; only the registers `cl` changed. -/
structure Stp (image : Image) (b : Word) (n p : Nat) (cl : List Reg) (s t : MachineState) : Prop where
  run : SafeSteps image s n n t
  pc : t.pc = ad b p
  regs : RegsPreserved cl s t

/-- The address is a word of memory. -/
abbrev Ok (a : Word) : Prop := safeAccessValid a 8 = true

theorem pcT {b off x y : Word} {c : Bool} {P : Prop} [Decidable P] {p q : Nat} (h : c = true ↔ P) (hx : off + (x - 0x1000#64) = BitVec.ofNat 64 (4 * p))
    (hy : off + (y - 0x1000#64) = BitVec.ofNat 64 (4 * q)) : (if c = true then x else y) + (b + off - 0x1000#64) = ad b (if P then p else q) := by
  by_cases hp : P
  · rw [if_pos (h.mpr hp), if_pos hp]; exact bv_reloc_off _ _ _ _ hx
  · rw [if_neg (fun e => hp (h.mp e)), if_neg hp]; exact bv_reloc_off _ _ _ _ hy

theorem pcF {b off x y : Word} {c : Bool} {P : Prop} [Decidable P] {p q : Nat} (h : c = true ↔ ¬ P) (hx : off + (x - 0x1000#64) = BitVec.ofNat 64 (4 * q))
    (hy : off + (y - 0x1000#64) = BitVec.ofNat 64 (4 * p)) : (if c = true then x else y) + (b + off - 0x1000#64) = ad b (if P then p else q) := by
  by_cases hp : P
  · rw [if_neg (fun e => h.mp e hp), if_pos hp]; exact bv_reloc_off _ _ _ _ hy
  · rw [if_pos (h.mpr hp), if_neg hp]; exact bv_reloc_off _ _ _ _ hx

theorem cU (x y : Word) : x.ult y = true ↔ x.toNat < y.toNat := by simp [BitVec.ult]
theorem cV (x y : Word) : (!x.ult y) = true ↔ ¬ x.toNat < y.toNat := by simp [BitVec.ult]
theorem cE (x y : Word) : (x == y) = true ↔ x = y := by simp
theorem cN (x y : Word) : (x != y) = true ↔ ¬ x = y := by simp
macro "sr_c" : tactic => `(tactic| first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)

theorem sA (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 0) :
    ∃ t, Stp image b 2 (if s.getReg .x25 <<< 3 = 0#64 then 71 else 2) [.x12] s t ∧
      t.getReg .x12 = s.getReg .x25 <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bA rfl (CodeAt.sub hc 0 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bA.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sB (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 2) :
    ∃ t, Stp image b 2 4 [.x5, .x6] s t ∧
      t.getReg .x5 = s.getReg .x10 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bB rfl (SortBody.piece hc 2 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bB.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sF (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 4) (h : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 4 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 4 else 8) [.x5, .x13] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      t.getReg .x13 = s.getReg .x13 + 24#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then s.getReg .x13 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bF rfl (SortBody.piece hc 4 4 (by decide)) s hpc (by simp only [Result.obligsSafe, bF.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bF.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bF.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sG (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 8) :
    ∃ t, Stp image b 1 9 [.x14] s t ∧
      t.getReg .x14 = 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bG rfl (SortBody.piece hc 8 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bG.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sP (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 9) :
    ∃ t, Stp image b 1 (if (s.getReg .x14).toNat < (s.getReg .x12).toNat then 10 else 48) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bP rfl (SortBody.piece hc 9 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sP2 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 10) :
    ∃ t, Stp image b 1 11 [.x5] s t ∧
      t.getReg .x5 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bP2 rfl (SortBody.piece hc 10 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR1 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 11) :
    ∃ t, Stp image b 2 (if (s.getReg .x5 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 14 else 13) [.x15] s t ∧
      t.getReg .x15 = s.getReg .x5 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR1 rfl (SortBody.piece hc 11 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR1.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sR2 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 13) :
    ∃ t, Stp image b 1 14 [.x15] s t ∧
      t.getReg .x15 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR2 rfl (SortBody.piece hc 13 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR3 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 14) :
    ∃ t, Stp image b 2 (if (s.getReg .x15 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 17 else 16) [.x16] s t ∧
      t.getReg .x16 = s.getReg .x15 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR3 rfl (SortBody.piece hc 14 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR3.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sR4 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 16) :
    ∃ t, Stp image b 1 17 [.x16] s t ∧
      t.getReg .x16 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR4 rfl (SortBody.piece hc 16 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR5 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 17) :
    ∃ t, Stp image b 7 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧
      t.getReg .x5 = s.getReg .x16 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x5 ∧
      t.getReg .x7 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x13 = s.getReg .x11 + s.getReg .x16 ∧
      t.getReg .x15 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x10 + s.getReg .x16 ∧
      t.getReg .x28 = s.getReg .x11 + s.getReg .x5 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR5 rfl (SortBody.piece hc 17 7 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sS1 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 24) (h1 : Ok (s.getReg .x6)) (h2 : Ok (s.getReg .x7)) :
    ∃ t, Stp image b 3 (if (s.getReg .x6).toNat < (s.getReg .x15).toNat then 27 else 38) [.x29, .x30] s t ∧
      t.getReg .x29 = s.getMem (s.getReg .x6) ∧
      t.getReg .x30 = s.getMem (s.getReg .x7) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS1 rfl (SortBody.piece hc 24 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bS1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS1.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sS2 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, Stp image b 1 (if (s.getReg .x7).toNat < (s.getReg .x16).toNat then 28 else 35) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS2 rfl (SortBody.piece hc 27 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sS3 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 28) (h1 : Ok (s.getReg .x29)) (h2 : Ok (s.getReg .x30)) :
    ∃ t, Stp image b 3 (if (s.getMem (s.getReg .x29)).toNat < (s.getMem (s.getReg .x30)).toNat then 35 else 31) [.x17, .x31] s t ∧
      t.getReg .x17 = s.getMem (s.getReg .x29) ∧
      t.getReg .x31 = s.getMem (s.getReg .x30) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS3 rfl (SortBody.piece hc 28 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bS3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS3.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sS4 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 31) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = s.getReg .x31 then 32 else 38) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS4 rfl (SortBody.piece hc 31 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS4.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sS5 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 32) (h1 : Ok (s.getReg .x29 + 8#64)) (h2 : Ok (s.getReg .x30 + 8#64)) :
    ∃ t, Stp image b 3 (if (s.getMem (s.getReg .x30 + 8#64)).toNat < (s.getMem (s.getReg .x29 + 8#64)).toNat then 38 else 35) [.x17, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS5 rfl (SortBody.piece hc 32 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bS5.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS5.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sL (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 35) (h : Ok (s.getReg .x28)) :
    ∃ t, Stp image b 3 40 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x6 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x29 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bL rfl (SortBody.piece hc 35 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bL.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bL.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sRt (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 38) (h : Ok (s.getReg .x28)) :
    ∃ t, Stp image b 4 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x7, .x28] s t ∧
      t.getReg .x7 = s.getReg .x7 + 8#64 ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x30 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bRt rfl (SortBody.piece hc 38 4 (by decide)) s hpc (by simp only [Result.obligsSafe, bRt.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bRt.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bRt.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sQ (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 40) :
    ∃ t, Stp image b 2 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x28] s t ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bQ rfl (SortBody.piece hc 40 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bQ.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sE (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 42) :
    ∃ t, Stp image b 1 (if (s.getReg .x5).toNat < (s.getReg .x12).toNat then 11 else 43) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bE rfl (SortBody.piece hc 42 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bE.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sW (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 43) :
    ∃ t, Stp image b 5 9 [.x5, .x10, .x11, .x14] s t ∧
      t.getReg .x10 = s.getReg .x11 ∧
      t.getReg .x11 = s.getReg .x10 ∧
      t.getReg .x14 = s.getReg .x14 <<< 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bW rfl (SortBody.piece hc 43 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bW.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT0 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 48) :
    ∃ t, Stp image b 5 53 [.x12, .x17, .x31] s t ∧
      t.getReg .x12 = s.getReg .x10 + s.getReg .x12 + 18446744073709551608#64 ∧
      t.getReg .x17 = 0#64 ∧
      t.getReg .x31 = 1#64 <<< 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT0 rfl (CodeAt.sub hc 48 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT1 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 53) :
    ∃ t, Stp image b 1 (if (s.getReg .x10).toNat < (s.getReg .x12).toNat then 54 else 71) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT1 rfl (CodeAt.sub hc 53 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT1.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sT2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 54)
    (h1 : Ok (s.getReg .x10)) (h2 : Ok (s.getReg .x10 + 8#64)) (h3 : Ok (s.getMem (s.getReg .x10))) (h4 : Ok (s.getMem (s.getReg .x10 + 8#64))) :
    ∃ t, Stp image b 6 (if s.getMem (s.getMem (s.getReg .x10)) = s.getMem (s.getMem (s.getReg .x10 + 8#64)) then 60 else 53) [.x5, .x6, .x10, .x29, .x30] s t ∧
      t.getReg .x10 = s.getReg .x10 + 8#64 ∧
      t.getReg .x29 = s.getMem (s.getReg .x10) ∧
      t.getReg .x30 = s.getMem (s.getReg .x10 + 8#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT2 rfl (CodeAt.sub hc 54 6 (by decide)) s hpc (by simp only [Result.obligsSafe, bT2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sT3 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 60) (h1 : Ok (s.getReg .x29 + 8#64)) (h2 : Ok (s.getReg .x30 + 8#64)) :
    ∃ t, Stp image b 3 (if s.getMem (s.getReg .x29 + 8#64) = s.getMem (s.getReg .x30 + 8#64) then 63 else 53) [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT3 rfl (CodeAt.sub hc 60 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bT3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT3.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sT4 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 63)
    (h1 : Ok (s.getReg .x29 + 16#64)) (h2 : Ok (s.getReg .x30 + 16#64)) (hn : s.getReg .x30 + 16#64 ≠ s.getReg .x29 + 16#64) :
    ∃ t, Stp image b 8 53 [.x5, .x17] s t ∧
      t.getReg .x17 = 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x30 + 16#64 then s.getMem (s.getReg .x30 + 16#64) ||| s.getReg .x31 else if a = s.getReg .x29 + 16#64 then s.getMem (s.getReg .x29 + 16#64) ||| s.getReg .x31 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT4 rfl (CodeAt.sub hc 63 8 (by decide)) s hpc (by simp only [Result.obligsSafe, bT4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact ⟨hn, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bT4.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [bT4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrSortBlk

section E1SrSortRun

/-! # Tree search: the merge loops of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-! ### Words, steps, arrays -/

theorem tn {x : Nat} (h : x ≤ MEMORY_BYTES) : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at h; omega)
theorem ok {x : Nat} (h8 : x % 8 = 0) (h : x + 8 ≤ MEMORY_BYTES)
    (hs : x < 0xfd0000 ∨ 0xfe0000 ≤ x := by (try dsimp only [MEMORY_BYTES] at *); omega) : Ok (BitVec.ofNat 64 x) :=
  safeAccessValid_of_align8 h8 h hs
private theorem leM {x : Nat} (h : x ≤ 0xfd0000) : x ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
theorem ad8 (x k : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := bv_ofNat_add x k
theorem ne' {x y : Nat} (hx : x ≤ MEMORY_BYTES) (hy : y ≤ MEMORY_BYTES) (h : x ≠ y) : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun e => h (by
  rw [← tn hx, ← tn hy, e])

theorem Stp.trans {n m p q : Nat} {c₁ c₂ : List Reg} {s t u : MachineState} (h₁ : Stp image b n p c₁ s t) (h₂ : Stp image b m q c₂ t u) (c : List Reg)
    (k₁ : ∀ r ∈ c₁, r ∈ c := by decide) (k₂ : ∀ r ∈ c₂, r ∈ c := by decide) : Stp image b (n + m) q c s u :=
  ⟨h₁.run.trans h₂.run, h₂.pc, h₁.regs.trans h₂.regs k₁ k₂⟩

/-- The register `r` is not among those that changed. -/
theorem Stp.keep {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image b n p cl s t) (r : Reg) (hr : r ∉ cl := by decide) : t.getReg r = s.getReg r := h.regs r hr

theorem Arr.nil (s : MachineState) (a : Nat) : Arr s a [] := fun i h => absurd h (Nat.not_lt_zero i)
theorem arr_cons {s : MachineState} {a x : Nat} {l : List Nat} : Arr s a (x :: l) ↔ s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 x ∧ Arr s (a + 8) l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    rw [show a + 8 + 8 * i = a + 8 * (i + 1) by ring]; exact this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => rw [show a + 8 * (i + 1) = a + 8 + 8 * i by ring]; exact h i (by simpa using hi)
theorem arr_append {s : MachineState} : ∀ {l r : List Nat} {a : Nat}, Arr s a (l ++ r) ↔ Arr s a l ∧ Arr s (a + 8 * l.length) r
  | [], r, a => by simp [Arr.nil]
  | x :: l, r, a => by
      rw [List.cons_append, arr_cons, arr_cons, arr_append, and_assoc, List.length_cons, show a + 8 + 8 * l.length = a + 8 * (l.length + 1) by ring]

theorem Arr.same {s t : MachineState} {a : Nat} {l : List Nat} (h : Arr s a l) (hm : ∀ a, t.getMem a = s.getMem a) : Arr t a l := fun i hi => (hm _).trans (h i hi)
/-- An array apart from the one changed range. -/
theorem Arr.out {s t : MachineState} {a x y : Nat} {l : List Nat} (h : Arr s a l) (hm : MemEqOutside [(x, y)] s t) (hb : a + 8 * l.length ≤ MEMORY_BYTES)
    (hd : a + 8 * l.length ≤ x ∨ y ≤ a) : Arr t a l := fun i hi => by
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]; exact h i hi

/-- The `n` entries at `eb` have the keys `K`. -/
def Ks (s : MachineState) (eb n : Nat) (K : Nat → Nat) : Prop := ∀ j < n, keyAt s eb j = K j
theorem Ks.same {s t : MachineState} {eb n : Nat} {K : Nat → Nat} (h : Ks s eb n K) (hm : ∀ a, t.getMem a = s.getMem a) : Ks t eb n K := fun j hj => by
  rw [← h j hj]; unfold keyAt; rw [hm, hm]
theorem Ks.out {s t : MachineState} {eb n x y : Nat} {K : Nat → Nat} (h : Ks s eb n K) (hm : MemEqOutside [(x, y)] s t) (hb : eb + 24 * n ≤ MEMORY_BYTES)
    (hd : eb + 24 * n ≤ x ∨ y ≤ eb) : Ks t eb n K := fun j hj => by
  rw [← h j hj]; unfold keyAt
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]

/-- Pointers to the entries `l`. -/
abbrev ptr (eb : Nat) (l : List Nat) : List Nat := l.map fun j => eb + 24 * j

theorem memOut {s t : MachineState} {r v : Nat} {w : Word} (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then w else s.getMem a) (hr : r + 8 ≤ MEMORY_BYTES) (hv : r + 8 ≤ v) :
    MemEqOutside [(r, v)] s t := fun a ha => by
  rw [hm, if_neg]
  rintro rfl
  have := ha (r, v) (by simp)
  rw [tn (by omega)] at this; dsimp only at this; omega

/-! ### `so_step` -/

/-- The comparison of two heads. -/
theorem cmpS (hc : SortBody image b) {s : MachineState} (hpc : s.pc = ad b 27) {eb n x y q e₂ : Nat} {K : Nat → Nat} (hK : Ks s eb n K) (hx : x < n) (hy : y < n)
    (h8 : eb % 8 = 0) (hb : eb + 24 * n ≤ 0xfd0000) (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r16 : s.getReg .x16 = BitVec.ofNat 64 e₂) (hq : q < e₂) (he : e₂ ≤ MEMORY_BYTES)
    (r29 : s.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x)) (r30 : s.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y)) :
    ∃ t k, k ≤ 8 ∧ Stp image b k (if K x ≤ K y then 35 else 38) [.x17, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, h1, m1⟩ := sS2 hc s hpc
  rw [r7, r16, tn (by omega), tn he, if_pos hq] at h1
  have k29 := (h1.keep .x29).trans r29
  have k30 := (h1.keep .x30).trans r30
  obtain ⟨s2, h2, a17, a31, m2⟩ := sS3 hc s1 h1.pc (by rw [k29]; exact ok (by omega) (by omega)) (by rw [k30]; exact ok (by omega) (by omega))
  have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have kx := hK x hx
  have ky := hK y hy
  unfold keyAt at kx ky
  have bx := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).isLt
  have bY := (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).isLt
  rw [k29, k30, m1, m1] at h2
  rw [k29, m1] at a17
  rw [k30, m1] at a31
  by_cases c1 : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat
  · rw [if_pos c1] at h2
    refine ⟨s2, 4, by omega, ?_, m12⟩
    rw [if_pos (by omega)]
    exact h1.trans h2 [.x17, .x31]
  rw [if_neg c1] at h2
  obtain ⟨s3, h3, m3⟩ := sS4 hc s2 h2.pc
  rw [a17, a31] at h3
  by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
  · rw [if_pos c2] at h3
    have c2' := congrArg BitVec.toNat c2
    have j29 := ((h2.trans h3 [.x17, .x31]).keep .x29).trans k29
    have j30 := ((h2.trans h3 [.x17, .x31]).keep .x30).trans k30
    obtain ⟨s4, h4, m4⟩ := sS5 hc s3 h3.pc (by rw [j29, ad8]; exact ok (by omega) (by omega)) (by rw [j30, ad8]; exact ok (by omega) (by omega))
    rw [j29, j30, ad8, ad8, m3, m12, m3, m12] at h4
    refine ⟨s4, 8, by omega, ?_, fun a => (m4 a).trans ((m3 a).trans (m12 a))⟩
    have e : (if K x ≤ K y then 35 else 38) = if (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).toNat then 38 else 35 := by
      split_ifs <;> omega
    rw [e]
    exact ((h1.trans h2 [.x17, .x31]).trans h3 [.x17, .x31]).trans h4 [.x17, .x31]
  · rw [if_neg c2] at h3
    have c2' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat := fun e => c2 (BitVec.eq_of_toNat_eq e)
    refine ⟨s3, 5, by omega, ?_, fun a => (m3 a).trans (m12 a)⟩
    rw [if_neg (by omega)]
    exact (h1.trans h2 [.x17, .x31]).trans h3 [.x17, .x31]

/-- Registers of `so_step`. -/
abbrev clS : List Reg := [.x6, .x7, .x17, .x28, .x29, .x30, .x31]

/-- One entry from the left run to the output. -/
theorem putL (hc : SortBody image b) {s : MachineState} (hpc : s.pc = ad b 35) {p r z : Nat} (r6 : s.getReg .x6 = BitVec.ofNat 64 p) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ 0xfd0000) :
    ∃ t, Stp image b 5 (if r + 8 < z then 24 else 42) [.x6, .x28] s t ∧ t.getReg .x6 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x29 else s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, h1, a6, m1⟩ := sL hc s hpc (by rw [r28]; exact ok h8 (by omega))
  obtain ⟨s2, h2, a28, m2⟩ := sQ hc s1 h1.pc
  rw [h1.keep .x28, h1.keep .x13, r28, r13, ad8, tn (by omega), tn (leM hz)] at h2
  exact ⟨s2, h1.trans h2 _, by rw [h2.keep .x6, a6, r6, ad8], by rw [a28, h1.keep .x28, r28, ad8], fun a => by rw [m2, m1, r28]⟩

/-- One entry from the right run to the output. -/
theorem putR (hc : SortBody image b) {s : MachineState} (hpc : s.pc = ad b 38) {q r z : Nat} (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ 0xfd0000) :
    ∃ t, Stp image b 4 (if r + 8 < z then 24 else 42) [.x7, .x28] s t ∧ t.getReg .x7 = BitVec.ofNat 64 (q + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x30 else s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, h1, a7, a28, m1⟩ := sRt hc s hpc (by rw [r28]; exact ok h8 (by omega))
  rw [r28, r13, ad8, tn (by omega), tn (leM hz)] at h1
  exact ⟨s1, h1, by rw [a7, r7, ad8], by rw [a28, r28, ad8], fun a => by rw [m1, r28]⟩

/-- What `so_step` needs: the rests `L`, `R` of two runs at `p`, `q`, and the output place `r`. -/
structure StI (s : MachineState) (eb n : Nat) (K : Nat → Nat) (L R : List Nat) (p q r : Nat) : Prop where
  r6 : s.getReg .x6 = BitVec.ofNat 64 p
  r15 : s.getReg .x15 = BitVec.ofNat 64 (p + 8 * L.length)
  r7 : s.getReg .x7 = BitVec.ofNat 64 q
  r16 : s.getReg .x16 = BitVec.ofNat 64 (q + 8 * R.length)
  r28 : s.getReg .x28 = BitVec.ofNat 64 r
  r13 : s.getReg .x13 = BitVec.ofNat 64 (r + 8 * (L.length + R.length))
  aL : Arr s p (ptr eb L)
  aR : Arr s q (ptr eb R)
  nL : ∀ x ∈ L, x < n
  nR : ∀ x ∈ R, x < n
  ks : Ks s eb n K
  p8 : p % 8 = 0
  q8 : q % 8 = 0
  r8 : r % 8 = 0
  e8 : eb % 8 = 0
  pb : p + 8 * L.length + 8 ≤ 0xfd0000
  qb : q + 8 * R.length + 8 ≤ 0xfd0000
  rb : r + 8 * (L.length + R.length) ≤ 0xfd0000
  eB : eb + 24 * n ≤ 0xfd0000
  dp : p + 8 * L.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ p
  dq : q + 8 * R.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ q
  de : eb + 24 * n ≤ r ∨ r + 8 * (L.length + R.length) ≤ eb

/-- The left head `x` is the next output. -/
theorem StI.left {s u t : MachineState} {eb n p q r x : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K (x :: L) R p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t6 : t.getReg .x6 = BitVec.ofNat 64 (p + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R (p + 8) q (r + 8) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have k : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (x :: L).length = L.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h15 h13 pb rb dp dq de
  exact ⟨t6, by rw [k _ (by simp), h15]; congr 1; omega, by rw [k _ (by simp), h7], by rw [k _ (by simp), h16], t28, by rw [k _ (by simp), h13]; congr 1; omega,
    ((arr_cons.mp aL).2).out hm (by simp; omega) (by simp; omega), aR.out hm (by simp; omega) (by simp; omega), fun y hy => nL y (List.mem_cons_of_mem _ hy), nR,
    ks.out hm (leM eB) (by omega), by omega, q8, by omega, e8, by omega, qb, by omega, eB, by omega, by omega, by omega⟩

/-- The right head `y` is the next output. -/
theorem StI.right {s u t : MachineState} {eb n p q r y : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K L (y :: R) p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t7 : t.getReg .x7 = BitVec.ofNat 64 (q + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R p (q + 8) (r + 8) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have k : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (y :: R).length = R.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h16 h13 qb rb dp dq de
  exact ⟨by rw [k _ (by simp), h6], by rw [k _ (by simp), h15], t7, by rw [k _ (by simp), h16]; congr 1; omega, t28, by rw [k _ (by simp), h13]; congr 1; omega,
    aL.out hm (by simp; omega) (by simp; omega), ((arr_cons.mp aR).2).out hm (by simp; omega) (by simp; omega), nL, fun y hy => nR y (List.mem_cons_of_mem _ hy),
    ks.out hm (leM eB) (by omega), p8, by omega, by omega, e8, pb, by omega, by omega, eB, by omega, by omega, by omega⟩

/-- One round of `so_step`: the head `m` of the merge goes to `r`, the rests are `L'`, `R'`. -/
theorem stepS (hc : SortBody image b) {s : MachineState} {eb n p q r : Nat} {K : Nat → Nat} {L R : List Nat} (hpc : s.pc = ad b 24) (h : StI s eb n K L R p q r)
    (hne : 0 < L.length + R.length) :
    ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧ L.length + R.length = L'.length + R'.length + 1 ∧
      StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have h' := h
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h'
  obtain ⟨u, hu, a29, a30, mu⟩ := sS1 hc s hpc (by rw [h6]; exact ok p8 (by omega)) (by rw [h7]; exact ok q8 (by omega))
  rw [h6, h15, tn (by omega), tn (by omega)] at hu
  rw [h6] at a29
  rw [h7] at a30
  -- the two ways out, from a state `v` that has made its choice
  have goL : ∀ x L₁ v k, L = x :: L₁ → Stp image b k 35 [.x17, .x29, .x30, .x31] s v → k ≤ 11 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x) →
      mrg K L R = x :: mrg K L₁ R → ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro x L₁ v k rfl hv hk mv v29 hmr
    have hl : (x :: L₁).length = L₁.length + 1 := rfl
    obtain ⟨t, ht, t6, t28, mt⟩ := putL hc hv.pc ((hv.keep .x6).trans h6) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x29) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 5, x, L₁, R, p + 8, q, by omega, ?_, hmr, by omega, h.left hv.regs ht.regs (by decide) t6 t28 hm, by rw [mt, if_pos rfl, v29], hm⟩
    have e : (if 0 < L₁.length + R.length then 24 else 42) = if r + 8 < r + 8 * ((x :: L₁).length + R.length) then 24 else 42 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  have goR : ∀ y R₁ v k, R = y :: R₁ → Stp image b k 38 [.x17, .x29, .x30, .x31] s v → k ≤ 12 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y) →
      mrg K L R = y :: mrg K L R₁ → ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro y R₁ v k rfl hv hk mv v30 hmr
    have hl : (y :: R₁).length = R₁.length + 1 := rfl
    obtain ⟨t, ht, t7, t28, mt⟩ := putR hc hv.pc ((hv.keep .x7).trans h7) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x30) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 4, y, L, R₁, p, q + 8, by omega, ?_, hmr, by omega, h.right hv.regs ht.regs (by decide) t7 t28 hm, by rw [mt, if_pos rfl, v30], hm⟩
    have e : (if 0 < L.length + R₁.length then 24 else 42) = if r + 8 < r + 8 * (L.length + (y :: R₁).length) then 24 else 42 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  rcases hL : L with _ | ⟨x, L₁⟩
  · rcases hR : R with _ | ⟨y, R₁⟩
    · subst hL hR; simp at hne
    · rw [← hL, ← hR]
      rw [if_neg (by subst hL; simp)] at hu
      have a0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      exact goR y R₁ u 3 hR ⟨hu.run, hu.pc, hu.regs.mono (by decide)⟩ (by omega) mu (a30.trans a0) (by rw [hL, hR, mrg_nil_left, mrg_nil_left])
  · have x0 := (arr_cons.mp (by rw [hL] at aL; exact aL)).1
    have hl : L.length = L₁.length + 1 := by rw [hL]; rfl
    rw [if_pos (by omega)] at hu
    rcases hR : R with _ | ⟨y, R₁⟩
    · rw [← hL, ← hR]
      obtain ⟨v, hv, mv⟩ := sS2 hc u hu.pc
      rw [hu.keep .x7, hu.keep .x16, h7, h16, tn (by omega), tn (by omega), if_neg (by rw [hR]; simp)] at hv
      exact goL x L₁ v 4 hL (hu.trans hv _) (by omega) (fun a => (mv a).trans (mu a)) ((hv.keep .x29).trans (a29.trans x0)) (by rw [hL, hR, mrg_nil_right, mrg_nil_right])
    · rw [← hL, ← hR]
      have y0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      have hr : R.length = R₁.length + 1 := by rw [hR]; rfl
      obtain ⟨v, k, hk, hv, mv⟩ := cmpS hc hu.pc (ks.same mu) (nL x (by simp [hL])) (nR y (by simp [hR])) e8 eB ((hu.keep .x7).trans h7) ((hu.keep .x16).trans h16) (by omega) (by omega)
        (a29.trans x0) (a30.trans y0)
      have mv' : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (mu a)
      have hmr := mrg_cons K x y L₁ R₁
      rw [← hL, ← hR] at hmr
      by_cases c : K x ≤ K y
      · rw [if_pos c] at hv hmr
        exact goL x L₁ v (3 + k) hL (hu.trans hv _) (by omega) mv' ((hv.keep .x29).trans (a29.trans x0)) hmr
      · rw [if_neg c] at hv hmr
        exact goR y R₁ v (3 + k) hR (hu.trans hv _) (by omega) mv' ((hv.keep .x30).trans (a30.trans y0)) hmr

/-- **`so_step`.** The merge of the two runs goes to `r`. -/
theorem mergeS (hc : SortBody image b) {eb n : Nat} {K : Nat → Nat} : ∀ (N : Nat) {s : MachineState} {p q r : Nat} {L R : List Nat}, L.length + R.length = N + 1 → s.pc = ad b 24 →
    StI s eb n K L R p q r → ∃ t k, k ≤ 16 * (N + 1) ∧ Stp image b k 42 clS s t ∧ Arr t r (ptr eb (mrg K L R)) ∧ MemEqOutside [(r, r + 8 * (N + 1))] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro N
  induction N with
  | zero =>
    intro s p q r L R hN hpc h
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, -, hw, ho⟩ := stepS hc hpc h (by omega)
    rw [if_neg (by omega)] at ht
    have e := List.eq_nil_of_length_eq_zero (l := mrg K L' R') (by rw [mrg_length]; omega)
    refine ⟨t, k, by omega, ht, ?_, ho⟩
    rw [hm, e]; exact arr_cons.mpr ⟨hw, Arr.nil _ _⟩
  | succ N ih =>
    intro s p q r L R hN hpc h
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, hi, hw, ho⟩ := stepS hc hpc h (by omega)
    have rb := h.rb
    rw [if_pos (by omega)] at ht
    obtain ⟨u, k', hk', hu, ha, ho'⟩ := ih (by omega) ht.pc hi
    refine ⟨u, k + k', by omega, ht.trans hu clS, ?_, fun a ha => ?_⟩
    · rw [hm]
      refine arr_cons.mpr ⟨?_, ha⟩
      rw [ho' _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]; exact hw
    · have h0 := ha _ (List.mem_singleton.mpr rfl)
      dsimp only at h0
      rw [ho' a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega), ho a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega)]

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrSortRun

section E1SrSortLoop

/-! # Tree search: the passes of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-- Two arrays for `m` pointers (one word more must be memory) and `m` entries, apart from each other. -/
structure Geo (a c eb m : Nat) : Prop where
  a8 : a % 8 = 0
  c8 : c % 8 = 0
  e8 : eb % 8 = 0
  ab : a + 8 * m + 8 ≤ 0xfd0000
  cb : c + 8 * m + 8 ≤ 0xfd0000
  eB : eb + 24 * m ≤ 0xfd0000
  ac : a + 8 * m ≤ c ∨ c + 8 * m ≤ a
  ae : a + 8 * m ≤ eb ∨ eb + 24 * m ≤ a
  ce : c + 8 * m ≤ eb ∨ eb + 24 * m ≤ c

theorem Geo.swap {a c eb m : Nat} (h : Geo a c eb m) : Geo c a eb m := ⟨h.c8, h.a8, h.e8, h.cb, h.ab, h.eB, h.ac.symm, h.ce, h.ae⟩

theorem outMono {s t : MachineState} {x y x' y' : Nat} (h : MemEqOutside [(x, y)] s t) (h1 : x' ≤ x) (h2 : y ≤ y') : MemEqOutside [(x', y')] s t := fun a ha =>
  h a fun r hr => by have := ha _ (List.mem_singleton.mpr rfl); rw [List.mem_singleton.mp hr]; dsimp only at this ⊢; omega

/-- `so_run` to `so_step`: the bounds of the two runs. -/
theorem headS (hc : SortBody image b) {s : MachineState} {a c lo w m : Nat} (hpc : s.pc = ad b 11) (r5 : s.getReg .x5 = BitVec.ofNat 64 (8 * lo)) (r14 : s.getReg .x14 = BitVec.ofNat 64 (8 * w))
    (r12 : s.getReg .x12 = BitVec.ofNat 64 (8 * m)) (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (hw : w < m) (hlo : lo < m)
    (hm : 32 * m ≤ 4 * MEMORY_BYTES) :
    ∃ t k, k ≤ 13 ∧ Stp image b k 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧ t.getReg .x5 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ t.getReg .x6 = BitVec.ofNat 64 (a + 8 * lo) ∧
      t.getReg .x7 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧ t.getReg .x13 = BitVec.ofNat 64 (c + 8 * min (lo + 2 * w) m) ∧ t.getReg .x15 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧
      t.getReg .x16 = BitVec.ofNat 64 (a + 8 * min (lo + 2 * w) m) ∧ t.getReg .x28 = BitVec.ofNat 64 (c + 8 * lo) ∧ ∀ x, t.getMem x = s.getMem x := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have tl : ∀ x, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun x h => bv_ofNat_toNat_of_lt h
  have p1 : ∃ t k, k ≤ 3 ∧ Stp image b k 14 [.x15] s t ∧ t.getReg .x15 = BitVec.ofNat 64 (8 * min (lo + w) m) ∧ ∀ x, t.getMem x = s.getMem x := by
    obtain ⟨t, h, e, mt⟩ := sR1 hc s hpc
    rw [r5, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [r5, r14, ad8] at e
    by_cases g : 8 * lo + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨t, 2, by omega, h, by rw [e]; congr 1; omega, mt⟩
    · rw [if_neg g] at h
      obtain ⟨u, h', e', mu⟩ := sR2 hc t h.pc
      exact ⟨u, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, r12]; congr 1; omega, fun x => (mu x).trans (mt x)⟩
  obtain ⟨t, k, hk, ht, t15, mt⟩ := p1
  have p2 : ∃ u k, k ≤ 3 ∧ Stp image b k 17 [.x16] t u ∧ u.getReg .x16 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ ∀ x, u.getMem x = t.getMem x := by
    obtain ⟨u, h, e, mu⟩ := sR3 hc t ht.pc
    rw [t15, ht.keep .x14, ht.keep .x12, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [t15, ht.keep .x14, r14, ad8] at e
    by_cases g : 8 * min (lo + w) m + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨u, 2, by omega, h, by rw [e]; congr 1; omega, mu⟩
    · rw [if_neg g] at h
      obtain ⟨v, h', e', mv⟩ := sR4 hc u h.pc
      exact ⟨v, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, ht.keep .x12, r12]; congr 1; omega, fun x => (mv x).trans (mu x)⟩
  obtain ⟨u, k', hk', hu, u16, mu⟩ := p2
  have j := ht.trans hu [.x15, .x16]
  obtain ⟨v, hv, v5, v6, v7, v13, v15, v16, v28, mv⟩ := sR5 hc u hu.pc
  have u15 := (hu.keep .x15).trans t15
  have u10 := (j.keep .x10).trans r10
  have u11 := (j.keep .x11).trans r11
  have u5 := (j.keep .x5).trans r5
  exact ⟨v, k + k' + 7, by omega, j.trans hv _, by rw [v5, u16], by rw [v6, u10, u5, ad8], by rw [v7, u10, u15, ad8], by rw [v13, u11, u16, ad8], by rw [v15, u10, u15, ad8],
    by rw [v16, u10, u16, ad8], by rw [v28, u11, u5, ad8], fun x => (mv x).trans ((mu x).trans (mt x))⟩

/-- Registers of `so_run`. -/
abbrev clR : List Reg := [.x5, .x6, .x7, .x13, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- **`so_run`.** The runs of length `w` in the rest `l` are merged in pairs. -/
theorem runS (hc : SortBody image b) {a c eb m w : Nat} {K : Nat → Nat} (g : Geo a c eb m) (hw : 0 < w) (hwm : w < m) : ∀ (C : Nat) {s : MachineState} {lo : Nat} {l : List Nat},
    l.length ≤ 2 * w * C → 0 < l.length → lo + l.length = m → s.pc = ad b 11 → s.getReg .x5 = BitVec.ofNat 64 (8 * lo) → s.getReg .x14 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x11 = BitVec.ofNat 64 c → Arr s (a + 8 * lo) (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K →
    Runs K w l → ∃ t k l', k ≤ 16 * l.length + 14 * C ∧ Stp image b k 43 clR s t ∧ Arr t (c + 8 * lo) (ptr eb l') ∧ l'.Perm l ∧ Runs K (2 * w) l' ∧
      MemEqOutside [(c + 8 * lo, c + 8 * m)] s t := by
  intro C
  induction C with
  | zero => intro s lo l h1 h2; rw [Nat.mul_zero] at h1; omega
  | succ C ih =>
    intro s lo l h1 h2 h3 hpc r5 r14 r12 r10 r11 hA hl hK hR
    obtain ⟨a8, c8, e8, ab, cb, eB, ac, ae, ce⟩ := g
    have hM : MEMORY_BYTES = 16777216 := rfl
    obtain ⟨s1, k1, hk1, t1, u5, u6, u7, u13, u15, u16, u28, m1⟩ := headS hc hpc r5 r14 r12 r10 r11 hwm (by omega) (by omega)
    generalize hLd : l.take w = L at *
    generalize hRd : (l.drop w).take w = R' at *
    generalize hTd : l.drop (2 * w) = T at *
    have eL : L.length = min w l.length := by rw [← hLd, List.length_take]
    have eR : R'.length = min w (l.length - w) := by rw [← hRd, List.length_take, List.length_drop]
    have eT : T.length = l.length - 2 * w := by rw [← hTd, List.length_drop]
    have e0 : l = L ++ (R' ++ T) := by
      rw [← hLd, ← hRd, ← hTd, show 2 * w = w + w by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hA' := hA
    rw [e0, ptr, List.map_append, List.map_append, arr_append, arr_append] at hA'
    obtain ⟨aL, aR, aT⟩ := hA'
    simp only [List.length_map] at aR aT
    have st : StI s1 eb m K L R' (a + 8 * lo) (a + 8 * lo + 8 * L.length) (c + 8 * lo) :=
      ⟨u6, by rw [u15]; congr 1; omega, by rw [u7]; congr 1; omega, by rw [u16]; congr 1; omega, u28, by rw [u13]; congr 1; omega, aL.same m1, aR.same m1,
        fun x hx => hl x (by rw [e0]; simp [hx]), fun x hx => hl x (by rw [e0]; simp [hx]), hK.same m1, by omega, by omega, by omega, e8, by omega, by omega, by omega, eB,
        by omega, by omega, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N, L.length + R'.length = N + 1 := ⟨L.length + R'.length - 1, by omega⟩
    obtain ⟨s2, k2, hk2, t2, a2, o2⟩ := mergeS hc N hN t1.pc st
    obtain ⟨s3, t3, m3⟩ := sE hc s2 t2.pc
    have j2 := t1.trans t2 clR
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    rw [t2.keep .x5, u5, j2.keep .x12, r12, tn (by omega), tn (by omega)] at t3
    have j3 := j2.trans t3 clR
    have o3 : MemEqOutside [(c + 8 * lo, c + 8 * lo + 8 * (N + 1))] s s3 := fun x hx => by rw [m3, o2 x hx, m1]
    have hMs := mrg_srt hR.fst hR.snd
    rw [hLd, hRd] at hMs
    have hMl := mrg_length K L R'
    by_cases c3 : 2 * w < l.length
    · rw [if_pos (by omega)] at t3 j3
      have q : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], s3.getReg r = s.getReg r := fun r hr => j3.regs r (by revert r; decide)
      have hRT := hR.rest
      rw [hTd] at hRT
      have eN : N + 1 = 2 * w := by omega
      obtain ⟨t, k, l', hk, ht, al, pl, rl, ol⟩ := ih (s := s3) (lo := lo + 2 * w) (l := T) (by rw [eT]; rw [Nat.mul_succ] at h1; omega) (by omega) (by omega) t3.pc
        (by rw [t3.keep .x5, t2.keep .x5, u5]; congr 1; omega) (by rw [q _ (by simp), r14]) (by rw [q _ (by simp), r12]) (by rw [q _ (by simp), r10]) (by rw [q _ (by simp), r11])
        (by
          have := aT.out o3 (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)
          rwa [show a + 8 * lo + 8 * L.length + 8 * R'.length = a + 8 * (lo + 2 * w) by omega] at this)
        (fun x hx => hl x (by rw [e0]; simp [hx])) (hK.out o3 (leM eB) (by omega)) hRT
      refine ⟨t, k1 + k2 + 1 + k, mrg K L R' ++ l', by omega, j3.trans ht clR, ?_, ?_, Runs.cons hMs rl (Or.inl (by omega)), fun x hx => ?_⟩
      · rw [ptr, List.map_append, arr_append]
        refine ⟨Arr.out (a2.same m3) ol (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega), ?_⟩
        rw [List.length_map, show c + 8 * lo + 8 * (mrg K L R').length = c + 8 * (lo + 2 * w) by omega]; exact al
      · rw [e0, ← List.append_assoc]; exact (mrg_perm K L R').append pl
      · rw [outMono ol (by omega) le_rfl x hx, outMono o3 le_rfl (by omega) x hx]
    · rw [if_neg (by omega)] at j3
      have T0 : T = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨s3, k1 + k2 + 1, mrg K L R', by omega, j3, a2.same m3, ?_, ?_, outMono o3 le_rfl (by omega)⟩
      · rw [e0, T0, List.append_nil]; exact mrg_perm K L R'
      · have := Runs.cons (w := 2 * w) (r := []) hMs (fun k => by simp [Srt]) (Or.inr ⟨by omega, rfl⟩)
        rwa [List.append_nil] at this

/-- Registers of `so_pass`. -/
abbrev clP : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- **`so_pass`.** After at most `p` passes the pointers are sorted, in one of the two arrays. `R` bounds the number of runs. -/
theorem passS (hc : SortBody image b) {eb m : Nat} {K : Nat → Nat} : ∀ (p : Nat) {s : MachineState} {a c w R : Nat} {l : List Nat}, Geo a c eb m → 0 < w → w ≤ 2 * m → m ≤ w * 2 ^ p →
    m ≤ w * R → l.length = m → s.pc = ad b 9 → s.getReg .x14 = BitVec.ofNat 64 (8 * w) → s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a →
    s.getReg .x11 = BitVec.ofNat 64 c → Arr s a (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K → Runs K w l →
    ∃ t k l' a', k ≤ p * (16 * m + 21) + 14 * R + 1 ∧ Stp image b k 48 clP s t ∧ (a' = a ∨ a' = c) ∧ t.getReg .x10 = BitVec.ofNat 64 a' ∧ Arr t a' (ptr eb l') ∧ l'.Perm l ∧ Srt K l' ∧
      Ks t eb m K ∧ MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s t := by
  intro p
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction p with
  | zero =>
    intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    obtain ⟨t, ht, mt⟩ := sP hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), if_neg (by simp at hp; omega)] at ht
    exact ⟨t, 1, l, a, by omega, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, Or.inl rfl, (ht.keep .x10).trans r10, hA.same mt, List.Perm.refl _, hr.srt (by simp at hp; omega), hK.same mt,
      fun x _ => mt x⟩
  | succ p ih =>
    intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    have cb := g.cb
    obtain ⟨t, ht, mt⟩ := sP hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at ht
    by_cases c1 : w < m
    · rw [if_pos (by omega)] at ht
      obtain ⟨u, hu, u5, mu⟩ := sP2 hc t ht.pc
      have j1 := ht.trans hu clP
      have h1 : m ≤ 2 * w * ((R + 1) / 2) := by
        rcases Nat.even_or_odd' R with ⟨z, rfl | rfl⟩
        · rw [show (2 * z + 1) / 2 = z by omega]; nlinarith
        · rw [show (2 * z + 1 + 1) / 2 = z + 1 by omega]; nlinarith
      have q1 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], u.getReg r = s.getReg r := fun r hr => (hu.regs r (by revert r; decide)).trans (ht.regs r (by simp))
      obtain ⟨v, k, l', hk, hv, av, pv, rv, ov⟩ := runS hc g hw c1 ((R + 1) / 2) (s := u) (lo := 0) (l := l) (by omega) (by omega) (by omega) hu.pc u5 (by rw [q1 _ (by simp), r14])
        (by rw [q1 _ (by simp), r12]) (by rw [q1 _ (by simp), r10]) (by rw [q1 _ (by simp), r11]) ((hA.same mt).same mu) hn ((hK.same mt).same mu) hr
      obtain ⟨y, hy, y10, y11, y14, my⟩ := sW hc v hv.pc
      have q2 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], v.getReg r = s.getReg r := fun r hr => (hv.regs r (by revert r; decide)).trans (q1 r hr)
      have oy : MemEqOutside [(c, c + 8 * m)] s y := fun x hx => by rw [my, ov x hx, mu, mt]
      obtain ⟨z, k', l2, a', hk', hz, ha', z10, az, pz, sz, kz, oz⟩ := ih (s := y) (a := c) (c := a) (w := 2 * w) (R := (R + 1) / 2) (l := l') g.swap (by omega) (by omega)
        (by rw [Nat.pow_succ] at hp; nlinarith) h1 (by rw [pv.length_eq, hl]) hy.pc
        (by rw [y14, q2 _ (by simp), r14, bv_shl_ofNat_eq _ 1 (by omega) (by omega)]; congr 1; omega)
        (by rw [hy.keep .x12, q2 _ (by simp), r12]) (by rw [y10, q2 _ (by simp), r11]) (by rw [y11, q2 _ (by simp), r10]) (av.same my) (fun x hx => hn x (pv.mem_iff.mp hx))
        (hK.out oy (leM g.eB) g.ce.symm) rv
      refine ⟨z, 1 + 1 + k + 5 + k', l2, a', ?_, ((j1.trans hv clP).trans hy clP).trans hz clP, ha'.symm, z10, az, pz.trans pv, sz, kz, fun x hx => ?_⟩
      · rw [hl] at hk; rw [Nat.succ_mul]; omega
      · rw [oz x (fun r hr => hx r (by simp at hr ⊢; tauto)), oy x (fun r hr => hx r (by simp at hr ⊢; tauto))]
    · rw [if_neg (by omega)] at ht
      exact ⟨t, 1, l, a, by omega, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, Or.inl rfl, (ht.keep .x10).trans r10, hA.same mt, List.Perm.refl _, hr.srt (by omega), hK.same mt,
        fun x _ => mt x⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrSortLoop

section E1SrTwins

/-! # Tree search: `ms_twins` marks the entries whose value occurs twice (`sort_spec`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-! ### Marks -/

/-- The twin bit of the last word of an entry. -/
abbrev tbit : Word := 1#64 <<< 48

open Classical in
/-- The only change: the entries `j < m` with `P j` get the twin bit. -/
def Mk (eb m : Nat) (P : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ w : Word, t.getMem w = if ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16) then s.getMem w ||| tbit else s.getMem w

theorem Mk.refl {eb m : Nat} {P : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (hP : ∀ j, ¬ P j) : Mk eb m P s t := fun w => by
  rw [if_neg (by rintro ⟨j, -, hj, -⟩; exact hP j hj), h]

theorem Mk.trans {eb m : Nat} {P Q O : Nat → Prop} {s t u : MachineState} (h₁ : Mk eb m P s t) (h₂ : Mk eb m Q t u) (hO : ∀ j, O j ↔ P j ∨ Q j) : Mk eb m O s u := fun w => by
  have e : (∃ j < m, O j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)) ↔
      (∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)) ∨ ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16) := by
    constructor
    · rintro ⟨j, hj, ho, hw⟩
      rcases (hO j).mp ho with h | h
      · exact Or.inl ⟨j, hj, h, hw⟩
      · exact Or.inr ⟨j, hj, h, hw⟩
    · rintro (⟨j, hj, ho, hw⟩ | ⟨j, hj, ho, hw⟩)
      · exact ⟨j, hj, (hO j).mpr (Or.inl ho), hw⟩
      · exact ⟨j, hj, (hO j).mpr (Or.inr ho), hw⟩
  rw [h₂ w, h₁ w]
  by_cases p : ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
  · by_cases q : ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    · rw [if_pos q, if_pos p, if_pos (e.mpr (Or.inl p)), BitVec.or_assoc, BitVec.or_self]
    · rw [if_neg q, if_pos p, if_pos (e.mpr (Or.inl p))]
  · by_cases q : ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    · rw [if_pos q, if_neg p, if_pos (e.mpr (Or.inr q))]
    · rw [if_neg q, if_neg p, if_neg (fun h => (e.mp h).elim p q)]

/-- A word that is not the last word of an entry keeps its value. -/
theorem Mk.other {eb m x : Nat} {P : Nat → Prop} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hx : x ≤ MEMORY_BYTES)
    (hn : ∀ j < m, x ≠ eb + 24 * j + 16) : t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := by
  rw [h, if_neg]
  rintro ⟨j, hj, -, e⟩
  exact ne' hx (by omega) (hn j hj) e

open Classical in
theorem Mk.last {eb m j : Nat} {P : Nat → Prop} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hj : j < m) :
    t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if P j then tbit else 0#64 := by
  rw [h]
  by_cases p : P j
  · rw [if_pos ⟨j, hj, p, rfl⟩, if_pos p]
  · rw [if_neg, if_neg p, BitVec.or_zero]
    rintro ⟨i, hi, hp, e⟩
    have : i = j := by
      by_contra hne
      exact ne' (by omega) (by omega) (by omega) e
    exact p (this ▸ hp)

theorem Mk.ks {eb m : Nat} {P : Nat → Prop} {K : Nat → Nat} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hk : Ks s eb m K) : Ks t eb m K := fun j hj => by
  rw [← hk j hj]; unfold keyAt
  rw [h.other hb (by omega) (fun i hi => by omega), h.other hb (by omega) (fun i hi => by omega)]

theorem Mk.arr {eb m a : Nat} {P : Nat → Prop} {l : List Nat} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (ha : a + 8 * l.length ≤ MEMORY_BYTES)
    (hd : a + 8 * l.length ≤ eb ∨ eb + 24 * m ≤ a) (hA : Arr s a l) : Arr t a l := fun i hi => by
  rw [h.other hb (by omega) (fun j hj => by omega)]; exact hA i hi

/-- Registers of `so_twin`. -/
abbrev clT : List Reg := [.x5, .x6, .x10, .x17, .x29, .x30]

open Classical in
/-- **`so_twin`.** Equal neighbours of the rest `x :: l` get the mark. -/
theorem twinS (hc : CodeAt image b CODE_sort) {eb m : Nat} {K : Nat → Nat} (e8 : eb % 8 = 0) (eB : eb + 24 * m ≤ 0xfd0000) : ∀ (l : List Nat) {s : MachineState} {x a : Nat},
    s.pc = ad b 53 → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x12 = BitVec.ofNat 64 (a + 8 * l.length) → s.getReg .x31 = tbit → a % 8 = 0 → a + 8 * l.length + 8 ≤ 0xfd0000 →
    (a + 8 * l.length + 8 ≤ eb ∨ eb + 24 * m ≤ a) → Arr s a (ptr eb (x :: l)) → (∀ j ∈ x :: l, j < m) → (x :: l).Nodup → Ks s eb m K →
    ∃ t k, k ≤ 18 * l.length + 1 ∧ Stp image b k 71 clT s t ∧ t.getReg .x17 = (if ∃ j, tw K (x :: l) j then 1#64 else s.getReg .x17) ∧ Mk eb m (tw K (x :: l)) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro l
  induction l with
  | nil =>
    intro s x a hpc r10 r12 _ _ ab _ _ _ _ _
    obtain ⟨t, ht, mt⟩ := sT1 hc s hpc
    rw [r10, r12, if_neg (by simp)] at ht
    exact ⟨t, 1, by simp, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, by rw [if_neg (by simp [tw]), ht.keep .x17], Mk.refl mt (fun j => by simp [tw])⟩
  | cons y l ih =>
    intro s x a hpc r10 r12 r31 a8 ab ad hA hn hd hK
    have hl : (y :: l).length = l.length + 1 := rfl
    rw [hl] at r12 ab ad
    obtain ⟨t, ht, mt⟩ := sT1 hc s hpc
    rw [r10, r12, tn (by omega), tn (by omega), if_pos (by omega)] at ht
    obtain ⟨x0, hA1⟩ := arr_cons.mp hA
    obtain ⟨y0, -⟩ := arr_cons.mp hA1
    dsimp only at x0 y0
    have hx : x < m := hn x (by simp)
    have hy : y < m := hn y (by simp)
    have hxy : x ≠ y := fun e => (List.nodup_cons.mp hd).1 (by simp [e])
    have t10 := (ht.keep .x10).trans r10
    obtain ⟨u, hu, u10, u29, u30, mu⟩ := sT2 hc t ht.pc (by rw [t10]; exact ok a8 (by omega)) (by rw [t10, ad8]; exact ok (by omega) (by omega))
      (by rw [t10, mt, x0]; exact ok (by omega) (by omega)) (by rw [t10, ad8, mt, y0]; exact ok (by omega) (by omega))
    rw [t10, ad8, mt (BitVec.ofNat 64 a), x0, mt (BitVec.ofNat 64 (a + 8)), y0, mt, mt] at hu
    rw [t10, ad8] at u10
    rw [t10, mt, x0] at u29
    rw [t10, ad8, mt, y0] at u30
    have mu' : ∀ a, u.getMem a = s.getMem a := fun a => (mu a).trans (mt a)
    have kx := hK x hx
    have ky := hK y hy
    unfold keyAt at kx ky
    have bx := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).isLt
    have bY := (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).isLt
    -- no mark for this pair: go on
    have goN : ∀ v k, Stp image b k 53 clT s v → k ≤ 10 → K x ≠ K y → v.getReg .x10 = BitVec.ofNat 64 (a + 8) → v.getReg .x17 = s.getReg .x17 → (∀ a, v.getMem a = s.getMem a) →
        ∃ t k, k ≤ 18 * (y :: l).length + 1 ∧ Stp image b k 71 clT s t ∧ t.getReg .x17 = (if ∃ j, tw K (x :: y :: l) j then 1#64 else s.getReg .x17) ∧ Mk eb m (tw K (x :: y :: l)) s t := by
      intro v k hv hk hne v10 v17 mv
      obtain ⟨z, k', hk', hz, z17, mz⟩ := ih (s := v) (x := y) (a := a + 8) hv.pc v10 (by rw [hv.keep .x12, r12]; congr 1; omega) ((hv.keep .x31).trans r31) (by omega) (by omega) (by omega)
        (hA1.same mv) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (hK.same mv)
      have e : ∀ j, tw K (x :: y :: l) j ↔ tw K (y :: l) j := fun j => by simp [tw, hne]
      refine ⟨z, k + k', by omega, hv.trans hz clT, ?_, (Mk.refl (P := fun _ => False) mv (fun _ => id)).trans mz (fun j => by rw [e]; simp)⟩
      rw [z17, v17]; simp only [e]
    have j1 := ht.trans hu clT
    by_cases c1 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
    · rw [if_pos c1] at hu j1
      obtain ⟨v, hv, mv⟩ := sT3 hc u hu.pc (by rw [u29, ad8]; exact ok (by omega) (by omega)) (by rw [u30, ad8]; exact ok (by omega) (by omega))
      rw [u29, u30, ad8, ad8, mu', mu'] at hv
      have mv' : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (mu' a)
      have j2 := j1.trans hv clT
      have v10 := (hv.keep .x10).trans u10
      have v17 : v.getReg .x17 = s.getReg .x17 := by rw [hv.keep .x17, hu.keep .x17, ht.keep .x17]
      by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))
      · rw [if_pos c2] at hv j2
        have hk : K x = K y := by rw [← kx, ← ky, c1, c2]
        have v29 := (hv.keep .x29).trans u29
        have v30 := (hv.keep .x30).trans u30
        obtain ⟨w, hw, w17, mw⟩ := sT4 hc v hv.pc (by rw [v29, ad8]; exact ok (by omega) (by omega)) (by rw [v30, ad8]; exact ok (by omega) (by omega))
          (by rw [v29, v30, ad8, ad8]; exact ne' (by omega) (by omega) (by omega))
        have j3 := j2.trans hw clT
        have mk1 : Mk eb m (fun j => j = x ∨ j = y) s w := fun q => by
          rw [mw, v29, v30, ad8, ad8, j2.keep .x31, r31, mv', mv', mv']
          by_cases q1 : q = BitVec.ofNat 64 (eb + 24 * y + 16)
          · rw [if_pos q1, if_pos ⟨y, hy, Or.inr rfl, q1⟩, q1]
          · by_cases q2 : q = BitVec.ofNat 64 (eb + 24 * x + 16)
            · rw [if_neg q1, if_pos q2, if_pos ⟨x, hx, Or.inl rfl, q2⟩, q2]
            · rw [if_neg q1, if_neg q2, if_neg]
              rintro ⟨j, -, rfl | rfl, e⟩
              · exact q2 e
              · exact q1 e
        obtain ⟨z, k', hk', hz, z17, mz⟩ := ih (s := w) (x := y) (a := a + 8) hw.pc ((hw.keep .x10).trans v10) (by rw [j3.keep .x12, r12]; congr 1; omega) ((j3.keep .x31).trans r31) (by omega)
          (by omega) (by omega) (mk1.arr (leM eB) (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega) hA1) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (mk1.ks (leM eB) hK)
        refine ⟨z, 1 + 6 + 3 + 8 + k', by omega, j3.trans hz clT, ?_, mk1.trans mz (fun j => by simp [tw, hk])⟩
        rw [z17, w17, ite_self, if_pos ⟨x, Or.inl ⟨hk, Or.inl rfl⟩⟩]
      · rw [if_neg c2] at j2
        have c2' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).toNat := fun e => c2 (BitVec.eq_of_toNat_eq e)
        have c1' := congrArg BitVec.toNat c1
        exact goN v _ j2 (by omega) (by omega) v10 v17 mv'
    · rw [if_neg c1] at j1
      have c1' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat := fun e => c1 (BitVec.eq_of_toNat_eq e)
      exact goN u _ j1 (by omega) (by omega) u10 (by rw [hu.keep .x17, ht.keep .x17]) mu'

theorem subL : ∀ r ∈ Reg.x12 :: clP, r ∈ leafClob := by decide

/-- **`so_fill`.** -/
theorem fillS (hc : SortBody image b) {a eb m : Nat} (a8 : a % 8 = 0) (ab : a + 8 * m + 8 ≤ 0xfd0000) : ∀ (N : Nat) {s : MachineState} {i : Nat}, i + N + 1 = m → s.pc = ad b 4 →
    s.getReg .x5 = BitVec.ofNat 64 (a + 8 * i) → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * m) → s.getReg .x13 = BitVec.ofNat 64 (eb + 24 * i) →
    ∃ t, Stp image b (4 * (N + 1)) 8 [.x5, .x13] s t ∧ Arr t (a + 8 * i) (ptr eb (List.range' i (N + 1))) ∧ MemEqOutside [(a + 8 * i, a + 8 * m)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro N
  induction N with
  | zero =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, -, -, mt⟩ := sF hc s hpc (by rw [r5]; exact ok (by omega) (by omega))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at ht
    rw [r5, r13] at mt
    exact ⟨t, ht, arr_cons.mpr ⟨by rw [mt, if_pos rfl], Arr.nil _ _⟩, memOut mt (by omega) (by omega)⟩
  | succ N ih =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, t5, t13, mt⟩ := sF hc s hpc (by rw [r5]; exact ok (by omega) (by omega))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at ht
    rw [r5, r13] at mt
    obtain ⟨u, hu, au, ou⟩ := ih (s := t) (i := i + 1) (by omega) ht.pc (by rw [t5, r5, ad8]; congr 1) ((ht.keep .x6).trans r6) (by rw [t13, r13, ad8]; congr 1)
    have j := ht.trans hu [.x5, .x13]
    rw [show 4 + 4 * (N + 1) = 4 * (N + 1 + 1) by omega] at j
    refine ⟨u, j, ?_, fun x hx => ?_⟩
    · rw [List.range'_succ]
      refine arr_cons.mpr ⟨?_, au⟩
      rw [ou _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), mt, if_pos rfl]
    · rw [outMono ou (by omega) le_rfl x hx, memOut mt (v := a + 8 * m) (by omega) (by omega) x hx]

open Classical in
/-- **The sort of `ms_twins`**, from its first instruction after the array addresses are set: `m` entries at `eb`, arrays at `a` and `c`. The entries keep their values; the twin bit
is set exactly where a value occurs twice, and a7 tells if there is such an entry. -/
theorem sort_spec (hc : CodeAt image b CODE_sort) {s : MachineState} {a c eb m : Nat} (g : Geo a c eb m) (hpc : s.pc = b) (r25 : s.getReg .x25 = BitVec.ofNat 64 m)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r17 : s.getReg .x17 = 0#64) :
    ∃ t k, k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 ∧ SafeSteps image s k k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if Dup (keyAt s eb) m j then tbit else 0#64) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have ab := g.ab
  have cb := g.cb
  have eB := g.eB
  obtain ⟨s1, h1, e12, m1⟩ := sA hc s (by rw [hpc]; exact (BitVec.add_zero b).symm)
  rw [r25, bv_shl_ofNat_eq _ 3 (by omega) (by omega)] at h1 e12
  -- the return
  have fin : ∀ (t : MachineState) (k : Nat), Stp image b k 71 (.x12 :: clP) s t →
      ∃ u, SafeSteps image s (k + 1) (k + 1) u ∧ (∀ r, u.getReg r = t.getReg r) ∧ (∀ w, u.getMem w = t.getMem w) ∧ u.pc = s.getReg .x1 &&& ~~~1#64 := fun t k h =>
    ⟨_, h.run.trans (SafeSteps.of_ret hc 71 rfl t h.pc), fun r => MachineState.getReg_setPC .., fun w => MachineState.getMem_setPC .., by rw [← h.keep .x1]; rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos (by simp)] at h1
    obtain ⟨u, su, ru, mu, pu⟩ := fin s1 2 ⟨h1.run, h1.pc, h1.regs.mono (by decide)⟩
    refine ⟨u, 3, by omega, su, by rw [ru, h1.keep .x17, r17, if_neg (by simp)], fun j hj => absurd hj (Nat.not_lt_zero j), pu, fun r hr => ?_, fun w _ => by rw [mu, m1]⟩
    rw [ru]; exact h1.regs r (fun h => hr (subL r (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))))
  have ne0 : ¬ BitVec.ofNat 64 (m * 2 ^ 3) = 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    simp at this; omega
  rw [if_neg ne0] at h1
  obtain ⟨s2, h2, e5, e6, m2⟩ := sB (Or.inl hc) s1 h1.pc
  obtain ⟨N, hN⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s3, h3, a3, o3⟩ := fillS (Or.inl hc) g.a8 ab N (s := s2) (i := 0) (by omega) h2.pc (by rw [e5, h1.keep .x10, r10]; rfl) (by rw [e6, h1.keep .x10, r10, e12, ad8]; congr 1; omega)
    (by rw [h2.keep .x13, h1.keep .x13, r13]; rfl)
  obtain ⟨s4, h4, e14, m4⟩ := sG (Or.inl hc) s3 h3.pc
  have j4 := ((h1.trans h2 (.x12 :: clP)).trans h3 (.x12 :: clP)).trans h4 (.x12 :: clP)
  have k4 : ∀ r ∈ [Reg.x10, .x11], s4.getReg r = s.getReg r := fun r hr =>
    (h4.regs r (by revert r; decide)).trans ((h3.regs r (by revert r; decide)).trans ((h2.regs r (by revert r; decide)).trans (h1.regs r (by revert r; decide))))
  have f12 : s4.getReg .x12 = BitVec.ofNat 64 (8 * m) := by rw [h4.keep .x12, h3.keep .x12, h2.keep .x12, e12]; congr 1; omega
  have o4 : MemEqOutside [(a, a + 8 * m)] s s4 := fun w hw => by rw [m4, o3 w hw, m2, m1]
  have K0 : Ks s eb m (keyAt s eb) := fun _ _ => rfl
  rw [← hN, ← List.range_eq_range'] at a3
  obtain ⟨s5, k5, l, a', hk5, h5, ha', f10, a5, p5, t5, K5, o5⟩ := passS (Or.inl hc) (Nat.clog 2 m) (s := s4) (w := 1) (R := m) (l := List.range m) g (by omega) (by omega)
    (by rw [Nat.one_mul]; exact Nat.le_pow_clog (by omega) m) (by omega) List.length_range h4.pc e14 f12 (by rw [k4 _ (by simp), r10]) (by rw [k4 _ (by simp), r11]) (a3.same m4)
    (fun x hx => List.mem_range.mp hx) (K0.out o4 (leM eB) g.ae.symm) (runs_one _ _)
  obtain ⟨s6, h6, g12, g17, g31, m6⟩ := sT0 hc s5 h5.pc
  have hl : l.length = m := by rw [p5.length_eq, List.length_range]
  obtain ⟨x, l, rfl⟩ : ∃ x l', l = x :: l' := by
    cases l with
    | nil => simp at hl; omega
    | cons x l => exact ⟨x, l, rfl⟩
  rw [List.length_cons] at hl
  have ga : a' % 8 = 0 ∧ a' + 8 * m + 8 ≤ 0xfd0000 ∧ (a' + 8 * m ≤ eb ∨ eb + 24 * m ≤ a') := by
    rcases ha' with rfl | rfl
    · exact ⟨g.a8, ab, g.ae⟩
    · exact ⟨g.c8, cb, g.ce⟩
  obtain ⟨s7, k7, hk7, h7, g7, mk7⟩ := twinS hc g.e8 eB l (s := s6) (x := x) (a := a') h6.pc ((h6.keep .x10).trans f10)
    (by
      rw [g12, f10, h5.keep .x12, f12, ad8]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat]; omega)
    g31 ga.1 (by omega) (by omega) (a5.same m6) (fun j hj => List.mem_range.mp (p5.mem_iff.mp hj)) (p5.nodup_iff.mpr List.nodup_range) (K5.same m6)
  have tw' := tw_iff_dup p5 t5
  have o6 : MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s s6 := fun w hw => by
    rw [m6, o5 w hw, o4 w (fun r hr => hw r (by simp at hr ⊢; tauto))]
  have hE : ∀ y, eb ≤ y → y < eb + 24 * m → s6.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 h2 => o6 _ (fun r hr => by
    have ae := g.ae
    have ce := g.ce
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [tn (by omega)]
    rcases hr with rfl | rfl <;> dsimp only <;> omega)
  have j7 := ((j4.trans h5 (.x12 :: clP)).trans h6 (.x12 :: clP)).trans h7 (.x12 :: clP)
  obtain ⟨u, su, ru, mu, pu⟩ := fin s7 _ j7
  refine ⟨u, _, ?_, su, ?_, fun j hj => ⟨?_, ?_, ?_⟩, pu, fun r hr => ?_, fun w hw => ?_⟩
  · omega
  · rw [ru, g7, g17]; simp only [tw']
  · rw [mu, mk7.other (leM eB) (by omega) (fun i hi => by omega), hE _ (by omega) (by omega)]
  · rw [mu, mk7.other (leM eB) (by omega) (fun i hi => by omega), hE _ (by omega) (by omega)]
  · rw [mu, mk7.last (leM eB) hj, hE _ (by omega) (by omega)]; simp only [tw', hj, true_and]
  · rw [ru]; exact j7.regs r (fun h => hr (subL r h))
  · rw [mu, mk7 w, if_neg, o6 w (fun r hr => hw r (by simp at hr ⊢; tauto))]
    rintro ⟨j, hj, -, rfl⟩
    have := hw (eb, eb + 24 * m) (by simp)
    rw [tn (by omega)] at this; dsimp only at this; omega

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrTwins
