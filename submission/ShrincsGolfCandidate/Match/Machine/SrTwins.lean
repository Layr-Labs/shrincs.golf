-- PiHiker, modified 2026-12-15. Share the pass proof, parameterize the mark, and verify a shorter native sorter tail.
-- PiHiker, modified 2026-12-15. Adjust the two sorter exits after shortening the search block.
-- Based on @rayonx PR 942 and PiHiker PR 940, Layr-Labs/shrincs.golf (Apache-2.0).
-- PiHiker, modified 2026-12-15. Factor the sort proof after the first two instructions and prove the x12 entry.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Ring
import ShrincsGolfCandidate.S2795.Machine.Defs
import Mathlib.Data.Nat.Log
import ShrincsGolfCandidate.Match.Machine.VmSafe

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
open ShrincsGolfCandidate.S2795.Machine.Base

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

section E1SrMemPred

/-! # Memory-predicate-parameterized execution (`MSteps`, `MSimRun`, `SimImpl`) -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.Base

def Oblig.holdsM (M : Nat → Nat → Prop) (s : MachineState) : Oblig → Prop
  | .valid a w => accessValid (a.eval s) w = true ∧ M (a.eval s).toNat w
  | .align8 b => (b.eval s).toNat % 8 = 0
  | .ne a b => a.eval s ≠ b.eval s

theorem Oblig.holdsM_toHolds {M : Nat → Nat → Prop} {s : MachineState} {o : Oblig} (h : o.holdsM M s) :
    o.holds s := by
  cases o with
  | valid _ _ => exact h.1
  | align8 _ => exact h
  | ne _ _ => exact h

def Oblig.allM (M : Nat → Nat → Prop) (s : MachineState) : List Oblig → Prop
  | [] => True
  | [o] => o.holdsM M s
  | o :: os => o.holdsM M s ∧ Oblig.allM M s os

theorem Oblig.allM_iff (M : Nat → Nat → Prop) (s : MachineState) (os : List Oblig) :
    Oblig.allM M s os ↔ ∀ o ∈ os, o.holdsM M s := by
  induction os with
  | nil => simp [Oblig.allM]
  | cons o os ih =>
    cases os with
    | nil => simp [Oblig.allM]
    | cons o' os' => simp only [Oblig.allM] at ih ⊢; simp [ih]

def Result.obligsM (M : Nat → Nat → Prop) (r : Result) (s : MachineState) : Prop :=
  Oblig.allM M s r.st.obl

theorem Oblig.holdsM_setPC (M : Nat → Nat → Prop) (s : MachineState) (pc : Word) (o : Oblig) :
    o.holdsM M (s.setPC pc) ↔ o.holdsM M s := by
  cases o <;> simp only [Oblig.holdsM, Addr.eval_setPC, E.eval_setPC]

theorem Oblig.allM_setPC (M : Nat → Nat → Prop) (s : MachineState) (pc : Word) (os : List Oblig) :
    Oblig.allM M (s.setPC pc) os ↔ Oblig.allM M s os := by
  rw [Oblig.allM_iff, Oblig.allM_iff]
  exact forall_congr' fun o => forall_congr' fun _ => Oblig.holdsM_setPC M s pc o

def Micro.holdsM (M : Nat → Nat → Prop) (s : MachineState) : Micro → Prop
  | .load k _ rs off => M (s.getReg rs + off).toNat k.width
  | .store k rs1 _ off => M (s.getReg rs1 + off).toNat k.width
  | _ => True

end ShrincsGolfCandidate.M167_2832.Machine.Rv

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

abbrev MemPred := Nat → Nat → Prop

def M_any : MemPred := fun _ _ => True

def M_vm : MemPred := fun a w => a + w ≤ VmSafe.VM_LO ∨ VmSafe.VM_HI ≤ a

/-- Predicate allowing all low/search-workspace memory `< 0xdd3000` (`srTabHi`). -/
abbrev LoM (M : MemPred) : Prop := ∀ a w, a + w ≤ 0xdd3000 → M a w

theorem loM_any : LoM M_any := fun _ _ _ => trivial

theorem loM_vm : LoM M_vm := fun a w h => Or.inl (by unfold VmSafe.VM_LO; omega)

def MInstr (M : MemPred) (s : MachineState) : Instruction → Prop
  | .base i =>
    match memAccess s i with
    | some (addr, w, _) => M addr.toNat w
    | none => True
  | .word _ _ _ _ => True
  | .sraiw _ _ _ => True

def MHash (M : MemPred) (s : MachineState) : Prop :=
  M (s.getReg .x10).toNat (s.getReg .x11).toNat ∧ M (s.getReg .x12).toNat 32

theorem MInstr_mono {M₁ M₂ : MemPred} (himp : ∀ a w, M₁ a w → M₂ a w)
    {s : MachineState} {i : Instruction} (h : MInstr M₁ s i) : MInstr M₂ s i := by
  cases i with
  | base j =>
    cases j <;> simp only [MInstr, memAccess] at h ⊢ <;> first | trivial | exact himp _ _ h
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

theorem MInstr_toSafe {s : MachineState} {i : Instruction} (h : MInstr M_vm s i) :
    VmSafe.SafeInstr s i := by
  cases i with
  | base j =>
    cases j <;> simp only [MInstr, VmSafe.SafeInstr, memAccess, M_vm, VmSafe.SafeWord] at h ⊢ <;>
      first | trivial | omega
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

theorem MInstr_setPC {M : MemPred} {s : MachineState} {pc : Word} {i : Instruction}
    (h : MInstr M s i) : MInstr M (s.setPC pc) i := by
  cases i with
  | base j => cases j <;> simp only [MInstr, memAccess, MachineState.getReg_setPC] at h ⊢ <;> exact h
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

theorem MHash_toSafe {s : MachineState} (h : MHash M_vm s) : VmSafe.SafeHash s := h

inductive MSteps (M : MemPred) (image : Image) : MachineState → Nat → Nat → MachineState → Prop where
  | refl (s : MachineState) : MSteps M image s 0 0 s
  | step {s t u : MachineState} {i : Instruction} {k c : Nat}
      (hf : fetch image s = some i) (hs : ordinaryStep s i = some t)
      (hm : MInstr M s i) (tail : MSteps M image t k c u) :
      MSteps M image s (k + 1) (instructionCycles i + c) u

theorem MSteps.of_eq {M : MemPred} {image : Image} {s t : MachineState} {k c k' c' : Nat}
    (h : MSteps M image s k c t) (hk : k = k') (hc : c = c') : MSteps M image s k' c' t := by
  subst hk hc; exact h

theorem MSteps.trans {M : MemPred} {image : Image} {s t u : MachineState} {k₁ c₁ k₂ c₂ : Nat}
    (h₁ : MSteps M image s k₁ c₁ t) (h₂ : MSteps M image t k₂ c₂ u) :
    MSteps M image s (k₁ + k₂) (c₁ + c₂) u := by
  induction h₁ with
  | refl => simpa using h₂
  | @step s t u i k c hf hs hm _ ih =>
    exact MSteps.of_eq (MSteps.step hf hs hm (ih h₂)) (by omega) (by omega)

theorem MSteps.mono {M₁ M₂ : MemPred} (himp : ∀ a w, M₁ a w → M₂ a w)
    {image : Image} {s t : MachineState} {k c : Nat} (h : MSteps M₁ image s k c t) :
    MSteps M₂ image s k c t := by
  induction h with
  | refl s => exact .refl s
  | step hf hs hm _ ih => exact .step hf hs (MInstr_mono himp hm) ih

theorem MSteps.toSteps {M : MemPred} {image : Image} {s t : MachineState} {k c : Nat}
    (h : MSteps M image s k c t) : Steps image s k c t := by
  induction h with
  | refl s => exact .refl s
  | step hf hs _ _ ih => exact .step hf hs ih

theorem MInstr_any (s : MachineState) (i : Instruction) : MInstr M_any s i := by
  cases i with
  | base j => cases j <;> simp [MInstr, memAccess, M_any]
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

theorem Steps.toMSteps_any {image : Image} {s t : MachineState} {k c : Nat}
    (h : Steps image s k c t) : MSteps M_any image s k c t := by
  induction h with
  | refl s => exact .refl s
  | step hf hs _ ih => exact .step hf hs (MInstr_any _ _) ih

theorem MSteps.toSafeSteps {image : Image} {s t : MachineState} {k c : Nat}
    (h : MSteps M_vm image s k c t) : VmSafe.SafeSteps image s k c t := by
  induction h with
  | refl s => exact .refl s
  | step hf hs hm _ ih => exact .step hf hs (MInstr_toSafe hm) ih

theorem MSteps.of_ret {M : MemPred} {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    MSteps M image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_ret]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact MSteps.step hf hs trivial (MSteps.refl _)

/-- `image` matches `code` from index 1 onward (`pc + 4#64`), skipping index 0 (e.g. hot slot 222). -/
def CodeAt1 (image : Image) (pc : Word) (code : List (BitVec 32)) : Prop :=
  0x1000 ≤ pc.toNat ∧ pc.toNat % 4 = 0 ∧ pc.toNat + 4 * code.length < 2 ^ 64 ∧
    code.drop 1 <+: image.code.drop ((pc.toNat - 0x1000) / 4 + 1)

theorem CodeAt.toCodeAt1 {image : Image} {pc : Word} {code : List (BitVec 32)}
    (h : CodeAt image pc code) : CodeAt1 image pc code := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  cases code with
  | nil => exact List.nil_prefix
  | cons w ws =>
    rw [← List.drop_drop]
    obtain ⟨t, ht⟩ := h.2.2.2
    rw [← ht]
    exact ⟨t, by simp⟩

theorem CodeAt1.of_drop1 {image : Image} {pc : Word} {code : List (BitVec 32)}
    (h1 : 0x1000 ≤ pc.toNat) (h2 : pc.toNat % 4 = 0) (h3 : pc.toNat + 4 * code.length < 2 ^ 64)
    (hne : 1 ≤ code.length) (h4 : CodeAt image (pc + 4#64) (code.drop 1)) : CodeAt1 image pc code := by
  refine ⟨h1, h2, h3, ?_⟩
  have hp4 : (pc + 4#64).toNat = pc.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#64 : Word).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hpref := h4.2.2.2
  rwa [hp4, show (pc.toNat + 4 - 0x1000) / 4 = (pc.toNat - 0x1000) / 4 + 1 by omega] at hpref

theorem CodeAt1.take {image : Image} {pc : Word} {code : List (BitVec 32)}
    (h : CodeAt1 image pc code) (n : Nat) : CodeAt1 image pc (code.take n) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · have hlen : (code.take n).length ≤ code.length := by simp [List.length_take]
    omega
  · cases n with
    | zero => simp
    | succ m =>
      have hdrop : (code.take (m + 1)).drop 1 = (code.drop 1).take m := by
        cases code with
        | nil => simp
        | cons w ws => simp
      rw [hdrop]
      exact (List.take_prefix m (code.drop 1)).trans h4

theorem CodeAt1.sub {image : Image} {pc : Word} {code : List (BitVec 32)}
    (h : CodeAt1 image pc code) (i n : Nat) (hi : 1 ≤ i) (hl : i + n ≤ code.length) :
    CodeAt image (pc + BitVec.ofNat 64 (4 * i)) ((code.drop i).take n) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hi4 : (pc + BitVec.ofNat 64 (4 * i)).toNat = pc.toNat + 4 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hlen : ((code.drop i).take n).length ≤ n := List.length_take_le n _
    omega
  · rw [hi4, show (pc.toNat + 4 * i - 0x1000) / 4 = ((pc.toNat - 0x1000) / 4 + 1) + (i - 1) by omega,
      ← List.drop_drop]
    obtain ⟨t, ht⟩ := h4
    rw [← ht, List.drop_append_of_le_length (by simp; omega), List.drop_drop, show 1 + (i - 1) = i by omega]
    exact ⟨(code.drop i).drop n ++ t, by rw [← List.append_assoc, List.take_append_drop]⟩

theorem CodeAt1.fetch_at {image : Image} {pc : Word} {code : List (BitVec 32)}
    (h : CodeAt1 image pc code) (i : Nat) (w : BitVec 32) (hi : 1 ≤ i) (hw : code[i]? = some w)
    (s : MachineState) (hpc : s.pc = pc + BitVec.ofNat 64 (4 * i)) :
    fetch image s = decodeInstruction w := by
  have hlt : i < code.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hw; cases hw
  have hsub := h.sub i 1 hi (by omega)
  have h0 : ((code.drop i).take 1)[0]? = some w := by simp [hw]
  exact CodeAt.fetch_at hsub 0 w h0 s (by simpa using hpc)

theorem MSteps.of_ret1 {M : MemPred} {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt1 image base code) (idx : Nat) (hi : 1 ≤ idx) (hw : code[idx]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    MSteps M image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [hcode.fetch_at idx _ hi hw s hpc, decode_ret]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact MSteps.step hf hs trivial (MSteps.refl _)

theorem MSteps.of_jal {M : MemPred} {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    MSteps M image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact MSteps.step hf hs trivial (MSteps.refl _)

theorem MSteps.of_jal_ra {M : MemPred} {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) :
    MSteps M image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) :=
  MSteps.of_jal hf

theorem MSteps.of_jr {M : MemPred} {image : Image} {s : MachineState} {rs1 : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs1 0#12))) :
    MSteps M image s 1 1 (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) =
      some (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact MSteps.step hf hs trivial (MSteps.refl _)

theorem LoadKind.width_pos (k : LoadKind) : 0 < k.width := by cases k <;> decide
theorem StoreKind.width_pos (k : StoreKind) : 0 < k.width := by cases k <;> decide

set_option maxHeartbeats 1000000 in
theorem classify_holdsM {M : MemPred} {i : Instruction} {m : Micro} (h : classify i = some m)
    {s : MachineState} (hs : m.holdsM M s) : MInstr M s i := by
  cases i with
  | base i =>
    cases i <;> simp only [classify, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      first | trivial | exact hs
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

def symMicroConstLe (hi : Nat) (σ : SymState) : Micro → Bool
  | .load k _ rs off =>
    let a := norm (mkAdd (σ.regs.get rs) (.c off))
    match a.base with | none => decide (a.off.toNat + k.width ≤ hi) | some _ => true
  | .store k rs1 _ off =>
    let a := norm (mkAdd (σ.regs.get rs1) (.c off))
    match a.base with | none => decide (a.off.toNat + k.width ≤ hi) | some _ => true
  | _ => true

def symRunConstLe (hi : Nat) (cfg : Config) : List (BitVec 32) → Word → Nat → SymState → Bool
  | [], _, _, _ => true
  | _, _, 0, _ => true
  | w :: ws, pc, fuel + 1, σ =>
    match decodeInstruction w with
    | none => false
    | some i =>
      if isEcall i then true
      else match classify i with
      | none => false
      | some m =>
        symMicroConstLe hi σ m &&
        match symMicro cfg pc σ m with
        | none => false
        | some (σ', none) => symRunConstLe hi cfg ws (pc + 4) fuel σ'
        | some (_, some _) => true

theorem checkValid_holdsM {M : MemPred} {hi : Nat}
    (hlo : ∀ a w, 0 < w → a + w ≤ hi → M a w)
    {σ σ₁ : SymState} {a : Addr} {w : Nat} (hw : 0 < w)
    (h : checkValid σ a w = some σ₁)
    (hcs : match a.base with | none => decide (a.off.toNat + w ≤ hi) = true | some _ => True)
    (s : MachineState) (hobl : ∀ o ∈ σ₁.obl, o.holdsM M s) :
    M (a.eval s).toNat w := by
  unfold checkValid at h
  cases hb : a.base with
  | none =>
    simp only [hb] at h hcs
    simp only [Addr.eval, hb]
    exact hlo _ _ hw (of_decide_eq_true hcs)
  | some b =>
    simp only [hb, Option.some.injEq] at h; subst h
    exact (hobl _ (SymState.addObl_mem_obl _ _)).2

theorem symMicro_holdsM {M : MemPred} {hi : Nat}
    (hlo : ∀ a w, 0 < w → a + w ≤ hi → M a w)
    {cfg : Config} {pc : Word} {σ σ' : SymState} {m : Micro} {ctl : Option E}
    (h : symMicro cfg pc σ m = some (σ', ctl)) (hcs : symMicroConstLe hi σ m = true)
    (s : MachineState) (hobl : ∀ o ∈ σ'.obl, o.holdsM M s) :
    m.holdsM M (σ.toState s pc) := by
  cases m with
  | load k rd rs off =>
    simp only [symMicro] at h
    split at h
    · cases h
    · rename_i σ₁ hcv
      have haddr : (norm (mkAdd (σ.regs.get rs) (.c off))).eval s = (σ.toState s pc).getReg rs + off := by
        rw [norm_eval, mkAdd_eval]; simp [E.eval]
      have hcs' : match (norm (mkAdd (σ.regs.get rs) (.c off))).base with
          | none => decide ((norm (mkAdd (σ.regs.get rs) (.c off))).off.toNat + k.width ≤ hi) = true
          | some _ => True := by
        simp only [symMicroConstLe] at hcs
        cases hb : (norm (mkAdd (σ.regs.get rs) (.c off))).base <;> simp [hb] at hcs ⊢
        exact hcs
      simp only [Micro.holdsM, ← haddr]
      split at h
      · split at h
        · cases h
        · rename_i v os hr; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact checkValid_holdsM hlo (by cases k <;> decide) hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₁ os ho))
      · generalize hsk : subKey σ₁ (norm (mkAdd (σ.regs.get rs) (E.c off))) = p at h
        obtain ⟨σ₂, key, bo⟩ := p; simp only at h
        split at h
        · cases h
        · rename_i w os hr; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact checkValid_holdsM hlo (by cases k <;> decide) hcv hcs' s
            (fun o ho => hobl o (SymState.addObls_sub σ₂ os (VmSafe.subKey_sub hsk ho)))
  | store k rs1 rs2 off =>
    simp only [symMicro] at h
    split at h
    · cases h
    · rename_i σ₁ hcv
      have haddr : (norm (mkAdd (σ.regs.get rs1) (.c off))).eval s = (σ.toState s pc).getReg rs1 + off := by
        rw [norm_eval, mkAdd_eval]; simp [E.eval]
      have hcs' : match (norm (mkAdd (σ.regs.get rs1) (.c off))).base with
          | none => decide ((norm (mkAdd (σ.regs.get rs1) (.c off))).off.toNat + k.width ≤ hi) = true
          | some _ => True := by
        simp only [symMicroConstLe] at hcs
        cases hb : (norm (mkAdd (σ.regs.get rs1) (.c off))).base <;> simp [hb] at hcs ⊢
        exact hcs
      simp only [Micro.holdsM, ← haddr]
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact checkValid_holdsM hlo (by cases k <;> decide) hcv hcs' s hobl
      · generalize hsk : subKey σ₁ (norm (mkAdd (σ.regs.get rs1) (E.c off))) = p at h
        obtain ⟨σ₂, key, bo⟩ := p; simp only at h
        split at h
        · cases h
        · rename_i old os hr; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact checkValid_holdsM hlo (by cases k <;> decide) hcv hcs' s
            (fun o ho => hobl o (SymState.addObls_sub σ₂ os (VmSafe.subKey_sub hsk ho)))
  | _ => trivial

theorem symRunAux_msteps_sound (M : MemPred) (hi : Nat)
    (hlo : ∀ a w, 0 < w → a + w ≤ hi → M a w)
    (cfg : Config) (image : Image) (s : MachineState) :
    ∀ (code : List (BitVec 32)) (pc : Word) (fuel : Nat) (σ : SymState) (r : Result),
      symRunAux cfg code pc fuel σ = some r →
      symRunConstLe hi cfg code pc fuel σ = true →
      CodeAt image pc code →
      (∀ o ∈ r.st.obl, o.holdsM M s) →
      MSteps M image (σ.toState s pc) r.steps r.cycles (r.toState s) ∧ σ.obl ⊆ r.st.obl ∧
        (r.stop = .ecall → fetch image (r.toState s) = some (.base .ECALL)) := by
  intro code
  induction code with
  | nil =>
    intro pc fuel σ r h _ _ _
    cases fuel <;> simp only [symRunAux, Option.some.injEq] at h <;> subst h <;>
      exact ⟨MSteps.refl _, List.Subset.refl _, by simp⟩
  | cons w ws ih =>
    intro pc fuel σ r h hcs hcode hobl
    cases fuel with
    | zero =>
      simp only [symRunAux, Option.some.injEq] at h; subst h
      exact ⟨MSteps.refl _, List.Subset.refl _, by simp⟩
    | succ f =>
      simp only [symRunAux] at h
      simp only [symRunConstLe] at hcs
      split at h
      · cases h
      · rename_i i hdec
        simp only [hdec] at hcs
        split at h
        · rename_i he
          simp only [Option.some.injEq] at h; subst h
          refine ⟨MSteps.refl _, List.Subset.refl _, fun _ => ?_⟩
          rw [hcode.fetch _ rfl, hdec, isEcall_eq he]
        · rename_i hne
          simp only [hne] at hcs
          split at h
          · cases h
          · rename_i m hcl
            simp only [hcl] at hcs
            have ⟨hcs_m, hcs_rest⟩ : symMicroConstLe hi σ m = true ∧
                (match symMicro cfg pc σ m with | none => false | some (σ', none) => symRunConstLe hi cfg ws (pc + 4) f σ' | some (_, some _) => true) = true := by
              cases hmcs : symMicroConstLe hi σ m
              · simp [hmcs] at hcs
              · simp only [hmcs, Bool.true_and] at hcs; exact ⟨rfl, hcs⟩
            split at h
            · cases h
            · rename_i σ' hm
              simp only [hm] at hcs_rest
              split at h
              · cases h
              · rename_i r' hr'
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨hsteps, hsub, hec⟩ := ih (pc + 4) f σ' r' hr' hcs_rest hcode.tail hobl
                obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => Oblig.holdsM_toHolds (hobl o (hsub ho)))
                have hsafe := symMicro_holdsM hlo hm hcs_m s (fun o ho => hobl o (hsub ho))
                refine ⟨?_, List.Subset.trans hsub' hsub, hec⟩
                refine MSteps.step ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_holdsM hcl hsafe) hsteps
                rw [classify_sound hcl, hexec]; rfl
            · rename_i σ' t hm
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => Oblig.holdsM_toHolds (hobl o ho))
              have hsafe := symMicro_holdsM hlo hm hcs_m s hobl
              refine ⟨?_, hsub', ?_⟩
              · refine MSteps.step (i := i) ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_holdsM hcl hsafe) (MSteps.refl _)
                rw [classify_sound hcl, hexec]; rfl
              · intro hst; cases m <;> cases hst

theorem symRun_msteps_sound {M : MemPred} {cfg : Config} {image : Image} {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} (hi : Nat) (hlo : ∀ a w, 0 < w → a + w ≤ hi → M a w)
    (hrun : symRun cfg code pc fuel = some r)
    (hcode : CodeAt image pc code) (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsM M s)
    (hcs : symRunConstLe hi cfg code pc fuel SymState.init = true := by decide) :
    MSteps M image s r.steps r.cycles (r.toState s) := by
  have := (symRunAux_msteps_sound M hi hlo cfg image s code pc fuel _ r hrun hcs hcode
    ((Oblig.allM_iff M s _).mp hobl)).1
  rwa [← hpc, SymState.init_toState] at this

theorem MSteps.relocate {M : MemPred} {image : Image} {sub : List (BitVec 32)} {pc : Word}
    (hcode : CodeAt image pc sub) (hindep : allPcIndep sub = true)
    {s t : MachineState} {k cyc : Nat}
    (h : MSteps M ⟨sub, []⟩ s k cyc t) :
    MSteps M image (s.setPC (s.pc + (pc - 0x1000#64))) k cyc (t.setPC (t.pc + (pc - 0x1000#64))) := by
  induction h with
  | refl u => exact MSteps.refl _
  | @step u v w i k c hf hs hm _ ih =>
    unfold Riscv.fetch at hf
    split_ifs at hf with hpc
    cases hget : sub[(u.pc.toNat - 0x1000) / 4]? with
    | none => rw [hget] at hf; cases hf
    | some word =>
      rw [hget] at hf; dsimp only at hf
      have hmem : word ∈ sub := List.mem_of_getElem? hget
      have hind : pcIndep i = true := by
        have hall := List.all_eq_true.mp hindep word hmem
        simpa [hf] using hall
      set idx := (u.pc.toNat - 0x1000) / 4
      have hupc : u.pc.toNat = 0x1000 + 4 * idx := by omega
      have hidx_lt : idx < sub.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
      have hpc_eq : u.pc + (pc - 0x1000#64) = pc + BitVec.ofNat 64 (4 * idx) := by
        have hb1 := hcode.1; have hb3 := hcode.2.2.1
        have hsub_toNat : (pc - 0x1000#64).toNat = pc.toNat - 0x1000 := by
          rw [BitVec.toNat_sub]
          have h1000 : (0x1000#64).toNat = 0x1000 := rfl
          have hblt := pc.isLt; rw [h1000]; omega
        have h4i : 4 * idx < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsub_toNat, hupc, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h4i]
        have heq : 0x1000 + 4 * idx + (pc.toNat - 0x1000) = pc.toNat + 4 * idx := by omega
        rw [heq]
      have hf' : fetch image (u.setPC (u.pc + (pc - 0x1000#64))) = some i := by
        rw [CodeAt.fetch_at hcode idx word hget _ hpc_eq, hf]
      exact MSteps.step hf' (ordinaryStep_reloc (pc - 0x1000#64) hind hs) (MInstr_setPC hm) ih

theorem symRun_msteps_reloc_lo {M : MemPred} {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} (hi : Nat) (hlo : ∀ a w, 0 < w → a + w ≤ hi → M a w)
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsM M s)
    (hcs : symRunConstLe hi cfg sub 0x1000#64 fuel SymState.init = true := by decide) :
    MSteps M image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hcode0 : CodeAt ⟨sub, []⟩ 0x1000#64 sub := by
    refine ⟨by decide, by decide, ?_, by simp⟩
    have h1 := hcode.1; have h3 := hcode.2.2.1; have h4 : (0x1000#64 : Word).toNat = 0x1000 := rfl; omega
  have hsteps := symRun_msteps_sound hi hlo hrun hcode0 (s.setPC 0x1000#64) rfl
    ((Oblig.allM_setPC M s 0x1000#64 r.st.obl).mpr hobl) hcs
  have hrel := MSteps.relocate hcode hindep hsteps
  have hstart : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

theorem symRun_msteps_reloc {M : MemPred} {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsM M s)
    (hcs : symRunConstLe 0 cfg sub 0x1000#64 fuel SymState.init = true := by decide) :
    MSteps M image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) :=
  symRun_msteps_reloc_lo 0 (fun _ _ hw h => by omega) hrun hindep hcode s hpc hobl hcs

theorem symRun_msteps_reloc_sr {M : MemPred} {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} (hlo : LoM M)
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsM M s)
    (hcs : symRunConstLe 0xdd3000 cfg sub 0x1000#64 fuel SymState.init = true := by decide) :
    MSteps M image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) :=
  symRun_msteps_reloc_lo 0xdd3000 (fun a w _ h => hlo a w h) hrun hindep hcode s hpc hobl hcs

/-! ### Inductive `MSimRun0` and `MSimRun` -/

inductive MSimRun0 (M : MemPred) (image : Image) : MachineState → {α : Type} → OracleComp HashSpec α →
    Nat → (MachineState → α → ExecCost → Prop) → Prop where
  | of_steps_val {s t : MachineState} {k cyc : Nat} {α : Type}
      (val : α) (h : MSteps M image s k cyc t) :
      MSimRun0 M image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩)
  | of_hash {s : MachineState} {q : Query}
      (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
      (hv : hashArgumentsValid s = true) (hm : MHash M s) (hq : hashInput s = q) :
      MSimRun0 M image s (hQuery q) 1
        (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩)
  | bind_var {s : MachineState} {α β : Type}
      {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
      {m₁ M' : Nat} {m₂ : MachineState → α → ExecCost → Nat}
      {P₁ : MachineState → α → ExecCost → Prop}
      {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
      (h₁ : MSimRun0 M image s ideal₁ m₁ P₁) (hm : m₁ ≤ M')
      (hbound : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → c₁.steps + m₂ t a c₁ ≤ M')
      (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
        MSimRun0 M image t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) :
      MSimRun0 M image s (ideal₁ >>= ideal₂) M'
        (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
          P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ t a c₁ ∧ c = c₁.add c₂)
  | ghost {s : MachineState} {α γ : Type} (g0 : γ) {y : OracleComp HashSpec (α × γ)} {m : Nat}
      {P : MachineState → α → ExecCost → Prop}
      (h : MSimRun0 M image s (Prod.fst <$> y) m (fun t a c => P t a c ∧ Out (Prod.fst <$> y) a)) :
      MSimRun0 M image s y m (fun t x c => P t x.1 c ∧ Out y x)
  | conseq {s : MachineState} {α : Type}
      {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
      {P₁ P₂ : MachineState → α → ExecCost → Prop}
      (h : MSimRun0 M image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
      (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
      MSimRun0 M image s ideal m₂ P₂

theorem MSimRun0.toSafeSimRun0 {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : MSimRun0 M_vm image s ideal m P) :
    VmSafe.SafeSimRun0 image s ideal m P := by
  induction hrun with
  | of_steps_val val h => exact .of_steps_val val h.toSafeSteps
  | of_hash hf ht0 hv hm hq => exact .of_hash hf ht0 hv (MHash_toSafe hm) hq
  | bind_var _ hm hbound _ ih₁ ih₂ => exact .bind_var ih₁ hm hbound ih₂
  | ghost g0 _ ih => exact .ghost g0 ih
  | conseq _ hm himp ih => exact .conseq ih hm himp

theorem MSimRun0.toSimRun0 {M : MemPred} {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : MSimRun0 M image s ideal m P) :
    SimRun0 image s ideal m P := by
  induction hrun with
  | @of_steps_val s t k cyc α val h =>
    exact SimRun0.of_steps_val val h.toSteps
  | @of_hash s q hf ht0 hv _ hq =>
    exact SimRun0.of_hash hf ht0 hv hq
  | @bind_var s α β ideal₁ ideal₂ m₁ M' m₂ P₁ P₂ _ hm hbound _ ih₁ ih₂ =>
    intro fuel hfuel γ cont R hcont
    rw [bind_assoc]
    apply ih₁ fuel (hm.trans hfuel) (fun a => ideal₂ a >>= cont) R
    intro t a c₁ hp₁ hst₁
    have hbd := hbound t a c₁ hp₁ hst₁
    apply ih₂ t a c₁ hp₁ hst₁ (fuel - c₁.steps) (by omega) cont
      (fun e b tailBlks tailCalls =>
        R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
    intro u b c₂ hp₂ hst₂
    have hc := hcont u b (c₁.add c₂) ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
      (by simp [ExecCost.add]; omega)
    rw [Nat.sub_sub]
    refine hc.conseq ?_
    intro e g tailBlks tailCalls hr
    simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr
  | @ghost s α γ g0 y m P _ ih =>
    intro fuel hfuel β cont R hcont
    classical
    have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
      rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
    obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
      ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
        dsimp only; split_ifs with h1 h2
        · exact h1
        · exact h2.choose_spec
        · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
    rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
    exact VmSafe.execSim_ghost_base g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
      ih fuel hfuel (fun a => cont (a, f a g)) R fun t a c hp hs => hcont t (a, f a g) c ⟨hp.1, hf1 a g hp.2⟩ hs
  | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm himp ih =>
    exact ih.conseq hm himp

theorem MSimRun0.bind {M : MemPred} {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : MSimRun0 M image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      MSimRun0 M image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    MSimRun0 M image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  MSimRun0.bind_var (m₂ := fun _ _ _ => m₂) h₁ (Nat.le_add_right m₁ m₂)
    (fun _ _ _ _ hst => Nat.add_le_add_right hst m₂) h₂

theorem MSimRun0.of_steps {M : MemPred} {image : Image} {s t : MachineState} {k cyc : Nat}
    (h : MSteps M image s k cyc t) :
    MSimRun0 M image s (pure ()) k (fun t' _ c => t' = t ∧ c = ⟨k, cyc, 0, 0⟩) :=
  (MSimRun0.of_steps_val () h).conseq le_rfl (fun _ _ _ ⟨h1, _, h3⟩ _ => ⟨h1, h3⟩)

theorem MSimRun0.steps_then {M : MemPred} {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : MSteps M image s k cyc t) (hr : MSimRun0 M image t ideal m P) :
    MSimRun0 M image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') := by
  have hb := MSimRun0.bind (P₂ := fun _ _ _ u a c' => P u a c') (MSimRun0.of_steps hs)
    (fun t' _ _ hp _ => hp.1.symm ▸ hr)
  rw [pure_bind] at hb
  exact hb.conseq le_rfl (fun u a c ⟨_, _, c₁, c₂, ⟨_, hc₁⟩, _, hp₂, hst₂, hc⟩ _ =>
    ⟨c₂, hp₂, hst₂, hc₁ ▸ hc⟩)

theorem MSimRun0.then_steps_var {M : MemPred} {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m M' : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : MSimRun0 M image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M' ∧ MSteps M image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    MSimRun0 M image s ideal (m + M') Q := by
  have hb := MSimRun0.bind (P₂ := fun _ a c₁ u a' c₂ => a' = a ∧ Q u a (c₁.add c₂)) hr
    (fun t a c₁ hp hst => by
      obtain ⟨k, cyc, u, hk, hsteps, hq⟩ := hs t a c₁ hp hst
      exact (MSimRun0.of_steps_val a hsteps).conseq hk
        (fun u' a' c₂ ⟨hu', ha', hc₂⟩ _ => ⟨ha', hu' ▸ hc₂ ▸ hq⟩))
  rw [bind_pure] at hb
  exact hb.conseq le_rfl (fun u a c ⟨_, a', c₁, c₂, _, _, ⟨ha', hq⟩, _, hc⟩ _ =>
    hc ▸ ha' ▸ hq)

theorem MSimRun0.then_steps {M : MemPred} {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {f : MachineState → MachineState}
    (hr : MSimRun0 M image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → MSteps M image t k cyc (f t)) :
    MSimRun0 M image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) :=
  hr.then_steps_var (M' := k) (fun t a c hp hst => ⟨k, cyc, f t, le_rfl, hs t a c hp hst, ⟨t, c, hp, hst, rfl, rfl⟩⟩)

theorem MSimRun0.map {M : MemPred} {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : MSimRun0 M image s ideal m P) (f : α → β) :
    MSimRun0 M image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  rw [map_eq_bind_pure_comp]
  have hb := MSimRun0.bind (P₂ := fun t a _ u b c₂ => u = t ∧ b = f a ∧ c₂ = ⟨0, 0, 0, 0⟩) hr
    (fun t a _ _ _ => MSimRun0.of_steps_val (f a) (MSteps.refl t))
  exact hb.conseq (by omega) (fun u b c ⟨t, a, c₁, c₂, hp, _, ⟨hu, hb', hc₂⟩, _, hc⟩ _ =>
    ⟨a, hu ▸ (by simpa [ExecCost.add, hc₂] using hc) ▸ hp, hb'⟩)

def MSimRun (M : MemPred) (image : Image) (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (maxSteps : Nat)
    (Post : MachineState → α → ExecCost → Prop) : Prop :=
  MSimRun0 M image s ideal maxSteps (fun t a c => Post t a c ∧ Out ideal a)

theorem MSimRun.toSimRun {M : MemPred} {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : MSimRun M image s ideal m P) : SimRun image s ideal m P :=
  h.toSimRun0

theorem MSimRun.toSafeSimRun {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : MSimRun M_vm image s ideal m P) : VmSafe.SafeSimRun image s ideal m P :=
  h.toSafeSimRun0

theorem MSimRun.conseq {M : MemPred} {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
    {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (h : MSimRun M image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
    MSimRun M image s ideal m₂ P₂ :=
  MSimRun0.conseq h hm fun t a c ⟨hp, ho⟩ hs => ⟨himp t a c hp hs, ho⟩

theorem MSimRun.inv {M : MemPred} {image : Image} {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (h : MSimRun M image s ideal m P) (hQ : PathInv Q ideal) :
    MSimRun M image s ideal m (fun t a c => P t a c ∧ Q a) :=
  MSimRun0.conseq h le_rfl fun _ _ _ hp _ => ⟨⟨hp.1, hp.2 Q hQ⟩, hp.2⟩

theorem MSimRun.of_steps_val {M : MemPred} {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type}
    (val : α) (h : MSteps M image s k cyc t) :
    MSimRun M image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩) :=
  (MSimRun0.of_steps_val val h).conseq le_rfl fun _ _ _ hp _ => ⟨hp, hp.2.1 ▸ Out.pure val⟩

theorem MSimRun.of_hash {M : MemPred} {image : Image} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hm : MHash M s) (hq : hashInput s = q) :
    MSimRun M image s (hQuery q) 1
      (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩) :=
  (MSimRun0.of_hash hf ht0 hv hm hq).conseq le_rfl fun _ a _ hp _ => ⟨hp, fun _ hQ => hQ a⟩

theorem MSimRun.steps_then {M : MemPred} {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : MSteps M image s k cyc t) (hr : MSimRun M image t ideal m P) :
    MSimRun M image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') :=
  (MSimRun0.steps_then hs hr).conseq le_rfl fun _ _ _ ⟨c', ⟨hp, ho⟩, h1, h2⟩ _ => ⟨⟨c', hp, h1, h2⟩, ho⟩

theorem MSimRun.then_steps_var {M : MemPred} {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m M' : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : MSimRun M image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M' ∧ MSteps M image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    MSimRun M image s ideal (m + M') Q :=
  MSimRun0.then_steps_var hr fun t a c ⟨hp, ho⟩ hst =>
    let ⟨k, cyc, u, hk, hs', hq⟩ := hs t a c hp hst
    ⟨k, cyc, u, hk, hs', hq, ho⟩

theorem MSimRun.then_steps {M : MemPred} {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop} {f : MachineState → MachineState}
    (hr : MSimRun M image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → MSteps M image t k cyc (f t)) :
    MSimRun M image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) :=
  (MSimRun0.then_steps hr fun t a c hp hst => hs t a c hp.1 hst).conseq le_rfl
    fun _ _ _ ⟨t, c', ⟨hp, ho⟩, h1, h2, h3⟩ _ => ⟨⟨t, c', hp, h1, h2, h3⟩, ho⟩

theorem MSimRun.bind_var {M : MemPred} {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ M' : Nat} {m₂ : MachineState → α → ExecCost → Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : MSimRun M image s ideal₁ m₁ P₁) (hm : m₁ ≤ M')
    (hbound : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → c₁.steps + m₂ t a c₁ ≤ M')
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      MSimRun M image t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) :
    MSimRun M image s (ideal₁ >>= ideal₂) M'
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ t a c₁ ∧ c = c₁.add c₂) :=
  (MSimRun0.bind_var h₁ hm (fun t a c₁ hp hst => hbound t a c₁ hp.1 hst)
    (fun t a c₁ hp hst => h₂ t a c₁ hp.1 hst)).conseq le_rfl
    fun _ _ _ ⟨t, a, c₁, c₂, ⟨hp₁, ho₁⟩, hs₁, ⟨hp₂, ho₂⟩, hs₂, hc⟩ _ =>
      ⟨⟨t, a, c₁, c₂, hp₁, hs₁, hp₂, hs₂, hc⟩, ho₁.bind ho₂⟩

theorem MSimRun.bind {M : MemPred} {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : MSimRun M image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      MSimRun M image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    MSimRun M image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  h₁.bind_var (Nat.le_add_right m₁ m₂) (fun _ _ _ _ hst => Nat.add_le_add_right hst m₂) h₂

theorem MSimRun.bind_flat {M : MemPred} {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : MSimRun M image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      MSimRun M image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    MSimRun M image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq

theorem MSimRun.map {M : MemPred} {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : MSimRun M image s ideal m P) (f : α → β) :
    MSimRun M image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) :=
  (MSimRun0.map hr f).conseq le_rfl fun _ _ _ ⟨a, ⟨hp, ho⟩, hf⟩ _ =>
    ⟨⟨a, hp, hf⟩, by rw [map_eq_bind_pure_comp]; exact hf ▸ Out.bind ho (Out.pure (f a))⟩

theorem MSimRun.steps_run {M : MemPred} {image : Image} {s t : MachineState} {k cyc m M' : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hs : MSteps M image s k cyc t)
    (hr : MSimRun M image t ideal m (fun u a c => P u a ((ExecCost.mk k cyc 0 0).add c)))
    (hM : k + m ≤ M') : MSimRun M image s ideal M' P :=
  (MSimRun.steps_then hs hr).conseq hM fun _ _ _ ⟨_, hp, _, hc⟩ _ => hc ▸ hp

/-! ### Abstract simulation backend (`SimImpl`) supporting both `SimRun` and `MSimRun M` -/

structure SimImpl (M : MemPred) where
  Run : Image → MachineState → {α : Type} → OracleComp HashSpec α → Nat →
    (MachineState → α → ExecCost → Prop) → Prop
  conseq : ∀ {image : Image} {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
      {m₁ m₂ : Nat} {P₁ P₂ : MachineState → α → ExecCost → Prop},
    Run image s ideal m₁ P₁ → m₁ ≤ m₂ →
    (∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) →
    Run image s ideal m₂ P₂
  inv : ∀ {image : Image} {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
      {m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : α → Prop},
    Run image s ideal m P → PathInv Q ideal →
    Run image s ideal m (fun t a c => P t a c ∧ Q a)
  of_steps_val : ∀ {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type} (val : α),
    MSteps M image s k cyc t →
    Run image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩)
  of_hash : ∀ {image : Image} {s : MachineState} {q : Query},
    fetch image s = some (.base .ECALL) → s.getReg .x5 = 0#64 →
    hashArgumentsValid s = true → MHash M s → hashInput s = q →
    Run image s (hQuery q) 1
      (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩)
  steps_then : ∀ {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type}
      {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop},
    MSteps M image s k cyc t → Run image t ideal m P →
    Run image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c')
  bind_var : ∀ {image : Image} {s : MachineState} {α β : Type}
      {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
      {m₁ M' : Nat} {m₂ : MachineState → α → ExecCost → Nat}
      {P₁ : MachineState → α → ExecCost → Prop}
      {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop},
    Run image s ideal₁ m₁ P₁ → m₁ ≤ M' →
    (∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → c₁.steps + m₂ t a c₁ ≤ M') →
    (∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → Run image t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) →
    Run image s (ideal₁ >>= ideal₂) M'
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ t a c₁ ∧ c = c₁.add c₂)

def SimImpl.plain : SimImpl M_any where
  Run := SimRun
  conseq := fun h hm himp => SimRun.conseq h hm himp
  inv := fun h hQ => SimRun.inv h hQ
  of_steps_val := fun val h => SimRun.of_steps_val val h.toSteps
  of_hash := fun hf ht0 hv _ hq => SimRun.of_hash hf ht0 hv hq
  steps_then := fun hs hr => SimRun.steps_then hs.toSteps hr
  bind_var := by
    intro image s α β ideal₁ ideal₂ m₁ M' m₂ P₁ P₂ h₁ hm hbound h₂ fuel hfuel γ cont R hcont
    rw [bind_assoc]
    apply h₁ fuel (hm.trans hfuel) (fun a => ideal₂ a >>= cont) R
    rintro t a c₁ ⟨hp₁, ho₁⟩ hst₁
    have hbd := hbound t a c₁ hp₁ hst₁
    apply h₂ t a c₁ hp₁ hst₁ (fuel - c₁.steps) (by omega) cont
      (fun e b tailBlks tailCalls =>
        R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
    rintro u b c₂ ⟨hp₂, ho₂⟩ hst₂
    have hc := hcont u b (c₁.add c₂) ⟨⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩, ho₁.bind ho₂⟩
      (by simp only [ExecCost.add]; omega)
    rw [Nat.sub_sub]
    refine hc.conseq ?_
    intro e g tailBlks tailCalls hr
    simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr

def SimImpl.mem (M : MemPred) : SimImpl M where
  Run := MSimRun M
  conseq := fun h hm himp => MSimRun.conseq h hm himp
  inv := fun h hQ => MSimRun.inv h hQ
  of_steps_val := fun val h => MSimRun.of_steps_val val h
  of_hash := fun hf ht0 hv hm hq => MSimRun.of_hash hf ht0 hv hm hq
  steps_then := fun hs hr => MSimRun.steps_then hs hr
  bind_var := fun h₁ hm hbound h₂ => MSimRun.bind_var h₁ hm hbound h₂

theorem SimImpl.bind {M : MemPred} (I : SimImpl M) {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : I.Run image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → I.Run image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    I.Run image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  I.bind_var h₁ (Nat.le_add_right m₁ m₂) (fun _ _ _ _ hst => Nat.add_le_add_right hst m₂) h₂

theorem SimImpl.then_steps {M : MemPred} (I : SimImpl M) {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop} {f : MachineState → MachineState}
    (hr : I.Run image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → MSteps M image t k cyc (f t)) :
    I.Run image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) := by
  have hb := I.bind (P₂ := fun t a _ u a' c₂ => u = f t ∧ a' = a ∧ c₂ = ⟨k, cyc, 0, 0⟩) hr
    (fun t a c₁ hp hst => I.of_steps_val a (hs t a c₁ hp hst))
  rw [bind_pure] at hb
  exact I.conseq hb le_rfl fun u a c ⟨t, a', c₁, c₂, hp₁, hst₁, ⟨hu, ha, hc₂⟩, _, hc⟩ _ =>
    ⟨t, c₁, ha ▸ hp₁, hst₁, hu, hc₂ ▸ hc⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrMemPred

section E1SrSortBlk

/-! # Tree search: straight-line blocks of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

abbrev ss (i n : Nat) : List (BitVec 32) := (CODE_sort.drop i).take n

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
  run : Steps image s n n t
  pc : t.pc = ad b p
  regs : RegsPreserved cl s t

/-- Memory-predicated version of `Stp`. -/
structure StpM (M : MemPred) (image : Image) (b : Word) (n p : Nat) (cl : List Reg) (s t : MachineState) : Prop where
  run : MSteps M image s n n t
  pc : t.pc = ad b p
  regs : RegsPreserved cl s t

theorem StpM.toStp {M : MemPred} {n p : Nat} {cl : List Reg} {s t : MachineState}
    (h : StpM M image b n p cl s t) : Stp image b n p cl s t :=
  ⟨h.run.toSteps, h.pc, h.regs⟩

/-- The address is a word of memory. -/
abbrev Ok (a : Word) : Prop := accessValid a 8 = true

/-- The address is a valid 8-byte word satisfying `M`. -/
abbrev OkM (M : MemPred) (a : Word) : Prop := accessValid a 8 = true ∧ M a.toNat 8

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

theorem sA {M : MemPred} (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 0) :
    ∃ t, StpM M image b 2 (if s.getReg .x25 <<< 3 = 0#64 then 71 else 2) [.x12] s t ∧
      t.getReg .x12 = s.getReg .x25 <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bA rfl (CodeAt.sub hc 0 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bA.res, E.eval]; exact pcT (by sr_c) rfl rfl

/-- Guest sorter, with its three configurable instructions. -/
abbrev sortBody (entryWord exitA exitT : BitVec 32) : List (BitVec 32) := [
  entryWord, exitA, 0x00050293#32, 0x00c50333#32, 0x00d2b023#32, 0x01868693#32, 0x00828293#32, 0xfe62eae3#32,
  0x00800713#32, 0x08c77e63#32, 0x00000293#32, 0x00e287b3#32, 0x00c7e463#32, 0x00060793#32, 0x00e78833#32, 0x00c86463#32,
  0x00060813#32, 0x00550333#32, 0x00558e33#32, 0x00080293#32, 0x010586b3#32, 0x00f503b3#32, 0x00038793#32, 0x01050833#32,
  0x00033e83#32, 0x0003bf03#32, 0x02f37863#32, 0x0303f063#32, 0x000eb883#32, 0x000f3f83#32, 0x01f8ea63#32, 0x01f89e63#32,
  0x008eb883#32, 0x008f3f83#32, 0x011fe863#32, 0x01de3023#32, 0x00830313#32, 0x00c0006f#32, 0x01ee3023#32, 0x00838393#32,
  0x008e0e13#32, 0xfade6ee3#32, 0xf8c2e2e3#32, 0x00050293#32, 0x00058513#32, 0x00028593#32, 0x00171713#32, 0xf69ff06f#32,
  0x00000893#32, 0x00c50633#32, 0xff860613#32, 0x00100f93#32, 0x030f9f93#32, exitT, 0x00053e83#32, 0x00853f03#32,
  0x00850513#32, 0x000eb283#32, 0x000f3303#32, 0xfe6294e3#32, 0x008eb283#32, 0x008f3303#32, 0xfc629ee3#32, 0x00100893#32,
  0x010eb283#32, 0x01f2e2b3#32, 0x005eb823#32, 0x010f3283#32, 0x01f2e2b3#32, 0x005f3823#32, 0xfbdff06f#32
]

/-- The merge passes end at word 48 in both programs. -/
abbrev sortPre (entryWord exitA : BitVec 32) :=
  (sortBody entryWord exitA 0#32).take 48

/-- Native sort. The two halfword writes replace two read, modify and write sequences. -/
abbrev CODE_sort12 : List (BitVec 32) :=
  sortPre 0x00361613#32 0xfe060263#32 ++ [
  0x00000893#32, 0x00c50633#32, 0xff860613#32, 0xf0c57e63#32, 0x00053e83#32, 0x00853f03#32,
  0x00850513#32, 0x000eb283#32, 0x000f3303#32, 0xfe6294e3#32, 0x008eb283#32, 0x008f3303#32,
  0xfc629ee3#32, 0x00100893#32, 0x011e9b23#32, 0x011f1b23#32, 0xfcdff06f#32
]

/-- Exit displacement in words modulo 2^62. From 0x1b18 this reaches 0x1300. -/
abbrev sortExit : Nat := 2^62 - 518

shrincs_block bA12 := symRun {} (CODE_sort12.take 2) 0x1000#64 9

theorem sA12 {M : MemPred} (hc : CodeAt image b CODE_sort12) (s : MachineState) (hpc : s.pc = ad b 0) :
    ∃ t, StpM M image b 2 (if s.getReg .x12 <<< 3 = 0#64 then sortExit else 2) [.x12] s t ∧
      t.getReg .x12 = s.getReg .x12 <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bA12 rfl (CodeAt.sub hc 0 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bA12.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sB {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 2) :
    ∃ t, StpM M image b 2 4 [.x5, .x6] s t ∧
      t.getReg .x5 = s.getReg .x10 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bB rfl (CodeAt.sub hc 2 2 (by show 2 + 2 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bB.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sF {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 4) (h : OkM M (s.getReg .x5)) :
    ∃ t, StpM M image b 4 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 4 else 8) [.x5, .x13] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      t.getReg .x13 = s.getReg .x13 + 24#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then s.getReg .x13 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bF rfl (CodeAt.sub hc 4 4 (by show 4 + 4 ≤ 48; decide)) s hpc (by simp only [Result.obligsM, bF.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bF.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bF.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sG {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 8) :
    ∃ t, StpM M image b 1 9 [.x14] s t ∧
      t.getReg .x14 = 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bG rfl (CodeAt.sub hc 8 1 (by show 8 + 1 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bG.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sP {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 9) :
    ∃ t, StpM M image b 1 (if (s.getReg .x14).toNat < (s.getReg .x12).toNat then 10 else 48) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bP rfl (CodeAt.sub hc 9 1 (by show 9 + 1 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sP2 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 10) :
    ∃ t, StpM M image b 1 11 [.x5] s t ∧
      t.getReg .x5 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bP2 rfl (CodeAt.sub hc 10 1 (by show 10 + 1 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR1 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 11) :
    ∃ t, StpM M image b 2 (if (s.getReg .x5 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 14 else 13) [.x15] s t ∧
      t.getReg .x15 = s.getReg .x5 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bR1 rfl (CodeAt.sub hc 11 2 (by show 11 + 2 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR1.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sR2 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 13) :
    ∃ t, StpM M image b 1 14 [.x15] s t ∧
      t.getReg .x15 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bR2 rfl (CodeAt.sub hc 13 1 (by show 13 + 1 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR3 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 14) :
    ∃ t, StpM M image b 2 (if (s.getReg .x15 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 17 else 16) [.x16] s t ∧
      t.getReg .x16 = s.getReg .x15 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bR3 rfl (CodeAt.sub hc 14 2 (by show 14 + 2 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR3.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sR4 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 16) :
    ∃ t, StpM M image b 1 17 [.x16] s t ∧
      t.getReg .x16 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bR4 rfl (CodeAt.sub hc 16 1 (by show 16 + 1 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR5 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 17) :
    ∃ t, StpM M image b 7 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧
      t.getReg .x5 = s.getReg .x16 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x5 ∧
      t.getReg .x7 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x13 = s.getReg .x11 + s.getReg .x16 ∧
      t.getReg .x15 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x10 + s.getReg .x16 ∧
      t.getReg .x28 = s.getReg .x11 + s.getReg .x5 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bR5 rfl (CodeAt.sub hc 17 7 (by show 17 + 7 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sS1 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 24) (h1 : OkM M (s.getReg .x6)) (h2 : OkM M (s.getReg .x7)) :
    ∃ t, StpM M image b 3 (if (s.getReg .x6).toNat < (s.getReg .x15).toNat then 27 else 38) [.x29, .x30] s t ∧
      t.getReg .x29 = s.getMem (s.getReg .x6) ∧
      t.getReg .x30 = s.getMem (s.getReg .x7) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bS1 rfl (CodeAt.sub hc 24 3 (by show 24 + 3 ≤ 48; decide)) s hpc (by simp only [Result.obligsM, bS1.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS1.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sS2 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, StpM M image b 1 (if (s.getReg .x7).toNat < (s.getReg .x16).toNat then 28 else 35) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bS2 rfl (CodeAt.sub hc 27 1 (by show 27 + 1 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sS3 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 28) (h1 : OkM M (s.getReg .x29)) (h2 : OkM M (s.getReg .x30)) :
    ∃ t, StpM M image b 3 (if (s.getMem (s.getReg .x29)).toNat < (s.getMem (s.getReg .x30)).toNat then 35 else 31) [.x17, .x31] s t ∧
      t.getReg .x17 = s.getMem (s.getReg .x29) ∧
      t.getReg .x31 = s.getMem (s.getReg .x30) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bS3 rfl (CodeAt.sub hc 28 3 (by show 28 + 3 ≤ 48; decide)) s hpc (by simp only [Result.obligsM, bS3.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS3.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sS4 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 31) :
    ∃ t, StpM M image b 1 (if s.getReg .x17 = s.getReg .x31 then 32 else 38) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bS4 rfl (CodeAt.sub hc 31 1 (by show 31 + 1 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS4.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sS5 {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 32) (h1 : OkM M (s.getReg .x29 + 8#64)) (h2 : OkM M (s.getReg .x30 + 8#64)) :
    ∃ t, StpM M image b 3 (if (s.getMem (s.getReg .x30 + 8#64)).toNat < (s.getMem (s.getReg .x29 + 8#64)).toNat then 38 else 35) [.x17, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bS5 rfl (CodeAt.sub hc 32 3 (by show 32 + 3 ≤ 48; decide)) s hpc (by simp only [Result.obligsM, bS5.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS5.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sL {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 35) (h : OkM M (s.getReg .x28)) :
    ∃ t, StpM M image b 3 40 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x6 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x29 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bL rfl (CodeAt.sub hc 35 3 (by show 35 + 3 ≤ 48; decide)) s hpc (by simp only [Result.obligsM, bL.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bL.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sRt {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 38) (h : OkM M (s.getReg .x28)) :
    ∃ t, StpM M image b 4 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x7, .x28] s t ∧
      t.getReg .x7 = s.getReg .x7 + 8#64 ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x30 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bRt rfl (CodeAt.sub hc 38 4 (by show 38 + 4 ≤ 48; decide)) s hpc (by simp only [Result.obligsM, bRt.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bRt.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bRt.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sQ {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 40) :
    ∃ t, StpM M image b 2 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x28] s t ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bQ rfl (CodeAt.sub hc 40 2 (by show 40 + 2 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bQ.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sE {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 42) :
    ∃ t, StpM M image b 1 (if (s.getReg .x5).toNat < (s.getReg .x12).toNat then 11 else 43) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bE rfl (CodeAt.sub hc 42 1 (by show 42 + 1 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bE.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sW {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) (s : MachineState) (hpc : s.pc = ad b 43) :
    ∃ t, StpM M image b 5 9 [.x5, .x10, .x11, .x14] s t ∧
      t.getReg .x10 = s.getReg .x11 ∧
      t.getReg .x11 = s.getReg .x10 ∧
      t.getReg .x14 = s.getReg .x14 <<< 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bW rfl (CodeAt.sub hc 43 5 (by show 43 + 5 ≤ 48; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bW.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT0 {M : MemPred} {entryWord exitA exitT : BitVec 32} (hc : CodeAt image b (sortBody entryWord exitA exitT)) (s : MachineState) (hpc : s.pc = ad b 48) :
    ∃ t, StpM M image b 5 53 [.x12, .x17, .x31] s t ∧
      t.getReg .x12 = s.getReg .x10 + s.getReg .x12 + 18446744073709551608#64 ∧
      t.getReg .x17 = 0#64 ∧
      t.getReg .x31 = 1#64 <<< 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bT0 rfl (CodeAt.sub hc 48 5 (by show 48 + 5 ≤ 71; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT1 {M : MemPred} (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 53) :
    ∃ t, StpM M image b 1 (if (s.getReg .x10).toNat < (s.getReg .x12).toNat then 54 else 71) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bT1 rfl (CodeAt.sub hc 53 1 (by show 53 + 1 ≤ 72; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT1.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block bT112 := symRun {} ((CODE_sort12.drop 51).take 1) 0x1000#64 9

theorem sT112 {M : MemPred} (hc : CodeAt image b CODE_sort12) (s : MachineState) (hpc : s.pc = ad b 51) :
    ∃ t, StpM M image b 1 (if (s.getReg .x10).toNat < (s.getReg .x12).toNat then 52 else sortExit) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bT112 rfl (CodeAt.sub hc 51 1 (by show 51 + 1 ≤ 65; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT112.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sT2 {M : MemPred} {entryWord exitA exitT : BitVec 32} (hc : CodeAt image b (sortBody entryWord exitA exitT)) (s : MachineState) (hpc : s.pc = ad b 54)
    (h1 : OkM M (s.getReg .x10)) (h2 : OkM M (s.getReg .x10 + 8#64)) (h3 : OkM M (s.getMem (s.getReg .x10))) (h4 : OkM M (s.getMem (s.getReg .x10 + 8#64))) :
    ∃ t, StpM M image b 6 (if s.getMem (s.getMem (s.getReg .x10)) = s.getMem (s.getMem (s.getReg .x10 + 8#64)) then 60 else 53) [.x5, .x6, .x10, .x29, .x30] s t ∧
      t.getReg .x10 = s.getReg .x10 + 8#64 ∧
      t.getReg .x29 = s.getMem (s.getReg .x10) ∧
      t.getReg .x30 = s.getMem (s.getReg .x10 + 8#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bT2 rfl (CodeAt.sub hc 54 6 (by show 54 + 6 ≤ 71; decide)) s hpc (by simp only [Result.obligsM, bT2.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sT3 {M : MemPred} {entryWord exitA exitT : BitVec 32} (hc : CodeAt image b (sortBody entryWord exitA exitT)) (s : MachineState) (hpc : s.pc = ad b 60) (h1 : OkM M (s.getReg .x29 + 8#64)) (h2 : OkM M (s.getReg .x30 + 8#64)) :
    ∃ t, StpM M image b 3 (if s.getMem (s.getReg .x29 + 8#64) = s.getMem (s.getReg .x30 + 8#64) then 63 else 53) [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bT3 rfl (CodeAt.sub hc 60 3 (by show 60 + 3 ≤ 71; decide)) s hpc (by simp only [Result.obligsM, bT3.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT3.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sT4 {M : MemPred} {entryWord exitA exitT : BitVec 32} (hc : CodeAt image b (sortBody entryWord exitA exitT)) (s : MachineState) (hpc : s.pc = ad b 63)
    (h1 : OkM M (s.getReg .x29 + 16#64)) (h2 : OkM M (s.getReg .x30 + 16#64)) (hn : s.getReg .x30 + 16#64 ≠ s.getReg .x29 + 16#64) :
    ∃ t, StpM M image b 8 53 [.x5, .x17] s t ∧
      t.getReg .x17 = 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x30 + 16#64 then s.getMem (s.getReg .x30 + 16#64) ||| s.getReg .x31 else if a = s.getReg .x29 + 16#64 then s.getMem (s.getReg .x29 + 16#64) ||| s.getReg .x31 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bT4 rfl (CodeAt.sub hc 63 8 (by show 63 + 8 ≤ 71; decide)) s hpc (by simp only [Result.obligsM, bT4.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨hn, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bT4.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [bT4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block bH0 := symRun {} ((CODE_sort12.drop 48).take 3) 0x1000#64 5
shrincs_block bH2 := symRun {} ((CODE_sort12.drop 52).take 6) 0x1000#64 9
shrincs_block bH3 := symRun {} ((CODE_sort12.drop 58).take 3) 0x1000#64 9
shrincs_block bH4 := symRun { noAlias := true } ((CODE_sort12.drop 61).take 4) 0x1000#64 8

theorem sH0 {M : MemPred} (hc : CodeAt image b CODE_sort12) (s : MachineState) (hpc : s.pc = ad b 48) :
    ∃ t, StpM M image b 3 51 [.x12, .x17, .x31] s t ∧
      t.getReg .x12 = s.getReg .x10 + s.getReg .x12 + 18446744073709551608#64 ∧
      t.getReg .x17 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bH0 rfl (CodeAt.sub hc 48 3 (by show 48 + 3 ≤ 65; decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bH0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sH2 {M : MemPred} (hc : CodeAt image b CODE_sort12) (s : MachineState) (hpc : s.pc = ad b 52)
    (h1 : OkM M (s.getReg .x10)) (h2 : OkM M (s.getReg .x10 + 8#64)) (h3 : OkM M (s.getMem (s.getReg .x10))) (h4 : OkM M (s.getMem (s.getReg .x10 + 8#64))) :
    ∃ t, StpM M image b 6 (if s.getMem (s.getMem (s.getReg .x10)) = s.getMem (s.getMem (s.getReg .x10 + 8#64)) then 58 else 51) [.x5, .x6, .x10, .x29, .x30] s t ∧
      t.getReg .x10 = s.getReg .x10 + 8#64 ∧
      t.getReg .x29 = s.getMem (s.getReg .x10) ∧
      t.getReg .x30 = s.getMem (s.getReg .x10 + 8#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bH2 rfl (CodeAt.sub hc 52 6 (by show 52 + 6 ≤ 65; decide)) s hpc (by simp only [Result.obligsM, bH2.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bH2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sH3 {M : MemPred} (hc : CodeAt image b CODE_sort12) (s : MachineState) (hpc : s.pc = ad b 58) (h1 : OkM M (s.getReg .x29 + 8#64)) (h2 : OkM M (s.getReg .x30 + 8#64)) :
    ∃ t, StpM M image b 3 (if s.getMem (s.getReg .x29 + 8#64) = s.getMem (s.getReg .x30 + 8#64) then 61 else 51) [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc bH3 rfl (CodeAt.sub hc 58 3 (by show 58 + 3 ≤ 65; decide)) s hpc (by simp only [Result.obligsM, bH3.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bH3.res, E.eval]; exact pcF (by sr_c) rfl rfl

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrSortBlk

section E1SrSortRun

/-! # Tree search: the merge loops of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-! ### Words, steps, arrays -/

theorem tn {x : Nat} (h : x ≤ MEMORY_BYTES) : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at h; omega)
theorem ok {x : Nat} (h8 : x % 8 = 0) (h : x + 8 ≤ MEMORY_BYTES) : Ok (BitVec.ofNat 64 x) := accessValid_of_align8 h8 h
theorem okM {M : MemPred} {x : Nat} (h8 : x % 8 = 0) (h : x + 8 ≤ MEMORY_BYTES) (hm : M x 8) : OkM M (BitVec.ofNat 64 x) :=
  ⟨accessValid_of_align8 h8 h, by rwa [tn (by omega)]⟩
theorem okM_lo {M : MemPred} (hlo : LoM M) {x : Nat} (h8 : x % 8 = 0) (h : x + 8 ≤ 0xdd3000) : OkM M (BitVec.ofNat 64 x) :=
  okM h8 (by unfold MEMORY_BYTES; omega) (hlo x 8 h)
theorem ad8 (x k : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := bv_ofNat_add x k
theorem ne' {x y : Nat} (hx : x ≤ MEMORY_BYTES) (hy : y ≤ MEMORY_BYTES) (h : x ≠ y) : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun e => h (by
  rw [← tn hx, ← tn hy, e])

theorem Stp.trans {n m p q : Nat} {c₁ c₂ : List Reg} {s t u : MachineState} (h₁ : Stp image b n p c₁ s t) (h₂ : Stp image b m q c₂ t u) (c : List Reg)
    (k₁ : ∀ r ∈ c₁, r ∈ c := by decide) (k₂ : ∀ r ∈ c₂, r ∈ c := by decide) : Stp image b (n + m) q c s u :=
  ⟨h₁.run.trans h₂.run, h₂.pc, h₁.regs.trans h₂.regs k₁ k₂⟩

/-- The register `r` is not among those that changed. -/
theorem Stp.keep {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image b n p cl s t) (r : Reg) (hr : r ∉ cl := by decide) : t.getReg r = s.getReg r := h.regs r hr

theorem StpM.trans {M : MemPred} {n m p q : Nat} {c₁ c₂ : List Reg} {s t u : MachineState}
    (h₁ : StpM M image b n p c₁ s t) (h₂ : StpM M image b m q c₂ t u) (c : List Reg)
    (k₁ : ∀ r ∈ c₁, r ∈ c := by decide) (k₂ : ∀ r ∈ c₂, r ∈ c := by decide) : StpM M image b (n + m) q c s u :=
  ⟨h₁.run.trans h₂.run, h₂.pc, h₁.regs.trans h₂.regs k₁ k₂⟩

theorem StpM.keep {M : MemPred} {n p : Nat} {cl : List Reg} {s t : MachineState}
    (h : StpM M image b n p cl s t) (r : Reg) (hr : r ∉ cl := by decide) : t.getReg r = s.getReg r := h.regs r hr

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
theorem cmpS {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {s : MachineState} (hpc : s.pc = ad b 27) {eb n x y q e₂ : Nat} {K : Nat → Nat} (hK : Ks s eb n K) (hx : x < n) (hy : y < n)
    (h8 : eb % 8 = 0) (hb : eb + 24 * n ≤ MEMORY_BYTES) (heM : ∀ z, eb ≤ z → z + 8 ≤ eb + 24 * n → M z 8)
    (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r16 : s.getReg .x16 = BitVec.ofNat 64 e₂) (hq : q < e₂) (he : e₂ ≤ MEMORY_BYTES)
    (r29 : s.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x)) (r30 : s.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y)) :
    ∃ t k, k ≤ 8 ∧ StpM M image b k (if K x ≤ K y then 35 else 38) [.x17, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, h1, m1⟩ := sS2 (M := M) hc s hpc
  rw [r7, r16, tn (by omega), tn he, if_pos hq] at h1
  have k29 := (h1.keep .x29).trans r29
  have k30 := (h1.keep .x30).trans r30
  obtain ⟨s2, h2, a17, a31, m2⟩ := sS3 hc s1 h1.pc (by rw [k29]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega))) (by rw [k30]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega)))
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
  obtain ⟨s3, h3, m3⟩ := sS4 (M := M) hc s2 h2.pc
  rw [a17, a31] at h3
  by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
  · rw [if_pos c2] at h3
    have c2' := congrArg BitVec.toNat c2
    have j29 := ((h2.trans h3 [.x17, .x31]).keep .x29).trans k29
    have j30 := ((h2.trans h3 [.x17, .x31]).keep .x30).trans k30
    obtain ⟨s4, h4, m4⟩ := sS5 hc s3 h3.pc (by rw [j29, ad8]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega))) (by rw [j30, ad8]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega)))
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
theorem putL {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {s : MachineState} (hpc : s.pc = ad b 35) {p r z : Nat} (r6 : s.getReg .x6 = BitVec.ofNat 64 p) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ MEMORY_BYTES) (hrM : M r 8) :
    ∃ t, StpM M image b 5 (if r + 8 < z then 24 else 42) [.x6, .x28] s t ∧ t.getReg .x6 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x29 else s.getMem a := by
  obtain ⟨s1, h1, a6, m1⟩ := sL hc s hpc (by rw [r28]; exact okM h8 (by omega) hrM)
  obtain ⟨s2, h2, a28, m2⟩ := sQ (M := M) hc s1 h1.pc
  rw [h1.keep .x28, h1.keep .x13, r28, r13, ad8, tn (by omega), tn hz] at h2
  exact ⟨s2, h1.trans h2 _, by rw [h2.keep .x6, a6, r6, ad8], by rw [a28, h1.keep .x28, r28, ad8], fun a => by rw [m2, m1, r28]⟩

/-- One entry from the right run to the output. -/
theorem putR {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {s : MachineState} (hpc : s.pc = ad b 38) {q r z : Nat} (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ MEMORY_BYTES) (hrM : M r 8) :
    ∃ t, StpM M image b 4 (if r + 8 < z then 24 else 42) [.x7, .x28] s t ∧ t.getReg .x7 = BitVec.ofNat 64 (q + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x30 else s.getMem a := by
  obtain ⟨s1, h1, a7, a28, m1⟩ := sRt hc s hpc (by rw [r28]; exact okM h8 (by omega) hrM)
  rw [r28, r13, ad8, tn (by omega), tn hz] at h1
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
  pb : p + 8 * L.length + 8 ≤ MEMORY_BYTES
  qb : q + 8 * R.length + 8 ≤ MEMORY_BYTES
  rb : r + 8 * (L.length + R.length) ≤ MEMORY_BYTES
  eB : eb + 24 * n ≤ MEMORY_BYTES
  dp : p + 8 * L.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ p
  dq : q + 8 * R.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ q
  de : eb + 24 * n ≤ r ∨ r + 8 * (L.length + R.length) ≤ eb

structure StIM (M : MemPred) (eb n : Nat) (L R : List Nat) (p q r : Nat) : Prop where
  pM : ∀ z, p ≤ z → z + 8 ≤ p + 8 * L.length + 8 → M z 8
  qM : ∀ z, q ≤ z → z + 8 ≤ q + 8 * R.length + 8 → M z 8
  rM : ∀ z, r ≤ z → z + 8 ≤ r + 8 * (L.length + R.length) → M z 8
  eM : ∀ z, eb ≤ z → z + 8 ≤ eb + 24 * n → M z 8

theorem StIM.left {M : MemPred} {eb n p q r x : Nat} {L R : List Nat} (h : StIM M eb n (x :: L) R p q r) :
    StIM M eb n L R (p + 8) q (r + 8) :=
  ⟨fun z h1 h2 => h.pM z (by omega) (by simp only [List.length_cons]; omega), h.qM,
   fun z h1 h2 => h.rM z (by omega) (by simp only [List.length_cons]; omega), h.eM⟩

theorem StIM.right {M : MemPred} {eb n p q r y : Nat} {L R : List Nat} (h : StIM M eb n L (y :: R) p q r) :
    StIM M eb n L R p (q + 8) (r + 8) :=
  ⟨h.pM, fun z h1 h2 => h.qM z (by omega) (by simp only [List.length_cons]; omega),
   fun z h1 h2 => h.rM z (by omega) (by simp only [List.length_cons]; omega), h.eM⟩

/-- The left head `x` is the next output. -/
theorem StI.left {s u t : MachineState} {eb n p q r x : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K (x :: L) R p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t6 : t.getReg .x6 = BitVec.ofNat 64 (p + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R (p + 8) q (r + 8) := by
  have k : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (x :: L).length = L.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h15 h13 pb rb dp dq de
  exact ⟨t6, by rw [k _ (by simp), h15]; congr 1; omega, by rw [k _ (by simp), h7], by rw [k _ (by simp), h16], t28, by rw [k _ (by simp), h13]; congr 1; omega,
    ((arr_cons.mp aL).2).out hm (by simp; omega) (by simp; omega), aR.out hm (by simp; omega) (by simp; omega), fun y hy => nL y (List.mem_cons_of_mem _ hy), nR,
    ks.out hm eB (by omega), by omega, q8, by omega, e8, by omega, qb, by omega, eB, by omega, by omega, by omega⟩

/-- The right head `y` is the next output. -/
theorem StI.right {s u t : MachineState} {eb n p q r y : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K L (y :: R) p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t7 : t.getReg .x7 = BitVec.ofNat 64 (q + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R p (q + 8) (r + 8) := by
  have k : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (y :: R).length = R.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h16 h13 qb rb dp dq de
  exact ⟨by rw [k _ (by simp), h6], by rw [k _ (by simp), h15], t7, by rw [k _ (by simp), h16]; congr 1; omega, t28, by rw [k _ (by simp), h13]; congr 1; omega,
    aL.out hm (by simp; omega) (by simp; omega), ((arr_cons.mp aR).2).out hm (by simp; omega) (by simp; omega), nL, fun y hy => nR y (List.mem_cons_of_mem _ hy),
    ks.out hm eB (by omega), p8, by omega, by omega, e8, pb, by omega, by omega, eB, by omega, by omega, by omega⟩

/-- One round of `so_step`: the head `m` of the merge goes to `r`, the rests are `L'`, `R'`. -/
theorem stepS {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {s : MachineState} {eb n p q r : Nat} {K : Nat → Nat} {L R : List Nat} (hpc : s.pc = ad b 24)
    (h : StI s eb n K L R p q r) (hM : StIM M eb n L R p q r) (hne : 0 < L.length + R.length) :
    ∃ t k m L' R' p' q', k ≤ 16 ∧ StpM M image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧ L.length + R.length = L'.length + R'.length + 1 ∧
      StI t eb n K L' R' p' q' (r + 8) ∧ StIM M eb n L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
  have h' := h
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h'
  obtain ⟨u, hu, a29, a30, mu⟩ := sS1 hc s hpc (by rw [h6]; exact okM p8 (by omega) (hM.pM p le_rfl (by omega))) (by rw [h7]; exact okM q8 (by omega) (hM.qM q le_rfl (by omega)))
  rw [h6, h15, tn (by omega), tn (by omega)] at hu
  rw [h6] at a29
  rw [h7] at a30
  -- the two ways out, from a state `v` that has made its choice
  have goL : ∀ x L₁ v k, L = x :: L₁ → StpM M image b k 35 [.x17, .x29, .x30, .x31] s v → k ≤ 11 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x) →
      mrg K L R = x :: mrg K L₁ R → ∃ t k m L' R' p' q', k ≤ 16 ∧ StpM M image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ StIM M eb n L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro x L₁ v k rfl hv hk mv v29 hmr
    have hl : (x :: L₁).length = L₁.length + 1 := rfl
    obtain ⟨t, ht, t6, t28, mt⟩ := putL hc hv.pc ((hv.keep .x6).trans h6) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb (hM.rM r le_rfl (by omega))
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x29) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 5, x, L₁, R, p + 8, q, by omega, ?_, hmr, by omega, h.left hv.regs ht.regs (by decide) t6 t28 hm, hM.left, by rw [mt, if_pos rfl, v29], hm⟩
    have e : (if 0 < L₁.length + R.length then 24 else 42) = if r + 8 < r + 8 * ((x :: L₁).length + R.length) then 24 else 42 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  have goR : ∀ y R₁ v k, R = y :: R₁ → StpM M image b k 38 [.x17, .x29, .x30, .x31] s v → k ≤ 12 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y) →
      mrg K L R = y :: mrg K L R₁ → ∃ t k m L' R' p' q', k ≤ 16 ∧ StpM M image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ StIM M eb n L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro y R₁ v k rfl hv hk mv v30 hmr
    have hl : (y :: R₁).length = R₁.length + 1 := rfl
    obtain ⟨t, ht, t7, t28, mt⟩ := putR hc hv.pc ((hv.keep .x7).trans h7) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb (hM.rM r le_rfl (by omega))
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x30) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 4, y, L, R₁, p, q + 8, by omega, ?_, hmr, by omega, h.right hv.regs ht.regs (by decide) t7 t28 hm, hM.right, by rw [mt, if_pos rfl, v30], hm⟩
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
      obtain ⟨v, hv, mv⟩ := sS2 (M := M) hc u hu.pc
      rw [hu.keep .x7, hu.keep .x16, h7, h16, tn (by omega), tn (by omega), if_neg (by rw [hR]; simp)] at hv
      exact goL x L₁ v 4 hL (hu.trans hv _) (by omega) (fun a => (mv a).trans (mu a)) ((hv.keep .x29).trans (a29.trans x0)) (by rw [hL, hR, mrg_nil_right, mrg_nil_right])
    · rw [← hL, ← hR]
      have y0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      have hr : R.length = R₁.length + 1 := by rw [hR]; rfl
      obtain ⟨v, k, hk, hv, mv⟩ := cmpS hc hu.pc (ks.same mu) (nL x (by simp [hL])) (nR y (by simp [hR])) e8 eB hM.eM ((hu.keep .x7).trans h7) ((hu.keep .x16).trans h16) (by omega) (by omega)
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
theorem mergeS {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {eb n : Nat} {K : Nat → Nat} : ∀ (N : Nat) {s : MachineState} {p q r : Nat} {L R : List Nat}, L.length + R.length = N + 1 → s.pc = ad b 24 →
    StI s eb n K L R p q r → StIM M eb n L R p q r → ∃ t k, k ≤ 16 * (N + 1) ∧ StpM M image b k 42 clS s t ∧ Arr t r (ptr eb (mrg K L R)) ∧ MemEqOutside [(r, r + 8 * (N + 1))] s t := by
  intro N
  induction N with
  | zero =>
    intro s p q r L R hN hpc h hM
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, -, -, hw, ho⟩ := stepS hc hpc h hM (by omega)
    rw [if_neg (by omega)] at ht
    have e := List.eq_nil_of_length_eq_zero (l := mrg K L' R') (by rw [mrg_length]; omega)
    refine ⟨t, k, by omega, ht, ?_, ho⟩
    rw [hm, e]; exact arr_cons.mpr ⟨hw, Arr.nil _ _⟩
  | succ N ih =>
    intro s p q r L R hN hpc h hM
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, hi, hiM, hw, ho⟩ := stepS hc hpc h hM (by omega)
    have rb := h.rb
    rw [if_pos (by omega)] at ht
    obtain ⟨u, k', hk', hu, ha, ho'⟩ := ih (by omega) ht.pc hi hiM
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
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-- Two arrays for `m` pointers (one word more must be memory) and `m` entries, apart from each other. -/
structure Geo (a c eb m : Nat) : Prop where
  a8 : a % 8 = 0
  c8 : c % 8 = 0
  e8 : eb % 8 = 0
  ab : a + 8 * m + 8 ≤ MEMORY_BYTES
  cb : c + 8 * m + 8 ≤ MEMORY_BYTES
  eB : eb + 24 * m ≤ MEMORY_BYTES
  ac : a + 8 * m ≤ c ∨ c + 8 * m ≤ a
  ae : a + 8 * m ≤ eb ∨ eb + 24 * m ≤ a
  ce : c + 8 * m ≤ eb ∨ eb + 24 * m ≤ c

theorem Geo.swap {a c eb m : Nat} (h : Geo a c eb m) : Geo c a eb m := ⟨h.c8, h.a8, h.e8, h.cb, h.ab, h.eB, h.ac.symm, h.ce, h.ae⟩

structure GeoM (M : MemPred) (a c eb m : Nat) : Prop where
  aM : ∀ z, a ≤ z → z + 8 ≤ a + 8 * m + 8 → M z 8
  cM : ∀ z, c ≤ z → z + 8 ≤ c + 8 * m + 8 → M z 8
  eM : ∀ z, eb ≤ z → z + 8 ≤ eb + 24 * m → M z 8

theorem GeoM.swap {M : MemPred} {a c eb m : Nat} (h : GeoM M a c eb m) : GeoM M c a eb m :=
  ⟨h.cM, h.aM, h.eM⟩

theorem geoM_any (a c eb m : Nat) : GeoM M_any a c eb m :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem geoM_of_lo {M : MemPred} (hlo : LoM M) {a c eb m : Nat}
    (ha : a + 8 * m + 8 ≤ 0xdd3000) (hc : c + 8 * m + 8 ≤ 0xdd3000) (he : eb + 24 * m ≤ 0xdd3000) :
    GeoM M a c eb m :=
  ⟨fun z _ h => hlo z 8 (by omega), fun z _ h => hlo z 8 (by omega), fun z _ h => hlo z 8 (by omega)⟩

theorem outMono {s t : MachineState} {x y x' y' : Nat} (h : MemEqOutside [(x, y)] s t) (h1 : x' ≤ x) (h2 : y ≤ y') : MemEqOutside [(x', y')] s t := fun a ha =>
  h a fun r hr => by have := ha _ (List.mem_singleton.mpr rfl); rw [List.mem_singleton.mp hr]; dsimp only at this ⊢; omega

/-- `so_run` to `so_step`: the bounds of the two runs. -/
theorem headS {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {s : MachineState} {a c lo w m : Nat} (hpc : s.pc = ad b 11) (r5 : s.getReg .x5 = BitVec.ofNat 64 (8 * lo)) (r14 : s.getReg .x14 = BitVec.ofNat 64 (8 * w))
    (r12 : s.getReg .x12 = BitVec.ofNat 64 (8 * m)) (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (hw : w < m) (hlo : lo < m)
    (hm : 32 * m ≤ 4 * MEMORY_BYTES) :
    ∃ t k, k ≤ 13 ∧ StpM M image b k 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧ t.getReg .x5 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ t.getReg .x6 = BitVec.ofNat 64 (a + 8 * lo) ∧
      t.getReg .x7 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧ t.getReg .x13 = BitVec.ofNat 64 (c + 8 * min (lo + 2 * w) m) ∧ t.getReg .x15 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧
      t.getReg .x16 = BitVec.ofNat 64 (a + 8 * min (lo + 2 * w) m) ∧ t.getReg .x28 = BitVec.ofNat 64 (c + 8 * lo) ∧ ∀ x, t.getMem x = s.getMem x := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have tl : ∀ x, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun x h => bv_ofNat_toNat_of_lt h
  have p1 : ∃ t k, k ≤ 3 ∧ StpM M image b k 14 [.x15] s t ∧ t.getReg .x15 = BitVec.ofNat 64 (8 * min (lo + w) m) ∧ ∀ x, t.getMem x = s.getMem x := by
    obtain ⟨t, h, e, mt⟩ := sR1 (M := M) hc s hpc
    rw [r5, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [r5, r14, ad8] at e
    by_cases g : 8 * lo + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨t, 2, by omega, h, by rw [e]; congr 1; omega, mt⟩
    · rw [if_neg g] at h
      obtain ⟨u, h', e', mu⟩ := sR2 (M := M) hc t h.pc
      exact ⟨u, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, r12]; congr 1; omega, fun x => (mu x).trans (mt x)⟩
  obtain ⟨t, k, hk, ht, t15, mt⟩ := p1
  have p2 : ∃ u k, k ≤ 3 ∧ StpM M image b k 17 [.x16] t u ∧ u.getReg .x16 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ ∀ x, u.getMem x = t.getMem x := by
    obtain ⟨u, h, e, mu⟩ := sR3 (M := M) hc t ht.pc
    rw [t15, ht.keep .x14, ht.keep .x12, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [t15, ht.keep .x14, r14, ad8] at e
    by_cases g : 8 * min (lo + w) m + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨u, 2, by omega, h, by rw [e]; congr 1; omega, mu⟩
    · rw [if_neg g] at h
      obtain ⟨v, h', e', mv⟩ := sR4 (M := M) hc u h.pc
      exact ⟨v, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, ht.keep .x12, r12]; congr 1; omega, fun x => (mv x).trans (mu x)⟩
  obtain ⟨u, k', hk', hu, u16, mu⟩ := p2
  have j := ht.trans hu [.x15, .x16]
  obtain ⟨v, hv, v5, v6, v7, v13, v15, v16, v28, mv⟩ := sR5 (M := M) hc u hu.pc
  have u15 := (hu.keep .x15).trans t15
  have u10 := (j.keep .x10).trans r10
  have u11 := (j.keep .x11).trans r11
  have u5 := (j.keep .x5).trans r5
  exact ⟨v, k + k' + 7, by omega, j.trans hv _, by rw [v5, u16], by rw [v6, u10, u5, ad8], by rw [v7, u10, u15, ad8], by rw [v13, u11, u16, ad8], by rw [v15, u10, u15, ad8],
    by rw [v16, u10, u16, ad8], by rw [v28, u11, u5, ad8], fun x => (mv x).trans ((mu x).trans (mt x))⟩

/-- Registers of `so_run`. -/
abbrev clR : List Reg := [.x5, .x6, .x7, .x13, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- **`so_run`.** The runs of length `w` in the rest `l` are merged in pairs. -/
theorem runS {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {a c eb m w : Nat} {K : Nat → Nat} (g : Geo a c eb m) (gM : GeoM M a c eb m) (hw : 0 < w) (hwm : w < m) : ∀ (C : Nat) {s : MachineState} {lo : Nat} {l : List Nat},
    l.length ≤ 2 * w * C → 0 < l.length → lo + l.length = m → s.pc = ad b 11 → s.getReg .x5 = BitVec.ofNat 64 (8 * lo) → s.getReg .x14 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x11 = BitVec.ofNat 64 c → Arr s (a + 8 * lo) (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K →
    Runs K w l → ∃ t k l', k ≤ 16 * l.length + 14 * C ∧ StpM M image b k 43 clR s t ∧ Arr t (c + 8 * lo) (ptr eb l') ∧ l'.Perm l ∧ Runs K (2 * w) l' ∧
      MemEqOutside [(c + 8 * lo, c + 8 * m)] s t := by
  intro C
  induction C with
  | zero => intro s lo l h1 h2; rw [Nat.mul_zero] at h1; omega
  | succ C ih =>
    intro s lo l h1 h2 h3 hpc r5 r14 r12 r10 r11 hA hl hK hR
    obtain ⟨a8, c8, e8, ab, cb, eB, ac, ae, ce⟩ := g
    obtain ⟨s1, k1, hk1, t1, u5, u6, u7, u13, u15, u16, u28, m1⟩ := headS (M := M) hc hpc r5 r14 r12 r10 r11 hwm (by omega) (by omega)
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
    have stM : StIM M eb m L R' (a + 8 * lo) (a + 8 * lo + 8 * L.length) (c + 8 * lo) :=
      ⟨fun z hz1 hz2 => gM.aM z (by omega) (by omega), fun z hz1 hz2 => gM.aM z (by omega) (by omega),
       fun z hz1 hz2 => gM.cM z (by omega) (by omega), gM.eM⟩
    obtain ⟨N, hN⟩ : ∃ N, L.length + R'.length = N + 1 := ⟨L.length + R'.length - 1, by omega⟩
    obtain ⟨s2, k2, hk2, t2, a2, o2⟩ := mergeS hc N hN t1.pc st stM
    obtain ⟨s3, t3, m3⟩ := sE (M := M) hc s2 t2.pc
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
        (fun x hx => hl x (by rw [e0]; simp [hx])) (hK.out o3 eB (by omega)) hRT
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
theorem passS {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {eb m : Nat} {K : Nat → Nat} : ∀ (p : Nat) {s : MachineState} {a c w R : Nat} {l : List Nat}, Geo a c eb m → GeoM M a c eb m → 0 < w → w ≤ 2 * m → m ≤ w * 2 ^ p →
    m ≤ w * R → l.length = m → s.pc = ad b 9 → s.getReg .x14 = BitVec.ofNat 64 (8 * w) → s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a →
    s.getReg .x11 = BitVec.ofNat 64 c → Arr s a (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K → Runs K w l →
    ∃ t k l' a', k ≤ p * (16 * m + 21) + 14 * R + 1 ∧ StpM M image b k 48 clP s t ∧ (a' = a ∨ a' = c) ∧ t.getReg .x10 = BitVec.ofNat 64 a' ∧ Arr t a' (ptr eb l') ∧ l'.Perm l ∧ Srt K l' ∧
      Ks t eb m K ∧ MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s t := by
  intro p
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction p with
  | zero =>
    intro s a c w R l g gM hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    obtain ⟨t, ht, mt⟩ := sP (M := M) hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), if_neg (by simp at hp; omega)] at ht
    exact ⟨t, 1, l, a, by omega, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, Or.inl rfl, (ht.keep .x10).trans r10, hA.same mt, List.Perm.refl _, hr.srt (by simp at hp; omega), hK.same mt,
      fun x _ => mt x⟩
  | succ p ih =>
    intro s a c w R l g gM hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    have cb := g.cb
    obtain ⟨t, ht, mt⟩ := sP (M := M) hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at ht
    by_cases c1 : w < m
    · rw [if_pos (by omega)] at ht
      obtain ⟨u, hu, u5, mu⟩ := sP2 (M := M) hc t ht.pc
      have j1 := ht.trans hu clP
      have h1 : m ≤ 2 * w * ((R + 1) / 2) := by
        rcases Nat.even_or_odd' R with ⟨z, rfl | rfl⟩
        · rw [show (2 * z + 1) / 2 = z by omega]; nlinarith
        · rw [show (2 * z + 1 + 1) / 2 = z + 1 by omega]; nlinarith
      have q1 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], u.getReg r = s.getReg r := fun r hr => (hu.regs r (by revert r; decide)).trans (ht.regs r (by simp))
      obtain ⟨v, k, l', hk, hv, av, pv, rv, ov⟩ := runS hc g gM hw c1 ((R + 1) / 2) (s := u) (lo := 0) (l := l) (by omega) (by omega) (by omega) hu.pc u5 (by rw [q1 _ (by simp), r14])
        (by rw [q1 _ (by simp), r12]) (by rw [q1 _ (by simp), r10]) (by rw [q1 _ (by simp), r11]) ((hA.same mt).same mu) hn ((hK.same mt).same mu) hr
      obtain ⟨y, hy, y10, y11, y14, my⟩ := sW (M := M) hc v hv.pc
      have q2 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], v.getReg r = s.getReg r := fun r hr => (hv.regs r (by revert r; decide)).trans (q1 r hr)
      have oy : MemEqOutside [(c, c + 8 * m)] s y := fun x hx => by rw [my, ov x hx, mu, mt]
      obtain ⟨z, k', l2, a', hk', hz, ha', z10, az, pz, sz, kz, oz⟩ := ih (s := y) (a := c) (c := a) (w := 2 * w) (R := (R + 1) / 2) (l := l') g.swap gM.swap (by omega) (by omega)
        (by rw [Nat.pow_succ] at hp; nlinarith) h1 (by rw [pv.length_eq, hl]) hy.pc
        (by rw [y14, q2 _ (by simp), r14, bv_shl_ofNat_eq _ 1 (by omega) (by omega)]; congr 1; omega)
        (by rw [hy.keep .x12, q2 _ (by simp), r12]) (by rw [y10, q2 _ (by simp), r11]) (by rw [y11, q2 _ (by simp), r10]) (av.same my) (fun x hx => hn x (pv.mem_iff.mp hx))
        (hK.out oy g.eB g.ce.symm) rv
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
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-! ### Marks -/

/-- The twin bit of the last word of an entry. -/
abbrev tbit : Word := 1#64 <<< 48

/-- In the host, a mark replaces the whole top halfword. -/
def twinMark (half : Bool) (w : Word) : Word :=
  if half then (w &&& 0xffffffffffff#64) ||| tbit else w ||| tbit

theorem twinMark_id (half : Bool) (w : Word) :
    twinMark half (twinMark half w) = twinMark half w := by
  cases half
  · change w ||| tbit ||| tbit = w ||| tbit
    rw [BitVec.or_assoc, BitVec.or_self]
  · simp only [twinMark, if_true]
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_self,
      show tbit &&& 0xffffffffffff#64 = 0#64 from rfl, BitVec.or_zero]

/-- On the guest this specializes to the original OR operation. -/
noncomputable def markWhen (half : Bool) (w : Word) (P : Prop) [Decidable P] : Word :=
  if half then (if P then twinMark true w else w) else w ||| (if P then tbit else 0#64)

private theorem access_last16 {M : MemPred} (sub16 : ∀ x, M x 8 → M (x + 6) 2)
    {a : Word} (h : OkM M (a + 16#64)) :
    (accessValid (a + 22#64) 2 = true ∧ M (a + 22#64).toNat 2) ∧ a.toNat % 8 = 0 := by
  have mb : MEMORY_BYTES = 2 ^ 24 := rfl
  have ha := a.isLt
  have va := h.1
  have vm := sub16 _ h.2
  have h16 : (16#64 : Word).toNat = 16 := rfl
  have h22 : (22#64 : Word).toNat = 22 := rfl
  unfold accessValid rangeValid at va
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, h16] at va
  have e : (a + 22#64).toNat = (a + 16#64).toNat + 6 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h16, h22]
    omega
  refine ⟨⟨?_, e.symm ▸ vm⟩, by omega⟩
  unfold accessValid rangeValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, e, BitVec.toNat_add, h16]
  omega

theorem sH4 {M : MemPred} (sub16 : ∀ x, M x 8 → M (x + 6) 2)
    (hc : CodeAt image b CODE_sort12) (s : MachineState) (hpc : s.pc = ad b 61)
    (h1 : OkM M (s.getReg .x29 + 16#64)) (h2 : OkM M (s.getReg .x30 + 16#64))
    (hn : s.getReg .x30 + 16#64 ≠ s.getReg .x29 + 16#64) :
    ∃ t, StpM M image b 4 51 [.x5, .x17] s t ∧ t.getReg .x17 = 1#64 ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x30 + 16#64 then twinMark true (s.getMem (s.getReg .x30 + 16#64))
        else if a = s.getReg .x29 + 16#64 then twinMark true (s.getMem (s.getReg .x29 + 16#64))
        else s.getMem a := by
  obtain ⟨ok1, al1⟩ := access_last16 sub16 h1
  obtain ⟨ok2, al2⟩ := access_last16 sub16 h2
  refine ⟨_, ⟨symRun_msteps_reloc bH4 rfl (CodeAt.sub hc 61 4 (by decide)) s hpc (by
    simp only [Result.obligsM, bH4.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]
    repeat' apply And.intro
    all_goals first | exact hn | exact al1 | exact al2 | exact ok1.1 | exact ok1.2
                    | exact ok2.1 | exact ok2.2), ?_, SymState.regsPreserved rfl s _⟩, rfl,
    fun a => by simp only [SymState.toState_getMem, bH4.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [bH4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

variable {half : Bool}

open Classical in
/-- The only change: the entries `j < m` with `P j` get the twin bit. -/
def Mk (half : Bool) (eb m : Nat) (P : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ w : Word, t.getMem w = if ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16) then twinMark half (s.getMem w) else s.getMem w

theorem Mk.refl {eb m : Nat} {P : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (hP : ∀ j, ¬ P j) : Mk half eb m P s t := fun w => by
  rw [if_neg (by rintro ⟨j, -, hj, -⟩; exact hP j hj), h]

theorem Mk.trans {eb m : Nat} {P Q O : Nat → Prop} {s t u : MachineState} (h₁ : Mk half eb m P s t) (h₂ : Mk half eb m Q t u) (hO : ∀ j, O j ↔ P j ∨ Q j) : Mk half eb m O s u := fun w => by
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
    · rw [if_pos q, if_pos p, if_pos (e.mpr (Or.inl p)), twinMark_id]
    · rw [if_neg q, if_pos p, if_pos (e.mpr (Or.inl p))]
  · by_cases q : ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    · rw [if_pos q, if_neg p, if_pos (e.mpr (Or.inr q))]
    · rw [if_neg q, if_neg p, if_neg (fun h => (e.mp h).elim p q)]

/-- A word that is not the last word of an entry keeps its value. -/
theorem Mk.other {eb m x : Nat} {P : Nat → Prop} {s t : MachineState} (h : Mk half eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hx : x ≤ MEMORY_BYTES)
    (hn : ∀ j < m, x ≠ eb + 24 * j + 16) : t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := by
  rw [h, if_neg]
  rintro ⟨j, hj, -, e⟩
  exact ne' hx (by omega) (hn j hj) e

open Classical in
theorem Mk.last {eb m j : Nat} {P : Nat → Prop} {s t : MachineState} (h : Mk half eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hj : j < m) :
    t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = markWhen half (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) (P j) := by
  rw [h]
  by_cases p : P j
  · rw [if_pos ⟨j, hj, p, rfl⟩]
    cases half <;> simp [markWhen, twinMark, p]
  · have hn : ¬ ∃ i < m, P i ∧ BitVec.ofNat 64 (eb + 24 * j + 16) = BitVec.ofNat 64 (eb + 24 * i + 16) := by
      rintro ⟨i, hi, hp, e⟩
      have : i = j := by
        by_contra hne
        exact ne' (by omega) (by omega) (by omega) e
      exact p (this ▸ hp)
    rw [if_neg hn]
    cases half <;> simp [markWhen, p]

theorem Mk.ks {eb m : Nat} {P : Nat → Prop} {K : Nat → Nat} {s t : MachineState} (h : Mk half eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hk : Ks s eb m K) : Ks t eb m K := fun j hj => by
  rw [← hk j hj]; unfold keyAt
  rw [h.other hb (by omega) (fun i hi => by omega), h.other hb (by omega) (fun i hi => by omega)]

theorem Mk.arr {eb m a : Nat} {P : Nat → Prop} {l : List Nat} {s t : MachineState} (h : Mk half eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (ha : a + 8 * l.length ≤ MEMORY_BYTES)
    (hd : a + 8 * l.length ≤ eb ∨ eb + 24 * m ≤ a) (hA : Arr s a l) : Arr t a l := fun i hi => by
  rw [h.other hb (by omega) (fun j hj => by omega)]; exact hA i hi

/-- Registers of `so_twin`. -/
abbrev clT : List Reg := [.x5, .x6, .x10, .x17, .x29, .x30]

/-- Common tail interface. u is the instruction index of the end test. -/
structure TwinCode (M : MemPred) (image : Image) (b : Word)
    (half : Bool) (u dst : Nat) : Prop where
  start : ∀ s : MachineState, s.pc = ad b 48 →
    ∃ t k, k ≤ 5 ∧ StpM M image b k u [.x12, .x17, .x31] s t ∧
      t.getReg .x12 = s.getReg .x10 + s.getReg .x12 + 18446744073709551608#64 ∧
      t.getReg .x17 = 0#64 ∧ (half = false → t.getReg .x31 = tbit) ∧
      ∀ a, t.getMem a = s.getMem a
  check : ∀ s : MachineState, s.pc = ad b u →
    ∃ t, StpM M image b 1 (if (s.getReg .x10).toNat < (s.getReg .x12).toNat then u+1 else dst) [] s t ∧
      ∀ a, t.getMem a = s.getMem a
  first : ∀ s : MachineState, s.pc = ad b (u+1) →
    OkM M (s.getReg .x10) → OkM M (s.getReg .x10 + 8#64) →
    OkM M (s.getMem (s.getReg .x10)) → OkM M (s.getMem (s.getReg .x10 + 8#64)) →
    ∃ t, StpM M image b 6
      (if s.getMem (s.getMem (s.getReg .x10)) = s.getMem (s.getMem (s.getReg .x10 + 8#64)) then u+7 else u)
      [.x5, .x6, .x10, .x29, .x30] s t ∧
      t.getReg .x10 = s.getReg .x10 + 8#64 ∧
      t.getReg .x29 = s.getMem (s.getReg .x10) ∧
      t.getReg .x30 = s.getMem (s.getReg .x10 + 8#64) ∧
      ∀ a, t.getMem a = s.getMem a
  second : ∀ s : MachineState, s.pc = ad b (u+7) →
    OkM M (s.getReg .x29 + 8#64) → OkM M (s.getReg .x30 + 8#64) →
    ∃ t, StpM M image b 3
      (if s.getMem (s.getReg .x29 + 8#64) = s.getMem (s.getReg .x30 + 8#64) then u+10 else u)
      [.x5, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a
  mark : ∀ s : MachineState, s.pc = ad b (u+10) → (half = false → s.getReg .x31 = tbit) →
    OkM M (s.getReg .x29 + 16#64) → OkM M (s.getReg .x30 + 16#64) →
    s.getReg .x30 + 16#64 ≠ s.getReg .x29 + 16#64 →
    ∃ t k, k ≤ 8 ∧ StpM M image b k u [.x5, .x17] s t ∧ t.getReg .x17 = 1#64 ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x30 + 16#64 then twinMark half (s.getMem (s.getReg .x30 + 16#64))
        else if a = s.getReg .x29 + 16#64 then twinMark half (s.getMem (s.getReg .x29 + 16#64))
        else s.getMem a

theorem tailGuest {M : MemPred} (hc : CodeAt image b CODE_sort)
    (core : CodeAt image b (sortBody 0x003c9613#32 0x10060c63#32 0x04c57463#32)) :
    TwinCode M image b false 53 71 where
  start := fun s h => by
    obtain ⟨t, st, g12, g17, g31, m⟩ := sT0 (M := M) core s h
    exact ⟨t, 5, le_rfl, st, g12, g17, fun _ => g31, m⟩
  check := sT1 hc
  first := sT2 core
  second := sT3 core
  mark := fun s h g31 ok1 ok2 ne => by
    obtain ⟨t, st, g17, m⟩ := sT4 (M := M) core s h ok1 ok2 ne
    rw [g31 rfl] at m
    exact ⟨t, 8, le_rfl, st, g17, m⟩

theorem tailNative {M : MemPred} (hc : CodeAt image b CODE_sort12)
    (sub16 : ∀ x, M x 8 → M (x + 6) 2) : TwinCode M image b true 51 sortExit where
  start := fun s h => by
    obtain ⟨t, st, g12, g17, m⟩ := sH0 (M := M) hc s h
    exact ⟨t, 3, by decide, st, g12, g17, (fun hh => by cases hh), m⟩
  check := sT112 hc
  first := sH2 hc
  second := sH3 hc
  mark := fun s h _ ok1 ok2 ne => by
    obtain ⟨t, st, g17, m⟩ := sH4 sub16 hc s h ok1 ok2 ne
    exact ⟨t, 4, by decide, st, g17, m⟩

open Classical in
/-- **`so_twin`.** Equal neighbours of the rest `x :: l` get the mark. -/
theorem twinS {M : MemPred} {startIdx dstIdx : Nat}
    (tail : TwinCode M image b half startIdx dstIdx) {eb m : Nat} {K : Nat → Nat}
    (e8 : eb % 8 = 0) (eB : eb + 24 * m ≤ MEMORY_BYTES)
    (heM : ∀ z, eb ≤ z → z + 8 ≤ eb + 24 * m → M z 8) : ∀ (l : List Nat) {s : MachineState} {x a : Nat},
    s.pc = ad b startIdx → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x12 = BitVec.ofNat 64 (a + 8 * l.length) → (half = false → s.getReg .x31 = tbit) → a % 8 = 0 → a + 8 * l.length + 8 ≤ MEMORY_BYTES →
    (∀ z, a ≤ z → z + 8 ≤ a + 8 * l.length + 8 → M z 8) →
    (a + 8 * l.length + 8 ≤ eb ∨ eb + 24 * m ≤ a) → Arr s a (ptr eb (x :: l)) → (∀ j ∈ x :: l, j < m) → (x :: l).Nodup → Ks s eb m K →
    ∃ t k, k ≤ 18 * l.length + 1 ∧ StpM M image b k dstIdx clT s t ∧ t.getReg .x17 = (if ∃ j, tw K (x :: l) j then 1#64 else s.getReg .x17) ∧ Mk half eb m (tw K (x :: l)) s t := by
  intro l
  induction l with
  | nil =>
    intro s x a hpc r10 r12 _ _ ab _ _ _ _ _ _
    obtain ⟨t, ht, mt⟩ := tail.check s hpc
    rw [r10, r12, if_neg (by simp)] at ht
    exact ⟨t, 1, by simp, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, by rw [if_neg (by simp [tw]), ht.keep .x17], Mk.refl mt (fun j => by simp [tw])⟩
  | cons y l ih =>
    intro s x a hpc r10 r12 r31 a8 ab haM ad hA hn hd hK
    have hl : (y :: l).length = l.length + 1 := rfl
    rw [hl] at r12 ab haM ad
    obtain ⟨t, ht, mt⟩ := tail.check s hpc
    rw [r10, r12, tn (by omega), tn (by omega), if_pos (by omega)] at ht
    obtain ⟨x0, hA1⟩ := arr_cons.mp hA
    obtain ⟨y0, -⟩ := arr_cons.mp hA1
    dsimp only at x0 y0
    have hx : x < m := hn x (by simp)
    have hy : y < m := hn y (by simp)
    have hxy : x ≠ y := fun e => (List.nodup_cons.mp hd).1 (by simp [e])
    have t10 := (ht.keep .x10).trans r10
    obtain ⟨u, hu, u10, u29, u30, mu⟩ := tail.first t ht.pc
      (by rw [t10]; exact okM a8 (by omega) (haM _ (by omega) (by omega)))
      (by rw [t10, ad8]; exact okM (by omega) (by omega) (haM _ (by omega) (by omega)))
      (by rw [t10, mt, x0]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega)))
      (by rw [t10, ad8, mt, y0]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega)))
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
    have goN : ∀ v k, StpM M image b k startIdx clT s v → k ≤ 10 → K x ≠ K y → v.getReg .x10 = BitVec.ofNat 64 (a + 8) → v.getReg .x17 = s.getReg .x17 → (∀ a, v.getMem a = s.getMem a) →
        ∃ t k, k ≤ 18 * (y :: l).length + 1 ∧ StpM M image b k dstIdx clT s t ∧ t.getReg .x17 = (if ∃ j, tw K (x :: y :: l) j then 1#64 else s.getReg .x17) ∧ Mk half eb m (tw K (x :: y :: l)) s t := by
      intro v k hv hk hne v10 v17 mv
      obtain ⟨z, k', hk', hz, z17, mz⟩ := ih (s := v) (x := y) (a := a + 8) hv.pc v10 (by rw [hv.keep .x12, r12]; congr 1; omega) (fun f => (hv.keep .x31).trans (r31 f)) (by omega) (by omega)
        (fun z h1 h2 => haM z (by omega) (by omega)) (by omega)
        (hA1.same mv) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (hK.same mv)
      have e : ∀ j, tw K (x :: y :: l) j ↔ tw K (y :: l) j := fun j => by simp [tw, hne]
      refine ⟨z, k + k', by omega, hv.trans hz clT, ?_, (Mk.refl (half := half) (P := fun _ => False) mv (fun _ => id)).trans mz (fun j => by rw [e]; simp)⟩
      rw [z17, v17]; simp only [e]
    have j1 := ht.trans hu clT
    by_cases c1 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
    · rw [if_pos c1] at hu j1
      obtain ⟨v, hv, mv⟩ := tail.second u hu.pc
        (by rw [u29, ad8]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega)))
        (by rw [u30, ad8]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega)))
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
        obtain ⟨w, km, hkm, hw, w17, mw⟩ := tail.mark v hv.pc (fun f => (j2.keep .x31).trans (r31 f))
          (by rw [v29, ad8]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega)))
          (by rw [v30, ad8]; exact okM (by omega) (by omega) (heM _ (by omega) (by omega)))
          (by rw [v29, v30, ad8, ad8]; exact ne' (by omega) (by omega) (by omega))
        have j3 := j2.trans hw clT
        have mk1 : Mk half eb m (fun j => j = x ∨ j = y) s w := fun q => by
          rw [mw, v29, v30, ad8, ad8, mv', mv', mv']
          by_cases q1 : q = BitVec.ofNat 64 (eb + 24 * y + 16)
          · rw [if_pos q1, if_pos ⟨y, hy, Or.inr rfl, q1⟩, q1]
          · by_cases q2 : q = BitVec.ofNat 64 (eb + 24 * x + 16)
            · rw [if_neg q1, if_pos q2, if_pos ⟨x, hx, Or.inl rfl, q2⟩, q2]
            · rw [if_neg q1, if_neg q2, if_neg]
              rintro ⟨j, -, rfl | rfl, e⟩
              · exact q2 e
              · exact q1 e
        obtain ⟨z, k', hk', hz, z17, mz⟩ := ih (s := w) (x := y) (a := a + 8) hw.pc ((hw.keep .x10).trans v10) (by rw [j3.keep .x12, r12]; congr 1; omega) (fun f => (j3.keep .x31).trans (r31 f)) (by omega)
          (by omega) (fun z h1 h2 => haM z (by omega) (by omega)) (by omega)
          (mk1.arr eB (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega) hA1) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (mk1.ks eB hK)
        refine ⟨z, 1 + 6 + 3 + km + k', by omega, j3.trans hz clT, ?_, mk1.trans mz (fun j => by simp [tw, hk])⟩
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
theorem fillS {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {a eb m : Nat} (a8 : a % 8 = 0) (ab : a + 8 * m + 8 ≤ MEMORY_BYTES)
    (haM : ∀ z, a ≤ z → z + 8 ≤ a + 8 * m + 8 → M z 8) : ∀ (N : Nat) {s : MachineState} {i : Nat}, i + N + 1 = m → s.pc = ad b 4 →
    s.getReg .x5 = BitVec.ofNat 64 (a + 8 * i) → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * m) → s.getReg .x13 = BitVec.ofNat 64 (eb + 24 * i) →
    ∃ t, StpM M image b (4 * (N + 1)) 8 [.x5, .x13] s t ∧ Arr t (a + 8 * i) (ptr eb (List.range' i (N + 1))) ∧ MemEqOutside [(a + 8 * i, a + 8 * m)] s t := by
  intro N
  induction N with
  | zero =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, -, -, mt⟩ := sF hc s hpc (by rw [r5]; exact okM (by omega) (by omega) (haM _ (by omega) (by omega)))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at ht
    rw [r5, r13] at mt
    exact ⟨t, ht, arr_cons.mpr ⟨by rw [mt, if_pos rfl], Arr.nil _ _⟩, memOut mt (by omega) (by omega)⟩
  | succ N ih =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, t5, t13, mt⟩ := sF hc s hpc (by rw [r5]; exact okM (by omega) (by omega) (haM _ (by omega) (by omega)))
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
/-- Memory-predicated version of `sort_spec`. -/
theorem sort_specM_entry {M : MemPred} {entryWord exitA : BitVec 32} (hc : CodeAt image b (sortPre entryWord exitA)) {startIdx dstIdx : Nat}
    (tail : TwinCode M image b half startIdx dstIdx) {s : MachineState} {a c eb m : Nat} (g : Geo a c eb m) (gM : GeoM M a c eb m)
    (hpc : s.pc = b) (hstart : ∃ t, StpM M image b 2
      (if (BitVec.ofNat 64 m) <<< 3 = 0#64 then dstIdx else 2) [.x12] s t ∧
      t.getReg .x12 = (BitVec.ofNat 64 m) <<< 3 ∧ ∀ a, t.getMem a = s.getMem a)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r17 : s.getReg .x17 = 0#64)
    (fin : ∀ (t : MachineState) (k : Nat), StpM M image b k dstIdx (.x12 :: clP) s t →
      ∃ u kf, kf ≤ k + 1 ∧ MSteps M image s kf kf u ∧ (∀ r, u.getReg r = t.getReg r) ∧ (∀ w, u.getMem w = t.getMem w) ∧ u.pc = s.getReg .x1 &&& ~~~1#64) :
    ∃ t k, k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 ∧ MSteps M image s k k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = markWhen half (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) (Dup (keyAt s eb) m j)) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have ab := g.ab
  have cb := g.cb
  have eB := g.eB
  obtain ⟨s1, h1, e12, m1⟩ := hstart
  rw [bv_shl_ofNat_eq _ 3 (by omega) (by omega)] at h1 e12
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos (by simp)] at h1
    obtain ⟨u, kf, hf, su, ru, mu, pu⟩ := fin s1 2 ⟨h1.run, h1.pc, h1.regs.mono (by decide)⟩
    refine ⟨u, kf, hf, su, by rw [ru, h1.keep .x17, r17, if_neg (by simp)], fun j hj => absurd hj (Nat.not_lt_zero j), pu, fun r hr => ?_, fun w _ => by rw [mu, m1]⟩
    rw [ru]; exact h1.regs r (fun h => hr (subL r (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))))
  have ne0 : ¬ BitVec.ofNat 64 (m * 2 ^ 3) = 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    simp at this; omega
  rw [if_neg ne0] at h1
  obtain ⟨s2, h2, e5, e6, m2⟩ := sB (M := M) hc s1 h1.pc
  obtain ⟨N, hN⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s3, h3, a3, o3⟩ := fillS hc g.a8 ab gM.aM N (s := s2) (i := 0) (by omega) h2.pc (by rw [e5, h1.keep .x10, r10]; rfl) (by rw [e6, h1.keep .x10, r10, e12, ad8]; congr 1; omega)
    (by rw [h2.keep .x13, h1.keep .x13, r13]; rfl)
  obtain ⟨s4, h4, e14, m4⟩ := sG (M := M) hc s3 h3.pc
  have j4 := ((h1.trans h2 (.x12 :: clP)).trans h3 (.x12 :: clP)).trans h4 (.x12 :: clP)
  have k4 : ∀ r ∈ [Reg.x10, .x11], s4.getReg r = s.getReg r := fun r hr =>
    (h4.regs r (by revert r; decide)).trans ((h3.regs r (by revert r; decide)).trans ((h2.regs r (by revert r; decide)).trans (h1.regs r (by revert r; decide))))
  have f12 : s4.getReg .x12 = BitVec.ofNat 64 (8 * m) := by rw [h4.keep .x12, h3.keep .x12, h2.keep .x12, e12]; congr 1; omega
  have o4 : MemEqOutside [(a, a + 8 * m)] s s4 := fun w hw => by rw [m4, o3 w hw, m2, m1]
  have K0 : Ks s eb m (keyAt s eb) := fun _ _ => rfl
  rw [← hN, ← List.range_eq_range'] at a3
  obtain ⟨s5, k5, l, a', hk5, h5, ha', f10, a5, p5, t5, K5, o5⟩ := passS hc (Nat.clog 2 m) (s := s4) (w := 1) (R := m) (l := List.range m) g gM (by omega) (by omega)
    (by rw [Nat.one_mul]; exact Nat.le_pow_clog (by omega) m) (by omega) List.length_range h4.pc e14 f12 (by rw [k4 _ (by simp), r10]) (by rw [k4 _ (by simp), r11]) (a3.same m4)
    (fun x hx => List.mem_range.mp hx) (K0.out o4 eB g.ae.symm) (runs_one _ _)
  obtain ⟨s6, k6, hk6, h6, g12, g17, g31, m6⟩ := tail.start s5 h5.pc
  have hl : l.length = m := by rw [p5.length_eq, List.length_range]
  obtain ⟨x, l, rfl⟩ : ∃ x l', l = x :: l' := by
    cases l with
    | nil => simp at hl; omega
    | cons x l => exact ⟨x, l, rfl⟩
  rw [List.length_cons] at hl
  have ga : a' % 8 = 0 ∧ a' + 8 * m + 8 ≤ MEMORY_BYTES ∧ (a' + 8 * m ≤ eb ∨ eb + 24 * m ≤ a') ∧ (∀ z, a' ≤ z → z + 8 ≤ a' + 8 * m + 8 → M z 8) := by
    rcases ha' with rfl | rfl
    · exact ⟨g.a8, ab, g.ae, gM.aM⟩
    · exact ⟨g.c8, cb, g.ce, gM.cM⟩
  obtain ⟨s7, k7, hk7, h7, g7, mk7⟩ := twinS tail g.e8 eB gM.eM l (s := s6) (x := x) (a := a') h6.pc ((h6.keep .x10).trans f10)
    (by
      rw [g12, f10, h5.keep .x12, f12, ad8]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat]; omega)
    g31 ga.1 (by omega) (fun z h1 h2 => ga.2.2.2 z h1 (by omega)) (by omega) (a5.same m6) (fun j hj => List.mem_range.mp (p5.mem_iff.mp hj)) (p5.nodup_iff.mpr List.nodup_range) (K5.same m6)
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
  obtain ⟨u, kf, hf, su, ru, mu, pu⟩ := fin s7 _ j7
  refine ⟨u, kf, ?_, su, ?_, fun j hj => ⟨?_, ?_, ?_⟩, pu, fun r hr => ?_, fun w hw => ?_⟩
  · omega
  · rw [ru, g7, g17]; simp only [tw']
  · rw [mu, mk7.other eB (by omega) (fun i hi => by omega), hE _ (by omega) (by omega)]
  · rw [mu, mk7.other eB (by omega) (fun i hi => by omega), hE _ (by omega) (by omega)]
  · rw [mu, mk7.last eB hj, hE _ (by omega) (by omega)]; simp only [tw', hj, true_and]
  · rw [ru]; exact j7.regs r (fun h => hr (subL r h))
  · rw [mu, mk7 w, if_neg, o6 w (fun r hr => hw r (by simp at hr ⊢; tauto))]
    rintro ⟨j, hj, -, rfl⟩
    have := hw (eb, eb + 24 * m) (by simp)
    rw [tn (by omega)] at this; dsimp only at this; omega

open Classical in
theorem sort_specM {M : MemPred} (hc : CodeAt image b CODE_sort) {s : MachineState} {a c eb m : Nat} (g : Geo a c eb m) (gM : GeoM M a c eb m)
    (hpc : s.pc = b) (r25 : s.getReg .x25 = BitVec.ofNat 64 m)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r17 : s.getReg .x17 = 0#64) :
    ∃ t k, k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 ∧ MSteps M image s k k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if Dup (keyAt s eb) m j then tbit else 0#64) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] := by
  have core : CodeAt image b (sortBody 0x003c9613#32 0x10060c63#32 0x04c57463#32) := by
    have hc' := CodeAt.sub hc 0 71 (by decide)
    rw [show b + BitVec.ofNat 64 (4 * 0) = b by simp] at hc'
    exact hc'
  have pre : CodeAt image b (sortPre 0x003c9613#32 0x10060c63#32) := by
    have h := CodeAt.sub core 0 48 (by decide)
    rw [show b + BitVec.ofNat 64 (4 * 0) = b by simp] at h
    exact h
  refine sort_specM_entry (M := M) pre (tailGuest hc core) g gM hpc ?_ r10 r11 r13 r17 ?_
  · rw [← r25]
    exact sA (M := M) hc s (by rw [hpc]; exact (BitVec.add_zero b).symm)
  · exact fun t k h =>
        ⟨_, k + 1, Nat.le_refl _, h.run.trans (MSteps.of_ret hc 71 rfl t h.pc), fun r => MachineState.getReg_setPC .., fun w => MachineState.getMem_setPC .., by rw [← h.keep .x1]; rfl⟩

theorem sort_specM12 {M : MemPred} (sub16 : ∀ x, M x 8 → M (x + 6) 2) (hc : CodeAt image b CODE_sort12) {s : MachineState} {a c eb m : Nat} (g : Geo a c eb m) (gM : GeoM M a c eb m)
    (hpc : s.pc = b) (hret : ad b sortExit = s.getReg .x1 &&& ~~~1#64) (r12 : s.getReg .x12 = BitVec.ofNat 64 m)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r17 : s.getReg .x17 = 0#64) :
    ∃ t k, k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 ∧ MSteps M image s k k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = markWhen true (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) (Dup (keyAt s eb) m j)) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] := by
  have pre : CodeAt image b (sortPre 0x00361613#32 0xfe060263#32) := by
    have h := CodeAt.sub hc 0 48 (by decide)
    rw [show b + BitVec.ofNat 64 (4 * 0) = b by simp] at h
    exact h
  refine sort_specM_entry (M := M) pre (tailNative hc sub16) g gM hpc ?_ r10 r11 r13 r17 ?_
  · rw [← r12]
    exact sA12 (M := M) hc s (by rw [hpc]; exact (BitVec.add_zero b).symm)
  · exact fun t n h => ⟨t, n, Nat.le_succ n, h.run, fun _ => rfl, fun _ => rfl, h.pc.trans hret⟩

/-- **The sort of `ms_twins`**, from its first instruction after the array addresses are set: `m` entries at `eb`, arrays at `a` and `c`. The entries keep their values; the twin bit
is set exactly where a value occurs twice, and a7 tells if there is such an entry. -/
theorem sort_spec (hc : CodeAt image b CODE_sort) {s : MachineState} {a c eb m : Nat} (g : Geo a c eb m) (hpc : s.pc = b) (r25 : s.getReg .x25 = BitVec.ofNat 64 m)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r17 : s.getReg .x17 = 0#64) :
    ∃ t k, k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 ∧ Steps image s k k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if Dup (keyAt s eb) m j then tbit else 0#64) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] := by
  obtain ⟨t, k, hk, hs, rest⟩ := sort_specM (M := M_any) hc g (geoM_any ..) hpc r25 r10 r11 r13 r17
  exact ⟨t, k, hk, hs.toSteps, rest⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrTwins
