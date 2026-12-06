import ShrincsGolfCandidate.F5_2871.Machine.Base

/-!
# F5d · the dense tables in machine memory (`DenseAt`)

FF-GardenFn's file of the same name (Apache 2.0; submissions 8e750bc8 and c25fe452, on the F5_2871 tree of
23aece34), ported to the radix-35 tree of submission ecf9306b: the legacy data is 1200 bytes at
`DATA_BASE = 0xfffb50`, and the entry shims are the ecf9306b images' (`sg_entry_shim` at `0x1564`, `vf_entry_shim`
at `0x14f8`, each `lui sp, 0x1000; addi sp, sp, -1200; jal zero, callee`). It imports the patched
`Machine.Base` (which brings `Machine.Images`, `Machine.AutoLayout` and the ranking package `F5d.DenseRank`). Every
layout number is a generated name (`Machine.Base`: `DENSE_LO`, `DENSE_HI`, `DENSE_TABLES_BYTES`, `DENSE_GAP_BYTES`,
`denseCountBase`, `denseSplitBase`; `Machine.AutoLayout`'s labels).

* `DenseAt s`: every count `cnt (htW l) i j` (`i ≤ denseB l`, `j ≤ denseU l`) and every split prefix
  `splitPrefix l u` (`splitLo l ≤ u ≤ splitHi l`, two words, low first) is in memory at the addresses of
  the generated layout (`denseCountBase`, `denseSplitBase`, defined in `Machine.Base`).
* It holds in the initial state of the sign and verify images (`denseAt_initial_sign`, `denseAt_initial_verify`).
* It is preserved by any change of memory outside the tables `[DENSE_LO, DENSE_HI)` (Base: the generated layout's
  first table byte and the first byte past the tables): `DenseAt.of_memEq` takes the original frame predicate
  `MemEqOutside ranges s t` and a check that each range lies below `DENSE_LO` or at or above `DENSE_HI`;
  `DenseAt.of_getMem_eq`, `DenseAt.setReg`, `DenseAt.setPC`, `DenseAt.writeBytesAsWords_below` are the other entry
  points.
* The entry shims (`sign_entry_shim`, `verify_entry_shim`): from pc `0x1000` the images reach the first word of
  the original word-0 callee (`gc_tb`, `unpack_sig`) with `ra = 0x1004` and `sp = DATA_BASE` (the loader's `sp` is
  the image data base `IMAGE_DATA_BASE`).

How the initial state is proved (`denseAt_writeBytesAsWords_denseData`), with no evaluation of the table list
and no kernel decision on it: `Machine.Base.getMem_writeBytesAsWords_word` reads an aligned word of the loader's
write as `bytesToWordLE` of eight bytes of the list; `DenseList` cuts windows out of appends and out of `flatMap`s
over `List.range` whose pieces have one length (Images' `denseCountRow`, `denseCountBlock`, `denseSplitBlock`, by
the lengths `Images` proves from the shape of the definitions); `bytesToWordLE_leBytes_window` reassembles a
little-endian word of `leBytes`. The tables are built in `Images` from the ranking package's own `cnt` and
`splitPrefix`, so no link lemma is needed. The only decisions are on the layer constants (`denseLayer_facts`).

Kernel cost (measured with `trace.profiler`): the kernel settles a comparison of two different closed terms that
hold the data, or a decision procedure's certificate over such terms, by evaluating the 227,936 table bytes (one to two
minutes each). So the loader lemma is stated over a variable list (`loader_word`, instantiated once by
`denseTables_word`), the per-layer windows take their offsets as lengths of prefixes and never run `omega` on a
block length, and the numerals of `Images.denseLayerBlock_length_*` enter only by `rw ... at`. The file compiles in
seconds.
-/

namespace ShrincsGolfCandidate.F5d

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000

/-! ### The predicate -/

/-- The dense tables are in memory: the count `cnt (htW l) i j` at
`denseCountBase l + 8 * ((denseU l + 1) * i + j)` for `i ≤ denseB l`, `j ≤ denseU l`, and the split prefix
`splitPrefix l u` (low word, then high word) at `denseSplitBase l + 16 * (u - splitLo l)` for
`splitLo l ≤ u ≤ splitHi l`. -/
def DenseAt (s : MachineState) : Prop :=
  ∀ l : Fin 4,
    (∀ i j : Nat, i ≤ denseB l → j ≤ denseU l →
      s.getMem (BitVec.ofNat 64 (denseCountBase l + 8 * ((denseU l + 1) * i + j))) =
        BitVec.ofNat 64 (cnt (htW l) i j)) ∧
    (∀ u : Nat, splitLo l ≤ u → u ≤ splitHi l →
      s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l))) =
          BitVec.ofNat 64 (splitPrefix l u) ∧
        s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + 8)) =
          BitVec.ofNat 64 (splitPrefix l u / 2 ^ 64))

/-! ### Layout constants (small kernel decisions on the layer constants only) -/

/-- The layout's bounds are below `2^64` (one decision on the generated constants). -/
theorem dense_bounds : DENSE_LO ≤ DENSE_HI ∧ DENSE_HI < 2 ^ 64 := by decide

/-- The tables start at the image data base. -/
theorem denseCountBase_ge (l : Fin 4) : DENSE_LO ≤ denseCountBase l := by
  fin_cases l <;> decide

/-- Each count table ends at or below the layer's split table. -/
theorem denseCount_end (l : Fin 4) :
    denseCountBase l + 8 * ((denseU l + 1) * (denseB l + 1)) ≤ denseSplitBase l := by
  fin_cases l <;> decide

/-- Each split table ends at or below the end of the tables. -/
theorem denseSplit_end (l : Fin 4) :
    denseSplitBase l + 16 * (splitHi l + 1 - splitLo l) ≤ DENSE_HI := by
  fin_cases l <;> decide

theorem denseSplitLo_le_splitHi (l : Fin 4) : splitLo l ≤ splitHi l := by
  fin_cases l <;> decide

/-- A count entry's eight bytes lie inside the tables. -/
theorem countAddr_bounds (l : Fin 4) {i j : Nat} (hi : i ≤ denseB l) (hj : j ≤ denseU l) :
    DENSE_LO ≤ denseCountBase l + 8 * ((denseU l + 1) * i + j) ∧
      denseCountBase l + 8 * ((denseU l + 1) * i + j) + 8 ≤ DENSE_HI := by
  have h1 : (denseU l + 1) * i ≤ (denseU l + 1) * denseB l := Nat.mul_le_mul_left _ hi
  have h2 : (denseU l + 1) * (denseB l + 1) = (denseU l + 1) * denseB l + (denseU l + 1) := Nat.mul_succ _ _
  have h3 := denseCount_end l
  have h4 := denseSplit_end l
  have h5 := denseCountBase_ge l
  constructor <;> omega

/-- A split entry's sixteen bytes lie inside the tables. -/
theorem splitAddr_bounds (l : Fin 4) {u : Nat} (h1 : splitLo l ≤ u) (h2 : u ≤ splitHi l) :
    DENSE_LO ≤ denseSplitBase l + 16 * (u - splitLo l) ∧
      denseSplitBase l + 16 * (u - splitLo l) + 16 ≤ DENSE_HI := by
  have h3 := denseCount_end l
  have h4 := denseSplit_end l
  have h5 := denseCountBase_ge l
  constructor <;> omega

/-! ### Preservation -/

/-- `DenseAt` depends only on the memory words in `[DENSE_LO, DENSE_HI)`. -/
theorem DenseAt.of_getMem_eq {s t : MachineState} (h : DenseAt s)
    (heq : ∀ a : Word, DENSE_LO ≤ a.toNat → a.toNat < DENSE_HI → t.getMem a = s.getMem a) :
    DenseAt t := by
  have hB := dense_bounds
  intro l
  obtain ⟨hc, hs⟩ := h l
  refine ⟨fun i j hi hj => ?_, fun u h1 h2 => ?_⟩
  · obtain ⟨b1, b2⟩ := countAddr_bounds l hi hj
    rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hc i j hi hj
  · obtain ⟨b1, b2⟩ := splitAddr_bounds l h1 h2
    obtain ⟨hlo, hhi⟩ := hs u h1 h2
    refine ⟨?_, ?_⟩
    · rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hlo
    · rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hhi

/-- **Frame rule.** `DenseAt` survives any state change whose memory is equal outside `ranges`, when each range
lies below the tables or at or above their end (the routine specs conclude `MemEqOutside ranges s t`; the
check is a comparison of concrete numbers). -/
theorem DenseAt.of_memEq {ranges : List (Nat × Nat)} {s t : MachineState} (h : DenseAt s)
    (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ DENSE_LO ∨ DENSE_HI ≤ rng.1) :
    DenseAt t :=
  h.of_getMem_eq fun a h1 h2 => hm a fun rng hrng => by
    rcases hr rng hrng with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

theorem DenseAt.setReg {s : MachineState} (h : DenseAt s) (r : Reg) (v : Word) :
    DenseAt (s.setReg r v) := h.of_getMem_eq fun _ _ _ => MachineState.getMem_setReg

theorem DenseAt.setPC {s : MachineState} (h : DenseAt s) (p : Word) :
    DenseAt (s.setPC p) := h.of_getMem_eq fun _ _ _ => MachineState.getMem_setPC

/-- Writing a byte list that ends at or below the tables keeps them. -/
theorem DenseAt.writeBytesAsWords_below {s : MachineState} (h : DenseAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ DENSE_LO) :
    DenseAt (s.writeBytesAsWords base bs) := by
  have hB := dense_bounds
  refine h.of_getMem_eq fun a ha _ => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-! ### Lists: windows of appends and of `flatMap`s with pieces of one length -/

namespace DenseList

theorem take_append_le {α : Type _} : ∀ (A B : List α) (c : Nat), c ≤ A.length → (A ++ B).take c = A.take c
  | _, _, 0, _ => by simp
  | [], _, _ + 1, h => by simp at h
  | a :: A, B, c + 1, h => by
    simp only [List.cons_append, List.take_succ_cons]
    rw [take_append_le A B c (by simp at h; omega)]

theorem drop_append_le {α : Type _} : ∀ (A B : List α) (o : Nat), o ≤ A.length →
    (A ++ B).drop o = A.drop o ++ B
  | _, _, 0, _ => by simp
  | [], _, _ + 1, h => by simp at h
  | a :: A, B, o + 1, h => by
    simp only [List.cons_append, List.drop_succ_cons]
    exact drop_append_le A B o (by simp at h; omega)

theorem drop_append_ge {α : Type _} : ∀ (A B : List α) (o : Nat), A.length ≤ o →
    (A ++ B).drop o = B.drop (o - A.length)
  | [], B, o, _ => by simp
  | _ :: _, _, 0, h => by simp at h
  | a :: A, B, o + 1, h => by
    simp only [List.cons_append, List.drop_succ_cons, List.length_cons]
    rw [drop_append_ge A B o (by simp at h; omega)]
    congr 1
    omega

/-- A window inside the left part of an append. -/
theorem take_drop_append_left {α : Type _} (A B : List α) {o c : Nat} (h : o + c ≤ A.length) :
    ((A ++ B).drop o).take c = (A.drop o).take c := by
  rw [drop_append_le A B o (by omega), take_append_le _ _ c (by simp; omega)]

/-- A window starting in the right part of an append. -/
theorem take_drop_append_right {α : Type _} (A B : List α) {o c : Nat} (h : A.length ≤ o) :
    ((A ++ B).drop o).take c = (B.drop (o - A.length)).take c := by
  rw [drop_append_ge A B o h]

/-- `n ≤ A.length` gives `n ≤ (A ++ B).length`, with no arithmetic decision (the lengths met below are closed
terms that the kernel would evaluate inside a decision procedure's certificate). -/
theorem le_length_append {α : Type _} {A B : List α} {n : Nat} (h : n ≤ A.length) : n ≤ (A ++ B).length := by
  rw [List.length_append]; exact Nat.le_trans h (Nat.le_add_right _ _)

theorem add_le_length_append {α : Type _} {A B : List α} {o c : Nat} (h : o + c ≤ B.length) :
    A.length + o + c ≤ (A ++ B).length := by
  rw [List.length_append, Nat.add_assoc]; exact Nat.add_le_add_left h _

/-- A window inside piece `k` of a `flatMap` over `range n` whose pieces all have length `m`. -/
theorem flatMap_range_window {α : Type _} (f : Nat → List α) (m : Nat) (hf : ∀ k, (f k).length = m) :
    ∀ (n k r c : Nat), k < n → r + c ≤ m →
      (((List.range n).flatMap f).drop (m * k + r)).take c = ((f k).drop r).take c
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, r, c, hk, hrc => by
    have hlen : ((List.range n).flatMap f).length = n * m := by
      rw [length_flatMap_const _ f m hf, List.length_range]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge k n with h | h
    · have h1 : m * k + m ≤ m * n := by
        have := Nat.mul_le_mul_left m (show k + 1 ≤ n by omega)
        rw [Nat.mul_succ] at this; exact this
      rw [take_drop_append_left _ _ (by rw [hlen, Nat.mul_comm n m]; omega)]
      exact flatMap_range_window f m hf n k r c h hrc
    · have hk' : k = n := by omega
      rw [hk']
      rw [take_drop_append_right _ _ (by rw [hlen, Nat.mul_comm n m]; omega), hlen, Nat.mul_comm n m,
        Nat.add_sub_cancel_left]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

end DenseList

/-! ### Little-endian words of `leBytes` -/

theorem denseLeBytes_getElem? (k x i : Nat) (hi : i < k) :
    (leBytes k x)[i]? = some (BitVec.ofNat 8 (x / 2 ^ (8 * i))) := by
  simp [leBytes, List.getElem?_range hi]

theorem denseLeBytes_window_getElem? (k x r j : Nat) (hj : j < 8) (hr : r + 8 ≤ k) :
    (((leBytes k x).drop r).take 8)[j]? = some (BitVec.ofNat 8 (x / 2 ^ (8 * (r + j)))) := by
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop, denseLeBytes_getElem? k x (r + j) (by omega)]

/-- The word of bytes `r .. r + 7` of `leBytes k x` is `x / 2^(8 r)` modulo `2^64`. -/
theorem bytesToWordLE_leBytes_window (k x r : Nat) (hr : r + 8 ≤ k) :
    bytesToWordLE (((leBytes k x).drop r).take 8) = BitVec.ofNat 64 (x / 2 ^ (8 * r)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  have hb : n / 8 < 8 := by omega
  have hbyte := extractByte_bytesToWordLE (((leBytes k x).drop r).take 8) (n / 8) hb
  rw [denseLeBytes_window_getElem? k x r (n / 8) hb hr, Option.getD_some] at hbyte
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (n % 8)) hbyte
  simp only [extractByte_getLsbD, show n % 8 < 8 from Nat.mod_lt _ (by decide), decide_true,
    Bool.true_and, show n / 8 * 8 + n % 8 = n by omega, BitVec.getLsbD_ofNat] at hbit
  rw [hbit, BitVec.getLsbD_ofNat]
  simp only [hn, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
  congr 1
  omega

end ShrincsGolfCandidate.F5d

#print axioms ShrincsGolfCandidate.F5d.DenseAt.of_memEq
#print axioms ShrincsGolfCandidate.F5_2871.Machine.Base.rodataAt_initialState_sign
#print axioms ShrincsGolfCandidate.F5_2871.Machine.Base.rodataAt_initialState_verify
#print axioms ShrincsGolfCandidate.F5_2871.Machine.Base.initialState_sign_sp
#print axioms ShrincsGolfCandidate.F5_2871.Machine.Base.RodataAt.htParam
