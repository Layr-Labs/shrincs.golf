-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.WotsDpTab

/-! A loaded DP section supplies every count read by the two unranking loops. -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Survive

theorem read_word (n : Nat) : bytesToWordLE (bytesLE n 8) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 8 := by omega
  have h := congrArg (fun w : Byte => w.getLsbD (i % 8))
    (extractByte_bytesToWordLE (bytesLE n 8) (i / 8) hj)
  rw [extractByte_getLsbD, decide_eq_true (by omega), Bool.true_and,
    show i / 8 * 8 + i % 8 = i by omega] at h
  rw [h, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  rw [bytesLE, List.getElem?_eq_getElem (by simpa using hj), Option.getD_some,
    List.getElem_map, List.getElem_range, BitVec.getLsbD_ofNat, decide_eq_true (by omega),
    Bool.true_and, Nat.testBit_shiftRight]
  congr 1
  omega

private theorem initial_parts (row : List Nat) :
    [row].flatMap wordsLE = [] ++ (wordsLE ([row].getLastD []) ++ []) := by
  simp

private theorem row_parts {w plain n k : Nat} (hw : 1 < w) (hk : k ≤ n) :
    ∃ pre row post, (dpRows (widths w plain n)).flatMap wordsLE =
      pre ++ (wordsLE row ++ post) ∧ pre.length = 4096 * k ∧ RowOK w plain k row := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    refine ⟨[], _, [], ?_, rfl, last_row hw plain 0⟩
    rw [show widths w plain 0 = [] by simp [widths], dpRows]
    exact initial_parts _
  | succ n ih =>
    rw [widths_succ, dpRows, List.flatMap_append, List.flatMap_singleton]
    by_cases hn : k = n+1
    · subst k
      refine ⟨_, _, [], by rw [List.append_nil], ?_, next_row (last_row hw plain n) hw⟩
      rw [dpRows_bytes_length, widths_length, Nat.mul_comm]
    · obtain ⟨pre, row, post, he, hl, hr⟩ := ih (by omega)
      exact ⟨pre, row, post ++ _, by rw [he, List.append_assoc, List.append_assoc], hl, hr⟩

private theorem cell_parts {w plain n k x : Nat} (hw : 1 < w) (hk : k ≤ n) (hx : x < 512) :
    ∃ pre post, (dpRows (widths w plain n)).flatMap wordsLE =
      pre ++ (bytesLE (count w plain k x) 8 ++ post) ∧ pre.length = 4096 * k + 8 * x := by
  obtain ⟨a, row, b, he, hl, hr⟩ := row_parts (plain := plain) hw hk
  have hx' : x < row.length := by rwa [hr.1]
  have hrow : wordsLE row = wordsLE (row.take x) ++
      (bytesLE (count w plain k x) 8 ++ wordsLE (row.drop (x+1))) := by
    conv_lhs => rw [← List.take_append_drop x row, List.drop_eq_getElem_cons hx', hr.2 x hx']
    rw [wordsLE, List.flatMap_append, List.flatMap_cons]
    rfl
  refine ⟨a ++ wordsLE (row.take x), wordsLE (row.drop (x+1)) ++ b, ?_, ?_⟩
  · simp only [he, hrow, List.append_assoc]
  · rw [List.length_append, hl, wordsLE_length, List.length_take, min_eq_left hx'.le, Nat.mul_comm x]

theorem table_of_bytes {s : MachineState} {tbl w cut n V : Nat}
    (h : DataAt (dpBytes w cut n) tbl s) (hw : 1 < w) (hc : cut ≤ n) (hV : V < 512) :
    Table s tbl w (n - cut) n V := by
  have e : dpBytes w cut n = (dpRows (widths w (n - cut) n)).flatMap wordsLE := by
    rw [dpBytes, widths, show n - (n - cut) = cut by omega, min_eq_right (by omega)]
  intro k hk x hx
  obtain ⟨pre, post, he, hl⟩ := cell_parts (plain := n-cut) hw hk (hx.trans_lt hV)
  rw [e, he] at h
  have hlen : (bytesLE (count w (n-cut) k x) 8).length = 8 := by simp [bytesLE]
  have hmem := h (512 * k + x) (by rw [List.length_append, List.length_append, hlen]; omega)
  have ht := List.take_left (l₁ := bytesLE (count w (n-cut) k x) 8) (l₂ := post)
  rw [hlen] at ht
  rw [show 8 * (512 * k + x) = pre.length by omega, List.drop_left,
    ht, read_word] at hmem
  rwa [ent, Nat.add_assoc, ← hl]

end ShrincsGolfCandidate.S2769.Machine.WDp
