-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Connect count proofs to the shared row addresses. Locate each retained cell using the variable prefix sum and the shared cut tail.
import ShrincsGolfCandidate.Match.Machine.WotsDpTab
set_option debug.skipKernelTC true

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

private theorem row_parts {w plain n k : Nat} (hw : 1 < w) (hk : k ≤ n) :
    ∃ (pre : List Byte) (row : List Nat) (post : List Byte), dpPack w plain (widths w plain n) =
      pre ++ (wordsLE (row.take (dpSpan w plain k)) ++ post) ∧
      pre.length = 8 * dpStart w plain k ∧ RowOK w plain k row := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    refine ⟨[], _, [], ?_, rfl, last_row hw plain 0⟩
    rw [show widths w plain 0 = [] by simp [widths], dpPack, dpRows,
      List.nil_append, List.append_nil]
    rfl
  | succ n ih =>
    rw [widths_succ, dpPack, widths_length]
    by_cases hn : k = n+1
    · subst k
      refine ⟨_, _, [], by rw [List.append_nil], ?_, next_row (last_row hw plain n) hw⟩
      rw [dpPack_length, widths_length]
    · obtain ⟨pre, row, post, he, hl, hr⟩ := ih (by omega)
      exact ⟨pre, row, post ++ _, by rw [he, List.append_assoc, List.append_assoc], hl, hr⟩

private theorem cell_parts {w plain n k x : Nat} (hw : 1 < w) (hk : k ≤ n)
    (hx : x < dpSpan w plain k) :
    ∃ pre post, dpPack w plain (widths w plain n) =
      pre ++ (bytesLE (count w plain k x) 8 ++ post) ∧
      pre.length = 8 * dpStart w plain k + 8 * x := by
  obtain ⟨a, row, b, he, hl, hr⟩ := row_parts (plain := plain) hw hk
  let r := row.take (dpSpan w plain k)
  have hx' : x < r.length := by
    unfold r
    rw [List.length_take, hr.1, min_eq_left (show dpSpan w plain k ≤ 444 from min_le_left ..)]
    exact hx
  have val : r[x] = count w plain k x := by
    unfold r
    rw [List.getElem_take]
    apply hr.2
  have hrow : wordsLE r = wordsLE (r.take x) ++
      (bytesLE (count w plain k x) 8 ++ wordsLE (r.drop (x+1))) := by
    conv_lhs => rw [← List.take_append_drop x r, List.drop_eq_getElem_cons hx', val]
    rw [wordsLE, List.flatMap_append, List.flatMap_cons]
    rfl
  change _ = _ ++ (wordsLE r ++ _) at he
  refine ⟨a ++ wordsLE (r.take x), wordsLE (r.drop (x+1)) ++ b, ?_, ?_⟩
  · simp only [he, hrow, List.append_assoc]
  · rw [List.length_append, hl, wordsLE_length, List.length_take, min_eq_left hx'.le, Nat.mul_comm x]

theorem table_of_bytes {s : MachineState} {tbl w cut n V : Nat}
    (h : DpStored (dpBytes w cut n) tbl s) (hw : 1 < w) (hc : cut ≤ n) (hV : V < 444)
    (shape : (n = 11 ∨ n = 10 ∧ w = 54) ∧ (w = 43 → V ≤ 398) ∧
      (tbl = RO_DP_43_CUT2 → w = 43 ∧ n - cut = 9)) :
    Table s tbl w (n - cut) n V := by
  have e : dpBytes w cut n = dpPack w (n-cut) (widths w (n - cut) n) := by
    rw [dpBytes, widths, show n - (n - cut) = cut by omega, min_eq_right (by omega)]
  intro k hk x hx live
  have hs : x < dpSpan w (n-cut) k := by
    have h43 := shape.2.1
    have hn := shape.1
    unfold dpSpan
    split_ifs <;> omega
  obtain ⟨pre, post, he, hl⟩ := cell_parts hw hk hs
  rw [e, he] at h
  have hlen : (bytesLE (count w (n-cut) k x) 8).length = 8 := by simp [bytesLE]
  have hmem := h (dpStart w (n-cut) k + x) (by
    rw [List.length_append, List.length_append, hlen]; omega)
  have ht := List.take_left (l₁ := bytesLE (count w (n-cut) k x) 8) (l₂ := post)
  rw [hlen] at ht
  rw [show 8 * (dpStart w (n-cut) k + x) = pre.length by omega, List.drop_left,
    ht, read_word] at hmem
  have heq : dpPage tbl pre.length = page tbl k := by
    rw [hl, page]
    by_cases hc2 : tbl = RO_DP_43_CUT2
    · obtain ⟨ew, ep⟩ := shape.2.2 hc2
      rw [ew, ep]
      rw [ew, ep] at hs
      have h11 : k ≤ 11 := by have := shape.1; omega
      have hh : 8 * dpStart 43 9 k + 8*x < 7640 ↔ 764*k < 7640 := by
        interval_cases k <;> norm_num [dpStart,dpSpan,dpDegree] at hs ⊢ <;> omega
      simp only [dpPage, hh]
    · simp [dpPage, hc2]
  rw [heq] at hmem
  rwa [ent, Nat.add_assoc, ← hl]

end ShrincsGolfCandidate.S2769.Machine.WDp
