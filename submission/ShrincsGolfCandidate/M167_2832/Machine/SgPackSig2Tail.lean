import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.SmallMix
import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon

/-!
# `M167_2832` `pack_sig` Mixed-Radix Tail Facts (`SgPackSig2Tail.lean`)

Pure facts about the small-digit list and its mixed-radix value `tailVal`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SmallMix

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Pure Mixed-Radix Facts -/

theorem bv_not_slt_zero {n : Nat} (hn : n < 2 ^ 63) :
    (!(BitVec.ofNat 64 n).slt 0#64) = true := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    show (0#64 : Word).toNat = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  split_ifs <;> omega

def tailVal (p : ParsedSig) (k : Nat) : Nat :=
  FracCodec.encode (smallRadList.drop k) ((smallDigitsOf p).drop k)

theorem smallRadList_getD_val :
    (∀ k < 11, smallRadList.getD k 0 = smallHeadRad k ∧ smallHeadRad k ≤ 1248709) ∧
    (∀ k, 11 ≤ k → k < 16 → smallRadList.getD k 0 = 141) ∧
    (∀ k, 16 ≤ k → k < 144 → smallRadList.getD k 0 = 134) := by
  have hget : ∀ (l1 l2 : List Nat) (k : Nat),
      (l1 ++ l2).getD k 0 = if k < l1.length then l1.getD k 0 else l2.getD (k - l1.length) 0 := by
    intro l1 l2 k; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; refine ⟨rfl, ?_⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k' <;> first | omega | decide
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 11) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show k - 11 < 5 by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_STEP1, show k - 11 < 5 by omega, ↓reduceIte, Option.getD_some, HI_1]
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 11) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show ¬ (k - 11 < 5) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_CHAINS, show k - 11 - 5 < 128 by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_CHAINS, show k - 11 - 5 < 128 by omega, ↓reduceIte, Option.getD_some, HI_A]

theorem smallDigitsOf_len {p : ParsedSig} (hp : Encodable p) :
    (smallDigitsOf p).length = 181 := by
  have h := FracCodec.valid_length (smallDigitsOf_valid hp)
  rw [smallRadList_length] at h; exact h

theorem smallDigitsOf_lt_rad {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    (smallDigitsOf p).getD k 0 < smallRadList.getD k 0 := by
  have h := (FracCodec.valid_iff_getD smallRadList (smallDigitsOf p)).mp (smallDigitsOf_valid hp)
  exact h.2 k (by rw [smallDigitsOf_len hp]; exact hk)

theorem tailVal_step {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    tailVal p k = (smallDigitsOf p).getD k 0 + smallRadList.getD k 0 * tailVal p (k + 1) := by
  have hrl : k < smallRadList.length := by rw [smallRadList_length]; exact hk
  have hxl : k < (smallDigitsOf p).length := by rw [smallDigitsOf_len hp]; exact hk
  unfold tailVal
  rw [List.drop_eq_getElem_cons hrl, List.drop_eq_getElem_cons hxl, FracCodec.encode_cons]
  simp [List.getD_eq_getElem?_getD, hrl, hxl]

theorem tailVal_181 (p : ParsedSig) : tailVal p 181 = 0 := by
  unfold tailVal; rw [List.drop_eq_nil_of_le (by rw [smallRadList_length])]; rfl

theorem tailVal_lt {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k ≤ 181) :
    tailVal p k < 2 ^ (8 * SMALL_BYTES) := by
  have hsub : ∀ {rs xs : List Nat}, FracCodec.valid rs xs = true →
      ∀ j ≤ rs.length, FracCodec.encode (rs.drop j) (xs.drop j) < (rs.drop j).prod ∧
        (rs.drop j).prod ≤ rs.prod := by
    intro rs xs hv; induction rs generalizing xs with
    | nil => cases xs with
      | nil => intro j hj; simp at hj; subst hj; simp
      | cons _ _ => simp [FracCodec.valid] at hv
    | cons r rs ih => cases xs with
      | nil => simp [FracCodec.valid] at hv
      | cons x xs =>
        obtain ⟨hx, hv'⟩ := FracCodec.valid_cons.mp hv
        intro j hj
        cases j with
        | zero => exact ⟨FracCodec.encode_lt (FracCodec.valid_cons.mpr ⟨hx, hv'⟩), le_rfl⟩
        | succ j' =>
          obtain ⟨h1, h2⟩ := ih hv' j' (by simpa using hj)
          refine ⟨h1, le_trans h2 ?_⟩
          rw [List.prod_cons]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h1 := hsub (smallDigitsOf_valid hp) k (by rw [smallRadList_length]; exact hk)
  exact lt_trans (lt_of_lt_of_le h1.1 h1.2) smallRadList_prod_lt

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail
