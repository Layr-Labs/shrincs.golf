import ShrincsGolfCandidate.BigRung.M.Tree.SChildBlocks
import ShrincsGolfCandidate.BigRung.M.Tree.OtsKeyLoop
import Mathlib.Data.List.GetD

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (lo64 hi64)

abbrev Value := BitVec 129

structure Packed (s : MachineState) (base cap : ℕ) (vs : List Value) : Prop where
  slots : ∀ i < vs.length, s.getMem (dstLow base i) = lo64 (lo (vs.getD i 0)) ∧
    s.getMem (dstHigh base i) = hi64 (lo (vs.getD i 0))
  mask : (s.getMem (bmp base cap)).toNat = bitsNat vs

theorem Packed.empty {s : MachineState} {base cap : ℕ} (h : s.getMem (bmp base cap) = 0) : Packed s base cap [] :=
  ⟨by simp, by rw [h]; rfl⟩

theorem Packed.move {s t : MachineState} {base cap : ℕ} {vs : List Value} (h : Packed s base cap vs)
    (hn : vs.length ≤ cap) (hb : base ≤ 1024) (hc : cap ≤ 7)
    (mem : ∀ a : Word, base+8 ≤ a.toNat → a.toNat ≤ base+8+16*cap → t.getMem a = s.getMem a) : Packed t base cap vs := by
  constructor
  · intro j hj
    rw [mem (dstLow base j) (by simp [dstLow,BitVec.toNat_ofNat]; omega) (by simp [dstLow,BitVec.toNat_ofNat]; omega),
      mem (dstHigh base j) (by simp [dstHigh,BitVec.toNat_ofNat]; omega) (by simp [dstHigh,BitVec.toNat_ofNat]; omega)]
    exact h.slots j hj
  · rw [mem (bmp base cap) (by simp [bmp,BitVec.toNat_ofNat]; omega) (by simp [bmp,BitVec.toNat_ofNat]; omega)]; exact h.mask

local macro "apart" : tactic => `(tactic| (apply ne_of_toNat_ne; simp only [bmp,dstLow,dstHigh,BitVec.toNat_ofNat]; omega))

theorem Packed.push {s t : MachineState} {base cap : ℕ} {vs : List Value} (h : Packed s base cap vs)
    (hb : base ≤ 1024) (hc : cap ≤ 7) (hn : vs.length < cap) (v : Value)
    (vals : s.getMem 144 = lo64 (lo v) ∧ s.getMem 152 = hi64 (lo v) ∧ s.getMem 160 = W (xbit v))
    (mem : ∀ a, t.getMem a = emit s base cap vs.length a) : Packed t base cap (vs ++ [v]) := by
  constructor
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    rw [mem,mem]; unfold emit
    by_cases hj' : j < vs.length
    · rw [List.getD_append _ _ _ _ hj',if_neg (by apart), if_neg (by apart), if_neg (by apart),
        if_neg (by apart), if_neg (by apart), if_neg (by apart)]; exact h.slots j hj'
    · obtain rfl : j = vs.length := by omega
      rw [List.getD_append_right _ _ _ _ (by omega)]; simp only [Nat.sub_self, List.getD_cons_zero,
        if_neg (by apart : dstLow base vs.length ≠ bmp base cap), if_neg (by apart : dstHigh base vs.length ≠ bmp base cap),
        if_neg (by apart : dstLow base vs.length ≠ dstHigh base vs.length), if_pos rfl]; exact ⟨vals.1, vals.2.1⟩
  · rw [mem, emit, if_pos rfl, vals.2.2, Nat.mod_eq_of_lt (by omega),BitVec.or_comm,
      or_toNat _ _ vs.length (by rw [OTSKEY.W_shl _ _ (by omega)]; simp) (h.mask ▸ bitsNat_lt vs),
      OTSKEY.W_shl _ _ (by omega), OTSKEY.xbit_toNat, h.mask, bitsNat_append]; omega

theorem emit_out {s : MachineState} {base cap n : ℕ} (hc : n < cap) (hb : base ≤ 1024) (hk : cap ≤ 7)
    {a : Word} (ha : ¬ (base+8 ≤ a.toNat ∧ a.toNat ≤ base+8+16*cap)) : emit s base cap n a = s.getMem a := by
  rw [emit, if_neg (by apart), if_neg (by apart), if_neg (by apart)]

theorem readLows (s : MachineState) : ∀ (vs : List Value) (base : ℕ),
    (∀ i < vs.length, s.getMem (word (base + 16*i)) = lo64 (lo (vs.getD i 0)) ∧
      s.getMem (word (base+8 + 16*i)) = hi64 (lo (vs.getD i 0))) →
    s.readWords (word base) (2*vs.length) = loWs vs := by
  intro vs; induction vs with
  | nil => intro base _; rfl
  | cons v vs ih =>
    intro base mem
    have head := mem 0 (by simp)
    have tail := ih (base+16) (by
      intro i hi; have h := mem (i+1) (by simpa using hi)
      simpa only [List.getD_cons_succ, Nat.mul_succ, show base + (16*i+16) = base+16+16*i by omega,
        show base+8+(16*i+16) = base+16+8+16*i by omega] using h)
    simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at head
    rw [List.length_cons, Nat.mul_succ, MachineState.readWords, MachineState.readWords,
      show word base + 8 = word (base+8) from BitVec.ofNat_add_ofNat ..,
      show word (base+8) + 8 = word (base+16) from BitVec.ofNat_add_ofNat .., head.1,head.2,tail]; rfl

theorem packedQuery_eq {s : MachineState} {base cap blocks w : ℕ} {vs : List Value} (h : Packed s base cap vs)
    (hn : vs.length = cap) (hw : w < 2^64) (head : s.getMem (word base) = word w)
    (count : blocks = blocksFor (8 + 16 * cap + (cap + 7) / 8) - 1) :
    queryOfWords blocks (s.readWords (word base) (2*cap+2)) = packQuery w vs := by
  have lows := readLows s vs (base+8) (by intro i hi; exact h.slots i hi)
  rw [hn] at lows
  have last : word (base+8) + word (8*(2*cap)) = bmp base cap := by
    rw [BitVec.ofNat_add_ofNat]; unfold bmp; congr 1; omega
  rw [MachineState.readWords, head, show word base + 8 = word (base+8) from BitVec.ofNat_add_ofNat ..,
    OTSKEY.readWords_add s (2*cap) 1, lows, last, OTSKEY.readWords_one]
  simpa only [toNat_ofNat_lt hw, List.replicate_zero] using opk_query (word w) vs _ h.mask 0 blocks (hn ▸ count)

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.Packed.push
#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.packedQuery_eq
