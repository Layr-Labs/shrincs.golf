import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBatch
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunCounters
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailCodec

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFields

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.WireLayout

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 3000

def cap (i : Fin 5) : Nat := ![43886, 44908, 54093, 56611, 1758] i

def quotientNat (p : Parts) (i : Fin 5) : Nat :=
  if h : i.val < 4 then (p.authQuot ⟨i.val, h⟩).val else p.topQuot.val

def high (p : Parts) (i : Fin 5) : Nat := quotientNat p i / 2 ^ 96

def insertHigh (p : Parts) (i : Fin 5) (acc : Nat) : Nat := acc * cap i + high p i

def quotients (p : Parts) (acc : Nat) : Nat :=
  insertHigh p 0 (insertHigh p 1 (insertHigh p 2 (insertHigh p 3 (insertHigh p 4 acc))))

open SignPackRunBatch (digit batch batches)

private def digitsValue (p : Parts) (n : Nat) : Nat :=
  ∑ j : Fin n, digit p j.val * 139 ^ j.val

private theorem digits_succ (p : Parts) (n : Nat) :
    digitsValue p (n + 1) = digitsValue p n + digit p n * 139 ^ n := by
  simp only [digitsValue, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private theorem digits_four (p : Parts) (n : Nat) :
    digitsValue p (4 * (n + 1)) = digitsValue p (4 * n) + batch p (4 * n) * 139 ^ (4 * n) := by
  rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
  simp only [digits_succ, batch, pow_succ]
  ring

private theorem batches_eq (p : Parts) (n acc : Nat) :
    batches p n acc = digitsValue p (4 * n) + acc * 139 ^ (4 * n) := by
  induction n generalizing acc with
  | zero => simp [batches, digitsValue]
  | succ n ih =>
    have he : 4 * (n + 1) = 4 * n + 4 := by omega
    rw [batches, ih, digits_four, he, pow_add]
    change _ = _ + acc * (139 ^ (4 * n) * 373301041)
    ring

open private partDigit from ShrincsGolfCandidate.F139_2846.Wire in
private theorem final_digits (p : Parts) (acc : Nat) :
    batches p 43 (acc * 139 + digit p 172) =
      pack139Nat 173 (partDigit p) + 139 ^ 173 * acc := by
  have he : digitsValue p 173 = pack139Nat 173 (partDigit p) := by
    unfold digitsValue pack139Nat
    apply Finset.sum_congr rfl
    intro j _
    simp only [digit, Nat.mod_eq_of_lt j.isLt]
  have hs : digitsValue p 173 =
      digitsValue p (4 * 43) + digit p (4 * 43) * 139 ^ (4 * 43) := digits_succ p (4 * 43)
  have hp : 139 ^ (173 : Nat) = 139 ^ (4 * 43) * 139 := pow_succ _ _
  rw [← he, batches_eq, hs, hp]
  change digitsValue p 172 + (acc * 139 + digit p 172) * 139 ^ 172 = _
  generalize (139 : Nat) ^ (172 : Nat) = w
  ring

open private qHigh topHigh from ShrincsGolfCandidate.F139_2846.Wire in
theorem high_bound (p : Parts) (i : Fin 5) : high p i < cap i := by
  fin_cases i
  · exact (qHigh 0 (p.authQuot 0)).isLt
  · exact (qHigh 1 (p.authQuot 1)).isLt
  · exact (qHigh 2 (p.authQuot 2)).isLt
  · exact (qHigh 3 (p.authQuot 3)).isLt
  · exact (topHigh p.topQuot).isLt

def scalar (p : Parts) (rank : Nat) : Nat :=
  quotients p (SignPackRunCounters.remainders p rank) * 2 + saltTop1 p.salt

def tailValue (p : Parts) (rank : Nat) : Nat :=
  batches p 43 (scalar p rank * 139 + digit p 172)

open private mixedRadixEquiv from ShrincsGolfCandidate.F139_2846.WireLayout in
private theorem radix_cons (a : Nat) (as : List Nat) (h : ∀ b ∈ a :: as, 0 < b)
    (fields : TailFields (a :: as)) :
    (mixedRadixEquiv (a :: as) h fields).val =
      fields.1.val + a * (mixedRadixEquiv as (fun b hb => h b (List.mem_cons_of_mem _ hb)) fields.2).val :=
  rfl

open private mixedRadixEquiv from ShrincsGolfCandidate.F139_2846.WireLayout in
private theorem radix_empty (h : ∀ b ∈ ([] : List Nat), 0 < b) (x : TailFields []) :
    (mixedRadixEquiv [] h x).val = 0 := rfl

private def scalarLE (p : Parts) (rank : Nat) : Nat :=
  let r₃ := p.ctr 3 % step 3 + step 3 * rank
  let r₂ := p.ctr 2 % step 2 + step 2 * r₃
  let r₁ := p.ctr 1 % step 1 + step 1 * r₂
  let r₀ := p.ctr 0 % step 0 + step 0 * r₁
  let q₄ := high p 4 + cap 4 * r₀
  let q₃ := high p 3 + cap 3 * q₄
  let q₂ := high p 2 + cap 2 * q₃
  let q₁ := high p 1 + cap 1 * q₂
  let q₀ := high p 0 + cap 0 * q₁
  saltTop1 p.salt + 2 * q₀

private theorem scalar_eq (p : Parts) (rank : Nat) : scalar p rank = scalarLE p rank := by
  simp only [scalar, scalarLE, quotients, insertHigh, SignPackRunCounters.remainders,
    SignPackRunCounters.insert]
  ring

open private nodeBit encodedTail simplexOf partDigit from ShrincsGolfCandidate.F139_2846.Wire in
theorem tailValue_eq (p : Parts) (h : SignPackRunRank.Bounded p) :
    tailValue p (rankSimplex4 (SignPackRunRank.simplex p h)).val =
      (tailEquiv (encodedTail p h)).val := by
  rw [tailValue, final_digits, scalar_eq]
  have hb : (nodeBit p.salt).toNat = saltTop1 p.salt := by
    have hl := saltTop1_lt p.salt
    simp only [nodeBit, saltTop1, nodeCBit120, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [tailEquiv, encodedTail, tailRadices, radix_cons, radix_empty, Nat.mul_zero, Nat.add_zero, scalarLE]
  rw [← hb]
  rfl

open private encodeParts encodedTail from ShrincsGolfCandidate.F139_2846.Wire in
theorem tail_encoding (sig : Sig) (h : CtrInBounds sig) :
    let p := sigParts sig
    let x := tailValue p (rankSimplex4 (SignPackRunRank.simplex p h)).val
    x < 2 ^ (8 * WireLayout.TAIL_BYTES) ∧
      (WireLayout.unpackRegions (WireCodec.encodeSig sig)).tail = BitVec.ofNat (8 * WireLayout.TAIL_BYTES) x := by
  dsimp only
  rw [tailValue_eq (sigParts sig) h]
  refine ⟨(tailEquiv (encodedTail (sigParts sig) h)).isLt.trans WireLayout.tail_limit_lt, ?_⟩
  rw [SignPackRunTailCodec.encode_tail sig h]
  rfl

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFields
