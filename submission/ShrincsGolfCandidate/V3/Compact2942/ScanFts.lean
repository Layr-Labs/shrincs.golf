import ShrincsGolfCandidate.V3.Compact2942.Views
import ShrincsGolfCandidate.V3.Compact2942.Table

namespace ShrincsGolfCandidate.V3.Compact2942.ScanFts
open ShrincsGolf OracleComp OracleSpec Wire Requests BgsCode
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

def scan (m : Message) (r : Node) (base : Nat) : Nat → Nat → OracleComp HashSpec (BitVec 3)
  | 0, j => pure (BitVec.ofNat 3 j)
  | fuel + 1, j => do
    let answer ← HashSpec.query (reqHMsg (base + j) r m)
    if hmsgAccept answer then return BitVec.ofNat 3 j
    scan m r base fuel (j + 1)

def expandBase (m : Message) (s : Short) : OracleComp HashSpec (Option Long) :=
  let q := compactView s
  if usable q then
    (Wire.restore s ·) <$> scan m (Views.randomizer q.lowNodes) (8 * q.group.toNat) 7 0
  else pure none

theorem calls_scan (h : Hash) (m : Message) (r : Node) (base fuel j : Nat) :
    Table.calls h (scan m r base fuel j) ≤ fuel := by
  induction fuel generalizing j with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, Table.calls_query_bind]
    split
    · simp
    · have h' := ih (j + 1); omega

theorem minimal (p : Nat → Bool) (fuel start x : Nat)
    (found : Spec.findCtrAux p fuel start = some x) :
    p x = true ∧ start ≤ x ∧ ∀ i, start ≤ i → i < x → p i = false := by
  induction fuel generalizing start with
  | zero => simp [Spec.findCtrAux] at found
  | succ n ih =>
    rw [Spec.findCtrAux] at found
    split at found
    next hp =>
      injection found with hx; subst x
      exact ⟨hp, le_rfl, fun _ _ _ => by omega⟩
    next hp =>
      obtain ⟨ok, lo, prev⟩ := ih (start + 1) found
      refine ⟨ok, by omega, ?_⟩
      intro i h₁ h₂
      by_cases hi : i = start
      · simpa [hi] using hp
      · exact prev _ (by omega) h₂

private theorem scan_hit (h : Hash) (m : Message) (r : Node) (base fuel j t : Nat)
    (lo : j ≤ t) (hi : t ≤ j + fuel)
    (hit : hmsgAccept (h (reqHMsg (base + t) r m)) = true)
    (miss : ∀ i, j ≤ i → i < t → hmsgAccept (h (reqHMsg (base + i) r m)) = false) :
    evalWithAnswerFn h (scan m r base fuel j) = BitVec.ofNat 3 t := by
  induction fuel generalizing j with
  | zero =>
    have e : j = t := by omega
    simp [scan, e]
  | succ n ih =>
    rw [scan, evalWithAnswerFn_bind]
    change evalWithAnswerFn h (if hmsgAccept (h (reqHMsg (base + j) r m)) then _ else _) = _
    by_cases e : j = t
    · subst j; simp [hit]
    · rw [miss j le_rfl (by omega)]
      exact ih (j + 1) (by omega) (by omega) (fun i a b => miss i (by omega) b)

theorem scan_honest (h : Hash) (m : Message) (r : Node) (c : BitVec 25)
    (hf : Spec.findFtsCtrF h r m = some c.toNat) :
    evalWithAnswerFn h (scan m r (8 * (cut 3 22 c).2.toNat) 7 0) = (cut 3 22 c).1 := by
  obtain ⟨hit, _, miss⟩ := minimal _ _ _ _ hf
  have group : (cut 3 22 c).2.toNat = c.toNat / 8 := by
    change (c.extractLsb' 3 22).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := c.isLt; omega)
  have off : (cut 3 22 c).1 = BitVec.ofNat 3 (c.toNat % 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [cut, BitVec.extractLsb'_toNat]
  rw [off, group]
  have splitC : 8 * (c.toNat / 8) + c.toNat % 8 = c.toNat := by omega
  apply scan_hit <;> try omega
  · rw [splitC]; exact hit
  · intro i _ hi; exact miss _ (Nat.zero_le _) (by omega)

end ShrincsGolfCandidate.V3.Compact2942.ScanFts
