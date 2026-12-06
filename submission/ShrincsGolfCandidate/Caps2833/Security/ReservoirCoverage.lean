import ShrincsGolfCandidate.Caps2833.Security.SaltCache
import ShrincsGolfCandidate.Caps2833.Occupancy.GridPairs

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf Forest Advance F5Caps2833.Occupancy
open F5Caps2833.Occupancy.Tape (Hit Free pool selectedCharge fullCharge)
open F5_2871.OccFirewall (umean)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- The state actually used to scan a row. Several attempts may refer to a
previously used slot, and an attempt may search the whole row without success. -/
structure Attempt (n : Nat) where
  slot : Fin n
  memo : Memo
  answers : Answers

def Attempt.opened {n : Nat} (history : Fin n → Hit) (run : Attempt n) : Option Receipt :=
  let row := pledged run.memo run.answers (history run.slot)
  (first row).bind (fun i => (decode (row i)).map ForestReceipt.receipt)

theorem Attempt.member {n : Nat} (h : Fin n → Hit) (a : Attempt n) {r : Receipt}
    (hr : a.opened h = some r) : r ∈ pool n h := by
  let row := pledged a.memo a.answers (h a.slot)
  change ((first row).bind (fun i => (decode (row i)).map ForestReceipt.receipt)) = some r at hr
  cases e : first row with
  | none => simp only [e, Option.bind_none] at hr; cases hr
  | some i =>
    rw [e] at hr
    cases d : decode (row i) with
    | none => simp only [Option.bind_some, d, Option.map_none] at hr; cases hr
    | some val =>
      simp only [Option.bind_some, d, Option.map_some, Option.some.injEq] at hr
      subst r
      exact pool_receipt h a.slot a.memo a.answers i val e d

def receipts {n : Nat} (h : Fin n → Hit) (attempts : List (Attempt n)) : List Receipt :=
  attempts.filterMap (Attempt.opened h)

theorem receipts_sub {n : Nat} (h : Fin n → Hit) (attempts : List (Attempt n)) :
    receipts h attempts ⊆ pool n h := by
  intro r hr
  obtain ⟨a, _, ar⟩ := List.mem_filterMap.mp hr
  exact a.member h ar

/-- The only signing receipts used below are the successful responses of the
concrete chronological salt search on each supplied cache and answer row. -/
theorem attempted_pool (n : Nat) (calls : (Fin n → Hit) → BitVec 256 → List (Attempt n)) :
    umean (Fin n → Hit) (selectedCharge (fun h u => receipts h (calls h u))) ≤
      umean (Fin n → Free) (fullCharge n) :=
  Tape.selected_pool_bound n _ (fun h u => receipts_sub h (calls h u))

#print axioms Attempt.member
#print axioms attempted_pool
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
