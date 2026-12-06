import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunSelection

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunOutputs

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.OccOwner
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsOwner
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunSelection
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgFields (selectedLeaf selectedDigits)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel (sibling)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule (eval_row)

open private ownerAt ownerRow eq_subtree from ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

/-- Child roots for a round. The last round starts with zero children. -/
def child (h : Hash) (seed : Node) (ta : BitVec 64) (r o i : Nat) : NodeC :=
  if r = 11 then zeroNodeC else bgsRoundRootC h seed ta (10 - r) ((o % 16) * 16 + i)

def selected (sel : Selection) (k : Nat) (rs : RowResult k) (r : Nat) : Option (OwnerResult r) :=
  if hr : 11 - k = r then some (hr ▸ ownerAt rs.entries (sel.owner (11 - k))) else rs.previous r

private theorem row_congr {α : Type} (f g : Nat → OracleComp HashSpec α) (n i : Nat)
    (h : ∀ j, i ≤ j → j < i + n → f j = g j) :
    SignBgsSchedule.row f n i = SignBgsSchedule.row g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [SignBgsSchedule.row, h i le_rfl (by omega),
      ih (i + 1) (fun j hj hj' => h j (by omega) (by omega))]

private theorem owner_congr (seed : Node) (ta : BitVec 64) (r o lf : Nat) (digit : Nat → Nat)
    (tracked : Bool) (x y : Nat → NodeC) (h : ∀ i < 2 ^ rowDepth r, x i = y i) :
    owner seed ta r o lf digit tracked x = owner seed ta r o lf digit tracked y := by
  unfold owner
  suffices he : SignBgsLeaf.leafRow seed ta r o lf (digit (rowDepth r)) tracked x =
      SignBgsLeaf.leafRow seed ta r o lf (digit (rowDepth r)) tracked y by rw [he]
  unfold SignBgsLeaf.leafRow
  apply row_congr
  intro i _ hi
  rw [h i (by omega)]

def idealOwner (h : Hash) (seed : Node) (ta : BitVec 64) (sel : Selection) (r : Nat) :
    OwnerResult r :=
  evalWithAnswerFn h (owner seed ta r (sel.owner r) (sel.leaf r) (sel.digit r) true
    (child h seed ta r (sel.owner r)))

private theorem last_selected (h : Hash) (seed : Node) (ta : BitVec 64) (sel : Selection)
    (k : Nat) (hk : k ≤ 11) (ho : sel.owner (11 - k) < owners (11 - k)) :
    ownerAt (evalWithAnswerFn h (rows seed ta sel k)).entries (sel.owner (11 - k)) =
      idealOwner h seed ta sel (11 - k) := by
  cases k with
  | zero =>
    simp only [rows, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ownerAt, Nat.sub_zero,
      ownerRow, eval_row, Nat.zero_add, Nat.mod_eq_of_lt ho, beq_self_eq_true, idealOwner, child,
      if_true]
    rfl
  | succ k =>
    have hpos : 11 - (k + 1) ≠ 11 := by omega
    have hdepth : rowDepth (11 - (k + 1)) = 4 := by exact if_neg hpos
    have hcount : owners (11 - k) = 256 := by simp [owners, show 11 - k ≠ 0 by omega]
    simp only [rows, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ownerAt, ownerRow, eval_row,
      Nat.zero_add, Nat.mod_eq_of_lt ho, beq_self_eq_true, idealOwner]
    apply congrArg (evalWithAnswerFn h)
    apply owner_congr
    intro i hi
    rw [hdepth] at hi
    let j := sel.owner (11 - (k + 1)) % 16 * 16 + i
    have hj : j < owners (11 - k) := by
      unfold j
      rw [hcount]
      have := Nat.mod_lt (sel.owner (11 - (k + 1))) (by decide : 0 < 16)
      omega
    change ((evalWithAnswerFn h (rows seed ta sel k)).entries ⟨j % owners (11 - k), _⟩).root = _
    rw [show (⟨j % owners (11 - k), Nat.mod_lt _ (by simp [hcount])⟩ : Fin (owners (11 - k))) =
        ⟨j, hj⟩ by exact Fin.ext (Nat.mod_eq_of_lt hj)]
    rw [eval_rows h seed ta sel k (by omega)]
    simp only [child, if_neg hpos]
    rw [show 10 - (11 - (k + 1)) = k by omega]

/-- Every completed round retains the selected owner's ideal record,
including the selected guard and edge prefixes. -/
theorem eval_selected (h : Hash) (seed : Node) (ta : BitVec 64) (sel : Selection)
    (k r : Nat) (hk : k ≤ 11) (hlo : 11 - k ≤ r) (hhi : r ≤ 11)
    (hown : ∀ i ≤ 11, sel.owner i < owners i) :
    selected sel k (evalWithAnswerFn h (rows seed ta sel k)) r =
      some (idealOwner h seed ta sel r) := by
  induction k with
  | zero =>
    have he : r = 11 := by omega
    subst r
    simp only [selected, Nat.sub_zero, dite_true, last_selected h seed ta sel 0 hk (hown 11 le_rfl)]
  | succ k ih =>
    by_cases he : 11 - (k + 1) = r
    · simp only [selected, dif_pos he, last_selected h seed ta sel (k + 1) hk (hown _ (by omega))]
      cases he
      rfl
    · rw [selected, dif_neg he]
      simp only [rows, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact ih (by omega) (by omega)

private theorem all_owners_bound (d : HMsgDecoded) :
    ∀ i ≤ 11, (selection d).owner i < owners i :=
  fun i hi => owner_lt d (⟨i, by omega⟩ : Fin 12)

theorem eval_bgs_selected (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 12) :
    let ta := BitVec.ofNat 64 d.pos.val
    selected (selection d) 11
      (evalWithAnswerFn h (SignBgsIdeal.bgs seed ta (selection d) d.uInit)).1 r.val =
      some (idealOwner h seed ta (selection d) r.val) := by
  dsimp only
  simp only [SignBgsIdeal.bgs, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact eval_selected h seed _ _ 11 r.val le_rfl (by omega) (by have := r.isLt; omega) (all_owners_bound d)

theorem ideal_edge (h : Hash) (seed : Node) (d : HMsgDecoded)
    (r : Fin 12) (j : Fin (rowDepth r.val)) :
    let ta := BitVec.ofNat 64 d.pos.val
    let sel := selection d
    let o := sel.owner r.val
    let a := sibling r.val j.val (sel.leaf r.val)
    (idealOwner h seed ta sel r.val).edgeNodes j =
      bgsEdgeChainF h r.val o j.val a ta 0 (bgsSubtreeF h seed ta r.val o
        (child h seed ta r.val o) (rowDepth r.val - 1 - j.val) a)
        (rowCap r.val j.val - sel.digit r.val j.val) := by
  exact eval_owner_edge h seed _ r.val _ _ _ _ (leaf_lt d r) j

theorem ideal_guard (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 12) :
    let ta := BitVec.ofNat 64 d.pos.val
    let sel := selection d
    let o := sel.owner r.val
    let l := sel.leaf r.val
    (idealOwner h seed ta sel r.val).guardNode =
      if rowHasGuard r.val then bgsGuardChainF h r.val o l ta 0
        (loNodeC (h (reqPrfBgs r.val o l ta seed)))
        (rowCap r.val (rowDepth r.val) - sel.digit r.val (rowDepth r.val))
      else zeroNodeC := by
  exact eval_owner_guard h seed _ r.val _ _ _ _ (leaf_lt d r)

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunOutputs
