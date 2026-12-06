import ShrincsGolfCandidate.Bgs4.Scheme

/-!
# Gate carry: signer-side `H_msg` acceptance counts (`DecPosT`)

With the gate carry the signer accepts the trial answer `u` iff
`decodeHMsgT tbl u = decodeHMsg (gateXor (gateTgt tbl pos(u)) u)` is `some gd`, where `tbl` is the top-tree table.
The relabeling `gateRelabelT tbl : u ↦ gateXor (gateTgt tbl pos(u)) u` is a position-preserving involution
(`Codebook.gateRelabel_invol`, `Codebook.gateRelabel_bijective`). It maps `{u // DecPosT tbl P u}` bijectively onto
`{u // DecPos P u}` (`DecPos P u := ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat`), so every count of accepted
answers is unchanged (`card_decPosT`).

This file depends only on `Scheme`, so `BudgetsCompleteness` and `CapReduce2899` can both import it.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme

/-- `u` decodes, at the gate target read from the top table `tbl`, to an in-range position satisfying `P`. -/
def DecPosT (tbl : Nat → Nat → BitVec 256) (P : Nat → Prop) (u : BitVec 256) : Prop :=
  ∃ gd, decodeHMsgT tbl u = some gd ∧ P gd.pos.toNat

/-- The signer's gate relabeling at table `tbl`: xor the gate target of `u`'s position into the carried bits. -/
def gateRelabelT (tbl : Nat → Nat → BitVec 256) (u : BitVec 256) : BitVec 256 :=
  gateXor (gateTgt tbl (extractPos u).toNat) u

theorem gateRelabelT_invol (tbl : Nat → Nat → BitVec 256) (u : BitVec 256) :
    gateRelabelT tbl (gateRelabelT tbl u) = u :=
  gateRelabel_invol (gateTgt tbl) u

theorem gateRelabelT_bijective (tbl : Nat → Nat → BitVec 256) : Function.Bijective (gateRelabelT tbl) :=
  gateRelabel_bijective (gateTgt tbl)

theorem extractPos_gateRelabelT (tbl : Nat → Nat → BitVec 256) (u : BitVec 256) :
    extractPos (gateRelabelT tbl u) = extractPos u :=
  extractPos_gateXor _ u

theorem decodeHMsgT_eq_relabel (tbl : Nat → Nat → BitVec 256) (u : BitVec 256) :
    decodeHMsgT tbl u = decodeHMsg (gateRelabelT tbl u) := rfl

/-- The relabeled answer decodes, at the gate target, exactly as `u` decodes in the fixed coordinates. -/
theorem decodeHMsgT_gateRelabelT (tbl : Nat → Nat → BitVec 256) (u : BitVec 256) :
    decodeHMsgT tbl (gateRelabelT tbl u) = decodeHMsg u := by
  rw [decodeHMsgT_eq_relabel, gateRelabelT_invol]

/-- A signer-accepted digest sits at the answer's position field. -/
theorem decodeHMsgT_pos {tbl : Nat → Nat → BitVec 256} {u : BitVec 256} {gd : GoodDigest}
    (h : decodeHMsgT tbl u = some gd) : gd.pos = extractPos u := by
  rw [decodeHMsg_pos h]; exact extractPos_gateRelabelT tbl u

theorem decPosT_iff (tbl : Nat → Nat → BitVec 256) (P : Nat → Prop) (u : BitVec 256) :
    DecPosT tbl P u ↔ ∃ gd, decodeHMsg (gateRelabelT tbl u) = some gd ∧ P gd.pos.toNat := Iff.rfl

theorem decPosT_gateRelabelT (tbl : Nat → Nat → BitVec 256) (P : Nat → Prop) (u : BitVec 256) :
    DecPosT tbl P (gateRelabelT tbl u) ↔ ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat := by
  unfold DecPosT; rw [decodeHMsgT_gateRelabelT]

theorem DecPosT.mono {tbl : Nat → Nat → BitVec 256} {P Q : Nat → Prop} {u : BitVec 256}
    (h : DecPosT tbl P u) (hPQ : ∀ n, P n → Q n) : DecPosT tbl Q u := by
  obtain ⟨gd, hd, hp⟩ := h; exact ⟨gd, hd, hPQ _ hp⟩

/-- The relabeling as an equivalence between signer-accepted and fixed-coordinate accepted answers. -/
def decPosTEquiv (tbl : Nat → Nat → BitVec 256) (P : Nat → Prop) (Q : BitVec 256 → Prop)
    (hQ : ∀ u, Q u ↔ ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat) :
    {u : BitVec 256 // DecPosT tbl P u} ≃ {u : BitVec 256 // Q u} where
  toFun x := ⟨gateRelabelT tbl x.1, (hQ _).mpr x.2⟩
  invFun y := ⟨gateRelabelT tbl y.1, (decPosT_gateRelabelT tbl P y.1).mpr ((hQ _).mp y.2)⟩
  left_inv x := Subtype.ext (gateRelabelT_invol tbl x.1)
  right_inv y := Subtype.ext (gateRelabelT_invol tbl y.1)

/-- Counting form for any predicate `Q` equivalent to `DecPos P` (any `Fintype` instances). Use it with
    `Q := DecPos P` and `hQ := fun _ => Iff.rfl`. -/
theorem card_decPosT_eq (tbl : Nat → Nat → BitVec 256) (P : Nat → Prop) (Q : BitVec 256 → Prop)
    (hQ : ∀ u, Q u ↔ ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat)
    [Fintype {u : BitVec 256 // DecPosT tbl P u}] [Fintype {u : BitVec 256 // Q u}] :
    Fintype.card {u : BitVec 256 // DecPosT tbl P u} = Fintype.card {u : BitVec 256 // Q u} :=
  Fintype.card_congr (decPosTEquiv tbl P Q hQ)

open Classical in
/-- Exact transfer of acceptance counts: `card {u // DecPosT tbl P u} = card {u // DecPos P u}` (the right-hand side
    is `DecPos P` unfolded; it is definitionally `Fintype.card {u // DecPos P u}` under `open Classical`). -/
theorem card_decPosT (tbl : Nat → Nat → BitVec 256) (P : Nat → Prop) :
    Fintype.card {u : BitVec 256 // DecPosT tbl P u} =
      Fintype.card {u : BitVec 256 // ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat} :=
  card_decPosT_eq tbl P _ (fun _ => Iff.rfl)

end ShrincsGolfCandidate.Bgs4.Budgets
