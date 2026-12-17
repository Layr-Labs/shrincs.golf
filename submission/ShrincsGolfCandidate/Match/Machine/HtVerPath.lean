import ShrincsGolfCandidate.Match.Machine.HtVerLeaf

/-! # `ht_verify`: slots of the path nodes -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

theorem leafAt_lt (q : HTPos) (l : Nat) (hl : l < 4) : q.leafAt l < htN l := by
  interval_cases l
  exacts [q.lf0.isLt, q.lf1.isLt, q.lf2.isLt, q.lf3.isLt]

theorem shallow_le (l lf : Nat) (hl : l < 4) (hlf : lf < htN l) : shallow l lf ≤ l % 2 := by
  unfold shallow
  split_ifs with h
  · interval_cases l <;> simp only [htN, htDeep] at h hlf <;> omega
  · omega

/-- Slots of layer `l`: one after another, up to slot 36 for the top sibling of layer 3. -/
theorem lay_slots (q : HTPos) (l : Nat) (hl : l < 4) :
    if l = 3 then laySlot q l + (pathLen l (q.leafAt l) - 2) = 36 else laySlot q l + (pathLen l (q.leafAt l) - 2) < 36 ∧ laySlot q (l + 1) = laySlot q l + (pathLen l (q.leafAt l) - 2) + 1 := by
  have h0 := shallow_le 0 _ (by decide) (leafAt_lt q 0 (by decide))
  have h1 := shallow_le 1 _ (by decide) (leafAt_lt q 1 (by decide))
  have h2 := shallow_le 2 _ (by decide) (leafAt_lt q 2 (by decide))
  have h3 := shallow_le 3 _ (by decide) (leafAt_lt q 3 (by decide))
  have e1 : shallow 1 q.lf1.val = shallow 1 (q.leafAt 1) := rfl
  have e3 : shallow 3 q.lf3.val = shallow 3 (q.leafAt 3) := rfl
  interval_cases l <;> simp only [laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, htHeight, e1, e3] <;> simp <;> omega

/-- The code reads the node `sib` next to `cur` from address `A`. -/
def Sib (s : MachineState) (A : Nat) (cur sib : Node) : Prop :=
  if A = mnodeA 36 then
    ∃ u, TopSlot s u ∧ u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX ∧ sib = topJoin (pkSumIn s) u cur
  else s.getMem (BitVec.ofNat 64 A) ||| (s.getMem (BitVec.ofNat 64 (A + 24)) &&& nodeLo0 cur) = nodeLo0 sib ∧ s.getMem (BitVec.ofNat 64 (A + 8)) = nodeLo1 sib ∧ nodeHiBit sib = 0

theorem slot_hi {n : Nat} (hn : n < 2) (h : 0#64 = BitVec.ofNat 64 n) : n = 0 := by
  interval_cases n
  · rfl
  · exact absurd h (by decide)

theorem slot_sib (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {j : Nat} (hj : j < 36) (cur : Node) : Sib s (mnodeA j) cur (sibAt gd.pos p j cur) := by
  obtain ⟨h1, h2, h3⟩ := V.slots.join (fun j => (V.enc.2.2.2.2.2.2 j).trans_le (by decide)) hj cur
  rw [Sib, if_neg (show mnodeA j ≠ mnodeA 36 by unfold mnodeA; omega)]
  rw [V.get hF _ (by unfold Saf mnodeA; omega), V.get hF _ (by unfold Saf mnodeA; omega), V.get hF _ (by unfold Saf mnodeA; omega)]
  exact ⟨h1, h2, slot_hi (nodeHiBit_lt2 _) h3⟩

theorem top_sib (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) (cur : Node) :
    Sib s (mnodeA 36) cur (topJoin (pkSumIn s0) authTop cur) := by
  have hp : pkSumIn s = pkSumIn s0 := by
    have hl : s.getMem 32#64 = s0.getMem 32#64 := V.get hF 32 (by unfold Saf; decide)
    have hh : s.getMem 40#64 = s0.getMem 40#64 := V.get hF 40 (by unfold Saf; decide)
    rw [pkSumIn, hl, hh]; rfl
  rw [Sib, if_pos rfl]
  refine ⟨authTop, ?_, V.topOk, by rw [hp]⟩
  exact ⟨(V.get hF _ (by unfold Saf; decide)).trans V.top.lo, (V.get hF _ (by unfold Saf; decide)).trans V.top.hi,
    (V.get hF _ (by unfold Saf; decide)).trans V.top.mask⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
