import ShrincsGolfCandidate.Match.Machine.HtVerBase

/-! # `ht_verify`: slots of the path nodes -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_ht_verify CODE_run_chain CODE_hash_merge_m CODE_hout_nodem CODE_hout_node_c1 CODE_unrank_wots
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000

variable {s0 : MachineState} {pk : PublicKey} {gd : GoodDigest} {p : ParsedSig} {carry : Nat}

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
  s.getMem (BitVec.ofNat 64 A) ||| (s.getMem (BitVec.ofNat 64 (A + 24)) &&& nodeLo0 cur) = nodeLo0 sib ∧ s.getMem (BitVec.ofNat 64 (A + 8)) = nodeLo1 sib ∧ nodeHiBit sib = 0

theorem slot_hi {n : Nat} (hn : n < 2) (h : 0#64 = BitVec.ofNat 64 n) : n = 0 := by
  interval_cases n
  · rfl
  · exact absurd h (by decide)

theorem slot_sib (V : Env s0 pk gd p carry) {s : MachineState} (hF : Fr s0 s) {j : Nat} (hj : j < 36) (cur : Node) : Sib s (mnodeA j) cur (sibAt gd.pos p j cur) := by
  obtain ⟨h1, h2, h3⟩ := V.slots.join (fun j => (V.enc.2.2.2.2.2.2 j).trans_le (by decide)) hj cur
  unfold Sib
  rw [V.get hF _ (by unfold Saf mnodeA; omega), V.get hF _ (by unfold Saf mnodeA; omega), V.get hF _ (by unfold Saf mnodeA; omega)]
  exact ⟨h1, h2, slot_hi (nodeHiBit_lt2 _) h3⟩

theorem topJoin_words {v : Nat} (hv : v * 2 ^ 19 < MERKLE_RADIX) (cur : Node) :
    (BitVec.ofNat 64 (v * 2 ^ 19) ||| (BitVec.ofNat 64 (2 ^ 19 - 1) &&& nodeLo0 cur)) = nodeLo0 (topJoin v cur) ∧
    BitVec.ofNat 64 (v * 2 ^ 19 / 2 ^ 64) = nodeLo1 (topJoin v cur) ∧
    nodeHiBit (topJoin v cur) = 0 := by
  have hlt : v * 2 ^ 19 + 2 ^ 19 ≤ 2 ^ 128 := by simp only [MERKLE_RADIX, HI_A] at hv; omega
  exact join_words (v := v * 2 ^ 19) (b := 19) (by decide) (Nat.mul_mod_left _ _) hlt cur

end ShrincsGolfCandidate.S2769.Machine.HtVer
