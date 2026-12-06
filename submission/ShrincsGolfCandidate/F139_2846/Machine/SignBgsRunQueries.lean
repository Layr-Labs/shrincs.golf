import ShrincsGolfCandidate.F139_2846.Machine.SignMerge
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows (Selection)

abbrev hashFrame : List (Nat × Nat) := [(0x1000, 0x1040), (0x1180, 0x11a0)]

def ChainReply (s t : MachineState) (a : BitVec 256) (cost : ExecCost) : Prop :=
  t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ AnswerAt t a ∧
  RegsPreserved VerifyMergeChain.clobbers s t ∧ MemEqOutside hashFrame s t ∧
  cost = ⟨25, 154, 1, 1⟩

private theorem leaf_header (r o l : Nat) : (w0BgsLeaf r o l).toNat < 2 ^ 60 := by
  unfold w0BgsLeaf
  have hr := Nat.mod_lt r (by decide : 0 < 16)
  have ho := Nat.mod_lt o (by decide : 0 < 256)
  have hl := Nat.mod_lt l (by decide : 0 < 16)
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem merge_header (r o d i : Nat) : (w0BgsMerge r o d i).toNat < 2 ^ 60 := by
  unfold w0BgsMerge
  have hr := Nat.mod_lt r (by decide : 0 < 16)
  have ho := Nat.mod_lt o (by decide : 0 < 256)
  have hd := Nat.mod_lt d (by decide : 0 < 8)
  have hi := Nat.mod_lt i (by decide : 0 < 32)
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem top_header (l i : Nat) : (w0BgsTopMerge l i).toNat < 2 ^ 60 := by
  unfold w0BgsTopMerge
  have hl := Nat.mod_lt l (by decide : 0 < 16)
  have hi := Nat.mod_lt i (by decide : 0 < 256)
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

/-- BGS leaf compression uses the same slot ABI as an internal chain-node merge. -/
theorem leaf_merge (s : MachineState) (p q ta : Word) (r o l : Nat) (guard child : NodeC)
    (hpc : s.pc = sign_pc_merge_c) (hp : SlotValid p) (hq : SlotValid q)
    (hpa : s.getReg .x12 = p) (hqa : s.getReg .x13 = q)
    (hg : SlotAt s p guard) (hc : SlotAt s q child)
    (hh : s.getReg .x10 = w0BgsLeaf r o l) (ht : s.getReg .x11 = ta) :
    SimRun signImage s (qQuery (reqBgsLeaf r o l ta guard child)) 25 (ChainReply s) :=
  SignMerge.merge_chain s p q (w0BgsLeaf r o l) ta guard child
    hpc hp hq hpa hqa hg hc hh (leaf_header r o l) ht

theorem internal_merge (s : MachineState) (p q ta : Word) (r o d i : Nat) (left right : NodeC)
    (hpc : s.pc = sign_pc_merge_c) (hp : SlotValid p) (hq : SlotValid q)
    (hpa : s.getReg .x12 = p) (hqa : s.getReg .x13 = q)
    (hl : SlotAt s p left) (hr : SlotAt s q right)
    (hh : s.getReg .x10 = w0BgsMerge r o d i) (ht : s.getReg .x11 = ta) :
    SimRun signImage s (qQuery (reqBgsMerge r o d i ta left right)) 25 (ChainReply s) :=
  SignMerge.merge_chain s p q (w0BgsMerge r o d i) ta left right
    hpc hp hq hpa hqa hl hr hh (merge_header r o d i) ht

theorem top_merge_c (s : MachineState) (p q ta : Word) (i : Nat) (left right : NodeC)
    (hpc : s.pc = sign_pc_merge_c) (hp : SlotValid p) (hq : SlotValid q)
    (hpa : s.getReg .x12 = p) (hqa : s.getReg .x13 = q)
    (hl : SlotAt s p left) (hr : SlotAt s q right)
    (hh : s.getReg .x10 = w0BgsTopMerge 4 i) (ht : s.getReg .x11 = ta) :
    SimRun signImage s (qQuery (reqBgsTopMerge4 i ta left right)) 25 (ChainReply s) :=
  SignMerge.merge_chain s p q (w0BgsTopMerge 4 i) ta left right
    hpc hp hq hpa hqa hl hr hh (top_header 4 i) ht

theorem top_merge_m (s : MachineState) (ta : Word) (l i : Nat) (left right : NodeM)
    (hpc : s.pc = sign_pc_merge_m)
    (hh : s.getReg .x10 = w0BgsTopMerge l i) (ht : s.getReg .x11 = ta)
    (hl0 : s.getReg .x12 = (packNodeM left).1) (hl1 : s.getReg .x13 = (packNodeM left).2)
    (hr0 : s.getReg .x14 = (packNodeM right).1) (hr1 : s.getReg .x15 = (packNodeM right).2) :
    SimRun signImage s (qQuery (reqBgsTopMerge l i ta left right)) 15 (fun t ans cost =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getMem 0x1180#64 = ans.extractLsb' 0 64 ∧ t.getMem 0x1188#64 = ans.extractLsb' 64 64 ∧
      t.getMem 0x1190#64 = ans.extractLsb' 128 64 ∧ t.getMem 0x1198#64 = ans.extractLsb' 192 64 ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x16] s t ∧
      MemEqOutside hashFrame s t ∧ cost = ⟨15, 144, 1, 1⟩) :=
  SignMerge.merge s (w0BgsTopMerge l i) ta left right hpc hh ht hl0 hl1 hr0 hr1

attribute [local irreducible] SignBgsIdeal.bgs

theorem ideal_budget (h : Hash) (seed : Node) (ta : Word) (sel : Selection) (u : Fin 32) :
    qBlocks h (SignBgsIdeal.bgs seed ta sel u) = 655807 ∧
    Spec.hashCalls h (SignBgsIdeal.bgs seed ta sel u) = 655807 ∧
    AllQueriesBounded (SignBgsIdeal.bgs seed ta sel u) :=
  ⟨(SignBgsIdeal.bgs_cost h seed ta sel u).1, (SignBgsIdeal.bgs_cost h seed ta sel u).2,
    SignBgsIdeal.bgs_bounded seed ta sel u⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries
