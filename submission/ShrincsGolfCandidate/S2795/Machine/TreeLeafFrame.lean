import ShrincsGolfCandidate.S2795.Machine.TreeLeafBlocks

/-! # Lane T1: active frame helpers -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

def lfZ : List (BitVec 32) := (CODE_ht_leaf_s0.drop 26).take 1
def lfX : List (BitVec 32) := (CODE_ht_leaf_s5.drop 0).take 11
shrincs_block lfZSym := symRun {} lfZ 0x1000#64 30
shrincs_block lfXSym := symRun {} lfX 0x1000#64 30

/-- `t` holds at `F + k` the registers that `s` had. -/
def Saved (L : List (Reg × Nat)) (F : Nat) (s t : MachineState) : Prop := ∀ p ∈ L, t.getMem (BitVec.ofNat 64 (F + p.2)) = s.getReg p.1

theorem Saved.keep {L : List (Reg × Nat)} {F : Nat} {s t u : MachineState} {rs : List (Nat × Nat)} (h : Saved L F s t) (hm : MemEqOutside rs t u)
    (hL : ∀ p ∈ L, p.2 < 128) (hF : F + 128 ≤ 2 ^ 64) (ho : ∀ rng ∈ rs, rng.2 ≤ F ∨ F + 104 ≤ rng.1) (hL' : ∀ p ∈ L, p.2 < 104) : Saved L F s u := fun p hp =>
  (hm _ fun rng hr => by have := ho rng hr; have := hL p hp; have := hL' p hp; rw [BitVec.toNat_ofNat]; omega).trans (h p hp)

def leafSave : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x24, 72), (.x27, 96)]
/-- Registers that `ht_leaf` changes before it restores them. -/
def leafAll : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27]

theorem leafFrame (F : Nat) :
    (BitVec.ofNat 64 (F + 128) + 18446744073709551488#64 : Word) = BitVec.ofNat 64 (F + 0) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551496#64 : Word) = BitVec.ofNat 64 (F + 8) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 (F + 16) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551512#64 : Word) = BitVec.ofNat 64 (F + 24) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551520#64 : Word) = BitVec.ofNat 64 (F + 32) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551528#64 : Word) = BitVec.ofNat 64 (F + 40) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551536#64 : Word) = BitVec.ofNat 64 (F + 48) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (F + 56) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551560#64 : Word) = BitVec.ofNat 64 (F + 72) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551584#64 : Word) = BitVec.ofNat 64 (F + 96) :=
  ⟨below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num)⟩

end ShrincsGolfCandidate.S2795.Machine.TreeT
