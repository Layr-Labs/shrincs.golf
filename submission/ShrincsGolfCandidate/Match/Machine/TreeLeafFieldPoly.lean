import ShrincsGolfCandidate.Match.Machine.TreeLeafField
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.FieldRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
theorem wadd (a b : Word) : (a + b).toNat = (a.toNat + b.toNat) % 18446744073709551616 := by rw [BitVec.toNat_add]
theorem wof (k : Nat) : (BitVec.ofNat 64 k).toNat = k % 18446744073709551616 := by rw [BitVec.toNat_ofNat]
macro "lane_ne" : tactic => `(tactic| (intro h; replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega))
macro "lane_acc" : tactic => `(tactic| (apply accessValid_of_nat <;> simp only [wadd, wof] <;> omega))
theorem read_reg (st : SymState) (s : MachineState) (pc : Word) (r : Reg) (off : Word) {v : E} (h : readMem {} ⟨some (.reg r), off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem (s.getReg r + off) = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)
theorem node_limbs {x : Nat} (hx : x < 2 ^ 129) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 x ∧ nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128 := by
  have e : (BitVec.ofNat 129 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo0, BitVec.extractLsb'_toNat, e]; simp
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo1, BitVec.extractLsb'_toNat, e, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  · rw [nodeHiBit, BitVec.getLsbD, e, Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]
    have : x / 2 ^ 128 < 2 := by omega
    split_ifs <;> omega
theorem nodeAt_limbs {s : MachineState} {a : Word} {x : Nat} (hx : x < 2 ^ 129) : NodeAt s a (BitVec.ofNat 129 x) ↔
    s.getMem a = BitVec.ofNat 64 x ∧ s.getMem (a + 8#64) = BitVec.ofNat 64 (x / 2 ^ 64) ∧ s.getMem (a + 16#64) = BitVec.ofNat 64 (x / 2 ^ 128) := by
  obtain ⟨h0, h1, h2⟩ := node_limbs hx
  rw [NodeAt, h0, h1, h2]
theorem nodeAt_field {s : MachineState} {a : Word} {x : Nat} (hx : x < TreeField.modulus) : NodeAt s a (BitVec.ofNat 129 x) ↔
    s.getMem a = BitVec.ofNat 64 x ∧ s.getMem (a + 8#64) = BitVec.ofNat 64 (x / 2 ^ 64) ∧ s.getMem (a + 16#64) = BitVec.ofNat 64 (x / 2 ^ 128) :=
  nodeAt_limbs (hx.trans (by decide))
/- Compatibility with the old Horner callers. -/
private def paA : List (BitVec 32) := CODE_poly_at.take 10
private def paB : List (BitVec 32) := (CODE_poly_at.drop 10).take 3
private def paC : List (BitVec 32) := (CODE_poly_at.drop 14).take 2
private def paD : List (BitVec 32) := (CODE_poly_at.drop 16).take 4
shrincs_block paSymA := symRun { noAlias := true } paA 0x1000#64 30
shrincs_block paSymB := symRun {} paB 0x1000#64 30
shrincs_block paSymC := symRun {} paC 0x1000#64 30
shrincs_block paSymD := symRun {} paD 0x1000#64 30
end ShrincsGolfCandidate.S2769.Machine.FieldRun
