import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.WidthProjected
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Wire Scheme Rv Base Images VerTree
def Subtree : Prop := ∀
    (layer tree height leaf sigNodeIdx : Nat)
    (vf : Nat → Nat) (chains auth : List Node)
    (hl : layer < 16) (hh1 : 1 ≤ height) (hh2 : height < 32) (hlf : leaf < 4096)
    (hchainsLen : chains.length = htL layer)
    (hauthLen : auth.length = height)
    (hsigBound : sigNodeIdx + htL layer + height ≤ TOTAL_NODES)
    (hvf : ∀ ci < htL layer, vf ci ≤ htW layer - 1)
    (hl_valid : layer<D_LAYERS) (tree_valid : tree<2^htTreeBits layer)
    (leaf_valid : leaf<2^htHeight layer) (height_eq : height=htHeight layer)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ht_ver_tree)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigNodeIdx)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW layer - 1))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hdigits : ∀ ci < htL layer, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hchainsMem : ∀ i (hi : i < chains.length), SigNodeAt s (sigNodeIdx + i) chains[i])
    (hauthMem : ∀ i (hi : i < auth.length), SigNodeAt s (sigNodeIdx + chains.length + i) auth[i]),
    let L := htL layer
    let sumV := ∑ i ∈ Finset.range L, vf i
    SimRun WidthImages.verifyImage s (WidthProjected.run (verifyTreeM layer tree leaf height vf chains auth))
      (htVerTreeMaxSteps L height sumV + 62*(sumV+1+height))
      (fun t root cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 root ∧
        t.getReg .x15 = nodeLo1 root ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit root) ∧
        t.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + L + height) ∧
        RegsPreserved htVerTreeClob s t ∧
        MemEqOutside (htVerTreeMem (s.getReg .x2)) s t ∧
        cost.steps ≤ htVerTreeMaxSteps L height sumV + 62*(sumV+1+height) ∧
        cost.cycles ≤ htVerTreeMaxCycles L height sumV + 62*(sumV+1+height) ∧
        cost.blocks = sumV + 6 + height ∧
        cost.calls = sumV + 1 + height)
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTree
