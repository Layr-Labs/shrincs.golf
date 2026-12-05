import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheParentWords

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option Elab.async false
set_option linter.unusedSimpArgs false

theorem child_index (level i : Nat) (hl : level < 9) :
    index (level, i) = 2 * 2 ^ (8 - level) + i := by
  unfold index heapIndex
  dsimp only
  rw [show 9 - level = (8 - level) + 1 by omega, pow_succ, Nat.mul_comm]

theorem childAddr_left (level i off : Nat) (hl : level < 9) :
    childAddr (2 ^ (8 - level)) i off = addr (index (level, 2*i)) off := by
  rw [child_index level (2*i) hl]
  unfold childAddr addr
  congr 1
  omega

theorem childAddr_right (level i off : Nat) (hl : level < 9) :
    childAddr (2 ^ (8 - level)) i (16 + off) = addr (index (level, 2*i+1)) off := by
  rw [child_index level (2*i+1) hl]
  unfold childAddr addr
  congr 1
  omega

theorem child_addr_expanded (n i off : Nat) :
    (BitVec.ofNat 64 n <<< 5) + (BitVec.ofNat 64 i <<< 5) + BitVec.ofNat 64 (2097152+off) = childAddr n i off := by
  rw [← BitVec.shiftLeft_add_distrib]
  exact child_addr n i off

theorem parent_query (level i : Nat) (hl : level < 9) (hi : i < 2 ^ (8 - level))
    (cache : Table) (s : MachineState)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 i)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (2 ^ (8 - level)))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 level) (hc : CacheAt s cache) :
    hashInput (parentState s) = wireH 3 0 i level (cache (level, 2*i)) (cache (level, 2*i+1)) := by
  have hpow : 2 ^ (9-level) = 2 * 2 ^ (8-level) := by
    rw [show 9-level = (8-level)+1 by omega, pow_succ, Nat.mul_comm]
  have hlk : ValidKey (level,2*i) := ⟨by omega, by dsimp only; rw [hpow]; omega⟩
  have hrk : ValidKey (level,2*i+1) := ⟨by omega, by dsimp only; rw [hpow]; omega⟩
  obtain ⟨hhl, hl0, hl8, _⟩ := hc _ hlk
  obtain ⟨hhr, hr0, hr8, _⟩ := hc _ hrk
  have hi' : i < 4096 := by
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show 8-level ≤ 8 by omega)
    norm_num at hp
    omega
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have h28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have h10 : (parentState s).getReg .x10 = ADDR_HBUF := rfl
  have h11 : (parentState s).getReg .x11 = BitVec.ofNat 64 (64*1) := rfl
  have hread0 : s.getMem (childAddr (2 ^ (8-level)) i 0) = nodeLo0 (cache (level,2*i)) := by
    rw [childAddr_left level i 0 hl]; exact hl0
  have hread8 : s.getMem (childAddr (2 ^ (8-level)) i 8) = nodeLo1 (cache (level,2*i)) := by
    rw [childAddr_left level i 8 hl]; exact hl8
  have hread16 : s.getMem (childAddr (2 ^ (8-level)) i 16) = nodeLo0 (cache (level,2*i+1)) := by
    rw [show 16 = 16+0 by rfl, childAddr_right level i 0 hl]; exact hr0
  have hread24 : s.getMem (childAddr (2 ^ (8-level)) i 24) = nodeLo1 (cache (level,2*i+1)) := by
    rw [show 24 = 16+8 by rfl, childAddr_right level i 8 hl]; exact hr8
  have ha0 := child_addr_expanded (2 ^ (8-level)) i 0
  have ha8 := child_addr_expanded (2 ^ (8-level)) i 8
  have ha16 := child_addr_expanded (2 ^ (8-level)) i 16
  have ha24 := child_addr_expanded (2 ^ (8-level)) i 24
  rw [hashInput_eq_mkQuery (parentState s) ADDR_HBUF 1 le_rfl h10 h11 (by decide) (by decide)]
  unfold wireH wireCircuit
  apply mkQuery_congr
  intro j hj
  have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (parentState s).getMem 0x1000#64 =
      packHdr0 TAG_CIRCUIT KIND_H_HT 3 i level 0 (hiMaskOf [cache (level,2*i),cache (level,2*i+1)])
    rw [parent_word0,h22,h19]
    have hh := packHdr0_H_ht 3 i level (cache (level,2*i)) (cache (level,2*i+1)) (by decide) hi' (by omega)
    simpa only [nodeHiBit,hhl,hhr,Bool.false_eq_true,↓reduceIte,show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.zero_shiftLeft,BitVec.or_zero,
      show (512#64 ||| (3#64 <<< (12 : Nat))) = 12800#64 by decide] using hh
  · exact parent_word1 s
  · change (parentState s).getMem 0x1010#64 = nodeLo0 (cache (level,2*i))
    rw [parent_word2,h22,h23,child_addr (2^(8-level)) i 0]
    exact hread0
  · change (parentState s).getMem 0x1018#64 = nodeLo1 (cache (level,2*i))
    rw [parent_word3,h22,h23,child_addr (2^(8-level)) i 8]
    exact hread8
  · change (parentState s).getMem 0x1020#64 = nodeLo0 (cache (level,2*i+1))
    rw [parent_word4,h22,h23,child_addr (2^(8-level)) i 16]
    exact hread16
  · change (parentState s).getMem 0x1028#64 = nodeLo1 (cache (level,2*i+1))
    rw [parent_word5,h22,h23,child_addr (2^(8-level)) i 24]
    exact hread24
  · exact parent_word6 s
  · exact parent_word7 s

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
