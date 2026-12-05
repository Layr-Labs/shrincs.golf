import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerLayout
import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheMem
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSub

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCachedLayerData
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option Elab.async false

def block (i n : Nat) : List (BitVec 32) := (code.drop i).take n
shrincs_block copyPrepSym := symRun {} (block 153 12) 0x1000#64 16

theorem copyPrepIndep : allPcIndep (block 153 12) = true := rfl
theorem copyPrepPres : regFilePreserved [.x5,.x6,.x10,.x14,.x15,.x16] copyPrepSym.res.st.regs = true := rfl

def copyState (s : MachineState) : MachineState :=
  copyPrepSym.res.st.toState s (copyPrepSym.res.pc.eval s + (PC 153 - 0x1000#64))

theorem xor_one_sibling (n : Nat) : n ^^^ 1 = sibling n := by
  unfold sibling
  split_ifs with h
  · rw [show n = 2*(n/2) by omega, two_mul_xor_one]
  · rw [show n = 2*(n/2)+1 by omega, two_mul_add_one_xor_one]; omega

theorem sibling_word (leaf level : Nat) (hf : leaf < 512) (hl : level < 9) :
    (BitVec.ofNat 64 leaf >>> ((BitVec.ofNat 64 level).toNat % 64)) ^^^ 1#64 =
      BitVec.ofNat 64 (sibling (leaf / 2^level)) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    bv_ofNat_shr (by omega),bv_ofNat_xor_one,xor_one_sibling]

theorem level_word (level : Nat) (hl : level < 9) :
    512#64 >>> ((BitVec.ofNat 64 level).toNat % 64) = BitVec.ofNat 64 (2^(9-level)) := by
  interval_cases level <;> decide

theorem sibling_addr (leaf level off : Nat) (hf : leaf < 512) (hl : level < 9) :
    (((BitVec.ofNat 64 leaf >>> ((BitVec.ofNat 64 level).toNat % 64)) ^^^ 1#64) +
      (512#64 >>> ((BitVec.ofNat 64 level).toNat % 64))) <<< (4 : Nat) +
      BitVec.ofNat 64 (2097152+off) =
        CarryCache.addr (CarryCache.index (level,sibling (leaf/2^level))) off := by
  rw [sibling_word leaf level hf hl,level_word level hl,bv_ofNat_add,bv_ofNat_shl,bv_ofNat_add]
  unfold CarryCache.addr CarryCache.index heapIndex
  congr 1
  norm_num only [Nat.reducePow]
  omega

theorem sibling_key (leaf level : Nat) (hf : leaf < 512) (hl : level < 9) :
    CarryCache.ValidKey (level,sibling (leaf/2^level)) :=
  ⟨by omega, sibling_div_pow_lt hf hl⟩

theorem sibling_valid (leaf level off : Nat) (hf : leaf < 512) (hl : level < 9)
    (ho : off = 0 ∨ off = 8) :
    accessValid (CarryCache.addr (CarryCache.index (level,sibling (leaf/2^level))) off) 8 = true := by
  have hi := (CarryCache.index_bound _ (sibling_key leaf level hf hl)).2
  have ha := CarryCache.addr_nat hi (show off < 16 by rcases ho with rfl | rfl <;> decide)
  apply accessValid_of_nat
  · rw [ha]; unfold MEMORY_BYTES; rcases ho with rfl | rfl <;> omega
  · rw [ha]; rcases ho with rfl | rfl <;> omega

theorem copy_read {image : Image} (lay : Layout image) (leaf level ab : Nat)
    (hf : leaf < 512) (hl : level < 9) (cache : Table)
    (s : MachineState) (hpc : s.pc = PC 153)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 level)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ab) (hc : CarryCache.CacheAt s cache) :
    Steps image s 12 12 (copyState s) ∧ (copyState s).pc = PC 165 ∧
      (copyState s).getReg .x10 = BitVec.ofNat 64 (ab+level) ∧
      (copyState s).getReg .x14 = nodeLo0 (cache (level,sibling (leaf/2^level))) ∧
      (copyState s).getReg .x15 = nodeLo1 (cache (level,sibling (leaf/2^level))) ∧
      (copyState s).getReg .x16 = BitVec.ofNat 64 (nodeHiBit (cache (level,sibling (leaf/2^level)))) ∧
      RegsPreserved [.x5,.x6,.x10,.x14,.x15,.x16] s (copyState s) ∧
      (∀ a, (copyState s).getMem a = s.getMem a) := by
  have h4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have ha0 := sibling_addr leaf level 0 hf hl
  have ha8 := sibling_addr leaf level 8 hf hl
  have hobl : copyPrepSym.res.obligs s := by
    simp only [Result.obligs,copyPrepSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h20,h23,h4,ha0,ha8]
    exact ⟨sibling_valid leaf level 8 hf hl (Or.inr rfl),sibling_valid leaf level 0 hf hl (Or.inl rfl)⟩
  have hs := symRun_reloc copyPrepSym copyPrepIndep (lay.slice 153 12 (by decide)) s hpc hobl
  have hn := hc _ (sibling_key leaf level hf hl)
  refine ⟨hs,?_,?_,?_,?_,?_,SymState.regsPreserved copyPrepPres s _,
    SymState.memEq_of_nil (show copyPrepSym.res.st.mem = [] from rfl) s _⟩
  · change 0x1030#64 + (PC 153-0x1000#64) = PC 165; decide
  · simp only [copyState,SymState.toState_getReg,copyPrepSym.res,RegFile.get,E.eval,BinOp.eval,h8,h23,bv_ofNat_add]
  · simpa only [copyState,SymState.toState_getReg,copyPrepSym.res,RegFile.get,E.eval,BinOp.eval,h20,h23,h4,ha0] using hn.2.1
  · simpa only [copyState,SymState.toState_getReg,copyPrepSym.res,RegFile.get,E.eval,BinOp.eval,h20,h23,h4,ha8] using hn.2.2.1
  · simp only [copyState,SymState.toState_getReg,copyPrepSym.res,RegFile.get,E.eval,nodeHiBit,hn.1,Bool.false_eq_true,if_false]

end ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
