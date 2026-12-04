import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.WidthNativeFlags

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthForestMask
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook Images

def code : List (BitVec 32) := [0x000a0513#32,0x01300e13#32,0x008e1e13#32,0x00000613#32,0x000e4583#32,0x0015f593#32,0x00059593#32,0x00b66633#32,0x001e4583#32,0x0015f593#32,0x0015c593#32,0x00159593#32,0x00b66633#32,0x002e4583#32,0x0015f593#32,0x00259593#32,0x00b66633#32,0x003e4583#32,0x0015f593#32,0x0015c593#32,0x00359593#32,0x00b66633#32,0x004e4583#32,0x0015f593#32,0x00459593#32,0x00b66633#32,0x005e4583#32,0x0015f593#32,0x00559593#32,0x00b66633#32,0x006e4583#32,0x0015f593#32,0x00659593#32,0x00b66633#32,0x00700e93#32]
shrincs_block block := symRun {} code 0x1000#64 35

def source (w : Word) (j : Nat) : Word := (extractByte w j).zeroExtend 64 &&& 1#64
def mask (w : Word) : Word := (((((((source w 0) ||| ((source w 1 ^^^ 1#64) <<< 1)) ||| (source w 2 <<< 2)) ||| ((source w 3 ^^^ 1#64) <<< 3)) ||| (source w 4 <<< 4)) ||| (source w 5 <<< 5)) ||| (source w 6 <<< 6))

theorem extract (img : Image) (base : Word) (loaded : CodeAt img base code) (s : MachineState) (pc : s.pc=base) :
    ∃ t, Steps img s 35 35 t ∧ t.pc=base+140#64 ∧ t.getReg .x10=s.getReg .x20 ∧
      t.getReg .x12=mask (s.getMem 0x1300#64) ∧ t.getReg .x29=7#64 ∧
      RegsPreserved [.x10,.x11,.x12,.x28,.x29] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_reloc block (by decide) loaded s pc trivial,?_,?_,?_,rfl,?_,?_⟩
  · exact bv_reloc_pc0 base 140#64
  · rfl
  · simp only [SymState.toState_getReg,block.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord,mask,source];simp
  · exact SymState.regsPreserved (by decide : regFilePreserved [.x10,.x11,.x12,.x28,.x29] block.res.st.regs=true) s _
  · exact SymState.memEq_of_nil rfl s _

private theorem mask_bit (w : Word) (j : Fin 7) :
    (mask w).getLsbD j.val = (if j.val=1 ∨ j.val=3 then !((extractByte w j.val).getLsbD 0) else (extractByte w j.val).getLsbD 0) := by
  fin_cases j <;> simp [mask,source]

private theorem byte_bit (b : BitVec 8) : b.getLsbD 0 = decide (b.toNat%2=1) := by
  change b.toNat.testBit 0 = _
  exact Nat.testBit_zero _

theorem width_bit {r : Fin BGS_N} (s : MachineState)
    (dig : ∀ j : Fin 7, (s.getByte (ADDR_DIGITS+BitVec.ofNat 64 j.val)).toNat=((bgsUnrank r) j).val)
    (j : Fin 7) : (mask (s.getMem 0x1300#64)).getLsbD j.val =
      decide (WidthEdges.savedShort j.val ((bgsUnrank r) j).val) := by
  have hb : extractByte (s.getMem 0x1300#64) j.val=s.getByte (ADDR_DIGITS+BitVec.ofNat 64 j.val) := by fin_cases j <;> rfl
  rw [← WidthNativeFlags.forest_bit j.isLt ((bgsUnrank_valid r).1 j),mask_bit,hb,byte_bit,dig]
  unfold WidthNativeFlags.forestBit
  rcases Nat.mod_two_eq_zero_or_one ((bgsUnrank r) j).val with e|e <;> by_cases q : j.val=1 ∨ j.val=3 <;> simp [q,e]

end ShrincsGolfCandidate.Bgs4.Machine.WidthForestMask
#print axioms ShrincsGolfCandidate.Bgs4.Machine.WidthForestMask.width_bit
