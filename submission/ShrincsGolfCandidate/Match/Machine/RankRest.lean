-- Modified 2026-12-16 by PiHiker. Restore the divisors, metadata and zero padding in memory.
import ShrincsGolfCandidate.Match.Machine.RankBooks
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 9000
set_option maxHeartbeats 2000000

def headCode : List (BitVec 32) := [0x00043283#32, 0x0054b023#32, 0x0004b423#32, 0x01048493#32, 0x2b048513#32]
def divsCode : List (BitVec 32) := [0x00846283#32, 0x0054b023#32, 0x0004b423#32, 0x00440413#32, 0x01048493#32, 0xfea496e3#32]
def toMetaCode : List (BitVec 32) := [0x00c40413#32, 0x24048513#32]
def copyCode : List (BitVec 32) := [0x00043283#32, 0x0054b023#32, 0x00840413#32, 0x00848493#32, 0xfea498e3#32]
def toGapCode : List (BitVec 32) := [0x08848513#32]
def clearCode : List (BitVec 32) := [0x0004b023#32, 0x00848493#32, 0xfea49ce3#32]
def toRoundCode : List (BitVec 32) := [0x07848513#32]
def toZerosCode : List (BitVec 32) := [0x25048513#32]

inductive Op where | spread | copy | clear
  deriving DecidableEq

def Op.inc : Op → Nat | .spread => 4 | .copy => 8 | .clear => 0
def Op.cost : Op → Nat | .spread => 6 | .copy => 5 | .clear => 3
def Op.pitch : Op → Nat | .spread => 16 | _ => 8
def Op.code : Op → List (BitVec 32) | .spread => divsCode | .copy => copyCode | .clear => clearCode
def Op.value (k : Op) (s : MachineState) (a : Nat) : Word :=
  match k with
  | .spread => (read s (a + 8)).zeroExtend 64
  | .copy => s.getMem (W a)
  | .clear => 0

structure Args (s : MachineState) (a d e : Nat) : Prop where
  src : s.getReg .x8 = W a
  dst : s.getReg .x9 = W d
  stop : s.getReg .x10 = W e

def Enough (k : Op) (a n : Nat) : Prop :=
  a % (if k = .spread then 4 else 8) = 0 ∧
  a + k.inc*n + (if k = .spread then 8 else 0) ≤ MEMORY_BYTES

def One (im : Image) (pc : Word) (k : Op) : Prop :=
  ∀ {s : MachineState} {a d e : Nat}, CodeAt im pc k.code → s.pc = pc →
    Args s a d e → Enough k a 1 → d%8 = 0 → d+k.pitch ≤ e → e ≤ MEMORY_BYTES →
    ∃ t, Steps im s k.cost k.cost t ∧
      t.pc = (if d+k.pitch=e then pc + W (4*k.cost) else pc) ∧
      Args t (a+k.inc) (d+k.pitch) e ∧
      (∀ j, 8*j<k.pitch → t.getMem (W (d+8*j)) = if j=0 then k.value s a else 0) ∧
      MemEqOutside [(d,d+k.pitch)] s t

variable {im : Image} {pc : Word}

private theorem stop_iff {d e : Nat} (h : d ≤ e) (h' : e ≤ MEMORY_BYTES) :
    W d = W e ↔ d = e := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  rw [← BitVec.toNat_inj,W,W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]

shrincs_block copyBlock := symRun {} copyCode 0x1000#64 6
shrincs_block clearBlock := symRun {} clearCode 0x1000#64 4
shrincs_block divsBlock := symRun {} (divsCode.drop 1) 0x1000#64 6

theorem one_copy : One im pc .copy := by
  intro s a d e hc hp r ha hd hb he
  change d+8 ≤ e at hb
  have nd : d+8 ≤ MEMORY_BYTES := le_trans hb he
  have aa : a%8=0 := ha.1
  have na : a+8 ≤ MEMORY_BYTES := ha.2
  have go := symRun_reloc copyBlock rfl hc s hp (by
    simp only [Result.obligs,copyBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.src,r.dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide)
  let p := copyBlock.res.pc.eval s + (pc-0x1000#64)
  let t := copyBlock.res.st.toState s p
  have dn : s.getReg .x9 + 8#64 = W (d+8) := by rw [r.dst,W,W,BitVec.ofNat_add]
  refine ⟨t,go,?_,⟨?_,dn,r.stop⟩,?_,?_⟩
  · change t.pc = if d+8=e then pc+20#64 else pc
    dsimp only [t,SymState.toState_pc,p]
    simp only [copyBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,dn,r.stop,stop_iff hb he]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4116#64 20#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · change s.getReg .x8 + 8#64 = W (a+8)
    rw [r.src,W,W,BitVec.ofNat_add]
  · intro j hj
    change 8*j<8 at hj
    obtain rfl : j=0 := by omega
    rw [show t = copyBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    simp only [copyBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,r.dst,r.src,BitVec.add_zero,if_true,
      Nat.mul_zero,Nat.add_zero,Op.value]
  · apply region s p .x9 r.dst (len:=8) nd
    intro kv hk
    simp only [copyBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩

theorem one_clear : One im pc .clear := by
  intro s a d e hc hp r ha hd hb he
  change d+8 ≤ e at hb
  have nd : d+8 ≤ MEMORY_BYTES := le_trans hb he
  have go := symRun_reloc clearBlock rfl hc s hp (by
    simp only [Result.obligs,clearBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide)
  let p := clearBlock.res.pc.eval s + (pc-0x1000#64)
  let t := clearBlock.res.st.toState s p
  have dn : s.getReg .x9 + 8#64 = W (d+8) := by rw [r.dst,W,W,BitVec.ofNat_add]
  refine ⟨t,go,?_,⟨?_,dn,r.stop⟩,?_,?_⟩
  · change t.pc = if d+8=e then pc+12#64 else pc
    dsimp only [t,SymState.toState_pc,p]
    simp only [clearBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,dn,r.stop,stop_iff hb he]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4108#64 12#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · exact r.src
  · intro j hj
    change 8*j<8 at hj
    obtain rfl : j=0 := by omega
    rw [show t = clearBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    simp only [clearBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,r.dst,r.src,BitVec.add_zero,if_true,
      Nat.mul_zero,Nat.add_zero,Op.value]
    rfl
  · apply region s p .x9 r.dst (len:=8) nd
    intro kv hk
    simp only [clearBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩


theorem one_spread : One im pc .spread := by
  intro s a d e hc hp r ha hd hb he
  change d+16 ≤ e at hb
  have nd : d+16 ≤ MEMORY_BYTES := hb.trans he
  have hm : MEMORY_BYTES = 2^24 := rfl
  have bound : a+4+8 ≤ MEMORY_BYTES := ha.2
  have aa : a%4=0 := ha.1
  have valid : accessValid (W (a+8)) 4 = true := by
    apply accessValid_of_nat <;> rw [W,bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have fg : fetch im s = some (.base (.LWU .x5 .x8 8#12)) :=
    (CodeAt.fetch_at hc 0 0x00846283#32 rfl s (by simpa using hp)).trans rfl
  let u := (s.setReg .x5 ((read s (a+8)).zeroExtend 64)).setPC (pc+4)
  have add : s.getReg .x8 + 8#64 = W (a+8) := by rw [r.src,W,W,BitVec.ofNat_add]
  have su : Steps im s 1 1 u := by
    refine Steps.step fg ?_ (Steps.refl _)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      show signExtend12 8#12 = 8#64 from rfl,add,valid,if_true,hp,u,read]
  have htail : CodeAt im (pc+4) (divsCode.drop 1) := CodeAt.sub hc 1 5 (by decide)
  have dst : u.getReg .x9 = W d := r.dst
  have stop : u.getReg .x10 = W e := r.stop
  have val : u.getReg .x5 = (read s (a+8)).zeroExtend 64 := by
    unfold u
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]
  have go := symRun_reloc divsBlock rfl htail u rfl (by
    simp only [Result.obligs,divsBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega)
  let p := divsBlock.res.pc.eval u + (pc+4-0x1000#64)
  let t := divsBlock.res.st.toState u p
  have dn : u.getReg .x9 + 16#64 = W (d+16) := by rw [dst,W,W,BitVec.ofNat_add]
  refine ⟨t,su.trans go,?_,⟨?_,dn,stop⟩,?_,?_⟩
  · change t.pc = if d+16=e then pc+24#64 else pc
    dsimp only [t,SymState.toState_pc,p]
    simp only [divsBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,dn,stop,stop_iff hb he]
    split_ifs
    · exact bv_reloc_off pc 4#64 4116#64 24#64 rfl
    · exact (bv_reloc_off pc 4#64 4092#64 0#64 rfl).trans (BitVec.add_zero pc)
  · change s.getReg .x8 + 4#64 = W (a+4)
    rw [r.src,W,W,BitVec.ofNat_add]
  · intro j hj
    change 8*j<16 at hj
    have ne : W d ≠ W d + 8#64 := by
      rw [W,bv_ofNat_add]
      intro z
      have hi := congrArg BitVec.toNat z
      rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)] at hi
      omega
    have hj' : j=0 ∨ j=1 := by omega
    rw [show t = divsBlock.res.st.toState u p from rfl,SymState.toState_getMem]
    rcases hj' with rfl | rfl <;>
      simp only [divsBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,dst,val,BitVec.add_zero,
        Nat.mul_zero,Nat.add_zero,Nat.mul_one,Op.value,show W (d+8) = W d + 8#64 by rw [W,W,BitVec.ofNat_add],
        ne,Ne.symm ne,if_true,if_false,Nat.one_ne_zero] <;> rfl
  · change MemEqOutside [(d,d+16)] u (divsBlock.res.st.toState u p)
    apply region u p .x9 dst (len:=16) nd
    intro kv hk
    simp only [divsBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail
