import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodePickBlocks
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeDivWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUnrank
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodePick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodePickBlocks VerifyDecodeDivWord
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def ptr (base sum digit : Nat) : Word := W (base+2*(sum-digit))
structure Table (s : MachineState) (base sum : Nat) (ways : Nat→Nat) : Prop where
  legal : ∀ v, v≤sum → accessValid (ptr base sum v) 2=true
  value : ∀ v, v≤sum → (s.getHalfword (ptr base sum v)).setWidth 64 = W (ways (sum-v))
  fits : ∀ v, v≤sum → ways (sum-v)<2^31

structure Cursor (s : MachineState) (base sum fuel digit rank : Nat) : Prop where
  x9 : s.getReg .x9=W rank
  x21 : s.getReg .x21=W digit
  x22 : s.getReg .x22=W fuel
  x23 : s.getReg .x23=ptr base sum digit

def Frame (s t : MachineState) : Prop :=
  (∀ r : Reg, r∉[.x9,.x21,.x22,.x23,.x24] → t.getReg r=s.getReg r) ∧ t.mem=s.mem

def tested (s : MachineState) := cmp.res.toState (loadState s)
def next (s : MachineState) := retry.res.toState (tested s)

theorem Frame.trans {s t u} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨fun r hr => (b.1 r hr).trans (a.1 r hr),b.2.trans a.2⟩

theorem table_mem {s t base sum ways} (tab : Table s base sum ways) (eq : t.mem=s.mem) :
    Table t base sum ways := by
  refine ⟨tab.legal,?_,tab.fits⟩
  intro v hv
  exact (congrArg (fun f : Word→Word => (extractHalfword (f (alignToDword (ptr base sum v)))
    (byteOffset (ptr base sum v)/2)).setWidth 64) eq).trans (tab.value v hv)

theorem tested_frame (s : MachineState) : Frame s (tested s) := by
  constructor
  · intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | rfl
  · rfl
theorem next_frame (s : MachineState) : Frame s (next s) := by
  constructor
  · intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | rfl
  · rfl
theorem done_frame (s : MachineState) : Frame s (done.res.toState s) :=
  ⟨fun r _ => by cases r <;> rfl,rfl⟩

theorem subword (a b : Nat) (ha : a<2^31) (hb : b≤a) :
    (((W a).truncate 32)-((W b).truncate 32)).signExtend 64=W (a-b) := by
  have trunc (v : Nat) : (W v).truncate 32=BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [trunc,trunc,BitVec.ofNat_sub_ofNat_of_le a b (by omega) hb]
  have hs : (BitVec.ofNat 32 (a-b)).msb=false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a-b<2^32)]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hs,BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32≤64) (by omega : a-b<2^32)]

theorem minus (x y z : Nat) (h : x=z+y) (bound : y≤2^64) : W x + W (2^64-y)=W z := by
  unfold W
  rw [BitVec.ofNat_add_ofNat,show x+(2^64-y)=z+2^64 by omega]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem matchItes (p q : Prop) [Decidable p] [Decidable q] (a b : Word) (c d : Word)
    (hp : p ↔ q) (ha : a=c) (hb : b=d) : (if p then a else b) = (if q then c else d) := by
  by_cases h:p
  · simpa only [if_pos h,if_pos (hp.mp h)] using ha
  · simpa only [if_neg h,if_neg (fun z=>h (hp.mpr z))] using hb

theorem retry_pc0 (s : MachineState) : (retry.res.toState s).pc=
    (if ((s.getReg .x22 + 0xffffffffffffffff#64) != 0#64) then 0x13dc#64 else 0x13f8#64) := by
  have ep : retry.res.pc = E.ite .ne (.bin .add (.reg .x22) (.c 0xffffffffffffffff#64)) (.c 0#64) (.c 0x13dc#64) (.c 0x13f8#64) := rfl
  simp only [Result.toState,SymState.toState_pc,ep,E.eval,BinOp.eval,CmpOp.eval]
  exact matchItes _ _ _ _ _ _ Iff.rfl rfl rfl
theorem retry_pc (s : MachineState) : (next s).pc=
    (if ((s.getReg .x22 + 0xffffffffffffffff#64) != 0#64) then 0x13dc#64 else 0x13f8#64) := by
  have eq : (tested s).getReg .x22=s.getReg .x22 := rfl
  exact (retry_pc0 (tested s)).trans (congrArg (fun a : Word => if (a+0xffffffffffffffff#64)!=0#64 then 0x13dc#64 else 0x13f8#64) eq)


theorem trial (s : MachineState) (base sum fuel digit rank : Nat) (ways : Nat→Nat)
    (pc : s.pc=0x13dc) (u : Cursor s base sum fuel digit rank) (tab : Table s base sum ways)
    (v : digit≤sum) (small : rank<2^31) :
    Steps Images.verifyImage s 2 2 (tested s) ∧ (tested s).pc=
      (if rank<ways (sum-digit) then 0x138c else 0x13e4) := by
  have a:=load_steps s pc (u.x23 ▸ tab.legal digit v)
  have pc1 : (loadState s).pc=0x13e0 := by change s.pc+4=_;rw [pc];rfl
  have b:=cmp_steps _ pc1
  refine ⟨a.trans b,?_⟩
  change (if (s.getReg .x9).ult ((s.getHalfword (s.getReg .x23)).setWidth 64) then _ else _)=_
  rw [u.x9,u.x23,tab.value digit v,BitVec.ult_eq_decide,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : rank<2^64),Nat.mod_eq_of_lt ((tab.fits digit v).trans (by decide : 2^31<2^64))]
  simp [E.eval]

theorem advance (base sum n digit rank : Nat) (s : MachineState) (ways : Nat→Nat)
    (u : Cursor s base sum (n+1) digit rank) (tab : Table s base sum ways)
    (room : digit+n+1≤sum) (hr : rank<2^31) (lo : ways (sum-digit)≤rank) :
    Cursor (next s) base sum n (digit+1) (rank-ways (sum-digit)) := by
  have dv : digit≤sum := by omega
  refine ⟨?_,?_,?_,?_⟩
  · change ((s.getReg .x9).truncate 32-(((s.getHalfword (s.getReg .x23)).setWidth 64).truncate 32)).signExtend 64=_
    rw [u.x9,u.x23,tab.value digit dv,subword rank _ hr lo]
  · change s.getReg .x21+1=_
    rw [u.x21];exact ofNat64_add digit 1
  · change s.getReg .x22+0xffffffffffffffff#64=_
    rw [u.x22];exact minus (n+1) 1 n rfl (by decide)
  · change s.getReg .x23+0xfffffffffffffffe#64=_
    rw [u.x23];exact minus (base+2*(sum-digit)) 2 (base+2*(sum-(digit+1))) (by omega) (by decide)



theorem testedX9 (s : MachineState) : (tested s).getReg .x9=s.getReg .x9 := rfl
theorem testedX21 (s : MachineState) : (tested s).getReg .x21=s.getReg .x21 := rfl
theorem doneX9 (s : MachineState) : (done.res.toState s).getReg .x9=s.getReg .x9 := rfl
theorem doneX21 (s : MachineState) : (done.res.toState s).getReg .x21=s.getReg .x21 := rfl
theorem donePC (s : MachineState) : (done.res.toState s).pc=0x138c := rfl
theorem next_steps {s : MachineState} (tr : Steps Images.verifyImage s 2 2 (tested s)) (pc : (tested s).pc=0x13e4) :
  Steps Images.verifyImage s 7 7 (next s) := tr.trans (retry_steps _ pc)
theorem next_zero (s : MachineState) (e : s.getReg .x22=W 1) : (next s).pc=0x13f8 := by rw [retry_pc,e];rfl
theorem next_pos (s : MachineState) (n : Nat) (small : n+1<2^64) (e : s.getReg .x22=W (n+1+1)) :
    (next s).pc=0x13dc := by
  rw [retry_pc,e,show W (n+1+1)+0xffffffffffffffff#64=W (n+1) from minus _ 1 _ rfl (by decide)]
  have ne : W (n+1) ≠ 0#64 := by
    intro ep; have h := congrArg BitVec.toNat ep
    change (n+1)%2^64=0 at h
    rw [Nat.mod_eq_of_lt small] at h;omega
  simp [ne]
end ShrincsGolfCandidate.Sparse2928.VerifyDecodePick
