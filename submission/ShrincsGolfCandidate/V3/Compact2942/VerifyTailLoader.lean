import ShrincsGolfCandidate.V3.Compact2942.VerifyImage
import ShrincsGolfCandidate.V3.Compact2942.Wire
import ShrincsGolfCandidate.V3.Compact2942.VerifyFirst

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 30000

abbrev loaded (m : Message) (pk : PublicKey) (s : Wire.Short) : MachineState :=
  initialState VerifyImage.submission .verify (m,pk,s)

def pre (m : Message) (pk : PublicKey) :=
  (initialMachine.writeBytesAsWords (BitVec.ofNat 64 48) (bytes m)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)

def loader {n : Nat} (m : Message) (pk : PublicKey) (s : Bytes n) : MachineState :=
  ((pre m pk).writeBytesAsWords (BitVec.ofNat 64 128) (bytes s)).setReg .x2 16777216

theorem short_eq (m : Message) (pk : PublicKey) (b : Wire.Short) : loaded m pk b = loader m pk b := by
  simp only [loaded, initialState,inputBuffers,List.foldl_cons,List.foldl_nil]
  change ((((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes m)).writeBytesAsWords _ (bytes pk)).writeBytesAsWords _ (bytes b)).setReg _ _=_
  rw [MachineState.writeBytesAsWords_nil]
  rfl
theorem long_eq (m : Message) (pk : PublicKey) (b : Wire.Long) : initialState Images.submission .verify (m,pk,b) = loader m pk b := by
  simp only [loaded, initialState,inputBuffers,List.foldl_cons,List.foldl_nil]
  change ((((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes m)).writeBytesAsWords _ (bytes pk)).writeBytesAsWords _ (bytes b)).setReg _ _=_
  rw [MachineState.writeBytesAsWords_nil]
  rfl

def tailWord (s : Wire.Short) (i : Nat) : Word := s.extractLsb' (23296+64*i) 64

theorem short_word (m : Message) (pk : PublicKey) (b : Wire.Short) (off : Nat)
    (ha : off%8=0) (hb : off<2942) :
    (loaded m pk b).getMem (BitVec.ofNat 64 (128+off))=b.extractLsb' (8*off) 64 := by
  rw [short_eq,loader,MachineState.getMem_setReg]
  exact written_value _ _ _ _ _ (by decide) ha hb

theorem tail0 (m : Message) (pk : PublicKey) (b : Wire.Short) :
    (loaded m pk b).getMem 0xbe0=tailWord b 0 := short_word m pk b 2912 (by decide) (by decide)
theorem tail1 (m : Message) (pk : PublicKey) (b : Wire.Short) :
    (loaded m pk b).getMem 0xbe8=tailWord b 1 := short_word m pk b 2920 (by decide) (by decide)
theorem tail2 (m : Message) (pk : PublicKey) (b : Wire.Short) :
    (loaded m pk b).getMem 0xbf0=tailWord b 2 := short_word m pk b 2928 (by decide) (by decide)
theorem tail3 (m : Message) (pk : PublicKey) (b : Wire.Short) :
    (loaded m pk b).getMem 0xbf8=tailWord b 3 := short_word m pk b 2936 (by decide) (by decide)

def core (s : MachineState) : MachineState := {s with mem := fun _=>0}

private theorem write_core (s : MachineState) (a : Word) (bs : List Byte) :
    core (s.writeBytesAsWords a bs)=core s := by
  cases bs with
  | nil => rw [MachineState.writeBytesAsWords_nil]
  | cons b bs => rw [MachineState.writeBytesAsWords.eq_2,write_core];rfl
termination_by bs.length
decreasing_by simp only [List.length_drop,List.length_cons];omega

theorem loader_core {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) :
    core (loader m pk b)=initialMachine.setReg .x2 16777216 := by
  change (core (((pre m pk).writeBytesAsWords (BitVec.ofNat 64 128) (bytes b)))).setReg .x2 16777216=_
  simp only [pre,write_core]
  rfl

theorem loader_regs {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) :
    (loader m pk b).regs=(initialMachine.setReg .x2 16777216).regs  := by
  have z := congrArg MachineState.regs (loader_core m pk b)
  exact z

theorem loader_mem {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) (a : Word)
    (hn : 128+8*n<2^64) :
    (loader m pk b).getMem a =
      if 128≤a.toNat ∧ (a.toNat-128)%8=0 ∧ a.toNat-128<n
      then b.extractLsb' (8*(a.toNat-128)) 64 else (pre m pk).getMem a := by
  rw [loader,MachineState.getMem_setReg]
  have hv := written_chunk (bytes b) (pre m pk) 128 a.toNat (by simpa only [bytes_length] using hn) a.isLt
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,bytes_length,bytes_chunk] using hv

def scratch (a : Word) : Prop := a∈([8192,8200,8208,8216,8224,8232,8240,8248,8736,8744,8752,8760] : List Word)

def isTail (a : Word) : Prop := a∈([3040,3048,3056,3064] : List Word)

theorem loader_zero {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) (a : Word)
    (hn : n≤2944) (ha : 8192≤a.toNat) : (loader m pk b).getMem a=0 := by
  rw [loader_mem _ _ _ _ (by omega),if_neg (by omega)]
  unfold pre
  have fr (bs : List Byte) (s : MachineState) (base : Nat)
      (hb : base+8*bs.length<2^64) (lo : base+bs.length≤a.toNat) :
      (s.writeBytesAsWords (BitVec.ofNat 64 base) bs).getMem a=s.getMem a := by
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using written_frame bs s base a.toNat hb a.isLt (Or.inr lo)
  rw [fr (bytes pk) _ 32 (by rw [bytes_length];decide) (by rw [bytes_length];omega),
      fr (bytes m) _ 48 (by rw [bytes_length];decide) (by rw [bytes_length];omega)]
  rfl

theorem restored_prefix {s : Wire.Short} {j : BitVec 3} {r : Wire.Long}
    (h : Wire.restore s j=some r) : s.extractLsb' 0 23296=r.extractLsb' 0 23296 := by
  rw [Wire.restore, Wire.restoreWith] at h
  split at h
  next =>
    injection h with eq
    change (Wire.compactView s).lowNodes=(Wire.longView r).lowNodes
    rw [←eq,Equiv.apply_symm_apply]
    rfl
  next => contradiction

theorem loader_off_tail (m : Message) (pk : PublicKey) {s : Wire.Short} {j : BitVec 3} {r : Wire.Long}
    (h : Wire.restore s j=some r) (a : Word) (ha : ¬isTail a) :
    (loaded m pk s).getMem a = (initialState Images.submission .verify (m,pk,r)).getMem a := by
  rw [short_eq,long_eq,loader_mem _ _ _ _ (by decide),loader_mem _ _ _ _ (by decide)]
  have ne (i : Nat) (hm : i∈([3040,3048,3056,3064]:List Nat)) : a.toNat≠i := by
    intro eq
    have val : a = BitVec.ofNat 64 i := by rw [←eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    apply ha;rw [val]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with e|e|e|e <;> rw [e] <;> unfold isTail <;> decide
  have n0:=ne 3040 (by decide);have n1:=ne 3048 (by decide);have n2:=ne 3056 (by decide);have n3:=ne 3064 (by decide)
  by_cases inside : 128≤a.toNat ∧ (a.toNat-128)%8=0 ∧ a.toNat-128<2944
  · have small : a.toNat-128 <2912 := by omega
    have fit : 8*(a.toNat-128)+64≤23296 := by omega
    rw [if_pos inside,if_pos ⟨inside.1,inside.2.1,by omega⟩]
    have t:=congrArg (fun u : Wire.Prefix=>u.extractLsb' (8*(a.toNat-128)) 64) (restored_prefix h)
    simpa only [extract_extract _ _ _ _ _ (by omega : 8*(a.toNat-128)+64≤23296),Nat.zero_add] using t
  · rw [if_neg inside,if_neg (by omega)]

end ShrincsGolfCandidate.V3.Compact2942.VerifyTail
