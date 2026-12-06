import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.F5_2871.Machine.Rv
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def saveWords : List (BitVec 32) := [0xf0010113#32,0x0e113c23#32,0x0e813823#32,0x0e913423#32,0x0f213023#32,0x0d313c23#32,0x0d413823#32,0x0d513423#32,0x0d613023#32,0x0b713c23#32,0x0b813823#32,0x0b913423#32,0x0ba13023#32,0x09b13c23#32]
theorem saveCode : CodeAt verifyImage 0x1f30#64 saveWords := Verify.Code.codeAt 972 saveWords (by decide) (by decide +kernel)
shrincs_block saveSym := symRun {} saveWords 0x1f30#64 14
abbrev saveState (s : MachineState) := saveSym.res.toState s
theorem save_steps (s : MachineState) (p : s.pc=0x1f30#64) (h : saveSym.res.obligs s) :
    Steps verifyImage s 14 14 (saveState s) := symRun_sound saveSym saveCode s p h

def restoreWords : List (BitVec 32) := [0x0f813083#32,0x0f013403#32,0x0e813483#32,0x0e013903#32,0x0d813983#32,0x0d013a03#32,0x0c813a83#32,0x0c013b03#32,0x0b813b83#32,0x0b013c03#32,0x0a813c83#32,0x0a013d03#32,0x09813d83#32,0x10010113#32,0x00008067#32]
theorem restoreCode : CodeAt verifyImage 0x2290#64 restoreWords := Verify.Code.codeAt 1188 restoreWords (by decide) (by decide +kernel)
shrincs_block restoreSym := symRun {} restoreWords 0x2290#64 15
abbrev restoreState (s : MachineState) := restoreSym.res.toState s
theorem restore_steps (s : MachineState) (p : s.pc=0x2290#64) (h : restoreSym.res.obligs s) :
    Steps verifyImage s 15 15 (restoreState s) := symRun_sound restoreSym restoreCode s p h

theorem restored (s : MachineState) :
    (restoreState s).getReg .x10=s.getReg .x10 ∧ (restoreState s).getReg .x2=s.getReg .x2+256 ∧
    (restoreState s).pc=(s.getMem (s.getReg .x2+248) &&& 0xfffffffffffffffe#64) ∧
    (∀ a,(restoreState s).getMem a=s.getMem a) := ⟨rfl,rfl,rfl,fun _=>rfl⟩

def savedReg : Nat → Reg
  | 0 => .x1 | 1 => .x8 | 2 => .x9 | 3 => .x18 | 4 => .x19 | 5 => .x20 | 6 => .x21
  | 7 => .x22 | 8 => .x23 | 9 => .x24 | 10 => .x25 | 11 => .x26 | _ => .x27

theorem restore_slot (s : MachineState) (i : Fin 13) :
    (restoreState s).getReg (savedReg i.val)=s.getMem (s.getReg .x2+BitVec.ofNat 64 (248-8*i.val)) := by
  fin_cases i <;> rfl

theorem save_slot (s : MachineState) (i : Fin 13) :
    (saveState s).getMem (s.getReg .x2-BitVec.ofNat 64 (8+8*i.val))=s.getReg (savedReg i.val) := by
  let q : Addr := ⟨some (.reg .x2),0#64-BitVec.ofNat 64 (8+8*i.val)⟩
  have H (j : Fin 13) :
      readMem {} ⟨some (.reg .x2),0#64-BitVec.ofNat 64 (8+8*j.val)⟩ saveSym.res.st.mem =
        some (.reg (savedReg j.val),[]) := by fin_cases j <;> rfl
  have val:= Result.toState_getMem_of_read saveSym.res s (H i) (by trivial)
  change (saveState s).getMem (s.getReg .x2+(0#64-BitVec.ofNat 64 (8+8*i.val)))=s.getReg (savedReg i.val) at val
  convert val using 2 <;> bv_omega

#print axioms restore_slot
end ShrincsGolfCandidate.Caps2833.WireDecodeFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

private def saveOb (i : Fin 13) : Oblig := .valid ⟨some (.reg .x2),0#64-.ofNat 64 (104-8*i.val)⟩ 8
private def restoreOb (i : Fin 13) : Oblig := .valid ⟨some (.reg .x2),.ofNat 64 (152+8*i.val)⟩ 8

private theorem saveObs : saveSym.res.st.obl=List.ofFn saveOb := rfl
private theorem restoreObs : restoreSym.res.st.obl=List.ofFn restoreOb := rfl

private theorem valid_double {n : Nat} (al : n%8=0) (room : n+8<2^24) :
    accessValid (.ofNat 64 n) 8=true := by
  simp [accessValid,rangeValid,BitVec.toNat_ofNat,MEMORY_BYTES];omega

theorem save_access (s : MachineState) (stk : stackOK s) : saveSym.res.obligs s := by
  obtain ⟨aligned,lo,hi,_⟩:=stk
  rw [Result.obligs,saveObs,Oblig.all_iff]
  intro o h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  have room:=i.isLt
  have addr : s.getReg .x2+(0#64-.ofNat 64 (104-8*i.val))=BitVec.ofNat 64 ((s.getReg .x2).toNat-(104-8*i.val)) := by bv_omega
  change accessValid (s.getReg .x2+(0#64-.ofNat 64 (104-8*i.val))) 8=true
  rw [addr];exact valid_double (by omega) (by omega)

theorem restore_access (s u : MachineState) (stk : stackOK s) (sp : u.getReg .x2=s.getReg .x2-256) : restoreSym.res.obligs u := by
  obtain ⟨aligned,lo,hi,_⟩:=stk
  rw [Result.obligs,restoreObs,Oblig.all_iff]
  intro o h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  have room:=i.isLt
  have addr : (s.getReg .x2-256)+BitVec.ofNat 64 (152+8*i.val)=BitVec.ofNat 64 ((s.getReg .x2).toNat-104+8*i.val) := by bv_omega
  change accessValid (u.getReg .x2+BitVec.ofNat 64 (152+8*i.val)) 8=true
  rw [sp,addr];exact valid_double (by omega) (by omega)
#print axioms save_access
#print axioms restore_access
end ShrincsGolfCandidate.Caps2833.WireDecodeFrame
end

section
namespace F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
open RiscvZkvm.Rv64

def lowWidth (r : Bool) (i : Nat) := 112+shift r i

theorem slot_aligned (r : Bool) (i : Fin 172) : slot r i.val%8=0 := by
  by_cases a : i.val<50 <;> by_cases b : i.val<136 <;> by_cases c : i.val<138+routeN r <;> simp [slot,a,b,c] <;> omega

theorem slot_regions (r : Bool) (i : Fin 172) :
    (0x190000 ≤ slot r i.val ∧ slot r i.val+24≤0x190000+53*24) ∨
    (0x11000 ≤ slot r i.val ∧ slot r i.val+24≤0x11000+86*24) ∨
    (0x11000+3072 ≤ slot r i.val ∧ slot r i.val+24≤0x11000+3888) := by
  have H := i.isLt
  have R : routeN r ≤ 1 := by cases r <;> decide
  by_cases a : i.val<50 <;> by_cases b : i.val<136 <;> by_cases c : i.val<138+routeN r <;> simp [slot,a,b,c] <;> omega

theorem slot_unique (r : Bool) (i j : Fin 172) (eq : slot r i.val=slot r j.val) : i=j := by
  apply Fin.ext
  have I := i.isLt;have J := j.isLt
  have R : routeN r≤1 := by cases r <;> decide
  unfold slot at eq
  repeat' split at eq <;> try omega

theorem split_native (r : Bool) (i : Fin 172) (v : Nat) :
    let k := shift r i.val
    let x := v%2^64
    let y := v/2^64%2^48 + (v/nodeBase%2^k)*2^48
    let q := (v/nodeBase)/2^k
    x+2^64*(y%2^48)+nodeBase*(y/2^48+2^k*q)=v := by
  dsimp only
  have d : 0<2^48 := by decide
  have bound : v/2^64%2^48<2^48 := Nat.mod_lt _ d
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bound,Nat.add_mul_div_right _ _ d,Nat.div_eq_of_lt bound,Nat.zero_add,
    Nat.mod_add_div]
  have low := Nat.mod_add_div v (2^64)
  have mid := Nat.mod_add_div (v/2^64) (2^48)
  rw [Nat.div_div_eq_div_mul] at mid
  change _+2^64*(_)+2^112*(_)=v
  change v/2^64%2^48+2^48*(v/2^112)=v/2^64 at mid
  change v%2^64+2^64*(v/2^64%2^48)+2^112*(v/2^112)=v
  omega

theorem native_room (r : Bool) (m : Material) (v : Valid r m) (i : Fin 172) :
    let k := shift r i.val
    let n := m.nodes i
    n/2^64%2^48+(n/nodeBase%2^k)*2^48<2^64 ∧ n/nodeBase/2^k<2^64 := by
  dsimp only
  have n := v.1 i
  have I := i.isLt
  have k : shift r i.val≤14 := by
    by_cases a : i.val<50 <;> by_cases b : i.val<136 <;> by_cases c : i.val<138+routeN r <;> simp [shift,a,b,c]
  have B : 2^(shift r i.val)≤2^14 := Nat.pow_le_pow_right (by decide) k
  have H := Nat.mod_lt (m.nodes i/nodeBase) (Nat.two_pow_pos (shift r i.val))
  have L := Nat.mod_lt (m.nodes i/2^64) (Nat.two_pow_pos 48)
  have D := Nat.div_le_self (m.nodes i/nodeBase) (2^(shift r i.val))
  have E : m.nodes i/nodeBase < 36079*2 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<nodeBase)).2
    unfold nodeFactor radix at n
    split at n <;> dsimp [nodeBase] at * <;> omega
  omega
end F5Caps2833.Wire.RV
end

section
namespace F5Caps2833.Wire.RV
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem shift_values (r : Bool) (i : Nat) : shift r i=0 ∨ shift r i=1 ∨ shift r i=13 ∨ shift r i=14 := by
  by_cases a : i<50 <;> by_cases b : i<136 <;> by_cases c : i<138+routeN r <;> simp [shift,a,b,c]

def nativeMask (n : Word) (k : Word) : Word :=
  let all := (wordResult .sll (0xffffffff#32) (k.truncate 32)).signExtend 64
  let signed := (extractWord32 n 0).signExtend 64
  (((signed &&& (all ^^^ 0xffffffffffffffff#64)) <<< 48))

def nativeHigh (n : Word) (k : Word) : Word :=
  let signed := (extractWord32 n 0).signExtend 64
  let v := (wordResult .srl (signed.truncate 32) (k.truncate 32)).signExtend 64
  (v <<< 32) >>> 32

theorem mask_lane (n : BitVec 17) (k : Nat) (ks : k=0 ∨ k=1 ∨ k=13 ∨ k=14) :
    nativeMask (n.zeroExtend 64) (.ofNat 64 k)=((n.zeroExtend 64 &&& (.ofNat 64 (2^k-1))) <<< 48) := by
  rcases ks with rfl|rfl|rfl|rfl <;> unfold nativeMask wordResult extractWord32 <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> interval_cases i <;>
    simp [BitVec.getElem_signExtend,BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb']

theorem high_lane (n : BitVec 17) (k : Nat) (ks : k=0 ∨ k=1 ∨ k=13 ∨ k=14) :
    nativeHigh (n.zeroExtend 64) (.ofNat 64 k)=n.zeroExtend 64 >>> k := by
  rcases ks with rfl|rfl|rfl|rfl <;> unfold nativeHigh wordResult extractWord32 <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> interval_cases i <;>
    simp [BitVec.getElem_signExtend,BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb']

theorem packed_numeric (x : BitVec 48) (n : BitVec 17) (k : Nat) (ks : k=0 ∨ k=1 ∨ k=13 ∨ k=14) :
    (x.zeroExtend 64 ||| nativeMask (n.zeroExtend 64) (.ofNat 64 k)).toNat=
      x.toNat+(n.toNat%2^k)*2^48 := by
  rw [mask_lane n k ks]
  have H (q : Nat) (hq : q<2^14) : (x.zeroExtend 64 ||| (BitVec.ofNat 64 q <<< 48)).toNat=x.toNat+q*2^48 := by
    have eq : x.zeroExtend 64=BitVec.ofNat 64 x.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
    rw [eq,bv_or_shift_eq_add x.isLt (by decide) (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have a:=x.isLt;omega)]
  have cap : n.toNat%2^k<2^14 := by
    have h:=Nat.mod_lt n.toNat (Nat.two_pow_pos k)
    rcases ks with rfl|rfl|rfl|rfl <;> omega
  have mask : n.zeroExtend 64 &&& BitVec.ofNat 64 (2^k-1)=BitVec.ofNat 64 (n.toNat%2^k) := by
    have maskCap : 2^k-1<2^64 := by rcases ks with rfl|rfl|rfl|rfl <;> decide
    have nCap : n.toNat<2^64 := lt_trans n.isLt (by decide)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt nCap,Nat.mod_eq_of_lt maskCap,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (cap.trans (by decide : 2^14<2^64))]
  rw [mask];exact H _ cap
#print axioms packed_numeric
end F5Caps2833.Wire.RV
end

section
namespace F5Caps2833.Wire.RV
open RiscvZkvm.Rv64 ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 350000

def fieldAt (s : MachineState) (i : Fin 172) (v : Nat) : Prop :=
  let a := 0x1c0000+24*i.val
  atWord s a v ∧ atWord s (a+8) (v/2^64%2^48) ∧ atWord s (a+16) (v/nodeBase)

def nodePrefix (s : MachineState) (r : Bool) (m : Material) (k : Nat) : Prop :=
  ∀ i : Fin 172,i.val<k → nodeAt s r i.val (m.nodes i)

theorem slot_hi (r : Bool) (i : Fin 172) : slot r i.val+24<2^64 := by
  rcases slot_regions r i with h|h|h <;> omega

theorem slot_separate (r : Bool) (i j : Fin 172) (neq : i≠j) :
    slot r i.val+24≤slot r j.val ∨ slot r j.val+24≤slot r i.val := by
  have I := i.isLt; have J := j.isLt
  have ne : i.val ≠ j.val := fun e => neq (Fin.ext e)
  have R : routeN r≤1 := by cases r <;> decide
  unfold slot
  repeat' split <;> try omega

theorem node_preserved {r : Bool} {s t : MachineState} {i j : Fin 172} {v : Nat}
    (h : nodeAt s r j.val v) (ne : i≠j)
    (fr : MemEqOutside [(slot r i.val,slot r i.val+24)] s t) : nodeAt t r j.val v := by
  have sep := slot_separate r i j ne
  have high := slot_hi r j
  have K (a : Nat) (ha : a<24) :
      t.getMem (.ofNat 64 (slot r j.val+a))=s.getMem (.ofNat 64 (slot r j.val+a)) := by
    apply fr; intro x hx; simp only [List.mem_singleton] at hx;subst x
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp only;omega
  have k0:=K 0 (by decide)
  simp only [Nat.add_zero] at k0
  simpa only [nodeAt,atWord,k0,K 8 (by decide),K 16 (by decide)] using h

theorem node_advance {r : Bool} {s t : MachineState} {m : Material} (i : Fin 172)
    (old : nodePrefix s r m i.val) (one : nodeAt t r i.val (m.nodes i))
    (fr : MemEqOutside [(slot r i.val,slot r i.val+24)] s t) : nodePrefix t r m (i.val+1) := by
  intro j hj
  by_cases e : i=j
  · subst j;exact one
  · have ne : j.val≠i.val := fun q => e (Fin.ext q.symm)
    exact node_preserved (old j (by omega)) e fr

theorem output_from_fields {r : Bool} {s : MachineState} {m : Material}
    (nodes : nodePrefix s r m 172) (extras : ∀ i : Fin 4,
      atWord s (0x11000+2976+16*(3-i.val)) (m.quotients i) ∧
      atWord s (0x11000+2984+16*(3-i.val)) (m.quotients i/2^64) ∧
      atWord s (0x11000+3040+8*(3-i.val)) (m.counters i)) : outputAt s r m :=
  ⟨fun i=>nodes i i.isLt,extras⟩
end F5Caps2833.Wire.RV
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def saveWords : List (BitVec 32) := [0xc5010113#32,0x3a113423#32,0x3a813023#32,0x38913c23#32,0x39213823#32,0x39313423#32,0x39413023#32,0x37513c23#32,0x37613823#32,0x37713423#32,0x37813023#32,0x35913c23#32,0x35a13823#32,0x35b13423#32]
theorem saveCode : CodeAt signImage 0x25b8#64 saveWords :=
  Signer.Code.codeAt 1390 saveWords (by decide) (by decide +kernel)
shrincs_block saveSym := symRun {} saveWords 0x25b8#64 14
abbrev saveState (s : MachineState) := saveSym.res.toState s
theorem save_steps (s : MachineState) (p : s.pc=0x25b8#64) (h : saveSym.res.obligs s) :
    Steps signImage s 14 14 (saveState s) := symRun_sound saveSym saveCode s p h

def routeWords : List (BitVec 32) := [0x00001537#32,0xa075059b#32,0x00b13423#32,0x6f95b583#32,0x01f5d593#32,0x01f5b593#32,0x0015c493#32,0xb115061b#32,0x05000513#32,0x00000593#32,0xfffff097#32,0xa08080e7#32]
theorem routeCode : CodeAt signImage 0x25f0#64 routeWords :=
  Signer.Code.codeAt 1404 routeWords (by decide) (by decide +kernel)
shrincs_block routeSym := symRun {noAlias:=true} routeWords 0x25f0#64 12
abbrev routeState (s : MachineState) := routeSym.res.toState s
theorem route_steps (s : MachineState) (p : s.pc=0x25f0#64) (h : routeSym.res.obligs s) :
    Steps signImage s 12 12 (routeState s) := symRun_sound routeSym routeCode s p h

def restoreWords : List (BitVec 32) := [0x00000513#32,0x3a813083#32,0x3a013403#32,0x39813483#32,0x39013903#32,0x38813983#32,0x38013a03#32,0x37813a83#32,0x37013b03#32,0x36813b83#32,0x36013c03#32,0x35813c83#32,0x35013d03#32,0x34813d83#32,0x3b010113#32,0x00008067#32]
theorem restoreCode : CodeAt signImage 0x2fc4#64 restoreWords :=
  Signer.Code.codeAt 2033 restoreWords (by decide) (by decide +kernel)
shrincs_block restoreSym := symRun {} restoreWords 0x2fc4#64 16
abbrev restoreState (s : MachineState) := restoreSym.res.toState s
theorem restore_steps (s : MachineState) (p : s.pc=0x2fc4#64) (h : restoreSym.res.obligs s) :
    Steps signImage s 16 16 (restoreState s) := symRun_sound restoreSym restoreCode s p h

theorem restored (s : MachineState) :
    (restoreState s).getReg .x10=0 ∧ (restoreState s).getReg .x2=s.getReg .x2+944 ∧
    (restoreState s).pc=(s.getMem (s.getReg .x2+936) &&& 0xfffffffffffffffe#64) ∧
    (∀ a,(restoreState s).getMem a=s.getMem a) := ⟨rfl,rfl,rfl,fun _=>rfl⟩

def savedReg : Nat → Reg
  | 0 => .x1 | 1 => .x8 | 2 => .x9 | 3 => .x18 | 4 => .x19 | 5 => .x20 | 6 => .x21
  | 7 => .x22 | 8 => .x23 | 9 => .x24 | 10 => .x25 | 11 => .x26 | _ => .x27

theorem restore_slot (s : MachineState) (i : Fin 13) :
    (restoreState s).getReg (savedReg i.val)=s.getMem (s.getReg .x2+BitVec.ofNat 64 (936-8*i.val)) := by
  fin_cases i <;> rfl

theorem save_slot (s : MachineState) (i : Fin 13) :
    (saveState s).getMem (s.getReg .x2-BitVec.ofNat 64 (8+8*i.val))=s.getReg (savedReg i.val) := by
  let q : Addr := ⟨some (.reg .x2),0#64-BitVec.ofNat 64 (8+8*i.val)⟩
  have H (j : Fin 13) :
      readMem {} ⟨some (.reg .x2),0#64-BitVec.ofNat 64 (8+8*j.val)⟩ saveSym.res.st.mem =
        some (.reg (savedReg j.val),[]) := by fin_cases j <;> rfl
  have val:= Result.toState_getMem_of_read saveSym.res s (H i) (by trivial)
  simpa only [Addr.eval,E.eval, BitVec.sub_eq_add_neg,BitVec.zero_add] using val

#print axioms restore_slot
end ShrincsGolfCandidate.Caps2833.WirePack
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem slot_valid (s : MachineState) (stk : stackOK s) (k : Nat)
    (lo : 0 < k) (hi : k ≤ 944) (aligned : k%8=0) :
    accessValid (s.getReg .x2 - BitVec.ofNat 64 k) 8 := by
  obtain ⟨hal,low,high,_⟩:=stk
  have K : k<18446744073709551616 := by omega
  have SP := (s.getReg .x2).isLt
  have lt : k ≤ (s.getReg .x2).toNat := by omega
  have sub : (s.getReg .x2-BitVec.ofNat 64 k).toNat = (s.getReg .x2).toNat-k := by
    rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat];omega
    · apply BitVec.le_def.mpr; simp only [BitVec.toNat_ofNat];omega
  simp [accessValid,rangeValid,sub,MEMORY_BYTES]
  omega

theorem saved (s : MachineState) (pc : s.pc = 0x25b8#64) (stk : stackOK s) :
    Steps signImage s 14 14 (saveState s) := by
  apply save_steps _ pc
  simp only [Result.obligs, saveSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have v104 := slot_valid s stk 104 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 104) = 18446744073709551512#64 by decide] at v104
  have v96 := slot_valid s stk 96 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 96) = 18446744073709551520#64 by decide] at v96
  have v88 := slot_valid s stk 88 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 88) = 18446744073709551528#64 by decide] at v88
  have v80 := slot_valid s stk 80 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 80) = 18446744073709551536#64 by decide] at v80
  have v72 := slot_valid s stk 72 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 72) = 18446744073709551544#64 by decide] at v72
  have v64 := slot_valid s stk 64 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 64) = 18446744073709551552#64 by decide] at v64
  have v56 := slot_valid s stk 56 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 56) = 18446744073709551560#64 by decide] at v56
  have v48 := slot_valid s stk 48 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 48) = 18446744073709551568#64 by decide] at v48
  have v40 := slot_valid s stk 40 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 40) = 18446744073709551576#64 by decide] at v40
  have v32 := slot_valid s stk 32 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 32) = 18446744073709551584#64 by decide] at v32
  have v24 := slot_valid s stk 24 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 24) = 18446744073709551592#64 by decide] at v24
  have v16 := slot_valid s stk 16 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 16) = 18446744073709551600#64 by decide] at v16
  have v8 := slot_valid s stk 8 (by decide) (by decide) (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 8) = 18446744073709551608#64 by decide] at v8
  exact ⟨v104, v96, v88, v80, v72, v64, v56, v48, v40, v32, v24, v16, v8⟩

theorem saved_pc (s : MachineState) : (saveState s).pc = 0x25f0#64 := rfl
theorem saved_sp (s : MachineState) : (saveState s).getReg .x2 = s.getReg .x2-944 := by
  change s.getReg .x2 + 18446744073709550672#64 = _
  rw [BitVec.sub_eq_add_neg];rfl

theorem routed (s : MachineState) (pc : s.pc=0x25f0#64)
    (sp : (s.getReg .x2).toNat%8=0 ∧ 0xbff000≤(s.getReg .x2).toNat ∧ (s.getReg .x2).toNat≤0xe00000) :
    Steps signImage s 12 12 (routeState s) := by
  apply route_steps _ pc
  simp [Result.obligs,routeSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,accessValid,rangeValid,MEMORY_BYTES]
  obtain ⟨al,lo,hi⟩ := sp
  refine ⟨?_,by omega,al⟩
  intro eq
  have E := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at E
  omega

theorem route_args (s : MachineState) :
    let t := routeState s
    t.pc = WireMemset.base ∧ t.getReg .x1 = 0x2620 ∧
    t.getReg .x10 = 80 ∧ t.getReg .x11 = 0 ∧ t.getReg .x12 = 2833 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem start (s : MachineState) (pc : s.pc = 0x25b8#64) (stk : stackOK s) :
    ∃ t, Steps signImage s 8529 8529 t ∧ t.pc=0x2620#64 ∧
       t.getReg .x2 = s.getReg .x2-944 ∧
       (∀ q : Word, 80≤q.toNat → q.toNat<2913 → t.getByte q=0) ∧
       (∀ q : Word, q.toNat<80 ∨ 2913≤q.toNat → t.getByte q=(routeState (saveState s)).getByte q) := by
  let u := saveState s
  let v := routeState u
  have E : (u.getReg .x2).toNat = (s.getReg .x2).toNat-944 := by
    change ((saveState s).getReg .x2).toNat=_
    rw [saved_sp,BitVec.toNat_sub_of_le]
    · rfl
    · apply BitVec.le_def.mpr
      have hh := stk.2.1
      change 944 ≤ (s.getReg .x2).toNat
      omega
  have frame := stk
  obtain ⟨al,lo,hi,_⟩ := frame
  have B : (u.getReg .x2).toNat%8=0 ∧ 0xbff000≤(u.getReg .x2).toNat ∧ (u.getReg .x2).toNat≤0xe00000 := by
    rw [E];omega
  have e1 := saved s pc stk
  have e2 := routed u (saved_pc s) B
  obtain ⟨vp,vr,va,vb,vc⟩ := route_args u
  obtain ⟨t,fill,tp,rf,_,_,mem⟩ := WireMemset.memset_spec 80 2833 v vp va vc (by decide)
  have both := (e1.trans e2).trans fill
  refine ⟨t,both,?_,?_,?_,?_⟩
  · rw [tp,vr];rfl
  · exact (rf _ (by decide) (by decide)).trans (saved_sp s)
  · intro q low high
    rw [mem,if_pos ⟨low,high⟩,vb];rfl
  · intro q out
    rw [mem,if_neg (by omega)]

#print axioms start
#print axioms saved
#print axioms routed
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace F5Caps2833.Wire.RV
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

theorem raw_byte {s : MachineState} {raw : Raw} (h : wireAt s raw) (i : Nat) (hi' : i<2833) :
    s.getByte (.ofNat 64 (80+i))=raw.extractLsb' (8*i) 8 := by
  rw [←h]
  exact (readBuffer_extractByte s 80 2833 i hi').symm

theorem raw_word {s : MachineState} {raw : Raw} (h : wireAt s raw) (k : Nat) (hk : k<354) :
    s.getMem (80#64+BitVec.ofNat 64 (8*k))=raw.extractLsb' (64*k) 64 := by
  apply BitVec.eq_of_getLsbD_eq;intro n hn
  have H := readBuffer_getLsbD s 80 2833 (64*k+n) (by omega)
  rw [h] at H
  have d : (64*k+n)/8=8*k+n/8 := by omega
  have e : (64*k+n)%8=n%8 := by omega
  rw [d,e] at H
  have B := getByte_aligned_eq s (80#64) (by decide) k (n/8) (by omega) (by change 80+8*k+n/8<2^64;omega)
  simp only [show (80#64).toNat=80 from rfl, Nat.add_assoc] at B
  rw [B,extractByte_getLsbD] at H
  have nmod : n%8<8 := Nat.mod_lt _ (by decide)
  have ne : n/8*8+n%8=n := by omega
  simp only [nmod,decide_true,Bool.true_and,ne] at H
  simp only [BitVec.getLsbD_extractLsb',hn,decide_true,Bool.true_and]
  exact H.symm

end F5Caps2833.Wire.RV
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

abbrev ByteIndex := Fin 2833
abbrev Mask := ByteIndex → BitVec 8
def wireAddress (i : ByteIndex) : Word := .ofNat 64 (80+i.val)
def targetByte (raw : Raw) (i : ByteIndex) := raw.extractLsb' (8*i.val) 8

/-- At each byte, exactly the bits selected by the accumulated mask have been emitted. -/
def emitted (s : MachineState) (raw : Raw) (m : Mask) : Prop :=
  ∀ i, s.getByte (wireAddress i) = targetByte raw i &&& m i

theorem wireAddress_ne {i j : ByteIndex} (h : i ≠ j) : wireAddress i ≠ wireAddress j := by
  intro e
  have E := congrArg BitVec.toNat e
  have ha := i.isLt
  have hb := j.isLt
  simp only [wireAddress,BitVec.toNat_ofNat] at E
  exact h (Fin.ext (by omega))

theorem emitted_empty {s : MachineState} (raw : Raw)
    (zero : ∀ q : Word, 80≤q.toNat → q.toNat<2913 → s.getByte q=0) :
    emitted s raw (fun _=>0) := by
  intro i
  have H := i.isLt
  have E : (wireAddress i).toNat=80+i.val := by simp only [wireAddress,BitVec.toNat_ofNat];omega
  rw [zero _ (by omega) (by omega)]
  exact BitVec.and_zero.symm

def markByte (m : Mask) (j : ByteIndex) (bits : BitVec 8) : Mask :=
  fun i => if i=j then m i ||| bits else m i

/-- A byte OR in the actual instruction stream can add any subset of target bits, even at an already
    touched byte. This allows unaligned fields and stores from different phases to meet in one byte. -/
theorem emitted_or {raw : Raw} {s : MachineState} {m : Mask}
    (prior : emitted s raw m) (j : ByteIndex) (bits data : BitVec 8)
    (part : data=targetByte raw j &&& bits) :
    emitted (s.setByte (wireAddress j) (s.getByte (wireAddress j) ||| data)) raw (markByte m j bits) := by
  intro i
  by_cases eq : i=j
  · subst i
    rw [getByte_setByte_eq,prior,part]
    simp only [markByte,if_true]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_or,BitVec.getLsbD_and]
    cases (targetByte raw j).getLsbD k <;> simp
  · rw [getByte_setByte_ne _ _ _ _ (wireAddress_ne eq),prior]
    simp [markByte,eq]

theorem emitted_of_byte_frame {s t : MachineState} {raw : Raw} {m : Mask}
    (prior : emitted s raw m) (same : ∀ i,t.getByte (wireAddress i)=s.getByte (wireAddress i)) :
    emitted t raw m := fun i=>(same i).trans (prior i)

theorem emitted_full {s : MachineState} {raw : Raw} {m : Mask}
    (prior : emitted s raw m) (allBits : ∀ i,m i=0xff#8) : wireAt s raw := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let i : ByteIndex := ⟨k/8,by change k<8*2833 at hk;omega⟩
  rw [readBuffer_getLsbD _ _ _ _ hk]
  change (s.getByte (wireAddress i)).getLsbD (k%8)=_
  rw [prior,allBits]
  have B : 8*i.val+k%8=k := by dsimp [i];omega
  have R : k%8<8 := Nat.mod_lt _ (by decide)
  change (((targetByte raw i) &&& (-1#8)).getLsbD (k%8))=_
  have full : ∀ x : BitVec 8, x &&& (-1#8) = x := by decide +kernel
  rw [full]
  simp [targetByte,R,B]
#print axioms emitted_or
#print axioms emitted_full
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WirePackProof.Block
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def parityAddress (s : MachineState) : Word :=
  ((s.getReg .x10+s.getReg .x30) >>> 3)+80

def parityData (s : MachineState) : BitVec 8 :=
  ((s.getReg .x21 &&& 1) <<< ((s.getReg .x10 &&& 7).toNat%64)).truncate 8

def parityState (s : MachineState) := b27fc (b27f8 (b27e8 (b27e4 (b27dc s))))

theorem parity_steps (s : MachineState) (p : s.pc = 0x27dc#64)
    (access : accessValid (parityAddress s) 1=true) :
    Steps signImage s 9 9 (parityState s) := by
  let a := b27dc s
  let b := b27e4 a
  let c := b27e8 b
  let d := b27f8 c
  have p1 : a.pc=0x27e4#64 := rfl
  have p2 : b.pc=0x27e8#64 := rfl
  have p3 : c.pc=0x27f8#64 := rfl
  have p4 : d.pc=0x27fc#64 := rfl
  exact ((((b27dc_steps s p (by trivial)).trans (b27e4_steps a p1 access)).trans
    (b27e8_steps b p2 (by trivial))).trans (b27f8_steps c p3 access)).trans (b27fc_steps d p4 (by trivial))

theorem parity_byte (s : MachineState) (q : Word) :
    (parityState s).getByte q =
    (s.setByte (parityAddress s) (s.getByte (parityAddress s) ||| parityData s)).getByte q := by
  change (s.setByte (parityAddress s) ((((s.getByte (parityAddress s)).zeroExtend 64) |||
    ((s.getReg .x21 &&& 1) <<< ((s.getReg .x10 &&& 7).toNat%64))).truncate 8)).getByte q=_
  have eq (b : BitVec 8) (v : Word) : ((b.zeroExtend 64 ||| v).truncate 8) = (b ||| v.truncate 8) := by
    apply BitVec.eq_of_getLsbD_eq;intro i hi
    simp [BitVec.getLsbD_setWidth,hi]
  rw [eq];rfl

theorem parity_pc (s : MachineState) : (parityState s).pc=0x2688#64 := rfl

theorem parity_index (s : MachineState) (i : Fin 136)
    (idx : s.getReg .x10 = BitVec.ofNat 64 i.val) (base : s.getReg .x30=19760#64) :
    parityAddress s=wireAddress ⟨2470+i.val/8,by have H:=i.isLt;omega⟩ := by
  apply BitVec.eq_of_toNat_eq
  have H := i.isLt
  simp only [parityAddress,wireAddress,idx,base,BitVec.toNat_add,BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  change ((i.val%2^64+19760)%2^64/8+80)%2^64=(80+(2470+i.val/8))%2^64
  omega

theorem parity_commit (s : MachineState) (raw : F5Caps2833.Wire.Raw) (mask : Mask) (j : ByteIndex)
    (bits : BitVec 8) (prior : emitted s raw mask) (atIndex : parityAddress s=wireAddress j)
    (data : parityData s=targetByte raw j &&& bits) :
    emitted (parityState s) raw (markByte mask j bits) := by
  intro i
  rw [parity_byte,atIndex]
  exact emitted_or prior j bits _ data i

#print axioms parity_steps
#print axioms parity_commit
end ShrincsGolfCandidate.Caps2833.WirePack
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def stackFrame (s : MachineState) := ((s.getReg .x2).toNat-944,(s.getReg .x2).toNat)
def ranges (s : MachineState) : List (Nat × Nat) := [stackFrame s,(80,2920)]

private theorem slot_nat (s : MachineState) (stk : stackOK s) (k : Nat) (lt : k≤944) :
   (s.getReg .x2-BitVec.ofNat 64 k).toNat=(s.getReg .x2).toNat-k := by
   have n := stk.2.1
   rw [BitVec.toNat_sub_of_le]
   · simp only [BitVec.toNat_ofNat];omega
   · apply BitVec.le_def.mpr; simp only [BitVec.toNat_ofNat];omega

theorem saved_frame (s : MachineState) (stk : stackOK s) :
   MemEqOutside [stackFrame s] s (saveState s) := by
   intro q out
   have H := out (stackFrame s) (by simp)
   change q.toNat<(s.getReg .x2).toNat-944 ∨ (s.getReg .x2).toNat≤q.toNat at H
   have avoid (k : Nat) (positive : 0<k) (bound : k≤944) : q ≠ s.getReg .x2 - BitVec.ofNat 64 k := by
     intro eq
     have Q := congrArg BitVec.toNat eq
     rw [slot_nat s stk k bound] at Q
     have HH := stk.2.1
     omega
   have h8 := avoid 8 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 8) = 18446744073709551608#64 by decide] at h8
   have h16 := avoid 16 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 16) = 18446744073709551600#64 by decide] at h16
   have h24 := avoid 24 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 24) = 18446744073709551592#64 by decide] at h24
   have h32 := avoid 32 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 32) = 18446744073709551584#64 by decide] at h32
   have h40 := avoid 40 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 40) = 18446744073709551576#64 by decide] at h40
   have h48 := avoid 48 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 48) = 18446744073709551568#64 by decide] at h48
   have h56 := avoid 56 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 56) = 18446744073709551560#64 by decide] at h56
   have h64 := avoid 64 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 64) = 18446744073709551552#64 by decide] at h64
   have h72 := avoid 72 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 72) = 18446744073709551544#64 by decide] at h72
   have h80 := avoid 80 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 80) = 18446744073709551536#64 by decide] at h80
   have h88 := avoid 88 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 88) = 18446744073709551528#64 by decide] at h88
   have h96 := avoid 96 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 96) = 18446744073709551520#64 by decide] at h96
   have h104 := avoid 104 (by decide) (by decide)
   rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 104) = 18446744073709551512#64 by decide] at h104
   change memEval s saveSym.res.st.mem q=_
   simp only [saveSym.res,memEval,Addr.eval,E.eval]
   erw [if_neg h104]
   erw [if_neg h96]
   erw [if_neg h88]
   erw [if_neg h80]
   erw [if_neg h72]
   erw [if_neg h64]
   erw [if_neg h56]
   erw [if_neg h48]
   erw [if_neg h40]
   erw [if_neg h32]
   erw [if_neg h24]
   erw [if_neg h16]
   erw [if_neg h8]

theorem route_mem (u : MachineState) (q : Word) (away : q ≠ u.getReg .x2+8#64) :
    (routeState u).getMem q=u.getMem q := by
  change memEval u routeSym.res.st.mem q=_
  simp only [routeSym.res,memEval,Addr.eval,E.eval]
  erw [if_neg away]

theorem route_index (u : MachineState) (r : Bool)
    (pos : decide (62*2^30≤(u.getMem 0x1100#64).toNat)=r) :
    (routeState u).getReg .x9=BitVec.ofNat 64 (routeN r) := by
  change (if ((u.getMem 0x1100#64) >>> 31).ult 31#64 then 1#64 else 0#64) ^^^ 1#64 = _
  have lt : (((u.getMem 0x1100#64) >>> 31).ult 31#64=true) ↔ (u.getMem 0x1100#64).toNat<62*2^30 := by
    change decide (((u.getMem 0x1100#64) >>> 31).toNat < (31#64).toNat) = true ↔ _
    rw [decide_eq_true_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change (u.getMem 0x1100#64).toNat/2147483648<31 ↔ _
    omega
  by_cases small : (u.getMem 0x1100#64).toNat<62*2^30
  · have R : r=false := by rw [←pos,decide_eq_false (by omega)]
    rw [if_pos (lt.mpr small),R];rfl
  · have R : r=true := by rw [←pos,decide_eq_true (by omega)]
    rw [if_neg (fun h=>small (lt.mp h)),R];rfl

theorem setup_frame (s : MachineState) (stk : stackOK s) :
    MemEqOutside [stackFrame s] s (routeState (saveState s)) := by
  refine (saved_frame s stk).trans ?_
  intro q outside
  apply route_mem
  intro eq
  have E := congrArg BitVec.toNat eq
  rw [saved_sp,BitVec.sub_eq_add_neg,BitVec.add_assoc] at E
  have off : -(944 : Word)+8#64=18446744073709550680#64 := by decide
  rw [off] at E
  have sub := slot_nat s stk 936 (by decide)
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 936)=18446744073709550680#64 by decide] at sub
  rw [sub] at E
  have X:=outside (stackFrame s) (by simp)
  have Lo:=stk.2.1
  unfold stackFrame at X
  dsimp only at X
  omega

#print axioms route_index
#print axioms setup_frame
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def savedAddress (s : MachineState) (i : Fin 13) : Word :=
  s.getReg .x2 - BitVec.ofNat 64 (8+8*i.val)

structure InitialBody (s t : MachineState) (r : Bool) : Prop where
  pc : t.pc=0x2620#64
  sp : t.getReg .x2=s.getReg .x2-944
  gp : t.getReg .x3=s.getReg .x3
  tp : t.getReg .x4=s.getReg .x4
  route : t.getReg .x9=BitVec.ofNat 64 (routeN r)
  saved : ∀ i, t.getMem (savedAddress s i)=s.getReg (savedReg i.val)
  zeroed : ∀ raw : Raw, emitted t raw (fun _=>0)
  memory : MemEqOutside (ranges s) s t
  wireParityBase : t.getMem (t.getReg .x2+8#64)=0xa07#64

private theorem slot_nat' (s : MachineState) (stk : stackOK s) (k : Nat) (bound : k≤944) :
    (s.getReg .x2-BitVec.ofNat 64 k).toNat=(s.getReg .x2).toNat-k := by
  have H := stk.2.1
  rw [BitVec.toNat_sub_of_le]
  · simp only [BitVec.toNat_ofNat];omega
  · apply BitVec.le_def.mpr;simp only [BitVec.toNat_ofNat];omega

private theorem memset_outside (q : Word) (out : q.toNat<80 ∨ 2920≤q.toNat) :
    ∀j<2833,q≠alignToDword (WireMemset.address (80+j)) := by
  intro j hj equality
  have E := congrArg BitVec.toNat equality
  rw [alignToDword_toNat] at E
  simp only [WireMemset.address,BitVec.toNat_ofNat] at E
  omega

private theorem route_base (u : MachineState) : (routeState u).getMem (u.getReg .x2+8#64)=0xa07#64 := by
  change memEval u routeSym.res.st.mem (u.getReg .x2+8#64)=_
  simp only [routeSym.res,memEval,Addr.eval,E.eval]
  simp

theorem entry (s : MachineState) (r : Bool) (pc : s.pc = 0x25b8#64) (stk : stackOK s)
    (pos : decide (62*2^30≤(s.getMem 0x1100#64).toNat)=r) :
    ∃ t,Steps signImage s 8529 8529 t ∧ InitialBody s t r := by
  let u:=saveState s
  let v:=routeState u
  have su : u.getReg .x2 = s.getReg .x2-944 := saved_sp s
  have U : (u.getReg .x2).toNat=(s.getReg .x2).toNat-944 :=
    (congrArg BitVec.toNat su).trans (slot_nat' s stk 944 (by decide))
  have inStack := stk
  obtain ⟨al,lo,hi,ra⟩:=inStack
  have bounds : (u.getReg .x2).toNat%8=0 ∧ 0xbff000≤(u.getReg .x2).toNat ∧ (u.getReg .x2).toNat≤0xe00000 := by
    rw [U];omega
  have Ppos : u.getMem 0x1100#64=s.getMem 0x1100#64 := by
    apply saved_frame _ stk
    intro rng hr
    simp only [List.mem_singleton] at hr;subst rng
    left; change 4352<(s.getReg .x2).toNat-944;omega
  have reg9 := route_index u r (by rw [Ppos];exact pos)
  have st1:=saved s pc stk
  have st2:=routed u (saved_pc s) bounds
  obtain ⟨vp,vr,va,vb,vc⟩:=route_args u
  obtain ⟨t,run,retPC,regs,_,_,bytes,wordMem⟩:=
    WireMemset.memset_with_word_frame 80 2833 v vp va vc (by decide)
  refine ⟨t,(st1.trans st2).trans run,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [retPC,vr];rfl
  · exact (regs .x2 (by decide) (by decide)).trans su
  · exact regs .x3 (by decide) (by decide)
  · exact regs .x4 (by decide) (by decide)
  · exact (regs .x9 (by decide) (by decide)).trans reg9
  · intro i
    have I:=i.isLt
    have S : (savedAddress s i).toNat=(s.getReg .x2).toNat-(8+8*i.val) :=
      slot_nat' s stk _ (by omega)
    rw [wordMem _ (memset_outside _ (by right;omega))]
    have diff : savedAddress s i≠u.getReg .x2+8#64 := by
      intro equality
      have E:=congrArg BitVec.toNat equality
      rw [S,BitVec.toNat_add,U] at E
      change (s.getReg .x2).toNat-(8+8*i.val)=((s.getReg .x2).toNat-944+8)%2^64 at E
      omega
    exact (route_mem u _ diff).trans (save_slot s i)
  · intro raw
    apply emitted_empty
    intro q l h
    rw [bytes,if_pos ⟨l,h⟩,vb];rfl
  · intro q outside
    have out := outside (80,2920) (by simp [ranges])
    rw [wordMem _ (memset_outside _ out)]
    apply setup_frame _ stk
    intro rng membership
    exact outside rng (List.mem_append_left _ membership)
  · have st : t.getReg .x2=u.getReg .x2 := regs .x2 (by decide) (by decide)
    rw [st,wordMem _ (memset_outside _ (by right;rw [BitVec.toNat_add,U];change 2920≤((s.getReg .x2).toNat-944+8)%2^64;omega))]
    exact route_base u
#print axioms entry
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

structure NodeConst (r : Bool) (sp : Word) (s : MachineState) : Prop where
  stack : s.getReg .x2=sp
  span : s.getReg .x11=.ofNat 64 (2+routeN r)
  stride : s.getReg .x12=24
  first : s.getReg .x15=50
  addr0 : s.getReg .x16=0x190000
  addr8 : s.getReg .x17=0x190008
  addr16 : s.getReg .x5=0x190010
  bits : s.getReg .x6=112
  eight : s.getReg .x7=8
  ones : s.getReg .x28=0xffffffffffffffff#64
  parN : s.getReg .x29=135
  parStart : s.getReg .x30=19760
  hiBase : s.getReg .x31=sp+148
  count : s.getReg .x18=172
  border : s.getReg .x19=136
  mat : s.getReg .x20=0x11000
  pathEnd : s.getMem (sp+16)=.ofNat 64 (138+routeN r)
  pathBase : s.getMem (sp+24)=.ofNat 64 (0x11c00-24*(2+routeN r))

abbrev initNodes (s : MachineState) := b2680 (b2650 (b2620 s))

theorem init_node_steps (s : MachineState) (pc : s.pc=0x2620#64)
    (sp : (s.getReg .x2).toNat%8=0 ∧ 0xbff000≤(s.getReg .x2).toNat ∧ (s.getReg .x2).toNat≤0xe00000) :
    Steps signImage s 26 29 (initNodes s) := by
  have H:=b2620_steps s pc (by
    obtain ⟨al,lo,hi⟩:=sp
    simp [Result.obligs,b2620Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,accessValid,rangeValid,MEMORY_BYTES,
      BitVec.toNat_add]
    all_goals omega)
  exact (H.trans (b2650_steps _ rfl (by trivial))).trans (b2680_steps _ rfl (by trivial))

theorem init_node_control (s : MachineState) (r : Bool) (route : s.getReg .x9=.ofNat 64 (routeN r)) :
    (initNodes s).pc=0x26a4#64 ∧ (initNodes s).getReg .x10=0#64 ∧ NodeConst r (s.getReg .x2) (initNodes s) := by
  refine ⟨rfl,rfl,?_⟩
  constructor
  all_goals first | rfl | skip
  all_goals
    cases r <;> simp only [routeN] at route ⊢
    all_goals
      first
      | change s.getReg .x9+2#64=_;rw [route];decide
      | have ne : s.getReg .x2+24#64 ≠ s.getReg .x2+16#64 := by bv_omega
        simp [initNodes,b2680,b2650,b2620,Result.toState,SymState.toState,MachineState.getMem,
          b2620Sym.res,b2650Sym.res,b2680Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,route,ne]
#print axioms init_node_steps
#print axioms init_node_control
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

structure Addresses (r : Bool) (i : Fin 172) (s : MachineState) : Prop where
  pc : s.pc=0x271c#64
  lo : s.getReg .x21 = .ofNat 64 (slot r i.val)
  hi : s.getReg .x22 = .ofNat 64 (slot r i.val+8)
  extra : s.getReg .x23 = .ofNat 64 (slot r i.val+16)
  bits : s.getReg .x24 = .ofNat 64 (shift r i.val)

/-- Registers used for the current node's address and the branch threshold. -/
def addrRegs : List Reg := [.x13,.x21,.x22,.x23,.x24]

theorem branch1 (s : MachineState) :
    (b26a4 s).pc=(if (s.getReg .x10).ult (s.getReg .x15) then 0x26a8#64 else 0x26c0#64) := by
  change (if (!(s.getReg .x10).ult (s.getReg .x15)) then 0x26c0#64 else 0x26a8#64)=_
  cases (s.getReg .x10).ult (s.getReg .x15) <;> rfl
theorem branch2 (s : MachineState) :
    (b26c0 s).pc=(if (s.getReg .x10).ult (s.getReg .x19) then 0x26c4#64 else 0x26e8#64) := by
  change (if (!(s.getReg .x10).ult (s.getReg .x19)) then 0x26e8#64 else 0x26c4#64)=_
  cases (s.getReg .x10).ult (s.getReg .x19) <;> rfl

theorem fixed_lt (i : Fin 172) (n : Nat) (small : n≤172) :
    ((BitVec.ofNat 64 i.val).ult (.ofNat 64 n)=true) ↔ i.val<n := by
  change decide ((BitVec.ofNat 64 i.val).toNat < (BitVec.ofNat 64 n).toNat)=true ↔ _
  have bound:=i.isLt
  simp only [decide_eq_true_eq,BitVec.toNat_ofNat]
  omega

private theorem lo_math : ∀r : Bool, ∀i : Fin 172, i.val<50 →
    let a:=BitVec.ofNat 64 i.val*24
    a+0x190000#64=.ofNat 64 (slot r i.val) ∧ a+0x190008#64=.ofNat 64 (slot r i.val+8) ∧
    a+0x190010#64=.ofNat 64 (slot r i.val+16) ∧ 14#64=.ofNat 64 (shift r i.val) := by decide +kernel

private theorem mid_math : ∀ (r : Bool) (i : Fin 172), ((50 : Nat) ≤ i.val) → (i.val < 136) →
    let a:=BitVec.ofNat 64 i.val*24
    a+0x10b50#64=.ofNat 64 (slot r i.val) ∧ a+0x10b58#64=.ofNat 64 (slot r i.val+8) ∧
    a+0x10b60#64=.ofNat 64 (slot r i.val+16) ∧ 1#64=.ofNat 64 (shift r i.val) := by decide +kernel

theorem node_first (r : Bool) (sp : Word) (s : MachineState) (fixed : NodeConst r sp s)
    (pc : s.pc=0x26a4#64) (i : Fin 172) (idx : s.getReg .x10=.ofNat 64 i.val) (lt : i.val<50) :
    let t:=b26a8 (b26a4 s)
    Steps signImage s 7 10 t ∧ Addresses r i t ∧ RegsPreserved addrRegs s t ∧ ∀q,t.getMem q=s.getMem q := by
  have P:=branch1 s
  have yes : (BitVec.ofNat 64 i.val).ult (50#64) = true := (fixed_lt i 50 (by decide)).mpr lt
  rw [fixed.first,idx] at P
  change (b26a4 s).pc=(if (BitVec.ofNat 64 i.val).ult (50#64) then 0x26a8#64 else 0x26c0#64) at P
  rw [yes] at P
  have E:=(b26a4_steps s pc (by trivial)).trans (b26a8_steps _ P (by trivial))
  refine ⟨E,?_,?_,fun _=>rfl⟩
  · have ⟨lo,hi,extra,bits⟩:=lo_math r i lt
    constructor
    · rfl
    · change s.getReg .x10*s.getReg .x12+s.getReg .x16=_
      rw [idx,fixed.stride,fixed.addr0];exact lo
    · change s.getReg .x10*s.getReg .x12+s.getReg .x17=_
      rw [idx,fixed.stride,fixed.addr8];exact hi
    · change s.getReg .x10*s.getReg .x12+s.getReg .x5=_
      rw [idx,fixed.stride,fixed.addr16];exact extra
    · exact bits
  · intro reg h;cases reg <;> first | rfl | exact False.elim (h (by decide))
theorem node_mid (r : Bool) (sp : Word) (s : MachineState) (fixed : NodeConst r sp s)
    (pc : s.pc=0x26a4#64) (i : Fin 172) (idx : s.getReg .x10=.ofNat 64 i.val)
    (start : 50 ≤ i.val) (stop : i.val<136) :
    let t:=b26c4 (b26c0 (b26a4 s))
    Steps signImage s 11 14 t ∧ Addresses r i t ∧ RegsPreserved addrRegs s t ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b26a4 s
  let b:=b26c0 a
  have P:=branch1 s
  have no : (BitVec.ofNat 64 i.val).ult (50#64) ≠ true := fun h=>by have H:=(fixed_lt i 50 (by decide)).mp h;omega
  rw [fixed.first,idx] at P
  change (b26a4 s).pc=(if (BitVec.ofNat 64 i.val).ult (50#64) then 0x26a8#64 else 0x26c0#64) at P
  rw [if_neg no] at P
  have Q:=branch2 a
  change b.pc=(if (s.getReg .x10).ult (s.getReg .x19) then _ else _) at Q
  have yes : (BitVec.ofNat 64 i.val).ult (136#64) = true := (fixed_lt i 136 (by decide)).mpr stop
  rw [fixed.border,idx] at Q
  change b.pc=(if (BitVec.ofNat 64 i.val).ult (136#64) then 0x26c4#64 else 0x26e8#64) at Q
  rw [yes] at Q
  have E:=((b26a4_steps s pc (by trivial)).trans (b26c0_steps a P (by trivial))).trans (b26c4_steps b Q (by trivial))
  refine ⟨E,?_,?_,fun _=>rfl⟩
  · have ⟨lo,hi,extra,bits⟩:=mid_math r i start stop
    constructor
    · rfl
    · change s.getReg .x10*s.getReg .x12+(BinOp.w .add).eval (s.getReg .x20) 0xfffffffffffffb50#64=_
      rw [idx,fixed.stride,fixed.mat];exact lo
    · change s.getReg .x10*s.getReg .x12+(BinOp.w .add).eval (s.getReg .x20) 0xfffffffffffffb58#64=_
      rw [idx,fixed.stride,fixed.mat];exact hi
    · change s.getReg .x10*s.getReg .x12+(BinOp.w .add).eval (s.getReg .x20) 0xfffffffffffffb60#64=_
      rw [idx,fixed.stride,fixed.mat];exact extra
    · exact bits
  · intro reg h;cases reg <;> first | rfl | exact False.elim (h (by decide))
#print axioms node_mid
#print axioms node_first
end ShrincsGolfCandidate.Caps2833.WirePack
end
