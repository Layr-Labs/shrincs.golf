import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.PrefixMath
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCompare
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbFrame

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerPrep
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r≠.x6 ∧ r≠.x7 ∧ r≠.x14 ∧ r≠.x15 ∧ r≠.x17
def code : List (BitVec 32) := [0x00151793#32,0x00ffa717#32,0x7b470713#32,0x00f707b3#32,0x0025531b#32,0x00200713#32,0x00357393#32,0x00068893#32,0x00d13423#32,0x00d76463#32]
theorem located : CodeAt signImage 7840#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 936 code (by decide) (by decide +kernel)
shrincs_block prep := symRun {noAlias:=true} code 7840#64 11
private theorem numeric : ∀ l : Fin 8,
    (BinOp.w .srl).eval (BitVec.ofNat 64 l.val) 2=BitVec.ofNat 64 (l.val/4) ∧
    (BitVec.ofNat 64 l.val &&& 3) = BitVec.ofNat 64 (l.val%4) ∧
    ((BitVec.ofNat 64 l.val <<< 1)+16762456#64) = dataAddr true ((offsetsFor true).mass+2*l.val) := by decide +kernel
theorem run (s : MachineState) (p : s.pc = 7840#64) (l len : Nat) (sp : Word)
    (layer : l<8) (lower : 2<len) (small : len≤23) (arg : s.getReg .x10=BitVec.ofNat 64 l)
    (length : s.getReg .x13=BitVec.ofNat 64 len) (stk : s.getReg .x2=sp) (access : accessValid (sp+8) 8=true) :
    let t:=prep.res.toState s
    Steps signImage s 10 10 t ∧ t.pc=7884#64 ∧
      (∀ a,a≠sp+8→t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getMem (sp+8)=BitVec.ofNat 64 len ∧
      t.getReg .x6=BitVec.ofNat 64 (l/4) ∧ t.getReg .x7=BitVec.ofNat 64 (l%4) ∧
      t.getReg .x15=dataAddr true ((offsetsFor true).mass+2*l) ∧ t.getReg .x17=BitVec.ofNat 64 len := by
  have ok : prep.res.obligs s := by
    change accessValid (s.getReg .x2+8) 8=true;rw [stk,access]
  have a:=symRun_sound prep located s p ok
  have ⟨cl,route,massPtr⟩:=numeric ⟨l,layer⟩
  have test : (2#64).ult (s.getReg .x13)=true := by
    rw [length]; change (BitVec.ofNat 64 2).ult _=true
    rw [word_ult_small _ _ (by decide) (by omega)];simp [lower]
  refine ⟨a,?_,?_,?_,?_,?_,?_,?_,length⟩
  · change (if (2#64).ult (s.getReg .x13) then 7884#64 else 7880#64)=_
    rw [test];rfl
  · intro j ne;change (if j=s.getReg .x2+8 then _ else _)=_;rw [stk,if_neg ne];rfl
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · change (if sp+8=s.getReg .x2+8 then s.getReg .x13 else _)=_;rw [stk,if_pos rfl,length]
  · change (BinOp.w .srl).eval (s.getReg .x10) 2=_;rw [arg];exact cl
  · change s.getReg .x10 &&& 3=_;rw [arg];exact route
  · change (s.getReg .x10 <<< (1:Nat))+16762456#64=_;rw [arg];exact massPtr
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerPrep
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Run
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Values ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Safe ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem actual_1_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x20=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+4≤sizeFor true) :
    let t:=v1_0.res.toState s
    Steps signImage (i1_0.toState s 0x1fec#64) 15 15 t ∧ t.pc=0x2030#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (start+0) 1 := by
  refine ⟨v1_0_steps s (v1_0_safe s (reg ▸ allocated true start 4 al room)),(v1_0_exit s).1,(v1_0_exit s).2,?_⟩
  rw [value_1_0_31,value_1_0_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled true (start+0) 1 (by decide)
theorem actual_1_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x20=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor true) :
    let t:=v1_4.res.toState s
    Steps signImage (i1_4.toState s 0x1fec#64) 15 15 t ∧ t.pc=0x2030#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (start+4) 1 := by
  refine ⟨v1_4_steps s (v1_4_safe s (reg ▸ allocated true start 8 al room)),(v1_4_exit s).1,(v1_4_exit s).2,?_⟩
  rw [value_1_4_31,value_1_4_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled true (start+4) 1 (by decide)
theorem actual_2_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x20=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor true) :
    let t:=v2_0.res.toState s
    Steps signImage (i2_0.toState s 0x1fec#64) 30 30 t ∧ t.pc=0x2030#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (start+0) 2 := by
  refine ⟨v2_0_steps s (v2_0_safe s (reg ▸ allocated true start 8 al room)),(v2_0_exit s).1,(v2_0_exit s).2,?_⟩
  rw [value_2_0_31,value_2_0_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed true ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled true (start+0) 2 (by decide)
theorem actual_2_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x20=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor true) :
    let t:=v2_4.res.toState s
    Steps signImage (i2_4.toState s 0x1fec#64) 30 30 t ∧ t.pc=0x2030#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (start+4) 2 := by
  refine ⟨v2_4_steps s (v2_4_safe s (reg ▸ allocated true start 12 al room)),(v2_4_exit s).1,(v2_4_exit s).2,?_⟩
  rw [value_2_4_31,value_2_4_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed true ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled true (start+4) 2 (by decide)
theorem actual_3_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x20=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor true) :
    let t:=v3_0.res.toState s
    Steps signImage (i3_0.toState s 0x1fec#64) 42 42 t ∧ t.pc=0x2030#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (start+0) 3 := by
  refine ⟨v3_0_steps s (v3_0_safe s (reg ▸ allocated true start 12 al room)),(v3_0_exit s).1,(v3_0_exit s).2,?_⟩
  rw [value_3_0_31,value_3_0_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed true ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed true ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled true (start+0) 3 (by decide)
theorem actual_3_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x20=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor true) :
    let t:=v3_4.res.toState s
    Steps signImage (i3_4.toState s 0x1fec#64) 42 42 t ∧ t.pc=0x2030#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (start+4) 3 := by
  refine ⟨v3_4_steps s (v3_4_safe s (reg ▸ allocated true start 16 al room)),(v3_4_exit s).1,(v3_4_exit s).2,?_⟩
  rw [value_3_4_31,value_3_4_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed true ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 1=packed true ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled true (start+4) 3 (by decide)
theorem actual_4_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x20=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor true) :
    let t:=v4_0.res.toState s
    Steps signImage (i4_0.toState s 0x1fec#64) 54 54 t ∧ t.pc=0x2030#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (start+0) 4 := by
  refine ⟨v4_0_steps s (v4_0_safe s (reg ▸ allocated true start 16 al room)),(v4_0_exit s).1,(v4_0_exit s).2,?_⟩
  rw [value_4_0_31,value_4_0_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed true ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed true ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 1=packed true ((start+0)+4*3) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled true (start+0) 4 (by decide)
theorem actual_4_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x20=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+20≤sizeFor true) :
    let t:=v4_4.res.toState s
    Steps signImage (i4_4.toState s 0x1fec#64) 54 54 t ∧ t.pc=0x2030#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (start+4) 4 := by
  refine ⟨v4_4_steps s (v4_4_safe s (reg ▸ allocated true start 20 al room)),(v4_4_exit s).1,(v4_4_exit s).2,?_⟩
  rw [value_4_4_31,value_4_4_8]
  have h0 : extractWord32 (s.getMem (s.getReg .x20)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0=packed true ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 1=packed true ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x20 + 16#64)) 0=packed true ((start+4)+4*3) 32 := by
    have b:=rom.backing start 16 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled true (start+4) 4 (by decide)
#print axioms actual_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Run
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Entry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Run ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def frame (r : Reg) := r≠.x5 ∧ r≠.x8 ∧ r≠.x14 ∧ r≠.x19 ∧ r≠.x20 ∧ r≠.x22 ∧ r≠.x23 ∧ r≠.x31
def holds (s : MachineState) (n i : Nat) := s.pc=0x1fec#64 ∧
  s.getReg .x19=0 ∧ s.getReg .x21=BitVec.ofNat 64 (32*n) ∧
  s.getReg .x31=0 ∧ s.getReg .x8=0 ∧ s.getReg .x20=baseFor true+BitVec.ofNat 64 i
def backs (s : MachineState) (off : Nat) :=
  s.setReg .x20 (s.getReg .x20-BitVec.ofNat 64 off)
theorem backs_rom (s : MachineState) (d : Nat) (rom : Loaded true s) : Loaded true (backs s d) := rom

theorem entry_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0)) :
    i1_0.toState (backs s 0) 0x1fec#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(0 : Word))+(0 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+4≤sizeFor true) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc=0x2030#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (base+0) 1 := by
  have r : (backs s 0).getReg .x20=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_1_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_1_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4)) :
    i1_4.toState (backs s 4) 0x1fec#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(4 : Word))+(4 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+8≤sizeFor true) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc=0x2030#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (base+4) 1 := by
  have r : (backs s 4).getReg .x20=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_1_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_1_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0)) :
    i2_0.toState (backs s 0) 0x1fec#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(0 : Word))+(0 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+8≤sizeFor true) :
    ∃ t, Steps signImage s 30 30 t ∧ t.pc=0x2030#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (base+0) 2 := by
  have r : (backs s 0).getReg .x20=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_2_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_2_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4)) :
    i2_4.toState (backs s 4) 0x1fec#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(4 : Word))+(4 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+12≤sizeFor true) :
    ∃ t, Steps signImage s 30 30 t ∧ t.pc=0x2030#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (base+4) 2 := by
  have r : (backs s 4).getReg .x20=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_2_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_2_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0)) :
    i3_0.toState (backs s 0) 0x1fec#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(0 : Word))+(0 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+12≤sizeFor true) :
    ∃ t, Steps signImage s 42 42 t ∧ t.pc=0x2030#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (base+0) 3 := by
  have r : (backs s 0).getReg .x20=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_3_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_3_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4)) :
    i3_4.toState (backs s 4) 0x1fec#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(4 : Word))+(4 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+16≤sizeFor true) :
    ∃ t, Steps signImage s 42 42 t ∧ t.pc=0x2030#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (base+4) 3 := by
  have r : (backs s 4).getReg .x20=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_3_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_3_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0)) :
    i4_0.toState (backs s 0) 0x1fec#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(0 : Word))+(0 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+16≤sizeFor true) :
    ∃ t, Steps signImage s 54 54 t ∧ t.pc=0x2030#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (base+0) 4 := by
  have r : (backs s 0).getReg .x20=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_4_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_4_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4)) :
    i4_4.toState (backs s 4) 0x1fec#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x20-(4 : Word))+(4 : Word)=s.getReg .x20; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x20-(0 : Word))=s.getReg .x20; simp)
  · exact pc.symm

theorem physical_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+20≤sizeFor true) :
    ∃ t, Steps signImage s 54 54 t ∧ t.pc=0x2030#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) (base+4) 4 := by
  have r : (backs s 4).getReg .x20=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x20-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_4_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_4_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x21 => exact h.2.2.1.symm
  all_goals rfl

#print axioms physical_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Entry
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimb0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Entry ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
theorem run (s : MachineState) (n offset : Nat) (rom : Loaded true s) (h : holds s n offset)
    (loWidth : 0<n) (hiWidth : n≤4) (aligned : offset%4=0) (room : offset+4*n≤sizeFor true) :
    ∃ (cost : Nat) (t : MachineState), cost ≤ 54 ∧ Steps signImage s cost cost t ∧ t.pc=8240#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readValue (chunkFor true) offset n := by
  let base:=8*(offset/8)
  have align : base%8=0 := by unfold base; omega
  have off : offset=base+0 ∨ offset=base+4 := by unfold base; omega
  have width : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases width with rfl|rfl|rfl|rfl
  · rcases off with of0|of4
    · have hp : holds s 1 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_1_0 s base hp rom align (by omega)
      exact ⟨15,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 1 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_1_4 s base hp rom align (by omega)
      exact ⟨15,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 2 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_2_0 s base hp rom align (by omega)
      exact ⟨30,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 2 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_2_4 s base hp rom align (by omega)
      exact ⟨30,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 3 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_3_0 s base hp rom align (by omega)
      exact ⟨42,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 3 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_3_4 s base hp rom align (by omega)
      exact ⟨42,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 4 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_4_0 s base hp rom align (by omega)
      exact ⟨54,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 4 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_4_4 s base hp rom align (by omega)
      exact ⟨54,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimb0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCell0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
def addressFrame (r : Reg) := r≠.x5 ∧ r≠.x8 ∧ r≠.x14 ∧ r≠.x19 ∧ r≠.x20 ∧ r≠.x21 ∧ r≠.x31
def frame (r : Reg) := addressFrame r ∧ SignLimbs0Entry.frame r
private theorem preserve (s : MachineState) (r : Reg) (f : addressFrame r) :
    (SignAddress0.block.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [addressFrame] at f <;> rfl

/-- Fetch and assemble the selected CDF cell using the actual load instructions. -/
theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded true s)
    (pc : s.pc = 8096#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header true x)
    (cells : Cells true x) (desc : s.getReg .x9=dataAddr true (rowAddr true x.id))
    (base : s.getReg .x28=baseFor true)
    (ix : s.getReg .x20=BitVec.ofNat 64 index) (wd : s.getReg .x21=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    ∃ (n c : Nat) (t : MachineState), n≤65 ∧ c≤68 ∧ Steps signImage s n c t ∧ t.pc=8240#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=x.t.raw index := by
  let u:=SignAddress0.block.res.toState s
  obtain ⟨a,pcU,memU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩:=SignAddress0.run s x index rom pc rid safe header desc base ix wd limit
  have init : SignLimbs0Entry.holds u x.width (x.offset+4*x.width*index) := ⟨pcU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩
  have sl:=row_slot (op:=true) x safe index limit
  obtain ⟨c,t,cap,b,pcT,memT,regs,val⟩:=SignLimb0.run u _ _ (rom.mem_eq memU) init safe.2.2.1 safe.2.2.2.1 sl.1 sl.2
  refine ⟨11+c,14+c,t,by omega,by omega,a.trans b,pcT,fun k=>(memT k).trans (memU k),?_,?_⟩
  · intro r hr
    exact (regs r hr.2).trans (preserve s r hr.1)
  · exact val.trans (cells ⟨index,by omega⟩)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCell0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Run
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Values ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Safe ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem actual_1_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x26=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+4≤sizeFor true) :
    let t:=v1_0.res.toState s
    Steps signImage (i1_0.toState s 0x2144#64) 15 15 t ∧ t.pc=0x2188#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (start+0) 1 := by
  refine ⟨v1_0_steps s (v1_0_safe s (reg ▸ allocated true start 4 al room)),(v1_0_exit s).1,(v1_0_exit s).2,?_⟩
  rw [value_1_0_22,value_1_0_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled true (start+0) 1 (by decide)
theorem actual_1_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x26=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor true) :
    let t:=v1_4.res.toState s
    Steps signImage (i1_4.toState s 0x2144#64) 15 15 t ∧ t.pc=0x2188#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (start+4) 1 := by
  refine ⟨v1_4_steps s (v1_4_safe s (reg ▸ allocated true start 8 al room)),(v1_4_exit s).1,(v1_4_exit s).2,?_⟩
  rw [value_1_4_22,value_1_4_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled true (start+4) 1 (by decide)
theorem actual_2_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x26=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor true) :
    let t:=v2_0.res.toState s
    Steps signImage (i2_0.toState s 0x2144#64) 30 30 t ∧ t.pc=0x2188#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (start+0) 2 := by
  refine ⟨v2_0_steps s (v2_0_safe s (reg ▸ allocated true start 8 al room)),(v2_0_exit s).1,(v2_0_exit s).2,?_⟩
  rw [value_2_0_22,value_2_0_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed true ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled true (start+0) 2 (by decide)
theorem actual_2_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x26=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor true) :
    let t:=v2_4.res.toState s
    Steps signImage (i2_4.toState s 0x2144#64) 30 30 t ∧ t.pc=0x2188#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (start+4) 2 := by
  refine ⟨v2_4_steps s (v2_4_safe s (reg ▸ allocated true start 12 al room)),(v2_4_exit s).1,(v2_4_exit s).2,?_⟩
  rw [value_2_4_22,value_2_4_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed true ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled true (start+4) 2 (by decide)
theorem actual_3_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x26=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor true) :
    let t:=v3_0.res.toState s
    Steps signImage (i3_0.toState s 0x2144#64) 42 42 t ∧ t.pc=0x2188#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (start+0) 3 := by
  refine ⟨v3_0_steps s (v3_0_safe s (reg ▸ allocated true start 12 al room)),(v3_0_exit s).1,(v3_0_exit s).2,?_⟩
  rw [value_3_0_22,value_3_0_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed true ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed true ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled true (start+0) 3 (by decide)
theorem actual_3_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x26=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor true) :
    let t:=v3_4.res.toState s
    Steps signImage (i3_4.toState s 0x2144#64) 42 42 t ∧ t.pc=0x2188#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (start+4) 3 := by
  refine ⟨v3_4_steps s (v3_4_safe s (reg ▸ allocated true start 16 al room)),(v3_4_exit s).1,(v3_4_exit s).2,?_⟩
  rw [value_3_4_22,value_3_4_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed true ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 1=packed true ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled true (start+4) 3 (by decide)
theorem actual_4_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x26=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor true) :
    let t:=v4_0.res.toState s
    Steps signImage (i4_0.toState s 0x2144#64) 54 54 t ∧ t.pc=0x2188#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (start+0) 4 := by
  refine ⟨v4_0_steps s (v4_0_safe s (reg ▸ allocated true start 16 al room)),(v4_0_exit s).1,(v4_0_exit s).2,?_⟩
  rw [value_4_0_22,value_4_0_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed true ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed true ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 1=packed true ((start+0)+4*3) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled true (start+0) 4 (by decide)
theorem actual_4_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x26=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+20≤sizeFor true) :
    let t:=v4_4.res.toState s
    Steps signImage (i4_4.toState s 0x2144#64) 54 54 t ∧ t.pc=0x2188#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (start+4) 4 := by
  refine ⟨v4_4_steps s (v4_4_safe s (reg ▸ allocated true start 20 al room)),(v4_4_exit s).1,(v4_4_exit s).2,?_⟩
  rw [value_4_4_22,value_4_4_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed true ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 1=packed true ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x26 + 16#64)) 0=packed true ((start+4)+4*3) 32 := by
    have b:=rom.backing start 16 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled true (start+4) 4 (by decide)
#print axioms actual_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Run
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Entry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Run ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def frame (r : Reg) := r≠.x1 ∧ r≠.x5 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x22 ∧ r≠.x24 ∧ r≠.x25 ∧ r≠.x26
def holds (s : MachineState) (n i : Nat) := s.pc=0x2144#64 ∧
  s.getReg .x25=0 ∧ s.getReg .x27=BitVec.ofNat 64 (32*n) ∧
  s.getReg .x22=0 ∧ s.getReg .x24=0 ∧ s.getReg .x26=baseFor true+BitVec.ofNat 64 i
def backs (s : MachineState) (off : Nat) :=
  s.setReg .x26 (s.getReg .x26-BitVec.ofNat 64 off)
theorem backs_rom (s : MachineState) (d : Nat) (rom : Loaded true s) : Loaded true (backs s d) := rom

theorem entry_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0)) :
    i1_0.toState (backs s 0) 0x2144#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(0 : Word))+(0 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+4≤sizeFor true) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc=0x2188#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (base+0) 1 := by
  have r : (backs s 0).getReg .x26=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x26-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_1_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_1_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x27 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4)) :
    i1_4.toState (backs s 4) 0x2144#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(4 : Word))+(4 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+8≤sizeFor true) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc=0x2188#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (base+4) 1 := by
  have r : (backs s 4).getReg .x26=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x26-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_1_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_1_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x27 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0)) :
    i2_0.toState (backs s 0) 0x2144#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(0 : Word))+(0 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+8≤sizeFor true) :
    ∃ t, Steps signImage s 30 30 t ∧ t.pc=0x2188#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (base+0) 2 := by
  have r : (backs s 0).getReg .x26=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x26-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_2_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_2_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x27 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4)) :
    i2_4.toState (backs s 4) 0x2144#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(4 : Word))+(4 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+12≤sizeFor true) :
    ∃ t, Steps signImage s 30 30 t ∧ t.pc=0x2188#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (base+4) 2 := by
  have r : (backs s 4).getReg .x26=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x26-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_2_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_2_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x27 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0)) :
    i3_0.toState (backs s 0) 0x2144#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(0 : Word))+(0 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+12≤sizeFor true) :
    ∃ t, Steps signImage s 42 42 t ∧ t.pc=0x2188#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (base+0) 3 := by
  have r : (backs s 0).getReg .x26=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x26-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_3_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_3_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x27 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4)) :
    i3_4.toState (backs s 4) 0x2144#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(4 : Word))+(4 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+16≤sizeFor true) :
    ∃ t, Steps signImage s 42 42 t ∧ t.pc=0x2188#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (base+4) 3 := by
  have r : (backs s 4).getReg .x26=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x26-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_3_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_3_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x27 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0)) :
    i4_0.toState (backs s 0) 0x2144#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(0 : Word))+(0 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+16≤sizeFor true) :
    ∃ t, Steps signImage s 54 54 t ∧ t.pc=0x2188#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (base+0) 4 := by
  have r : (backs s 0).getReg .x26=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x26-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_4_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_4_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x27 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4)) :
    i4_4.toState (backs s 4) 0x2144#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(4 : Word))+(4 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+20≤sizeFor true) :
    ∃ t, Steps signImage s 54 54 t ∧ t.pc=0x2188#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) (base+4) 4 := by
  have r : (backs s 4).getReg .x26=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x26-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_4_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_4_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x27 => exact h.2.2.1.symm
  all_goals rfl

#print axioms physical_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Entry
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimb1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Entry ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
theorem run (s : MachineState) (n offset : Nat) (rom : Loaded true s) (h : holds s n offset)
    (loWidth : 0<n) (hiWidth : n≤4) (aligned : offset%4=0) (room : offset+4*n≤sizeFor true) :
    ∃ (cost : Nat) (t : MachineState), cost ≤ 54 ∧ Steps signImage s cost cost t ∧ t.pc=8584#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor true) offset n := by
  let base:=8*(offset/8)
  have align : base%8=0 := by unfold base; omega
  have off : offset=base+0 ∨ offset=base+4 := by unfold base; omega
  have width : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases width with rfl|rfl|rfl|rfl
  · rcases off with of0|of4
    · have hp : holds s 1 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_1_0 s base hp rom align (by omega)
      exact ⟨15,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 1 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_1_4 s base hp rom align (by omega)
      exact ⟨15,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 2 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_2_0 s base hp rom align (by omega)
      exact ⟨30,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 2 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_2_4 s base hp rom align (by omega)
      exact ⟨30,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 3 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_3_0 s base hp rom align (by omega)
      exact ⟨42,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 3 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_3_4 s base hp rom align (by omega)
      exact ⟨42,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 4 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_4_0 s base hp rom align (by omega)
      exact ⟨54,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 4 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_4_4 s base hp rom align (by omega)
      exact ⟨54,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimb1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCell1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
def addressFrame (r : Reg) := r≠.x5 ∧ r≠.x14 ∧ r≠.x22 ∧ r≠.x24 ∧ r≠.x25 ∧ r≠.x26 ∧ r≠.x27
def frame (r : Reg) := addressFrame r ∧ SignLimbs1Entry.frame r
private theorem preserve (s : MachineState) (r : Reg) (f : addressFrame r) :
    (SignAddress1.block.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [addressFrame] at f <;> rfl

/-- Fetch and assemble the selected CDF cell using the actual load instructions. -/
theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded true s)
    (pc : s.pc = 8440#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header true x)
    (cells : Cells true x) (desc : s.getReg .x9=dataAddr true (rowAddr true x.id))
    (base : s.getReg .x28=baseFor true)
    (ix : s.getReg .x26=BitVec.ofNat 64 index) (wd : s.getReg .x27=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    ∃ (n c : Nat) (t : MachineState), n≤65 ∧ c≤68 ∧ Steps signImage s n c t ∧ t.pc=8584#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=x.t.raw index := by
  let u:=SignAddress1.block.res.toState s
  obtain ⟨a,pcU,memU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩:=SignAddress1.run s x index rom pc rid safe header desc base ix wd limit
  have init : SignLimbs1Entry.holds u x.width (x.offset+4*x.width*index) := ⟨pcU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩
  have sl:=row_slot (op:=true) x safe index limit
  obtain ⟨c,t,cap,b,pcT,memT,regs,val⟩:=SignLimb1.run u _ _ (rom.mem_eq memU) init safe.2.2.1 safe.2.2.2.1 sl.1 sl.2
  refine ⟨11+c,14+c,t,by omega,by omega,a.trans b,pcT,fun k=>(memT k).trans (memU k),?_,?_⟩
  · intro r hr
    exact (regs r hr.2).trans (preserve s r hr.1)
  · exact val.trans (cells ⟨index,by omega⟩)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCell1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Run
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Values ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Safe ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem actual_1_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x21=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+4≤sizeFor true) :
    let t:=v1_0.res.toState s
    Steps signImage (i1_0.toState s 0x21f4#64) 15 15 t ∧ t.pc=0x222c#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (start+0) 1 := by
  refine ⟨v1_0_steps s (v1_0_safe s (reg ▸ allocated true start 4 al room)),(v1_0_exit s).1,(v1_0_exit s).2,?_⟩
  rw [value_1_0_9,value_1_0_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled true (start+0) 1 (by decide)
theorem actual_1_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x21=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor true) :
    let t:=v1_4.res.toState s
    Steps signImage (i1_4.toState s 0x21f4#64) 15 15 t ∧ t.pc=0x222c#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (start+4) 1 := by
  refine ⟨v1_4_steps s (v1_4_safe s (reg ▸ allocated true start 8 al room)),(v1_4_exit s).1,(v1_4_exit s).2,?_⟩
  rw [value_1_4_9,value_1_4_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled true (start+4) 1 (by decide)
theorem actual_2_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x21=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor true) :
    let t:=v2_0.res.toState s
    Steps signImage (i2_0.toState s 0x21f4#64) 30 30 t ∧ t.pc=0x222c#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (start+0) 2 := by
  refine ⟨v2_0_steps s (v2_0_safe s (reg ▸ allocated true start 8 al room)),(v2_0_exit s).1,(v2_0_exit s).2,?_⟩
  rw [value_2_0_9,value_2_0_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed true ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled true (start+0) 2 (by decide)
theorem actual_2_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x21=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor true) :
    let t:=v2_4.res.toState s
    Steps signImage (i2_4.toState s 0x21f4#64) 30 30 t ∧ t.pc=0x222c#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (start+4) 2 := by
  refine ⟨v2_4_steps s (v2_4_safe s (reg ▸ allocated true start 12 al room)),(v2_4_exit s).1,(v2_4_exit s).2,?_⟩
  rw [value_2_4_9,value_2_4_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed true ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled true (start+4) 2 (by decide)
theorem actual_3_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x21=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor true) :
    let t:=v3_0.res.toState s
    Steps signImage (i3_0.toState s 0x21f4#64) 42 42 t ∧ t.pc=0x222c#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (start+0) 3 := by
  refine ⟨v3_0_steps s (v3_0_safe s (reg ▸ allocated true start 12 al room)),(v3_0_exit s).1,(v3_0_exit s).2,?_⟩
  rw [value_3_0_9,value_3_0_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed true ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed true ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled true (start+0) 3 (by decide)
theorem actual_3_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x21=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor true) :
    let t:=v3_4.res.toState s
    Steps signImage (i3_4.toState s 0x21f4#64) 42 42 t ∧ t.pc=0x222c#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (start+4) 3 := by
  refine ⟨v3_4_steps s (v3_4_safe s (reg ▸ allocated true start 16 al room)),(v3_4_exit s).1,(v3_4_exit s).2,?_⟩
  rw [value_3_4_9,value_3_4_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed true ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 1=packed true ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled true (start+4) 3 (by decide)
theorem actual_4_0 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x21=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor true) :
    let t:=v4_0.res.toState s
    Steps signImage (i4_0.toState s 0x21f4#64) 54 54 t ∧ t.pc=0x222c#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (start+0) 4 := by
  refine ⟨v4_0_steps s (v4_0_safe s (reg ▸ allocated true start 16 al room)),(v4_0_exit s).1,(v4_0_exit s).2,?_⟩
  rw [value_4_0_9,value_4_0_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 0=packed true ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed true ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed true ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 1=packed true ((start+0)+4*3) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled true (start+0) 4 (by decide)
theorem actual_4_4 (s : MachineState) (start : Nat) (rom : Loaded true s)
    (reg : s.getReg .x21=baseFor true+BitVec.ofNat 64 start) (al : start%8=0) (room : start+20≤sizeFor true) :
    let t:=v4_4.res.toState s
    Steps signImage (i4_4.toState s 0x21f4#64) 54 54 t ∧ t.pc=0x222c#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (start+4) 4 := by
  refine ⟨v4_4_steps s (v4_4_safe s (reg ▸ allocated true start 20 al room)),(v4_4_exit s).1,(v4_4_exit s).2,?_⟩
  rw [value_4_4_9,value_4_4_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed true ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed true ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 1=packed true ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x21 + 16#64)) 0=packed true ((start+4)+4*3) 32 := by
    have b:=rom.backing start 16 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled true (start+4) 4 (by decide)
#print axioms actual_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Run
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Entry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Run ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def frame (r : Reg) := r≠.x5 ∧ r≠.x9 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x19 ∧ r≠.x20 ∧ r≠.x21 ∧ r≠.x23
def holds (s : MachineState) (n i : Nat) := s.pc=0x21f4#64 ∧
  s.getReg .x20=0 ∧ s.getReg .x22=BitVec.ofNat 64 (32*n) ∧
  s.getReg .x9=0 ∧ s.getReg .x19=0 ∧ s.getReg .x21=baseFor true+BitVec.ofNat 64 i
def backs (s : MachineState) (off : Nat) :=
  s.setReg .x21 (s.getReg .x21-BitVec.ofNat 64 off)
theorem backs_rom (s : MachineState) (d : Nat) (rom : Loaded true s) : Loaded true (backs s d) := rom

theorem entry_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0)) :
    i1_0.toState (backs s 0) 0x21f4#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(0 : Word))+(0 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+4≤sizeFor true) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc=0x222c#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (base+0) 1 := by
  have r : (backs s 0).getReg .x21=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x21-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_1_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_1_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x22 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4)) :
    i1_4.toState (backs s 4) 0x21f4#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(4 : Word))+(4 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+8≤sizeFor true) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc=0x222c#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (base+4) 1 := by
  have r : (backs s 4).getReg .x21=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x21-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_1_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_1_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x22 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0)) :
    i2_0.toState (backs s 0) 0x21f4#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(0 : Word))+(0 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+8≤sizeFor true) :
    ∃ t, Steps signImage s 30 30 t ∧ t.pc=0x222c#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (base+0) 2 := by
  have r : (backs s 0).getReg .x21=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x21-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_2_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_2_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x22 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4)) :
    i2_4.toState (backs s 4) 0x21f4#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(4 : Word))+(4 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+12≤sizeFor true) :
    ∃ t, Steps signImage s 30 30 t ∧ t.pc=0x222c#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (base+4) 2 := by
  have r : (backs s 4).getReg .x21=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x21-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_2_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_2_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x22 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0)) :
    i3_0.toState (backs s 0) 0x21f4#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(0 : Word))+(0 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+12≤sizeFor true) :
    ∃ t, Steps signImage s 42 42 t ∧ t.pc=0x222c#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (base+0) 3 := by
  have r : (backs s 0).getReg .x21=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x21-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_3_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_3_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x22 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4)) :
    i3_4.toState (backs s 4) 0x21f4#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(4 : Word))+(4 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+16≤sizeFor true) :
    ∃ t, Steps signImage s 42 42 t ∧ t.pc=0x222c#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (base+4) 3 := by
  have r : (backs s 4).getReg .x21=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x21-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_3_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_3_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x22 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0)) :
    i4_0.toState (backs s 0) 0x21f4#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(0 : Word))+(0 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0))
    (rom : Loaded true s) (al : base%8=0) (room : base+16≤sizeFor true) :
    ∃ t, Steps signImage s 54 54 t ∧ t.pc=0x222c#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (base+0) 4 := by
  have r : (backs s 0).getReg .x21=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x21-BitVec.ofNat 64 0=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_4_0 (backs s 0) base (backs_rom _ _ rom) r al room
  rw [entry_4_0 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x22 => exact h.2.2.1.symm
  all_goals rfl

theorem entry_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4)) :
    i4_4.toState (backs s 4) 0x21f4#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(4 : Word))+(4 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4))
    (rom : Loaded true s) (al : base%8=0) (room : base+20≤sizeFor true) :
    ∃ t, Steps signImage s 54 54 t ∧ t.pc=0x222c#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) (base+4) 4 := by
  have r : (backs s 4).getReg .x21=baseFor true+BitVec.ofNat 64 base := by
    change s.getReg .x21-BitVec.ofNat 64 4=_
    rw [h.2.2.2.2.2,←sum_addr]
    exact BitVec.add_sub_cancel ..
  obtain ⟨steps,pc,mem,pair⟩:=actual_4_4 (backs s 4) base (backs_rom _ _ rom) r al room
  rw [entry_4_4 s base h] at steps
  refine ⟨_,steps,pc,mem,?_,pair⟩
  intro reg fr
  cases reg <;> simp only [frame, ne_eq, not_true_eq_false, not_false_eq_true, and_true, false_and, and_false, true_and, reduceCtorEq] at fr
  case x22 => exact h.2.2.1.symm
  all_goals rfl

#print axioms physical_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Entry
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimb2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Entry ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
theorem run (s : MachineState) (n offset : Nat) (rom : Loaded true s) (h : holds s n offset)
    (loWidth : 0<n) (hiWidth : n≤4) (aligned : offset%4=0) (room : offset+4*n≤sizeFor true) :
    ∃ (cost : Nat) (t : MachineState), cost ≤ 54 ∧ Steps signImage s cost cost t ∧ t.pc=8748#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor true) offset n := by
  let base:=8*(offset/8)
  have align : base%8=0 := by unfold base; omega
  have off : offset=base+0 ∨ offset=base+4 := by unfold base; omega
  have width : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases width with rfl|rfl|rfl|rfl
  · rcases off with of0|of4
    · have hp : holds s 1 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_1_0 s base hp rom align (by omega)
      exact ⟨15,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 1 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_1_4 s base hp rom align (by omega)
      exact ⟨15,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 2 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_2_0 s base hp rom align (by omega)
      exact ⟨30,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 2 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_2_4 s base hp rom align (by omega)
      exact ⟨30,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 3 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_3_0 s base hp rom align (by omega)
      exact ⟨42,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 3 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_3_4 s base hp rom align (by omega)
      exact ⟨42,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
  · rcases off with of0|of4
    · have hp : holds s 4 (base+0) := of0 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_4_0 s base hp rom align (by omega)
      exact ⟨54,t,by decide,st,pc,mem,regs,of0.symm ▸ result⟩
    · have hp : holds s 4 (base+4) := of4 ▸ h
      obtain ⟨t,st,pc,mem,regs,result⟩:=physical_4_4 s base hp rom align (by omega)
      exact ⟨54,t,by decide,st,pc,mem,regs,of4.symm ▸ result⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimb2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCell2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
def addressFrame (r : Reg) := r≠.x9 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x19 ∧ r≠.x20 ∧ r≠.x21 ∧ r≠.x22
def frame (r : Reg) := addressFrame r ∧ SignLimbs2Entry.frame r
private theorem preserve (s : MachineState) (r : Reg) (f : addressFrame r) :
    (SignAddress2.block.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [addressFrame] at f <;> rfl

/-- Fetch and assemble the selected CDF cell using the actual load instructions. -/
theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded true s)
    (pc : s.pc = 8336#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header true x)
    (cells : Cells true x) (desc : s.getReg .x9=dataAddr true (rowAddr true x.id))
    (base : s.getReg .x28=baseFor true)
    (ix : s.getReg .x21=BitVec.ofNat 64 index) (wd : s.getReg .x22=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    ∃ (n c : Nat) (t : MachineState), n≤65 ∧ c≤68 ∧ Steps signImage s n c t ∧ t.pc=8748#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=x.t.raw index := by
  let u:=SignAddress2.block.res.toState s
  obtain ⟨a,pcU,memU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩:=SignAddress2.run s x index rom pc rid safe header desc base ix wd limit
  have init : SignLimbs2Entry.holds u x.width (x.offset+4*x.width*index) := ⟨pcU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩
  have sl:=row_slot (op:=true) x safe index limit
  obtain ⟨c,t,cap,b,pcT,memT,regs,val⟩:=SignLimb2.run u _ _ (rom.mem_eq memU) init safe.2.2.1 safe.2.2.2.1 sl.1 sl.2
  refine ⟨11+c,14+c,t,by omega,by omega,a.trans b,pcT,fun k=>(memT k).trans (memU k),?_,?_⟩
  · intro r hr
    exact (regs r hr.2).trans (preserve s r hr.1)
  · exact val.trans (cells ⟨index,by omega⟩)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCell2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRestore
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def code : List (BitVec 32) := [0x07813083#32,0x07013403#32,0x06813483#32,0x06013903#32,0x05813983#32,0x05013a03#32,0x04813a83#32,0x04013b03#32,0x03813b83#32,0x03013c03#32,0x02813c83#32,0x02013d03#32,0x01813d83#32,0x08010113#32,0x00008067#32]
theorem located : CodeAt signImage 8796#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1175 code (by decide) (by decide +kernel)
shrincs_block restore := symRun {noAlias:=true} code 8796#64 16
theorem run (s entry : MachineState) (sp buf : Word) (len : Nat) (p : s.pc = 8796#64)
    (stk : s.getReg .x2=sp) (base : OutputBuffer true sp buf len) (saved : Saved entry s sp)
    (link : (entry.getReg .x1 &&& ~~~1#64)=entry.getReg .x1) (spOut : sp+128=entry.getReg .x2) :
    let t:=restore.res.toState s
    Steps signImage s 15 15 t ∧ t.pc=entry.getReg .x1 ∧ t.getReg .x2=entry.getReg .x2 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧
      (∀ i : Fin 13,t.getReg (savedReg i)=entry.getReg (savedReg i)) := by
  have ok : restore.res.obligs s := by
    simp only [Result.obligs,restore.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk]
    exact ⟨(base.stack_at 24 (by decide) (by decide)).1, (base.stack_at 32 (by decide) (by decide)).1, (base.stack_at 40 (by decide) (by decide)).1, (base.stack_at 48 (by decide) (by decide)).1, (base.stack_at 56 (by decide) (by decide)).1, (base.stack_at 64 (by decide) (by decide)).1, (base.stack_at 72 (by decide) (by decide)).1, (base.stack_at 80 (by decide) (by decide)).1, (base.stack_at 88 (by decide) (by decide)).1, (base.stack_at 96 (by decide) (by decide)).1, (base.stack_at 104 (by decide) (by decide)).1, (base.stack_at 112 (by decide) (by decide)).1, (base.stack_at 120 (by decide) (by decide)).1⟩
  have a:=symRun_sound restore located s p ok
  have ret := saved 0
  change s.getMem (sp+120)=entry.getReg .x1 at ret
  refine ⟨a,?_,?_,fun _=>rfl,rfl,rfl,?_⟩
  · change (s.getMem (s.getReg .x2+120) &&& ~~~1#64)=_
    rw [stk,ret,link]
  · change s.getReg .x2+128=_;rw [stk,spOut]
  · intro i
    fin_cases i
    · change s.getMem (s.getReg .x2+120)=entry.getReg .x1;rw [stk];exact saved 0
    · change s.getMem (s.getReg .x2+112)=entry.getReg .x8;rw [stk];exact saved 1
    · change s.getMem (s.getReg .x2+104)=entry.getReg .x9;rw [stk];exact saved 2
    · change s.getMem (s.getReg .x2+96)=entry.getReg .x18;rw [stk];exact saved 3
    · change s.getMem (s.getReg .x2+88)=entry.getReg .x19;rw [stk];exact saved 4
    · change s.getMem (s.getReg .x2+80)=entry.getReg .x20;rw [stk];exact saved 5
    · change s.getMem (s.getReg .x2+72)=entry.getReg .x21;rw [stk];exact saved 6
    · change s.getMem (s.getReg .x2+64)=entry.getReg .x22;rw [stk];exact saved 7
    · change s.getMem (s.getReg .x2+56)=entry.getReg .x23;rw [stk];exact saved 8
    · change s.getMem (s.getReg .x2+48)=entry.getReg .x24;rw [stk];exact saved 9
    · change s.getMem (s.getReg .x2+40)=entry.getReg .x25;rw [stk];exact saved 10
    · change s.getMem (s.getReg .x2+32)=entry.getReg .x26;rw [stk];exact saved 11
    · change s.getMem (s.getReg .x2+24)=entry.getReg .x27;rw [stk];exact saved 12
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRestore
end
