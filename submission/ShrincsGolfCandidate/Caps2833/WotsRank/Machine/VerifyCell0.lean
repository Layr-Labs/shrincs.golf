import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyAddress0
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.PrefixMath
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Values
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbFrame
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.BranchTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCell0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
def addressFrame (r : Reg) := r≠.x5 ∧ r≠.x8 ∧ r≠.x14 ∧ r≠.x19 ∧ r≠.x20 ∧ r≠.x21 ∧ r≠.x31
def frame (r : Reg) := addressFrame r ∧ VerifyLimbs0Entry.frame r
private theorem preserve (s : MachineState) (r : Reg) (f : addressFrame r) :
    (VerifyAddress0.block.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [addressFrame] at f <;> rfl

/-- Fetch and assemble the selected CDF cell using the actual load instructions. -/
theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded false s)
    (pc : s.pc = 4460#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header false x)
    (cells : Cells false x) (desc : s.getReg .x9=dataAddr false (rowAddr false x.id))
    (base : s.getReg .x28=baseFor false)
    (ix : s.getReg .x20=BitVec.ofNat 64 index) (wd : s.getReg .x21=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    ∃ (n c : Nat) (t : MachineState), n≤65 ∧ c≤68 ∧ Steps verifyImage s n c t ∧ t.pc=4604#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=x.t.raw index := by
  let u:=VerifyAddress0.block.res.toState s
  obtain ⟨a,pcU,memU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩:=VerifyAddress0.run s x index rom pc rid safe header desc base ix wd limit
  have init : VerifyLimbs0Entry.holds u x.width (x.offset+4*x.width*index) := ⟨pcU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩
  have sl:=row_slot (op:=false) x safe index limit
  obtain ⟨c,t,cap,b,pcT,memT,regs,val⟩:=VerifyLimb0.run u _ _ (rom.mem_eq memU) init safe.2.2.1 safe.2.2.2.1 sl.1 sl.2
  refine ⟨11+c,14+c,t,by omega,by omega,a.trans b,pcT,fun k=>(memT k).trans (memU k),?_,?_⟩
  · intro r hr
    exact (regs r hr.2).trans (preserve s r hr.1)
  · exact val.trans (cells ⟨index,by omega⟩)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCell0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Run
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Values ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Safe ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem actual_1_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x26=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+4≤sizeFor false) :
    let t:=v1_0.res.toState s
    Steps verifyImage (i1_0.toState s 0x1310#64) 15 15 t ∧ t.pc=0x1354#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (start+0) 1 := by
  refine ⟨v1_0_steps s (v1_0_safe s (reg ▸ allocated false start 4 al room)),(v1_0_exit s).1,(v1_0_exit s).2,?_⟩
  rw [value_1_0_22,value_1_0_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled false (start+0) 1 (by decide)
theorem actual_1_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x26=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor false) :
    let t:=v1_4.res.toState s
    Steps verifyImage (i1_4.toState s 0x1310#64) 15 15 t ∧ t.pc=0x1354#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (start+4) 1 := by
  refine ⟨v1_4_steps s (v1_4_safe s (reg ▸ allocated false start 8 al room)),(v1_4_exit s).1,(v1_4_exit s).2,?_⟩
  rw [value_1_4_22,value_1_4_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled false (start+4) 1 (by decide)
theorem actual_2_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x26=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor false) :
    let t:=v2_0.res.toState s
    Steps verifyImage (i2_0.toState s 0x1310#64) 30 30 t ∧ t.pc=0x1354#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (start+0) 2 := by
  refine ⟨v2_0_steps s (v2_0_safe s (reg ▸ allocated false start 8 al room)),(v2_0_exit s).1,(v2_0_exit s).2,?_⟩
  rw [value_2_0_22,value_2_0_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed false ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled false (start+0) 2 (by decide)
theorem actual_2_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x26=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor false) :
    let t:=v2_4.res.toState s
    Steps verifyImage (i2_4.toState s 0x1310#64) 30 30 t ∧ t.pc=0x1354#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (start+4) 2 := by
  refine ⟨v2_4_steps s (v2_4_safe s (reg ▸ allocated false start 12 al room)),(v2_4_exit s).1,(v2_4_exit s).2,?_⟩
  rw [value_2_4_22,value_2_4_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed false ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled false (start+4) 2 (by decide)
theorem actual_3_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x26=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor false) :
    let t:=v3_0.res.toState s
    Steps verifyImage (i3_0.toState s 0x1310#64) 42 42 t ∧ t.pc=0x1354#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (start+0) 3 := by
  refine ⟨v3_0_steps s (v3_0_safe s (reg ▸ allocated false start 12 al room)),(v3_0_exit s).1,(v3_0_exit s).2,?_⟩
  rw [value_3_0_22,value_3_0_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed false ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed false ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled false (start+0) 3 (by decide)
theorem actual_3_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x26=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor false) :
    let t:=v3_4.res.toState s
    Steps verifyImage (i3_4.toState s 0x1310#64) 42 42 t ∧ t.pc=0x1354#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (start+4) 3 := by
  refine ⟨v3_4_steps s (v3_4_safe s (reg ▸ allocated false start 16 al room)),(v3_4_exit s).1,(v3_4_exit s).2,?_⟩
  rw [value_3_4_22,value_3_4_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed false ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 1=packed false ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled false (start+4) 3 (by decide)
theorem actual_4_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x26=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor false) :
    let t:=v4_0.res.toState s
    Steps verifyImage (i4_0.toState s 0x1310#64) 54 54 t ∧ t.pc=0x1354#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (start+0) 4 := by
  refine ⟨v4_0_steps s (v4_0_safe s (reg ▸ allocated false start 16 al room)),(v4_0_exit s).1,(v4_0_exit s).2,?_⟩
  rw [value_4_0_22,value_4_0_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed false ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed false ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 1=packed false ((start+0)+4*3) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled false (start+0) 4 (by decide)
theorem actual_4_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x26=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+20≤sizeFor false) :
    let t:=v4_4.res.toState s
    Steps verifyImage (i4_4.toState s 0x1310#64) 54 54 t ∧ t.pc=0x1354#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (start+4) 4 := by
  refine ⟨v4_4_steps s (v4_4_safe s (reg ▸ allocated false start 20 al room)),(v4_4_exit s).1,(v4_4_exit s).2,?_⟩
  rw [value_4_4_22,value_4_4_24]
  have h0 : extractWord32 (s.getMem (s.getReg .x26)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0=packed false ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 1=packed false ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x26 + 16#64)) 0=packed false ((start+4)+4*3) 32 := by
    have b:=rom.backing start 16 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled false (start+4) 4 (by decide)
#print axioms actual_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Run
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Entry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Run ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def frame (r : Reg) := r≠.x1 ∧ r≠.x5 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x22 ∧ r≠.x24 ∧ r≠.x25 ∧ r≠.x26
def holds (s : MachineState) (n i : Nat) := s.pc=0x1310#64 ∧
  s.getReg .x25=0 ∧ s.getReg .x27=BitVec.ofNat 64 (32*n) ∧
  s.getReg .x22=0 ∧ s.getReg .x24=0 ∧ s.getReg .x26=baseFor false+BitVec.ofNat 64 i
def backs (s : MachineState) (off : Nat) :=
  s.setReg .x26 (s.getReg .x26-BitVec.ofNat 64 off)
theorem backs_rom (s : MachineState) (d : Nat) (rom : Loaded false s) : Loaded false (backs s d) := rom

theorem entry_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0)) :
    i1_0.toState (backs s 0) 0x1310#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(0 : Word))+(0 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+4≤sizeFor false) :
    ∃ t, Steps verifyImage s 15 15 t ∧ t.pc=0x1354#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (base+0) 1 := by
  have r : (backs s 0).getReg .x26=baseFor false+BitVec.ofNat 64 base := by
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
    i1_4.toState (backs s 4) 0x1310#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(4 : Word))+(4 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+8≤sizeFor false) :
    ∃ t, Steps verifyImage s 15 15 t ∧ t.pc=0x1354#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (base+4) 1 := by
  have r : (backs s 4).getReg .x26=baseFor false+BitVec.ofNat 64 base := by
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
    i2_0.toState (backs s 0) 0x1310#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(0 : Word))+(0 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+8≤sizeFor false) :
    ∃ t, Steps verifyImage s 30 30 t ∧ t.pc=0x1354#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (base+0) 2 := by
  have r : (backs s 0).getReg .x26=baseFor false+BitVec.ofNat 64 base := by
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
    i2_4.toState (backs s 4) 0x1310#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(4 : Word))+(4 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+12≤sizeFor false) :
    ∃ t, Steps verifyImage s 30 30 t ∧ t.pc=0x1354#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (base+4) 2 := by
  have r : (backs s 4).getReg .x26=baseFor false+BitVec.ofNat 64 base := by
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
    i3_0.toState (backs s 0) 0x1310#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(0 : Word))+(0 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+12≤sizeFor false) :
    ∃ t, Steps verifyImage s 42 42 t ∧ t.pc=0x1354#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (base+0) 3 := by
  have r : (backs s 0).getReg .x26=baseFor false+BitVec.ofNat 64 base := by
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
    i3_4.toState (backs s 4) 0x1310#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(4 : Word))+(4 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+16≤sizeFor false) :
    ∃ t, Steps verifyImage s 42 42 t ∧ t.pc=0x1354#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (base+4) 3 := by
  have r : (backs s 4).getReg .x26=baseFor false+BitVec.ofNat 64 base := by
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
    i4_0.toState (backs s 0) 0x1310#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(0 : Word))+(0 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+16≤sizeFor false) :
    ∃ t, Steps verifyImage s 54 54 t ∧ t.pc=0x1354#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (base+0) 4 := by
  have r : (backs s 0).getReg .x26=baseFor false+BitVec.ofNat 64 base := by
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
    i4_4.toState (backs s 4) 0x1310#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x26-(4 : Word))+(4 : Word)=s.getReg .x26; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x26-(0 : Word))=s.getReg .x26; simp)
  · exact pc.symm

theorem physical_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+20≤sizeFor false) :
    ∃ t, Steps verifyImage s 54 54 t ∧ t.pc=0x1354#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) (base+4) 4 := by
  have r : (backs s 4).getReg .x26=baseFor false+BitVec.ofNat 64 base := by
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Entry
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimb1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Entry ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
theorem run (s : MachineState) (n offset : Nat) (rom : Loaded false s) (h : holds s n offset)
    (loWidth : 0<n) (hiWidth : n≤4) (aligned : offset%4=0) (room : offset+4*n≤sizeFor false) :
    ∃ (cost : Nat) (t : MachineState), cost ≤ 54 ∧ Steps verifyImage s cost cost t ∧ t.pc=4948#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readValue (chunkFor false) offset n := by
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimb1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCell1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
def addressFrame (r : Reg) := r≠.x5 ∧ r≠.x14 ∧ r≠.x22 ∧ r≠.x24 ∧ r≠.x25 ∧ r≠.x26 ∧ r≠.x27
def frame (r : Reg) := addressFrame r ∧ VerifyLimbs1Entry.frame r
private theorem preserve (s : MachineState) (r : Reg) (f : addressFrame r) :
    (VerifyAddress1.block.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [addressFrame] at f <;> rfl

/-- Fetch and assemble the selected CDF cell using the actual load instructions. -/
theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded false s)
    (pc : s.pc = 4804#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header false x)
    (cells : Cells false x) (desc : s.getReg .x9=dataAddr false (rowAddr false x.id))
    (base : s.getReg .x28=baseFor false)
    (ix : s.getReg .x26=BitVec.ofNat 64 index) (wd : s.getReg .x27=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    ∃ (n c : Nat) (t : MachineState), n≤65 ∧ c≤68 ∧ Steps verifyImage s n c t ∧ t.pc=4948#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=x.t.raw index := by
  let u:=VerifyAddress1.block.res.toState s
  obtain ⟨a,pcU,memU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩:=VerifyAddress1.run s x index rom pc rid safe header desc base ix wd limit
  have init : VerifyLimbs1Entry.holds u x.width (x.offset+4*x.width*index) := ⟨pcU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩
  have sl:=row_slot (op:=false) x safe index limit
  obtain ⟨c,t,cap,b,pcT,memT,regs,val⟩:=VerifyLimb1.run u _ _ (rom.mem_eq memU) init safe.2.2.1 safe.2.2.2.1 sl.1 sl.2
  refine ⟨11+c,14+c,t,by omega,by omega,a.trans b,pcT,fun k=>(memT k).trans (memU k),?_,?_⟩
  · intro r hr
    exact (regs r hr.2).trans (preserve s r hr.1)
  · exact val.trans (cells ⟨index,by omega⟩)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCell1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Run
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Values ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Safe ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem actual_1_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x21=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+4≤sizeFor false) :
    let t:=v1_0.res.toState s
    Steps verifyImage (i1_0.toState s 0x13c0#64) 15 15 t ∧ t.pc=0x13f8#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (start+0) 1 := by
  refine ⟨v1_0_steps s (v1_0_safe s (reg ▸ allocated false start 4 al room)),(v1_0_exit s).1,(v1_0_exit s).2,?_⟩
  rw [value_1_0_9,value_1_0_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled false (start+0) 1 (by decide)
theorem actual_1_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x21=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor false) :
    let t:=v1_4.res.toState s
    Steps verifyImage (i1_4.toState s 0x13c0#64) 15 15 t ∧ t.pc=0x13f8#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (start+4) 1 := by
  refine ⟨v1_4_steps s (v1_4_safe s (reg ▸ allocated false start 8 al room)),(v1_4_exit s).1,(v1_4_exit s).2,?_⟩
  rw [value_1_4_9,value_1_4_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0]
  exact reassembled false (start+4) 1 (by decide)
theorem actual_2_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x21=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+8≤sizeFor false) :
    let t:=v2_0.res.toState s
    Steps verifyImage (i2_0.toState s 0x13c0#64) 30 30 t ∧ t.pc=0x13f8#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (start+0) 2 := by
  refine ⟨v2_0_steps s (v2_0_safe s (reg ▸ allocated false start 8 al room)),(v2_0_exit s).1,(v2_0_exit s).2,?_⟩
  rw [value_2_0_9,value_2_0_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed false ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled false (start+0) 2 (by decide)
theorem actual_2_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x21=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor false) :
    let t:=v2_4.res.toState s
    Steps verifyImage (i2_4.toState s 0x13c0#64) 30 30 t ∧ t.pc=0x13f8#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (start+4) 2 := by
  refine ⟨v2_4_steps s (v2_4_safe s (reg ▸ allocated false start 12 al room)),(v2_4_exit s).1,(v2_4_exit s).2,?_⟩
  rw [value_2_4_9,value_2_4_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed false ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1]
  exact reassembled false (start+4) 2 (by decide)
theorem actual_3_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x21=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+12≤sizeFor false) :
    let t:=v3_0.res.toState s
    Steps verifyImage (i3_0.toState s 0x13c0#64) 42 42 t ∧ t.pc=0x13f8#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (start+0) 3 := by
  refine ⟨v3_0_steps s (v3_0_safe s (reg ▸ allocated false start 12 al room)),(v3_0_exit s).1,(v3_0_exit s).2,?_⟩
  rw [value_3_0_9,value_3_0_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed false ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed false ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled false (start+0) 3 (by decide)
theorem actual_3_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x21=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor false) :
    let t:=v3_4.res.toState s
    Steps verifyImage (i3_4.toState s 0x13c0#64) 42 42 t ∧ t.pc=0x13f8#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (start+4) 3 := by
  refine ⟨v3_4_steps s (v3_4_safe s (reg ▸ allocated false start 16 al room)),(v3_4_exit s).1,(v3_4_exit s).2,?_⟩
  rw [value_3_4_9,value_3_4_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed false ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 1=packed false ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2]
  exact reassembled false (start+4) 3 (by decide)
theorem actual_4_0 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x21=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+16≤sizeFor false) :
    let t:=v4_0.res.toState s
    Steps verifyImage (i4_0.toState s 0x13c0#64) 54 54 t ∧ t.pc=0x13f8#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (start+0) 4 := by
  refine ⟨v4_0_steps s (v4_0_safe s (reg ▸ allocated false start 16 al room)),(v4_0_exit s).1,(v4_0_exit s).2,?_⟩
  rw [value_4_0_9,value_4_0_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 0=packed false ((start+0)+4*0) 32 := by
    have b:=rom.backing start 0 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed false ((start+0)+4*1) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed false ((start+0)+4*2) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 1=packed false ((start+0)+4*3) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled false (start+0) 4 (by decide)
theorem actual_4_4 (s : MachineState) (start : Nat) (rom : Loaded false s)
    (reg : s.getReg .x21=baseFor false+BitVec.ofNat 64 start) (al : start%8=0) (room : start+20≤sizeFor false) :
    let t:=v4_4.res.toState s
    Steps verifyImage (i4_4.toState s 0x13c0#64) 54 54 t ∧ t.pc=0x13f8#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (start+4) 4 := by
  refine ⟨v4_4_steps s (v4_4_safe s (reg ▸ allocated false start 20 al room)),(v4_4_exit s).1,(v4_4_exit s).2,?_⟩
  rw [value_4_4_9,value_4_4_19]
  have h0 : extractWord32 (s.getMem (s.getReg .x21)) 1=packed false ((start+4)+4*0) 32 := by
    have b:=rom.backing start 4 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h1 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0=packed false ((start+4)+4*1) 32 := by
    have b:=rom.backing start 8 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h2 : extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 1=packed false ((start+4)+4*2) 32 := by
    have b:=rom.backing start 12 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  have h3 : extractWord32 (s.getMem (s.getReg .x21 + 16#64)) 0=packed false ((start+4)+4*3) 32 := by
    have b:=rom.backing start 16 al (by decide) (by omega)
    rw [reg]
    simpa [Nat.add_assoc] using b
  rw [h0,h1,h2,h3]
  exact reassembled false (start+4) 4 (by decide)
#print axioms actual_4_4
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Run
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Entry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2 ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Run ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def frame (r : Reg) := r≠.x5 ∧ r≠.x9 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x19 ∧ r≠.x20 ∧ r≠.x21 ∧ r≠.x23
def holds (s : MachineState) (n i : Nat) := s.pc=0x13c0#64 ∧
  s.getReg .x20=0 ∧ s.getReg .x22=BitVec.ofNat 64 (32*n) ∧
  s.getReg .x9=0 ∧ s.getReg .x19=0 ∧ s.getReg .x21=baseFor false+BitVec.ofNat 64 i
def backs (s : MachineState) (off : Nat) :=
  s.setReg .x21 (s.getReg .x21-BitVec.ofNat 64 off)
theorem backs_rom (s : MachineState) (d : Nat) (rom : Loaded false s) : Loaded false (backs s d) := rom

theorem entry_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0)) :
    i1_0.toState (backs s 0) 0x13c0#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(0 : Word))+(0 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_1_0 (s : MachineState) (base : Nat) (h : holds s 1 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+4≤sizeFor false) :
    ∃ t, Steps verifyImage s 15 15 t ∧ t.pc=0x13f8#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (base+0) 1 := by
  have r : (backs s 0).getReg .x21=baseFor false+BitVec.ofNat 64 base := by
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
    i1_4.toState (backs s 4) 0x13c0#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(4 : Word))+(4 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_1_4 (s : MachineState) (base : Nat) (h : holds s 1 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+8≤sizeFor false) :
    ∃ t, Steps verifyImage s 15 15 t ∧ t.pc=0x13f8#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (base+4) 1 := by
  have r : (backs s 4).getReg .x21=baseFor false+BitVec.ofNat 64 base := by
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
    i2_0.toState (backs s 0) 0x13c0#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(0 : Word))+(0 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_2_0 (s : MachineState) (base : Nat) (h : holds s 2 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+8≤sizeFor false) :
    ∃ t, Steps verifyImage s 30 30 t ∧ t.pc=0x13f8#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (base+0) 2 := by
  have r : (backs s 0).getReg .x21=baseFor false+BitVec.ofNat 64 base := by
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
    i2_4.toState (backs s 4) 0x13c0#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(4 : Word))+(4 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_2_4 (s : MachineState) (base : Nat) (h : holds s 2 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+12≤sizeFor false) :
    ∃ t, Steps verifyImage s 30 30 t ∧ t.pc=0x13f8#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (base+4) 2 := by
  have r : (backs s 4).getReg .x21=baseFor false+BitVec.ofNat 64 base := by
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
    i3_0.toState (backs s 0) 0x13c0#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(0 : Word))+(0 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_3_0 (s : MachineState) (base : Nat) (h : holds s 3 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+12≤sizeFor false) :
    ∃ t, Steps verifyImage s 42 42 t ∧ t.pc=0x13f8#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (base+0) 3 := by
  have r : (backs s 0).getReg .x21=baseFor false+BitVec.ofNat 64 base := by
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
    i3_4.toState (backs s 4) 0x13c0#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(4 : Word))+(4 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_3_4 (s : MachineState) (base : Nat) (h : holds s 3 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+16≤sizeFor false) :
    ∃ t, Steps verifyImage s 42 42 t ∧ t.pc=0x13f8#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (base+4) 3 := by
  have r : (backs s 4).getReg .x21=baseFor false+BitVec.ofNat 64 base := by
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
    i4_0.toState (backs s 0) 0x13c0#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(0 : Word))+(0 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_4_0 (s : MachineState) (base : Nat) (h : holds s 4 (base+0))
    (rom : Loaded false s) (al : base%8=0) (room : base+16≤sizeFor false) :
    ∃ t, Steps verifyImage s 54 54 t ∧ t.pc=0x13f8#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (base+0) 4 := by
  have r : (backs s 0).getReg .x21=baseFor false+BitVec.ofNat 64 base := by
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
    i4_4.toState (backs s 4) 0x13c0#64=s := by
  obtain ⟨pc,c,num,a,b,addr⟩:=h
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact c.symm | exact num.symm | exact a.symm | exact b.symm | (change (s.getReg .x21-(4 : Word))+(4 : Word)=s.getReg .x21; exact BitVec.sub_add_cancel ..) | (change (s.getReg .x21-(0 : Word))=s.getReg .x21; simp)
  · exact pc.symm

theorem physical_4_4 (s : MachineState) (base : Nat) (h : holds s 4 (base+4))
    (rom : Loaded false s) (al : base%8=0) (room : base+20≤sizeFor false) :
    ∃ t, Steps verifyImage s 54 54 t ∧ t.pc=0x13f8#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) (base+4) 4 := by
  have r : (backs s 4).getReg .x21=baseFor false+BitVec.ofNat 64 base := by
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Entry
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimb2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Entry ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
theorem run (s : MachineState) (n offset : Nat) (rom : Loaded false s) (h : holds s n offset)
    (loWidth : 0<n) (hiWidth : n≤4) (aligned : offset%4=0) (room : offset+4*n≤sizeFor false) :
    ∃ (cost : Nat) (t : MachineState), cost ≤ 54 ∧ Steps verifyImage s cost cost t ∧ t.pc=5112#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=readValue (chunkFor false) offset n := by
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimb2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCell2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
def addressFrame (r : Reg) := r≠.x9 ∧ r≠.x14 ∧ r≠.x17 ∧ r≠.x19 ∧ r≠.x20 ∧ r≠.x21 ∧ r≠.x22
def frame (r : Reg) := addressFrame r ∧ VerifyLimbs2Entry.frame r
private theorem preserve (s : MachineState) (r : Reg) (f : addressFrame r) :
    (VerifyAddress2.block.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [addressFrame] at f <;> rfl

/-- Fetch and assemble the selected CDF cell using the actual load instructions. -/
theorem run (s : MachineState) (x : Desc) (index : Nat) (rom : Loaded false s)
    (pc : s.pc = 4700#64) (rid : x.id<124) (safe : SafeDesc x) (header : Header false x)
    (cells : Cells false x) (desc : s.getReg .x9=dataAddr false (rowAddr false x.id))
    (base : s.getReg .x28=baseFor false)
    (ix : s.getReg .x21=BitVec.ofNat 64 index) (wd : s.getReg .x22=BitVec.ofNat 64 x.width)
    (limit : index≤x.t.mass/2) :
    ∃ (n c : Nat) (t : MachineState), n≤65 ∧ c≤68 ∧ Steps verifyImage s n c t ∧ t.pc=5112#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x9) (t.getReg .x19)=x.t.raw index := by
  let u:=VerifyAddress2.block.res.toState s
  obtain ⟨a,pcU,memU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩:=VerifyAddress2.run s x index rom pc rid safe header desc base ix wd limit
  have init : VerifyLimbs2Entry.holds u x.width (x.offset+4*x.width*index) := ⟨pcU,zeroCnt,widthU,zeroLo,zeroHi,ptrU⟩
  have sl:=row_slot (op:=false) x safe index limit
  obtain ⟨c,t,cap,b,pcT,memT,regs,val⟩:=VerifyLimb2.run u _ _ (rom.mem_eq memU) init safe.2.2.1 safe.2.2.2.1 sl.1 sl.2
  refine ⟨11+c,14+c,t,by omega,by omega,a.trans b,pcT,fun k=>(memT k).trans (memU k),?_,?_⟩
  · intro r hr
    exact (regs r hr.2).trans (preserve s r hr.1)
  · exact val.trans (cells ⟨index,by omega⟩)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCell2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRestore
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def code : List (BitVec 32) := [0x07813083#32,0x07013403#32,0x06813483#32,0x06013903#32,0x05813983#32,0x05013a03#32,0x04813a83#32,0x04013b03#32,0x03813b83#32,0x03013c03#32,0x02813c83#32,0x02013d03#32,0x01813d83#32,0x08010113#32,0x00008067#32]
theorem located : CodeAt verifyImage 5160#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 266 code (by decide) (by decide +kernel)
shrincs_block restore := symRun {noAlias:=true} code 5160#64 16
theorem run (s entry : MachineState) (sp buf : Word) (len : Nat) (p : s.pc = 5160#64)
    (stk : s.getReg .x2=sp) (base : OutputBuffer false sp buf len) (saved : Saved entry s sp)
    (link : (entry.getReg .x1 &&& ~~~1#64)=entry.getReg .x1) (spOut : sp+128=entry.getReg .x2) :
    let t:=restore.res.toState s
    Steps verifyImage s 15 15 t ∧ t.pc=entry.getReg .x1 ∧ t.getReg .x2=entry.getReg .x2 ∧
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRestore
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRoute0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev mass (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 2).setWidth 64
abbrev width (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 3).setWidth 64
abbrev halfMass (s : MachineState) := mass s >>> 1
def frame (r : Reg) := r≠.x8 ∧ r≠.x14 ∧ r≠.x18 ∧ r≠.x20 ∧ r≠.x21 ∧ r≠.x31
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
def site : List OpLine := [(0x1148#64,0x0044da03#32),(0x114c#64,0x000e8f93#32),(0x1150#64,0x000f0413#32),(0x1154#64,0x0b47fe63#32),(0x1158#64,0x001a5913#32),(0x115c#64,0x08f96463#32),(0x1160#64,0x00078a13#32),(0x1164#64,0x0064da83#32),(0x1168#64,0x080a8663#32),(0x11e4#64,0xfff7c713#32),(0x11e8#64,0x00ea0a33#32),(0x11ec#64,0x0064da83#32),(0x11f0#64,0xf60a9ee3#32)]
theorem located : Located verifyImage site := by
  intro x hx; simp only [site,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 82 [0x0044da03#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 83 [0x000e8f93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 84 [0x000f0413#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 85 [0x0b47fe63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 86 [0x001a5913#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 87 [0x08f96463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 88 [0x00078a13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 89 [0x0064da83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 90 [0x080a8663#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 121 [0xfff7c713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 122 [0x00ea0a33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 123 [0x0064da83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 124 [0xf60a9ee3#32] (by decide) (by decide +kernel)
def saturatedTape : List OpLine := [(0x1148#64,0x0044da03#32),(0x114c#64,0x000e8f93#32),(0x1150#64,0x000f0413#32),(0x1154#64,0x0b47fe63#32)]
private theorem saturated_loc : Located verifyImage saturatedTape := fun z hz=>located z ((show saturatedTape ⊆ site by decide) hz)
shrincs_block saturatedResult := (branchRun {noAlias:=true} 4624#64 saturatedTape SymState.init).map Prod.fst
wots_guards saturatedGuard := ((branchRun {noAlias:=true} 4624#64 saturatedTape SymState.init).map Prod.snd).getD []
theorem saturated_run (s : MachineState) (p : s.pc = 4424#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=false) :
    let t:=saturatedResult.res.toState s
    Steps verifyImage s 4 4 t ∧ t.pc=4624#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x31=s.getReg .x29 ∧ t.getReg .x8=s.getReg .x30 := by
  have g : GuardsHold s saturatedGuard.val := by
    intro x hx
    simp only [saturatedGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · change (if !(s.getReg .x15).ult (mass s) then 4624#64 else 4440#64) = 4624#64
      simp [range]
  have ok : saturatedResult.res.obligs s := by
    simp only [Result.obligs,saturatedResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ saturated_loc (unpack saturatedResult saturatedGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps verifyImage (SymState.init.toState s 4424#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def directTape : List OpLine := [(0x1148#64,0x0044da03#32),(0x114c#64,0x000e8f93#32),(0x1150#64,0x000f0413#32),(0x1154#64,0x0b47fe63#32),(0x1158#64,0x001a5913#32),(0x115c#64,0x08f96463#32),(0x1160#64,0x00078a13#32),(0x1164#64,0x0064da83#32),(0x1168#64,0x080a8663#32)]
private theorem direct_loc : Located verifyImage directTape := fun z hz=>located z ((show directTape ⊆ site by decide) hz)
shrincs_block directResult := (branchRun {noAlias:=true} 4460#64 directTape SymState.init).map Prod.fst
wots_guards directGuard := ((branchRun {noAlias:=true} 4460#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 4424#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x15)=false) (nz : width s ≠ 0) :
    let t:=directResult.res.toState s
    Steps verifyImage s 9 9 t ∧ t.pc=4460#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x18=halfMass s ∧ t.getReg .x21=width s ∧ t.getReg .x20=s.getReg .x15 := by
  have g : GuardsHold s directGuard.val := by
    intro x hx
    simp only [directGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x15).ult (mass s) then 4624#64 else 4440#64) = 4440#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x15) then 4580#64 else 4448#64) = 4448#64
      simp [side]
    · change (if width s == 0 then 4596#64 else 4460#64) = 4460#64
      simp [nz] <;> exact nz
  have ok : directResult.res.obligs s := by
    simp only [Result.obligs,directResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_loc (unpack directResult directGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps verifyImage (SymState.init.toState s 4424#64) 9 9 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def mirrorTape : List OpLine := [(0x1148#64,0x0044da03#32),(0x114c#64,0x000e8f93#32),(0x1150#64,0x000f0413#32),(0x1154#64,0x0b47fe63#32),(0x1158#64,0x001a5913#32),(0x115c#64,0x08f96463#32),(0x11e4#64,0xfff7c713#32),(0x11e8#64,0x00ea0a33#32),(0x11ec#64,0x0064da83#32),(0x11f0#64,0xf60a9ee3#32)]
private theorem mirror_loc : Located verifyImage mirrorTape := fun z hz=>located z ((show mirrorTape ⊆ site by decide) hz)
shrincs_block mirrorResult := (branchRun {noAlias:=true} 4460#64 mirrorTape SymState.init).map Prod.fst
wots_guards mirrorGuard := ((branchRun {noAlias:=true} 4460#64 mirrorTape SymState.init).map Prod.snd).getD []
theorem mirror_run (s : MachineState) (p : s.pc = 4424#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x15)=true) (nz : width s ≠ 0) :
    let t:=mirrorResult.res.toState s
    Steps verifyImage s 10 10 t ∧ t.pc=4460#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x18=halfMass s ∧ t.getReg .x21=width s ∧ t.getReg .x20=mass s + (~~~s.getReg .x15) := by
  have g : GuardsHold s mirrorGuard.val := by
    intro x hx
    simp only [mirrorGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x15).ult (mass s) then 4624#64 else 4440#64) = 4440#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x15) then 4580#64 else 4448#64) = 4580#64
      simp [side]
    · change (if width s != 0 then 4460#64 else 4596#64) = 4460#64
      simp [nz] <;> exact nz
  have ok : mirrorResult.res.obligs s := by
    simp only [Result.obligs,mirrorResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ mirror_loc (unpack mirrorResult mirrorGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps verifyImage (SymState.init.toState s 4424#64) 10 10 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,?_⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
  change mass s+((s.getReg .x15) ^^^ BitVec.allOnes 64)=_
  rw [BitVec.xor_allOnes]
#print axioms mirror_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRoute0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyPrefix0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def reflectFrame (r : Reg) := r≠.x14 ∧ r≠.x8 ∧ r≠.x31
def frame (r : Reg) := VerifyRoute0.frame r ∧ VerifyCell0.frame r ∧ reflectFrame r
private theorem direct_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (VerifyReflect0.directResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl
private theorem reflected_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (VerifyReflect0.reflectedResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl

/-- Execute one entire prefix-count lookup, including descriptor loads and every variable-width table read. -/
theorem run (s : MachineState) (x : Desc) (m : Nat) (caps : List Nat)
    (pc : s.pc = 4424#64) (rom : Loaded false s)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header false x) (cells : Cells false x)
    (spec : x.t.Spec caps) (desc : s.getReg .x9=dataAddr false (rowAddr false x.id))
    (base : s.getReg .x28=baseFor false) (massIn : s.getReg .x15=BitVec.ofNat 64 m)
    (m_bound : m<2048) (total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total) :
    ∃ (n c : Nat) (t : MachineState), n≤85 ∧ c≤88 ∧ Steps verifyImage s n c t ∧ t.pc=4624#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readHalf x.t.raw x.t.mass x.t.total m := by
  obtain ⟨rm,ww⟩:=rom.desc_values x rid desc header
  change VerifyRoute0.mass s=BitVec.ofNat 64 x.t.mass at rm
  change VerifyRoute0.width s=BitVec.ofNat 64 x.width at ww
  have room : Within (s.getReg .x9) 8 := desc ▸ allocated false _ 8 (row_aligned false _) (by have z:=row_inside false _ rid;omega)
  have bound:=safe.2.2.2.2.1
  have halfEq : VerifyRoute0.halfMass s=BitVec.ofNat 64 (x.t.mass/2) := by
    change ((_ : BitVec 64) >>> 1)=_
    rw [rm,half_word _ bound]
  have range : (s.getReg .x15).ult (VerifyRoute0.mass s)=decide (m<x.t.mass) := by
    change (s.getReg .x15).ult _=_
    rw [massIn,rm,word_ult_small _ _ (by omega) (by omega)]
  have side : (VerifyRoute0.halfMass s).ult (s.getReg .x15)=decide (x.t.mass/2<m) := by
    rw [halfEq,massIn,word_ult_small _ _ (by omega) (by omega)]
  have nz : VerifyRoute0.width s≠0 := by
    intro h
    have ep := congrArg BitVec.toNat (ww.symm.trans h)
    have small:=safe.2.2.2.1
    have positive:=safe.2.2.1
    change x.width%(2^64)=0 at ep;omega
  by_cases inside : m<x.t.mass
  · have inrange : (s.getReg .x15).ult (VerifyRoute0.mass s)=true := range.trans (by simp [inside])
    by_cases mirrored : x.t.mass/2<m
    · have hside : (VerifyRoute0.halfMass s).ult (s.getReg .x15)=true := side.trans (by simp [mirrored])
      let u:=VerifyRoute0.mirrorResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=VerifyRoute0.mirror_run s pc room inrange hside nz
      have idxU : u.getReg .x20=BitVec.ofNat 64 (x.t.mass-1-m) := by
        rw [show u.getReg .x20=_ from indexU,rm,massIn,mirrored_word _ _ bound inside]
      have left : (x.t.mass-1-m)≤x.t.mass/2 := by omega
      have proper : (x.t.mass-1-m)<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=VerifyCell0.run u x (x.t.mass-1-m) (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : VerifyRoute0.frame r) (h1 : VerifyCell0.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : VerifyReflect0.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]) (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]),stable .x30 (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]) (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame])];exact total
      have ord : VerifyReflect0.rawValue t≤VerifyReflect0.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec (x.t.mass-1-m) proper left)
      have bit : (t.getReg .x18).ult (t.getReg .x15)=true := by
        rw [regsT .x18 (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]),halfU,stable .x15 (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]) (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=VerifyReflect0.reflected_run t pcT bit ord
      refine ⟨10+n+5,10+c+5,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (reflected_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change VerifyReflect0.rowTotal t-VerifyReflect0.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_pos mirrored]
        rw [tot]; exact congrArg (x.t.total-·) value
    · have hside : (VerifyRoute0.halfMass s).ult (s.getReg .x15)=false := side.trans (by simp [mirrored])
      let u:=VerifyRoute0.directResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=VerifyRoute0.direct_run s pc room inrange hside nz
      have idxU : u.getReg .x20=BitVec.ofNat 64 m := by
        rw [show u.getReg .x20=_ from indexU,massIn]
      have left : m≤x.t.mass/2 := by omega
      have proper : m<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=VerifyCell0.run u x m (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : VerifyRoute0.frame r) (h1 : VerifyCell0.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : VerifyReflect0.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]) (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]),stable .x30 (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]) (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame])];exact total
      have ord : VerifyReflect0.rawValue t≤VerifyReflect0.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec m proper left)
      have bit : (t.getReg .x18).ult (t.getReg .x15)=false := by
        rw [regsT .x18 (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]),halfU,stable .x15 (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame]) (by simp [VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=VerifyReflect0.direct_run t pcT bit ord
      refine ⟨9+n+1,9+c+1,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (direct_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change VerifyReflect0.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_neg mirrored]
        exact value
  · have out : (s.getReg .x15).ult (VerifyRoute0.mass s)=false := range.trans (by simp [inside])
    obtain ⟨a,pcT,memT,regsT,lo,hi⟩:=VerifyRoute0.saturated_run s pc room out
    refine ⟨4,4,_,by decide,by decide,a,pcT,memT,fun r h=>regsT r h.1,?_⟩
    rw [lo,hi,total,readHalf,if_pos (Nat.le_of_not_gt inside)]
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyPrefix0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRoute1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev mass (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 2).setWidth 64
abbrev width (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 3).setWidth 64
abbrev halfMass (s : MachineState) := mass s >>> 1
def frame (r : Reg) := r≠.x14 ∧ r≠.x22 ∧ r≠.x23 ∧ r≠.x24 ∧ r≠.x26 ∧ r≠.x27
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
def site : List OpLine := [(0x12a0#64,0x0044dd03#32),(0x12a4#64,0x000e8b13#32),(0x12a8#64,0x000f0c13#32),(0x12ac#64,0x0baafe63#32),(0x12b0#64,0x001d5b93#32),(0x12b4#64,0x095be463#32),(0x12b8#64,0x000a8d13#32),(0x12bc#64,0x0064dd83#32),(0x12c0#64,0x080d8663#32),(0x133c#64,0xfffac713#32),(0x1340#64,0x00ed0d33#32),(0x1344#64,0x0064dd83#32),(0x1348#64,0xf60d9ee3#32)]
theorem located : Located verifyImage site := by
  intro x hx; simp only [site,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 168 [0x0044dd03#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 169 [0x000e8b13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 170 [0x000f0c13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 171 [0x0baafe63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 172 [0x001d5b93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 173 [0x095be463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 174 [0x000a8d13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 175 [0x0064dd83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 176 [0x080d8663#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 207 [0xfffac713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 208 [0x00ed0d33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 209 [0x0064dd83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 210 [0xf60d9ee3#32] (by decide) (by decide +kernel)
def saturatedTape : List OpLine := [(0x12a0#64,0x0044dd03#32),(0x12a4#64,0x000e8b13#32),(0x12a8#64,0x000f0c13#32),(0x12ac#64,0x0baafe63#32)]
private theorem saturated_loc : Located verifyImage saturatedTape := fun z hz=>located z ((show saturatedTape ⊆ site by decide) hz)
shrincs_block saturatedResult := (branchRun {noAlias:=true} 4968#64 saturatedTape SymState.init).map Prod.fst
wots_guards saturatedGuard := ((branchRun {noAlias:=true} 4968#64 saturatedTape SymState.init).map Prod.snd).getD []
theorem saturated_run (s : MachineState) (p : s.pc = 4768#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x21).ult (mass s)=false) :
    let t:=saturatedResult.res.toState s
    Steps verifyImage s 4 4 t ∧ t.pc=4968#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x22=s.getReg .x29 ∧ t.getReg .x24=s.getReg .x30 := by
  have g : GuardsHold s saturatedGuard.val := by
    intro x hx
    simp only [saturatedGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · change (if !(s.getReg .x21).ult (mass s) then 4968#64 else 4784#64) = 4968#64
      simp [range]
  have ok : saturatedResult.res.obligs s := by
    simp only [Result.obligs,saturatedResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ saturated_loc (unpack saturatedResult saturatedGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps verifyImage (SymState.init.toState s 4768#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def directTape : List OpLine := [(0x12a0#64,0x0044dd03#32),(0x12a4#64,0x000e8b13#32),(0x12a8#64,0x000f0c13#32),(0x12ac#64,0x0baafe63#32),(0x12b0#64,0x001d5b93#32),(0x12b4#64,0x095be463#32),(0x12b8#64,0x000a8d13#32),(0x12bc#64,0x0064dd83#32),(0x12c0#64,0x080d8663#32)]
private theorem direct_loc : Located verifyImage directTape := fun z hz=>located z ((show directTape ⊆ site by decide) hz)
shrincs_block directResult := (branchRun {noAlias:=true} 4804#64 directTape SymState.init).map Prod.fst
wots_guards directGuard := ((branchRun {noAlias:=true} 4804#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 4768#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x21).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x21)=false) (nz : width s ≠ 0) :
    let t:=directResult.res.toState s
    Steps verifyImage s 9 9 t ∧ t.pc=4804#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x23=halfMass s ∧ t.getReg .x27=width s ∧ t.getReg .x26=s.getReg .x21 := by
  have g : GuardsHold s directGuard.val := by
    intro x hx
    simp only [directGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x21).ult (mass s) then 4968#64 else 4784#64) = 4784#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x21) then 4924#64 else 4792#64) = 4792#64
      simp [side]
    · change (if width s == 0 then 4940#64 else 4804#64) = 4804#64
      simp [nz] <;> exact nz
  have ok : directResult.res.obligs s := by
    simp only [Result.obligs,directResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_loc (unpack directResult directGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps verifyImage (SymState.init.toState s 4768#64) 9 9 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def mirrorTape : List OpLine := [(0x12a0#64,0x0044dd03#32),(0x12a4#64,0x000e8b13#32),(0x12a8#64,0x000f0c13#32),(0x12ac#64,0x0baafe63#32),(0x12b0#64,0x001d5b93#32),(0x12b4#64,0x095be463#32),(0x133c#64,0xfffac713#32),(0x1340#64,0x00ed0d33#32),(0x1344#64,0x0064dd83#32),(0x1348#64,0xf60d9ee3#32)]
private theorem mirror_loc : Located verifyImage mirrorTape := fun z hz=>located z ((show mirrorTape ⊆ site by decide) hz)
shrincs_block mirrorResult := (branchRun {noAlias:=true} 4804#64 mirrorTape SymState.init).map Prod.fst
wots_guards mirrorGuard := ((branchRun {noAlias:=true} 4804#64 mirrorTape SymState.init).map Prod.snd).getD []
theorem mirror_run (s : MachineState) (p : s.pc = 4768#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x21).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x21)=true) (nz : width s ≠ 0) :
    let t:=mirrorResult.res.toState s
    Steps verifyImage s 10 10 t ∧ t.pc=4804#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x23=halfMass s ∧ t.getReg .x27=width s ∧ t.getReg .x26=mass s + (~~~s.getReg .x21) := by
  have g : GuardsHold s mirrorGuard.val := by
    intro x hx
    simp only [mirrorGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x21).ult (mass s) then 4968#64 else 4784#64) = 4784#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x21) then 4924#64 else 4792#64) = 4924#64
      simp [side]
    · change (if width s != 0 then 4804#64 else 4940#64) = 4804#64
      simp [nz] <;> exact nz
  have ok : mirrorResult.res.obligs s := by
    simp only [Result.obligs,mirrorResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ mirror_loc (unpack mirrorResult mirrorGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps verifyImage (SymState.init.toState s 4768#64) 10 10 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,?_⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
  change mass s+((s.getReg .x21) ^^^ BitVec.allOnes 64)=_
  rw [BitVec.xor_allOnes]
#print axioms mirror_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRoute1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyPrefix1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def reflectFrame (r : Reg) := r≠.x14 ∧ r≠.x5 ∧ r≠.x22 ∧ r≠.x24
def frame (r : Reg) := VerifyRoute1.frame r ∧ VerifyCell1.frame r ∧ reflectFrame r
private theorem direct_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (VerifyReflect1.directResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl
private theorem reflected_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (VerifyReflect1.reflectedResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl

/-- Execute one entire prefix-count lookup, including descriptor loads and every variable-width table read. -/
theorem run (s : MachineState) (x : Desc) (m : Nat) (caps : List Nat)
    (pc : s.pc = 4768#64) (rom : Loaded false s)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header false x) (cells : Cells false x)
    (spec : x.t.Spec caps) (desc : s.getReg .x9=dataAddr false (rowAddr false x.id))
    (base : s.getReg .x28=baseFor false) (massIn : s.getReg .x21=BitVec.ofNat 64 m)
    (m_bound : m<2048) (total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total) :
    ∃ (n c : Nat) (t : MachineState), n≤85 ∧ c≤88 ∧ Steps verifyImage s n c t ∧ t.pc=4968#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readHalf x.t.raw x.t.mass x.t.total m := by
  obtain ⟨rm,ww⟩:=rom.desc_values x rid desc header
  change VerifyRoute1.mass s=BitVec.ofNat 64 x.t.mass at rm
  change VerifyRoute1.width s=BitVec.ofNat 64 x.width at ww
  have room : Within (s.getReg .x9) 8 := desc ▸ allocated false _ 8 (row_aligned false _) (by have z:=row_inside false _ rid;omega)
  have bound:=safe.2.2.2.2.1
  have halfEq : VerifyRoute1.halfMass s=BitVec.ofNat 64 (x.t.mass/2) := by
    change ((_ : BitVec 64) >>> 1)=_
    rw [rm,half_word _ bound]
  have range : (s.getReg .x21).ult (VerifyRoute1.mass s)=decide (m<x.t.mass) := by
    change (s.getReg .x21).ult _=_
    rw [massIn,rm,word_ult_small _ _ (by omega) (by omega)]
  have side : (VerifyRoute1.halfMass s).ult (s.getReg .x21)=decide (x.t.mass/2<m) := by
    rw [halfEq,massIn,word_ult_small _ _ (by omega) (by omega)]
  have nz : VerifyRoute1.width s≠0 := by
    intro h
    have ep := congrArg BitVec.toNat (ww.symm.trans h)
    have small:=safe.2.2.2.1
    have positive:=safe.2.2.1
    change x.width%(2^64)=0 at ep;omega
  by_cases inside : m<x.t.mass
  · have inrange : (s.getReg .x21).ult (VerifyRoute1.mass s)=true := range.trans (by simp [inside])
    by_cases mirrored : x.t.mass/2<m
    · have hside : (VerifyRoute1.halfMass s).ult (s.getReg .x21)=true := side.trans (by simp [mirrored])
      let u:=VerifyRoute1.mirrorResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=VerifyRoute1.mirror_run s pc room inrange hside nz
      have idxU : u.getReg .x26=BitVec.ofNat 64 (x.t.mass-1-m) := by
        rw [show u.getReg .x26=_ from indexU,rm,massIn,mirrored_word _ _ bound inside]
      have left : (x.t.mass-1-m)≤x.t.mass/2 := by omega
      have proper : (x.t.mass-1-m)<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=VerifyCell1.run u x (x.t.mass-1-m) (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : VerifyRoute1.frame r) (h1 : VerifyCell1.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : VerifyReflect1.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),stable .x30 (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact total
      have ord : VerifyReflect1.rawValue t≤VerifyReflect1.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec (x.t.mass-1-m) proper left)
      have bit : (t.getReg .x23).ult (t.getReg .x21)=true := by
        rw [regsT .x23 (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),halfU,stable .x21 (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=VerifyReflect1.reflected_run t pcT bit ord
      refine ⟨10+n+5,10+c+5,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (reflected_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change VerifyReflect1.rowTotal t-VerifyReflect1.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_pos mirrored]
        rw [tot]; exact congrArg (x.t.total-·) value
    · have hside : (VerifyRoute1.halfMass s).ult (s.getReg .x21)=false := side.trans (by simp [mirrored])
      let u:=VerifyRoute1.directResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=VerifyRoute1.direct_run s pc room inrange hside nz
      have idxU : u.getReg .x26=BitVec.ofNat 64 m := by
        rw [show u.getReg .x26=_ from indexU,massIn]
      have left : m≤x.t.mass/2 := by omega
      have proper : m<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=VerifyCell1.run u x m (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : VerifyRoute1.frame r) (h1 : VerifyCell1.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : VerifyReflect1.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),stable .x30 (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact total
      have ord : VerifyReflect1.rawValue t≤VerifyReflect1.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec m proper left)
      have bit : (t.getReg .x23).ult (t.getReg .x21)=false := by
        rw [regsT .x23 (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),halfU,stable .x21 (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=VerifyReflect1.direct_run t pcT bit ord
      refine ⟨9+n+1,9+c+1,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (direct_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change VerifyReflect1.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_neg mirrored]
        exact value
  · have out : (s.getReg .x21).ult (VerifyRoute1.mass s)=false := range.trans (by simp [inside])
    obtain ⟨a,pcT,memT,regsT,lo,hi⟩:=VerifyRoute1.saturated_run s pc room out
    refine ⟨4,4,_,by decide,by decide,a,pcT,memT,fun r h=>regsT r h.1,?_⟩
    rw [lo,hi,total,readHalf,if_pos (Nat.le_of_not_gt inside)]
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyPrefix1
end
