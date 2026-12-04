import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsDigitStep
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsBodies
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWotsDigitStep
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

def slot (j : Nat) := W (0xffea88+4*j)
def write (m : Word→Word) (j d : Nat) : Word→Word :=
  let a:=slot j
  fun p => if p==alignToDword a then replaceWord32 (m (alignToDword a)) (byteOffset a/4) ((W d).truncate 32) else m p
private theorem slotFacts : ∀ (j:Fin 24), accessValid (slot j.val) 4=true ∧
    slot j.val+4=slot (j.val+1) ∧
    0xffea88#64 + (((W j.val) <<< 32#64) >>> 30#64) = slot j.val ∧
    (((W j.val).truncate 32)+1).signExtend 64=W (j.val+1) := by decide +kernel

private theorem ite_eq {α} (p q : Prop) [Decidable p] [Decidable q] (u v : α) (h:p↔q) :
    (if p then u else v)=(if q then u else v) := by
  by_cases a:p
  · simp only [if_pos a,if_pos (h.mp a)]
  · simp only [if_neg a,if_neg (fun b => a (h.mpr b))]

shrincs_block preLow := symRunAux {} (Images.verifyCode.drop 369) 0x15c4 4 SymState.init
shrincs_block postLow := symRunAux {} (Images.verifyCode.drop 374) 0x15d8 3 SymState.init

def storeLow (s : MachineState) := (s.setWord32 (s.getReg .x5) ((s.getReg .x6).truncate 32)).setPC (s.pc+4)

theorem store_Low (s : MachineState) (pc:s.pc=0x15d4) (valid:accessValid (s.getReg .x5) 4=true) :
    Steps Images.verifyImage s 1 1 (storeLow s) := by
  have get : fetch Images.verifyImage s=some (.base (.SW .x5 .x6 0)) := by unfold fetch;rw [pc];rfl
  apply Steps.step get _ (Steps.refl _)
  change (if memoryArgumentsValid s (.SW .x5 .x6 0) then _ else _) = _
  have ok : memoryArgumentsValid s (.SW .x5 .x6 0)=true := by
    change accessValid (s.getReg .x5+0) 4=true
    simpa using valid
  rw [ok]
  change some ((s.setWord32 (s.getReg .x5+0) ((s.getReg .x6).truncate 32)).setPC (s.pc+4)) = _
  exact congrArg (fun a : Word => some ((s.setWord32 a ((s.getReg .x6).truncate 32)).setPC (s.pc+4))) (BitVec.add_zero _)

def afterLow (s : MachineState) := postLow.res.toState (storeLow (preLow.res.toState s))
theorem stepsLow (s : MachineState) (pc : s.pc=0x15c4) (addr:accessValid ((preLow.res.toState s).getReg .x5) 4=true) :
    Steps Images.verifyImage s 8 14 (afterLow s) :=
  ((block_steps preLow (codeAt_drop Images.verifyImage 0x15c4 369 rfl (by decide)) trivial (init_entry s pc)).trans
    (store_Low _ rfl addr)).trans
    (block_steps postLow (codeAt_drop Images.verifyImage 0x15d8 374 rfl (by decide)) trivial (init_entry _ rfl))

theorem frameLow (s : MachineState) : ∀ r:Reg, r∉[Reg.x5,.x6,.x7,.x11,.x15] → (afterLow s).getReg r=s.getReg r := by
  intro r h;cases r <;> first | exact False.elim (h (by decide)) | rfl

theorem valueLow (s : MachineState) (j : Fin 24) (z d total : Nat)
    (number : s.getReg .x15=W z) (radix : s.getReg .x10=W d) (sum : s.getReg .x11=W total)
    (dz:0<d) (dr:d<2^31) (zr:z<2^64) (room:total+z%d<2^31)
    (pos:s.getReg .x5=slot j) :
    let a:=preLow.res.toState s
    let t:=afterLow s
    a.getReg .x5=slot j.val ∧ t.getReg .x15=W (z/d) ∧ t.getReg .x11=W (total+z%d) ∧
    t.getReg .x5=slot (j.val+1) ∧ t.mem=write s.mem j (z%d) := by
  intro a t
  obtain ⟨rq,rr⟩:=one_digit z d dz dr zr
  have addr:a.getReg .x5=slot j.val := by
    exact pos
  have val:a.getReg .x6=W (z%d) := by
    change (((s.getReg .x15).truncate 32)-((rv64_divu (s.getReg .x15) (s.getReg .x10)*s.getReg .x10).truncate 32)).signExtend 64=_
    rw [number,radix];exact rr
  refine ⟨addr,?_,?_,?_,?_⟩
  · change rv64_divu (s.getReg .x15) (s.getReg .x10)=_
    rw [number,radix];exact rq
  · change (((s.getReg .x11).truncate 32)+((a.getReg .x6).truncate 32)).signExtend 64=_
    rw [sum,val];exact add_digit _ _ room
  · change s.getReg .x5+4=_
    rw [pos];exact (slotFacts j).2.1
  · change (fun p => if p==alignToDword (a.getReg .x5) then replaceWord32 (s.mem (alignToDword (a.getReg .x5))) (byteOffset (a.getReg .x5)/4) ((a.getReg .x6).truncate 32) else s.mem p) = _
    rw [addr,val];rfl

shrincs_block preHigh := symRunAux {} (Images.verifyCode.drop 411) 0x166c 6 SymState.init
shrincs_block postHigh := symRunAux {} (Images.verifyCode.drop 418) 0x1688 4 SymState.init

def storeHigh (s : MachineState) := (s.setWord32 (s.getReg .x5) ((s.getReg .x15).truncate 32)).setPC (s.pc+4)

theorem store_High (s : MachineState) (pc:s.pc=0x1684) (valid:accessValid (s.getReg .x5) 4=true) :
    Steps Images.verifyImage s 1 1 (storeHigh s) := by
  have get : fetch Images.verifyImage s=some (.base (.SW .x5 .x15 0)) := by unfold fetch;rw [pc];rfl
  apply Steps.step get _ (Steps.refl _)
  change (if memoryArgumentsValid s (.SW .x5 .x15 0) then _ else _) = _
  have ok : memoryArgumentsValid s (.SW .x5 .x15 0)=true := by
    change accessValid (s.getReg .x5+0) 4=true
    simpa using valid
  rw [ok]
  change some ((s.setWord32 (s.getReg .x5+0) ((s.getReg .x15).truncate 32)).setPC (s.pc+4)) = _
  exact congrArg (fun a : Word => some ((s.setWord32 a ((s.getReg .x15).truncate 32)).setPC (s.pc+4))) (BitVec.add_zero _)

def afterHigh (s : MachineState) := postHigh.res.toState (storeHigh (preHigh.res.toState s))
theorem stepsHigh (s : MachineState) (pc : s.pc=0x166c) (addr:accessValid ((preHigh.res.toState s).getReg .x5) 4=true) :
    Steps Images.verifyImage s 11 17 (afterHigh s) :=
  ((block_steps preHigh (codeAt_drop Images.verifyImage 0x166c 411 rfl (by decide)) trivial (init_entry s pc)).trans
    (store_High _ rfl addr)).trans
    (block_steps postHigh (codeAt_drop Images.verifyImage 0x1688 418 rfl (by decide)) trivial (init_entry _ rfl))

theorem frameHigh (s : MachineState) : ∀ r:Reg, r∉[Reg.x5,.x11,.x13,.x15,.x17] → (afterHigh s).getReg r=s.getReg r := by
  intro r h;cases r <;> first | exact False.elim (h (by decide)) | rfl

theorem valueHigh (s : MachineState) (j : Fin 24) (z d total : Nat)
    (number : s.getReg .x15=W z) (radix : s.getReg .x10=W d) (sum : s.getReg .x11=W total)
    (dz:0<d) (dr:d<2^31) (zr:z<2^64) (room:total+z%d<2^31)
    (pos:s.getReg .x13=W j.val) (base:s.getReg .x16=0xffea88) :
    let a:=preHigh.res.toState s
    let t:=afterHigh s
    a.getReg .x5=slot j.val ∧ t.getReg .x15=W (z/d) ∧ t.getReg .x11=W (total+z%d) ∧
    t.getReg .x13=W (j.val+1) ∧ t.mem=write s.mem j (z%d) := by
  intro a t
  obtain ⟨rq,rr⟩:=one_digit z d dz dr zr
  have addr:a.getReg .x5=slot j.val := by
    change s.getReg .x16+(((s.getReg .x13)<<<32#64)>>>30#64)=_
    rw [base,pos];exact (slotFacts j).2.2.1
  have val:a.getReg .x15=W (z%d) := by
    change (((s.getReg .x15).truncate 32)-((rv64_divu (s.getReg .x15) (s.getReg .x10)*s.getReg .x10).truncate 32)).signExtend 64=_
    rw [number,radix];exact rr
  refine ⟨addr,?_,?_,?_,?_⟩
  · change rv64_divu (s.getReg .x15) (s.getReg .x10)=_
    rw [number,radix];exact rq
  · change (((s.getReg .x11).truncate 32)+((a.getReg .x15).truncate 32)).signExtend 64=_
    rw [sum,val];exact add_digit _ _ room
  · change ((s.getReg .x13).truncate 32+1).signExtend 64=_
    rw [pos];exact (slotFacts j).2.2.2
  · change (fun p => if p==alignToDword (a.getReg .x5) then replaceWord32 (s.mem (alignToDword (a.getReg .x5))) (byteOffset (a.getReg .x5)/4) ((a.getReg .x15).truncate 32) else s.mem p) = _
    rw [addr,val];rfl
private theorem cmpSlot : ∀ (j:Fin 24) (stop:Fin 25),
    (slot (j.val+1) == slot stop.val)=decide (j.val+1=stop.val) := by decide +kernel
private theorem cmpIndex : ∀ (j:Fin 24) (stop:Fin 25),
    (W (j.val+1) == W stop.val)=decide (j.val+1=stop.val) := by decide +kernel

private theorem branch (b : Bool) (p : Prop) [Decidable p] (c d : Word) (h:b= !(decide p)) :
    (if b=true then c else d)=(if p then d else c) := by by_cases e:p <;> simp [h,e]

theorem nextLow (s : MachineState) (j : Fin 24) (stop : Fin 25)
    (pos:s.getReg .x5=slot j.val) (bound:s.getReg .x17=slot stop.val) :
    (afterLow s).pc=(if j.val+1=stop.val then 0x15e4 else 0x15c4) := by
  let u:=storeLow (preLow.res.toState s)
  have ep: postLow.res.pc = E.ite .ne (.bin .add (.reg .x5) (.c 4)) (.reg .x17) (.c 0x15c4) (.c 0x15e4) := rfl
  change (postLow.res.toState u).pc=_
  simp only [Result.toState,SymState.toState_pc,ep,E.eval,CmpOp.eval,BinOp.eval]
  have x5:u.getReg .x5=slot j.val:=pos
  have x17:u.getReg .x17=slot stop.val:=bound
  apply branch
  simp only [bne_eq,x5,x17,wordResult,(slotFacts j).2.1,cmpSlot]


theorem nextHigh (s : MachineState) (j : Fin 24) (stop : Fin 25)
    (pos:s.getReg .x13=W j.val) (bound:s.getReg .x12=W stop.val) :
    (afterHigh s).pc=(if j.val+1=stop.val then 0x1698 else 0x166c) := by
  let u:=storeHigh (preHigh.res.toState s)
  have ep: postHigh.res.pc = E.ite .ne (.bin (.w .add) (.reg .x13) (.c 1)) (.reg .x12) (.c 0x166c) (.c 0x1698) := rfl
  change (postHigh.res.toState u).pc=_
  simp only [Result.toState,SymState.toState_pc,ep,E.eval,CmpOp.eval,BinOp.eval]
  have x13:u.getReg .x13=W j.val:=pos
  have x12:u.getReg .x12=W stop.val:=bound
  apply branch
  simp only [bne_eq,x13,x12,wordResult]
  change (!( ((W j.val).truncate 32 + 1).signExtend 64 == W stop.val)) = _
  rw [(slotFacts j).2.2.2,cmpIndex]


theorem validSlot (j : Fin 24) : accessValid (slot j.val) 4=true := (slotFacts j).1
end ShrincsGolfCandidate.Sparse2928.VerifyWotsBodies
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsBodies.valueLow
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsBodies.valueHigh
