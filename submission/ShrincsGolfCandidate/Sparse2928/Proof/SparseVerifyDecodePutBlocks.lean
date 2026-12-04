import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeDigit
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord
set_option maxRecDepth 10000
shrincs_block address := symRunAux {} (Images.verifyCode.drop 227) 0x138c 3 SymState.init
shrincs_block moveNext := symRunAux {} (Images.verifyCode.drop 231) 0x139c 4 SymState.init
theorem address_steps (s : MachineState) (pc:s.pc=0x138c) :
    Steps Images.verifyImage s 3 3 (address.res.toState s) :=
  block_steps address (codeAt_drop Images.verifyImage 0x138c 227 rfl (by decide)) trivial (init_entry s pc)
theorem move_steps (s : MachineState) (pc:s.pc=0x139c) :
    Steps Images.verifyImage s 4 4 (moveNext.res.toState s) :=
  block_steps moveNext (codeAt_drop Images.verifyImage 0x139c 231 rfl (by decide)) trivial (init_entry s pc)
def storeState (s : MachineState) := (s.setWord32 (s.getReg .x8) ((s.getReg .x21).truncate 32)).setPC (s.pc+4)
theorem store_steps (s : MachineState) (pc:s.pc=0x1398) (valid:accessValid (s.getReg .x8) 4=true) :
    Steps Images.verifyImage s 1 1 (storeState s) := by
  have get : fetch Images.verifyImage s=some (.base (.SW .x8 .x21 0)) := by
    unfold fetch;rw [pc];rfl
  apply Steps.step get _ (Steps.refl _)
  change (if memoryArgumentsValid s (.SW .x8 .x21 0) then _ else _) = _
  have ok : memoryArgumentsValid s (.SW .x8 .x21 0)=true := by
    change accessValid (s.getReg .x8+0) 4=true
    simpa using valid
  rw [ok]
  change some ((s.setWord32 (s.getReg .x8+0) ((s.getReg .x21).truncate 32)).setPC (s.pc+4)) = _
  exact congrArg (fun a : Word => some ((s.setWord32 a ((s.getReg .x21).truncate 32)).setPC (s.pc+4))) (BitVec.add_zero _)
def outBase (j : Nat) := 0xffeb08+100+20*j
def slot (j k : Nat) := W (outBase j+4*k)
def count (j : Nat) := if j=10 then 4 else 5
def afterPut (s : MachineState) := moveNext.res.toState (storeState (address.res.toState s))

private theorem validAddress : ∀ (j : Fin 11) (k : Fin 5),
    accessValid (slot j k) 4=true ∧ W (outBase j)+((W k)<<<2#64)=slot j k := by decide +kernel

theorem x8_addr (s : MachineState) (j : Fin 11) (k : Fin 5)
    (hr : s.getReg .x18 = W (outBase j)) (hk : s.getReg .x8=W k) :
    (address.res.toState s).getReg .x8 = slot j k := by
  change s.getReg .x18+(s.getReg .x8<<<2#64)=_
  rw [hr,hk];exact (validAddress j k).2

theorem execute (s : MachineState) (j : Fin 11) (k : Fin 5) (pc : s.pc=0x138c)
    (hr : s.getReg .x18 = W (outBase j)) (hk : s.getReg .x8=W k) :
    Steps Images.verifyImage s 8 8 (afterPut s) :=
  ((address_steps s pc).trans (store_steps _ rfl ((x8_addr s j k hr hk) ▸ (validAddress j k).1))).trans
    (move_steps _ rfl)

theorem memory (s : MachineState) (j : Fin 11) (k : Fin 5)
    (hr : s.getReg .x18 = W (outBase j)) (hk : s.getReg .x8=W k) :
    (afterPut s).mem=(s.setWord32 (slot j k) ((s.getReg .x21).truncate 32)).mem := by
  change ((address.res.toState s).setWord32 ((address.res.toState s).getReg .x8) _).mem=_
  rw [x8_addr s j k hr hk];rfl

theorem frame (s : MachineState) (r : Reg) (hr : r∉[Reg.x8,.x20,.x22,.x30]) :
    (afterPut s).getReg r=s.getReg r := by
  cases r <;> first | exact False.elim (hr (by decide)) | rfl

theorem nextSlot (s : MachineState) (k : Nat) (hk : s.getReg .x8=W k) :
    (afterPut s).getReg .x8 = W (k+1) := by
  change s.getReg .x8 + 1#64=_
  rw [hk];exact BitVec.ofNat_add_ofNat k 1

theorem nextTable (s : MachineState) (base : Nat) (ht:s.getReg .x20=W base) :
    (afterPut s).getReg .x20=W (base+34) := by
  change s.getReg .x20+34#64=_
  rw [ht];exact BitVec.ofNat_add_ofNat base 34

theorem nextSum (s : MachineState) (sum digit : Nat) (hs:s.getReg .x30=W sum)
    (hv:s.getReg .x21=W digit) (small:sum<2^31) (sub:digit≤sum) :
    (afterPut s).getReg .x30=W (sum-digit) := by
  change ((s.getReg .x30).truncate 32-(s.getReg .x21).truncate 32).signExtend 64=_
  rw [hs,hv];exact VerifyDecodePick.subword sum digit small sub

private theorem ifs (p q : Prop) [Decidable p] [Decidable q] (u v : Word) (h:p↔q) :
    (if p then u else v)=(if q then u else v) := by
  by_cases a:p
  · simp only [if_pos a,if_pos (h.mp a)]
  · simp only [if_neg a,if_neg (fun b => a (h.mpr b))]

theorem stop (s : MachineState) (j : Fin 11) (k : Fin 5) (hk:s.getReg .x8=W k)
    (ht:s.getReg .x19=W (count j)) :
    (afterPut s).pc=(if k.val+1=count j then 0x12b8 else 0x13ac) := by
  let a:=storeState (address.res.toState s)
  have ep : moveNext.res.pc=E.ite .eq (.reg .x22) (.reg .x19) (.c 0x12b8) (.c 0x13ac) := rfl
  change (moveNext.res.toState a).pc=_
  simp only [Result.toState,SymState.toState_pc,ep,E.eval,CmpOp.eval]
  have x22 : a.getReg .x22=W (k.val+1) := nextSlot s k hk
  have x19 : a.getReg .x19=W (count j) :=ht
  apply ifs
  rw [x22,x19]
  have fin : ∀ (j : Fin 11) (k : Fin 5), (W (k.val+1) == W (count j))=decide (k.val+1=count j) := by decide +kernel
  rw [fin]
  simp
end ShrincsGolfCandidate.Sparse2928.VerifyDecodePut
