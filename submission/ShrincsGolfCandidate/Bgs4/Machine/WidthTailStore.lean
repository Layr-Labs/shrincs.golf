import ShrincsGolfCandidate.Bgs4.Machine.WidthTailCode
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def atPtr : SymState := {SymState.init with regs:=RegFile.init.set .x8 (.c 3040)}
shrincs_block writer := symRunAux {} writeCode 0x2b60#64 30 atPtr
def w1 (h f : Word) := (f <<< 55) ||| h
def w2 (f a b c : Word) := ((f >>> 9 ||| (((a <<< 45) >>> 45) <<< 16)) ||| (((b <<< 45) >>> 45) <<< 35)) ||| (c <<< 54)
def w3 (c d r : Word) := (((c <<< 45) >>> 55) ||| (((d <<< 44) >>> 44) <<< 9)) ||| (r <<< 29)
def placed (s : MachineState) (x y z w a : Word) : Word :=
  if a=3064#64 then replaceByte (replaceWord32 (s.getMem 3064#64) 0 (w.truncate 32)) 4 ((w >>> 32).truncate 8)
  else if a=3056#64 then z else if a=3048#64 then y else if a=3040#64 then x else s.getMem a

theorem store_run {img : Image} (loaded : CodeAt img 0x2a30 code) (s : MachineState)
    (pc : s.pc=0x2b60#64) (ptr : s.getReg .x8=3040#64) :
    ∃ t, Steps img s 29 29 t ∧ t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧
      t.getReg .x10=(if (0#64).ult (s.getReg .x22) then 1 else 0) ∧
      ∀ a,t.getMem a=placed s (s.getReg .x19) (w1 (s.getReg .x20) (s.getReg .x11))
        (w2 (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) (s.getReg .x14))
        (w3 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16)) a := by
  have atWrite : CodeAt img 0x2b60 writeCode := CodeAt.sub loaded 76 29 (by decide)
  have same : atPtr.toState s 0x2b60=s := by
    apply MachineState.ext' <;> try rfl
    · funext r;cases r <;> first | rfl | exact ptr.symm
    · exact pc.symm
  have run := (symRunAux_sound {} img s writeCode 0x2b60 30 atPtr writer.res writer atWrite
    (by intro o ho;cases ho)).1
  rw [same] at run
  refine ⟨_,run,rfl,rfl,?_⟩
  intro a
  simp only [Result.toState_getMem,writer.res,memEval,Addr.eval,E.eval,BinOp.eval,
    StoreKind.merge,w1,w2,w3,placed]
  rfl
#print axioms store_run
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
