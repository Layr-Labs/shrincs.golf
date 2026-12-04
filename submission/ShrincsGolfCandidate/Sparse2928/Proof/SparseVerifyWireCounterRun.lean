import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireCounterBits
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeReadbackWord
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireCounterRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWireFields VerifyWireCounterCode VerifyWireCounterBits
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

def tail (s : MachineState) (j : Fin 5) : BitVec 32 :=
  extractWord32 (s.getMem (BitVec.ofNat 64 (0xfffda8+8*(j.val/2)))) (j.val%2)

def touched (a : Word) := a.toNat<0xfffda8 ∨ 0xfffdc0≤a.toNat
def changeLane (s : MachineState) (target : Option (Fin 5 × Reg)) (j : Fin 5) :=
  match target with
  | none => tail s j
  | some (k,r) => if j=k then (s.getReg r).truncate 32 else tail s j

structure Common (s t : MachineState) : Prop where
  sp : t.getReg .x2=s.getReg .x2
  msg : t.getReg .x8=s.getReg .x8
  pk : t.getReg .x11=s.getReg .x11
  fixed : t.getReg .x9=80
  ctr : t.getReg .x18=0xfffda8
  ram (a : Word) (elsewhere : touched a) : t.getMem a=s.getMem a

theorem public_words {s t : MachineState} (w : Wire.Signature) (mem : PublicWords s w) (h : Common s t) : PublicWords t w :=
  fun j=>(h.ram _ (Or.inl (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).trans (mem j)

structure Part (s t : MachineState) (w : Wire.Signature) (stop : Word) (counter : Word)
    (p n : Nat) (out : Reg) (write : Option (Fin 5 × Reg)) : Prop where
  pc : t.pc=stop
  cursor : t.getReg .x10=counter
  value : t.getReg out=(w.extractLsb' p n).setWidth 64
  stored (j : Fin 5) : tail t j=changeLane s write j
  frame : Common s t

theorem f_run (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (pc : s.pc=0x2558)
    (src : s.getReg .x9=80) (cursor : s.getReg .x10=23306) (dst : s.getReg .x18=0xfffda8) :
    ∃ t,Steps Images.verifyImage s f.res.steps f.res.cycles t ∧ Part s t w 0x2594 23306 23306 25 .x13 none := by
  refine ⟨_,path_steps f (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) cursor) dst),
    rfl,rfl,(f_field s).trans (read s w mem 23306 25 (by decide) (by decide)),?_,⟨rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  · intro j;rfl
  · intro a _;rfl

theorem h0_run (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (pc : s.pc=0x2594)
    (src : s.getReg .x9=80) (cursor : s.getReg .x10=23306) (dst : s.getReg .x18=0xfffda8) :
    ∃ t,Steps Images.verifyImage s h0.res.steps h0.res.cycles t ∧ Part s t w 0x25d4 23306 23331 23 .x12 (some (0,.x13)) := by
  refine ⟨_,path_steps h0 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) cursor) dst),
    rfl,rfl,(h0_field s).trans (read s w mem 23331 23 (by decide) (by decide)),?_,⟨rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  · intro j;fin_cases j
    · exact VerifyDecodeReadback.word_halves (s.getMem 0xfffda8) ((s.getReg .x13).truncate 32) 0 0
    · exact VerifyDecodeReadback.word_halves (s.getMem 0xfffda8) ((s.getReg .x13).truncate 32) 1 0
    · rfl
    · rfl
    · rfl
  · intro a h;exact result_frame_outside_constants h0.res s 0xfffda8 0xfffdc0 a h (by decide +kernel)

theorem h1_run (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (pc : s.pc=0x25d4)
    (src : s.getReg .x9=80) (cursor : s.getReg .x10=23306) (dst : s.getReg .x18=0xfffda8) :
    ∃ t,Steps Images.verifyImage s h1.res.steps h1.res.cycles t ∧ Part s t w 0x2614 23306 23354 23 .x13 (some (1,.x12)) := by
  refine ⟨_,path_steps h1 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) cursor) dst),
    rfl,rfl,(h1_field s).trans (read s w mem 23354 23 (by decide) (by decide)),?_,⟨rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  · intro j;fin_cases j
    · exact VerifyDecodeReadback.word_halves (s.getMem 0xfffda8) ((s.getReg .x12).truncate 32) 0 1
    · exact VerifyDecodeReadback.word_halves (s.getMem 0xfffda8) ((s.getReg .x12).truncate 32) 1 1
    · rfl
    · rfl
    · rfl
  · intro a h;exact result_frame_outside_constants h1.res s 0xfffda8 0xfffdc0 a h (by decide +kernel)

theorem h2_run (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (pc : s.pc=0x2614)
    (src : s.getReg .x9=80) (cursor : s.getReg .x10=23306) (dst : s.getReg .x18=0xfffda8) :
    ∃ t,Steps Images.verifyImage s h2.res.steps h2.res.cycles t ∧ Part s t w 0x2654 23306 23377 23 .x12 (some (2,.x13)) := by
  refine ⟨_,path_steps h2 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) cursor) dst),
    rfl,rfl,(h2_field s).trans (read s w mem 23377 23 (by decide) (by decide)),?_,⟨rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  · intro j;fin_cases j
    · rfl
    · rfl
    · exact VerifyDecodeReadback.word_halves (s.getMem 0xfffdb0) ((s.getReg .x13).truncate 32) 0 0
    · exact VerifyDecodeReadback.word_halves (s.getMem 0xfffdb0) ((s.getReg .x13).truncate 32) 1 0
    · rfl
  · intro a h;exact result_frame_outside_constants h2.res s 0xfffda8 0xfffdc0 a h (by decide +kernel)

theorem h3_run (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (pc : s.pc=0x2654)
    (src : s.getReg .x9=80) (cursor : s.getReg .x10=23306) (dst : s.getReg .x18=0xfffda8) :
    ∃ t,Steps Images.verifyImage s h3.res.steps h3.res.cycles t ∧ Part s t w 0x2694 23422 23400 22 .x13 (some (3,.x12)) := by
  refine ⟨_,path_steps h3 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) cursor) dst),
    rfl,rfl,(h3_field s).trans (read s w mem 23400 22 (by decide) (by decide)),?_,⟨rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  · intro j;fin_cases j
    · rfl
    · rfl
    · exact VerifyDecodeReadback.word_halves (s.getMem 0xfffdb0) ((s.getReg .x12).truncate 32) 0 1
    · exact VerifyDecodeReadback.word_halves (s.getMem 0xfffdb0) ((s.getReg .x12).truncate 32) 1 1
    · rfl
  · intro a h;exact result_frame_outside_constants h3.res s 0xfffda8 0xfffdc0 a h (by decide +kernel)

end ShrincsGolfCandidate.Sparse2928.VerifyWireCounterRun
