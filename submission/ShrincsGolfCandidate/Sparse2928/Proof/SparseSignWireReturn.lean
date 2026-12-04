import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireTransfer
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWireOffsets
namespace ShrincsGolfCandidate.Sparse2928.SignWireReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon SignWireCopy
set_option maxRecDepth 18000
set_option maxHeartbeats 800000
abbrev base : Nat := 0xfff270
abbrev wrapperSP : Word := 0xffe160
def init := pin (pin SymState.init .x2 wrapperSP) .x8 80
shrincs_block beginCopy := pathRun {} Images.signImage 0x2ee4 12 0x2e9c init
def entry := pin (pin SymState.init .x1 0x2eb8) .x2 wrapperSP
shrincs_block ret := pathRun {} Images.signImage 0x2ed4 10 0x2efc entry
shrincs_block halt := pathRun {} Images.signImage 0 4 0x1014 (pin SymState.init .x10 1)
shrincs_block jump := pathRun {} Images.signImage 0x1014 1 0x2ed4 (pin SymState.init .x1 0x1014)
def GoodEnd (t : MachineState) (sig : Wire.Signature) : Prop :=
  fetch Images.signImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=0 ∧ readBuffer t 80 2928=sig

theorem run (s : MachineState) (sig : Wire.Signature) (pc:s.pc=0x2e9c)
    (sp:s.getReg .x2=wrapperSP) (out:s.getReg .x8=80) (ra:s.getMem 0xfffde8=0x1014)
    (result:readBuffer s base 2928=sig) :
    ∃ k c t,Steps Images.signImage s k c t ∧ k≤17600 ∧ c≤17600 ∧ GoodEnd t sig := by
  let v:=beginCopy.res.toState s
  have a:=path_steps beginCopy (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) sp) out)
  have same: v.mem=s.mem:=rfl
  obtain ⟨z,b,pcz,cp⟩:=full v base 80 2928 (by decide) (by decide) (Or.inr (by decide)) ⟨rfl,rfl,rfl,rfl⟩
  have regs:z.getReg .x1=0x2eb8:=cp.regs _ (by decide)
  have stack:z.getReg .x2=wrapperSP:=cp.regs _ (by decide)
  have saved:z.getMem 0xfffde8=0x1014 := (cp.other_word 0xfffde8 (by decide) (by decide) (Or.inr (by decide))).trans ra
  let u:=ret.res.toState z
  have c:=path_steps ret (s:=z) trivial (pin_entry (pin_entry (init_entry z pcz) regs) stack)
  have retPC : u.pc=0x2ed4:=rfl
  have r : u.getReg .x1=0x1014:=saved
  have d:=path_steps jump (s:=u) trivial (pin_entry (init_entry u retPC) r)
  let y:=jump.res.toState u
  have e:=path_steps halt (s:=y) trivial (pin_entry (init_entry y rfl) rfl)
  let t:=halt.res.toState y
  have b' : readBuffer t 80 2928 = readBuffer z 80 2928 := rfl
  have start : readBuffer v base 2928 = readBuffer s base 2928 := rfl
  exact ⟨_,_,t,((((a.trans b).trans c).trans d).trans e),by decide +kernel,by decide +kernel,
    path_ecall halt trivial rfl,rfl,rfl,b'.trans ((cp.buffer (by decide)).trans (start.trans result))⟩
end ShrincsGolfCandidate.Sparse2928.SignWireReturn
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireReturn.run
