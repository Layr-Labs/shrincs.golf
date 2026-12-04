import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyVtree
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestPublic
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def index (pos:Fin (2^36)) (l:Fin 4):Nat:=pos.val/2^(_root_.Sparse2928.layerShift l)
def leaf (pos:Fin (2^36)) (l:Fin 4):Fin 1024:=⟨index pos l%2^(htH l), by
  have n:2^(htH l)≤1024:=(by decide +kernel :∀ l:Fin 4,2^(htH l)≤1024) l
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) n⟩
def tree (pos:Fin (2^36)) (l:Fin 4):Word:=W (index pos l/2^(htH l))
def ctr (p:Wire.Decoded) (l:Fin 4):BitVec 24:=BitVec.ofNat 24 (PublicVerify.counter p l)
abbrev stackSafe (a:Word):Prop:=a.toNat<0xffe5f0 ∨ 0xffeb00≤a.toNat

structure Public (s:MachineState) (p:Wire.Decoded) (pk:PublicKey):Prop where
  returnState:VerifyTail.Return s
  pkReg:s.getReg .x8=32
  pkWords:∀ j:Fin 2,s.getMem (W (32+8*j.val))=pk.extractLsb' (64*j.val) 64
  nodes:∀ j:Fin 180,VerifyWireStep.At s p j
  counters:∀ j:Fin 5,VerifyWireCounterRun.tail s j=VerifyWireCounters.counter p j
  data:VerifyDecodeData.Present s

theorem Public.of_frame {s:MachineState} {p:Wire.Decoded} {pk:PublicKey} (f:VerifyLaunch.Frame s p pk):Public s p pk:=
  ⟨f.ret,f.pubKeyPtr,f.pubKey,f.values,f.counters,f.data⟩
theorem Public.move {s t:MachineState} {p:Wire.Decoded} {pk:PublicKey} (f:Public s p pk)
    (sp:t.getReg .x2=0xffea70) (key:t.getReg .x8=32) (mem:∀ a,stackSafe a→t.getMem a=s.getMem a):Public t p pk:=by
  refine ⟨⟨sp,(mem _ (by decide)).trans f.returnState.innermost,(mem _ (by decide)).trans f.returnState.outermost⟩,
    key,?_,?_,?_,fun a ge=>(mem a (.inr (by omega))).trans (f.data a ge)⟩
  · intro j
    exact (mem _ ((by decide +kernel :∀ j:Fin 2,stackSafe (W (32+8*j.val))) j)).trans (f.pkWords j)
  · intro j
    have b:∀ j:Fin 180,stackSafe (VerifyWirePayload.slot j) ∧ stackSafe (VerifyWirePayload.slot j+8) ∧
        stackSafe (VerifyWirePayload.slot j+16):=by decide +kernel
    exact ⟨(mem _ (b j).1).trans (f.nodes j).1,(mem _ (b j).2.1).trans (f.nodes j).2.1,
      (mem _ (b j).2.2).trans (f.nodes j).2.2⟩
  · intro j;unfold VerifyWireCounterRun.tail
    rw [mem _ ((by decide +kernel :∀ j:Fin 5,stackSafe (W (0xfffda8+8*(j.val/2)))) j)]
    exact f.counters j

structure State (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (pos:Fin (2^36)) (l:Fin 4) (root:Node129) : Prop where
  history:Public s p pk
  pc:s.pc=0x214c
  layer:s.getReg .x18=W l.val
  indexReg:s.getReg .x19=W (index pos l)
  counter:s.getReg .x20=W (0xfffdac+4*l.val)
  table:s.getReg .x21=W (0xfffe2c+16*l.val)
  node:s.getReg .x22=0xffecc8
  remaining:s.getReg .x23=W (4-l.val)
  offset:s.getReg .x24=W (PublicVerify.htStart l)
  one:s.getReg .x25=1
  value:VerifyForestClose.Stored s root

shrincs_block bootstrap := pathRun {} Images.verifyImage 0x214c 9 0x2128 (pin SymState.init .x2 0xffea70)
theorem initial (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (co:DigestGate.Coordinates) (root:Node129)
    (h:VerifyForestPublic.Ready s co p pk root):let t:=bootstrap.res.toState s
    Steps Images.verifyImage s 9 9 t ∧ State t p pk co.1 0 root:=by
  intro t
  refine ⟨path_steps bootstrap trivial (pin_entry (init_entry s h.pc) h.frame.ret.sp),⟨?_,rfl,rfl,?_,?_,rfl,?_,rfl,rfl,rfl,h.root⟩⟩
  · exact (Public.of_frame h.frame).move rfl h.frame.pubKeyPtr (fun _ _=>rfl)
  · change s.getMem 0xffeb08=W (co.1.val/2^0);simpa using h.fields.pos
  · change s.getReg .x20+4=_;rw [h.frame.counterPtr];rfl
  · change s.getReg .x9+16=_;rw [h.frame.signature];rfl

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop.initial
