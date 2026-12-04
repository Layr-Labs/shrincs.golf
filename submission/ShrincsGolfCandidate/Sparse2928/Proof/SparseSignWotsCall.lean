import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsRequest
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestTail
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicSign
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsExit
namespace ShrincsGolfCandidate.Sparse2928.SignWotsCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits
set_option maxRecDepth 16000
set_option maxHeartbeats 750000
abbrev W := BitVec.ofNat 64
def cap (l : Fin 4) := _root_.Sparse2928.trialCount (some l)
def addr (l : Fin 4) := W (0xfff25c+4*l.val)
def ctr (s : MachineState) (l : Fin 4) (n : Nat) := s.getWord32 (addr l)=BitVec.ofNat 32 n
def safe (a : Word) := (a.toNat<0xffde80 ∨ 0xffdee0≤a.toNat) ∧ (a.toNat<0xffdf00 ∨ 0xffdf78≤a.toNat)
instance (a:Word) : Decidable (safe a) := by unfold safe;infer_instance
theorem caps : ∀ l:Fin 4,cap l≤2^23 ∧ 0<cap l ∧ htCtrBits l<32 := by decide +kernel
structure Registers (s : MachineState) (l : Fin 4) (lf : BitVec 12) (tree : Word) : Prop where
  sp : s.getReg .x2=SignWotsBlocks.caller
  treeReg : s.getReg .x9=tree
  slot : s.getReg .x18=addr l
  leaf : s.getReg .x19=lf.setWidth 64
  layer : s.getReg .x20=(BitVec.ofNat 4 l.val).setWidth 64
  one : s.getReg .x25=1
  bits : s.getReg .x27=W (htCtrBits l)
structure Source (s : MachineState) (n:Node129) : Prop where
  lo : s.getMem 0xffe0d8=n.1
  hi : s.getMem 0xffe0e0=n.2.1
  top : s.getMem 0xffe0e8=n.2.2.setWidth 64
def neighbor (l : Fin 4) := (addr l) ^^^ (4#64)
structure Frame (s t : MachineState) (l : Fin 4) : Prop where
  regs : SignWotsExit.Saved s t
  half : t.getWord32 (neighbor l)=s.getWord32 (neighbor l)
  mem : ∀ a,safe a → a≠alignToDword (addr l) → t.getMem a=s.getMem a
theorem Frame.trans {s t u l} (a:Frame s t l) (b:Frame t u l) : Frame s u l :=
  ⟨fun r hr=>(b.regs r hr).trans (a.regs r hr),b.half.trans a.half,fun q h n=>(b.mem q h n).trans (a.mem q h n)⟩
theorem kept {s t l lf tree} (a:Frame s t l) (h:Registers s l lf tree) (sp:t.getReg .x2=SignWotsBlocks.caller) :
    Registers t l lf tree :=
  ⟨sp,(a.regs _ (by decide)).trans h.treeReg,(a.regs _ (by decide)).trans h.slot,(a.regs _ (by decide)).trans h.leaf,
    (a.regs _ (by decide)).trans h.layer,(a.regs _ (by decide)).trans h.one,(a.regs _ (by decide)).trans h.bits⟩
theorem limits : ∀ l:Fin 4, 0xfff258≤(alignToDword (addr l)).toNat ∧ (alignToDword (addr l)).toNat<0xfff270 := by decide +kernel
theorem original {s t l root} (a:Frame s t l) (h:Source s root) : Source t root := by
  have bound:=limits l
  have ne (q : Word) (small:q.toNat<0xfff258) : q≠alignToDword (addr l) := by intro eq;rw [eq] at small;omega
  exact ⟨(a.mem _ (by decide) (ne _ (by decide))).trans h.lo,(a.mem _ (by decide) (ne _ (by decide))).trans h.hi,
    (a.mem _ (by decide) (ne _ (by decide))).trans h.top⟩
theorem table {s t l} (a:Frame s t l) (h:SignDecodeData.Present s) : SignDecodeData.Present t := by
  intro q valid;have b:=limits l
  have ne:q≠alignToDword (addr l):=by intro eq;rw [eq] at valid;omega
  exact (a.mem q (by unfold safe;omega) ne).trans (h q valid)

shrincs_block callWord := pathRun {} Images.signImage 0x1448 14 0x29a0 (pin SymState.init .x2 SignWotsBlocks.caller)

theorem run (s : MachineState) (l : Fin 4) (lf : BitVec 12) (tree : Word) (root : Node129) (n : Nat)
    (pc:s.pc=0x29a0) (r:Registers s l lf tree) (src:Source s root) (atN:s.getReg .x14=W n) (bound:n<2^24) :
    ∃ t,Steps Images.signImage s 12 12 t ∧ SignWotsRequest.Input t l lf (BitVec.ofNat 24 n) tree root ∧
      t.getReg .x1=0x29d0 ∧ SignWotsExit.Saved s t ∧ ∀ a,a.toNat<0xffdf00 ∨ 0xffdf18≤a.toNat → t.getMem a=s.getMem a := by
  have path:=path_steps callWord (s:=s) trivial (pin_entry (init_entry s pc) r.sp)
  have nword : W n=(BitVec.ofNat 24 n).setWidth 64 := (BitVec.setWidth_ofNat_of_le_of_lt (by decide) bound).symm
  refine ⟨_,path,⟨rfl,rfl,rfl,rfl,r.layer,r.leaf,atN.trans nword,r.treeReg,src.lo,src.hi,src.top⟩,rfl,?_,?_⟩
  · intro q h;cases q <;> first | rfl | exact False.elim (absurd h (by decide))
  · intro q h;exact result_frame_outside_constants callWord.res s 0xffdf00 0xffdf18 q h (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.SignWotsCall
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsCall.run
