import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireState
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireHigh
namespace ShrincsGolfCandidate.Sparse2928.SignWireSlotNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireState
open SignWirePayload (src dst)
open SignWireBit (W)

def lowMem (s : MachineState) (i : Fin 180) (a : Word) := if a=dst i then s.getMem (src i) else
  if a=dst i+8 then s.getMem (src i+8) else s.getMem a
def nextMem (s : MachineState) (i : Fin 180) := if (Wire.lane i).isSome then
  SignWireBit.ram (lowMem s i) (SignWireHigh.writtenBit i.val) (s.getMem (src i+16)) else lowMem s i

theorem geometry : ∀ i : Fin 180, W (0xffe188+24*i.val)=src i+16 ∧ W (0xfff28f+16*i.val)=dst i+15 ∧
    W (0xffe188+24*i.val)≠dst i ∧ W (0xffe188+24*i.val)≠dst i+8 := by decide +kernel

theorem payload (s : MachineState) (i : Fin 180) (loop : Loop s i.val) :
    ∃ t, Steps Images.signImage s 32 32 t ∧ t.pc=0x2c64 ∧
      (∀ r,SignWirePayload.held r → t.getReg r=s.getReg r) ∧ t.mem=lowMem s i := by
  have pc:=loop.pc.trans (if_neg (Nat.ne_of_lt i.isLt))
  have hs:s.getReg .x13=src i+16 := loop.row.src.trans (geometry i).1
  have hd:s.getReg .x14=dst i+15 := loop.row.dst.trans (geometry i).2.1
  have path:=path_steps SignWirePayload.storePair (SignWirePayload.valid s i hs hd) (SignWirePayload.entry s pc)
  have read:=SignWirePayload.words s
  have d0:s.getReg .x14-15=dst i:=by rw [hd];simp
  have s0:s.getReg .x13+(-16)=src i:=by rw [hs,BitVec.add_assoc];simp
  have s1:s.getReg .x13+(-8)=src i+8:=by rw [hs,BitVec.add_assoc];rfl
  rw [d0,s0,s1] at read
  refine ⟨_,path,rfl,SignWirePayload.regs s,?_⟩
  funext a;unfold lowMem
  split
  next h=>rw [h];exact read.1
  next h=>
    split
    next e=>rw [e];exact read.2
    next e=>apply SignWirePayload.frame s a <;> simpa only [d0]

set_option maxRecDepth 18000
set_option maxHeartbeats 850000

theorem run (s : MachineState) (i : Fin 180) (loop : Loop s i.val) :
    ∃ k c t,Steps Images.signImage s k c t ∧ k≤72 ∧ c≤72 ∧ Loop t (i.val+1) ∧ t.mem=nextMem s i := by
  obtain ⟨u,body,uPC,uR,uM⟩:=payload s i loop
  have hin:SignWireHigh.Input u i := by
    refine ⟨uPC,?_⟩;intro r;cases r
    case x8 => exact (uR _ (by decide) |>.trans loop.out).symm
    case x10 => exact (uR _ (by decide) |>.trans loop.bitpos).symm
    case x11 => exact (uR _ (by decide) |>.trans loop.row.a).symm
    case x12 => exact (uR _ (by decide) |>.trans loop.row.b).symm
    case x13 => exact (uR _ (by decide) |>.trans loop.row.src).symm
    case x15 => exact (uR _ (by decide) |>.trans loop.row.rel).symm
    case x16 => exact (uR _ (by decide) |>.trans loop.k59).symm
    case x17 => exact (uR _ (by decide) |>.trans loop.k54).symm
    case x6 => exact (uR _ (by decide) |>.trans loop.k90).symm
    case x7 => exact (uR _ (by decide) |>.trans loop.k120).symm
    case x28 => exact (uR _ (by decide) |>.trans loop.k152).symm
    all_goals rfl
  obtain ⟨k,c,v,route,kb,cb,done⟩:=SignWireHigh.run u i hin
  have preserved (r : Reg) (h : r∈SignWireHigh.preserved) (orig:SignWirePayload.held r) :=
    (done.regs r h).trans (uR r orig)
  have row:SignWireAdvance.Row v i.val:=⟨(preserved _ (by decide) (by decide)).trans loop.row.a,
    (preserved _ (by decide) (by decide)).trans loop.row.b,(preserved _ (by decide) (by decide)).trans loop.row.src,
    (preserved _ (by decide) (by decide)).trans loop.row.dst,(preserved _ (by decide) (by decide)).trans loop.row.rel,
    (preserved _ (by decide) (by decide)).trans loop.row.limit⟩
  obtain ⟨t,step,advance⟩:=SignWireAdvance.run v i done.pc row
  have r (q : Reg) (h : SignWireAdvance.held q) (h' : q∈SignWireHigh.preserved) (h'' : SignWirePayload.held q) :=
    (advance.regs q h).trans (preserved q h' h'')
  refine ⟨_,_,t,(body.trans route).trans step,by omega,by omega,⟨advance.pc,advance.row,
    (r _ (by decide) (by decide) (by decide)).trans loop.out,(advance.regs _ (by decide)).trans done.cursor,
    (r _ (by decide) (by decide) (by decide)).trans loop.k59,(r _ (by decide) (by decide) (by decide)).trans loop.k54,
    (r _ (by decide) (by decide) (by decide)).trans loop.k90,(r _ (by decide) (by decide) (by decide)).trans loop.k120,
    (r _ (by decide) (by decide) (by decide)).trans loop.k152,(r _ (by decide) (by decide) (by decide)).trans loop.sp,
    (r _ (by decide) (by decide) (by decide)).trans loop.ctr⟩,?_⟩
  have equal:(SignWireHigh.source i).eval u=s.getMem (src i+16) := by
    change u.mem (W (0xffe188+24*i.val))=_
    rw [uM];unfold lowMem
    rw [if_neg (geometry i).2.2.1,if_neg (geometry i).2.2.2,(geometry i).1]
  rw [advance.mem,done.mem]
  unfold SignWireHigh.memory nextMem
  rw [equal,uM]
end ShrincsGolfCandidate.Sparse2928.SignWireSlotNative
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireSlotNative.run
