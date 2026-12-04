import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRuntime
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestGuardResume
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestCarry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows VerifyForestRuntime
open VerifyDecodeRouteLow (edge)
open VerifyForestEdge (wn)
set_option maxRecDepth 15000
set_option maxHeartbeats 700000
structure Aux (s:MachineState) : Prop where
  mask : s.getReg .x7=0xffffffff
  one : s.getReg .x16=1
  sig : s.getMem (sp+8)=0xffecb8
  readerPtr : s.getMem (sp+40)=reader
  dest : s.getMem (sp+48)=result

def safeHere (a:Word) := safe a ∧ (a.toNat<0xffe7e0 ∨ 0xffe810≤a.toNat) ∧ (a.toNat<result.toNat ∨ result.toNat+24≤a.toNat)

theorem cacheMove {s t l a p} (h:Cache s l a p) (f:∀k,safeHere k→t.getMem k=s.getMem k) : Cache t l a p := by
  have dig : ∀j:Fin 5,safeHere (alignToDword (localDigit j.val)) :=by unfold safeHere safe;decide +kernel
  have node : ∀l:Fin 11,∀j:Fin 5,safeHere (recordAddr l.val j.val) ∧ safeHere (recordAddr l.val j.val+8) ∧ safeHere (recordAddr l.val j.val+16) :=by unfold safeHere safe;decide +kernel
  have spill: ∀k:Fin 7,safeHere (spillAt k):=by unfold safeHere safe;decide +kernel
  refine ⟨?_,?_,fun k=>(f _ (spill k)).trans (h.saves k)⟩
  · intro j d
    have u:t.getWord32 (localDigit j.val)=s.getWord32 (localDigit j.val) := by unfold MachineState.getWord32;rw [f _ (dig j)]
    rw [u];exact h.digits j d
  · intro j
    obtain ⟨lo,hi,bit⟩:=h.nodes j
    obtain ⟨x,y,z⟩:=node l j
    exact ⟨(f _ x).trans lo,(f _ y).trans hi,(f _ z).trans bit⟩

theorem initialCache (s:MachineState) (l:Fin 11) (c:DigestGate.Coordinates) (p:Wire.Decoded)
    (d:Source s c p) (aux:Aux s) : Cache ((prog l).toState s) l c p := by
  let m:=(prog l).toState s
  constructor
  · intro j bound
    rw [copied s l j]
    have capped : count l j.val < 12 := by unfold count;split <;> first | decide | (split <;> decide)
    exact sx _ _ (d.digit l j bound) (by have:=wordBound c l j bound;omega)
  · intro j
    obtain ⟨ax,ay,az⟩:=d.node l j
    have f (a:Word) (ok:src+64≤a.toNat) : m.getMem a=s.getMem a := by
      apply result_frame_outside_constants (prog l) s sp.toNat (src+64) a (Or.inr ok)
      fin_cases l <;> decide +kernel
    have bound : ∀l:Fin 11,∀j:Fin 5,src+64≤(recordAddr l.val j.val).toNat ∧ src+64≤(recordAddr l.val j.val+8).toNat ∧ src+64≤(recordAddr l.val j.val+16).toNat :=by decide +kernel
    exact ⟨(f _ (bound l j).1).trans ax,(f _ (bound l j).2.1).trans ay,(f _ (bound l j).2.2).trans az⟩
  · intro k
    fin_cases k
    · fin_cases l <;> exact aux.sig
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
    · fin_cases l <;> exact aux.readerPtr
    · fin_cases l <;> exact aux.dest
    · fin_cases l <;> rfl

theorem after (s u t:MachineState) (l:Fin 11) (co:DigestGate.Coordinates) (p:Wire.Decoded)
    (h:Start s l) (aux:Aux s) (d:Source s co p) (stride:s.getReg .x17=0x200000000)
    (capEnd:s.getReg .x22=0xffe888) (edgeFrame:VerifyForestEdge.Frame ((prog l).toState s) u)
    (guard:VerifyForestLeaves.Frame u t) (pair:t.getReg .x19=wn (4096*l.val)+1280) :
    Registers t l (address co l) ∧ Cache t l co p ∧ t.getReg .x24=wn (depth l.val) ∧ t.getReg .x28=wn (edge co l) := by
  let m:=(prog l).toState s
  have reg (r:Reg) (ok:VerifyForestEdge.keep r=true) (ok':VerifyForestLeaves.keep r=true) :
      t.getReg r=m.getReg r :=(guard.regs r ok').trans (edgeFrame.regs r ok)
  have stable (r:Reg) (ok:active r=true) (skip:r≠.x19) : t.getReg r=m.getReg r := by
    apply reg <;> cases r <;> first | cases (show false=true from ok) | contradiction | rfl
  have prev:=values s l
  have regs : Registers t l (address co l) := by
    constructor
    · exact (stable _ (by decide) (by decide)).trans (prev.owner.trans (d.address l))
    all_goals first | exact pair.trans (by unfold wn;change BitVec.ofNat 64 _+BitVec.ofNat 64 _=_;rw [←BitVec.ofNat_add,Nat.add_comm]) | apply Eq.trans (stable _ (by decide) (by decide))
    all_goals fin_cases l <;> first | exact aux.mask | exact aux.one | exact stride | exact capEnd | rfl
  have cache:=initialCache s l co p d aux
  refine ⟨regs,cacheMove cache ?_,(reg _ (by decide) (by decide)).trans prev.rem,(reg _ (by decide) (by decide)).trans (prev.edge.trans (d.edge l))⟩
  intro a ok
  have k:=ok.1
  apply (guard.mem a ok.2.1 k.1 k.2 ok.2.2).trans
  apply edgeFrame.mem a k.1
  rcases k.2 with h|h;exact Or.inl h;exact Or.inr (by omega)

end ShrincsGolfCandidate.Sparse2928.VerifyForestCarry
