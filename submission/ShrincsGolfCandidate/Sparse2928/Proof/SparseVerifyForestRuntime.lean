import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowSource
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRuntime
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows
open VerifyForestEdge (wn)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

def active (r:Reg) := [Reg.x1,.x2,.x7,.x8,.x9,.x13,.x16,.x17,.x19,.x21,.x22,.x23,.x25,.x26,.x27].contains r
def safe (u:Word) := (u.toNat<dst ∨ dst+32≤u.toNat) ∧ (u.toNat<src ∨ src+64≤u.toNat)

structure Registers (s:MachineState) (l:Fin 11) (a:Word) : Prop where
  addr : s.getReg .x1=a
  stack : s.getReg .x2=sp
  mask : s.getReg .x7=0xffffffff
  nodes : s.getReg .x8=0xffecc8
  zeros : s.getReg .x9=0xffe868
  slotBase : s.getReg .x13=wn (baseSlot l.val)
  one : s.getReg .x16=1
  stride : s.getReg .x17=0x200000000
  tagPair : s.getReg .x19=wn (1280+4096*l.val)
  ten : s.getReg .x21=10
  capEnd : s.getReg .x22=0xffe888
  tag : s.getReg .x23=wn (768+4096*l.val)
  digitBase : s.getReg .x25=0xffe810
  three : s.getReg .x26=3
  row : s.getReg .x27=wn l.val

theorem Registers.move {s t l a} (h:Registers s l a) (f:∀k,active k=true→t.getReg k=s.getReg k) : Registers t l a :=
  ⟨(f _ (by decide)).trans h.addr,(f _ (by decide)).trans h.stack,(f _ (by decide)).trans h.mask,
  (f _ (by decide)).trans h.nodes,(f _ (by decide)).trans h.zeros,(f _ (by decide)).trans h.slotBase,
  (f _ (by decide)).trans h.one,(f _ (by decide)).trans h.stride,(f _ (by decide)).trans h.tagPair,
  (f _ (by decide)).trans h.ten,(f _ (by decide)).trans h.capEnd,(f _ (by decide)).trans h.tag,
  (f _ (by decide)).trans h.digitBase,(f _ (by decide)).trans h.three,(f _ (by decide)).trans h.row⟩

def nodeMem (s:MachineState) (l:Fin 11) (j:Fin 5) (v:Node129) := s.getMem (recordAddr l.val j.val)=v.1 ∧
  s.getMem (recordAddr l.val j.val+8)=v.2.1 ∧ s.getMem (recordAddr l.val j.val+16)=topBit64 v.2.2

def spillValue (l:Fin 11) : Fin 7 → Word := ![0xffecb8,0xffeb40,0xffeb6c,0xffeb14,reader,result,offset l.val]
def spillAt (k:Fin 7) := sp+wn (8+8*k.val)

structure Cache (s:MachineState) (l:Fin 11) (co:DigestGate.Coordinates) (p:Wire.Decoded) : Prop where
  digits : ∀ j:Fin 5,j.val≤depth l.val→(s.getWord32 (localDigit j.val)).signExtend 64=wn (rawDigit co l j)
  nodes : ∀ j:Fin 5,nodeMem s l j (p.nodes (slot l j))
  saves : ∀k:Fin 7,s.getMem (spillAt k)=spillValue l k

theorem Cache.move {s t l a p} (h:Cache s l a p) (f:∀k,safe k→t.getMem k=s.getMem k) : Cache t l a p := by
  have dig : ∀j:Fin 5,safe (alignToDword (localDigit j.val)) :=by unfold safe;decide +kernel
  have node : ∀l:Fin 11,∀j:Fin 5,safe (recordAddr l.val j.val) ∧ safe (recordAddr l.val j.val+8) ∧ safe (recordAddr l.val j.val+16) :=by unfold safe;decide +kernel
  have spill: ∀k:Fin 7,safe (spillAt k):=by unfold safe;decide +kernel
  refine ⟨?_,?_,fun k=>(f _ (spill k)).trans (h.saves k)⟩
  · intro j d
    have u:t.getWord32 (localDigit j.val)=s.getWord32 (localDigit j.val) := by unfold MachineState.getWord32;rw [f _ (dig j)]
    rw [u];exact h.digits j d
  · intro j
    obtain ⟨lo,hi,bit⟩:=h.nodes j
    obtain ⟨x,y,z⟩:=node l j
    exact ⟨(f _ x).trans lo,(f _ y).trans hi,(f _ z).trans bit⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestRuntime
