import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownAuth
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownParents
namespace ShrincsGolfCandidate.Sparse2928.SignCrownLevel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignCrownParents
abbrev W:=BitVec.ofNat 64
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
def next (n:Nat):Word:=if n=6 then 0x2058 else 0x1f48
shrincs_block setup:=pathRun {} Images.signImage 0x1f48 15 0x1f0c (pin SymState.init .x2 0xffa9c0)
shrincs_block per:=pathRun {} Images.signImage 0x1fbc 11 0x1f90 (pin SymState.init .x6 32)
shrincs_block exitLevel:=symRunAux {} (Images.signCode.drop 1043) 0x204c 3 SymState.init

structure Base (s:MachineState) (i:Fin 64) (addr:Word):Prop where
  stack:s.getReg .x2=0xffa9c0
  buf:s.getReg .x22=0xffdc98
  reader:s.getReg .x23=0xffdf98
  nodes:s.getReg .x26=0xffe178
  count:s.getReg .x6=32
  stride:s.getReg .x7=65536
  target:s.getReg .x14=0xffc4c0
  source:s.getReg .x16=SignCrownPair.source 0
  matrix:s.getReg .x17=0xffc498
  nextTag:s.getReg .x28=0x10000000
  six:s.getReg .x29=6
  position:s.getMem 0xffdf98=addr
  owner:s.getWord32 0xffdfa0=BitVec.ofNat 32 i.val
structure Level (s:MachineState) (i:Fin 64) (addr:Word) (n:Nat):Prop where
  pc:s.pc=next n
  lev:s.getReg .x13=W n
  tag:s.getReg .x15=VerifyForestPairs.raw 6 0 0 n
  common:Base s i addr
def keep (r:Reg):Bool:=r∉[Reg.x5,.x8,.x9,.x10,.x11,.x12,.x18,.x19,.x20,.x30,.x31]

theorem frame {s t i addr} (b:Base s i addr) (regs:∀ r,keep r=true→t.getReg r=s.getReg r)
    (mem:∀a:Word,a=0xffdf98 ∨ a=0xffdfa0→t.getMem a=s.getMem a):Base t i addr:=by
  have w:t.getWord32 0xffdfa0=s.getWord32 0xffdfa0:=by unfold MachineState.getWord32;rw [show alignToDword 0xffdfa0=0xffdfa0 from rfl,mem _ (Or.inr rfl)]
  exact ⟨(regs _ rfl).trans b.stack,(regs _ rfl).trans b.buf,(regs _ rfl).trans b.reader,(regs _ rfl).trans b.nodes,
    (regs _ rfl).trans b.count,(regs _ rfl).trans b.stride,(regs _ rfl).trans b.target,(regs _ rfl).trans b.source,
    (regs _ rfl).trans b.matrix,(regs _ rfl).trans b.nextTag,(regs _ rfl).trans b.six,(mem _ (Or.inl rfl)).trans b.position,w.trans b.owner⟩

theorem start (s:MachineState) (i:Fin 64) (addr:Word) (pc:s.pc=0x1f0c) (stack:s.getReg .x2=0xffa9c0)
  (buf:s.getReg .x22=0xffdc98) (rd:s.getReg .x23=0xffdf98) (nodes:s.getReg .x26=0xffe178) (pos:s.getMem 0xffdf98=addr)
  (who:s.getWord32 0xffdfa0=BitVec.ofNat 32 i.val):
    ∃ t,Steps Images.signImage s 15 15 t ∧ Level t i addr 0 ∧ ∀a:Word,t.getMem a=s.getMem a:=by
  exact ⟨_,path_steps setup (s:=s) trivial (pin_entry (init_entry s pc) stack),
    ⟨rfl,rfl,rfl,⟨rfl,buf,rd,nodes,rfl,rfl,rfl,rfl,rfl,rfl,rfl,pos,who⟩⟩,fun _=>rfl⟩

private def limit (v:Word):Word:=
  let n:=BinOp.eval (.w .srl) 32 v
  let m:=n+BinOp.eval .sltu n 1
  (((m <<< 32) >>> 27)-((m <<< 32) >>> 29))+16

theorem inner (s:MachineState) (i:Fin 64) (addr:Word) (l:Fin 6) (pc:s.pc=0x1f90)
    (lev:s.getReg .x13=W l.val) (tag:s.getReg .x15=VerifyForestPairs.raw 6 0 0 l.val) (b:Base s i addr):
    ∃ t,Steps Images.signImage s 11 11 t ∧ Cursor t l 0 addr ∧
      (∀ r,keep r=true→t.getReg r=s.getReg r) ∧ ∀a:Word,t.getMem a=s.getMem a:=by
  let t:=per.res.toState s
  have path:=path_steps per (s:=s) trivial (pin_entry (init_entry s pc) b.count)
  have lim:t.getReg .x30=SignCrownPair.target (half l):=by
    change limit (s.getReg .x13)=_;rw [lev];clear * - l;revert l;decide +kernel
  refine ⟨t,path,⟨?_,b.stack,b.buf,b.source,tag,b.reader,b.position,rfl,lim,b.stride,b.target⟩,?_,fun _=>rfl⟩
  · have hp:∀l:Fin 6,0≠half l:=by decide +kernel
    exact (if_neg (hp l)).symm
  · intro r hr;cases r <;> first | rfl | exact b.count.symm | cases (show false=true from hr)

theorem finish (s:MachineState) (i:Fin 64) (addr:Word) (l:Fin 6) (pc:s.pc=0x204c)
    (lev:s.getReg .x13=W l.val) (tag:s.getReg .x15=VerifyForestPairs.raw 6 0 0 l.val) (b:Base s i addr):
    ∃ t,Steps Images.signImage s 3 3 t ∧ Level t i addr (l.val+1) ∧ ∀a:Word,t.getMem a=s.getMem a:=by
  let t:=exitLevel.res.toState s
  have path:=block_steps exitLevel (codeAt_drop Images.signImage 0x204c 1043 rfl (by decide)) trivial (init_entry s pc)
  have base:Base t i addr:=⟨b.stack,b.buf,b.reader,b.nodes,b.count,b.stride,b.target,b.source,b.matrix,b.nextTag,b.six,b.position,b.owner⟩
  refine ⟨t,path,⟨?_,?_,?_,base⟩,fun _=>rfl⟩
  · change (if !(s.getReg .x13+1==s.getReg .x29) then (0x1f48:Word) else 0x2058)=_
    rw [lev,b.six];clear * - l;revert l;decide +kernel
  · change s.getReg .x13+1=_;rw [lev];clear * - l;revert l;decide +kernel
  · change s.getReg .x15+s.getReg .x28=_;rw [tag,b.nextTag];clear * - l;revert l;decide +kernel
end ShrincsGolfCandidate.Sparse2928.SignCrownLevel
#print axioms ShrincsGolfCandidate.Sparse2928.SignCrownLevel.finish
