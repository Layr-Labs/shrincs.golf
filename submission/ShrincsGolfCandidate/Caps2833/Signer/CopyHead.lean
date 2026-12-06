import ShrincsGolfCandidate.Caps2833.Signer.CopyCount
import ShrincsGolfCandidate.Caps2833.Signer.CopyTriple

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open private index_spans addZero from ShrincsGolfCandidate.Caps2833.Signer.CopyStart
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem read_base (s:MachineState) (pc:s.pc=0x1d34#64) (r:Bool) (k:Fin 4) (rom:rodata s) (a:s.getReg .x10=firstIndex r k) :
    Steps signImage s 1 1 (b1d34 s) ∧ (b1d34 s).pc=0x1d38#64 ∧
    (b1d34 s).getReg .x10=BitVec.ofNat 64 (countBase r k) :=by
  refine ⟨b1d34_steps s pc (by rw [a,addZero];exact (index_spans r k).2),?_,?_⟩
  · change s.pc+4=_;rw [pc];rfl
  · change LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w=_
    rw [a,addZero];exact base_word s r k rom

theorem build_cursors (s:MachineState) (pc:s.pc=0x1d38#64) (r:Bool) (k:Fin 4)
    (ss:s.getReg .x2=copySp) (n:s.getReg .x12=BitVec.ofNat 64 (params r k.val).len)
    (i:s.getReg .x10=BitVec.ofNat 64 (countBase r k)) (stride:s.getReg .x26=24#64) (base:s.getReg .x17=0x11000#64) :
    Steps signImage s 3 3 (b1d38 s) ∧ (b1d38 s).pc=0x1d44#64 ∧ Cursors (b1d38 s) 0 (params r k.val).len (countBase r k) :=by
  refine ⟨b1d38_steps s pc (by trivial),rfl,rfl,stride,i,base,?_,?_⟩
  · change s.getReg .x2+232#64=_;rw [ss];rfl
  · change s.getReg .x2+232#64+s.getReg .x12=_
    rw [ss,n]
    cases r <;>fin_cases k <;>decide +kernel

abbrev initialized (s:MachineState) := b1d38 (b1d34 (b1d20 (afterLength s)))

private theorem same_memory {s t:MachineState} (mem:∀a,t.getMem a=s.getMem a) (rom:rodata s) : rodata t :=
  fun a lo hi=>(mem a).trans (rom a lo hi)

private theorem before_base (s:MachineState) (r:Bool) (k:Fin 4) (arg:Setup s r k) (rom:rodata s) :
    Setup (afterLength s) r k ∧ rodata (afterLength s) ∧ (afterLength s).getReg .x17=0x11000#64 ∧
    (afterLength s).getReg .x26=s.getReg .x26 ∧ (∀a,(afterLength s).getMem a=s.getMem a) :=by
  exact ⟨⟨arg.stack,arg.route,arg.layer⟩,same_memory (fun _=>rfl) rom,rfl,rfl,fun _=>rfl⟩

private theorem after_base (u:MachineState) (pc:u.pc=0x1d20#64) (r:Bool) (k:Fin 4) (a:Setup u r k)
    (rom:rodata u) (stride:u.getReg .x26=24#64) (n:u.getReg .x12=.ofNat 64 (params r k.val).len)
    (base:u.getReg .x17=0x11000#64) :
    let t:=b1d38 (b1d34 (b1d20 u))
    Steps signImage u 9 9 t ∧ t.pc=0x1d44#64 ∧ Cursors t 0 (params r k.val).len (countBase r k) ∧
      (∀x,t.getMem x=u.getMem x) :=by
  let v:=b1d20 u
  let z:=b1d34 v
  obtain ⟨next,ptr⟩:=base_prefix u pc r k a
  have vrom:rodata v:=same_memory (s:=u) (fun _=>rfl) rom
  obtain ⟨read,near,ix⟩:=read_base v rfl r k vrom ptr
  obtain ⟨last,address,cursors⟩:=build_cursors z near r k a.stack n ix stride base
  exact ⟨(next.trans read).trans last,address,cursors,fun _=>rfl⟩

theorem begin (s:MachineState) (pc:s.pc=0x1d00#64) (r:Bool) (k:Fin 4) (arg:Setup s r k) (rom:rodata s)
    (stride:s.getReg .x26=24#64) :
    Steps signImage s 17 17 (initialized s) ∧ (initialized s).pc=0x1d44#64 ∧
    Cursors (initialized s) 0 (params r k.val).len (countBase r k) ∧
    (∀a,(initialized s).getMem a=s.getMem a) :=by
  obtain ⟨head,here,len⟩:=length_read s pc r k arg rom
  obtain ⟨next,ro,bank,sz,mem⟩:=before_base s r k arg rom
  obtain ⟨tail,addr,regs,untouched⟩:=after_base (afterLength s) here r k next ro (sz.trans stride) len bank
  exact ⟨head.trans tail,addr,regs,fun x=>(untouched x).trans (mem x)⟩

#check begin
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
