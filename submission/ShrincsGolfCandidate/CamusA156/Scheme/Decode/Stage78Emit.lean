-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalRows
set_option autoImplicit false
set_option maxRecDepth 32000
namespace A156.LinkedDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.DirectMeter
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Clock.Local.Data
open A156.Clock.Local.Entry A156.CodecMachine
private theorem prepare (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2741) :
 let t:=before_read key sign m pk sig
 Alternative2741.A156.LinkedDecode.Stage1.Loaded t ∧
 Alternative2741.A156.LinkedDecode.DecodeConsts t ∧
 Alternative2741.A156.LinkedDecode.Emit.Divisor t := by
 have l:=(to_first_read key sign m pk sig).2.1
 obtain ⟨a,b,c⟩:=Alternative2741.A156.LinkedDecode.Emit.data_link
 have data:=data_at_before_read key sign m pk sig
 exact ⟨⟨l.pc,l.sp,l.ra,l.t2,l.s0,l.src,l.dst,l.hi,l.aux,l.last,l.tmp,l.stop,l.buf⟩,
   ⟨(data 21 (by decide)).trans a,(data 3 (by decide)).trans b⟩,(data 9 (by decide)).trans c⟩
private theorem saved (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2741) :
 let c:=call (start key sign m pk sig)
 Alternative2741.A156.LinkedDecode.SavedCallee (before_read key sign m pk sig)
   (word 0xfe9330) (c.getReg .x9) (c.getReg .x18) (c.getReg .x19) (c.getReg .x20)
   (c.getReg .x21) (c.getReg .x22) (c.getReg .x23) (c.getReg .x24) (c.getReg .x25):=by
 have h:=savedCallee_at_before_read key sign m pk sig
 dsimp only at h ⊢
 exact ⟨h.s0,h.s1,h.s2,h.s3,h.s4,h.s5,h.s6,h.s7,h.s8,h.s9⟩
namespace Branch
theorem malformed_to_return (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2741) (hbad : A156.Codec.decode sig=none) :
  ∃ t : MachineState,Steps verifyImage (before_read key sign m pk sig) 11128 17635 t ∧
   t.pc=0x1064#64 ∧
   t.getReg .x2=word 0xfe9130 ∧
   t.getReg .x10=word 1 ∧
   t.getReg .x10 ≠ 0 ∧
   Outside 0xfe8f90 0xfe90e0 (before_read key sign m pk sig) t:=by
 obtain ⟨l,a,div⟩:=prepare key sign m pk sig
 have st:=(to_first_read key sign m pk sig).2.2.signature
 exact Alternative2741.A156.LinkedDecode.Return.malformed (verifyImage:=verifyImage) (saved key sign m pk sig) l a sig (fun k hk => (st k hk).trans (raw_eq sig k)) hbad
end Branch
namespace Stage78
theorem valid_to_return (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
   (sig : Bytes 2741) (v : A156.Codec.CodecValue) (hv : A156.Codec.decode sig=some v) :
   ∃ t : MachineState,Steps verifyImage (before_read key sign m pk sig) 17840 24404 t ∧
     t.pc=0x1064#64 ∧
     t.getReg .x2=word 0xfe9130 ∧
     t.getReg .x10=0#64 ∧
     t.getReg .x8=word 0xfe9330 ∧
     (∀ a : Word,
       (a.toNat < 0xfe8f90∨(0xfe90e0 ≤ a.toNat∧a.toNat < 0xfe9330)∨0xfea230 ≤ a.toNat)→
       t.getMem a=(before_read key sign m pk sig).getMem a) ∧
     MemWire t (toWireABI v):=by
 obtain ⟨l,a,div⟩:=prepare key sign m pk sig
 have st:=(to_first_read key sign m pk sig).2.2.signature
 exact Alternative2741.A156.LinkedDecode.Return.valid (verifyImage:=verifyImage) (saved key sign m pk sig) l a div sig (fun k hk => (st k hk).trans (raw_eq sig k)) v hv
end Stage78
end A156.LinkedDecode
