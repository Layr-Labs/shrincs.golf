-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Gate

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156 A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal A156.VerifyWalk.Owner A156.VerifyWalk.Merkle
open A156.LinkedDecode A156.CodecMachine A156.Clock.Local.Layer
open Rebuilt.VerifyWalk
attribute [local irreducible] verifyImage
variable {s t : MachineState} {v : Codec.CodecValue}

namespace Rebuilt.VerifyWots
open A156.VerifyWots A156.VerifyHT A156.VerifyHT.Tables
theorem WotsPreserves.data {s t : MachineState} {v : Codec.CodecValue}
    (h : WotsPreserves s t) (hd : WithData v s) : WithData v t:=by
  refine ⟨?_,?_⟩
  · have hw:=hd.1
    refine ⟨(h.getMem_word (by omega)).trans hw.salt0, (h.getMem_word (by omega)).trans hw.salt1,
      fun k=>(h.getMem_word (by have:=k.isLt; omega)).trans (hw.chainLo k),
      fun k=>(h.getMem_word (by have:=k.isLt; omega)).trans (hw.chainHi k),
      fun k=>(h.getMem_word (by have:=k.isLt; omega)).trans (hw.chainTop k),
      fun k=>(h.getMem_word (by have:=k.isLt; omega)).trans (hw.stream k),
      fun k => ?_,fun k => ?_,
      fun j=>(h.getMem_word (by have:=j.isLt; omega)).trans (hw.quotLo j),
      fun j=>(h.getMem_word (by have:=j.isLt; omega)).trans (hw.quotHi j)⟩
    · have hk:=k.isLt
      rw [h.getByte (not_wotsScratch_of_mid
        (by rw [alignToDword_toNat,word_toNat (by omega)]; omega)
        (by rw [alignToDword_toNat,word_toNat (by omega)]; omega))]
      exact hw.matched k
    · have hk:=k.isLt
      rw [h.getByte (not_wotsScratch_of_mid
        (by rw [alignToDword_toNat,word_toNat (by omega)]; omega)
        (by rw [alignToDword_toNat,word_toNat (by omega)]; omega))]
      exact hw.nonce k
  · intro k hk
    rw [h.getMem_word (by omega)]
    exact hd.2 k hk
end Rebuilt.VerifyWots
namespace Rebuilt.VerifyWalk.Paths
theorem live_local (p : WithData v s) (out : Entry.Outside 0xfcd250 0xfcd450 s t) :
  WithData v t:=by
 refine ⟨wire_local p.1 out,?_⟩
 intro k hk
 have h:=(aligned_data k hk).2
 exact (out _ (.inr (by omega))).trans (p.2 k hk)
end Rebuilt.VerifyWalk.Paths
namespace Rebuilt.VerifyWalk.Terminal
theorem Protect.data (h : Protect s t) (w : WithData v s) : WithData v t:=by
 refine ⟨h.wire w.1,?_⟩
 intro k hk
 have ha:=(aligned_data k hk).2
 exact (h _ (by unfold Protected;omega)).trans (w.2 k hk)
end Rebuilt.VerifyWalk.Terminal
namespace Rebuilt.VerifyWalk.Merkle
theorem width_read (data : Rebuilt.Clock.Local.Layer.StaticData s) (p : Position) (i : Nat) (h : i < 36) :
   (s.getByte (adrTable p i)).zeroExtend 64=word (width p i):=by
 have ⟨e,b⟩:=row_num p i h
 let loc:=atWidth (f1 p) (f3 p) i
 have adr : alignToDword (adrTable p i)=word (0xfce680+8*(loc/8)):=by
   apply asWord
   rw [alignToDword_toNat,e]
   unfold loc;omega
 have atB : byteOffset (adrTable p i)=loc%8:=by
   rw [byteOffset_eq,e]; unfold loc;omega
 have eq:=table_all (f1 p) (f3 p) ⟨i,h⟩
 have le:=width_le p i (by omega)
 apply asWord
 rw [MachineState.getByte,adr,atB,Rebuilt.Clock.Local.Layer.original data _ (by unfold loc;omega) (by left;unfold loc;omega),
   BitVec.zeroExtend,BitVec.toNat_setWidth]
 exact (congrArg (fun n=>n % 2^64) eq).trans (Nat.mod_eq_of_lt (by change width p i < _;omega))
end Rebuilt.VerifyWalk.Merkle
namespace Rebuilt.VerifyWalk.Owner
theorem table_read (data : Rebuilt.Clock.Local.Layer.StaticData s) (p : Position) (i : Nat)
    (h : i < uLog p) : (s.getByte (adrTable p i)).zeroExtend 64=word (width p i) :=
  Rebuilt.VerifyWalk.Merkle.width_read data p i ((lt_of_lt_of_le h (uLog_bounds p).2).trans (by decide))
end Rebuilt.VerifyWalk.Owner
