-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.GateTest

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156 A156.Digest A156.Sampling A156.KG.Chain A156.VerifyWalk
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal A156.VerifyWalk.Owner A156.VerifyWalk.HTCaller
open A156.KeyExit A156.Trace
attribute [local irreducible] verifyImage A156.Trace.play Frozen.recover Frozen.verifier
open A156.Clock.Local.Entry A156.Clock.Local.Data A156.LinkedDecode

namespace A156.Compact
structure ReadyAt (s : MachineState) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2748) : Prop where
  pc : s.pc = 4096
  sp : s.getReg .x2 = word 0xfce680
  live : Kept s m pk sig
  data : Rebuilt.Clock.Local.Layer.StaticData s

structure Platform where
  base : ShrincsGolf.Message → PublicKey → Bytes 2748 → MachineState
  ready : ∀ m pk sig, ReadyAt (base m pk sig) m pk sig

theorem stayData {s t : MachineState} {lo hi : Nat} (data : Rebuilt.Clock.Local.Layer.StaticData s)
    (out : Outside lo hi s t) (end' : hi ≤ 0xfce680) : Rebuilt.Clock.Local.Layer.StaticData t := by
  intro k hk
  have h := (A156.Clock.Local.Layer.aligned_data k hk).2
  exact (out _ (.inr (by omega))).trans (data k hk)
end A156.Compact

open A156.Compact
namespace Rebuilt.Clock.Local
def Data.start (g : Platform) (_key _sign : Image) (m : ShrincsGolf.Message)
    (pk : PublicKey) (sig : Bytes 2748) := g.base m pk sig
namespace Entry
variable (g : Platform) (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2748)

def before_read := prep (call (Rebuilt.Clock.Local.Data.start g key sign m pk sig))

theorem bootstrap :
    let s:=Rebuilt.Clock.Local.Data.start g key sign m pk sig
    let t:=before_read g key sign m pk sig
    Steps verifyImage s 41 41 t ∧ Loaded t ∧ Kept t m pk sig ∧ Rebuilt.Clock.Local.Layer.StaticData t := by
  have a := g.ready m pk sig
  obtain ⟨p,frame⟩ := prologue _ a.pc a.sp
  have r := call_regs _ a.sp
  obtain ⟨q,out⟩ := decoder _ r.pc r.sp
  have kept := a.live.keep frame (by decide) (by decide)
  exact ⟨p.trans q,prep_regs _ r,kept.keep out (by decide) (by decide),
    stayData (stayData a.data frame (by decide)) out (by decide)⟩

theorem to_first_read :
    let s:=Rebuilt.Clock.Local.Data.start g key sign m pk sig
    let t:=before_read g key sign m pk sig
    Steps verifyImage s 41 41 t ∧ Loaded t ∧ Kept t m pk sig := by
  obtain ⟨p,r,k,_⟩ := bootstrap g key sign m pk sig
  exact ⟨p,r,k⟩

end Entry
end Rebuilt.Clock.Local

specialize_rom "_private.ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalUnrank.0.A156.LinkedDecode.savedCallee_prep"
namespace Rebuilt.LinkedDecode
variable (g : Platform) (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2748)
theorem decodeConsts_at_before_read :
    DecodeConsts (Rebuilt.Clock.Local.Entry.before_read g key sign m pk sig) := by
  intro k hk
  have a : k < 81 := by
    simp only [decodeDataIndices,List.mem_cons,List.not_mem_nil,or_false] at hk
    omega
  have d := (Rebuilt.Clock.Local.Entry.bootstrap g key sign m pk sig).2.2.2
  exact (Rebuilt.Clock.Local.Layer.original d _ (by omega) (.inl a)).trans (decodeDataWord_eq k hk)

theorem savedCallee_at_before_read :
    let c:=call (Rebuilt.Clock.Local.Data.start g key sign m pk sig)
    SavedCallee (Rebuilt.Clock.Local.Entry.before_read g key sign m pk sig)
      (word 0xfcd450) (c.getReg .x9) (c.getReg .x18) (c.getReg .x19) (c.getReg .x20)
      (c.getReg .x21) (c.getReg .x22) (c.getReg .x23) (c.getReg .x24) (c.getReg .x25) := by
  have hc := call_regs _ (g.ready m pk sig).sp
  exact savedCallee_prep _ hc.sp hc.s0
end Rebuilt.LinkedDecode
