-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Priced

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
namespace A156.Compact.Price
variable {s t : MachineState} {d : Draw} {i j n c b : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2748} {pair : Pair}
    {p : Position} {l : Layer} {idx val : Nat} {h : Hash}

open A156.VerifyHT
def layerCost (l : Layer) := maxGateCycles l + Compress.cyclesCap l + 2101 + 6

theorem phase (h : Hash) (bd : val < Codec.cap .top)
    (r : Rebuilt.VerifyWalk.HTCaller.Enter s m pk sig v p l val pair)
    (rest : Pair → Job Bool) {budget : Nat}
    (cont : ∀ u out, Rebuilt.VerifyWalk.HTCaller.Return u m pk sig v p l val out → SmallPair out →
      Priced h (HTCaller.after u l) (jobReply h (rest out)) budget) :
    Priced h s (jobReply h (stage v p l val pair rest)) (layerCost l + budget) := by
  have ⟨yes,no⟩ := Rebuilt.VerifyHT.ht_layer_gate h r.entry
  rw [stage_plan]
  split
  next ok =>
    obtain ⟨t,n,c,g,_,cap,f,w⟩ := yes ok
    have call := Rebuilt.VerifyWalk.HTCaller.call_of_gate r f w
    obtain ⟨u,k,d,b,path,lim,out⟩ := recovery h ok call
    have small : SmallPair (play h (RecoverJob v p l val (h (wotsKey p l pair)))).2 :=
      recovered_small h _ _ _ _ _ _ bd
    have tail := (cont u _ out small).steps (Rebuilt.VerifyWalk.HTCaller.link_steps out)
    exact ((tail.before path).before g).relax (by unfold layerCost; omega)
  next bad =>
    obtain ⟨t,n,c,g,_,cap,pc,sp,err⟩ := (no bad).1
    refine ⟨_,_,_,_,g,?_,pc,sp,?_⟩
    · unfold layerCost maxGateCycles
      unfold maxRejectCycles at cap
      omega
    · exact if_neg err

theorem compare (h : Hash) (r : Rebuilt.VerifyWalk.HTCaller.Return s m pk sig v p 3 val pair)
    (small : SmallPair pair) :
    Priced h (HTCaller.after s 3) (jobReply h (comparison pk pair)) 210 := by
  have key := (r.kept.keep (bump_inner s 3) (by decide) (by decide)).publicKey
  rw [jobReply,comparison,play]
  dsimp only
  rw [play]
  obtain ⟨t,w,pc,sp,status'⟩ := to_leave h (Rebuilt.VerifyWalk.HTCaller.final_entry r small) key
  refine ⟨_,_,_,_,w,?_,pc,sp,exit_status status'⟩
  unfold compareSteps
  split <;> decide

def htCost := layerCost 0 + (layerCost 1 + (layerCost 2 + (layerCost 3 + 210)))
theorem htCost_eq : htCost = 356006 := by decide +kernel

theorem phases (h : Hash) (bd : val < Codec.cap .top)
    (a : Rebuilt.VerifyWalk.HTCaller.Enter s m pk sig v d.pos 0 val pair) :
    Priced h s (jobReply h (Terminal.topPath pk v d val pair)) htCost := by
  let j3:=fun u=>stage v d.pos 3 val u (comparison pk)
  let j2:=fun u=>stage v d.pos 2 val u j3
  let j1:=fun u=>stage v d.pos 1 val u j2
  unfold htCost
  refine phase h bd a j1 ?_
  intro s1 p1 r1 b1
  have e1:=Rebuilt.VerifyWalk.HTCaller.next_entry (next:=1) r1 b1 rfl rfl
  refine phase h bd e1 j2 ?_
  intro s2 p2 r2 b2
  have e2:=Rebuilt.VerifyWalk.HTCaller.next_entry (next:=2) r2 b2 rfl rfl
  refine phase h bd e2 j3 ?_
  intro s3 p3 r3 b3
  have e3:=Rebuilt.VerifyWalk.HTCaller.next_entry (next:=3) r3 b3 rfl rfl
  refine phase h bd e3 (comparison pk) ?_
  exact fun _ _ r b=>compare h r b
end A156.Compact.Price
