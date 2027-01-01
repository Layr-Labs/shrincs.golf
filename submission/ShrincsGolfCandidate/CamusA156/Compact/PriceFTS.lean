-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.PriceHT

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

specialize_rom "A156.VerifyWalk.Sub.preserve"

theorem owner_max (d : Draw) : ownerCost d + 31 ≤ 1397 := by
  have each : ∀ i k, stepCost i k ≤ 224 := by
    intro i k
    unfold stepCost readCost loadCost Owner.secondCost swapCost
    split_ifs <;> decide
  have a := tally_max _ _ each (top d.pos) 0 d.owner.val
  have f : lastCost (lastIdx d) ≤ 50 := by
    unfold lastCost tipCost
    split <;> decide
  have := uLog_bounds d.pos
  unfold ownerCost
  unfold top at *
  omega

theorem sub_max (d : Draw) : 17 + Sub.total (Sub.cycles1 d) 174 5 ≤ 14709 := by
  have each (k : Nat) : Sub.cycles1 d k ≤ 1861 + 166 * rootDigit d k := by
    unfold Sub.cycles1 Sub.bCost Sub.orientSteps
    split_ifs <;> omega
  have tot (k : Nat) : Sub.total (Sub.cycles1 d) 174 k ≤
      (k+1) * 1861 + k*174 + 166 * ((List.range (k+1)).map (rootDigit d)).sum := by
    induction k with
    | zero =>
      rw [Sub.total]
      simpa using each 0
    | succ k ih =>
      rw [Sub.total,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      have := each (k+1)
      omega
  have htot := tot 5
  rw [show 5+1=6 by decide, rootDigits_sum] at htot
  omega

theorem ring_max (d : Draw) : Terminal.time d + Ring.tally (Ring.cycles1 d) 38 ≤ 78636 := by
  have each (k : Nat) : Ring.cycles1 d k ≤ 1555 + 165 * ringDigit d k := by
    unfold Ring.cycles1 Ring.bCost Ring.orientSteps
    split_ifs <;> omega
  have tot (k : Nat) : Ring.tally (Ring.cycles1 d) k ≤
      k*1555 + 165 * ((List.range k).map (ringDigit d)).sum := by
    induction k with
    | zero => simp [Ring.tally]
    | succ k ih =>
      rw [Ring.tally,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      have := each k
      omega
  have htot := tot 38
  have ht := ringTermDigits_sum d
  unfold Terminal.time Terminal.firstCost Terminal.secondCost
  split_ifs <;> omega

theorem finish_owner (h : Hash) (valid : Flow.validTop v z)
    (b : Rebuilt.VerifyWalk.Terminal.Backing s m pk sig v z)
    (r : Sub.PairReady s (readDraw z) 0 pair) :
    Priced h s (Sub.ownerReply pk v h z pair) (1397 + htCost) := by
  obtain ⟨t,path,ready⟩ := Rebuilt.VerifyWalk.Owner.whole h b valid r
  rw [split_owner]
  have ht := phases (d:=readDraw z) h valid.2.1 (Rebuilt.VerifyWalk.HTCaller.first ready)
  exact (ht.before path).relax (Nat.add_le_add_right (owner_max _) _)

theorem finish_root (h : Hash) (valid : Flow.validTop v z)
    (b : Rebuilt.VerifyWalk.Terminal.Backing s m pk sig v z)
    (a : Ring.AtRoot s (readDraw z) x) :
    Priced h s (Ring.rootReply pk v h z x) (14709 + (1397 + htCost)) := by
  obtain ⟨t,path,backing,head⟩ := Rebuilt.VerifyWalk.Sub.whole (x:=x) (z:=z) h 5 (by decide)
    (Rebuilt.VerifyWalk.Sub.start b a) (Rebuilt.VerifyWalk.Sub.preserve b)
  rw [Sub.split_root]
  have tail := (finish_owner h valid backing head).before path
  apply (tail.steps (Sub.initial_steps a.pc a.lane.fix)).relax
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right (sub_max _) _

theorem finish_ring (h : Hash) (valid : Flow.validTop v z)
    (b : Rebuilt.VerifyWalk.Terminal.Backing s m pk sig v z)
    (a : AtLayer s (readDraw z) 38 x) :
    Priced h s (pending pk v h z x)
      (Ring.tally (Ring.cycles1 (readDraw z)) 38 + (14709 + (1397 + htCost))) := by
  obtain ⟨t,path,backing,head⟩ := Rebuilt.VerifyWalk.Ring.whole (x:=x) (z:=z) h 38 (by decide) a b
  rw [Ring.split_layers]
  exact (finish_root h valid backing head).before path

theorem after_ranks (h : Hash) (valid : Flow.validTop v z)
    (run : Running s z 38) (fr : Rebuilt.VerifyWalk.Paths.Front s m pk sig v z)
    (idx : Ranked s t z) :
    Priced h t (afterAccepted pk v h z) 450748 := by
  obtain ⟨u,path,backing,head⟩ := Rebuilt.VerifyWalk.Terminal.after_rank h fr run.stored idx
  rw [accepted_split]
  apply ((finish_ring h valid backing head).before path).relax
  rw [htCost_eq]
  have := ring_max (readDraw z)
  omega

end A156.Compact.Price
