-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Stalk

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

/-- Costs through the common leave block, excluding its final 19 cycles. -/
def Priced (h : Hash) (s : MachineState) (r : Reply) (budget : Nat) : Prop :=
  ∃ t n c b, Walk verifyImage h s t r.1 n c b ∧ c ≤ budget ∧
    t.pc=0x1070 ∧ t.getReg .x2=word 0xfcd250 ∧ answer t=r.2

variable {r : Reply} {qs : Log} {cap : Nat}

theorem Priced.before (done : Priced h t r cap)
    (pre : Walk verifyImage h s t qs n c b) :
    Priced h s (prepend qs r) (c+cap) := by
  obtain ⟨u,k,a,f,w,e,post⟩ := done
  exact ⟨_,_,_,_,pre.trans w,Nat.add_le_add_left e _,post⟩

theorem Priced.steps (done : Priced h t r cap)
    (pre : Steps verifyImage s n c t) :
    Priced h s r (c+cap) := done.before (.ordinary pre)

theorem Priced.relax {more : Nat} (done : Priced h s r cap) (e : cap ≤ more) :
    Priced h s r more := by
  obtain ⟨u,k,a,f,w,g,post⟩ := done
  exact ⟨_,_,_,_,w,g.trans e,post⟩

theorem tally_max (f : Nat → Nat → Nat) (a : Nat) (hf : ∀ i k, f i k ≤ a)
    (m i j : Nat) : tally f m i j ≤ m*a := by
  induction m generalizing i j with
  | zero => simp [tally]
  | succ m ih =>
    rw [tally,Nat.succ_mul,Nat.add_comm (m*a)]
    exact Nat.add_le_add (hf _ _) (ih _ _)

open A156.VerifyWalk.Merkle
theorem interior_max (p : Position) (l : Layer) :
    insideCycles p l + Tip.count p l ≤ 1869 := by
  have step : ∀ i k, Inner.stepCycles p i k ≤ 227 := by
    intro i k
    unfold Inner.stepCycles Inner.stepCount Inner.readSteps Inner.sideSteps
    split_ifs <;> decide
  have bound : insideCycles p l ≤ 1816 := by
    apply (tally_max _ _ step _ _ _).trans
    have := meta_bounds p l
    omega
  have tip : Tip.count p l ≤ 53 := by
    unfold Tip.count Tip.sourceSteps Tip.streamCount Tip.readSteps Tip.orientSteps
    split_ifs <;> decide
  omega

theorem climb (h : Hash) (ok : validLayer v l z)
    (a : Rebuilt.VerifyWalk.HTCaller.LeafExit s m pk sig v p l val z x) :
    let job := play h (Frozen.HT.path p v l (joinFirst v l z) val x)
    ∃ t n c b, Walk verifyImage h s t job.1 n c b ∧ c ≤ 2101 ∧
      Rebuilt.VerifyWalk.HTCaller.Return t m pk sig v p l val job.2 := by
  obtain ⟨u,w,e,r⟩ := Rebuilt.VerifyWalk.Merkle.first_merge h ok a
  obtain ⟨t,f,g⟩ := Rebuilt.VerifyWalk.Merkle.interior_path h e r
  dsimp only
  rw [Frozen.HT.path,play,play_link]
  simp only [play,List.append_nil]
  refine ⟨_,_,_,_,w.trans f,?_,g⟩
  have := (first_cost p l).2.2
  have := interior_max p l
  omega

theorem recovery (h : Hash) (ok : validLayer v l z)
    (a : Rebuilt.VerifyWalk.HTCaller.Call s m pk sig v p l val z) :
    let job:=play h (RecoverJob v p l val z)
    ∃ t n c b, Walk verifyImage h s t job.1 n c b ∧ c ≤ Compress.cyclesCap l + 2101 ∧
      Rebuilt.VerifyWalk.HTCaller.Return t m pk sig v p l val job.2 := by
  obtain ⟨t,n,c,w,_,e,_,r⟩ := Rebuilt.VerifyWalk.Compress.full_leaf
    Rebuilt.VerifyWalk.Compress.implemented h a
  obtain ⟨u,k,d,b,q,f,g⟩ := climb h ok r
  dsimp only
  rw [RecoverJob,Frozen.recover,play_link]
  exact ⟨_,_,_,_,w.trans q,Nat.add_le_add e f,g⟩
end A156.Compact.Price
