-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.RootPatch
import ShrincsGolfCandidate.CamusA156.Compact.Decoder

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

open A156.Compact.Graph A156.VerifyWalk.Ranks
variable {im : Image} {r : Reply} {qs : Log} {cap : Nat}

def Finishes (im : Image) (h : Hash) (s : MachineState) (r : Reply) (budget : Nat) : Prop :=
  ∃ t n c b, Walk im h s t r.1 n c b ∧ c ≤ budget ∧
    t.pc=0x1070 ∧ t.getReg .x2=word 0xfcd250 ∧ answer t=r.2

theorem Finishes.before (done : Finishes im h t r cap)
    (pre : Walk im h s t qs n c b) :
    Finishes im h s (prepend qs r) (c+cap) := by
  obtain ⟨u,k,a,f,w,e,post⟩ := done
  exact ⟨_,_,_,_,pre.trans w,Nat.add_le_add_left e _,post⟩

theorem Finishes.steps (done : Finishes im h t r cap)
    (pre : Steps im s n c t) :
    Finishes im h s r (c+cap) := done.before (.ordinary pre)

theorem Finishes.relax {more : Nat} (done : Finishes im h s r cap) (e : cap ≤ more) :
    Finishes im h s r more := by
  obtain ⟨u,k,a,f,w,g,post⟩ := done
  exact ⟨_,_,_,_,w,g.trans e,post⟩

theorem Priced.transfer (done : Priced h s r cap) (p : Patch im) (start : Tail s) :
    Finishes im h s r cap := by
  obtain ⟨u,k,a,f,w,g,post⟩ := done
  exact ⟨_,_,_,_,follow p w start,g,post⟩

theorem notTail {pc : Word} (here : s.pc=pc) (a : ¬late pc) (b : pc ≠ 0x100c) : ¬Tail s := by
  rw [Tail,here]
  exact not_or.mpr ⟨a,fun k => b k.1⟩

theorem rank_path (l : Linked im) (h : Hash) (valid : Flow.validTop v z)
    (run : Running s z 38) (fr : Rebuilt.VerifyWalk.Paths.Front s m pk sig v z) :
    Finishes im h s (afterAccepted pk v h z) 452040 := by
  let q := payload (readDraw z)
  have con := Rebuilt.VerifyWalk.Ranks.actual_contract s z run fr.live.2
  have path := (after_ranks h valid run fr (outgoing run)).steps
    (Rebuilt.VerifyWalk.Ranks.march_rest s q con)
  have post := path.transfer l.patch (.inl (show late (0x177c:Word) by decide))
  obtain ⟨n,c,call,lim⟩ := invoke l q con fr.live.2
  have first := stepLead l.patch (span0_steps s run.pc run.sp)
    (by rw [run.pc];decide) (notTail (pc:=0x1778) rfl (by decide) (by decide))
  exact ((post.steps call).steps first).relax (by omega)

theorem through (l : Linked im) (h : Hash) (valid : Flow.validTop v z)
    (fr : Rebuilt.VerifyWalk.TopFrame s m pk sig v z) :
    Finishes im h s (afterAccepted pk v h z) 452894 := by
  obtain ⟨t,n,c,path,_,lim,pc,run,front,_⟩ := Rebuilt.VerifyWalk.Paths.through_ring fr
  have steps := stepLead l.patch path (by rw [fr.pc];decide) (notTail pc (by decide) (by decide))
  exact ((rank_path l h valid run front).steps steps).relax (by omega)

theorem tests (l : Linked im) (h : Hash) (fr : AnswerFrame s m pk sig z)
    (w : Rebuilt.VerifyWalk.WithData v s) :
    Finishes im h s (afterReply pk v h z) 453118 := by
  obtain ⟨check,ready⟩ := Rebuilt.VerifyWalk.gate_check fr w
  by_cases valid : Flow.validTop v z
  · rw [afterReply,if_pos valid]
    obtain ⟨n,c,path⟩ := check.pass valid
    obtain ⟨pre,cap⟩ := passing l.patch path fr.pc (.inl (enter_keep s).1)
    exact ((through l h valid (ready valid)).steps pre).relax (by omega)
  rw [afterReply,if_neg valid]
  obtain ⟨t,n,c,path,pc,sp,err⟩ := check.fail valid
  obtain ⟨pre,cap⟩ := passing l.patch path fr.pc (.inr pc)
  exact ⟨_,_,_,_,.ordinary pre,by omega,pc,sp,if_neg err⟩

theorem digest (l : Linked im) (h : Hash) (dec : Codec.decode sig=some v)
    (pc : s.pc=0x10b4) (sp : s.getReg .x2=word 0xfcd250)
    (x8 : s.getReg .x8=word 0xfcd450) (live : Entry.Kept s m pk sig)
    (wire : Rebuilt.VerifyWalk.WithData v s) :
    Finishes im h s (play h (Port.reference (.verify m pk sig))) 453351 := by
  let q := digestQuery m v
  have path : Walk verifyImage h s (afterDigest s (h q)) [(q,h q)] 104 233 1 :=
    digest_call h pc sp (salt_from_wire wire.1) live.message
  have fr := after_frame x8 live (h q)
  have pre := lead l.patch path (by rw [pc];decide) (notTail fr.pc (by decide) (by decide))
  have post := tests l h fr (Rebuilt.VerifyWalk.data_keep wire (after_protect s _))

  exact (congrArg (fun r : Reply => Finishes im h s r 453351)
    (first_reference h m pk sig v dec)).mpr (post.before pre)

end A156.Compact.Price
