-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Bound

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

open A156.Compact.Graph A156.LinkedDecode A156.CodecMachine
variable {im : Image}

theorem decoded (l : Linked im) (g : Platform) (h : Hash) (m : ShrincsGolf.Message)
    (pk : PublicKey) (sig : Bytes 2748) :
    Finishes im h (Rebuilt.Clock.Local.Entry.before_read g keygenImage scanImage m pk sig)
      (play h (Port.reference (.verify m pk sig))) 477598 := by
  obtain ⟨_,loaded,kept,data⟩ := Rebuilt.Clock.Local.Entry.bootstrap g keygenImage scanImage m pk sig
  have pc0 := loaded.pc
  cases hv : Codec.decode sig with
  | none =>
    obtain ⟨t,path,pc,sp,_,bad,_⟩ := Rebuilt.LinkedDecode.Branch.malformed_to_return
      g keygenImage scanImage m pk sig hv
    have r := stepLead l.patch path (by rw [pc0];decide) (notTail pc (by decide) (by decide))
    obtain ⟨exit,ptr,status,_⟩ := parsed_reg t
    rw [if_neg bad] at exit
    have f := (short l.patch (parsed_steps t pc) (by rw [exit];decide)).2.2 (by rw [pc];decide)
    have reject : Finishes im h (Rebuilt.Clock.Local.Entry.before_read g keygenImage scanImage m pk sig) ([],none) 477598 := by
      refine ⟨_,_,_,_,.ordinary (r.trans f),by decide,exit,ptr.trans sp,?_⟩
      rw [VerifyWalk.answer,status,if_neg (by decide : (10:Word) ≠ 0)]
    exact (congrArg (fun r : Reply => Finishes im h (Rebuilt.Clock.Local.Entry.before_read g keygenImage scanImage m pk sig) r 477598)
      (parse_reject m pk sig hv h)).mpr reject
  | some v =>
    obtain ⟨t,path,pc,sp,flag,x8,out,wire⟩ := Rebuilt.LinkedDecode.Stage78.valid_to_return
      g keygenImage scanImage m pk sig v hv
    have r := stepLead l.patch path (by rw [pc0];decide) (notTail pc (by decide) (by decide))
    have frame : Entry.Outside 0xfcd0b0 0xfce350 _ t := fun a ha => out a (by omega)
    have kept' := kept.keep frame (by decide) (by decide)
    obtain ⟨q,pc',sp',live,mem⟩ := parsed_good pc sp flag kept'
    have f := stepLead l.patch q (by rw [pc];decide) (notTail pc' (by decide) (by decide))
    have now : Rebuilt.VerifyWalk.WithData v t := ⟨wire,stayData data frame (by decide)⟩
    have last := digest l h hv pc' sp' x8 live
      (Rebuilt.VerifyWalk.data_keep now (fun a _ => congrFun mem a))
    exact (last.steps f).steps r

def resumed (s : MachineState) := (s.setReg .x1 4096).setPC 4100

theorem remove_first (pc : s.pc=4096) (p : Steps verifyImage s n c t) (hn : n = 41) (hc : c = 41) :
    Steps verifyImage (resumed s) 40 40 t := by
  cases p with
  | refl => contradiction
  | @step _ u _ op k d f e path =>
    have head : fetch verifyImage s=some (.base (.AUIPC .x1 0)) := by
      unfold fetch;rw [pc];unfold verifyImage;rfl
    rw [head,Option.some.injEq] at f
    subst op
    change some ((s.setReg .x1 (s.pc+0)).setPC (s.pc+4)) = some _ at e
    rw [pc,Option.some.injEq] at e
    subst u
    change 1 + d = 41 at hc
    exact path.of_eq (by omega) (by omega)

theorem user_path (l : Linked im) (g : Platform) (h : Hash) (m : ShrincsGolf.Message)
    (pk : PublicKey) (sig : Bytes 2748) :
    Finishes im h (resumed (g.base m pk sig))
      (play h (Port.reference (.verify m pk sig))) 477638 := by
  obtain ⟨p,r,_⟩ := Rebuilt.Clock.Local.Entry.to_first_read g keygenImage scanImage m pk sig
  have first := remove_first (g.ready m pk sig).pc p rfl rfl
  have f := stepLead l.patch first (by exact (by decide : (4100:Word)≠4096))
    (notTail r.pc (by decide) (by decide))
  exact (decoded l g h m pk sig).steps f
end A156.Compact.Price
