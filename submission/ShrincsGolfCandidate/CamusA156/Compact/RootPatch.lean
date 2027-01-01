-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.GateTest
import ShrincsGolfCandidate.CamusA156.Compact.RootCall
import ShrincsGolfCandidate.CamusA156.Compact.ShortGate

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
namespace A156.Compact.Graph
variable {s t : MachineState} {d : Draw} {i j n c b : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2748} {pair : Pair}
    {p : Position} {l : Layer} {idx val : Nat} {h : Hash}

open A156.VerifyWalk.Ranks
open A156.Sign (w rd Here Located)
open A156.Compact.Spill (tableAddr ptr zeros)
variable {im : Image}

def landing := 2755
def redirect : Instr := .JAL .x0 (Shrink.atDist 478 landing)
def returnRoot : Instr := .JAL .x0 (Shrink.atDist (landing+83) 479)
def routine := Spill.code ++ [returnRoot]
structure Linked (im : Image) : Prop where
  patch : Patch im
  site : Here im 478 redirect
  loc : Located im landing routine

theorem compactTable (data : Rebuilt.Clock.Local.Layer.StaticData s) :
    Root.Table s tableAddr ∧ Words s ptr zeros := by
  refine ⟨⟨by decide,by decide,?_⟩,?_⟩
  · intro k hk
    have bound := hk
    rw [Root.size] at bound
    have r := data (81+k) (by omega)
    rw [expected,if_pos (by omega),gap,show 81+k-81=k by omega,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some] at r
    rw [show tableAddr+8*k=0xfce680+8*(81+k) by unfold tableAddr;omega]
    exact r
  · intro k hk
    simp only [zeros,List.length_replicate] at hk
    have r := data (132+k) (by omega)
    rw [expected,if_pos (by omega),gap,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [Root.size];omega),Option.getD_none] at r
    rw [show ptr+8*k=0xfce680+8*(132+k) by unfold ptr;omega]
    change _ = w ((List.replicate 12 0)[k]'(by simp [hk]))
    rw [List.getElem_replicate]
    exact r

theorem result (d : Draw) : w (Root.value (8112*guard d+d.root.val)) = payload d 0 := by
  have bd := d.root.isLt
  rw [Root.value,show (8112*guard d+d.root.val)/8112=guard d by omega,
    show (8112*guard d+d.root.val)%8112=d.root.val by omega]
  rfl

theorem invoke (l : Linked im) (q : Payload)
    (sel : Rebuilt.VerifyWalk.Ranks.Contract s q)
    (data : Rebuilt.Clock.Local.Layer.StaticData s) :
    ∃ n c, Steps im (before0 s q) n c (row0 s q) ∧ c ≤ 820 := by
  obtain ⟨d,r,v⟩ := sel.addr0
  have g : guard d < 2 := by unfold A156.Sampling.guard; omega
  have bd := d.root.isLt
  have lim : 8112*guard d+d.root.val < 16224 := by omega
  obtain ⟨tbl,z⟩ := compactTable (Rebuilt.VerifyWalk.Ranks.Marked.static (mark0 s q) data)
  have a := jumpAbs (i:=478) (j:=landing) (by decide) l.site (before0 s q)
  have loc : Located im landing (Spill.code ++ [returnRoot]) := l.loc
  have go := Spill.call (front loc) lim r rfl tbl z
  rw [result,←v] at go
  have ret := jumpAbs (i:=landing+83) (j:=479) (by decide) (after loc).head
    ((before0 s q).setReg .x8 (q 0))
  obtain ⟨n,c,e,path⟩ := (a.trans go).trans ret
  exact ⟨n,c,path,e⟩

end A156.Compact.Graph
