-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkBeforeSteps
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntrySlice
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalUnrank
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
shrincs_block key5556:=evaluate .key 5556 8
shrincs_block scn5556:=evaluate .scan 5556 8
def st5556 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5556.res.toState s
 | .scan=>scn5556.res.toState s
theorem run5556 {z : Site} {s : MachineState} (pc : Here z 5556 s) :
    Silent z (temps z) s (st5556 z s) 8 8:=by
  cases z
  · exact silent_at key5556 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5556 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5588:=evaluate .key 5588 1
shrincs_block scn5588:=evaluate .scan 5588 1
def st5588 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5588.res.toState s
 | .scan=>scn5588.res.toState s
theorem run5588 {z : Site} {s : MachineState} (pc : Here z 5588 s) :
    Silent z (temps z) s (st5588 z s) 1 1:=by
  cases z
  · exact silent_at key5588 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5588 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5592:=evaluate .key 5592 3
shrincs_block scn5592:=evaluate .scan 5592 3
def st5592 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5592.res.toState s
 | .scan=>scn5592.res.toState s
theorem run5592 {z : Site} {s : MachineState} (pc : Here z 5592 s) :
    Silent z (temps z) s (st5592 z s) 3 3:=by
  cases z
  · exact silent_at key5592 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5592 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5604:=evaluate .key 5604 2
shrincs_block scn5604:=evaluate .scan 5604 2
def st5604 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5604.res.toState s
 | .scan=>scn5604.res.toState s
theorem run5604 {z : Site} {s : MachineState} (pc : Here z 5604 s) :
    Silent z (temps z) s (st5604 z s) 2 2:=by
  cases z
  · exact silent_at key5604 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5604 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5612:=evaluate .key 5612 3
shrincs_block scn5612:=evaluate .scan 5612 3
def st5612 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5612.res.toState s
 | .scan=>scn5612.res.toState s
theorem run5612 {z : Site} {s : MachineState} (pc : Here z 5612 s) :
    Silent z (temps z) s (st5612 z s) 3 3:=by
  cases z
  · exact silent_at key5612 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5612 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5624:=evaluate .key 5624 1
shrincs_block scn5624:=evaluate .scan 5624 1
def st5624 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5624.res.toState s
 | .scan=>scn5624.res.toState s
theorem run5624 {z : Site} {s : MachineState} (pc : Here z 5624 s) :
    Silent z (temps z) s (st5624 z s) 1 1:=by
  cases z
  · exact silent_at key5624 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5624 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5628:=evaluate .key 5628 1
shrincs_block scn5628:=evaluate .scan 5628 1
def st5628 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5628.res.toState s
 | .scan=>scn5628.res.toState s
theorem run5628 {z : Site} {s : MachineState} (pc : Here z 5628 s) :
    Silent z (temps z) s (st5628 z s) 1 1:=by
  cases z
  · exact silent_at key5628 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5628 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5632:=evaluate .key 5632 1
shrincs_block scn5632:=evaluate .scan 5632 1
def st5632 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5632.res.toState s
 | .scan=>scn5632.res.toState s
theorem run5632 {z : Site} {s : MachineState} (pc : Here z 5632 s) :
    Silent z (temps z) s (st5632 z s) 1 1:=by
  cases z
  · exact silent_at key5632 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5632 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5636:=evaluate .key 5636 8
shrincs_block scn5636:=evaluate .scan 5636 8
def st5636 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5636.res.toState s
 | .scan=>scn5636.res.toState s
theorem run5636 {z : Site} {s : MachineState} (pc : Here z 5636 s) :
    Silent z (temps z) s (st5636 z s) 8 8:=by
  cases z
  · exact silent_at key5636 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5636 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
def rawSub (reverse : Bool) (v : Triple) (m : Word) : Triple :=
 let b:=adjust v.x m
 let d:=debit v.y b ^^^ 0xffffffffffffffff#64
 ⟨v.x + 0xffffffffffffffff#64,v.y - b,if reverse then v.z+d else d+v.z⟩
theorem rawSub_eq (r : Bool) (v : Triple) : rawSub r v high=sub v:=by
 have e : 0xffffffffffffffff#64=BitVec.allOnes 64:=by rfl
 unfold rawSub sub
 dsimp only
 rw [e,BitVec.xor_allOnes]
 cases r
 · rfl
 · simp only [if_true]
   rw [BitVec.add_comm v.z]
   rfl
theorem above_x (w : Triple) (h : w.z=1) (ge : high.toNat ≤ w.y.toNat) (nz : w.x ≠ 0) :
   Flow.prime ≤ num w:=by
 by_cases e : w.y=high
 · exact nonzero w h e nz
 · exact above_one w h ge e
theorem stay (w : Triple) (a : Word) (h : w.z=a) :
  Triple.mk w.x w.y a=w:=by rw [← h]
theorem stay_equal (w : Triple) (a b c : Word) (x : w.x=a) (y : w.y=b) (z : w.z=c) :
  Triple.mk a b c=w:=by rw [← x,← y,← z]
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
theorem doubled_zero {z : Site} {s : MachineState} (pc : Here z 5556 s)
    (h0 : (doubled z s).z=0) :
    ∃ t,Silent z (temps z) s t 11 11∧Here z 5668 t ∧
      held z t=doubled z s:=by
  let r:=doubled z s
  let t1:=st5556 z s
  have pc1 : Here z 5612 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5612 else point z 5588:=by
      cases z <;> simp only [t1,st5556,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_pos g] at eq
    exact eq
  let t2:=st5612 z t1
  refine ⟨t2,(run5556 pc).trans (run5612 pc1),?_,?_⟩
  · cases z <;> rfl
  · cases z <;> rfl
theorem doubled_above {z : Site} {s : MachineState} (pc : Here z 5556 s)
    (const : Constants z s)
    (h0 : (doubled z s).z ≠ 0)
    (h1 : (doubled z s).z ≠ 1) :
    ∃ t,Silent z (temps z) s t 17 17∧Here z 5668 t ∧
      held z t=sub (doubled z s):=by
  let r:=doubled z s
  let t1:=st5556 z s
  have pc1 : Here z 5588 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5612 else point z 5588:=by
      cases z <;> simp only [t1,st5556,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5588 z t1
  have pc2 : Here z 5636 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5636 else point z 5592:=by
      cases z <;> simp only [t2,st5588,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_pos g] at eq
    exact eq
  let t3:=st5636 z t2
  refine ⟨t3,((run5556 pc).trans (run5588 pc1)).trans (run5636 pc2),?_,?_⟩
  · cases z <;> rfl
  · have e : held z t3 = rawSub false r (H s) := by cases z <;> rfl
    rw [const.high0,rawSub_eq] at e
    exact e
theorem doubled_less {z : Site} {s : MachineState} (pc : Here z 5556 s)
    (const : Constants z s)
    (h0 : (doubled z s).z ≠ 0)
    (h1 : (doubled z s).z=1)
    (h2 : (doubled z s).y.toNat < high.toNat) :
    ∃ t,Silent z (temps z) s t 14 14∧Here z 5668 t ∧
      held z t=doubled z s:=by
  let r:=doubled z s
  let t1:=st5556 z s
  have pc1 : Here z 5588 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5612 else point z 5588:=by
      cases z <;> simp only [t1,st5556,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5588 z t1
  have pc2 : Here z 5592 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5636 else point z 5592:=by
      cases z <;> simp only [t2,st5588,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5592 z t2
  have pc3 : Here z 5604 t3:=by
    have eq : t3.pc=if !r.y.ult (H s) then point z 5624 else point z 5604:=by
      cases z <;> simp only [t3,st5592,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (!r.y.ult (H s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.high0] using h2
    rw [if_neg g] at eq
    exact eq
  let t4:=st5604 z t3
  refine ⟨t4,(((run5556 pc).trans (run5588 pc1)).trans (run5592 pc2)).trans (run5604 pc3),?_,?_⟩
  · cases z <;> rfl
  · have e : held z t4=⟨r.x,r.y,1⟩:=by
      cases z <;> simp only [held,Result.toState_getReg,RegFile.get,E.eval,t1,st5556,key5556.res,scn5556.res,t2,st5588,key5588.res,scn5588.res,t3,st5592,key5592.res,scn5592.res,t4,st5604,key5604.res,scn5604.res] <;> rfl
    exact e.trans (stay _ _ h1)
theorem doubled_higher {z : Site} {s : MachineState} (pc : Here z 5556 s)
    (const : Constants z s)
    (h0 : (doubled z s).z ≠ 0)
    (h1 : (doubled z s).z=1)
    (h2 : ¬(doubled z s).y.toNat < high.toNat)
    (h3 : (doubled z s).y ≠ high) :
    ∃ t,Silent z (temps z) s t 21 21∧Here z 5668 t ∧
      held z t=sub (doubled z s):=by
  let r:=doubled z s
  let t1:=st5556 z s
  have pc1 : Here z 5588 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5612 else point z 5588:=by
      cases z <;> simp only [t1,st5556,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5588 z t1
  have pc2 : Here z 5592 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5636 else point z 5592:=by
      cases z <;> simp only [t2,st5588,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5592 z t2
  have pc3 : Here z 5624 t3:=by
    have eq : t3.pc=if !r.y.ult (H s) then point z 5624 else point z 5604:=by
      cases z <;> simp only [t3,st5592,Result.toState,SymState.toState_pc] <;> rfl
    have g : (!r.y.ult (H s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.high0] using h2
    rw [if_pos g] at eq
    exact eq
  let t4:=st5624 z t3
  have pc4 : Here z 5636 t4:=by
    have eq : t4.pc=if r.y != H s then point z 5636 else point z 5628:=by
      cases z <;> simp only [t4,st5624,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.y != H s)=true:=by
      simpa [r,const.high0] using h3
    rw [if_pos g] at eq
    exact eq
  let t5:=st5636 z t4
  refine ⟨t5,((((run5556 pc).trans (run5588 pc1)).trans (run5592 pc2)).trans (run5624 pc3)).trans (run5636 pc4),?_,?_⟩
  · cases z <;> rfl
  · have e : held z t5=rawSub false r (H s):=by
      cases z <;> simp only [held,Result.toState_getReg,RegFile.get,E.eval,t1,st5556,key5556.res,scn5556.res,t2,st5588,key5588.res,scn5588.res,t3,st5592,key5592.res,scn5592.res,t4,st5624,key5624.res,scn5624.res,t5,st5636,key5636.res,scn5636.res] <;> rfl
    rw [const.high0,rawSub_eq] at e
    exact e
theorem doubled_low {z : Site} {s : MachineState} (pc : Here z 5556 s)
    (const : Constants z s)
    (h0 : (doubled z s).z ≠ 0)
    (h1 : (doubled z s).z=1)
    (h2 : ¬(doubled z s).y.toNat < high.toNat)
    (h3 : (doubled z s).y=high)
    (h4 : (doubled z s).x ≠ 0) :
    ∃ t,Silent z (temps z) s t 23 23∧Here z 5668 t ∧
      held z t=sub (doubled z s):=by
  let r:=doubled z s
  let t1:=st5556 z s
  have pc1 : Here z 5588 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5612 else point z 5588:=by
      cases z <;> simp only [t1,st5556,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5588 z t1
  have pc2 : Here z 5592 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5636 else point z 5592:=by
      cases z <;> simp only [t2,st5588,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5592 z t2
  have pc3 : Here z 5624 t3:=by
    have eq : t3.pc=if !r.y.ult (H s) then point z 5624 else point z 5604:=by
      cases z <;> simp only [t3,st5592,Result.toState,SymState.toState_pc] <;> rfl
    have g : (!r.y.ult (H s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.high0] using h2
    rw [if_pos g] at eq
    exact eq
  let t4:=st5624 z t3
  have pc4 : Here z 5628 t4:=by
    have eq : t4.pc=if r.y != H s then point z 5636 else point z 5628:=by
      cases z <;> simp only [t4,st5624,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.y != H s)=true:=by
      simpa [r,const.high0] using h3
    rw [if_neg g] at eq
    exact eq
  let t5:=st5628 z t4
  have pc5 : Here z 5632 t5:=by
    have eq : t5.pc=if r.x == 0 then point z 5668 else point z 5632:=by
      cases z <;> simp only [t5,st5628,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.x == 0)=true:=by
      simpa [r] using h4
    rw [if_neg g] at eq
    exact eq
  let t6:=st5632 z t5
  have pc6 : Here z 5636 t6:=by cases z <;> rfl
  let t7:=st5636 z t6
  refine ⟨t7,((((((run5556 pc).trans (run5588 pc1)).trans (run5592 pc2)).trans (run5624 pc3)).trans (run5628 pc4)).trans (run5632 pc5)).trans (run5636 pc6),?_,?_⟩
  · cases z <;> rfl
  · have e : held z t7=rawSub false (⟨r.x,H s,r.z⟩ : Triple) (H s):=by
      cases z <;> simp only [held,Result.toState_getReg,RegFile.get,E.eval,t1,st5556,key5556.res,scn5556.res,t2,st5588,key5588.res,scn5588.res,t3,st5592,key5592.res,scn5592.res,t4,st5624,key5624.res,scn5624.res,t5,st5628,key5628.res,scn5628.res,t6,st5632,key5632.res,scn5632.res,t7,st5636,key5636.res,scn5636.res] <;> rfl
    rw [const.high0,rawSub_eq] at e
    exact e.trans (congrArg sub (stay_equal (doubled z s) _ _ _ rfl h3 rfl))
theorem doubled_same {z : Site} {s : MachineState} (pc : Here z 5556 s)
    (const : Constants z s)
    (h0 : (doubled z s).z ≠ 0)
    (h1 : (doubled z s).z=1)
    (h2 : ¬(doubled z s).y.toNat < high.toNat)
    (h3 : (doubled z s).y=high)
    (h4 : (doubled z s).x=0) :
    ∃ t,Silent z (temps z) s t 14 14∧Here z 5668 t ∧
      held z t=doubled z s:=by
  let r:=doubled z s
  let t1:=st5556 z s
  have pc1 : Here z 5588 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5612 else point z 5588:=by
      cases z <;> simp only [t1,st5556,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5588 z t1
  have pc2 : Here z 5592 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5636 else point z 5592:=by
      cases z <;> simp only [t2,st5588,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5592 z t2
  have pc3 : Here z 5624 t3:=by
    have eq : t3.pc=if !r.y.ult (H s) then point z 5624 else point z 5604:=by
      cases z <;> simp only [t3,st5592,Result.toState,SymState.toState_pc] <;> rfl
    have g : (!r.y.ult (H s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.high0] using h2
    rw [if_pos g] at eq
    exact eq
  let t4:=st5624 z t3
  have pc4 : Here z 5628 t4:=by
    have eq : t4.pc=if r.y != H s then point z 5636 else point z 5628:=by
      cases z <;> simp only [t4,st5624,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.y != H s)=true:=by
      simpa [r,const.high0] using h3
    rw [if_neg g] at eq
    exact eq
  let t5:=st5628 z t4
  have pc5 : Here z 5668 t5:=by
    have eq : t5.pc=if r.x == 0 then point z 5668 else point z 5632:=by
      cases z <;> simp only [t5,st5628,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.x == 0)=true:=by
      simpa [r] using h4
    rw [if_pos g] at eq
    exact eq
  refine ⟨t5,((((run5556 pc).trans (run5588 pc1)).trans (run5592 pc2)).trans (run5624 pc3)).trans (run5628 pc4),?_,?_⟩
  · exact pc5
  · have e : held z t5=⟨r.x,H s,1⟩:=by
      cases z <;> simp only [held,Result.toState_getReg,RegFile.get,E.eval,t1,st5556,key5556.res,scn5556.res,t2,st5588,key5588.res,scn5588.res,t3,st5592,key5592.res,scn5592.res,t4,st5624,key5624.res,scn5624.res,t5,st5628,key5628.res,scn5628.res] <;> rfl
    rw [const.high0] at e
    exact e.trans (stay_equal _ _ _ _ rfl h3 h1)
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
shrincs_block key5676:=evaluate .key 5676 10
shrincs_block scn5676:=evaluate .scan 5676 10
def st5676 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5676.res.toState s
 | .scan=>scn5676.res.toState s
theorem run5676 {z : Site} {s : MachineState} (pc : Here z 5676 s) :
    Silent z (temps z) s (st5676 z s) 10 10:=by
  cases z
  · exact silent_at key5676 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5676 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5716:=evaluate .key 5716 1
shrincs_block scn5716:=evaluate .scan 5716 1
def st5716 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5716.res.toState s
 | .scan=>scn5716.res.toState s
theorem run5716 {z : Site} {s : MachineState} (pc : Here z 5716 s) :
    Silent z (temps z) s (st5716 z s) 1 1:=by
  cases z
  · exact silent_at key5716 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5716 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5720:=evaluate .key 5720 3
shrincs_block scn5720:=evaluate .scan 5720 3
def st5720 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5720.res.toState s
 | .scan=>scn5720.res.toState s
theorem run5720 {z : Site} {s : MachineState} (pc : Here z 5720 s) :
    Silent z (temps z) s (st5720 z s) 3 3:=by
  cases z
  · exact silent_at key5720 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5720 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5732:=evaluate .key 5732 3
shrincs_block scn5732:=evaluate .scan 5732 3
def st5732 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5732.res.toState s
 | .scan=>scn5732.res.toState s
theorem run5732 {z : Site} {s : MachineState} (pc : Here z 5732 s) :
    Silent z (temps z) s (st5732 z s) 3 3:=by
  cases z
  · exact silent_at key5732 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5732 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5744:=evaluate .key 5744 4
shrincs_block scn5744:=evaluate .scan 5744 4
def st5744 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5744.res.toState s
 | .scan=>scn5744.res.toState s
theorem run5744 {z : Site} {s : MachineState} (pc : Here z 5744 s) :
    Silent z (temps z) s (st5744 z s) 4 4:=by
  cases z
  · exact silent_at key5744 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5744 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5760:=evaluate .key 5760 1
shrincs_block scn5760:=evaluate .scan 5760 1
def st5760 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5760.res.toState s
 | .scan=>scn5760.res.toState s
theorem run5760 {z : Site} {s : MachineState} (pc : Here z 5760 s) :
    Silent z (temps z) s (st5760 z s) 1 1:=by
  cases z
  · exact silent_at key5760 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5760 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5764:=evaluate .key 5764 2
shrincs_block scn5764:=evaluate .scan 5764 2
def st5764 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5764.res.toState s
 | .scan=>scn5764.res.toState s
theorem run5764 {z : Site} {s : MachineState} (pc : Here z 5764 s) :
    Silent z (temps z) s (st5764 z s) 2 2:=by
  cases z
  · exact silent_at key5764 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5764 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5772:=evaluate .key 5772 2
shrincs_block scn5772:=evaluate .scan 5772 2
def st5772 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5772.res.toState s
 | .scan=>scn5772.res.toState s
theorem run5772 {z : Site} {s : MachineState} (pc : Here z 5772 s) :
    Silent z (temps z) s (st5772 z s) 2 2:=by
  cases z
  · exact silent_at key5772 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5772 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5516:=evaluate .key 5516 8
shrincs_block scn5516:=evaluate .scan 5516 8
def st5516 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5516.res.toState s
 | .scan=>scn5516.res.toState s
theorem run5516 {z : Site} {s : MachineState} (pc : Here z 5516 s) :
    Silent z (temps z) s (st5516 z s) 8 8:=by
  cases z
  · exact silent_at key5516 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5516 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
theorem added_zero {z : Site} {s : MachineState} (pc : Here z 5676 s)
    (h0 : (added z s).z=0) :
    ∃ t,Silent z (temps z) s t 14 14∧Here z 5548 t ∧
      held z t=added z s:=by
  let r:=added z s
  let t1:=st5676 z s
  have pc1 : Here z 5744 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5744 else point z 5716:=by
      cases z <;> simp only [t1,st5676,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_pos g] at eq
    exact eq
  let t2:=st5744 z t1
  refine ⟨t2,(run5676 pc).trans (run5744 pc1),?_,?_⟩
  · cases z <;> rfl
  · cases z <;> rfl
theorem added_above {z : Site} {s : MachineState} (pc : Here z 5676 s)
    (const : Constants z s)
    (h0 : (added z s).z ≠ 0)
    (h1 : (added z s).z ≠ 1) :
    ∃ t,Silent z (temps z) s t 19 19∧Here z 5548 t ∧
      held z t=sub (added z s):=by
  let r:=added z s
  let t1:=st5676 z s
  have pc1 : Here z 5716 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5744 else point z 5716:=by
      cases z <;> simp only [t1,st5676,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5716 z t1
  have pc2 : Here z 5516 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5516 else point z 5720:=by
      cases z <;> simp only [t2,st5716,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_pos g] at eq
    exact eq
  let t3:=st5516 z t2
  refine ⟨t3,((run5676 pc).trans (run5716 pc1)).trans (run5516 pc2),?_,?_⟩
  · cases z <;> rfl
  · have e : held z t3 = rawSub true r (H s) := by cases z <;> rfl
    rw [const.high0,rawSub_eq] at e
    exact e
theorem added_less {z : Site} {s : MachineState} (pc : Here z 5676 s)
    (const : Constants z s)
    (h0 : (added z s).z ≠ 0)
    (h1 : (added z s).z=1)
    (h2 : (added z s).y.toNat < high.toNat) :
    ∃ t,Silent z (temps z) s t 17 17∧Here z 5548 t ∧
      held z t=added z s:=by
  let r:=added z s
  let t1:=st5676 z s
  have pc1 : Here z 5716 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5744 else point z 5716:=by
      cases z <;> simp only [t1,st5676,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5716 z t1
  have pc2 : Here z 5720 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5516 else point z 5720:=by
      cases z <;> simp only [t2,st5716,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5720 z t2
  have pc3 : Here z 5732 t3:=by
    have eq : t3.pc=if !r.y.ult (H s) then point z 5760 else point z 5732:=by
      cases z <;> simp only [t3,st5720,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (!r.y.ult (H s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.high0] using h2
    rw [if_neg g] at eq
    exact eq
  let t4:=st5732 z t3
  refine ⟨t4,(((run5676 pc).trans (run5716 pc1)).trans (run5720 pc2)).trans (run5732 pc3),?_,?_⟩
  · cases z <;> rfl
  · have e : held z t4=⟨r.x,r.y,1⟩:=by
      cases z <;> simp only [held,Result.toState_getReg,RegFile.get,E.eval,t1,st5676,key5676.res,scn5676.res,t2,st5716,key5716.res,scn5716.res,t3,st5720,key5720.res,scn5720.res,t4,st5732,key5732.res,scn5732.res] <;> rfl
    exact e.trans (stay _ _ h1)
theorem added_higher {z : Site} {s : MachineState} (pc : Here z 5676 s)
    (const : Constants z s)
    (h0 : (added z s).z ≠ 0)
    (h1 : (added z s).z=1)
    (h2 : ¬(added z s).y.toNat < high.toNat)
    (h3 : (added z s).x=0)
    (h4 : (added z s).y ≠ high) :
    ∃ t,Silent z (temps z) s t 25 25∧Here z 5548 t ∧
      held z t=sub (added z s):=by
  let r:=added z s
  let t1:=st5676 z s
  have pc1 : Here z 5716 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5744 else point z 5716:=by
      cases z <;> simp only [t1,st5676,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5716 z t1
  have pc2 : Here z 5720 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5516 else point z 5720:=by
      cases z <;> simp only [t2,st5716,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5720 z t2
  have pc3 : Here z 5760 t3:=by
    have eq : t3.pc=if !r.y.ult (H s) then point z 5760 else point z 5732:=by
      cases z <;> simp only [t3,st5720,Result.toState,SymState.toState_pc] <;> rfl
    have g : (!r.y.ult (H s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.high0] using h2
    rw [if_pos g] at eq
    exact eq
  let t4:=st5760 z t3
  have pc4 : Here z 5764 t4:=by
    have eq : t4.pc=if r.x != 0 then point z 5516 else point z 5764:=by
      cases z <;> simp only [t4,st5760,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.x != 0)=true:=by
      simpa [r] using h3
    rw [if_neg g] at eq
    exact eq
  let t5:=st5764 z t4
  have pc5 : Here z 5516 t5:=by
    have eq : t5.pc=if r.y != H s then point z 5516 else point z 5772:=by
      cases z <;> simp only [t5,st5764,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.y != H s)=true:=by
      simpa [r,const.high0] using h4
    rw [if_pos g] at eq
    exact eq
  let t6:=st5516 z t5
  refine ⟨t6,(((((run5676 pc).trans (run5716 pc1)).trans (run5720 pc2)).trans (run5760 pc3)).trans (run5764 pc4)).trans (run5516 pc5),?_,?_⟩
  · cases z <;> rfl
  · have e : held z t6=rawSub true r (H s):=by
      cases z <;> simp only [held,Result.toState_getReg,RegFile.get,E.eval,t1,st5676,key5676.res,scn5676.res,t2,st5716,key5716.res,scn5716.res,t3,st5720,key5720.res,scn5720.res,t4,st5760,key5760.res,scn5760.res,t5,st5764,key5764.res,scn5764.res,t6,st5516,key5516.res,scn5516.res] <;> rfl
    rw [const.high0,rawSub_eq] at e
    exact e
theorem added_low {z : Site} {s : MachineState} (pc : Here z 5676 s)
    (const : Constants z s)
    (h0 : (added z s).z ≠ 0)
    (h1 : (added z s).z=1)
    (h2 : ¬(added z s).y.toNat < high.toNat)
    (h3 : (added z s).x ≠ 0) :
    ∃ t,Silent z (temps z) s t 23 23∧Here z 5548 t ∧
      held z t=sub (added z s):=by
  let r:=added z s
  let t1:=st5676 z s
  have pc1 : Here z 5716 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5744 else point z 5716:=by
      cases z <;> simp only [t1,st5676,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5716 z t1
  have pc2 : Here z 5720 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5516 else point z 5720:=by
      cases z <;> simp only [t2,st5716,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5720 z t2
  have pc3 : Here z 5760 t3:=by
    have eq : t3.pc=if !r.y.ult (H s) then point z 5760 else point z 5732:=by
      cases z <;> simp only [t3,st5720,Result.toState,SymState.toState_pc] <;> rfl
    have g : (!r.y.ult (H s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.high0] using h2
    rw [if_pos g] at eq
    exact eq
  let t4:=st5760 z t3
  have pc4 : Here z 5516 t4:=by
    have eq : t4.pc=if r.x != 0 then point z 5516 else point z 5764:=by
      cases z <;> simp only [t4,st5760,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.x != 0)=true:=by
      simpa [r] using h3
    rw [if_pos g] at eq
    exact eq
  let t5:=st5516 z t4
  refine ⟨t5,((((run5676 pc).trans (run5716 pc1)).trans (run5720 pc2)).trans (run5760 pc3)).trans (run5516 pc4),?_,?_⟩
  · cases z <;> rfl
  · have e : held z t5=rawSub true r (H s):=by
      cases z <;> simp only [held,Result.toState_getReg,RegFile.get,E.eval,t1,st5676,key5676.res,scn5676.res,t2,st5716,key5716.res,scn5716.res,t3,st5720,key5720.res,scn5720.res,t4,st5760,key5760.res,scn5760.res,t5,st5516,key5516.res,scn5516.res] <;> rfl
    rw [const.high0,rawSub_eq] at e
    exact e
theorem added_same {z : Site} {s : MachineState} (pc : Here z 5676 s)
    (const : Constants z s)
    (h0 : (added z s).z ≠ 0)
    (h1 : (added z s).z=1)
    (h2 : ¬(added z s).y.toNat < high.toNat)
    (h3 : (added z s).x=0)
    (h4 : (added z s).y=high) :
    ∃ t,Silent z (temps z) s t 19 19∧Here z 5548 t ∧
      held z t=added z s:=by
  let r:=added z s
  let t1:=st5676 z s
  have pc1 : Here z 5716 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5744 else point z 5716:=by
      cases z <;> simp only [t1,st5676,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5716 z t1
  have pc2 : Here z 5720 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5516 else point z 5720:=by
      cases z <;> simp only [t2,st5716,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5720 z t2
  have pc3 : Here z 5760 t3:=by
    have eq : t3.pc=if !r.y.ult (H s) then point z 5760 else point z 5732:=by
      cases z <;> simp only [t3,st5720,Result.toState,SymState.toState_pc] <;> rfl
    have g : (!r.y.ult (H s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.high0] using h2
    rw [if_pos g] at eq
    exact eq
  let t4:=st5760 z t3
  have pc4 : Here z 5764 t4:=by
    have eq : t4.pc=if r.x != 0 then point z 5516 else point z 5764:=by
      cases z <;> simp only [t4,st5760,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.x != 0)=true:=by
      simpa [r] using h3
    rw [if_neg g] at eq
    exact eq
  let t5:=st5764 z t4
  have pc5 : Here z 5772 t5:=by
    have eq : t5.pc=if r.y != H s then point z 5516 else point z 5772:=by
      cases z <;> simp only [t5,st5764,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.y != H s)=true:=by
      simpa [r,const.high0] using h4
    rw [if_neg g] at eq
    exact eq
  let t6:=st5772 z t5
  refine ⟨t6,(((((run5676 pc).trans (run5716 pc1)).trans (run5720 pc2)).trans (run5760 pc3)).trans (run5764 pc4)).trans (run5772 pc5),?_,?_⟩
  · cases z <;> rfl
  · have e : held z t6=⟨0,H s,1⟩:=by
      cases z <;> simp only [held,Result.toState_getReg,RegFile.get,E.eval,t1,st5676,key5676.res,scn5676.res,t2,st5716,key5716.res,scn5716.res,t3,st5720,key5720.res,scn5720.res,t4,st5760,key5760.res,scn5760.res,t5,st5764,key5764.res,scn5764.res,t6,st5772,key5772.res,scn5772.res] <;> rfl
    rw [const.high0] at e
    exact e.trans (stay_equal _ _ _ _ h3 h4 h1)
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
shrincs_block key5780:=evaluate .key 5780 16
shrincs_block scn5780:=evaluate .scan 5780 16
def st5780 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5780.res.toState s
 | .scan=>scn5780.res.toState s
theorem run5780 {z : Site} {s : MachineState} (pc : Here z 5780 s) (hv : Readable (coeffAddr z s)) :
    Silent z (polyRegs z) s (st5780 z s) 16 19:=by
  cases z
  · exact silent_at key5780 (by decide) (by decide) (by decide) pc hv rfl rfl rfl rfl
  · exact silent_at scn5780 (by decide) (by decide) (by decide) pc hv rfl rfl rfl rfl
shrincs_block key5844:=evaluate .key 5844 1
shrincs_block scn5844:=evaluate .scan 5844 1
def st5844 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5844.res.toState s
 | .scan=>scn5844.res.toState s
theorem run5844 {z : Site} {s : MachineState} (pc : Here z 5844 s) :
    Silent z (polyRegs z) s (st5844 z s) 1 1:=by
  cases z
  · exact silent_at key5844 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5844 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5848:=evaluate .key 5848 2
shrincs_block scn5848:=evaluate .scan 5848 2
def st5848 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5848.res.toState s
 | .scan=>scn5848.res.toState s
theorem run5848 {z : Site} {s : MachineState} (pc : Here z 5848 s) :
    Silent z (polyRegs z) s (st5848 z s) 2 2:=by
  cases z
  · exact silent_at key5848 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5848 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5856:=evaluate .key 5856 1
shrincs_block scn5856:=evaluate .scan 5856 1
def st5856 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5856.res.toState s
 | .scan=>scn5856.res.toState s
theorem run5856 {z : Site} {s : MachineState} (pc : Here z 5856 s) :
    Silent z (polyRegs z) s (st5856 z s) 1 1:=by
  cases z
  · exact silent_at key5856 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5856 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5860:=evaluate .key 5860 2
shrincs_block scn5860:=evaluate .scan 5860 2
def st5860 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5860.res.toState s
 | .scan=>scn5860.res.toState s
theorem run5860 {z : Site} {s : MachineState} (pc : Here z 5860 s) :
    Silent z (polyRegs z) s (st5860 z s) 2 2:=by
  cases z
  · exact silent_at key5860 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5860 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5868:=evaluate .key 5868 3
shrincs_block scn5868:=evaluate .scan 5868 3
def st5868 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5868.res.toState s
 | .scan=>scn5868.res.toState s
theorem run5868 {z : Site} {s : MachineState} (pc : Here z 5868 s) :
    Silent z (polyRegs z) s (st5868 z s) 3 3:=by
  cases z
  · exact silent_at key5868 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5868 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5880:=evaluate .key 5880 2
shrincs_block scn5880:=evaluate .scan 5880 2
def st5880 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5880.res.toState s
 | .scan=>scn5880.res.toState s
theorem run5880 {z : Site} {s : MachineState} (pc : Here z 5880 s) :
    Silent z (polyRegs z) s (st5880 z s) 2 2:=by
  cases z
  · exact silent_at key5880 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5880 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5460:=evaluate .key 5460 8
shrincs_block scn5460:=evaluate .scan 5460 8
def st5460 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5460.res.toState s
 | .scan=>scn5460.res.toState s
theorem run5460 {z : Site} {s : MachineState} (pc : Here z 5460 s) :
    Silent z (polyRegs z) s (st5460 z s) 8 8:=by
  cases z
  · exact silent_at key5460 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5460 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
theorem advanced_zero {z : Site} {s : MachineState} (pc : Here z 5780 s)
    (v : Readable (coeffAddr z s))
    (h0 : (advanced z s).z=0) :
    ∃ t,Silent z (polyRegs z) s t 18 21∧Here z 5492 t ∧
      acc t=advanced z s∧index z t=prev (index z s):=by
  let r:=advanced z s
  let t1:=st5780 z s
  have pc1 : Here z 5880 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5880 else point z 5844:=by
      cases z <;> simp only [t1,st5780,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_pos g] at eq
    exact eq
  let t2:=st5880 z t1
  refine ⟨t2,(run5780 pc v).trans (run5880 pc1),?_,?_,?_⟩
  · cases z <;> rfl
  · cases z <;> rfl
  · cases z <;> rfl
theorem advanced_above {z : Site} {s : MachineState} (pc : Here z 5780 s)
    (v : Readable (coeffAddr z s))
    (const : Constants z s)
    (h0 : (advanced z s).z ≠ 0)
    (h1 : (advanced z s).z ≠ 1) :
    ∃ t,Silent z (polyRegs z) s t 25 28∧Here z 5492 t ∧
      acc t=sub (advanced z s)∧index z t=prev (index z s):=by
  let r:=advanced z s
  let t1:=st5780 z s
  have pc1 : Here z 5844 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5880 else point z 5844:=by
      cases z <;> simp only [t1,st5780,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5844 z t1
  have pc2 : Here z 5460 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5460 else point z 5848:=by
      cases z <;> simp only [t2,st5844,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_pos g] at eq
    exact eq
  let t3:=st5460 z t2
  refine ⟨t3,((run5780 pc v).trans (run5844 pc1)).trans (run5460 pc2),?_,?_,?_⟩
  · cases z <;> rfl
  · have e : acc t3 = rawSub true r (H s) := by cases z <;> rfl
    rw [const.high0,rawSub_eq] at e
    exact e
  · cases z <;> rfl
theorem advanced_less {z : Site} {s : MachineState} (pc : Here z 5780 s)
    (v : Readable (coeffAddr z s))
    (const : Constants z s)
    (h0 : (advanced z s).z ≠ 0)
    (h1 : (advanced z s).z=1)
    (h2 : (advanced z s).y.toNat < high.toNat) :
    ∃ t,Silent z (polyRegs z) s t 19 22∧Here z 5492 t ∧
      acc t=advanced z s∧index z t=prev (index z s):=by
  let r:=advanced z s
  let t1:=st5780 z s
  have pc1 : Here z 5844 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5880 else point z 5844:=by
      cases z <;> simp only [t1,st5780,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5844 z t1
  have pc2 : Here z 5848 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5460 else point z 5848:=by
      cases z <;> simp only [t2,st5844,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5848 z t2
  have pc3 : Here z 5492 t3:=by
    have eq : t3.pc=if r.y.ult (z.m s) then point z 5492 else point z 5856:=by
      cases z <;> simp only [t3,st5848,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.y.ult (z.m s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.modulus] using h2
    rw [if_pos g] at eq
    exact eq
  refine ⟨t3,((run5780 pc v).trans (run5844 pc1)).trans (run5848 pc2),?_,?_,?_⟩
  · exact pc3
  · have e : acc t3 = ⟨r.x,r.y,1⟩ := by cases z <;> rfl
    exact e.trans (stay _ _ h1)
  · cases z <;> rfl
theorem advanced_higher {z : Site} {s : MachineState} (pc : Here z 5780 s)
    (v : Readable (coeffAddr z s))
    (const : Constants z s)
    (h0 : (advanced z s).z ≠ 0)
    (h1 : (advanced z s).z=1)
    (h2 : ¬(advanced z s).y.toNat < high.toNat)
    (h3 : (advanced z s).x=0)
    (h4 : (advanced z s).y ≠ high) :
    ∃ t,Silent z (polyRegs z) s t 30 33∧Here z 5492 t ∧
      acc t=sub (advanced z s)∧index z t=prev (index z s):=by
  let r:=advanced z s
  let t1:=st5780 z s
  have pc1 : Here z 5844 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5880 else point z 5844:=by
      cases z <;> simp only [t1,st5780,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5844 z t1
  have pc2 : Here z 5848 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5460 else point z 5848:=by
      cases z <;> simp only [t2,st5844,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5848 z t2
  have pc3 : Here z 5856 t3:=by
    have eq : t3.pc=if r.y.ult (z.m s) then point z 5492 else point z 5856:=by
      cases z <;> simp only [t3,st5848,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.y.ult (z.m s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.modulus] using h2
    rw [if_neg g] at eq
    exact eq
  let t4:=st5856 z t3
  have pc4 : Here z 5860 t4:=by
    have eq : t4.pc=if r.x != 0 then point z 5460 else point z 5860:=by
      cases z <;> simp only [t4,st5856,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.x != 0)=true:=by
      simpa [r] using h3
    rw [if_neg g] at eq
    exact eq
  let t5:=st5860 z t4
  have pc5 : Here z 5460 t5:=by
    have eq : t5.pc=if r.y != H s then point z 5460 else point z 5868:=by
      cases z <;> simp only [t5,st5860,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.y != H s)=true:=by
      simpa [r,const.high0] using h4
    rw [if_pos g] at eq
    exact eq
  let t6:=st5460 z t5
  refine ⟨t6,(((((run5780 pc v).trans (run5844 pc1)).trans (run5848 pc2)).trans (run5856 pc3)).trans (run5860 pc4)).trans (run5460 pc5),?_,?_,?_⟩
  · cases z <;> rfl
  · have e : acc t6=rawSub true r (H s):=by
      cases z <;> simp only [acc,Result.toState_getReg,RegFile.get,E.eval,t1,st5780,key5780.res,scn5780.res,t2,st5844,key5844.res,scn5844.res,t3,st5848,key5848.res,scn5848.res,t4,st5856,key5856.res,scn5856.res,t5,st5860,key5860.res,scn5860.res,t6,st5460,key5460.res,scn5460.res] <;> rfl
    rw [const.high0,rawSub_eq] at e
    exact e
  · cases z <;> rfl
theorem advanced_low {z : Site} {s : MachineState} (pc : Here z 5780 s)
    (v : Readable (coeffAddr z s))
    (const : Constants z s)
    (h0 : (advanced z s).z ≠ 0)
    (h1 : (advanced z s).z=1)
    (h2 : ¬(advanced z s).y.toNat < high.toNat)
    (h3 : (advanced z s).x ≠ 0) :
    ∃ t,Silent z (polyRegs z) s t 28 31∧Here z 5492 t ∧
      acc t=sub (advanced z s)∧index z t=prev (index z s):=by
  let r:=advanced z s
  let t1:=st5780 z s
  have pc1 : Here z 5844 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5880 else point z 5844:=by
      cases z <;> simp only [t1,st5780,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5844 z t1
  have pc2 : Here z 5848 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5460 else point z 5848:=by
      cases z <;> simp only [t2,st5844,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5848 z t2
  have pc3 : Here z 5856 t3:=by
    have eq : t3.pc=if r.y.ult (z.m s) then point z 5492 else point z 5856:=by
      cases z <;> simp only [t3,st5848,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.y.ult (z.m s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.modulus] using h2
    rw [if_neg g] at eq
    exact eq
  let t4:=st5856 z t3
  have pc4 : Here z 5460 t4:=by
    have eq : t4.pc=if r.x != 0 then point z 5460 else point z 5860:=by
      cases z <;> simp only [t4,st5856,Result.toState,SymState.toState_pc] <;> rfl
    have g : (r.x != 0)=true:=by
      simpa [r] using h3
    rw [if_pos g] at eq
    exact eq
  let t5:=st5460 z t4
  refine ⟨t5,((((run5780 pc v).trans (run5844 pc1)).trans (run5848 pc2)).trans (run5856 pc3)).trans (run5460 pc4),?_,?_,?_⟩
  · cases z <;> rfl
  · have e : acc t5=rawSub true r (H s):=by
      cases z <;> simp only [acc,Result.toState_getReg,RegFile.get,E.eval,t1,st5780,key5780.res,scn5780.res,t2,st5844,key5844.res,scn5844.res,t3,st5848,key5848.res,scn5848.res,t4,st5856,key5856.res,scn5856.res,t5,st5460,key5460.res,scn5460.res] <;> rfl
    rw [const.high0,rawSub_eq] at e
    exact e
  · cases z <;> rfl
theorem advanced_same {z : Site} {s : MachineState} (pc : Here z 5780 s)
    (v : Readable (coeffAddr z s))
    (const : Constants z s)
    (h0 : (advanced z s).z ≠ 0)
    (h1 : (advanced z s).z=1)
    (h2 : ¬(advanced z s).y.toNat < high.toNat)
    (h3 : (advanced z s).x=0)
    (h4 : (advanced z s).y=high) :
    ∃ t,Silent z (polyRegs z) s t 25 28∧Here z 5492 t ∧
      acc t=advanced z s∧index z t=prev (index z s):=by
  let r:=advanced z s
  let t1:=st5780 z s
  have pc1 : Here z 5844 t1:=by
    have eq : t1.pc=if r.z == 0 then point z 5880 else point z 5844:=by
      cases z <;> simp only [t1,st5780,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z == 0)=true:=by
      simpa [r] using h0
    rw [if_neg g] at eq
    exact eq
  let t2:=st5844 z t1
  have pc2 : Here z 5848 t2:=by
    have eq : t2.pc=if r.z != z.unit s then point z 5460 else point z 5848:=by
      cases z <;> simp only [t2,st5844,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.z != z.unit s)=true:=by
      simpa [r,const.unit] using h1
    rw [if_neg g] at eq
    exact eq
  let t3:=st5848 z t2
  have pc3 : Here z 5856 t3:=by
    have eq : t3.pc=if r.y.ult (z.m s) then point z 5492 else point z 5856:=by
      cases z <;> simp only [t3,st5848,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.y.ult (z.m s))=true:=by
      simpa [r,BitVec.ult_eq_decide,const.modulus] using h2
    rw [if_neg g] at eq
    exact eq
  let t4:=st5856 z t3
  have pc4 : Here z 5860 t4:=by
    have eq : t4.pc=if r.x != 0 then point z 5460 else point z 5860:=by
      cases z <;> simp only [t4,st5856,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.x != 0)=true:=by
      simpa [r] using h3
    rw [if_neg g] at eq
    exact eq
  let t5:=st5860 z t4
  have pc5 : Here z 5868 t5:=by
    have eq : t5.pc=if r.y != H s then point z 5460 else point z 5868:=by
      cases z <;> simp only [t5,st5860,Result.toState,SymState.toState_pc] <;> rfl
    have g : ¬ (r.y != H s)=true:=by
      simpa [r,const.high0] using h4
    rw [if_neg g] at eq
    exact eq
  let t6:=st5868 z t5
  refine ⟨t6,(((((run5780 pc v).trans (run5844 pc1)).trans (run5848 pc2)).trans (run5856 pc3)).trans (run5860 pc4)).trans (run5868 pc5),?_,?_,?_⟩
  · cases z <;> rfl
  · have e : acc t6=⟨0,H s,1⟩:=by
      cases z <;> simp only [acc,Result.toState_getReg,RegFile.get,E.eval,t1,st5780,key5780.res,scn5780.res,t2,st5844,key5844.res,scn5844.res,t3,st5848,key5848.res,scn5848.res,t4,st5856,key5856.res,scn5856.res,t5,st5860,key5860.res,scn5860.res,t6,st5868,key5868.res,scn5868.res] <;> rfl
    rw [const.high0] at e
    exact e.trans (stay_equal _ _ _ _ h3 h4 h1)
  · cases z <;> rfl
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
theorem doubled_valid {z : Site} {s : MachineState} (pc : Here z 5556 s)
    (const : Constants z s) (hi : num (doubled z s) < 2 * Flow.prime) :
    ∃ t n,n ≤ 23∧Silent z (temps z) s t n n∧Here z 5668 t ∧
      num (held z t)=num (doubled z s) % Flow.prime:=by
  let r:=doubled z s
  by_cases h0 : r.z=0
  · obtain ⟨t,run,loc,eq⟩:=doubled_zero pc h0
    refine ⟨t,11,by decide,run,loc,?_⟩
    rw [eq]
    exact canonical _ (low_zero _ h0)
  by_cases h1 : r.z=1
  swap
  · obtain ⟨t,run,loc,eq⟩:=doubled_above pc const h0 h1
    refine ⟨t,17,by decide,run,loc,?_⟩
    rw [eq]
    exact sub_ok _ (greater _ h0 h1) hi
  by_cases h2 : r.y.toNat < high.toNat
  · obtain ⟨t,run,loc,eq⟩:=doubled_less pc const h0 h1 h2
    refine ⟨t,14,by decide,run,loc,?_⟩
    rw [eq]
    exact canonical _ (low_one _ h1 h2)
  by_cases h3 : r.y=high
  swap
  · obtain ⟨t,run,loc,eq⟩:=doubled_higher pc const h0 h1 h2 h3
    refine ⟨t,21,by decide,run,loc,?_⟩
    rw [eq]
    exact sub_ok _ (above_one _ h1 (Nat.le_of_not_lt h2) h3) hi
  by_cases h4 : r.x=0
  · obtain ⟨t,run,loc,eq⟩:=doubled_same pc const h0 h1 h2 h3 h4
    refine ⟨t,14,by decide,run,loc,?_⟩
    rw [eq]
    exact canonical _ (below _ h1 h3 h4)
  · obtain ⟨t,run,loc,eq⟩:=doubled_low pc const h0 h1 h2 h3 h4
    refine ⟨t,23,by decide,run,loc,?_⟩
    rw [eq]
    exact sub_ok _ (nonzero _ h1 h3 h4) hi
theorem added_valid {z : Site} {s : MachineState} (pc : Here z 5676 s)
    (const : Constants z s) (hi : num (added z s) < 2 * Flow.prime) :
    ∃ t n,n ≤ 25∧Silent z (temps z) s t n n∧Here z 5548 t ∧
      num (held z t)=num (added z s) % Flow.prime:=by
  let r:=added z s
  by_cases h0 : r.z=0
  · obtain ⟨t,run,loc,eq⟩:=added_zero pc h0
    refine ⟨t,14,by decide,run,loc,?_⟩
    rw [eq]
    exact canonical _ (low_zero _ h0)
  by_cases h1 : r.z=1
  swap
  · obtain ⟨t,run,loc,eq⟩:=added_above pc const h0 h1
    refine ⟨t,19,by decide,run,loc,?_⟩
    rw [eq]
    exact sub_ok _ (greater _ h0 h1) hi
  by_cases h2 : r.y.toNat < high.toNat
  · obtain ⟨t,run,loc,eq⟩:=added_less pc const h0 h1 h2
    refine ⟨t,17,by decide,run,loc,?_⟩
    rw [eq]
    exact canonical _ (low_one _ h1 h2)
  by_cases h3 : r.x=0
  swap
  · obtain ⟨t,run,loc,eq⟩:=added_low pc const h0 h1 h2 h3
    refine ⟨t,23,by decide,run,loc,?_⟩
    rw [eq]
    exact sub_ok _ (above_x _ h1 (Nat.le_of_not_lt h2) h3) hi
  by_cases h4 : r.y=high
  · obtain ⟨t,run,loc,eq⟩:=added_same pc const h0 h1 h2 h3 h4
    refine ⟨t,19,by decide,run,loc,?_⟩
    rw [eq]
    exact canonical _ (below _ h1 h4 h3)
  · obtain ⟨t,run,loc,eq⟩:=added_higher pc const h0 h1 h2 h3 h4
    refine ⟨t,25,by decide,run,loc,?_⟩
    rw [eq]
    exact sub_ok _ (above_one _ h1 (Nat.le_of_not_lt h2) h4) hi
theorem advanced_valid {z : Site} {s : MachineState} (pc : Here z 5780 s)
    (v : Readable (coeffAddr z s))
    (const : Constants z s) (hi : num (advanced z s) < 2 * Flow.prime) :
    ∃ t n,n ≤ 30∧Silent z (polyRegs z) s t n (n+3)∧Here z 5492 t ∧
      num (acc t)=num (advanced z s) % Flow.prime∧index z t=prev (index z s):=by
  let r:=advanced z s
  by_cases h0 : r.z=0
  · obtain ⟨t,run,loc,eq,idx⟩:=advanced_zero pc v h0
    refine ⟨t,18,by decide,run,loc,?_,idx⟩
    rw [eq]
    exact canonical _ (low_zero _ h0)
  by_cases h1 : r.z=1
  swap
  · obtain ⟨t,run,loc,eq,idx⟩:=advanced_above pc v const h0 h1
    refine ⟨t,25,by decide,run,loc,?_,idx⟩
    rw [eq]
    exact sub_ok _ (greater _ h0 h1) hi
  by_cases h2 : r.y.toNat < high.toNat
  · obtain ⟨t,run,loc,eq,idx⟩:=advanced_less pc v const h0 h1 h2
    refine ⟨t,19,by decide,run,loc,?_,idx⟩
    rw [eq]
    exact canonical _ (low_one _ h1 h2)
  by_cases h3 : r.x=0
  swap
  · obtain ⟨t,run,loc,eq,idx⟩:=advanced_low pc v const h0 h1 h2 h3
    refine ⟨t,28,by decide,run,loc,?_,idx⟩
    rw [eq]
    exact sub_ok _ (above_x _ h1 (Nat.le_of_not_lt h2) h3) hi
  by_cases h4 : r.y=high
  · obtain ⟨t,run,loc,eq,idx⟩:=advanced_same pc v const h0 h1 h2 h3 h4
    refine ⟨t,25,by decide,run,loc,?_,idx⟩
    rw [eq]
    exact canonical _ (below _ h1 h4 h3)
  · obtain ⟨t,run,loc,eq,idx⟩:=advanced_higher pc v const h0 h1 h2 h3 h4
    refine ⟨t,30,by decide,run,loc,?_,idx⟩
    rw [eq]
    exact sub_ok _ (above_one _ h1 (Nat.le_of_not_lt h2) h4) hi
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
variable {z : Site} {s : MachineState} {k : Nat}
theorem reduced (n : Nat) : n % Flow.prime < Flow.prime:=Nat.mod_lt _ (by decide +kernel)
def creditAt (x k : Nat) := if bit x k=0 then 25 else 0
def skipFee (x : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => creditAt x k + skipFee x k
theorem skip_min (x : Nat) (hx : x<127) : 25 ≤ skipFee x 7:=by
 have e : ∀ v : Fin 127, 25 ≤ skipFee v 7:=by decide +kernel
 exact e ⟨x,hx⟩
theorem mix (pc : Here z 5556 s) (const : Constants z s)
   (hx : num (held z s) < Flow.prime) (ha : num (acc s) < Flow.prime)
   (hk : k < 7) (hm : mask z s=maskAt (k+1)) :
   ∃ t n,n + creditAt (mulArg s).toNat k ≤ 50∧Silent z (temps z) s t n n∧Here z 5548 t ∧
     num (held z t)=(2 * num (held z s) +
       bit (mulArg s).toNat k * num (acc s)) % Flow.prime:=by
 have h : num (doubled z s)=2 * num (held z s):=double_ok _ hx
 obtain ⟨u,n,lim,run,go,hu⟩:=doubled_valid pc const (by omega)
 rw [h] at hu
 let v:=st5668 z u
 have jump : v.pc=if (mask z u &&& mulArg u) == 0 then point z 5548
     else point z 5676:=by cases z <;> rfl
 rw [run.mask,hm,run.toMul.toPoly.arg] at jump
 have g:=test_bit (mulArg s) k hk
 have pass:=run.trans (run5668 go)
 have hv : num (held z v)=(2 * num (held z s)) % Flow.prime:=by
   rw [show held z v=held z u by cases z <;> rfl,hu]
 by_cases hit0 : bit (mulArg s).toNat k=0
 · rw [if_pos (g.mpr hit0)] at jump
   exact ⟨v,n+2,by rw [creditAt,if_pos hit0];omega,pass,jump,by rw [hit0,Nat.zero_mul,Nat.add_zero];exact hv⟩
 rw [if_neg (mt g.mp hit0)] at jump
 have hit1 : bit (mulArg s).toNat k=1:=by
   have:=bit_bound (mulArg s).toNat k
   omega
 have va : acc v=acc s:=pass.toMul.acc
 have lv : num (held z v) < Flow.prime:=by rw [hv];exact reduced _
 have la : num (acc v) < Flow.prime:=by rw [va];exact ha
 have adv : num (added z v)=num (held z v) + num (acc v):=plus_ok _ _ lv la
 obtain ⟨t,m,bound,step,loc,sum⟩:=added_valid
   (show Here z 5676 v from jump) (pass.toMul.toPoly.constants const) (by omega)
 refine ⟨t,n+2+m,by rw [creditAt,if_neg (by omega)];omega,pass.trans step,loc,?_⟩
 rw [sum,adv,va,hv,Nat.mod_add_mod,hit1,Nat.one_mul]
theorem mul_tick (pc : Here z 5556 s) (const : Constants z s)
  (hx : num (held z s) < Flow.prime) (ha : num (acc s) < Flow.prime)
  (hk : k < 7) (hm : mask z s=maskAt (k+1)) :
  ∃ t n,n + creditAt (mulArg s).toNat k ≤ 52∧Silent z (mulRegs z) s t n n ∧
   Here z (mulPc k) t∧mask z t=maskAt k ∧
   num (held z t)=(2 * num (held z s) +
    bit (mulArg s).toNat k * num (acc s)) % Flow.prime:=by
 obtain ⟨u,n,lim,run,go,h⟩:=mix pc const hx ha hk hm
 obtain ⟨loc,m,g⟩:=step_pc hk (run.mask.trans hm)
 exact ⟨_,n+2,by omega,run.toMul.trans (run5548 go),loc,m,(congrArg num g).trans h⟩
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
variable {z : Site} {s t : MachineState} {rs : List Reg} {k n c : Nat}
theorem Silent.refl (z : Site) (rs : List Reg) (s : MachineState) : Silent z rs s s 0 0 :=
 ⟨.refl _,fun _ _=>rfl,fun _=>rfl⟩
theorem Silent.cost (h : Silent z rs s t n c) {c' : Nat} (e : c=c') :
    Silent z rs s t n c' := ⟨h.run.of_eq rfl e,h.keep,h.mem⟩
theorem mul_loop (hk : k ≤ 7) (pc : Here z (mulPc k) s) (const : Constants z s)
   (hm : mask z s=maskAt k) (ha : num (acc s) < Flow.prime)
   (hx : num (held z s)=(mulArg s).toNat / 2^k * num (acc s) % Flow.prime) :
   ∃ t n,n + skipFee (mulArg s).toNat k ≤ 52*k∧Silent z (mulRegs z) s t n n∧Here z 5780 t ∧
     num (held z t)=(mulArg s).toNat * num (acc s) % Flow.prime:=by
 induction k generalizing s with
 | zero =>
   rw [Nat.pow_zero,Nat.div_one] at hx
   exact ⟨s,0,by simp [skipFee],Silent.refl _ _ _,pc,hx⟩
 | succ k ih =>
   have lt : num (held z s) < Flow.prime:=by rw [hx];exact reduced _
   obtain ⟨u,n,cap,run,go,hm',hu⟩:=mul_tick pc const lt ha (show k<7 by omega) hm
   rw [hx,expand_bit] at hu
   have h' : num (held z u) = (mulArg u).toNat / 2^k * num (acc u) % Flow.prime := by
     rw [run.acc,run.toPoly.arg,hu]
   obtain ⟨t,m,bound,rest,loc,ans⟩ := ih (by omega) go (run.toPoly.constants const) hm'
     (by rw [run.acc];exact ha) h'
   rw [run.acc,run.toPoly.arg] at ans
   rw [run.toPoly.arg] at bound
   exact ⟨t,n+m,by rw [skipFee];omega,run.trans rest,loc,ans⟩
theorem multiply (pc : Here z 5496 s) (const : Constants z s)
   (small : (mulArg s).toNat < 127) (ha : num (acc s) < Flow.prime) :
   ∃ t n,n ≤ 344∧Silent z (mulRegs z) s t n n∧Here z 5780 t ∧
     num (held z t)=(mulArg s).toNat * num (acc s) % Flow.prime:=by
 let u:=st5496 z s
 have run:=run5496 pc
 have go : Here z (mulPc 7) u:=by cases z <;> rfl
 have hm : mask z u=maskAt 7:=by cases z <;> rfl
 have zero : num (held z u)=0:=by cases z <;> rfl
 have hu : num (held z u)=(mulArg u).toNat / 2^7 * num (acc u) % Flow.prime:=by
   rw [zero,show mulArg u=mulArg s from run.toPoly.arg,Nat.div_eq_of_lt (show (mulArg s).toNat < 2^7 by omega),
      Nat.zero_mul,Nat.zero_mod]
 obtain ⟨t,n,bound,rest,loc,ans⟩ := mul_loop (by decide : 7 ≤ 7) go
     (run.toPoly.constants const) hm (by rw [show acc u=acc s from run.acc];exact ha) hu
 rw [show acc u=acc s from run.acc,show mulArg u=mulArg s from run.toPoly.arg] at ans
 rw [show mulArg u=mulArg s from run.toPoly.arg] at bound
 have lo:=skip_min _ small
 exact ⟨t,5+n,by omega,run.trans rest,loc,ans⟩
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
def limbOf (v i : Nat):=v / Flow.prime ^ i % Flow.prime
structure Context (z : Site) (s : MachineState) (d : Word) (v x : Nat) : Prop where
 const : Constants z s
 addr : s.getReg z.coeffReg=d
 pitch : s.getReg z.pitchReg=24
 arg : (mulArg s).toNat=x
 small : x < 127
 readable : ∀ j < 27,accessValid (slot d j) 8=true
 digits : ∀ j < 9,digit s d j=limbOf v j
variable {z : Site} {s t : MachineState} {d : Word} {i v x n c : Nat}
theorem Context.pass (start : Context z s d v x) (r : Silent z (polyRegs z) s t n c) :
   Context z t d v x :=
 ⟨r.constants start.const,(r.keep _ (by cases z <;> decide)).trans start.addr,
  (r.keep _ (by cases z <;> decide)).trans start.pitch,(congrArg BitVec.toNat r.arg).trans start.arg,
  start.small,start.readable,fun j h=>by rw [digit,r.mem,r.mem,r.mem];exact start.digits j h⟩
theorem addr_eq (ctx : Context z s d v x) (idx : index z s=BitVec.ofNat 64 (i+1)) (j : Nat) :
  coeffAddr z s + BitVec.ofNat 64 (8*j)=slot d (3*i+j):=by
 rw [coeffAddr,ctx.addr,ctx.pitch,idx,prev_eq,slot,BitVec.add_assoc]
 change d + (BitVec.ofNat 64 i * BitVec.ofNat 64 24 + _)=_
 rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,show i*24 + 8*j=8*(3*i+j) by omega]
theorem loaded (ctx : Context z s d v x) (idx : index z s=BitVec.ofNat 64 (i+1)) (hi : i<8) :
   Readable (coeffAddr z s)∧num (loadAt s (coeffAddr z s))=limbOf v i:=by
 have e0 : coeffAddr z s + 0#64=slot d (3*i):=addr_eq ctx idx 0
 have e1 : coeffAddr z s + 8#64=slot d (3*i+1):=addr_eq ctx idx 1
 have e2 : coeffAddr z s + 16#64=slot d (3*i+2):=addr_eq ctx idx 2
 constructor
 · rw [Readable,e0,e1,e2]
   exact ⟨ctx.readable _ (by omega),ctx.readable _ (by omega),ctx.readable _ (by omega)⟩
 · rw [BitVec.add_zero] at e0
   rw [loadAt,e1,e2,e0]
   exact ctx.digits _ (by omega)
def outerPc (i : Nat):=if i=0 then 5888 else 5496
theorem branch (idx : index z s=BitVec.ofNat 64 i) (hi : i < 8) :
   Here z (outerPc i) (st5492 z s)∧index z (st5492 z s)=BitVec.ofNat 64 i ∧
   acc (st5492 z s)=acc s:=by
 have pc : (st5492 z s).pc =
     if index z s == 0 then point z 5888 else point z 5496:=by cases z <;> rfl
 have test : (index z s == 0)=true ↔ i=0:=by
   have ht : ∀ j : Fin 8,(BitVec.ofNat 64 j.val == 0)=true ↔ j.val=0:=by decide +kernel
   rw [idx]
   exact ht ⟨i,hi⟩
 refine ⟨?_,(show index z (st5492 z s) = index z s by cases z <;> rfl).trans idx,
    by cases z <;> rfl⟩
 rw [Here,pc,outerPc]
 by_cases h : i=0
 · rw [if_pos h,if_pos (test.mpr h)]
 · rw [if_neg h,if_neg (mt test.mp h)]
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
def suffix (v x i : Nat):=Flow.poly x (9-i) (v / Flow.prime ^ i)
theorem suffix_lt (v x i : Nat) : suffix v x i < Flow.prime:=by
 unfold suffix
 cases 9-i <;> rw [Flow.poly]
 · decide +kernel
 · exact reduced _
theorem suffix_step (v x i : Nat) (hi : i < 8) :
   (limbOf v i + (x * suffix v x (i+1) % Flow.prime)) % Flow.prime=suffix v x i:=by
 unfold suffix
 rw [Nat.add_mod_mod,show 9-i = (9-(i+1))+1 by omega,
    Flow.poly,limbOf,Nat.div_div_eq_div_mul,← Nat.pow_succ]
variable {z : Site} {s : MachineState} {d : Word} {i v x : Nat}
theorem poly_tick (ctx : Context z s d v x) (pc : Here z 5496 s)
   (idx : index z s=BitVec.ofNat 64 (i+1)) (hi : i < 8)
   (a : num (acc s)=suffix v x (i+1)) :
   ∃ t n,n ≤ 375∧Silent z (polyRegs z) s t n (n+3) ∧
     Here z (outerPc i) t∧index z t=BitVec.ofNat 64 i∧num (acc t)=suffix v x i:=by
 obtain ⟨u,n,bound,r,go,h⟩:=multiply pc ctx.const (ctx.arg.trans_lt ctx.small)
   (a.trans_lt (suffix_lt ..))
 rw [ctx.arg,a] at h
 have cu:=ctx.pass r.toPoly
 obtain ⟨safe,rd⟩:=loaded cu (r.index.trans idx) hi
 have hl : num (loadAt u (coeffAddr z u)) < Flow.prime:=rd.trans_lt (reduced _)
 have hh : num (held z u) < Flow.prime:=h.trans_lt (reduced _)
 have sum : num (advanced z u)=num (loadAt u (coeffAddr z u)) +
     num (held z u):=plus_ok _ _ hl hh
 obtain ⟨w,m,cap,q,f,ans,idx'⟩:=advanced_valid go safe cu.const (by omega)
 rw [sum,h,rd,suffix_step _ _ _ hi] at ans
 rw [r.index,idx,prev_eq] at idx'
 obtain ⟨loc,j,ans'⟩ := branch idx' hi
 exact ⟨_,n+m+1,by omega,((r.toPoly.trans q).trans (run5492 f)).cost (by omega),
     loc,j,(congrArg num ans').trans ans⟩
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.Flow
def splitNode (u : Node) : Triple :=
 ⟨u.extractLsb' 0 64,u.extractLsb' 64 64,u.extractLsb' 128 64⟩
theorem split_eq (u : Node) (r : Triple) (h : num r=u.toNat) : r=splitNode u:=by
 have rx:=r.x.isLt
 have ry:=r.y.isLt
 have rz:=r.z.isLt
 have bound:=u.isLt
 unfold num value at h
 rw [← show Triple.mk r.x r.y r.z=r by rfl,splitNode]
 congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] <;> omega
variable {z : Site} {s : MachineState} {d : Word} {v x lf j : Nat}
theorem start_eq (v lf j : Nat) :
  (Flow.start v lf j).toNat=Flow.poly (22*(lf%4)+j+1) 9 v:=by
 have h:=suffix_lt v (22*(lf%4)+j+1) 0
 rw [suffix,Nat.pow_zero,Nat.div_one,Nat.sub_zero] at h
 rw [Flow.start,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_trans h field_bound.2.1)]
end A156.KG.Poly
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
def pairWords (x : Node) : List Word := [x.extractLsb' 0 64,x.extractLsb' 64 64]
def payloadWords (xs : List Node) : List Word:=xs.flatMap pairWords
def packet (hd : Nat) (xs : List Node) : List Word:=BitVec.ofNat 64 hd :: 0 :: payloadWords xs
def blend : List Word→ Nat
 | []=>0
 | w::ws=>w.toNat + 2^64 * blend ws
theorem blend_bound (ws : List Word) : blend ws < 2^(64*ws.length):=by
 induction ws with
 | nil=>decide
 | cons w ws ih =>
  have hw:=w.isLt
  rw [blend,List.length_cons,Nat.mul_succ,Nat.pow_add]
  omega
theorem blend_get (ws : List Word) (i : Nat) :
  blend ws / 2^(64*i) % 2^64=(ws.getD i 0).toNat:=by
 induction ws generalizing i with
 | nil=>simp [blend]
 | cons w ws ih =>
  cases i with
  | zero =>
   change (w.toNat+2^64*blend ws)/1%2^64=w.toNat
   rw [Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt w.isLt]
  | succ i =>
   rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(64*i)),← Nat.div_div_eq_div_mul,
    blend,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt w.isLt,Nat.zero_add]
   exact ih i
theorem blend_extract (ws : List Word) (n i : Nat) (hn : ws.length ≤ n) :
  (BitVec.ofNat (64*n) (blend ws)).extractLsb' (64*i) 64 = ws.getD i 0 := by
 apply BitVec.eq_of_toNat_eq
 have h:=lt_of_lt_of_le (blend_bound ws)
  (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left _ hn))
 rw [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,
  Nat.shiftRight_eq_div_pow,blend_get]
theorem lower_pair (x : Node) :
  (x.extractLsb' 0 64).toNat + 2^64 * (x.extractLsb' 64 64).toNat = x.toNat%2^128 := by
 simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]
 have h:=two_limbs x.toNat (2^64) (2^64) (dvd_refl _)
 rw [Nat.mod_mod] at h
 exact h
theorem blend_payload (xs : List Node) : blend (payloadWords xs)=payload xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
  change (x.extractLsb' 0 64).toNat + 2^64 *
   ((x.extractLsb' 64 64).toNat + 2^64 * blend (payloadWords xs)) =
   x.toNat%2^128 + 2^128 * payload xs
  rw [ih,Nat.mul_add,← Nat.add_assoc,lower_pair,← Nat.mul_assoc]
  rfl
theorem packet_length (hd : Nat) (xs : List Node) : (packet hd xs).length=2*xs.length+2:=by
 have h : (payloadWords xs).length=2 * xs.length:=by
  unfold payloadWords
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
   rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
    show (pairWords x).length=2 by rfl]
   omega
 rw [packet,List.length_cons,List.length_cons,h]
theorem blend_packet (hd : Nat) (xs : List Node) (hh : hd < 2^64) :
  blend (packet hd xs)=hd + payload xs * 2^128:=by
 rw [packet,blend,blend,blend_payload,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hh,
  show (0:Word).toNat=0 by rfl,Nat.zero_add,← Nat.mul_assoc,Nat.mul_comm (2^64*2^64)]
 rfl
end A156.KG.Chain
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def src : Word:=word 0xfcd3f8
def dst : Word:=word 0xfcd350
def cells (h t : Nat) (xs : List Node) : List Word :=
 word h :: word t :: payloadWords xs
theorem cells_value (h t : Nat) (xs : List Node) (bh : h < 2^64) :
  blend (cells h t xs)=h + t%2^64*2^64 + payload xs*2^128:=by
 rw [cells,blend,blend,blend_payload,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt bh,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,
   Nat.mul_comm (2^64) (t%2^64),Nat.mul_comm (2^64*2^64)]
 rfl
theorem cells_request {s : MachineState} {hd t : Nat} {xs : List Node}
    (bh : hd < 2^64) (few : xs.length ≤ 3)
    (start : s.getReg .x10=src) (len : s.getReg .x11=64)
    (h : ∀ u < 8,s.getMem (src + BitVec.ofNat 64 (8*u)) =
      (cells hd t xs).getD u 0) :
    hashInput s=A156.Flow.one (hd + t%2^64*2^64 + payload xs*2^128):=by
  have b : (cells hd t xs).length ≤ 8:=by
    change (packet hd xs).length ≤ 8
    rw [packet_length]
    omega
  rw [← cells_value hd t xs bh,hashInput,start,len]
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact KeyPrefix.aligned_read s src 8 _ (by decide) (by decide)
    (fun u hu=>(h u hu).trans (blend_extract _ 8 u b).symm)
theorem words_request {s : MachineState} {k l t i j n : Nat} {xs : List Node}
    (short : k ≠ 2) (few : xs.length ≤ 3)
    (start : s.getReg .x10=src) (len : s.getReg .x11=64)
    (h : ∀ u < 8,s.getMem (src + BitVec.ofNat 64 (8*u)) =
      (cells (hdr 0 k l i j n (hi xs)) t xs).getD u 0) :
    hashInput s=circuit k l t i j n xs:=by
  rw [circuit,if_neg short]
  exact cells_request (by unfold hdr; omega) few start len h
end A156.VerifyWalk.Terminal
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
def stack : Site→ Word
 | .key=>16775760
 | .scan=>16570416
def srcBuf (z : Site):=stack z + 920
def dstBuf (z : Site):=stack z + 888
def rowBank (z : Site):=stack z + 360
def bank (z : Site):=stack z + 144
def frame (kind lf j i : Nat) (xs : List Node):=hdr 0 kind 3 lf j i (hi xs)
def request (kind lf j i : Nat) (xs : List Node):=circuit kind 3 0 lf j i xs
def words (kind lf j i : Nat) (xs : List Node):=packet (frame kind lf j i xs) xs
theorem frame_lt (k f j i : Nat) (xs : List Node) : frame k f j i xs < 2^64:=by
 unfold frame hdr
 omega
theorem query_inputs {s : MachineState} {z : Site} {k f j i : Nat} {xs : List Node}
    (short : k ≠ 2) (few : xs.length ≤ 3)
    (src : s.getReg .x10=srcBuf z) (len : s.getReg .x11=64)
    (h : ∀ u < 8,s.getMem (slot (srcBuf z) u)=(words k f j i xs).getD u 0) :
    hashInput s=request k f j i xs:=by
  have b : (words k f j i xs).length ≤ 8:=by rw [words,packet_length];omega
  have d:=blend_packet _ xs (frame_lt k f j i xs)
  have e : request k f j i xs=Flow.one (blend (words k f j i xs)):=by
    rw [words,d,request,circuit,if_neg short,Nat.zero_mod,Nat.zero_mul,Nat.add_zero]
    rfl
  rw [e,hashInput,src,len]
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact KeyPrefix.aligned_read s (srcBuf z) 8 _ (by cases z <;> decide) (by cases z <;> decide)
    (fun u hu=>(h u hu).trans (blend_extract _ 8 u b).symm)
theorem leaf_inputs {s : MachineState} {z : Site} {f : Nat} {xs : List Node}
    (few : xs.length ≤ 7) (src : s.getReg .x10=srcBuf z) (len : s.getReg .x11=128)
    (h : ∀ u < 16,s.getMem (slot (srcBuf z) u)=(words 2 f 0 0 xs).getD u 0) :
    hashInput s=request 2 f 0 0 xs:=by
  have b : (words 2 f 0 0 xs).length ≤ 16:=by rw [words,packet_length];omega
  have d:=blend_packet _ xs (frame_lt 2 f 0 0 xs)
  have e : request 2 f 0 0 xs=⟨1,BitVec.ofNat 1024 (blend (words 2 f 0 0 xs))⟩:=by
    rw [words,d,request,circuit,if_pos rfl,Nat.zero_mod,Nat.zero_mul,Nat.add_zero]
    rfl
  rw [e,hashInput,src,len]
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact KeyPrefix.aligned_read s (srcBuf z) 16 _ (by cases z <;> decide) (by cases z <;> decide)
    (fun u hu=>(h u hu).trans (blend_extract _ 16 u b).symm)
theorem valid {s : MachineState} {z : Site}
    (src : s.getReg .x10=srcBuf z) (dst : s.getReg .x12=dstBuf z)
    (len : s.getReg .x11=64∨s.getReg .x11=128) :
    hashArgumentsValid s=true:=by
  rw [hashArgumentsValid,src,dst]
  rcases len with h|h <;> rw [h] <;> cases z <;> decide +kernel
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
def fld (x k : Nat) : Word:=BitVec.ofNat 64 (x*2^k)
def lowAddr (lf j i : Nat):=lf + j * 2^12 + i * 2^17
def singleHi (x : Word):=(x <<< (63:Nat)) >>> (23:Nat)
def tripleHi (x y z : Word) :=
 (((x &&& 1) ||| ((y <<< (1:Nat)) &&& 2)) ||| ((z <<< (2:Nat)) &&& 4)) <<< (40:Nat)
def simple (w p leaf ix : Word) :=
 (singleHi w ||| ((ix+p) ||| leaf)) ||| 12288
def multi (x y z p leaf ix tag : Word) :=
 (tag + (((p ||| ix) ||| leaf) ||| tripleHi x y z)) + 255
theorem join_at (x y k : Nat) (hy : y < 2^k) :
  fld x k ||| BitVec.ofNat 64 y=BitVec.ofNat 64 (x*2^k+y):=by
 rw [fld,← BitVec.ofNat_or,← Nat.shiftLeft_eq,Nat.shiftLeft_add_eq_or_of_lt hy]
theorem hi_single (x : Node) : singleHi (splitNode x).z=fld (hi [x]) 40:=by
 have h : (splitNode x).z=BitVec.ofNat 64 (x.toNat / 2^128):=by
  apply BitVec.eq_of_toNat_eq
  simp only [splitNode,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
 rw [h,hi,hi]
 rcases last_cases x with e|e <;> rw [e] <;> decide +kernel
theorem hi_triple (x y z : Node) :
  tripleHi (splitNode x).z (splitNode y).z (splitNode z).z=fld (hi [x,y,z]) 40:=by
 have h (a : Node) : (splitNode a).z=BitVec.ofNat 64 (a.toNat / 2^128):=by
  apply BitVec.eq_of_toNat_eq
  simp only [splitNode,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
 rw [h,h,h,hi,hi,hi,hi]
 rcases last_cases x with ex|ex <;> rcases last_cases y with ey|ey <;>
  rcases last_cases z with ez|ez <;> rw [ex,ey,ez] <;> decide +kernel
theorem addr_eq (lf j i : Nat) (hf : lf<412) :
  (fld j 28 + fld i 33) ||| fld lf 16=fld (lowAddr lf j i) 16:=by
 have e : fld j 28 + fld i 33=fld (j+i*32) 28:=by
  rw [fld,fld,fld,← BitVec.ofNat_add,show j*2^28+i*2^33=(j+i*32)*2^28 by omega]
 rw [e,show fld lf 16=BitVec.ofNat 64 (lf*2^16) by rfl,join_at _ _ _ (by omega),fld]
 apply congrArg (BitVec.ofNat 64)
 unfold lowAddr
 omega
theorem stitch_header (lf j i h : Nat) (hf : lf<412) (hj : j<22) (hi : i<42) :
  fld h 40 ||| fld (lowAddr lf j i) 16=fld (lowAddr lf j i + h*2^24) 16:=by
 have r : lowAddr lf j i < 2^24:=by unfold lowAddr;omega
 rw [show fld (lowAddr lf j i) 16=BitVec.ofNat 64 (lowAddr lf j i*2^16) by rfl,join_at _ _ _ (by omega),fld]
 apply congrArg (BitVec.ofNat 64)
 omega
theorem simple_eq (x : Node) (lf j i : Nat) (hf : lf<412) (hj : j<22) (hi : i<42) :
  simple (splitNode x).z (fld i 33) (fld lf 16) (fld j 28) =
   BitVec.ofNat 64 (frame 0 lf j i [x]):=by
 have hh : Flow.hi [x] < 2^24:=by
  simp only [Flow.hi]
  rcases last_cases x with e|e <;> rw [e] <;> decide
 rw [simple,hi_single,addr_eq lf j i hf,stitch_header _ _ _ _ hf hj hi,
  show (12288:Word)=BitVec.ofNat 64 12288 by rfl,join_at _ _ _ (by decide)]
 apply congrArg (BitVec.ofNat 64)
 unfold frame hdr lowAddr
 rw [Nat.mod_eq_of_lt hh]
 omega
theorem multi_eq (x y z : Node) (lf j i : Nat) (hf : lf<412) (hj : j<22) (hi : i<42) :
   multi (splitNode x).z (splitNode y).z (splitNode z).z (fld i 33) (fld lf 16)
     (fld j 28) 12289=BitVec.ofNat 64 (frame 1 lf j i [x,y,z]):=by
 have hh : Flow.hi [x,y,z] < 2^24:=by
   simp only [Flow.hi]
   rcases last_cases x with ex|ex <;> rcases last_cases y with ey|ey <;>
     rcases last_cases z with ez|ez <;> rw [ex,ey,ez] <;> decide
 have e : fld i 33 ||| fld j 28=fld j 28 + fld i 33:=by
   rw [show fld j 28=BitVec.ofNat 64 (j*2^28) by rfl,join_at _ _ _ (by omega),fld,← BitVec.ofNat_add,Nat.add_comm]
 rw [multi,hi_triple,e,addr_eq lf j i hf,BitVec.or_comm,stitch_header _ _ _ _ hf hj hi,
    show (12289:Word)=BitVec.ofNat 64 12289 by rfl,
    show (255:Word)=BitVec.ofNat 64 255 by rfl,fld,← BitVec.ofNat_add,← BitVec.ofNat_add]
 apply congrArg (BitVec.ofNat 64)
 unfold frame hdr lowAddr
 rw [Nat.mod_eq_of_lt hh]
 omega
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
def argReg : Site→ Reg | .key => .x1 | .scan => .x22
def index0Reg : Site→ Reg | .key => .x18 | .scan => .x29
def maxReg : Site→ Reg | .key => .x23 | .scan => .x24
def magicReg : Site→ Reg | .key => .x24 | .scan => .x25
def divReg : Site→ Reg | .key => .x25 | .scan => .x26
def incrReg : Site→ Reg | .key => .x27 | .scan => .x1
def leftReg : Site→ Reg | .key => .x14 | .scan => .x31
def loopReg : Site→ Reg | .key => .x30 | .scan => .x9
def copyReg : Site→ Reg | .key => .x31 | .scan => .x18
def ioRegs (z : Site) : List Reg:=[.x5,.x7,.x8,.x10,.x11,.x12,.x13,z.tmp,copyReg z]
def touched (z : Site) : List Reg:=[leftReg z,loopReg z,indexReg z,maskReg z] ++ ioRegs z
def elem (z : Site) (j : Nat):=rowBank z + BitVec.ofNat 64 (24*j)
def priorCount (j : Nat):=if j<19 then 15 else 19
def Rows (z : Site) (s : MachineState) (xs : List Node) (j : Nat) :=
 xs.length=priorCount j ∧ ∀ u < priorCount j,loadAt s (elem z u)=splitNode (xs.getD u 0)
def clear (z : Site) (lo hi : Nat) (x : Word) :=
 x.toNat < (stack z).toNat + lo∨(stack z).toNat + hi ≤ x.toNat
def Preserves (z : Site) (lo hi : Nat) (s t : MachineState) :=
 ∀ x,clear z lo hi x→ t.getMem x=s.getMem x
structure Segment (z : Site) (rs : List Reg) (lo hi : Nat) (s t : MachineState) (n c : Nat) : Prop where
 run : Steps z.image s n c t
 keep : RegsPreserved rs s t
 mem : Preserves z lo hi s t
abbrev Prepare (z : Site):=Segment z (ioRegs z) 888 1048
abbrev Still (z : Site):=Segment z (touched z) 888 1048
structure Layout (z : Site) (s : MachineState) (lf j : Nat) (xs : List Node) : Prop where
 ptr : s.getReg .x2=stack z
 rows : s.getReg z.baseReg=rowBank z
 pitch : s.getReg z.pitchReg=24
 jf : j < 22
 lfBound : lf < 412
 arg : s.getReg (argReg z)=BitVec.ofNat 64 j
 ord : j < 15→ s.getReg (index0Reg z)=fld j 28
 leaf : s.getReg .x6=fld lf 16
 limit : s.getReg (maxReg z)=14
 recip : s.getReg (magicReg z)=magic
 divisor : s.getReg (divReg z)=150
 delta : s.getReg (incrReg z)=8589934592
 kind : s.getReg .x28=12289
 absorbed : 15 ≤ j→ Rows z s xs j
def select (i : Nat) : Word:=2 - BitVec.ofNat 64 (2*i)
def pick (j i : Nat):=
 if j<19 then 2*((41-i)%8)
 else if 41-i<2 then 15+2*(41-i) else 2*((41-i-2)%8)
def nextRow (xs : List Node) (k : Nat) := if k=14 then (0 : Node) else xs.getD (k+1) 0
def pcAt (i : Nat):=if i=42 then 5376 else 6052
def choose (lf j : Nat) (xs : List Node) (i : Nat) (x : Node) :=
 if j<15 then request 0 lf j i [x]
 else request 1 lf j i [x,xs.getD (pick j i) 0,nextRow xs (pick j i)]
structure At (z : Site) (s : MachineState) (i j : Nat) : Prop where
 phase : index z s=fld i 33
 mask : Poly.mask z s=fld j 28
 left : s.getReg (leftReg z)=BitVec.ofNat 64 (42-i)
 sel : s.getReg (loopReg z)=select i
structure Live (z : Site) (s : MachineState) (lf j : Nat) (xs : List Node) (i : Nat) (a : Node) :
  Prop extends Layout z s lf j xs,At z s i j where
 pc : Here z (pcAt i) s
 current : acc s=splitNode a
variable {z : Site} {lo hi i lf j n m c d : Nat} {s t u : MachineState}
    {rs : List Reg} {xs : List Node}
theorem Preserves.trans (a : Preserves z lo hi s t) (b : Preserves z lo hi t u) :
  Preserves z lo hi s u:=fun x hx=>(b x hx).trans (a x hx)
theorem Segment.trans (a : Segment z rs lo hi s t n c) (b : Segment z rs lo hi t u m d) :
  Segment z rs lo hi s u (n+m) (c+d) :=
 ⟨a.run.trans b.run,fun r h=>(b.keep r h).trans (a.keep r h),a.mem.trans b.mem⟩
theorem Segment.widen (a : Prepare z s t n c) : Still z s t n c :=
 ⟨a.run,a.keep.mono (fun _ h=>List.mem_append_right _ h),a.mem⟩
theorem quiet (a : Silent z rs s t n c) : Segment z rs lo hi s t n c :=
 ⟨a.run,a.keep,fun x _=>a.mem x⟩
theorem elem_clear (z : Site) (k : Nat) (hk : k < 19) :
  clear z 888 1048 (elem z k)∧clear z 888 1048 (elem z k + 8#64) ∧
   clear z 888 1048 (elem z k + 16#64):=by
 have h : ∀ v : Fin 19,clear z 888 1048 (elem z v)∧clear z 888 1048 (elem z v + 8#64) ∧
   clear z 888 1048 (elem z v + 16#64):=by
  unfold clear
  cases z <;> decide +kernel
 exact h ⟨k,hk⟩
theorem Rows.keep (a : Rows z s xs j) (mem : Preserves z 888 1048 s t) : Rows z t xs j:=by
 refine ⟨a.1,fun k hk => ?_⟩
 obtain ⟨c0,c1,c2⟩:=elem_clear z k (by unfold priorCount at hk;split at hk <;> omega)
 rw [loadAt,mem _ c0,mem _ c1,mem _ c2]
 exact a.2 k hk
theorem Layout.keep (a : Layout z s lf j xs)
   (r : RegsPreserved (touched z) s t) (mem : Preserves z 888 1048 s t) :
   Layout z t lf j xs :=
 ⟨(r _ (by cases z <;> decide)).trans a.ptr,(r _ (by cases z <;> decide)).trans a.rows,
   (r _ (by cases z <;> decide)).trans a.pitch,a.jf,a.lfBound,
   (r _ (by cases z <;> decide)).trans a.arg,
   fun h=>(r _ (by cases z <;> decide)).trans (a.ord h),
   (r _ (by cases z <;> decide)).trans a.leaf,(r _ (by cases z <;> decide)).trans a.limit,
   (r _ (by cases z <;> decide)).trans a.recip,(r _ (by cases z <;> decide)).trans a.divisor,
   (r _ (by cases z <;> decide)).trans a.delta,(r _ (by cases z <;> decide)).trans a.kind,
   fun h=>(a.absorbed h).keep mem⟩
theorem At.keep (a : At z s i j) (r : RegsPreserved (ioRegs z) s t) : At z t i j :=
 ⟨(r _ (by cases z <;> decide)).trans a.phase,(r _ (by cases z <;> decide)).trans a.mask,
   (r _ (by cases z <;> decide)).trans a.left,(r _ (by cases z <;> decide)).trans a.sel⟩
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
def fixedInit (z : Site) : SymState :=
 {SymState.init with regs:=SymState.init.regs.set .x2 (.c (stack z))}
def fixedEval (z : Site) (p n : Nat) :=
 symRunAux {} (z.chunk (adj z p) n) (point z p) n (fixedInit z)
def inside (z : Site) (lo hi : Nat) (k : Addr) : Bool :=
 match k.base with
 | none=>decide ((stack z).toNat + lo ≤ k.off.toNat∧k.off.toNat < (stack z).toNat + hi)
 | some _=>false
structure Verified (z : Site) (p n : Nat) (r : Result) (rs : List Reg) (lo hi : Nat) : Prop where
 isBlock : fixedEval z p n=some r
 low : 4096 ≤ adj z p
 high : adj z p + 4*n ≤ 10000
 align : adj z p % 4=0
 regs : regFilePreserved (.x2::rs) r.st.regs=true
 sp : r.st.regs.get .x2 = .c (stack z)
 mem : r.st.mem.all (fun kv=>inside z lo hi kv.1)=true
variable {z : Site} {p n lo hi : Nat} {r : Result} {rs : List Reg} {s : MachineState}
theorem Verified.run (b : Verified z p n r rs lo hi) (pc : Here z p s)
   (ptr : s.getReg .x2=stack z) (sat : r.obligs s) :
   Segment z rs lo hi s (r.toState s) r.steps r.cycles ∧
   (r.stop = .ecall→ fetch z.image (r.toState s)=some (.base .ECALL)):=by
 have t:=symRunAux_sound {} z.image s _ _ _ _ _ b.isBlock
   (z.loc _ _ b.low b.high b.align) ((Oblig.all_iff s _).mp sat)
 have eq : (fixedInit z).toState s (point z p)=s:=by
   unfold fixedInit
   rw [← show s.pc=point z p from pc,← SymState.toState_setReg,SymState.init_toState]
   exact KeyPrefix.set_same _ _ _ (by decide) ptr
 rw [eq] at t
 refine ⟨⟨t.1,?_,?_⟩,t.2.2⟩
 · intro x hx
   by_cases e : x = .x2
   · subst x
     rw [Result.toState_getReg,b.sp,ptr]
     rfl
   · exact SymState.regsPreserved b.regs s _ x (by simp [hx,e])
 · intro x hx
   apply Result.toState_getMem_frame
   intro kv hkv e
   have h:=List.all_eq_true.mp b.mem kv hkv
   subst x
   unfold inside at h
   cases et : kv.1.base with
   | none =>
     simp only [et,decide_eq_true_eq] at h
     unfold clear Addr.eval at hx
     simp only [et] at hx
     omega
   | some a=>simp [et] at h
theorem Segment.adjust {t : MachineState} {a b c d : Nat}
    (r : Segment z rs lo hi s t a b) (m : a=c) (k : b=d) :
    Segment z rs lo hi s t c d:=⟨r.run.of_eq m k,r.keep,r.mem⟩
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
shrincs_block key5984:=fixedEval .key 5984 17
shrincs_block scn5984:=fixedEval .scan 5984 17
def res5984 : Site→ Result
 | .key=>key5984.res
 | .scan=>scn5984.res
def st5984 (z : Site) (s : MachineState):=(res5984 z).toState s
theorem block5984 (z : Site) :
   Verified z 5984 17 (res5984 z) (touched z) 888 1048:=by
 cases z
 · exact ⟨key5984,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn5984,by decide,by decide,by decide,rfl,rfl,rfl⟩
theorem run5984 {z : Site} {s : MachineState} (pc : Here z 5984 s) (ptr : s.getReg .x2=stack z) :
    Segment z (touched z) 888 1048 s (st5984 z s) 17 23:=by
  have q:=(block5984 z).run pc ptr (by cases z <;> trivial)
  have e : (res5984 z).steps=17∧(res5984 z).cycles=23:=by
    cases z <;> exact ⟨rfl,rfl⟩
  exact q.1.adjust e.1 e.2
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
attribute [local irreducible] keygenImage scanImage
def modword (x mul div : Word) :=
 x - (rv64_mulhu (x >>> (1:Nat)) mul >>> (5:Nat)) * div
def projected (x y z m d : Word) : Triple :=
 let r:=modword z m d
 ⟨x,((y <<< (7:Nat)) >>> (7:Nat)) ||| (r <<< (57:Nat)),r >>> (7:Nat)⟩
structure Reply (z : Site) (s : MachineState) (a : Answer) : Prop where
 x : s.getMem (dstBuf z) = a.extractLsb' 0 64
 y : s.getMem (dstBuf z + 8#64) = a.extractLsb' 64 64
 z0 : s.getMem (dstBuf z + 16#64) = a.extractLsb' 128 64
variable {z : Site} {s : MachineState} {lf j i : Nat} {xs : List Node} {a : Answer}
theorem project_reply (ly : Layout z s lf j xs) (ans : Reply z s a) :
  acc (st5984 z s)=splitNode (project 121 a):=by
 have e : acc (st5984 z s)=projected (s.getMem (dstBuf z)) (s.getMem (dstBuf z + 8#64))
   (s.getMem (dstBuf z + 16#64)) (s.getReg (magicReg z)) (s.getReg (divReg z)):=by
  cases z <;> rfl
 rw [e,ly.recip,ly.divisor,ans.x,ans.y,ans.z0]
 let u := a.extractLsb' 0 64
 let v := a.extractLsb' 64 64
 let w := a.extractLsb' 128 64
 change Triple.mk u (hi121 v w) (rem156 w >>> (7:Nat))=_
 obtain ⟨b,c,d⟩:=project121 a
 dsimp only [u,v,w]
 rw [b,c,d]
 rfl
theorem increment (i : Nat) (hi : i<42) :
  fld i 33 + 8589934592=fld (i+1) 33 ∧
  prev (BitVec.ofNat 64 (42-i))=BitVec.ofNat 64 (42-(i+1)) ∧
  select i + 0xfffffffffffffffe#64=select (i+1) ∧
  ((BitVec.ofNat 64 (42-(i+1)) == 0)=true ↔ i+1=42):=by
 have h : ∀ n : Fin 42,
   fld n.val 33 + 8589934592=fld (n.val+1) 33 ∧
   prev (BitVec.ofNat 64 (42-n.val))=BitVec.ofNat 64 (42-(n.val+1)) ∧
   select n.val + 0xfffffffffffffffe#64=select (n.val+1) ∧
   ((BitVec.ofNat 64 (42-(n.val+1)) == 0)=true ↔ n.val+1=42):=by decide +kernel
 exact h ⟨i,hi⟩
theorem advance (pc : Here z 5984 s) (ly : Layout z s lf j xs)
   (pos : At z s i j) (hi : i<42) (ans : Reply z s a) :
   Still z s (st5984 z s) 17 23∧Live z (st5984 z s) lf j xs (i+1) (project 121 a):=by
 let t:=st5984 z s
 have r:=run5984 pc ly.ptr
 obtain ⟨inc,pr,sl,zero⟩:=increment i hi
 have u : index z t=index z s + s.getReg (incrReg z):=by cases z <;> rfl
 have v : t.getReg (leftReg z)=prev (s.getReg (leftReg z)):=by cases z <;> rfl
 have w : t.getReg (loopReg z)=s.getReg (loopReg z) + 0xfffffffffffffffe#64:=by
   cases z <;> rfl
 have f : mask z t=mask z s:=by cases z <;> rfl
 have e : t.pc=if t.getReg (leftReg z) == 0 then point z 5376 else point z 6052:=by
   cases z <;> simp only [t,st5984,res5984,Result.toState_pc,Result.toState_getReg] <;> rfl
 rw [pos.phase,ly.delta,inc] at u
 rw [pos.left,pr] at v
 rw [pos.sel,sl] at w
 rw [v] at e
 refine ⟨r,ly.keep r.keep r.mem,⟨u,f.trans pos.mask,v,w⟩,?_,project_reply ly ans⟩
 change t.pc=point z (pcAt (i+1))
 rw [e,pcAt]
 by_cases h : i+1=42
 · rw [if_pos h,if_pos (zero.mpr h)]
 · rw [if_neg h,if_neg (mt zero.mp h)]
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
shrincs_block key5904:=fixedEval .key 5904 20
shrincs_block scn5904:=fixedEval .scan 5904 20
def res5904 : Site→ Result
 | .key=>key5904.res
 | .scan=>scn5904.res
def st5904 (z : Site) (s : MachineState):=(res5904 z).toState s
theorem block5904 (z : Site) :
   Verified z 5904 20 (res5904 z) (ioRegs z) 888 1048:=by
 cases z
 · exact ⟨key5904,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn5904,by decide,by decide,by decide,rfl,rfl,rfl⟩
theorem run5904 {z : Site} {s : MachineState} (pc : Here z 5904 s) (ptr : s.getReg .x2=stack z) :
    Segment z (ioRegs z) 888 1048 s (st5904 z s) 19 19 ∧
    fetch z.image (st5904 z s)=some (.base .ECALL):=by
  have q:=(block5904 z).run pc ptr (by cases z <;> trivial)
  have e : (res5904 z).steps=19∧(res5904 z).cycles=19:=by
    cases z <;> exact ⟨rfl,rfl⟩
  exact ⟨q.1.adjust e.1 e.2,q.2 (by cases z <;> rfl)⟩
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
shrincs_block key6128:=fixedEval .key 6128 26
shrincs_block scn6128:=fixedEval .scan 6128 26
def res6128 : Site→ Result
 | .key=>key6128.res
 | .scan=>scn6128.res
def st6128 (z : Site) (s : MachineState):=(res6128 z).toState s
theorem block6128 (z : Site) :
   Verified z 6128 26 (res6128 z) (ioRegs z) 888 1048:=by
 cases z
 · exact ⟨key6128,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn6128,by decide,by decide,by decide,rfl,rfl,rfl⟩
theorem run6128 {z : Site} {s : MachineState} (pc : Here z 6128 s) (ptr : s.getReg .x2=stack z) :
    Segment z (ioRegs z) 888 1048 s (st6128 z s) 25 25 ∧
    fetch z.image (st6128 z s)=some (.base .ECALL):=by
  have q:=(block6128 z).run pc ptr (by cases z <;> trivial)
  have e : (res6128 z).steps=25∧(res6128 z).cycles=25:=by
    cases z <;> exact ⟨rfl,rfl⟩
  exact ⟨q.1.adjust e.1 e.2,q.2 (by cases z <;> rfl)⟩
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
attribute [local irreducible] keygenImage scanImage
structure Posted (z : Site) (s : MachineState) (q : Query) (p : Nat) : Prop where
 pc : Here z p s
 instr : fetch z.image s=some (.base .ECALL)
 call : s.getReg .x5=0
 admit : hashArgumentsValid s=true
 arg : hashInput s=q
 dst : s.getReg .x12=dstBuf z
def second (z : Site) (s : MachineState) : Triple :=
 ⟨s.getReg .x13,s.getReg z.tmp,s.getReg .x8⟩
def third (z : Site) (s : MachineState) : Triple :=
 ⟨s.getReg (copyReg z),s.getReg .x5,s.getReg .x7⟩
variable {z : Site} {s : MachineState} {lf j i : Nat} {xs : List Node} {x y b : Node}
theorem post_one (pc : Here z 5904 s) (ly : Layout z s lf j xs)
   (atS : At z s i j) (cur : acc s=splitNode x) (ij : j<15) (hi : i<42) :
   Prepare z s (st5904 z s) 19 19 ∧
   Posted z (st5904 z s) (request 0 lf j i [x]) 5980:=by
 let t:=st5904 z s
 obtain ⟨r,fe⟩:=run5904 pc ly.ptr
 have len : t.getReg .x11=64:=by cases z <;> rfl
 have src : t.getReg .x10=srcBuf z:=by cases z <;> rfl
 have dst : t.getReg .x12=dstBuf z:=by cases z <;> rfl
 refine ⟨r,by cases z <;> rfl,fe,by cases z <;> rfl,
   valid src dst (.inl len),query_inputs (by decide) (by simp) src len ?_,dst⟩
 intro u hu
 interval_cases u
 · have h : t.getMem (slot (srcBuf z) 0) =
       simple (acc s).z (index z s) (s.getReg .x6) (s.getReg (index0Reg z)):=by
     cases z <;> rfl
   rw [h,cur,atS.phase,ly.leaf,ly.ord ij,simple_eq _ _ _ _ ly.lfBound ly.jf hi]
   rfl
 · cases z <;> rfl
 · exact (show t.getMem (slot (srcBuf z) 2) = (acc s).x by cases z <;> rfl).trans
     (congrArg Triple.x cur)
 · exact (show t.getMem (slot (srcBuf z) 3) = (acc s).y by cases z <;> rfl).trans
     (congrArg Triple.y cur)
 all_goals cases z <;> rfl
theorem post_three (pc : Here z 6128 s) (ly : Layout z s lf j xs)
   (atS : At z s i j) (cur : acc s=splitNode x) (snd : second z s=splitNode y)
   (last : third z s=splitNode b) (hi : i<42) :
   Prepare z s (st6128 z s) 25 25 ∧
   Posted z (st6128 z s) (request 1 lf j i [x,y,b]) 6228:=by
 let t:=st6128 z s
 obtain ⟨r,fe⟩:=run6128 pc ly.ptr
 have len : t.getReg .x11=64:=by cases z <;> rfl
 have src : t.getReg .x10=srcBuf z:=by cases z <;> rfl
 have dst : t.getReg .x12=dstBuf z:=by cases z <;> rfl
 refine ⟨r,by cases z <;> rfl,fe,by cases z <;> rfl,
   valid src dst (.inl len),query_inputs (by decide) (by simp) src len ?_,dst⟩
 intro u hu
 interval_cases u
 · have h : t.getMem (slot (srcBuf z) 0) =
       multi (acc s).z (second z s).z (third z s).z (index z s) (s.getReg .x6)
         (mask z s) (s.getReg .x28):=by
     cases z <;> rfl
   rw [h,cur,snd,last,atS.phase,ly.leaf,atS.mask,ly.kind,
     multi_eq _ _ _ _ _ _ ly.lfBound ly.jf hi]
   rfl
 · cases z <;> rfl
 · exact (show t.getMem (slot (srcBuf z) 2) = (acc s).x by cases z <;> rfl).trans
     (congrArg Triple.x cur)
 · exact (show t.getMem (slot (srcBuf z) 3) = (acc s).y by cases z <;> rfl).trans
     (congrArg Triple.y cur)
 · exact (show t.getMem (slot (srcBuf z) 4) = (second z s).x by cases z <;> rfl).trans
     (congrArg Triple.x snd)
 · exact (show t.getMem (slot (srcBuf z) 5) = (second z s).y by cases z <;> rfl).trans
     (congrArg Triple.y snd)
 · exact (show t.getMem (slot (srcBuf z) 6) = (third z s).x by cases z <;> rfl).trans
     (congrArg Triple.x last)
 · exact (show t.getMem (slot (srcBuf z) 7) = (third z s).y by cases z <;> rfl).trans
     (congrArg Triple.y last)
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
shrincs_block key6088:=evaluate .key 6088 5
shrincs_block scn6088:=evaluate .scan 6088 5
def res6088 : Site→ Result
 | .key=>key6088.res
 | .scan=>scn6088.res
def st6088 (z : Site) (s : MachineState):=(res6088 z).toState s
theorem run6088 {z : Site} {s : MachineState} (pc : Here z 6088 s)
    (sat : (res6088 z).obligs s) :
    Silent z (ioRegs z) s (st6088 z s) 5 8:=by
  cases z
  · exact silent_at key6088 (by decide) (by decide) (by decide) pc sat rfl rfl rfl rfl
  · exact silent_at scn6088 (by decide) (by decide) (by decide) pc sat rfl rfl rfl rfl
shrincs_block key6108:=evaluate .key 6108 5
shrincs_block scn6108:=evaluate .scan 6108 5
def res6108 : Site→ Result
 | .key=>key6108.res
 | .scan=>scn6108.res
def st6108 (z : Site) (s : MachineState):=(res6108 z).toState s
theorem run6108 {z : Site} {s : MachineState} (pc : Here z 6108 s)
    (sat : (res6108 z).obligs s) :
    Silent z (ioRegs z) s (st6108 z s) 5 8:=by
  cases z
  · exact silent_at key6108 (by decide) (by decide) (by decide) pc sat rfl rfl rfl rfl
  · exact silent_at scn6108 (by decide) (by decide) (by decide) pc sat rfl rfl rfl rfl
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
shrincs_block key5888:=evaluate .key 5888 4
shrincs_block scn5888:=evaluate .scan 5888 4
def res5888 : Site→ Result
 | .key=>key5888.res
 | .scan=>scn5888.res
def st5888 (z : Site) (s : MachineState):=(res5888 z).toState s
theorem run5888 {z : Site} {s : MachineState} (pc : Here z 5888 s) :
    Silent z (touched z) s (st5888 z s) 4 4:=by
  cases z
  · exact silent_at key5888 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5888 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key6052:=evaluate .key 6052 1
shrincs_block scn6052:=evaluate .scan 6052 1
def res6052 : Site→ Result
 | .key=>key6052.res
 | .scan=>scn6052.res
def st6052 (z : Site) (s : MachineState):=(res6052 z).toState s
theorem run6052 {z : Site} {s : MachineState} (pc : Here z 6052 s) :
    Silent z (ioRegs z) s (st6052 z s) 1 1:=by
  cases z
  · exact silent_at key6052 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn6052 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block keyLaunch:=evaluate .key 6056 1
shrincs_block scnLaunch:=evaluate .scan 6056 1
def resLaunch : Site→ Result
 | .key=>keyLaunch.res
 | .scan=>scnLaunch.res
def stLaunch (z : Site) (s : MachineState):=(resLaunch z).toState s
theorem runLaunch {z : Site} {s : MachineState} (pc : Here z 6056 s) :
    Silent z (ioRegs z) s (stLaunch z s) 1 1:=by
  cases z
  · exact silent_at keyLaunch (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scnLaunch (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block keySelect:=evaluate .key 4984 11
shrincs_block scnSelect:=evaluate .scan 4984 11
def resSelect : Site→ Result
 | .key=>keySelect.res
 | .scan=>scnSelect.res
def stSelect (z : Site) (s : MachineState):=(resSelect z).toState s
theorem runSelect {z : Site} {s : MachineState} (pc : Here z 4984 s) :
    Silent z (ioRegs z) s (stSelect z s) 11 11:=by
  cases z
  · exact silent_at keySelect (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scnSelect (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block keyFinish:=evaluate .key 6060 3
shrincs_block scnFinish:=evaluate .scan 6060 3
def resFinish : Site→ Result
 | .key=>keyFinish.res
 | .scan=>scnFinish.res
def stFinish (z : Site) (s : MachineState):=(resFinish z).toState s
theorem runFinish {z : Site} {s : MachineState} (pc : Here z 6060 s) :
    Silent z (ioRegs z) s (stFinish z s) 3 3:=by
  cases z
  · exact silent_at keyFinish (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scnFinish (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
def st6056 (z : Site) (s : MachineState):=stFinish z (stSelect z (stLaunch z s))
theorem run6056 {z : Site} {s : MachineState} (pc : Here z 6056 s) :
    Silent z (ioRegs z) s (st6056 z s) 15 15:=by
  have a : Here z 4984 (stLaunch z s):=by cases z <;> rfl
  have b : Here z 6060 (stSelect z (stLaunch z s)):=by cases z <;> rfl
  exact ((runLaunch pc).trans (runSelect a)).trans (runFinish b)
shrincs_block key6072:=evaluate .key 6072 4
shrincs_block scn6072:=evaluate .scan 6072 4
def res6072 : Site→ Result
 | .key=>key6072.res
 | .scan=>scn6072.res
def st6072 (z : Site) (s : MachineState):=(res6072 z).toState s
theorem run6072 {z : Site} {s : MachineState} (pc : Here z 6072 s) :
    Silent z (ioRegs z) s (st6072 z s) 4 4:=by
  cases z
  · exact silent_at key6072 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn6072 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key6232:=evaluate .key 6232 1
shrincs_block scn6232:=evaluate .scan 6232 1
def res6232 : Site→ Result
 | .key=>key6232.res
 | .scan=>scn6232.res
def st6232 (z : Site) (s : MachineState):=(res6232 z).toState s
theorem run6232 {z : Site} {s : MachineState} (pc : Here z 6232 s) :
    Silent z (ioRegs z) s (st6232 z s) 1 1:=by
  cases z
  · exact silent_at key6232 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn6232 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
def rowAddr (z : Site) (s : MachineState) (r : Reg) :=
 s.getReg z.baseReg + s.getReg r * s.getReg z.pitchReg
def thirdPC (j i : Nat):=if pick j i=14 then 6072 else 6088
def thirdN (j i : Nat):=if pick j i=14 then 4 else 5
def thirdC (j i : Nat):=if pick j i=14 then 4 else 8
variable {z : Site} {s : MachineState} {lf j i k : Nat} {xs : List Node}
theorem elem_ok (z : Site) (k : Nat) (hk : k < 19) : Readable (elem z k):=by
 have h : ∀ a : Fin 19,Readable (elem z a.val):=by unfold Readable;cases z <;> decide +kernel
 exact h ⟨k,hk⟩
theorem row_value (ly : Layout z s lf j xs) (hj : 15≤j) {r : Reg}
    (g : s.getReg r=BitVec.ofNat 64 k) (hk : k < priorCount j) :
    Readable (rowAddr z s r)∧loadAt s (rowAddr z s r)=splitNode (xs.getD k 0):=by
  have e : rowAddr z s r=elem z k:=by
    rw [rowAddr,ly.rows,g,ly.pitch,elem,show (24:Word)=BitVec.ofNat 64 24 by rfl,
      ← BitVec.ofNat_mul,Nat.mul_comm k 24]
  rw [e]
  exact ⟨elem_ok z k (by unfold priorCount at hk;split at hk <;> omega),(ly.absorbed hj).2 k hk⟩
theorem pick_bounds (j i : Nat) :
    pick j i < priorCount j ∧ (pick j i ≠ 14 → pick j i + 1 < priorCount j):=by
 unfold pick priorCount
 split
 · omega
 · split <;> omega
def selector (a l w : Word) : Word :=
 let b:=(if a.ult 19 then (1:Word) else 0)+0xffffffffffffffff#64
 let p:=(w+(b &&& 0xfffffffffffffffc#64)) &&& 14
 let q:=(if l.ult 3 then (1:Word) else 0) &&& b
 p + (q <<< (1:Nat)) + q
theorem pick_next (j i : Nat) (hj : j<22) (hi : i<42) :
  selector (BitVec.ofNat 64 j) (BitVec.ofNat 64 (42-i)) (select i)=BitVec.ofNat 64 (pick j i) ∧
  ((BitVec.ofNat 64 (pick j i+1) != 15)=true ↔ pick j i ≠ 14):=by
 have cmp : ∀ a : Fin 22, (BitVec.ofNat 64 a.val).ult 19=true ↔ a.val<19:=by decide +kernel
 have old : ∀ n : Fin 42,
   selector 15 (BitVec.ofNat 64 (42-n.val)) (select n)=BitVec.ofNat 64 (pick 15 n) ∧
   ((BitVec.ofNat 64 (pick 15 n+1) != 15)=true ↔ pick 15 n ≠ 14):=by decide +kernel
 have new : ∀ n : Fin 42,
   selector 19 (BitVec.ofNat 64 (42-n.val)) (select n)=BitVec.ofNat 64 (pick 19 n) ∧
   ((BitVec.ofNat 64 (pick 19 n+1) != 15)=true ↔ pick 19 n ≠ 14):=by decide +kernel
 have c : (BitVec.ofNat 64 j).ult 19=true ↔ j<19:=cmp ⟨j,hj⟩
 by_cases h : j<19
 · rw [show pick j i=pick 15 i by rw [pick,pick,if_pos h,if_pos (by decide : 15<19)]]
   have e:=old ⟨i,hi⟩
   simp only [selector,if_pos (c.mpr h),if_pos (by decide : (15:Word).ult 19=true)] at e ⊢
   exact e
 · rw [show pick j i=pick 19 i by rw [pick,pick,if_neg h,if_neg (by decide : ¬19<19)]]
   have e:=new ⟨i,hi⟩
   simp only [selector,if_neg (mt c.mp h),if_neg (by decide : ¬ (19:Word).ult 19=true)] at e ⊢
   exact e
theorem select_reg (z : Site) (s : MachineState) :
    (stSelect z s).getReg z.tmp=selector (s.getReg (argReg z)) (s.getReg (leftReg z)) (s.getReg (loopReg z)):=by
 cases z <;> rfl
theorem finish_reg (z : Site) (s : MachineState) :
    (stFinish z s).getReg z.tmp=s.getReg z.tmp ∧
    (stFinish z s).getReg .x5=s.getReg z.tmp + 1 ∧
    (stFinish z s).pc=(if (s.getReg z.tmp + 1) != 15 then point z 6088 else point z 6072):=by
 cases z <;> exact ⟨rfl,rfl,rfl⟩
theorem keep_acc (z : Site) (s : MachineState) : acc (st6056 z s)=acc s:=by
 cases z <;> rfl
theorem split_pick (_pc : Here z 6056 s) (ly : Layout z s lf j xs) (run : At z s i j) (hi : i < 42) :
   let t:=st6056 z s
   Here z (thirdPC j i) t∧t.getReg z.tmp=BitVec.ofNat 64 (pick j i) ∧
   t.getReg .x5=BitVec.ofNat 64 (pick j i+1)∧acc t=acc s:=by
 let t:=st6056 z s
 obtain ⟨a,b,c⟩:=finish_reg z (stSelect z (stLaunch z s))
 have eq : (stSelect z (stLaunch z s)).getReg z.tmp =
    selector (s.getReg (argReg z)) (s.getReg (leftReg z)) (s.getReg (loopReg z)):=by
   rw [select_reg]
   cases z <;> rfl
 have sel:=pick_next j i ly.jf hi
 rw [ly.arg,run.left,run.sel,sel.1] at eq
 rw [eq] at a b c
 have ad : BitVec.ofNat 64 (pick j i) + 1=BitVec.ofNat 64 (pick j i+1):=by
   rw [BitVec.ofNat_add];rfl
 rw [ad] at b c
 refine ⟨?_,a,b,keep_acc z s⟩
 change (stFinish z (stSelect z (stLaunch z s))).pc=point z (thirdPC j i)
 rw [c,thirdPC]
 by_cases h : pick j i=14
 · rw [if_pos h,if_neg (fun g=>sel.2.mp g h)]
 · rw [if_neg h,if_pos (sel.2.mpr h)]
theorem read_high (pc : Here z (thirdPC j i) s) (ly : Layout z s lf j xs)
   (hj : 15 ≤ j) (idx : s.getReg .x5=BitVec.ofNat 64 (pick j i+1)) :
   ∃ t,Prepare z s t (thirdN j i) (thirdC j i)∧Here z 6108 t ∧
     third z t=splitNode (nextRow xs (pick j i))∧acc t=acc s ∧
     t.getReg z.tmp=s.getReg z.tmp:=by
 unfold thirdPC at pc
 unfold thirdN thirdC
 by_cases h : pick j i=14
 · simp only [if_pos h] at pc ⊢
   rw [nextRow,if_pos h]
   exact ⟨st6072 z s,quiet (run6072 pc),by cases z <;> rfl,by cases z <;> rfl,
     by cases z <;> rfl,by cases z <;> rfl⟩
 simp only [if_neg h] at pc ⊢
 rw [nextRow,if_neg h]
 obtain ⟨ok,got⟩:=row_value ly hj idx ((pick_bounds j i).2 h)
 have sat : (res6088 z).obligs s:=by cases z <;> exact ok
 exact ⟨st6088 z s,quiet (run6088 pc sat),by cases z <;> rfl,
   (show third z (st6088 z s)=loadAt s (rowAddr z s .x5) by cases z <;> rfl).trans got,
   by cases z <;> rfl,by cases z <;> rfl⟩
theorem read_low (pc : Here z 6108 s) (ly : Layout z s lf j xs)
   (hj : 15 ≤ j) (idx : s.getReg z.tmp=BitVec.ofNat 64 (pick j i)) :
   let t:=st6108 z s
   Prepare z s t 5 8∧Here z 6128 t∧second z t=splitNode (xs.getD (pick j i) 0) ∧
     acc t=acc s∧third z t=third z s:=by
 obtain ⟨ok,got⟩:=row_value ly hj idx (pick_bounds j i).1
 have sat : (res6108 z).obligs s:=by cases z <;> exact ⟨ok.2.1,ok.2.2,ok.1⟩
 exact ⟨quiet (run6108 pc sat),by cases z <;> rfl,
   (show second z (st6108 z s)=loadAt s (rowAddr z s z.tmp) by cases z <;> rfl).trans got,
   by cases z <;> rfl,by cases z <;> rfl⟩
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
def stopAt (j : Nat):=if j<15 then 5980 else 6228
def prepN (j i : Nat):=if j<15 then 1+19 else 1+(15+thirdN j i+5+25)
def prepC (j i : Nat):=if j<15 then 1+19 else 1+(15+thirdC j i+8+25)
variable {z : Site} {s t : MachineState} {lf j i k n c : Nat} {xs : List Node} {x : Node}
theorem Layout.after (ly : Layout z s lf j xs) (a : Prepare z s t n c) :
  Layout z t lf j xs:=ly.keep a.widen.keep a.mem
theorem post_pair (pc : Here z 6056 s) (ly : Layout z s lf j xs)
  (atS : At z s i j) (cur : acc s=splitNode x) (hj : 15≤j) (hi : i<42) :
  ∃ t,Prepare z s t (15+thirdN j i+5+25) (15+thirdC j i+8+25) ∧
   Posted z t (request 1 lf j i [x,xs.getD (pick j i) 0,nextRow xs (pick j i)]) 6228:=by
 have a : Prepare z s (st6056 z s) 15 15:=quiet (run6056 pc)
 obtain ⟨loc,u,v,w⟩:=split_pick pc ly atS hi
 obtain ⟨t,b,pos,hiRow,ac,reg⟩:=read_high loc (ly.after a) hj v
 have ab:=a.trans b
 obtain ⟨d,go,loRow,ac',keep⟩:=read_low pos (ly.after ab) hj (reg.trans u)
 have pre:=ab.trans d
 obtain ⟨r,post⟩:=post_three go (ly.after pre) (atS.keep pre.keep)
  (ac'.trans (ac.trans (w.trans cur))) loRow (keep.trans hiRow) hi
 exact ⟨_,pre.trans r,post⟩
theorem branch_selector (ly : Layout z s lf j xs) :
   (st6052 z s).pc=if j<15 then point z 5904 else point z 6056:=by
 have e : (st6052 z s).pc=if !(s.getReg (maxReg z)).ult (s.getReg (argReg z))
     then point z 5904 else point z 6056:=by
   cases z <;> simp only [st6052,res6052,Result.toState_pc] <;> rfl
 have hh : ∀ k : Fin 22,(!(14:Word).ult (BitVec.ofNat 64 k.val))=true ↔ k.val < 15:=by
   decide +kernel
 have h:=hh ⟨j,ly.jf⟩
 rw [e,ly.limit,ly.arg]
 by_cases hj : j < 15
 · rw [if_pos hj,if_pos (h.mpr hj)]
 · rw [if_neg hj,if_neg (mt h.mp hj)]
theorem prepare (live : Live z s lf j xs i x) (hi : i<42) :
   ∃ t,Prepare z s t (prepN j i) (prepC j i) ∧
     Posted z t (choose lf j xs i x) (stopAt j):=by
 have pc:=live.pc
 rw [pcAt,if_neg (by omega : i≠42)] at pc
 have a : Prepare z s (st6052 z s) 1 1:=quiet (run6052 pc)
 have ly:=live.toLayout.after a
 have atS:=live.toAt.keep a.keep
 have cur:=(show acc (st6052 z s)=acc s by cases z <;> rfl).trans live.current
 have e:=branch_selector live.toLayout
 by_cases hj : j<15
 · simp only [stopAt,choose,prepN,prepC,if_pos hj] at e ⊢
   obtain ⟨b,p⟩:=post_one (show Here z 5904 (st6052 z s) from e) ly atS cur hj hi
   exact ⟨_,a.trans b,p⟩
 · simp only [stopAt,choose,prepN,prepC,if_neg hj] at e ⊢
   obtain ⟨t,b,p⟩:=post_pair (show Here z 6056 (st6052 z s) from e) ly atS cur (by omega) hi
   exact ⟨t,a.trans b,p⟩
end A156.KG.Chain
end
