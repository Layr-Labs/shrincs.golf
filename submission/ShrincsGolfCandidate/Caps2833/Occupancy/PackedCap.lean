import ShrincsGolfCandidate.Caps2833.Occupancy.FastTransport
import ShrincsGolfCandidate.Caps2833.Occupancy.CapTest

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Replay
open ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def wordCap (x:Nat):Bool:=(List.range 8).all fun k=>decide (((x >>> (225*k))%2^225)≤unit)
def weightsCap (xs:Array Nat):Bool:=xs.all wordCap

theorem read_cap (xs:Array Nat) (ok:weightsCap xs=true) (i:Nat):get xs i≤unit:=by
  unfold get
  by_cases h:i/8<xs.size
  · have hx:xs[i/8]∈xs:=Array.getElem_mem h
    have e:wordCap xs[i/8]=true:=Array.all_eq_true.mp ok _ h
    have m:=List.all_eq_true.mp e (i%8) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
    simpa [h] using of_decide_eq_true m
  · have hi : xs.size ≤ i / 8 := by omega
    simp [Array.getElem?_eq_none hi]

theorem ordinary_cap (r:Bool) (j:Nat) (h:weightsCap (row r j)=true) (v o u:Nat):FastTable.gl r j v o u≤unit:=by
  rw [FastTable.ordinary]; unfold gl;split;exact read_cap _ h _;exact le_rfl

theorem guarded_cap (r:Bool) (j:Nat) (h:weightsCap (row r j)=true) (m v:Nat):FastTable.gu r j m v≤unit:=by
  rw [FastTable.guarded]; unfold gu;split;exact Nat.zero_le _; split;exact read_cap _ h _;exact le_rfl
#print axioms read_cap
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy.Replay
set_option maxRecDepth 8192
theorem every_weights_cap (r:Bool) (j:Fin 12):weightsCap (row r j.val)=true:=by
 cases r
 · exact Fin.cases CapTest.cap0_0 (fun b=>Fin.cases CapTest.cap0_1 (fun b=>Fin.cases CapTest.cap0_2 (fun b=>Fin.cases CapTest.cap0_3 (fun b=>Fin.cases CapTest.cap0_4 (fun b=>Fin.cases CapTest.cap0_5 (fun b=>Fin.cases CapTest.cap0_6 (fun b=>Fin.cases CapTest.cap0_7 (fun b=>Fin.cases CapTest.cap0_8 (fun b=>Fin.cases CapTest.cap0_9 (fun b=>Fin.cases CapTest.cap0_10 (fun b=>Fin.cases CapTest.cap0_11 (fun b=>Fin.elim0 b) b) b) b) b) b) b) b) b) b) b) b) j
 · exact Fin.cases CapTest.cap1_0 (fun b=>Fin.cases CapTest.cap1_1 (fun b=>Fin.cases CapTest.cap1_2 (fun b=>Fin.cases CapTest.cap1_3 (fun b=>Fin.cases CapTest.cap1_4 (fun b=>Fin.cases CapTest.cap1_5 (fun b=>Fin.cases CapTest.cap1_6 (fun b=>Fin.cases CapTest.cap1_7 (fun b=>Fin.cases CapTest.cap1_8 (fun b=>Fin.cases CapTest.cap1_9 (fun b=>Fin.cases CapTest.cap1_10 (fun b=>Fin.cases CapTest.cap1_11 (fun b=>Fin.elim0 b) b) b) b) b) b) b) b) b) b) b) b) j
#print axioms every_weights_cap
end F5Caps2833.Occupancy.Replay
end
