import ShrincsGolfCandidate.Caps2833.Occupancy.CertifiedInputs
import ShrincsGolfCandidate.Caps2833.Occupancy.RLedger0J5
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger0J3A3
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J6A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger0J6A2
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger0J8A2
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J9A0
import ShrincsGolfCandidate.Caps2833.Occupancy.SlotForm0J0
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger1J0A2

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J5
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o:Nat) (hv:v<13) (ho:o<13):
 Replay.local2 false (5:Fin 12) shapeG 0 v o =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 5)).powerset,(-1:ℤ)^s.card*(slot false (5:Fin 12) (mask5 s) v o:ℤ)):ℚ)/((rankCount 5:ℚ)^(v+o+1)*15^(o)):=by
  unfold Replay.local2
  rw [guard_moments false]
  have terms (s:Finset (Fin 5)):slot false (5:Fin 12) (mask5 s) v o = Moments.moment (fun x:Bin false (5:Fin 12)=>expected false 5 x.val)
   (fun t=>rectangle (cellMass false (5:Fin 12)) (Replay.GS false (5:Fin 12) (s:=shapeG)) t s)
   (fun t=>otherRectangle (cellMass false (5:Fin 12)) (Replay.GS false (5:Fin 12) (s:=shapeG)) t s (fun i=>if i.val=shapeG.depth then 0 else 2^(shapeG.depth-1-i.val))) v o:=by
    rw [packed_moment false 5 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (mask5 s):Finset (Fin 5))) (fun t=>otherRectangle _ _ t (selected (mask5 s):Finset (Fin 5)) (band 4)) _ _ = _
    rw [select5]
    simp only [show (band 4:Fin 5→Nat)=_ from funext middle_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J5
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J5
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o,0<v→v+o≤12→integer2 false 5 65536 15 32 RCoefficients0J5.data v o:=by
  intro o h1 h2
  have vl:v < 13:=by omega
  interval_cases v
  · exact RInteger0J5V1.all ⟨o,by omega⟩
  · exact RInteger0J5V2.all ⟨o,by omega⟩
  · exact RInteger0J5V3.all ⟨o,by omega⟩
  · exact RInteger0J5V4.all ⟨o,by omega⟩
  · exact RInteger0J5V5.all ⟨o,by omega⟩
  · exact RInteger0J5V6.all ⟨o,by omega⟩
  · exact RInteger0J5V7.all ⟨o,by omega⟩
  · exact RInteger0J5V8.all ⟨o,by omega⟩
  · exact RInteger0J5V9.all ⟨o,by omega⟩
  · exact RInteger0J5V10.all ⟨o,by omega⟩
  · exact RInteger0J5V11.all ⟨o,by omega⟩
  · exact RInteger0J5V12.all ⟨o,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J5
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J5
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J5.packed=RCoefficients0J5.packets:=rfl
theorem real (m:Fin 32) (v o:Fin 13):slot false (5:Fin 12) m.val v.val o.val=RCoefficients0J5.data m.val o.val v.val:=by
   change cut (measured false 5 [7,8,8,8,10] 4 m.val 448 13) 448 13 v.val o.val=_
   rw [RLedger0J5.actual m,words]
   exact RCoefficients0J5.coeff m v o
theorem certified [TableCorrect] (H:∀v o,0<v→v+o≤12→integer2 false 5 65536 15 32 RCoefficients0J5.data v o) (v o:Nat) (pos:0<v) (bound:v+o≤12):
 Replay.local2 false (5:Fin 12) shapeG 0 v o ≤ interp (Replay.gu (Replay.row false 5) (v+o) v):=by
  have maxMask:∀s:Finset (Fin 5),mask5 s < 32:=by decide +kernel
  have one (s:Finset (Fin 5)) : slot false (5:Fin 12) (mask5 s) v o=RCoefficients0J5.data (mask5 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J5.value v o (by omega) (by omega)]
  simp_rw [one]
  rw [guard5_num RCoefficients0J5.data v o]
  have val:=rational_bound (guardNum 32 RCoefficients0J5.data v o) (65536^(v+o+1)*15^o) (FastTable.gu false 5 (v+o) v) (by positivity) (H v o pos bound)
  rw [FastTable.guarded] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 5=65536 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J5
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J5
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o:Nat) (pos:0<v) (bound:v+o≤12): Replay.local2 false (5:Fin 12) shapeG 0 v o ≤ interp (Replay.gu (Replay.row false 5) (v+o) v):=
 RPhysicalScalar0J5.certified RInteger0J5.all v o pos bound
end F5Caps2833.Occupancy.Grid.Table.RLive0J5
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J5.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J6
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (6:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (6:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 6:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (6:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (6:Fin 12)=>expected false 6 x.val)
   (fun t=>rectangle (cellMass false (6:Fin 12)) (Replay.OS false (6:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (6:Fin 12)) (Replay.OS false (6:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 6 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J6
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J6
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 6 1024 RCoefficients0J6.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J6V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J6V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J6
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J6
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J6.packed=RCoefficients0J6.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (6:Fin 12) m.val v.val o.val=RCoefficients0J6.data m.val o.val v.val:=by
   change cut (measured false 6 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger0J6.actual m,words]
   exact RCoefficients0J6.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 6 1024 RCoefficients0J6.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (6:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 6) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (6:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J6.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J6.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J6.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J6.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl false 6 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 6=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J6
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J6
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (6:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 6) v o u):=
 RPhysicalScalar0J6.certified RInteger0J6.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J6
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J6.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J7
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (7:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (7:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 7:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (7:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (7:Fin 12)=>expected false 7 x.val)
   (fun t=>rectangle (cellMass false (7:Fin 12)) (Replay.OS false (7:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (7:Fin 12)) (Replay.OS false (7:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 7 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J7
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J7
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 7 1024 RCoefficients0J7.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J7V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J7V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J7
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J7
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J7.packed=RCoefficients0J7.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (7:Fin 12) m.val v.val o.val=RCoefficients0J7.data m.val o.val v.val:=by
   change cut (measured false 7 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger0J7.actual m,words]
   exact RCoefficients0J7.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 7 1024 RCoefficients0J7.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (7:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 7) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (7:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J7.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J7.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J7.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J7.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl false 7 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 7=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J7
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J7
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (7:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 7) v o u):=
 RPhysicalScalar0J7.certified RInteger0J7.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J7
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J7.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J8
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (8:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (8:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 8:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (8:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (8:Fin 12)=>expected false 8 x.val)
   (fun t=>rectangle (cellMass false (8:Fin 12)) (Replay.OS false (8:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (8:Fin 12)) (Replay.OS false (8:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 8 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J8
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J8
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 8 8192 RCoefficients0J8.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J8V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J8V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J8
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J8
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J8.packed=RCoefficients0J8.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (8:Fin 12) m.val v.val o.val=RCoefficients0J8.data m.val o.val v.val:=by
   change cut (measured false 8 [9,10,10,6] 4 m.val 320 11) 320 11 v.val o.val=_
   rw [RLedger0J8.actual m,words]
   exact RCoefficients0J8.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 8 8192 RCoefficients0J8.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (8:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 8) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (8:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J8.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J8.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J8.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J8.data v o u) (8192^(v+o+1)*15^(o+u)) (FastTable.gl false 8 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 8=8192 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J8
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J8
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (8:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 8) v o u):=
 RPhysicalScalar0J8.certified RInteger0J8.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J8
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J8.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J9
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (9:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (9:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 9:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (9:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (9:Fin 12)=>expected false 9 x.val)
   (fun t=>rectangle (cellMass false (9:Fin 12)) (Replay.OS false (9:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (9:Fin 12)) (Replay.OS false (9:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 9 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J9
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J9
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 9 8192 RCoefficients0J9.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J9V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J9V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J9
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J9
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J9.packed=RCoefficients0J9.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (9:Fin 12) m.val v.val o.val=RCoefficients0J9.data m.val o.val v.val:=by
   change cut (measured false 9 [8,10,10,6] 4 m.val 320 11) 320 11 v.val o.val=_
   rw [RLedger0J9.actual m,words]
   exact RCoefficients0J9.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 9 8192 RCoefficients0J9.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (9:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 9) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (9:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J9.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J9.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J9.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J9.data v o u) (8192^(v+o+1)*15^(o+u)) (FastTable.gl false 9 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 9=8192 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J9
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J9
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (9:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 9) v o u):=
 RPhysicalScalar0J9.certified RInteger0J9.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J9
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J9.bounded
end

section
namespace F5Caps2833.Occupancy.Replay.RLocalRate0
open F5Caps2833.Occupancy.Grid.Table
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem localRows:Quotients false:=by
  apply scalar_sound false;apply one_edge_inputs false
  · intro j hd v o u hm hu;fin_cases j
    · exact RLive0J0.bounded v o u hm hu
    · exact RLive0J1.bounded v o u hm hu
    · exact RLive0J2.bounded v o u hm hu
    · exact RLive0J3.bounded v o u hm hu
    · exact RLive0J4.bounded v o u hm hu
    · norm_num [IsOrd] at hd
    · exact RLive0J6.bounded v o u hm hu
    · exact RLive0J7.bounded v o u hm hu
    · exact RLive0J8.bounded v o u hm hu
    · exact RLive0J9.bounded v o u hm hu
    · exact RLive0J10.bounded v o u hm hu
    · norm_num [IsOrd] at hd
  · exact RLive0J5.bounded
  · exact RLive0J11.bounded
#print axioms localRows
end F5Caps2833.Occupancy.Replay.RLocalRate0
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J0
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (0:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (0:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 0:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (0:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (0:Fin 12)=>expected true 0 x.val)
   (fun t=>rectangle (cellMass true (0:Fin 12)) (Replay.OS true (0:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (0:Fin 12)) (Replay.OS true (0:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 0 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J0
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J0
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 0 2048 RCoefficients1J0.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J0V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J0V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J0
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J0
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J0.packed=RCoefficients1J0.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (0:Fin 12) m.val v.val o.val=RCoefficients1J0.data m.val o.val v.val:=by
   change cut (measured true 0 [7,10,11,12] 4 m.val 288 11) 288 11 v.val o.val=_
   rw [RLedger1J0.actual m,words]
   exact RCoefficients1J0.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 0 2048 RCoefficients1J0.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (0:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 0) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (0:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J0.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J0.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J0.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J0.data v o u) (2048^(v+o+1)*15^(o+u)) (FastTable.gl true 0 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 0=2048 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J0
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J0
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (0:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 0) v o u):=
 RPhysicalScalar1J0.certified RInteger1J0.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J0
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J0.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J1
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (1:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (1:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 1:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (1:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (1:Fin 12)=>expected true 1 x.val)
   (fun t=>rectangle (cellMass true (1:Fin 12)) (Replay.OS true (1:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (1:Fin 12)) (Replay.OS true (1:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 1 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J1
end
