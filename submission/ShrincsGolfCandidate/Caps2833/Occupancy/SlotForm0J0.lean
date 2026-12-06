import ShrincsGolfCandidate.Caps2833.Occupancy.CertifiedInputs
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J0A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RData1J10
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger0J0A4
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J1A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger0J1A3
import ShrincsGolfCandidate.Caps2833.Occupancy.RLedger0J11
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J3A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger0J3A3

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J0
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (0:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (0:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 0:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (0:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (0:Fin 12)=>expected false 0 x.val)
   (fun t=>rectangle (cellMass false (0:Fin 12)) (Replay.OS false (0:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (0:Fin 12)) (Replay.OS false (0:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 0 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J0
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J0
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 0 2048 RCoefficients0J0.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J0V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J0V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J0
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J0
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J0.packed=RCoefficients0J0.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (0:Fin 12) m.val v.val o.val=RCoefficients0J0.data m.val o.val v.val:=by
   change cut (measured false 0 [7,10,11,12] 4 m.val 288 11) 288 11 v.val o.val=_
   rw [RLedger0J0.actual m,words]
   exact RCoefficients0J0.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 0 2048 RCoefficients0J0.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (0:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 0) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (0:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J0.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J0.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J0.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J0.data v o u) (2048^(v+o+1)*15^(o+u)) (FastTable.gl false 0 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 0=2048 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J0
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J0
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (0:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 0) v o u):=
 RPhysicalScalar0J0.certified RInteger0J0.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J0
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J0.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J1
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (1:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (1:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 1:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (1:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (1:Fin 12)=>expected false 1 x.val)
   (fun t=>rectangle (cellMass false (1:Fin 12)) (Replay.OS false (1:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (1:Fin 12)) (Replay.OS false (1:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 1 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J1
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J1
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 1 1024 RCoefficients0J1.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J1V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J1V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J1
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J1
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J1.packed=RCoefficients0J1.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (1:Fin 12) m.val v.val o.val=RCoefficients0J1.data m.val o.val v.val:=by
   change cut (measured false 1 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger0J1.actual m,words]
   exact RCoefficients0J1.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 1 1024 RCoefficients0J1.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (1:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 1) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (1:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J1.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J1.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J1.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J1.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl false 1 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 1=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J1
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J1
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (1:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 1) v o u):=
 RPhysicalScalar0J1.certified RInteger0J1.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J1
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J1.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J10
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (10:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (10:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 10:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (10:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (10:Fin 12)=>expected false 10 x.val)
   (fun t=>rectangle (cellMass false (10:Fin 12)) (Replay.OS false (10:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (10:Fin 12)) (Replay.OS false (10:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 10 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J10
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J10
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 10 8192 RCoefficients0J10.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J10V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J10V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J10
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J10
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J10.packed=RCoefficients0J10.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (10:Fin 12) m.val v.val o.val=RCoefficients0J10.data m.val o.val v.val:=by
   change cut (measured false 10 [9,10,10,6] 4 m.val 320 11) 320 11 v.val o.val=_
   rw [RLedger0J10.actual m,words]
   exact RCoefficients0J10.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 10 8192 RCoefficients0J10.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (10:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 10) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (10:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J10.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J10.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J10.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J10.data v o u) (8192^(v+o+1)*15^(o+u)) (FastTable.gl false 10 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 10=8192 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J10
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J10
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (10:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 10) v o u):=
 RPhysicalScalar0J10.certified RInteger0J10.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J10
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J10.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J11
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o:Nat) (hv:v<13) (ho:o<13):
 Replay.local2 false (11:Fin 12) shapeL 0 v o =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (11:Fin 12) (maskOfFinset4 s) v o:ℤ)):ℚ)/((rankCount 11:ℚ)^(v+o+1)*7^(o)):=by
  unfold Replay.local2
  rw [guard_moments true]
  have terms (s:Finset (Fin 4)):slot false (11:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (11:Fin 12)=>expected false 11 x.val)
   (fun t=>rectangle (cellMass false (11:Fin 12)) (Replay.GS false (11:Fin 12) (s:=shapeL)) t s)
   (fun t=>otherRectangle (cellMass false (11:Fin 12)) (Replay.GS false (11:Fin 12) (s:=shapeL)) t s (fun i=>if i.val=shapeL.depth then 0 else 2^(shapeL.depth-1-i.val))) v o:=by
    rw [packed_moment false 11 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 3)) _ _ = _
    rw [select4]
    simp only [show (band 3:Fin 4→Nat)=_ from funext terminal_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J11
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J11
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o,0<v→v+o≤12→integer2 false 11 16384 7 16 RCoefficients0J11.data v o:=by
  intro o h1 h2
  have vl:v < 13:=by omega
  interval_cases v
  · exact RInteger0J11V1.all ⟨o,by omega⟩
  · exact RInteger0J11V2.all ⟨o,by omega⟩
  · exact RInteger0J11V3.all ⟨o,by omega⟩
  · exact RInteger0J11V4.all ⟨o,by omega⟩
  · exact RInteger0J11V5.all ⟨o,by omega⟩
  · exact RInteger0J11V6.all ⟨o,by omega⟩
  · exact RInteger0J11V7.all ⟨o,by omega⟩
  · exact RInteger0J11V8.all ⟨o,by omega⟩
  · exact RInteger0J11V9.all ⟨o,by omega⟩
  · exact RInteger0J11V10.all ⟨o,by omega⟩
  · exact RInteger0J11V11.all ⟨o,by omega⟩
  · exact RInteger0J11V12.all ⟨o,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J11
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J11
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J11.packed=RCoefficients0J11.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 13):slot false (11:Fin 12) m.val v.val o.val=RCoefficients0J11.data m.val o.val v.val:=by
   change cut (measured false 11 [9,10,12,18] 3 m.val 384 13) 384 13 v.val o.val=_
   rw [RLedger0J11.actual m,words]
   exact RCoefficients0J11.coeff m v o
theorem certified [TableCorrect] (H:∀v o,0<v→v+o≤12→integer2 false 11 16384 7 16 RCoefficients0J11.data v o) (v o:Nat) (pos:0<v) (bound:v+o≤12):
 Replay.local2 false (11:Fin 12) shapeL 0 v o ≤ interp (Replay.gu (Replay.row false 11) (v+o) v):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (11:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J11.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J11.value v o (by omega) (by omega)]
  simp_rw [one]
  rw [guard4_num RCoefficients0J11.data v o]
  have val:=rational_bound (guardNum 16 RCoefficients0J11.data v o) (16384^(v+o+1)*7^o) (FastTable.gu false 11 (v+o) v) (by positivity) (H v o pos bound)
  rw [FastTable.guarded] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 11=16384 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J11
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J11
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o:Nat) (pos:0<v) (bound:v+o≤12): Replay.local2 false (11:Fin 12) shapeL 0 v o ≤ interp (Replay.gu (Replay.row false 11) (v+o) v):=
 RPhysicalScalar0J11.certified RInteger0J11.all v o pos bound
end F5Caps2833.Occupancy.Grid.Table.RLive0J11
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J11.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J2
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (2:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (2:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 2:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (2:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (2:Fin 12)=>expected false 2 x.val)
   (fun t=>rectangle (cellMass false (2:Fin 12)) (Replay.OS false (2:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (2:Fin 12)) (Replay.OS false (2:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 2 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J2
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J2
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 2 1024 RCoefficients0J2.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J2V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J2V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J2
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J2
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J2.packed=RCoefficients0J2.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (2:Fin 12) m.val v.val o.val=RCoefficients0J2.data m.val o.val v.val:=by
   change cut (measured false 2 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger0J2.actual m,words]
   exact RCoefficients0J2.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 2 1024 RCoefficients0J2.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (2:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 2) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (2:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J2.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J2.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J2.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J2.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl false 2 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 2=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J2
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J2
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (2:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 2) v o u):=
 RPhysicalScalar0J2.certified RInteger0J2.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J2
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J2.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J3
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (3:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (3:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 3:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (3:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (3:Fin 12)=>expected false 3 x.val)
   (fun t=>rectangle (cellMass false (3:Fin 12)) (Replay.OS false (3:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (3:Fin 12)) (Replay.OS false (3:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 3 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J3
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J3
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 3 1024 RCoefficients0J3.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J3V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J3V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J3
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J3
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J3.packed=RCoefficients0J3.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (3:Fin 12) m.val v.val o.val=RCoefficients0J3.data m.val o.val v.val:=by
   change cut (measured false 3 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger0J3.actual m,words]
   exact RCoefficients0J3.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 3 1024 RCoefficients0J3.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (3:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 3) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (3:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J3.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J3.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J3.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J3.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl false 3 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 3=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J3
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J3
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (3:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 3) v o u):=
 RPhysicalScalar0J3.certified RInteger0J3.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J3
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J3.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm0J4
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 false (4:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot false (4:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 4:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot false (4:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin false (4:Fin 12)=>expected false 4 x.val)
   (fun t=>rectangle (cellMass false (4:Fin 12)) (Replay.OS false (4:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass false (4:Fin 12)) (Replay.OS false (4:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment false 4 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm0J4
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J4
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 false 4 1024 RCoefficients0J4.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger0J4V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger0J4V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger0J4
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J4
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger0J4.packed=RCoefficients0J4.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot false (4:Fin 12) m.val v.val o.val=RCoefficients0J4.data m.val o.val v.val:=by
   change cut (measured false 4 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger0J4.actual m,words]
   exact RCoefficients0J4.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 false 4 1024 RCoefficients0J4.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 false (4:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 4) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot false (4:Fin 12) (maskOfFinset4 s) v o=RCoefficients0J4.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm0J4.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients0J4.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients0J4.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl false 4 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 4=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar0J4
namespace F5Caps2833.Occupancy.Grid.Table.RLive0J4
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 false (4:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row false 4) v o u):=
 RPhysicalScalar0J4.certified RInteger0J4.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive0J4
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive0J4.bounded
end
