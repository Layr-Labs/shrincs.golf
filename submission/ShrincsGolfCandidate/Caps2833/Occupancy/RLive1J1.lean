import ShrincsGolfCandidate.Caps2833.Occupancy.SlotForm0J5
import ShrincsGolfCandidate.Caps2833.Occupancy.RLedger1J1
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger1J0A2
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger1J1A1
import ShrincsGolfCandidate.Caps2833.Occupancy.CertifiedInputs
import ShrincsGolfCandidate.Caps2833.Occupancy.RLedger1J10
import ShrincsGolfCandidate.Caps2833.Occupancy.RLedger1J11
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger1J3A1
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed1J4A8
import ShrincsGolfCandidate.Caps2833.Occupancy.RLedger1J5

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J1
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 1 1024 RCoefficients1J1.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J1V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J1V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J1
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J1
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J1.packed=RCoefficients1J1.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (1:Fin 12) m.val v.val o.val=RCoefficients1J1.data m.val o.val v.val:=by
   change cut (measured true 1 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger1J1.actual m,words]
   exact RCoefficients1J1.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 1 1024 RCoefficients1J1.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (1:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 1) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (1:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J1.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J1.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J1.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J1.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl true 1 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 1=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J1
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J1
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (1:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 1) v o u):=
 RPhysicalScalar1J1.certified RInteger1J1.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J1
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J1.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J10
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (10:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (10:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 10:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (10:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (10:Fin 12)=>expected true 10 x.val)
   (fun t=>rectangle (cellMass true (10:Fin 12)) (Replay.OS true (10:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (10:Fin 12)) (Replay.OS true (10:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 10 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J10
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J10
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 10 8192 RCoefficients1J10.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J10V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J10V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J10
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J10
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J10.packed=RCoefficients1J10.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (10:Fin 12) m.val v.val o.val=RCoefficients1J10.data m.val o.val v.val:=by
   change cut (measured true 10 [9,10,10,6] 4 m.val 320 11) 320 11 v.val o.val=_
   rw [RLedger1J10.actual m,words]
   exact RCoefficients1J10.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 10 8192 RCoefficients1J10.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (10:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 10) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (10:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J10.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J10.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J10.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J10.data v o u) (8192^(v+o+1)*15^(o+u)) (FastTable.gl true 10 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 10=8192 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J10
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J10
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (10:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 10) v o u):=
 RPhysicalScalar1J10.certified RInteger1J10.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J10
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J10.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J11
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o:Nat) (hv:v<13) (ho:o<13):
 Replay.local2 true (11:Fin 12) shapeL 0 v o =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (11:Fin 12) (maskOfFinset4 s) v o:ℤ)):ℚ)/((rankCount 11:ℚ)^(v+o+1)*7^(o)):=by
  unfold Replay.local2
  rw [guard_moments true]
  have terms (s:Finset (Fin 4)):slot true (11:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (11:Fin 12)=>expected true 11 x.val)
   (fun t=>rectangle (cellMass true (11:Fin 12)) (Replay.GS true (11:Fin 12) (s:=shapeL)) t s)
   (fun t=>otherRectangle (cellMass true (11:Fin 12)) (Replay.GS true (11:Fin 12) (s:=shapeL)) t s (fun i=>if i.val=shapeL.depth then 0 else 2^(shapeL.depth-1-i.val))) v o:=by
    rw [packed_moment true 11 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 3)) _ _ = _
    rw [select4]
    simp only [show (band 3:Fin 4→Nat)=_ from funext terminal_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J11
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J11
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o,0<v→v+o≤12→integer2 true 11 16384 7 16 RCoefficients1J11.data v o:=by
  intro o h1 h2
  have vl:v < 13:=by omega
  interval_cases v
  · exact RInteger1J11V1.all ⟨o,by omega⟩
  · exact RInteger1J11V2.all ⟨o,by omega⟩
  · exact RInteger1J11V3.all ⟨o,by omega⟩
  · exact RInteger1J11V4.all ⟨o,by omega⟩
  · exact RInteger1J11V5.all ⟨o,by omega⟩
  · exact RInteger1J11V6.all ⟨o,by omega⟩
  · exact RInteger1J11V7.all ⟨o,by omega⟩
  · exact RInteger1J11V8.all ⟨o,by omega⟩
  · exact RInteger1J11V9.all ⟨o,by omega⟩
  · exact RInteger1J11V10.all ⟨o,by omega⟩
  · exact RInteger1J11V11.all ⟨o,by omega⟩
  · exact RInteger1J11V12.all ⟨o,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J11
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J11
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J11.packed=RCoefficients1J11.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 13):slot true (11:Fin 12) m.val v.val o.val=RCoefficients1J11.data m.val o.val v.val:=by
   change cut (measured true 11 [9,10,12,18] 3 m.val 384 13) 384 13 v.val o.val=_
   rw [RLedger1J11.actual m,words]
   exact RCoefficients1J11.coeff m v o
theorem certified [TableCorrect] (H:∀v o,0<v→v+o≤12→integer2 true 11 16384 7 16 RCoefficients1J11.data v o) (v o:Nat) (pos:0<v) (bound:v+o≤12):
 Replay.local2 true (11:Fin 12) shapeL 0 v o ≤ interp (Replay.gu (Replay.row true 11) (v+o) v):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (11:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J11.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J11.value v o (by omega) (by omega)]
  simp_rw [one]
  rw [guard4_num RCoefficients1J11.data v o]
  have val:=rational_bound (guardNum 16 RCoefficients1J11.data v o) (16384^(v+o+1)*7^o) (FastTable.gu true 11 (v+o) v) (by positivity) (H v o pos bound)
  rw [FastTable.guarded] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 11=16384 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J11
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J11
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o:Nat) (pos:0<v) (bound:v+o≤12): Replay.local2 true (11:Fin 12) shapeL 0 v o ≤ interp (Replay.gu (Replay.row true 11) (v+o) v):=
 RPhysicalScalar1J11.certified RInteger1J11.all v o pos bound
end F5Caps2833.Occupancy.Grid.Table.RLive1J11
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J11.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J2
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (2:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (2:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 2:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (2:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (2:Fin 12)=>expected true 2 x.val)
   (fun t=>rectangle (cellMass true (2:Fin 12)) (Replay.OS true (2:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (2:Fin 12)) (Replay.OS true (2:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 2 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J2
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J2
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 2 1024 RCoefficients1J2.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J2V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J2V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J2
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J2
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J2.packed=RCoefficients1J2.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (2:Fin 12) m.val v.val o.val=RCoefficients1J2.data m.val o.val v.val:=by
   change cut (measured true 2 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger1J2.actual m,words]
   exact RCoefficients1J2.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 2 1024 RCoefficients1J2.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (2:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 2) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (2:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J2.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J2.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J2.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J2.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl true 2 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 2=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J2
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J2
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (2:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 2) v o u):=
 RPhysicalScalar1J2.certified RInteger1J2.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J2
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J2.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J3
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (3:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (3:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 3:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (3:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (3:Fin 12)=>expected true 3 x.val)
   (fun t=>rectangle (cellMass true (3:Fin 12)) (Replay.OS true (3:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (3:Fin 12)) (Replay.OS true (3:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 3 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J3
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J3
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 3 1024 RCoefficients1J3.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J3V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J3V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J3
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J3
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J3.packed=RCoefficients1J3.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (3:Fin 12) m.val v.val o.val=RCoefficients1J3.data m.val o.val v.val:=by
   change cut (measured true 3 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger1J3.actual m,words]
   exact RCoefficients1J3.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 3 1024 RCoefficients1J3.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (3:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 3) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (3:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J3.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J3.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J3.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J3.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl true 3 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 3=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J3
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J3
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (3:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 3) v o u):=
 RPhysicalScalar1J3.certified RInteger1J3.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J3
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J3.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J4
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (4:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (4:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 4:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (4:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (4:Fin 12)=>expected true 4 x.val)
   (fun t=>rectangle (cellMass true (4:Fin 12)) (Replay.OS true (4:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (4:Fin 12)) (Replay.OS true (4:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 4 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J4
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J4
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 4 1024 RCoefficients1J4.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J4V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J4V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J4
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J4
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J4.packed=RCoefficients1J4.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (4:Fin 12) m.val v.val o.val=RCoefficients1J4.data m.val o.val v.val:=by
   change cut (measured true 4 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger1J4.actual m,words]
   exact RCoefficients1J4.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 4 1024 RCoefficients1J4.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (4:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 4) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (4:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J4.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J4.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J4.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J4.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl true 4 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 4=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J4
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J4
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (4:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 4) v o u):=
 RPhysicalScalar1J4.certified RInteger1J4.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J4
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J4.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J5
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o:Nat) (hv:v<13) (ho:o<13):
 Replay.local2 true (5:Fin 12) shapeG 0 v o =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 5)).powerset,(-1:ℤ)^s.card*(slot true (5:Fin 12) (mask5 s) v o:ℤ)):ℚ)/((rankCount 5:ℚ)^(v+o+1)*15^(o)):=by
  unfold Replay.local2
  rw [guard_moments false]
  have terms (s:Finset (Fin 5)):slot true (5:Fin 12) (mask5 s) v o = Moments.moment (fun x:Bin true (5:Fin 12)=>expected true 5 x.val)
   (fun t=>rectangle (cellMass true (5:Fin 12)) (Replay.GS true (5:Fin 12) (s:=shapeG)) t s)
   (fun t=>otherRectangle (cellMass true (5:Fin 12)) (Replay.GS true (5:Fin 12) (s:=shapeG)) t s (fun i=>if i.val=shapeG.depth then 0 else 2^(shapeG.depth-1-i.val))) v o:=by
    rw [packed_moment true 5 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (mask5 s):Finset (Fin 5))) (fun t=>otherRectangle _ _ t (selected (mask5 s):Finset (Fin 5)) (band 4)) _ _ = _
    rw [select5]
    simp only [show (band 4:Fin 5→Nat)=_ from funext middle_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J5
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J5
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o,0<v→v+o≤12→integer2 true 5 65536 15 32 RCoefficients1J5.data v o:=by
  intro o h1 h2
  have vl:v < 13:=by omega
  interval_cases v
  · exact RInteger1J5V1.all ⟨o,by omega⟩
  · exact RInteger1J5V2.all ⟨o,by omega⟩
  · exact RInteger1J5V3.all ⟨o,by omega⟩
  · exact RInteger1J5V4.all ⟨o,by omega⟩
  · exact RInteger1J5V5.all ⟨o,by omega⟩
  · exact RInteger1J5V6.all ⟨o,by omega⟩
  · exact RInteger1J5V7.all ⟨o,by omega⟩
  · exact RInteger1J5V8.all ⟨o,by omega⟩
  · exact RInteger1J5V9.all ⟨o,by omega⟩
  · exact RInteger1J5V10.all ⟨o,by omega⟩
  · exact RInteger1J5V11.all ⟨o,by omega⟩
  · exact RInteger1J5V12.all ⟨o,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J5
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J5
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J5.packed=RCoefficients1J5.packets:=rfl
theorem real (m:Fin 32) (v o:Fin 13):slot true (5:Fin 12) m.val v.val o.val=RCoefficients1J5.data m.val o.val v.val:=by
   change cut (measured true 5 [7,8,9,8,10] 4 m.val 448 13) 448 13 v.val o.val=_
   rw [RLedger1J5.actual m,words]
   exact RCoefficients1J5.coeff m v o
theorem certified [TableCorrect] (H:∀v o,0<v→v+o≤12→integer2 true 5 65536 15 32 RCoefficients1J5.data v o) (v o:Nat) (pos:0<v) (bound:v+o≤12):
 Replay.local2 true (5:Fin 12) shapeG 0 v o ≤ interp (Replay.gu (Replay.row true 5) (v+o) v):=by
  have maxMask:∀s:Finset (Fin 5),mask5 s < 32:=by decide +kernel
  have one (s:Finset (Fin 5)) : slot true (5:Fin 12) (mask5 s) v o=RCoefficients1J5.data (mask5 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J5.value v o (by omega) (by omega)]
  simp_rw [one]
  rw [guard5_num RCoefficients1J5.data v o]
  have val:=rational_bound (guardNum 32 RCoefficients1J5.data v o) (65536^(v+o+1)*15^o) (FastTable.gu true 5 (v+o) v) (by positivity) (H v o pos bound)
  rw [FastTable.guarded] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 5=65536 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J5
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J5
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o:Nat) (pos:0<v) (bound:v+o≤12): Replay.local2 true (5:Fin 12) shapeG 0 v o ≤ interp (Replay.gu (Replay.row true 5) (v+o) v):=
 RPhysicalScalar1J5.certified RInteger1J5.all v o pos bound
end F5Caps2833.Occupancy.Grid.Table.RLive1J5
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J5.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J6
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (6:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (6:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 6:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (6:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (6:Fin 12)=>expected true 6 x.val)
   (fun t=>rectangle (cellMass true (6:Fin 12)) (Replay.OS true (6:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (6:Fin 12)) (Replay.OS true (6:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 6 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J6
end
