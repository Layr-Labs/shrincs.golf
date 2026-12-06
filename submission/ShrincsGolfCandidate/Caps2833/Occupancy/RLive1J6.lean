import ShrincsGolfCandidate.Caps2833.Occupancy.RLive1J1
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed1J6A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger1J6A0
import ShrincsGolfCandidate.Caps2833.Occupancy.CertifiedInputs
import ShrincsGolfCandidate.Caps2833.Occupancy.RLedger1J7
import ShrincsGolfCandidate.Caps2833.Occupancy.RInteger1J8A0
import ShrincsGolfCandidate.Caps2833.Occupancy.SlotForm0J5

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J6
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 6 1024 RCoefficients1J6.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J6V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J6V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J6
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J6
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J6.packed=RCoefficients1J6.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (6:Fin 12) m.val v.val o.val=RCoefficients1J6.data m.val o.val v.val:=by
   change cut (measured true 6 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger1J6.actual m,words]
   exact RCoefficients1J6.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 6 1024 RCoefficients1J6.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (6:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 6) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (6:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J6.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J6.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J6.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J6.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl true 6 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 6=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J6
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J6
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (6:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 6) v o u):=
 RPhysicalScalar1J6.certified RInteger1J6.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J6
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J6.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J7
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (7:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (7:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 7:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (7:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (7:Fin 12)=>expected true 7 x.val)
   (fun t=>rectangle (cellMass true (7:Fin 12)) (Replay.OS true (7:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (7:Fin 12)) (Replay.OS true (7:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 7 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J7
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J7
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 7 1024 RCoefficients1J7.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J7V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J7V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J7
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J7
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J7.packed=RCoefficients1J7.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (7:Fin 12) m.val v.val o.val=RCoefficients1J7.data m.val o.val v.val:=by
   change cut (measured true 7 [9,10,10,6] 4 m.val 256 11) 256 11 v.val o.val=_
   rw [RLedger1J7.actual m,words]
   exact RCoefficients1J7.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 7 1024 RCoefficients1J7.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (7:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 7) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (7:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J7.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J7.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J7.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J7.data v o u) (1024^(v+o+1)*15^(o+u)) (FastTable.gl true 7 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 7=1024 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J7
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J7
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (7:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 7) v o u):=
 RPhysicalScalar1J7.certified RInteger1J7.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J7
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J7.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J8
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (8:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (8:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 8:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (8:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (8:Fin 12)=>expected true 8 x.val)
   (fun t=>rectangle (cellMass true (8:Fin 12)) (Replay.OS true (8:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (8:Fin 12)) (Replay.OS true (8:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 8 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J8
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J8
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 8 8192 RCoefficients1J8.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J8V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J8V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J8
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J8
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J8.packed=RCoefficients1J8.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (8:Fin 12) m.val v.val o.val=RCoefficients1J8.data m.val o.val v.val:=by
   change cut (measured true 8 [9,10,10,6] 4 m.val 320 11) 320 11 v.val o.val=_
   rw [RLedger1J8.actual m,words]
   exact RCoefficients1J8.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 8 8192 RCoefficients1J8.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (8:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 8) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (8:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J8.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J8.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J8.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J8.data v o u) (8192^(v+o+1)*15^(o+u)) (FastTable.gl true 8 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 8=8192 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J8
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J8
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (8:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 8) v o u):=
 RPhysicalScalar1J8.certified RInteger1J8.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J8
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J8.bounded
end

section
namespace F5Caps2833.Occupancy.Grid.SlotForm1J9
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem value (v o u:Nat) (hv:v<11) (ho:o<11):
 Replay.local3 true (9:Fin 12) 0 v o u =
 (Int.cast (∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(slot true (9:Fin 12) (maskOfFinset4 s) v o:ℤ) *((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ)):ℚ)/((rankCount 9:ℚ)^(v+o+1)*15^(o+u)):=by
  unfold Replay.local3
  rw [ordinary_moments]
  have terms (s:Finset (Fin 4)):slot true (9:Fin 12) (maskOfFinset4 s) v o = Moments.moment (fun x:Bin true (9:Fin 12)=>expected true 9 x.val)
   (fun t=>rectangle (cellMass true (9:Fin 12)) (Replay.OS true (9:Fin 12)) t s)
   (fun t=>otherRectangle (cellMass true (9:Fin 12)) (Replay.OS true (9:Fin 12)) t s (fun i=>2^(3-i.val))) v o:=by
    rw [packed_moment true 9 _ _ _ hv ho]
    unfold firstCount siblingCount
    change Moments.moment _ (fun t=>rectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4))) (fun t=>otherRectangle _ _ t (selected (maskOfFinset4 s):Finset (Fin 4)) (band 4)) _ _ = _
    rw [select4]
    simp only [show (band 4:Fin 4→Nat)=_ from funext ordinary_band]
    rfl
  simp_rw [terms]
  rfl
#print axioms value
end
end F5Caps2833.Occupancy.Grid.SlotForm1J9
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger1J9
set_option maxRecDepth 8192
theorem all (v:Nat):∀ o u,v+o≤10→u≤24→integer3 true 9 8192 RCoefficients1J9.data v o u:=by
  intro o u h1 h2
  have vl:v < 11:=by omega
  interval_cases v
  · exact RInteger1J9V0.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V1.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V2.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V3.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V4.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V5.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V6.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V7.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V8.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V9.all ⟨o,by omega⟩ ⟨u,by omega⟩
  · exact RInteger1J9V10.all ⟨o,by omega⟩ ⟨u,by omega⟩
end F5Caps2833.Occupancy.Grid.Table.RInteger1J9
namespace F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J9
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
noncomputable section
open Classical
private theorem words : RLedger1J9.packed=RCoefficients1J9.packets:=rfl
theorem real (m:Fin 16) (v o:Fin 11):slot true (9:Fin 12) m.val v.val o.val=RCoefficients1J9.data m.val o.val v.val:=by
   change cut (measured true 9 [8,10,10,6] 4 m.val 320 11) 320 11 v.val o.val=_
   rw [RLedger1J9.actual m,words]
   exact RCoefficients1J9.coeff m v o
theorem certified [TableCorrect] (H:∀v o u,v+o≤10→u≤24→integer3 true 9 8192 RCoefficients1J9.data v o u) (v o u:Nat) (bound:v+o≤10) (hu:u≤24):
 Replay.local3 true (9:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 9) v o u):=by
  have maxMask:∀s:Finset (Fin 4),maskOfFinset4 s < 16:=by decide +kernel
  have one (s:Finset (Fin 4)) : slot true (9:Fin 12) (maskOfFinset4 s) v o=RCoefficients1J9.data (maskOfFinset4 s) o v:=real ⟨_,maxMask s⟩ ⟨_,by omega⟩ ⟨_,by omega⟩
  rw [SlotForm1J9.value v o u (by omega) (by omega)]
  simp_rw [one]
  rw [ordinary_num RCoefficients1J9.data v o u (by omega)]
  have val:=rational_bound (ordinaryNum RCoefficients1J9.data v o u) (8192^(v+o+1)*15^(o+u)) (FastTable.gl true 9 v o u) (by positivity) (H v o u bound hu)
  rw [FastTable.ordinary] at val
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show rankCount 9=8192 from rfl] using val
end
end F5Caps2833.Occupancy.Grid.Table.RPhysicalScalar1J9
namespace F5Caps2833.Occupancy.Grid.Table.RLive1J9
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
theorem bounded [TableCorrect] (v o u:Nat) (bound:v+o≤10) (hu:u≤24): Replay.local3 true (9:Fin 12) 0 v o u ≤ interp (Replay.gl (Replay.row true 9) v o u):=
 RPhysicalScalar1J9.certified RInteger1J9.all v o u bound hu
end F5Caps2833.Occupancy.Grid.Table.RLive1J9
#print axioms F5Caps2833.Occupancy.Grid.Table.RLive1J9.bounded
end

section
namespace F5Caps2833.Occupancy.Replay.RLocalRate1
open F5Caps2833.Occupancy.Grid.Table
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem localRows:Quotients true:=by
  apply scalar_sound true;apply one_edge_inputs true
  · intro j hd v o u hm hu;fin_cases j
    · exact RLive1J0.bounded v o u hm hu
    · exact RLive1J1.bounded v o u hm hu
    · exact RLive1J2.bounded v o u hm hu
    · exact RLive1J3.bounded v o u hm hu
    · exact RLive1J4.bounded v o u hm hu
    · norm_num [IsOrd] at hd
    · exact RLive1J6.bounded v o u hm hu
    · exact RLive1J7.bounded v o u hm hu
    · exact RLive1J8.bounded v o u hm hu
    · exact RLive1J9.bounded v o u hm hu
    · exact RLive1J10.bounded v o u hm hu
    · norm_num [IsOrd] at hd
  · exact RLive1J5.bounded
  · exact RLive1J11.bounded
#print axioms localRows
end F5Caps2833.Occupancy.Replay.RLocalRate1
end

section
namespace F5Caps2833.Occupancy.Replay
theorem real_submitted_local_prices (r:Bool):Quotients r:=by
  cases r
  · exact RLocalRate0.localRows
  · exact RLocalRate1.localRows
#print axioms real_submitted_local_prices
end F5Caps2833.Occupancy.Replay
end
