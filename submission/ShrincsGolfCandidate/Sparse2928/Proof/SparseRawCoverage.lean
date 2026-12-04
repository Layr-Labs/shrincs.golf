import ShrincsGolfCandidate.Sparse2928.Proof.SparseUniformPayload
import ShrincsGolfCandidate.Sparse2928.Proof.SparseRegisteredLifetime
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
attribute [local instance] Classical.decEq Classical.propDecidable
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

theorem filter_routes {I : Type*} [Fintype I] (p : I→Position) (a : I→Payload) (pos : Position) (t : Payload) :
    let U:=Finset.univ.filter (fun i=>p i=pos)
    registeredRoute (fun i=>withPos (p i) (a i)) (withPos pos t) ↔
      registeredRoute (fun i:U=>withPos pos (a i.val)) (withPos pos t) := by
  intro U
  have h (i : ↥U) : p i.val=pos := (Finset.mem_filter.mp i.property).2
  rw [reduced_route,reduced_route]
  constructor
  · rintro ⟨m,z⟩
    constructor
    · intro s j;obtain ⟨i,hp,ha,hb⟩:=m s j
      change p i=pos at hp
      refine ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩,rfl,?_,?_⟩ <;> simpa only [hp] using ‹_›
    · intro j;obtain ⟨i,hp,ha,hb⟩:=z j
      change p i=pos at hp
      refine ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩,rfl,?_,?_⟩ <;> simpa only [hp] using ‹_›
  · rintro ⟨m,z⟩
    constructor
    · intro s j;obtain ⟨i,_,ha,hb⟩:=m s j
      refine ⟨i.val,h i,?_,?_⟩ <;> simpa only [h i] using ‹_›
    · intro j;obtain ⟨i,_,ha,hb⟩:=z j
      refine ⟨i.val,h i,?_,?_⟩ <;> simpa only [h i] using ‹_›

/-- Literal prior positions, literal parsed accepted target and prior payloads,
and exact addressed registration without any prior occupancy side information. -/
noncomputable def rawCoverage (pos : Position) :=
  umean Payload fun target=>umean (Fin life→Fields) fun past=>if registeredRoute past (withPos pos target) then (1:ℚ) else 0

theorem generic_history {I : Type*} [Fintype I] (pos : Position) :
    (umean Payload fun target=>umean (I→Fields) fun past=>if registeredRoute past (withPos pos target) then (1:ℚ) else 0)=
      umean (I→Position) (fun p=>namedBody (I:=Finset.univ.filter (fun i=>p i=pos)) pos) := by
  let F := fun (t : Payload) (p : I→Position) (a : I→Payload)=>
    if registeredRoute (fun i=>withPos (p i) (a i)) (withPos pos t) then (1:ℚ) else 0
  have sep (t : Payload) : umean (I→Fields) (fun past=>if registeredRoute past (withPos pos t) then (1:ℚ) else 0)=
      umean (I→Position) (fun p=>umean (I→Payload) (F t p)) :=
    arrows (I:=I) (A:=Position) (B:=Payload) (fun past=>if registeredRoute past (withPos pos t) then (1:ℚ) else 0)
  simp_rw [sep]
  rw [exchange]
  apply congrArg (umean (I→Position));funext p
  rw [←uniform_named]
  unfold uniformCoverage joint
  apply congrArg (umean Payload);funext t
  let U:=Finset.univ.filter (fun i=>p i=pos)
  apply restricted_mean (Y:=Payload) U _ _;intro a
  exact if_congr (filter_routes p a pos t) rfl rfl

attribute [local irreducible] life posSize namedBody registeredRoute

theorem raw_equals_physical (pos : Position) : rawCoverage pos=physicalCoverage pos := by
  unfold rawCoverage physicalCoverage
  have h:=generic_history (I:=Fin life) pos
  refine (umean_inst _ _ ?_).trans (h.trans (umean_inst _ _ ?_))
  · intro target;apply umean_inst;intro past;rfl
  · intro p
    have e : Finset.univ.filter (fun i=>p i=pos)=matchingAt p pos := by ext i;simp [matchingAt]
    rw [e]

theorem actual_registered_from_table (cert : TableCert) (forecast : Numeric.Forecast.Valid) (pos : Position) :
    ((DigestGate.copies:ℚ)*(DigestGate.radix DigestGate.layout)/(2^256:ℚ))*rawCoverage pos ≤ 1/(2^128:ℚ) := by
  rw [raw_equals_physical];exact registered_gate_2928_from_table cert forecast pos
end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.actual_registered_from_table
