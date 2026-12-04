import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerPlantedValues
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec
set_option maxHeartbeats 850000
set_option maxRecDepth 8500
noncomputable def seedBase (key : Node) (w : V3.SecPlanting.Words Site) (base : Hash) (q : Query) :=
  match pickPlant key q with
  | some (.seed l t i)=>w (.seed l t i)
  | _=>base q

theorem choose_spec (key : Node) (q : Query) (r : PlantRow) (chosen : pickPlant key q=some r) :
    r.query key=q ∧ r.admissible := by
  unfold pickPlant at chosen
  split at chosen
  next hit=>exact Option.some.inj chosen ▸ hit.choose_spec
  next=>cases chosen

theorem no_seed_gate (l : Rounds) (t : Word) (i : Fin 16) (key : Node) :
    monitorFrame (Frames.seedRequest key 1 l i 0 t)=none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro f hit
  obtain ⟨a,eq,_,_⟩:=monitor_spec _ _ hit
  have tag:some a.frame.site=some (.seed l t i) :=
    a.output.symm.trans ((congrArg decodeSite eq).trans (seed_site key l t i))
  cases a <;> cases tag

theorem plant_public (key : Node) (w : V3.SecPlanting.Words Site) (base : Hash) :
    plantRef key w base=reference monitorFrame (low w) (highTable w) (seedBase key w base) := by
  classical
  funext q
  cases chosen:pickPlant key q with
  | none=>
    have no:monitorFrame q=none:=by
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro f hf
      obtain ⟨gate,rfl,ok,_⟩:=monitor_spec q f hf
      have existsRow : ∃ r : PlantRow,r.query key=gate.query ∧ r.admissible := ⟨.gate gate,rfl,ok⟩
      simp only [pickPlant,dif_pos existsRow] at chosen
      contradiction
    simp only [plantRef,V3.SecBlindGame.reference,plantDecode,chosen,Option.map_none,reference,no,seedBase]
  | some row=>
    obtain ⟨eq,ok⟩:=choose_spec key q row chosen
    subst q
    cases row with
    | seed l t i=>
      have exactVal:=plant_at key w base (.seed l t i) ok (fun _ good=>by cases good)
      have absent : monitorFrame (PlantRow.query key (.seed l t i))=none:=no_seed_gate l t i key
      rw [exactVal,reference,absent]
      simp only [seedBase,chosen]
      rfl
    | gate a=>
      have which : monitorFrame (PlantRow.query key (.gate a))=some a.frame:=monitor_gate a ok
      rw [plantRef,V3.SecBlindGame.reference,plant_decode_row key (.gate a) ok,reference,which]
      change (if a.frame.Matches (low w) then _ else base a.query)=
        (if a.frame.Matches (low w) then _ else seedBase key w base a.query)
      have residual : seedBase key w base a.query=base a.query:=by unfold seedBase;change pickPlant key a.query=some (.gate a) at chosen;rw [chosen]
      rw [residual]
      rfl

end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.plant_public
