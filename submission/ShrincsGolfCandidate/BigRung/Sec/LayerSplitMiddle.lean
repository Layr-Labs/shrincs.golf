import ShrincsGolfCandidate.BigRung.Sec.LayerStatements

namespace ShrincsGolfCandidate.BigRung.Sec.LayerSplit

open OracleComp OracleSpec OracleComp.EvalDist LayerDigest LayerPlain LayerStatements

set_option backward.isDefEq.respectTransparency false

theorem layerPlainMiddle : LayerPlainMiddle := by
  intro ι κ Base X S D n hb hx α P initial extra
  refine map_run_simulateQ_eq_of_query_map_eq_inv'
    ((hb.parallelStateT (layer n)).parallelStateT hx) ((hb.parallelStateT (plain n)).parallelStateT hx)
    (fun st : (S × LState) × D => LOrigin n st.1.2)
    (fun st : (S × LState) × D => ((st.1.1, st.1.2.table), st.2)) ?_ ?_ P
    ((initial, LState.init), extra) (lorigin_init n)
  · rintro (inner | outer) ⟨⟨base, side⟩, ext⟩ hstate out hout <;>
      simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map] at hout <;>
      obtain ⟨result, hresult, rfl⟩ := hout
    · exact layer_step n hb (LOrigin n) (lorigin_op n) inner (base, side) hstate result hresult
    · exact hstate
  · rintro ((baseOp | layerOp) | extraOp) ⟨⟨base, side⟩, ext⟩ hstate <;>
      simp only [QueryImpl.parallelStateT, StateT.run_mk, Functor.map_map]
    · rfl
    · rw [← layer_plain_op layerOp hstate, Functor.map_map]
      rfl
    · rfl

end ShrincsGolfCandidate.BigRung.Sec.LayerSplit

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerSplit.layerPlainMiddle
