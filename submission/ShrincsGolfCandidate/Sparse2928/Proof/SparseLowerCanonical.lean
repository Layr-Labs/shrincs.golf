import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerIdentity
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SecCodec V3.SparseBlindGame
open UpperSecurity (full_matched narrow_matched)
set_option maxHeartbeats 850000
set_option maxRecDepth 8500
variable {I : Type}

def GateID.fill (w : V3.BlindCore.Table Site) : GateID → Physical
  | .step r t i j k=>.step r t i j k (decodeNode129 (w (chainAt r t i j k)))
  | .terminal t i=>.terminal t i (decodeNode129 (w (endpoint .terminal t i (Fin.last terminalShape.depth))))
  | .middle s p o i=>let t:=domain p o
    .middle s p o i (decodeNode129 (w (endpoint (.middle s) t i (Fin.last middleShape.depth))))
      (decodeNode129 (w (.localTree s.succ (domain p (o.shift i)) 0 0)))
  | .localTree r t p j=>.localTree r t p j
      (decodeNode129 (w (endpoint r t (localLeft p) j.castSucc)))
      (decodeNode129 (w (endpoint r t (localRight p) j.castSucc)))
  | .outer p i j=>.outer p i j (decodeNode ((w (outerAt p (outerLeft i) j)).extractLsb' 0 128))
      (decodeNode ((w (outerAt p (outerRight i) j)).extractLsb' 0 128))

theorem Physical.eq_fill (g : Physical) (w : V3.BlindCore.Table Site) (matching : g.frame.Matches w) :
    g=g.ident.fill w := by
  cases g with
  | step r t i j k x=>exact congrArg (Physical.step r t i j k) (full_matched x _ (matching _ (List.mem_cons_self ..)))
  | terminal t i x=>exact congrArg (Physical.terminal t i) (full_matched x _ (matching _ (List.mem_cons_self ..)))
  | middle s p o i x y=>
    exact congrArg₂ (Physical.middle s p o i) (full_matched x _ (matching _ (List.mem_cons_self ..)))
      (full_matched y _ (matching _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
  | localTree r t p j x y=>
    exact congrArg₂ (Physical.localTree r t p j) (full_matched x _ (matching _ (List.mem_cons_self ..)))
      (full_matched y _ (matching _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
  | outer p i j x y=>
    exact congrArg₂ (Physical.outer p i j) (narrow_matched x _ (matching _ (List.mem_cons_self ..)))
      (narrow_matched y _ (matching _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))

theorem Physical.same_if_matched (a b : Physical) (w : V3.BlindCore.Table Site) (sa : a.frame.site=b.frame.site)
    (left : a.frame.Matches w) (right : b.frame.Matches w) : a=b := by
  have identity:=GateID.site_injective (a.ident_site.trans (sa.trans b.ident_site.symm))
  exact (a.eq_fill w left).trans ((congrArg (GateID.fill w) identity).trans (b.eq_fill w right).symm)

/-- A single finite-monitor hash call that remains unflagged can only hit its registered
output label via the canonical input. Each parent label must already be registered. -/
theorem guarded_request (w : V3.BlindCore.Table Site) (high : HighTable Site) (residual : Hash)
    (prior : I→SampleTape.Fields) (a : Physical) (valid : a.admissible)
    (s : State Site) (bad : Bool) (coh : Coherent monitorFrame w residual s) (sync : Synchronized prior s.seen)
    (out : (BitVec 256 × State Site) × (V3.BlindCore.Record Site × Bool))
    (step : out∈support ((simulateQ (V3.BlindCore.fixedMonitor w residual) (request monitorFrame high a.query s)).run (s.seen,bad)))
    (clear : out.2.2=false) (hit : OutputHit w a.query a.frame.site (reference monitorFrame w high residual a.query)) :
    a.query=(a.ident.fill w).query ∧ ∀p∈a.frame.inputs,Visible prior p.1 ∧ p.2.Matches (w p.1) := by
  obtain ⟨canonical,all⟩:=request_no_collision monitorFrame w high residual a.query (a.ident.fill w).query
    s bad coh a.frame (monitor_gate a valid) (fun m=>congrArg Physical.query (a.eq_fill w m)) out step clear hit
  refine ⟨canonical,?_⟩
  intro p mem
  obtain ⟨v,val,matched⟩:=all p mem
  have ground:=coh.seen _ _ val
  refine ⟨?_,ground ▸ matched⟩
  by_contra no
  have none:=(sync _).mpr no
  rw [val] at none
  contradiction
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.guarded_request
