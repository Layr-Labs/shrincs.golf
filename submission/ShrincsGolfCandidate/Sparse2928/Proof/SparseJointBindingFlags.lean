import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointClip

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
set_option maxHeartbeats 340000
set_option maxRecDepth 6500

def matched (g : Table Site) (h : Hash) (rs : List Targeted) : Bool :=
  rs.any (fun t=>decide ((resolveTarget g t.2).Hit (h t.1)))

def restore {α : Type} (g : Table Site) (h : Hash) (extra : Bool) (z : (α×List Targeted)×Monitor) : α×Monitor :=
  (z.1.1,z.2.1,z.2.2 || extra || matched g h z.1.2)

def summary {α : Type} (g : Table Site) (h : Hash) (p : OracleComp (Blind Site) α) (s : Monitor) :=
  (simulateQ (BlindCore.monitor g) (clip h (book p))).run s

private theorem summary_step {α : Type} (g : Table Site) (h : Hash)
    (q : (Blind Site).Domain) (k : (Blind Site).Range q→OracleComp (Blind Site) α) (s : Monitor) :
    summary g h ((liftM ((Blind Site).query q) : OracleComp (Blind Site) _) >>= k) s=
      ((simulateQ (BlindCore.monitor g) (clipStep h q)).run s >>= fun x=>
        (fun z: (α×List Targeted)×Monitor=>((z.1.1,targetList q++z.1.2),z.2)) <$> summary g h (k x.1) x.2) := by
  rw [summary,book,construct_query_bind,clip_bind,clip_query,simulateQ_bind,StateT.run_bind]
  apply bind_congr
  rintro ⟨v,t⟩
  change (simulateQ (BlindCore.monitor g) (clip h ((fun z:α×List Targeted=>(z.1,targetList q++z.2)) <$> book (k v)))).run t=_
  simp only [clip,simulateQ_map,StateT.run_map,summary,Function.comp_def]

private theorem restore_none {α : Type} (g : Table Site) (h : Hash) (b : Bool) :
    (fun z:(α×List Targeted)×Monitor=>restore g h b ((z.1.1,[]++z.1.2),z.2))=restore g h b := rfl

private theorem restore_one {α : Type} (g : Table Site) (h : Hash) (b : Bool) (q : Query) (t : Target Site) :
    (fun z:(α×List Targeted)×Monitor=>restore g h b ((z.1.1,[(q,t)]++z.1.2),z.2))=
    restore g h (b||decide ((resolveTarget g t).Hit (h q))) := by
  funext z
  simp only [restore,matched,List.singleton_append,List.any_cons,Bool.or_assoc]

theorem full_flags {α : Type} (g : Table Site) (h : Hash) (p : OracleComp (Blind Site) α)
    (s : Record Site) (b extra : Bool) :
    (simulateQ (fixedMonitor g h) p).run (s,b||extra)=
      restore g h extra <$> summary g h p (s,b) := by
  induction p using OracleComp.inductionOn generalizing s b extra with
  | pure x=>simp [summary,book,clip_pure,restore,matched]
  | query_bind q k ih=>
    rw [run_simulateQ_query_bind,summary_step,map_bind]
    rcases q with (((n|rd)|(d|t))|⟨rd,t⟩)
    · simp only [clipStep,simulateQ_spec_query,BlindCore.monitor,fixedMonitor,records,StateT.run,
        bind_map_left,Functor.map_map,targetList,restore_none]
      apply bind_congr
      intro x;exact ih x s b extra
    · simp only [clipStep,simulateQ_pure,StateT.run_pure,fixedMonitor,StateT.run,pure_bind,
        Functor.map_map,targetList,restore_none]
      exact ih (h rd) s b extra
    · simp only [clipStep,simulateQ_spec_query,BlindCore.monitor,fixedMonitor,records,StateT.run,
        pure_bind,Functor.map_map,targetList,restore_none]
      exact ih (g d) (Function.update s d (some (g d))) b extra
    · simp only [clipStep,simulateQ_spec_query,BlindCore.monitor,fixedMonitor,records,StateT.run,
        pure_bind,Functor.map_map,targetList,restore_none]
      rw [show (b||extra||decide (t.Hit s g))=(b||decide (t.Hit s g)||extra) by
        simp only [Bool.or_right_comm]]
      exact ih () s (b||decide (t.Hit s g)) extra
    · simp only [clipStep,simulateQ_pure,StateT.run_pure,fixedMonitor,StateT.run,pure_bind,
        Functor.map_map,targetList,restore_one,Bool.or_assoc]
      exact ih (h rd) s b (extra||decide ((resolveTarget g t).Hit (h rd)))

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.full_flags
