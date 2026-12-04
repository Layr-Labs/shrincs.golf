import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestHistory
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDisclosedForest
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointPublicRun
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDiscloseScope

namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore PublicSign
set_option maxHeartbeats 350000
set_option maxRecDepth 7000
variable {I J : Type}

abbrev asPast (xs : List SampleTape.Fields) : Fin xs.length→SampleTape.Fields := xs.get

theorem includes_cons (xs : List SampleTape.Fields) (t : SampleTape.Fields) :
    LowerSecurity.HistoryIncludes (asPast xs) (asPast (t::xs)) := fun i=>⟨i.succ,rfl⟩

theorem current_cons (xs : List SampleTape.Fields) (t : SampleTape.Fields) : ∃i,asPast (t::xs) i=t := ⟨0,rfl⟩

noncomputable def deltaLower (old : I→SampleTape.Fields) (next : J→SampleTape.Fields) : List Site :=
  (scopeSites (fun d=>LowerSecurity.Visible next d ∧ ¬LowerSecurity.Visible old d)).map Sum.inl

noncomputable def stored (g : Table Site) (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) : Record Site :=
  exposedValues g (Scope past hist)

theorem stored_at (g : Table Site) (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) (d : Site)
    (yes : Scope past hist d) : stored g past hist d=some (g d) := by classical simp [stored,exposedValues,yes]
theorem stored_sync (g : Table Site) (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) :
    Synchronized past hist (stored g past hist) := by
  classical
  intro d;by_cases yes:Scope past hist d <;> simp [stored,exposedValues,yes]

theorem sound_snapshot (g : Table Site) (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) (r : Record Site)
    (sounds : Sound g r) (sync : Synchronized past hist r) : r=stored g past hist := by
  classical
  funext d
  cases eq:r d with
  | none=>simp only [stored,exposedValues,if_neg ((sync d).mp eq)]
  | some y=>
    have vis:Scope past hist d:=by
      by_contra no;have:=((sync d).mpr no);rw [eq] at this;cases this
    exact (congrArg some (sounds _ _ eq)).trans (stored_at g past hist d vis).symm

theorem delta_lower (g : Table Site) (old : I→SampleTape.Fields) (next : J→SampleTape.Fields)
    (inc : LowerSecurity.HistoryIncludes old next) (hist : List UpperSecurity.Issued) :
    filled g (stored g old hist) (deltaLower old next)=stored g next hist := by
  classical
  funext d
  rw [filled_at]
  cases d with
  | inl l=>
    have known : (Sum.inl l : Site)∈deltaLower old next ↔ LowerSecurity.Visible next l ∧ ¬LowerSecurity.Visible old l := by
      simp [deltaLower,in_scope]
    by_cases existsOld:LowerSecurity.Visible old l
    · have existsNext:=LowerSecurity.visible_mono old next inc l existsOld
      rw [if_neg (by simp [known,existsOld])]
      exact (stored_at g old hist (.inl l) existsOld).trans (stored_at g next hist (.inl l) existsNext).symm
    · by_cases added:LowerSecurity.Visible next l
      · rw [if_pos (known.mpr ⟨added,existsOld⟩)]
        exact (stored_at g next hist (.inl l) added).symm
      · have none : (Sum.inl l : Site)∉deltaLower old next:=fun m=>added (known.mp m).1
        simp only [if_neg none,stored,exposedValues]
        change (if LowerSecurity.Visible old l then _ else _)=if LowerSecurity.Visible next l then _ else _
        simp [existsOld,added]
  | inr u=>
    have no : (Sum.inr u : Site)∉deltaLower old next:=by simp [deltaLower]
    rw [if_neg no]
    rfl

noncomputable def openForest (old : I→SampleTape.Fields) (next : J→SampleTape.Fields) (t : SampleTape.Fields)
    (r : Record Site) : OracleComp (Blind Site) ((Node129×List Node129)×Record Site) := do
  let seen←discloseAll (deltaLower old next) r
  return (LowerSecurity.recordForest (fun d=>seen (.inl d)) t,seen)

private theorem record_role (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (next : J→SampleTape.Fields) (hist : List UpperSecurity.Issued) (t : SampleTape.Fields) (issued : ∃i,next i=t) :
    LowerSecurity.recordForest (fun d=>stored (jointLow l u) next hist (.inl d)) t=
      run (hybrid (Frames.seed sk) l u base) (forestSign sk t) := by
  rw [hybrid_lower]
  apply LowerSecurity.issued_role l _ sk next t issued
  intro s v;exact stored_at _ next hist (.inl s) v

/-- On the joint fixed monitor this adds only new lower labels, preserves the upper table,
and returns the exact literal 60-slot forest and its authentication root. -/
theorem openForest_fixed (l : LowerWords) (u : UpperWords) (base residual : Hash) (sk : SecretKey)
    (old : I→SampleTape.Fields) (next : J→SampleTape.Fields) (inc : LowerSecurity.HistoryIncludes old next)
    (hist : List UpperSecurity.Issued) (t : SampleTape.Fields) (issued : ∃i,next i=t)
    (r : Record Site) (sound : Sound (jointLow l u) r) (sync : Synchronized old hist r) (bad : Bool) :
    let newRec:=stored (jointLow l u) next hist
    (simulateQ (fixedMonitor (jointLow l u) residual) (openForest old next t r)).run (r,bad)=
      pure ((run (hybrid (Frames.seed sk) l u base) (forestSign sk t),newRec),newRec,bad) := by
  rw [sound_snapshot (jointLow l u) old hist r sound sync]
  simp only [openForest,simulateQ_bind,StateT.run_bind,discloseAll_fixed,pure_bind,simulateQ_pure,StateT.run_pure,
      delta_lower (jointLow l u) old next inc hist,record_role l u base sk next hist t issued]

theorem openForest_bill (g : Table Site) (old : I→SampleTape.Fields) (next : J→SampleTape.Fields)
    (t : SampleTape.Fields) (r : Record Site) :
    let newRec:=filled g r (deltaLower old next)
    billed g (openForest old next t r)=pure ((LowerSecurity.recordForest (fun d=>newRec (.inl d)) t,newRec),0) := by
  simp only [openForest,billed_bind,discloseAll_bill,pure_bind,billed_pure]
  rfl

theorem after_release (g : Table Site) (residual : Hash) (next : J→SampleTape.Fields) (hist : List UpperSecurity.Issued)
    (s : State Site) (coh : Coherent registered g residual s) :
    Coherent registered g residual {s with seen:=stored g next hist} ∧ Synchronized next hist (stored g next hist) :=
  ⟨⟨scope_sound g _,coh.cache,coh.separated⟩,stored_sync g next hist⟩

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.openForest_fixed
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.openForest_bill
