import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvRouting
import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf OracleComp OracleSpec AssemblyGame AssemblyStatements Sites BlindRates Spec
open TapeDigest (DState)
open LayerDigest (LState)

set_option backward.isDefEq.respectTransparency false

private def Backs (cache : QueryCache HashSpec) (log : List Query) : Prop := ∀ q ∈ log, cache q ≠ none

private theorem afterInsert (cache : QueryCache HashSpec) (q : Query) (y : BitVec 256) {q' : Query}
    (h : q' = q ∨ cache q' ≠ none) : (cache.cacheQuery q y) q' ≠ none := by
  by_cases he : q' = q
  · subst q'; simp
  · rw [QueryCache.cacheQuery_of_ne _ _ he]; exact h.resolve_left he

private theorem afterProgram (points : ℕ → Query) (ys : List (BitVec 256)) (cache : QueryCache HashSpec)
    {q : Query} (h : cache q ≠ none) : TapeSearch.writeAt points ys cache q ≠ none := by
  induction ys generalizing points cache with
  | nil => exact h
  | cons y ys ih => exact ih _ _ (afterInsert _ _ _ (Or.inr h))

private theorem backsDigest (op : TapeDigest.Op) (d : DState) (h : Backs d.table d.probes)
    (z : TapeDigest.DigestSpec.Range op × DState) (hz : z ∈ support ((TapeDigest.digest nD op).run d)) :
    Backs z.2.table z.2.probes := by
  cases op with
  | request m =>
    rcases TapeDigest.requestStep_support hz with ⟨_, he⟩ | ⟨_, tr, _, _, he⟩ <;> rw [he]
    · exact h
    · exact fun q hq => afterProgram _ _ _ (h q hq)
  | probe q =>
    rcases TapeDigest.probeStep_support hz with ⟨hy, he⟩ | ⟨_, he⟩ <;> rw [he] <;> intro k hk
    · rcases List.mem_cons.mp hk with rfl | hk
      · rw [hy]; exact Option.some_ne_none _
      · exact h _ hk
    · exact afterInsert _ _ _ ((List.mem_cons.mp hk).imp_right (h _))

private theorem backsEnsure {key : LayerDigest.LKey} {ls : LState} (h : Backs ls.table ls.probes)
    {z : TapeSearch.Transcript × LState} (hz : z ∈ support (LayerDigest.ensure nL key ls)) :
    Backs z.2.table z.2.probes := by
  intro q hq
  rw [(LayerDigest.ensure_spec z hz).2.2.1] at hq
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (h q hq)
  rw [LayerDigest.ensure_table_mono z hz q y hy]; exact Option.some_ne_none _

private theorem backsAnswer {q ko} {ls : LState} (h : Backs ls.table ls.probes)
    {z : BitVec 256 × LState} (hz : z ∈ support (LayerDigest.answer q ko ls)) : Backs z.2.table z.2.probes := by
  rcases LayerDigest.answer_support hz with ⟨hy, he⟩ | ⟨_, he⟩ <;> rw [he] <;> intro k hk
  · rcases List.mem_cons.mp hk with rfl | hk
    · rw [hy]; exact Option.some_ne_none _
    · exact h _ hk
  · exact afterInsert _ _ _ ((List.mem_cons.mp hk).imp_right (h _))

private theorem backsLayer (op : LayerDigest.LOp) (ls : LState) (h : Backs ls.table ls.probes)
    (z : LayerDigest.LayerSpec.Range op × LState) (hz : z ∈ support ((LayerDigest.layer nL op).run ls)) :
    Backs z.2.table z.2.probes := by
  cases op with
  | request k => exact backsEnsure h hz
  | probe q val =>
    rw [LayerDigest.layer_probe, LayerDigest.probeStep] at hz
    split at hz
    · exact backsAnswer h hz
    · rw [mem_support_bind_iff] at hz
      obtain ⟨mid, hm, hz⟩ := hz
      exact backsAnswer (backsEnsure h hm) hz

structure ProbeRows (w : CutOut × St7) : Prop where
  mdig : ∀ q ∈ w.1.2.filterMap probeOf, classOf q = some .mdig → w.2.2.table q ≠ none
  odig : ∀ q ∈ w.1.2.filterMap probeOf, classOf q = some .odig → w.2.1.2.table q ≠ none
  site : ∀ q ∈ w.1.2.filterMap probeOf, classOf q ≠ some .mdig → classOf q ≠ some .odig →
    q ∈ w.2.1.1.2.1.probes

/-- Every logged probe lies in its own table or site log, not just in the permutation of three logs. -/
theorem probeRows_of (perm : LogPerm) (routing : RoutingInv) (logged : HandlerLog)
    (a : Adversary sizes) (Q : ℕ) (t : List TapeDigest.Row) (g : Table sites.Site) (w : CutOut × St7)
    (hw : w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t))) : ProbeRows w := by
  obtain ⟨hs, hd, hl⟩ := routing a Q t g w hw
  have hb : Backs w.2.2.table w.2.2.probes ∧ Backs w.2.1.2.table w.2.1.2.probes := by
    apply TapeOrigin.run_invariant (H7 g) (fun st => Backs st.2.table st.2.probes ∧ Backs st.1.2.table st.1.2.probes)
      _ _ _ (by constructor <;> intro _ h <;> cases h) w hw
    intro op st h z hz
    rcases op with (op | op) | op
    · obtain ⟨_, _, rfl⟩ := AssemblyInv.siteView g op st z hz; exact h
    · obtain ⟨v, hv, rfl⟩ := AssemblyInv.layerView g op st z hz; exact ⟨h.1, backsLayer op _ h.2 v hv⟩
    · obtain ⟨v, hv, rfl⟩ := AssemblyInv.digestView g op st z hz; exact ⟨backsDigest op _ h.1 v hv, h.2⟩
  have splitLog (q : Query) (hq : q ∈ w.1.2.filterMap probeOf) := (perm a Q t g w hw).mem_iff.mp hq
  have dm (q : Query) (hq : q ∈ w.2.2.probes) : classOf q = some .mdig := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hb.1 q hq); exact hd q y hy
  have lm (q : Query) (hq : q ∈ w.2.1.2.probes) : classOf q = some .odig := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hb.2 q hq); exact hl q y hy
  constructor
  · intro q hq hc
    have h := splitLog q hq
    simp only [List.mem_append] at h
    rcases h with hk | hk | hk
    · exact ((hs q hk).1 hc).elim
    · have he := lm q hk; rw [hc] at he; cases he
    · exact hb.1 q hk
  · intro q hq hc
    have h := splitLog q hq
    simp only [List.mem_append] at h
    rcases h with hk | hk | hk
    · exact ((hs q hk).2 hc).elim
    · exact hb.2 q hk
    · have he := dm q hk; rw [hc] at he; cases he
  · intro q hq hmd hod
    have h := splitLog q hq
    simp only [List.mem_append] at h
    rw [logged _ _ t g w hw]
    exact h.resolve_right fun h' => h'.elim (fun hk => hod (lm q hk)) (fun hk => hmd (dm q hk))

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.probeRows_of
