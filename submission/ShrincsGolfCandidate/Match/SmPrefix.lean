import ShrincsGolfCandidate.Match.SmHistory

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

structure Valid (sd : List GoodDigest) (xs : List Check) : Prop where
  consistent : Consistent xs
  groups : ∀ i, (states sd xs i).Valid

theorem valid_nil (sd : List GoodDigest) : Valid sd [] := by
  refine ⟨fun _ h => (List.not_mem_nil h).elim, fun i => ?_⟩
  rw [states_nil]
  exact GroupState.valid_init.disclose (Finset.empty_subset _)

theorem disc_mono {sd sd' : List GoodDigest} (h : ∀ g ∈ sd, g ∈ sd') (i : Key) :
    (key i).disc sd ⊆ (key i).disc sd' := by
  intro u hu
  simp only [MergeKeyR1.disc, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact PkJ.disclosed_mono h (fun _ _ h => h) _ hu

theorem Valid.reveal {sd sd' : List GoodDigest} {xs : List Check}
    (hv : Valid sd xs) (h : ∀ g ∈ sd, g ∈ sd') : Valid sd' xs :=
  ⟨hv.consistent, fun i => (hv.groups i).disclose (disc_mono h i)⟩

theorem Valid.cons {sd : List GoodDigest} {xs : List Check} (hv : Valid sd xs)
    (sw : Words) {q : Query} (hf : ¬ ∃ c ∈ xs, c.2.2.1 = q) (y : BitVec 256) :
    Valid sd ((sd,sw,q,y)::xs) := by
  constructor
  · intro c hc d hd e
    rcases List.mem_cons.mp hc with rfl | hc <;> rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · exact (hf ⟨d,hd,e.symm⟩).elim
    · exact (hf ⟨c,hc,e⟩).elim
    · exact hv.consistent c hc d hd e
  · intro j
    by_cases hp : Physical q
    · obtain ⟨i,v,rfl⟩ := hp
      rw [states_cons]
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact (hv.groups i).query v y
      · rw [Function.update_of_ne hj]; exact hv.groups j
    · rw [states_plain _ _ _ hp]; exact hv.groups j

theorem record_fresh (st : DetSt) (W : CWords) {q : Query} (hd : hMsgFrameM q = none)
    (hm : memo st q = none) (y : BitVec 256) :
    st.record W q y = { st with checks := (st.sd,st.sw W,q,y)::st.checks } := by
  unfold DetSt.record
  rw [hd]; exact if_neg (memo_none hm)

theorem record_shared (st : DetSt) (W : CWords) (i : Key) (v : RawLane)
    (hd : hMsgFrameM (addr i v) = none) (hm : memo st (addr i v) = none) (y : BitVec 256) :
    let post := st.record W (addr i v) y
    let old := states st.sd st.checks
    (old i).ans v = none ∧ states post.sd post.checks =
      Function.update old i ((old i).query v y) := by
  rw [record_fresh st W hd hm]
  exact ⟨hm, states_cons ..⟩

theorem record_memo (st : DetSt) (W : CWords) {q : Query} (hd : hMsgFrameM q = none)
    {z : BitVec 256} (hm : memo st q = some z) (y : BitVec 256) : st.record W q y = st := by
  obtain ⟨c,hc,e,-⟩ := memo_some hm
  unfold DetSt.record
  rw [hd]; exact if_pos ⟨c,hc,e⟩

theorem call_open (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) (y : BitVec 256)
    (ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q = some y) :
    detCall w raw st q = pure (y,st) := by rw [detCall, ho]

theorem Valid.record {st : DetSt} (hv : Valid st.sd st.checks) (W : CWords)
    (q : Query) (y : BitVec 256) :
    Valid (st.record W q y).sd (st.record W q y).checks := by
  cases hd : hMsgFrameM q with
  | some p => obtain ⟨r,m⟩ := p; rw [DetSt.record, hd]; exact hv
  | none =>
    cases hm : memo st q with
    | some z => rw [record_memo st W hd hm]; exact hv
    | none => rw [record_fresh st W hd hm]; exact hv.cons _ (memo_none hm) y

theorem addSig_sd (st : DetSt) (x : Signed) : ∀ g ∈ st.sd, g ∈ (st.addSig x).sd := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact List.mem_map.mpr ⟨a, (PkJ.addSig_mem st x a).mpr (.inr ha),rfl⟩

theorem states_addSig (st : DetSt) (x : Signed) (i : Key) :
    let a := states st.sd st.checks i
    let b := states (st.addSig x).sd (st.addSig x).checks i
    a.disc ⊆ b.disc ∧ b = a.disclose b.disc ∧ b.ans = a.ans ∧
      b.seenH = a.seenH ∧ b.credit = a.credit := by
  rw [PkJ.addSig_checks]
  exact ⟨disc_mono (addSig_sd st x) i,rfl,rfl,rfl,rfl⟩

theorem Valid.addSig {st : DetSt} (hv : Valid st.sd st.checks) (x : Signed) :
    Valid (st.addSig x).sd (st.addSig x).checks := by
  rw [PkJ.addSig_checks]
  exact hv.reveal (addSig_sd st x)

theorem Valid.sign {st : DetSt} (hv : Valid st.sd st.checks) (w : Plant)
    (raw : CtrTab) (m : Message) (o : Option (MRVal × GoodDigest)) :
    Valid (signDone w raw st m o).2.sd (signDone w raw st m o).2.checks := by
  rcases o with _ | ⟨r,g⟩
  · exact hv
  · exact hv.addSig (m,r,g)

end
end ShrincsGolfCandidate.J8.Shared
