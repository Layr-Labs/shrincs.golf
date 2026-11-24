import ShrincsGolfCandidate.ShrincsSecurityBlindFixed
import ShrincsGolfCandidate.ShrincsSecurityFinalTable
import ShrincsGolfCandidate.ShrincsSecurityExposureVerifier
/-! Exact query records, cache origins, verifier observations and invariant preservation on successful blind public calls. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindProbe
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityBlindExposure ShrincsSecurityBlindFixed
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHonestSplit (Answer)
open ShrincsSecurityShadowRead (watch)
open ShrincsSecurityRowCache (CacheOK Tape)
open ShrincsSecurityBlindHandler (Valid Ghost visible)
open ShrincsSecurityBlindDisclosure (Within)
open ShrincsSecurityLabelPolicy (Allowed)
open ShrincsSecurityFinalTable (rows root values stamped oracle)
open ShrincsSecuritySigningRows (positions)
open ShrincsSecurityExposureVerifier (Observes)
open ShrincsSecurityDomainRates (tag)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
abbrev Inside (g : Half) (s : State) := Within (Allowed (positions (rows s)) (values g)) s.engine
abbrev OK (g : Half) (start : Tape) (s : State) := CacheOK (root g) start s.shadow.table s.shadow.tape (rows s) s.freshDigests
abbrev Hit (g hi : Half) (f : Answer) (logged : Bool) (q : Query) (s : State) (b : Bool) (z : (BitVec 256 × State) × Ghost) := z ∈ support (ShrincsSecurityBlindFixed.run g f (raw hi logged q s) s b)

theorem records (g hi : Half) (f : Answer) (logged : Bool) (q : Query) (s : State) (b : Bool) (z : (BitVec 256 × State) × Ghost) (h : Hit g hi f logged q s b z) :
    z.1.2.signed=s.signed ∧ z.1.2.probes=(if logged then q::s.probes else s.probes) ∧ z.1.2.freshDigests=(if logged && watch (.inl q) && (s.shadow.table (.inl q)).isNone then (q,z.1.1)::s.freshDigests else s.freshDigests) := by
  cases hw : watch (.inl q) <;> cases hc : s.shadow.table (.inl q) <;> cases logged <;>
    simp only [Hit,ShrincsSecurityBlindFixed.run,raw,hw,hc,Bool.false_eq_true,eq_self,↓reduceIte,Option.isNone_some,Option.isNone_none,Bool.and_false,Bool.and_true,Bool.false_and,Bool.true_and,simulateQ_bind,StateT.run_bind,mem_support_bind_iff,simulateQ_pure,StateT.run_pure,mem_support_pure_iff] at h ⊢
  all_goals first | obtain ⟨_,_,rfl⟩ := h; exact ⟨rfl,rfl,rfl⟩ | subst z; exact ⟨rfl,rfl,rfl⟩

theorem probes (g hi : Half) (f : Answer) (q : Query) (s : State) (b : Bool) (z : (BitVec 256 × State) × Ghost) (h : Hit g hi f true q s b z) :
    z.1.2.signed=s.signed ∧ z.1.2.probes=q::s.probes := ⟨(records _ _ _ _ _ _ _ _ h).1,(records _ _ _ _ _ _ _ _ h).2.1⟩

theorem inside (g hi : Half) (f : Answer) (q : Query) (s : State) (b : Bool) (z : (BitVec 256 × State) × Ghost) (h : Hit g hi f true q s b z) (hs : Inside g s) : Inside g z.1.2 := by
  have same : rows z.1.2=rows s := congrArg (List.map _) (probes _ _ _ _ _ _ _ h).1
  unfold Inside; rw [same]
  have hab : z.1 ∈ support (raw hi true q s) := by
    apply support_simulateQ_run'_subset (ShrincsSecurityBlindHandler.fixed g (baseHash f)) _ (s.engine.seen,b); rw [StateT.run'_eq,support_map]; exact ⟨z,h,rfl⟩
  cases hw : watch (.inl q) <;> cases hc : s.shadow.table (.inl q) <;>
    simp only [raw,hw,hc,Bool.false_eq_true,eq_self,↓reduceIte,mem_support_pure_iff,mem_support_bind_iff] at hab
  all_goals first
    | obtain ⟨w,hr,hz⟩ := hab; rw [show z.1.2.engine=w.2 from congrArg (fun z : BitVec 256 × State => z.2.engine) hz]; exact ShrincsSecurityBlindDisclosure.request_seen hi q s.engine hs (ShrincsSecurityLabelPolicy.closed _ _) w hr
    | rw [show z.1.2.engine=s.engine from congrArg (fun z : BitVec 256 × State => z.2.engine) hab]; exact hs

private theorem putSame (f : Answer) (s t : State) (q : Query) (hw : watch (.inl q)=true) (hc : s.shadow.table (.inl q)=none)
    (tab : t.shadow.table=s.shadow.table.cacheQuery (.inl q) (f (.inl q))) : stamped f t=stamped f s := by
  funext a; by_cases same : a=.inl q
  · subst a; simp [stamped,hw,tab,hc]
  · simp [stamped,tab,QueryCache.cacheQuery_of_ne _ _ same]

theorem values_eq (g hi : Half) (f : Answer) (q : Query) (s : State) (b : Bool) (z : (BitVec 256 × State) × Ghost)
    (v : Valid g (baseHash f) s.engine) (h : Hit g hi f true q s b z) (safe : z.2.2=false) :
    z.1.1=stamped (warm g hi f) s (.inl q) ∧ stamped (warm g hi f) z.1.2=stamped (warm g hi f) s := by
  have law := (raw_good _ _ _ true q s b v z h safe).2.1
  cases hw : watch (.inl q) <;> cases hc : s.shadow.table (.inl q) <;>
    simp only [ShrincsSecurityBlindFixed.read,hw,hc,Bool.false_eq_true,eq_self,↓reduceIte,Prod.mk.injEq] at law
  all_goals refine ⟨by simpa [stamped,hw,hc] using law.1,?_⟩
  all_goals first | exact putSame _ _ _ _ hw hc law.2 | funext i; simp [stamped,law.2]

theorem cache (g hi : Half) (f : Answer) (start : Tape) (q : Query) (s : State) (b : Bool) (z : (BitVec 256 × State) × Ghost)
    (v : Valid g (baseHash f) s.engine) (h : Hit g hi f true q s b z) (safe : z.2.2=false) (ok : OK g start s) : OK g start z.1.2 := by
  have e := raw_good _ _ _ true q s b v z h safe
  have law := e.2.1
  obtain ⟨hs,_,hf⟩ := records _ _ _ true q s b z h
  have hr : rows z.1.2=rows s := congrArg (List.map _) hs
  unfold OK; rw [e.2.2.1,hr,hf]
  cases hw : watch (.inl q) <;> cases hc : s.shadow.table (.inl q) <;>
    simp only [ShrincsSecurityBlindFixed.read,hw,hc,Bool.false_eq_true,eq_self,↓reduceIte,Prod.mk.injEq,Option.isNone_none,Option.isNone_some,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false] at law ⊢
  all_goals rw [law.2]; first | exact ok | rw [law.1]; exact ShrincsSecurityRowCache.publicRead ok q _ hc

private theorem inspected (g hi : Half) (f : Answer) (q : Query) (s : State) (b : Bool) (z : (BitVec 256 × State) × Ghost)
    (valid : Valid g (baseHash f) s.engine) (h : Hit g hi f true q s b z) (safe : z.2.2=false) (v : ShrincsSecurityHashSites.Site) (xs : List ShrincsSha2.Node)
    (frame : ShrincsSecurityBlindPayload.frame q=some (v,xs)) (value : z.1.1.extractLsb' 0 128=g (.inr v)) : ShrincsSecurityBlindPayload.inspect (visible s.engine) (ShrincsSecurityHashSites.inputs v) xs=.known := by
  have notwatch : watch (.inl q)=false := (ShrincsSecurityBlindPayload.frame_sound frame) ▸ ShrincsSecurityShadowRead.public_site _
  simp only [Hit,ShrincsSecurityBlindFixed.run,raw,notwatch,Bool.false_eq_true,if_false,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,mem_support_bind_iff,mem_support_pure_iff] at h
  obtain ⟨w,hw,rfl⟩ := h; exact (ShrincsSecurityBlindHandler.step valid b w hw safe).2.2.2.2 v xs frame value

theorem observes (g hi : Half) (f : Answer) (q : Query) (s : State) (b : Bool) (z : (BitVec 256 × State) × Ghost)
    (valid : Valid g (baseHash f) s.engine) (h : Hit g hi f true q s b z) (safe : z.2.2=false) (ins : Inside g s) : Observes (oracle (warm g hi f) s) 0 (rows s) q := by
  let w := warm g hi f
  let H := oracle w s
  have installed := ShrincsSecurityFinalTable.install (ShrincsSecurityHonestLabels.warmed g hi f) s
  have table : ShrincsSecurityLabelFields.Read H 0=values g := ShrincsSecurityInstalledSignature.read_eq installed
  intro v xs qeq loweq
  have wire : q=ShrincsSecurityCandidateTargets.wire (ShrincsSecurityHashSites.coordinate v xs) := qeq.trans (ShrincsSecurityGoodVerifier.frame_wire H v xs)
  have tag0 : tag q=0 := wire ▸ ShrincsSecurityDomainRates.target_tag _
  have hv : z.1.1=H q := (values_eq g hi f q s b z valid h safe).1.trans (ShrincsSecurityFinalTable.raw_value w s q (by omega)).symm
  rw [table]; refine ⟨s.engine,ins,?_,?_⟩
  · exact ShrincsSecurityBlindHandler.sound valid
      |> fun h => (show ShrincsSecurityBlindPayload.truth (ShrincsSecurityBlindHandler.Secret g) (ShrincsSecurityBlindHandler.RowsOf g hi)=values g from funext (ShrincsSecurityBlindHandler.truth_eq g hi)) ▸ h
  · apply inspected g hi f q s b z valid h safe v xs (wire ▸ ShrincsSecurityBlindPayload.frame_wire v xs)
    have eq := (congrArg (@ShrincsBytes.pack 16) loweq).trans (congrArg (@ShrincsBytes.pack 16) (ShrincsSecurityHonestLabels.public_labels installed v))
    simpa only [ShrincsSecurityHashSites.low,ShrincsBytes.pack_unpack,hv] using eq
end ShrincsGolfCandidate.ShrincsSecurityBlindProbe
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindProbe.observes
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindProbe.cache
