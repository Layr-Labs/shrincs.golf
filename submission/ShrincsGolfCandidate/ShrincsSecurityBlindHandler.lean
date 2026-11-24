import ShrincsGolfCandidate.ShrincsSecurityCircuitLabels
import ShrincsGolfCandidate.ShrincsSecurityBlindRates
import ShrincsGolfCandidate.ShrincsSecurityDomainRates
/-! Single-step interpreter for public SHA2 requests and direct honest disclosures in the blinded circuit. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindHandler
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityHashSites ShrincsSecurityHashProgram ShrincsSecurityCircuitLabels
open ShrincsSecurityBlindPayload ShrincsSecurityBlindRates
open ShrincsSecurityHiddenInputs (Record)
open ShrincsSecurityCandidateTargets (wire)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev Program := OracleComp (Blind Source)
structure State where
  seen : Record Source
  cache : QueryCache HashSpec

def initial : State := ⟨fun _ => none, ∅⟩
def visible (st : State) : Seen := fun u => (st.seen u).map ShrincsBytes.unpack

def disclose (u : Source) (st : State) : Program (BitVec 128 × State) := do
  let y ← query (spec := Blind Source) (.inl (.inr (.inl u)))
  pure (y, {st with seen := Function.update st.seen u (some y)})

/-- A fresh, framed residual answer is tested once against its addressed label.
Repeats read that same recorded answer. Unframed requests have no planted target. -/
def residual (target : Option Site) (q : Query) (st : State) : Program (BitVec 256 × State) :=
  match st.cache q with
  | some y => pure (y,st)
  | none => do
      let y ← match target with
        | none => query (spec := Blind Source) (.inl (.inl (.inr q)))
        | some v => query (spec := Blind Source) (.inr (q,Sum.inr v))
      pure (y, {st with cache := st.cache.cacheQuery q y})

noncomputable def request (hi : Half) (q : Query) (st : State) : Program (BitVec 256 × State) :=
  match frame q with
  | none => residual none q st
  | some (v,xs) => match inspect (visible st) (inputs v) xs with
    | .known => do
        let (y,st') ← disclose (.inr v) st
        pure (ShrincsRawSecurity.splitAnswer.symm (y,hi (.inr v)),st')
    | .different => residual (some v) q st
    | .guess u x => do
        let _ ← query (spec := Blind Source) (.inl (.inr (.inr (u,ShrincsBytes.pack x))))
        residual (some v) q st

abbrev Ghost := Record Source × Bool

def fixed (g : Half) (base : Hash) : QueryImpl (Blind Source) (StateT Ghost ProbComp)
  | .inl (.inl (.inl n)) => fun s => (fun y => (y,s)) <$> query (spec := unifSpec) n
  | .inl (.inl (.inr q)) => fun s => pure (base q,s)
  | .inl (.inr (.inl u)) => fun (r,b) => pure (g u,Function.update r u (some (g u)),b)
  | .inl (.inr (.inr (u,x))) => fun (r,b) => pure ((),r,b || ((r u).isNone && decide (g u = x)))
  | .inr (q,u) => fun (r,b) => pure (base q,r,b || decide ((base q).extractLsb' 0 128 = g u))

def Secret (g : Half) : Secrets := fun u => ShrincsBytes.unpack (g (.inl u))
def RowsOf (g hi : Half) : Rows := fun v => ShrincsRawSecurity.splitAnswer.symm (g (.inr v), hi (.inr v))

theorem truth_eq (g hi : Half) (u : Source) : truth (Secret g) (RowsOf g hi) u = ShrincsBytes.unpack (g u) := by
  cases u with
  | inl s => rfl
  | inr v =>
    apply congrArg ShrincsBytes.unpack
    exact congrArg Prod.fst (ShrincsRawSecurity.splitAnswer.apply_symm_apply (g (.inr v), hi (.inr v)))

structure Valid (g : Half) (base : Hash) (st : State) : Prop where
  seen : ∀ u y, st.seen u = some y → g u = y
  cache : ∀ q y, st.cache q = some y → base q = y
  distinct : ∀ v xs y, st.cache (wire (coordinate v xs)) = some y → y.extractLsb' 0 128 ≠ g (.inr v)

theorem initial_valid (g : Half) (base : Hash) : Valid g base initial := ⟨by simp [initial],by simp [initial],by simp [initial]⟩

theorem sound {g hi : Half} {base : Hash} {st : State} (h : Valid g base st) : Sound (truth (Secret g) (RowsOf g hi)) (visible st) := by
  intro u y hy
  rcases Option.map_eq_some_iff.mp hy with ⟨z,hz,rfl⟩
  rw [truth_eq,h.seen u z hz]

private theorem reveal_valid {g : Half} {base : Hash} {st : State} (u : Source) (h : Valid g base st) :
    Valid g base {st with seen := Function.update st.seen u (some (g u))} := by
  refine ⟨?_,h.cache,h.distinct⟩
  intro w y hy
  by_cases e : w = u
  · subst w; simp_all
  · exact h.seen _ _ (by simpa [Function.update_of_ne e] using hy)

private theorem store_valid {g : Half} {base : Hash} {st : State} {q : Query} (h : Valid g base st)
    (hd : ∀ v xs, wire (coordinate v xs) = q → (base q).extractLsb' 0 128 ≠ g (.inr v)) :
    Valid g base {st with cache := st.cache.cacheQuery q (base q)} := by
  refine ⟨h.seen,?_,?_⟩
  · intro w y hy
    by_cases e : w = q
    · subst w; simpa using hy
    · exact h.cache _ _ (by simpa [QueryCache.cacheQuery_of_ne _ _ e] using hy)
  · intro v xs y hy
    by_cases e : wire (coordinate v xs) = q
    · rw [e] at hy; have eq : base q = y := by simpa using hy
      exact eq ▸ hd v xs e
    · exact h.distinct _ _ _ (by simpa [QueryCache.cacheQuery_of_ne _ _ e] using hy)

private theorem addressed {q : Query} {v : Site} (e : (frame q).map Prod.fst = some v) : ∃ xs, wire (coordinate v xs) = q := by
  rcases Option.map_eq_some_iff.mp e with ⟨⟨u,xs⟩,hc,hu⟩
  change u = v at hu; subst u; exact ⟨xs,frame_sound hc⟩

/-- Every successful residual step returns the shared base response, keeps
both records consistent and excludes a second preimage at its own address. -/
theorem residual_ok {g : Half} {base : Hash} {st : State} {q : Query} {tgt : Option Site}
    (ht : (frame q).map Prod.fst = tgt) (h : Valid g base st) (b : Bool) :
    ∀ out ∈ support ((simulateQ (fixed g base) (residual tgt q st)).run (st.seen,b)), out.2.2 = false →
      b = false ∧ out.1.1 = base q ∧ out.2.1 = out.1.2.seen ∧ Valid g base out.1.2 ∧
        ∀ v, tgt = some v → out.1.1.extractLsb' 0 128 ≠ g (.inr v) := by
  cases hc : st.cache q with
  | some y =>
    simp only [residual,hc,simulateQ_pure,StateT.run_pure,mem_support_pure_iff,forall_eq]
    intro hb
    refine ⟨hb,(h.cache _ _ hc).symm,by trivial,h,?_⟩
    intro v hv
    obtain ⟨xs,eq⟩ := addressed (ht.trans hv)
    exact h.distinct v xs y (eq.symm ▸ hc)
  | none =>
    cases tgt with
    | none =>
      simp only [residual,hc,simulateQ_bind,simulateQ_HasQuery_query,simulateQ_pure,StateT.run_bind,StateT.run_pure]
      simp only [fixed,StateT.run,pure_bind,mem_support_pure_iff,forall_eq]
      intro hb
      refine ⟨hb,by trivial,by trivial,store_valid h ?_,by simp⟩
      intro v xs e
      have hsome := (congrArg frame e).symm.trans (frame_wire v xs)
      rw [hsome] at ht; contradiction
    | some v =>
      simp only [residual,hc,simulateQ_bind,simulateQ_HasQuery_query,simulateQ_pure,StateT.run_bind,StateT.run_pure]
      simp only [fixed,StateT.run,pure_bind,mem_support_pure_iff,forall_eq]
      intro hb
      have hf := Bool.or_eq_false_iff.mp hb
      have hne : (base q).extractLsb' 0 128 ≠ g (.inr v) := of_decide_eq_false hf.2
      refine ⟨hf.1,by trivial,by trivial,store_valid h ?_,?_⟩
      · intro w xs e
        have hsome := (congrArg frame e).symm.trans (frame_wire w xs)
        rw [hsome] at ht
        change some w = some v at ht
        rw [Option.some.inj ht]; exact hne
      · intro w eq; exact Option.some.inj eq ▸ hne

/-- A good public step agrees with the planted honest oracle. A returned target
value at a framed address requires that all its canonical parents were disclosed. -/
theorem step {g hi : Half} {base : Hash} {st : State} {q : Query} (h : Valid g base st) (b : Bool) :
    ∀ out ∈ support ((simulateQ (fixed g base) (request hi q st)).run (st.seen,b)), out.2.2 = false →
      b = false ∧ out.1.1 = ShrincsSecurityHashCircuit.overlay base (Secret g) (RowsOf g hi) q ∧
      out.2.1 = out.1.2.seen ∧ Valid g base out.1.2 ∧ ∀ v xs, frame q = some (v,xs) →
        out.1.1.extractLsb' 0 128 = g (.inr v) → inspect (visible st) (inputs v) xs = .known := by
  rw [←ShrincsSecurityCircuitCache.overlay]
  cases hf : frame q with
  | none =>
    simp only [request,hf]
    have empty : ShrincsSecurityCircuitCache.lookup (Secret g) (RowsOf g hi) q = none := by
      cases he : ShrincsSecurityCircuitCache.lookup (Secret g) (RowsOf g hi) q with
      | none => rfl
      | some y =>
        obtain ⟨v,eq,_⟩ := ShrincsSecurityCircuitCache.lookup_sound (Secret g) (RowsOf g hi) he
        rw [←eq,frame_wire] at hf; contradiction
    rw [empty]; simp only [Option.getD_none]
    intro out ho hb
    have z := residual_ok (by simp [hf] : (frame q).map Prod.fst = none) h b out ho hb
    exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,by simp⟩
  | some pair =>
    obtain ⟨v,xs⟩ := pair
    have eq := frame_sound hf
    have tgt : (frame q).map Prod.fst = some v := by simp [hf]
    have hc := hidden (Secret g) (RowsOf g hi) (visible st) (sound h) v xs
    rw [eq] at hc
    simp only [request,hf]
    cases he : inspect (visible st) (inputs v) xs with
    | known =>
      rw [he] at hc; rw [hc]; simp only [Option.getD_some]
      simp only [disclose,bind_assoc,pure_bind,simulateQ_bind,simulateQ_HasQuery_query,simulateQ_pure,
        StateT.run_bind,StateT.run_pure]
      simp only [fixed,StateT.run,pure_bind,mem_support_pure_iff,forall_eq]
      intro hb; exact ⟨hb,by rfl,by trivial,reveal_valid _ h,by rintro _ _ e _; cases e; exact he⟩
    | different =>
      rw [he] at hc; rw [hc]; simp only [Option.getD_none]
      intro out ho hb
      have z := residual_ok tgt h b out ho hb
      exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,by rintro _ _ e hv; cases e; exact (z.2.2.2.2 _ rfl hv).elim⟩
    | guess u x =>
      rw [he] at hc
      have hu : st.seen u = none := by simpa [visible] using hc.1
      simp only [simulateQ_bind,simulateQ_HasQuery_query,StateT.run_bind]
      simp only [fixed,StateT.run,pure_bind,hu,Option.isNone_none,Bool.true_and]
      intro out ho hb
      have z := residual_ok tgt h (b || decide (g u = ShrincsBytes.pack x)) out ho hb
      have hh := Bool.or_eq_false_iff.mp z.1
      have ne : x ≠ truth (Secret g) (RowsOf g hi) u := by
        intro e
        rw [truth_eq] at e
        exact of_decide_eq_false hh.2 (by rw [e,ShrincsBytes.pack_unpack])
      rw [hc.2 ne]; simp only [Option.getD_none]
      exact ⟨hh.1,z.2.1,z.2.2.1,z.2.2.2.1,by rintro _ _ e hv; cases e; exact (z.2.2.2.2 _ rfl hv).elim⟩

end ShrincsGolfCandidate.ShrincsSecurityBlindHandler
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindHandler.step
