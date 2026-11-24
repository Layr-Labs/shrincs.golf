import ShrincsGolfCandidate.ShrincsSecurityBlindExposure
import ShrincsGolfCandidate.ShrincsSecurityExposureInterface
/-! Pointwise coupling of each fixed-table selective call to the warmed
exposed candidate. Every terminal good step agrees in value and shadow. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindFixed
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityBlindExposure (State Program)
open ShrincsSecurityBlindHandler (Ghost Valid)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityDisclosureReceipt (Answer)
open ShrincsSecurityShadowRead (watch)
open ShrincsSecurityReifiedTape (Shadow setRow)
open ShrincsSecurityLifetimeTape (Row draw)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 900000
set_option linter.constructorNameAsVariable false

def project (s : State) : ShrincsSecurityFixedShadow.State := (s.shadow,s.keyHit)
abbrev baseHash (f : Answer) : Hash := fun q => f (.inl q)
noncomputable abbrev warm (g hi : Half) (f : Answer) := ShrincsSecurityPreplantHalves.oracle g hi f

def run {α : Type} (g : Half) (f : Answer) (p : Program α) (s : State) (b : Bool) : ProbComp (α × Ghost) :=
  (simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) p).run (s.engine.seen,b)

def read (f : Answer) (i : ShrincsPrivateEncoding.Input) (t : ShrincsPrivateCoupling.Cache) : BitVec 256 × ShrincsPrivateCoupling.Cache :=
  if watch i then match t i with
    | some v => (v,t)
    | none => (f i,t.cacheQuery i (f i))
  else (f i,t)

theorem fixed_read (f : Answer) (i : ShrincsPrivateEncoding.Input) (t : ShrincsPrivateCoupling.Cache) :
    simulateQ (ShrincsSecurityOracleExt.fixed f) (ShrincsSecurityShadowRead.read i t) = pure (read f i t) := by
  cases hw : watch i <;> cases h : t i <;> simp [ShrincsSecurityShadowRead.read,read,hw,h,ShrincsSecurityOracleExt.fixed]

theorem fixed_coins {α : Type} (f : Answer) (p : ProbComp α) : simulateQ (ShrincsSecurityOracleExt.fixed f) (ShrincsSecurityShadowRead.coins p) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [ShrincsSecurityShadowRead.coins]
  | query_bind q k ih =>
    simp only [ShrincsSecurityShadowRead.coins,simulateQ_query_bind,simulateQ_bind,simulateQ_HasQuery_query,ShrincsSecurityOracleExt.fixed]
    apply bind_congr; intro v; exact ih v

theorem blind_coins {α : Type} (g : Half) (f : Answer) (p : ProbComp α) (gs : Ghost) :
    (simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) (ShrincsSecurityBlindExposure.coins p)).run gs = (fun v => (v,gs)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [ShrincsSecurityBlindExposure.coins]
  | query_bind q k ih =>
    simp only [ShrincsSecurityBlindExposure.coins,simulateQ_query_bind,simulateQ_bind,StateT.run_bind,map_bind]
    change ((fun y => (y,gs)) <$> (query (spec:=unifSpec) q : ProbComp _)) >>= _ = _
    rw [bind_map_left]; apply bind_congr; intro v; exact ih v

private def seen (q : Query) (s : State) := if watch (.inl q) then s.shadow.table (.inl q) else none

theorem raw_good (g hi : Half) (f : Answer) (logged : Bool) (q : Query) (s : State) (b : Bool) (valid : Valid g (baseHash f) s.engine) :
    ∀ z ∈ support (run g f (ShrincsSecurityBlindExposure.raw hi logged q s) s b), z.2.2=false →
      b=false ∧ (z.1.1,z.1.2.shadow.table) = read (warm g hi f) (.inl q) s.shadow.table ∧
      z.1.2.shadow.tape=s.shadow.tape ∧ z.1.2.shadow.flagged=s.shadow.flagged ∧ z.1.2.keyHit=s.keyHit ∧
      z.2.1=z.1.2.engine.seen ∧ Valid g (baseHash f) z.1.2.engine := by
  cases hc : seen q s with
  | some v =>
    have wt : watch (.inl q)=true := by cases hh : watch (.inl q) <;> simp_all [seen]
    have hv : s.shadow.table (.inl q)=some v := by simpa [seen,wt] using hc
    simp [run,ShrincsSecurityBlindExposure.raw,read,wt,hv,valid]
  | none =>
    have hc' : (if watch (.inl q) then s.shadow.table (.inl q) else none)=none := hc
    simp only [run,ShrincsSecurityBlindExposure.raw,hc',simulateQ_bind,StateT.run_bind,mem_support_bind_iff,simulateQ_pure,StateT.run_pure,mem_support_pure_iff]
    rintro _ ⟨z,hz,rfl⟩ hb
    have e := ShrincsSecurityBlindHandler.step (hi:=hi) (q:=q) valid b z hz hb
    obtain ⟨hbad,hval,hrec,hvalid,_⟩ := e
    rw [←ShrincsSecurityPreplantHalves.at_public g hi f q] at hval
    refine ⟨hbad,?_,rfl,rfl,rfl,hrec,hvalid⟩
    cases hw : watch (.inl q) with
    | true =>
      have ht : s.shadow.table (.inl q)=none := by simpa [hw] using hc'
      simp [read,hw,ht,hval,warm]
    | false => simp [read,hw,hval,warm]

/-- Fixed interpretation of a regular public request in the original exposed
scheme, including the earlier-query flags and any installed digest override. -/
theorem real_raw (f : Answer) (key : SecretKey) (q : Query) (st : State) :
    (ShrincsSecurityFixedShadow.monitored f key (.inl (.inr (.inl q)))).run (project st) =
        pure ((read f (.inl q) st.shadow.table).1, {st.shadow with table := (read f (.inl q) st.shadow.table).2},
          st.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl q)) := by
  unfold ShrincsSecurityFixedShadow.monitored ShrincsSecurityFixedShadow.step
  change (fun x => (x.1,x.2,_)) <$> simulateQ _ (ShrincsSecurityShadowRead.read (.inl q) st.shadow.table >>= fun v => pure (v.1,{st.shadow with table:=v.2})) = _
  rw [simulateQ_bind,fixed_read,pure_bind,simulateQ_pure,map_pure]; rfl

end ShrincsGolfCandidate.ShrincsSecurityBlindFixed
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindFixed.raw_good
