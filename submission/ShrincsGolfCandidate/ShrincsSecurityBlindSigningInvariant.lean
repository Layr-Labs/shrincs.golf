import ShrincsGolfCandidate.ShrincsSecurityBlindTerminalLaws
/-! The digest tape and disclosed-label policy are preserved across honest signing, including repeated messages. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindSigningInvariant
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityBlindTerminalLaws ShrincsSecurityBlindProbe
open ShrincsSecurityHonestSplit (Answer)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityFinalTable (rows values root signature)
open ShrincsSecurityBlindExposure (State)
open ShrincsSecurityStatePaths (Path query_iff bind_iff mapped)
open ShrincsSecurityExposure (Exposed Disclosure)
open ShrincsSecurityLabelPolicy (Allowed)
open ShrincsSecuritySigningRows (Row positions)
open ShrincsSecurityRowCache (Tape)
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 650000
structure Inv (g : Half) (tape : Tape) (s : State) : Prop where
  inside : Inside g s
  cache : OK g tape s
variable {g hi : Half} {f : Answer} {key : SecretKey} {tape : Tape}

private theorem extend {s : State} (h : Inside g s) (e : Row) : ShrincsSecurityBlindDisclosure.Within (Allowed (positions (e::rows s)) (values g)) s.engine := by
  intro u seen; have old := h u seen
  cases u with
  | inr a => cases a <;> exact old
  | inl a => cases a with
    | wots l t k i => exact old
    | forest t k x => obtain ⟨p,hp,i,hh⟩ := old; exact ⟨p,List.mem_cons_of_mem _ hp,i,hh⟩

theorem initial : Inv g tape (ShrincsSecurityBlindExposure.initial tape) := ⟨fun _ hn => (hn rfl).elim,ShrincsSecurityRowCache.initial _ _⟩

theorem reveal (d : Disclosure) {s t : State} {y : ShrincsSecurityExposure.HonestSpec.Range d} (inv : Inv g tape s)
    (allowed : ShrincsSecurityWireDisclosure.Permitted (positions (rows s)) d) (hit : Core g hi f key (.inr d) s y t) : Inv g tape t := by
  obtain ⟨_,rfl⟩ := disclosure _ _ _ _ _ _ _ _ hit
  exact ⟨ShrincsSecurityReadProgram.within inv.inside g _ (ShrincsSecurityWireDisclosure.allowed _ g d allowed),inv.cache⟩

private theorem row (m : Message) {s t : State} {r d : BitVec 256} (inv : Inv g tape s) (less : (rows s).length<tape.length)
    (hit : Core g hi f key (.inl (.inr (root g,m))) s (r,d) t) : Inv g tape t := by
  obtain ⟨_,b,he⟩ := hit
  change (((r,d),t),(t.engine.seen,false)) ∈ support (ShrincsSecurityBlindFixed.run g f (ShrincsSecurityBlindExposure.row hi (root g,m) s) s b) at he
  cases hm : s.shadow.table (.inr (.inr m)) with
  | some v =>
    obtain ⟨old,mem,em,er⟩ := inv.cache.assigned m v hm
    have hd := (inv.cache.signed old mem).2; rw [em,er] at hd
    simp only [ShrincsSecurityBlindFixed.run,ShrincsSecurityBlindExposure.row,hm,ShrincsSecurityBlindExposure.raw,ShrincsSecurityShadowRead.digest,if_true,hd,pure_bind,simulateQ_pure,StateT.run_pure,mem_support_pure_iff,Prod.mk.injEq] at he
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,_⟩ := he
    exact ⟨extend inv.inside _,ShrincsSecurityRowCache.repeated inv.cache m _ _ hm hd⟩
  | none => cases ht : s.shadow.tape with
    | nil => have hl := inv.cache.length; rw [ht,List.length_nil,Nat.zero_add] at hl; omega
    | cons head tail =>
      rcases head with ⟨u,w⟩
      simp only [ShrincsSecurityBlindFixed.run,ShrincsSecurityBlindExposure.row,hm,ht,simulateQ_pure,StateT.run_pure,mem_support_pure_iff,Prod.mk.injEq] at he
      obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,_⟩ := he
      have prev := inv.cache
      unfold OK at prev; rw [ht] at prev
      exact ⟨extend inv.inside _,ShrincsSecurityRowCache.newRow m r d prev hm⟩

attribute [local irreducible] ShrincsSecurityBlindExposure.raw ShrincsSecurityDigestPrior.request

theorem signed (m : Message) {s t : State} {v : ShrincsCompact.Signature} (inv : Inv g tape s) (bound : (rows t).length≤tape.length) (hit : Path (Core g hi f key) (ShrincsSecurityExposure.sign m) s v t) : Inv g tape t := by
  let law := row_laws g hi f key
  rw [ShrincsSecurityExposure.sign,bind_iff] at hit; obtain ⟨pk,u,hu,tail⟩ := hit
  have hp := (query_iff _ _ _ _ _).mp hu
  obtain ⟨rfl,_⟩ := law.rootValue _ _ _ hp
  have iu := reveal .root inv trivial hp
  rw [bind_iff] at tail; obtain ⟨⟨r,d⟩,w,hw,hv⟩ := tail
  have pair := (query_iff _ _ _ _ _).mp hw; have sign := (query_iff _ _ _ _ _).mp hv
  have he := law.pair m u r d w pair
  rw [(law.sign r d w v t sign).2,he,List.length_cons] at bound
  apply reveal (.signature r d) (row m iu (by omega) pair) _ sign
  change ShrincsSecurityDigestSemantics.digest d ∈ positions (rows w)
  rw [he]; exact List.mem_cons_self

theorem forward (q : World.Domain) {s t : State} {y : World.Range q} (inv : Inv g tape s) (hit : Path (Core g hi f key) (ShrincsSecurityExposure.forward q) s y t) : Inv g tape t := by
  cases q with
  | inl n =>
    obtain ⟨_,b,he⟩ := (query_iff (Core g hi f key) (.inl (.inl (.inl n))) s t y).mp hit
    change ((y,t),(t.engine.seen,false)) ∈ support (ShrincsSecurityBlindFixed.run g f (do let v ← ShrincsSecurityBlindExposure.coin n; pure (v,s)) s b) at he
    simp only [ShrincsSecurityBlindFixed.run,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,mem_support_bind_iff,mem_support_pure_iff,Prod.mk.injEq] at he
    obtain ⟨_,_,p⟩ := he; exact p.1.2.symm ▸ inv
  | inr q =>
    obtain ⟨valid,b,he⟩ := (query_iff (Core g hi f key) (.inl (.inl (.inr (.inl q)))) s t y).mp hit
    let s' := {s with keyHit := s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl q)}
    let z := ((y,t),(t.engine.seen,false))
    exact ⟨inside g hi f q s' b z he inv.inside,cache g hi f tape q s' b z valid he rfl inv.cache⟩
end ShrincsGolfCandidate.ShrincsSecurityBlindSigningInvariant
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindSigningInvariant.signed
