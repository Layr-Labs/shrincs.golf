import ShrincsGolfCandidate.ShrincsSecurityBlindSigningInvariant
import ShrincsGolfCandidate.ShrincsSecurityPublicTags
/-! The terminal public verifier has a single fixed table. Every first digest probe on its actual path is accounted for in the final shadow. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindVerificationPath
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityBlindTerminalLaws ShrincsSecurityBlindProbe
open ShrincsSecurityBlindFixed (warm baseHash)
open ShrincsSecurityBlindSigningInvariant (Inv)
open ShrincsSecurityFinalTable (rows stamped oracle root)
open ShrincsSecurityStatePaths (Path Step)
open ShrincsSecurityDomainRates (tag)
open ShrincsSecurityBlindExposure (State)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHonestSplit (Answer)
open ShrincsSecurityRowCache (Tape)
open ShrincsSecurityExposureVerifier (Observes)
open ShrincsSecurityQueryPath (VerifiedQuery path)
open ShrincsSecurityGoodVerifier (Good Bits)
open ShrincsSecurityExposure (promote)
open ShrincsSecurityCircuitWots (pub)
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
abbrev PublicStep (g hi : Half) (f : Answer) (key : SecretKey) : Step HashSpec State := fun q => Core g hi f key (.inl (.inl (.inr (.inl q))))
variable {g hi : Half} {f : Answer} {key : SecretKey} {tape : Tape}

private def Kept (s t : State) := ∀ w a, s.shadow.table (.inl w)=some a → t.shadow.table (.inl w)=some a

private theorem cached (q : Query) {s t : State} {y : BitVec 256} (hit : PublicStep g hi f key q s y t) : Kept s t ∧ (tag q=3 → t.shadow.table (.inl q)=some y) := by
  obtain ⟨v,b,he⟩ := hit
  let s' := {s with keyHit:=s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl q)}
  let z := ((y,t),(t.engine.seen,false))
  have law : (y,t.shadow.table) = ShrincsSecurityBlindFixed.read (warm g hi f) (.inl q) s.shadow.table := (ShrincsSecurityBlindFixed.raw_good g hi f true q s' b v z he rfl).2.1
  cases hw : ShrincsSecurityShadowRead.watch (.inl q) with
  | false =>
    simp only [ShrincsSecurityBlindFixed.read,hw,Bool.false_eq_true,if_false,Prod.mk.injEq] at law
    refine ⟨fun w a old => law.2 ▸ old,fun h => ?_⟩; simp [ShrincsSecurityShadowRead.watch,h] at hw
  | true => cases hc : s.shadow.table (.inl q) with
    | some a => simp only [ShrincsSecurityBlindFixed.read,hw,if_true,hc,Prod.mk.injEq] at law; exact ⟨fun w a old => law.2 ▸ old,fun _ => law.2 ▸ law.1 ▸ hc⟩
    | none =>
      simp only [ShrincsSecurityBlindFixed.read,hw,if_true,hc,Prod.mk.injEq] at law
      refine ⟨fun w a old => ?_,fun _ => by simp [law.2,law.1]⟩
      have ne : w≠q := by intro e; rw [e,hc] at old; contradiction
      rwa [law.2,QueryCache.cacheQuery_of_ne _ _ (by simp [ne])]

private theorem all_kept {α : Type} (p : OracleComp HashSpec α) (s t : State) (x : α) (hit : Path (PublicStep g hi f key) p s x t) : Kept s t := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => obtain ⟨rfl,rfl⟩ := hit; exact fun _ _ h => h
  | query_bind q k ih => obtain ⟨v,mid,here,tail⟩ := hit; exact fun w a h => ih v mid tail w a ((cached q here).1 w a h)

private def Match (g : Half) (tape : Tape) (f : Answer) (s t : State) : Prop := Inv g tape t ∧ rows t=rows s ∧ stamped f t=stamped f s

private theorem one (q : Query) {s0 s t : State} {y : BitVec 256} (tagq : tag q≠1) (m : Match g tape (warm g hi f) s0 s) (hit : PublicStep g hi f key q s y t) :
    y=oracle (warm g hi f) s0 q ∧ Match g tape (warm g hi f) s0 t ∧ Observes (oracle (warm g hi f) s0) 0 (rows s0) q := by
  obtain ⟨valid,b,he⟩ := hit
  let s' := {s with keyHit:=s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl q)}
  let z := ((y,t),(t.engine.seen,false))
  have v := values_eq g hi f q s' b z valid he rfl
  have ht : stamped (warm g hi f) t=stamped (warm g hi f) s := v.2
  have ht0 : oracle (warm g hi f) s=oracle (warm g hi f) s0 := congrArg ShrincsSecurityHonestSplit.merged m.2.2
  have ans : y=oracle (warm g hi f) s q := v.1.trans (ShrincsSecurityFinalTable.raw_value _ _ q tagq).symm
  have wt : rows t=rows s := congrArg (List.map _) (probes g hi f q s' b z he).1
  have obs : Observes (oracle (warm g hi f) s) 0 (rows s) q := observes g hi f q s' b z valid he rfl m.1.inside
  exact ⟨ht0 ▸ ans,⟨⟨inside g hi f q s' b z he m.1.inside,cache g hi f tape q s' b z valid he rfl m.1.cache⟩,wt.trans m.2.1,ht.trans m.2.2⟩,ht0 ▸ m.2.1 ▸ obs⟩

private theorem saved {α : Type} (s0 : State) (p : OracleComp HashSpec α) (s t : State) (x : α)
    (only_ : ShrincsSecurityTrustedFamilies.Only (fun q => tag q≠1) p) (m : Match g tape (warm g hi f) s0 s) (hit : Path (PublicStep g hi f key) p s x t) :
    ∀ q ∈ path (oracle (warm g hi f) s0) p, tag q=3 → t.shadow.table (.inl q)=some (oracle (warm g hi f) s0 q) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => exact fun _ h => False.elim (List.not_mem_nil h)
  | query_bind q k ih =>
    obtain ⟨v,mid,here,tail⟩ := hit; obtain ⟨ans,mm,_⟩ := one q only_.1 m here
    subst v
    intro w hw ht; rcases List.mem_cons.mp hw with rfl | later
    · exact all_kept _ mid t x tail _ _ ((cached _ here).2 ht)
    · exact ih _ mid (only_.2 _) mm tail w later ht

theorem verification (s t : State) (m : Message) (sig : Bits) (y : Bool) (inv : Inv g tape s)
    (hit : Path (Core g hi f key) (promote (ShrincsSecurityDigestGame.raw (ShrincsPrivateSigning.verify m (ShrincsBytes.pack (root g)) sig))) s y t) :
    let h := oracle (warm g hi f) s
    y=evalWithAnswerFn h (ShrincsRawOracle.verify pub m (ShrincsSecurityDigestSignature.pk h 0) sig) ∧ Good h 0 (rows s) m sig ∧ Inv g tape t ∧ rows t=rows s ∧
      ∀ q, VerifiedQuery h m (ShrincsSecurityDigestSignature.pk h 0) sig q → tag q=3 → t.shadow.table (.inl q)=some (h q) := by
  dsimp only
  have pkEq := ShrincsSecurityFinalTable.public_key (ShrincsSecurityHonestLabels.warmed g hi f) s
  rw [←pkEq] at hit
  have raw := (ShrincsSecurityExposureVerifier.verify_path _ _ _ _ _ _ _).mp hit
  have match0 : Match g tape (warm g hi f) s s := ⟨inv,rfl,rfl⟩
  have tagOK := ShrincsSecurityPublicTags.verifier m (ShrincsSecurityDigestSignature.pk (oracle (warm g hi f) s) 0) sig
  have p := ShrincsSecurityPublicTags.path (PublicStep g hi f key) _ (Match g tape (warm g hi f) s) _ (fun q _ _ _ t inv hit => one q t inv hit) _ tagOK s t y match0 raw
  exact ⟨p.1,fun v xs mem e => p.2.2 _ mem v xs rfl e,p.2.1.1,p.2.1.2.1,saved s _ s t y tagOK match0 raw⟩
end ShrincsGolfCandidate.ShrincsSecurityBlindVerificationPath
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindVerificationPath.verification
