import ShrincsGolfCandidate.ShrincsSecurityBlindInteractionInvariant
import ShrincsGolfCandidate.ShrincsSecurityBlindVerificationPath
import ShrincsGolfCandidate.ShrincsSecurityBlindCoverage
/-! On a good successful candidate path the final fresh verifier digest is covered by the originally sampled lifetime tape. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindTerminalGame
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityBlindTerminalLaws ShrincsSecurityExposure
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHonestSplit (Answer)
open ShrincsSecurityBlindFixed (warm)
open ShrincsSecurityBlindExposure (State initial)
open ShrincsSecurityBlindSigningInvariant (Inv)
open ShrincsSecurityExposureRows (entries Log)
open ShrincsSecurityStatePaths (Path bind_iff query_iff pure_iff)
open ShrincsSecurityFinalTable (rows root signature oracle)
open ShrincsSecurityRowCache (Tape)
open ShrincsSecurityDomainRates (tag)
open ShrincsSecuritySignedDigestFields (coordinate)
open ShrincsSecurityGoodVerifier (Bits)
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 700000
set_option maxRecDepth 13000
attribute [local irreducible] ShrincsRawOracle.verify ShrincsSecurityDigestGame.raw ShrincsPrivateSigning.verify ShrincsSecurityDigestSignature.pk
variable {g hi : Half} {f : Answer} {key : SecretKey} {tape : Tape}

private theorem found (s t : State) (m : Message) (sig : Bits) (log : Log) (inv : Inv g tape s)
    (signed : ∀ e ∈ rows s, log.Contains e.message (signature g e.randomizer e.digest)) (fresh : ¬log.Contains m sig)
    (hit : Path (Core g hi f key) (promote (ShrincsSecurityDigestGame.raw (ShrincsPrivateSigning.verify m (ShrincsBytes.pack (root g)) sig))) s true t) :
    ShrincsSecurityBlindCoverage.event (ShrincsSecurityProgrammedCoverage.history tape) t := by
  let H := oracle (warm g hi f) s
  let q := coordinate H 0 m sig
  have tagq : tag q=3 := ShrincsRawEncoding.kind_request (.publicHash (.hmsg _ _ _ _))
  have installed := ShrincsSecurityHonestLabels.warmed g hi f
  obtain ⟨accept,good,terminal,same,save⟩ := ShrincsSecurityBlindVerificationPath.verification s t m sig true inv hit
  have law := ShrincsSecurityGoodVerifier.covered H 0 (rows s) log m sig (ShrincsSecurityFinalTable.recorded installed inv.cache)
    (fun e he => (ShrincsSecurityFinalTable.output installed s e.randomizer e.digest).symm ▸ signed e he) fresh accept.symm good
  have known := save q law.1 tagq
  have origin := terminal.cache.origin q (H q) tagq known
  rcases origin with covered | ⟨e,mem,prior,_⟩
  · exact ⟨q,H q,covered,ShrincsSecurityFinalTable.samples_covered inv.cache.samples law.2.2⟩
  · rw [same] at mem
    apply False.elim (law.2.1 e mem _)
    unfold ShrincsSecuritySigningRows.request; rw [ShrincsSecurityFinalTable.public_key installed s,ShrincsBytes.unpack_pack]; exact prior

theorem game (a : Adversary ShrincsPrivateGame.sizes) (t : State) (htape : tape.length=LIFETIME) (hit : Path (Core g hi f key) (ShrincsSecurityExposure.game a) (initial tape) true t) :
    ShrincsSecurityBlindCoverage.event (ShrincsSecurityProgrammedCoverage.history tape) t := by
  let law := row_laws g hi f key
  rw [ShrincsSecurityExposure.game,bind_iff] at hit; obtain ⟨pk,u,kg,rest⟩ := hit
  have hk := (query_iff _ _ _ _ _).mp kg
  obtain ⟨rfl,urs⟩ := law.keygen _ _ _ hk
  have iu := ShrincsSecurityBlindSigningInvariant.reveal .keygen (ShrincsSecurityBlindSigningInvariant.initial (g:=g) (tape:=tape)) trivial hk
  rw [ShrincsSecurityExposure.rest,bind_iff] at rest; obtain ⟨⟨final,log⟩,s,interaction,remainder⟩ := rest
  rcases final with _ | ⟨msg,bits⟩
  · exact False.elim (Bool.false_ne_true remainder.1)
  · rw [bind_iff] at remainder; obtain ⟨y,last,verify,cond⟩ := remainder
    obtain ⟨ok,rfl⟩ := cond
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨length,accepted,fresh⟩ := ok; subst y
    obtain ⟨rs,rr,logs⟩ := ShrincsSecurityExposureRows.interaction _ rows (root g) (signature g) law _ u s _ interaction
    change log=entries (signature g) rs at logs
    have eq : rows s=rs.reverse := by rw [rr,urs]; exact List.append_nil _
    have hb : (rows s).length≤tape.length := by change log.length≤LIFETIME at length; rw [logs,entries,List.length_map] at length; simpa only [eq,List.length_reverse,htape] using length
    apply found s last msg bits log (ShrincsSecurityBlindInteractionInvariant.interaction _ _ _ _ iu hb interaction) _ fresh verify
    intro e he; rw [eq,List.mem_reverse] at he; rw [logs]
    exact ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,rfl,rfl⟩
end ShrincsGolfCandidate.ShrincsSecurityBlindTerminalGame
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindTerminalGame.game
