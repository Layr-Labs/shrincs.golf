import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyBridgeEval
import ShrincsGolfCandidate.BigRung.Sec.AssemblyBridgeInline

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

open ShrincsGolf OracleComp OracleSpec
open Sites BlindRates AssemblyGame PrivateEncoding PrivateCoupling
open BlindDisclosure (Disc slots)
open PrivateRate (hit hit_cons)

set_option backward.isDefEq.respectTransparency false

def honestLogged {α : Type} (val : Table sites.Site) (a : OracleComp Adv α)
    (log : List Query) (cache : QueryCache HashSpec) : ProbComp (α × List Query) :=
  (simulateQ Circuit.lazyWorld (simulateQ (Circuit.honestImpl sites slots val)
    ((simulateQ (BlindSitesLazy.logImpl sites Disc) a).run log))).run' cache

private theorem logged_step {α : Type} (val : Table sites.Site) (t : Adv.Domain)
    (next : Adv.Range t → OracleComp Adv α) (log : List Query) (cache : QueryCache HashSpec) :
    honestLogged val ((liftM (Adv.query t) : OracleComp Adv _) >>= next) log cache =
      (simulateQ Circuit.lazyWorld (Circuit.honestImpl sites slots val t)).run cache >>= fun z =>
        honestLogged val (next z.1) (BlindSites.newProbes t ++ log) z.2 := by
  unfold honestLogged
  rw [run_simulateQ_query_bind]
  simp only [BlindSitesLazy.logImpl, StateT.run_mk, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

theorem flag_eq_logged {α : Type} (sk : SecretKey) (val : Table sites.Site) (a : OracleComp Adv α)
    (cache : Cache) (log : List Query) (prior : Bool) :
    (fun z : α × (Cache × Bool) => (z.1, z.2.2)) <$>
        (simulateQ (siteSplit sk val) a).run (cache, prior || hit sk log) =
      (fun z => (z.1, prior || hit sk z.2)) <$> honestLogged val a log (publicCache cache) := by
  induction a using OracleComp.inductionOn generalizing cache log with
  | pure result => simp [honestLogged]
  | query_bind t next ih =>
    rw [run_simulateQ_query_bind, logged_step, map_bind, map_bind]
    rcases t with (n | q) | (d | v)
    · rw [Circuit.world_coin]
      change (monitored false sk (.inl n)).run _ >>= _ = _
      rw [monitored_run, ordinary_coin]
      erw [bind_map_left]
      simp only [flag, Bool.or_false, bind_assoc, pure_bind, BlindSites.newProbes, List.nil_append]
      exact bind_congr fun answer => ih answer cache log
    · rw [Circuit.world_hash]
      change (monitored false sk (.inr (.inl q))).run _ >>= _ = _
      rw [monitored_run, ordinary_public, ← public_random cache q]
      erw [bind_map_left, bind_map_left]
      refine bind_congr fun z => ?_
      simpa only [flag, BlindSites.newProbes, List.singleton_append, Prod.map, id_eq, hit_cons,
        Bool.or_assoc, Bool.or_left_comm, Bool.or_comm] using ih z.1 z.2 (q :: log)
    · rw [Circuit.world_disclose]
      simp only [siteSplit, StateT.run_pure, pure_bind, BlindSites.newProbes, List.nil_append]
      exact ih _ cache log
    · rw [Circuit.world_node]
      simp only [siteSplit, StateT.run_pure, pure_bind, BlindSites.newProbes, List.nil_append]
      exact ih _ cache log

end ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge.flag_eq_logged
