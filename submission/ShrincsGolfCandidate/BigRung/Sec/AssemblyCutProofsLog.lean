import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofsRouted

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung ShrincsGolfCandidate.BigRung.Spec
open BlindRates Sites AssemblyGame
open ShrincsGolfCandidate.BigRung.SecBase.Only (Only)

set_option backward.isDefEq.respectTransparency false

private def bag (s : St7) : Multiset Query :=
  (s.1.1.1 : Multiset Query) + ((s.1.2.probes : Multiset Query) + s.2.probes)

private theorem bagCons (q : Query) (qs : List Query) :
    ((q :: qs : List Query) : Multiset Query) = {q} + qs := rfl

private theorem siteLog (g : Table sites.Site) (op : (BlindSites.AdvSpec sites BlindDisclosure.Disc).Domain)
    (k : KState) (w : _ × KState) (hw : w ∈ support (((hbK g) op).run k)) :
    w.2.1 = BlindSites.newProbes op ++ k.1 := by
  simp only [hbK, AssemblyCompose.stack, BlindSitesLazy.logImpl, StateT.run_mk, simulateQ_bind,
    simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, support_map,
    Set.mem_image, mem_support_bind_iff, mem_support_pure_iff] at hw
  obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hw; rfl

private theorem labelStep (g : Table sites.Site) (op : L3.Domain) (s : St7) (w : _ × St7)
    (hw : w ∈ support ((H7 g op).run s)) : bag w.2 = ((labelProbe op).toList : Multiset Query) + bag s := by
  obtain ⟨⟨k, l⟩, d⟩ := s
  have hd := AdvanceLedger.probes_log nD ((hbK g).parallelStateT (LayerDigest.layer nL)) op _ w hw
  cases op with
  | inl op =>
    rw [H7, TapeDigest.parallel_inl, support_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hl := LayerDigest.probes_log nL (hbK g) op _ z hz
    cases op with
    | inl op =>
      rw [LayerDigest.par_inl, support_map] at hz; obtain ⟨u, hu, rfl⟩ := hz
      have hk := siteLog g op k u hu
      change (u.2.1 : Multiset Query) + _ = _
      rw [hk]; rcases op with ((coin | q) | (disc | v)) <;>
        simp [BlindSites.newProbes, bag, labelProbe, bagCons, -Multiset.singleton_add, add_assoc]
    | inr op =>
      rw [LayerDigest.par_inr, support_map] at hz; obtain ⟨u, hu, rfl⟩ := hz
      change u.2.probes = _ at hl
      change (k.1 : Multiset Query) + ((u.2.probes : Multiset Query) + d.probes) = _
      rw [hl]; rcases op with ⟨q, target⟩ | key <;>
        simp [bag, labelProbe, SecBase.PublicTrace.extend, LayerDigest.lprobeOf, bagCons,
          -Multiset.singleton_add, -Multiset.coe_add] <;> ac_rfl
  | inr op =>
    rw [H7, TapeDigest.parallel_inr, support_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
    change u.2.probes = _ at hd
    change (k.1 : Multiset Query) + ((l.probes : Multiset Query) + u.2.probes) = _
    rw [hd]; cases op <;>
      simp [bag, labelProbe, SecBase.PublicTrace.extend, AdvanceLedger.probeOf, bagCons,
        -Multiset.singleton_add, -Multiset.coe_add] <;> ac_rfl

private theorem quietRun (g : Table sites.Site) {α : Type} (p : LProg3 α) (h : Only Quiet p) (s : St7)
    (w : α × St7) (hw : w ∈ support ((simulateQ (H7 g) p).run s)) : bag w.2 = bag s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure v => simp at hw; subst w; rfl
  | query_bind op next ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    have he := labelStep g op s z hz
    have hn : labelProbe op = none := h.1
    simpa [hn] using (ih z.1 (h.2 _) z.2 hw).trans he

private theorem routeStep (g : Table sites.Site) (q : Query) (s : St7) (w : BitVec 256 × St7)
    (hw : w ∈ support ((simulateQ (H7 g) (routeL q)).run s)) : bag w.2 = ([q] : Multiset Query) + bag s := by
  unfold routeL at hw; split at hw
  · simp only [dprobeL, simulateQ_spec_query] at hw
    exact labelStep g (.inr (.probe q)) s w hw
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    simp only [lprobeL, simulateQ_spec_query] at hw
    have he := labelStep g (.inl (.inr (.probe q z.1))) z.2 w hw
    rwa [quietRun g _ (quietTarget q) s z hz] at he
  · simp only [hashL3, simulateQ_spec_query] at hw
    exact labelStep g (.inl (.inl (.inl (.inr q)))) s w hw

private theorem markedStep (g : Table sites.Site) (op : MSpec.Domain) (s : St7) (w : _ × St7)
    (hw : w ∈ support ((simulateQ (H7 g) (labelImpl op)).run s)) :
    bag w.2 = ((probeOf op).toList : Multiset Query) + bag s := by
  rcases op with ((coin | q) | (_ | msg))
  · simp only [labelImpl, coinL3, simulateQ_spec_query] at hw
    exact labelStep g (.inl (.inl (.inl (.inl coin)))) s w hw
  · exact routeStep g q s w hw
  · simpa [probeOf] using quietRun g _ quietKeygen s w hw
  · simpa [probeOf] using quietRun g _ (quietSign msg) s w hw

private theorem logQuery {α : Type} (op : MSpec.Domain) (k : MSpec.Range op → MProg α) (l : List MSpec.Domain) :
    (simulateQ (AssemblyCut.logImpl charge) ((liftM (MSpec.query op) : MProg _) >>= k)).run l =
      (liftM (MSpec.query op) : MProg _) >>= fun ans =>
        (simulateQ (AssemblyCut.logImpl charge) (k ans)).run (if 0 < charge op then op :: l else l) := by
  simp [AssemblyCut.logImpl, StateT.run_bind, StateT.run_modify, bind_assoc]

private theorem markedLogs (g : Table sites.Site) {α : Type} (p : MProg α) (s : St7) (l : List MSpec.Domain)
    (hi : (l.filterMap probeOf : Multiset Query) = bag s) (w : (α × List MSpec.Domain) × St7)
    (hw : w ∈ support ((simulateQ (H7 g) (simulateQ labelImpl
      ((simulateQ (AssemblyCut.logImpl charge) p).run l))).run s)) :
    (w.1.2.filterMap probeOf : Multiset Query) = bag w.2 := by
  induction p using OracleComp.inductionOn generalizing s l with
  | pure a => simp at hw; subst w; exact hi
  | query_bind op k ih =>
    rw [logQuery op k l] at hw
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    apply ih z.1 z.2 _ _ hw
    rw [markedStep g op s z hz, ← hi]; rcases op with ((n | q) | (_ | m)) <;>
      simp [probeOf, charge, bagCons, -Multiset.singleton_add]

theorem logPerm : AssemblyStatements.LogPerm := by
  intro a Q t g w hw
  simp only [MGL, cutG, keygenM, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    mem_support_bind_iff] at hw
  obtain ⟨z, hz, hw⟩ := hw
  have hz' := quietRun g _ quietKeygen (st0 t) z hz
  have h := markedLogs g _ z.2 [] (by rw [hz']; rfl) w hw
  exact Multiset.coe_eq_coe.mp h

end ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs.logPerm
