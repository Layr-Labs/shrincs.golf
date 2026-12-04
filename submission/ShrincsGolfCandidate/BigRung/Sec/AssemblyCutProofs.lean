import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofsLog
import ShrincsGolfCandidate.BigRung.SecBase.FixedCount
import ShrincsGolfCandidate.BigRung.Spec.Counts

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ENNReal
open ShrincsGolfCandidate.BigRung ShrincsGolfCandidate.BigRung.Spec
open AssemblyGame ShrincsQueryCutoff
open ShrincsGolfCandidate.BigRung.SecBase.FixedCount (count)

set_option backward.isDefEq.respectTransparency false

private abbrev Cache := QueryCache HashSpec
private abbrev WProg := OracleComp World

private theorem countPure {α : Type} (x : α) (used : ℕ) :
    count (pure x) used = pure (x, used) := rfl

private theorem countQuery {α : Type} (q : World.Domain) (k : World.Range q → WProg α) (used : ℕ) :
    count ((liftM (World.query q) : WProg _) >>= k) used =
      (liftM (World.query q) : WProg _) >>= fun a => count (k a) (used + hashCost q) := rfl

private theorem countBind {α β : Type} (p : WProg α) (k : α → WProg β) (used : ℕ) :
    count (p >>= k) used = count p used >>= fun ac => count (k ac.1) ac.2 := by
  induction p using OracleComp.inductionOn generalizing used with
  | pure a => simp [countPure]
  | query_bind q next ih => rw [bind_assoc, countQuery, countQuery, bind_assoc]; exact bind_congr fun a => ih _ _

private theorem countMap {α β : Type} (f : α → β) (p : WProg α) (used : ℕ) :
    count (f <$> p) used = (fun ac => (f ac.1, ac.2)) <$> count p used := by
  simp only [map_eq_pure_bind, countBind, countPure]

private theorem countErase {α : Type} (p : WProg α) (used : ℕ) : Prod.fst <$> count p used = p := by
  induction p using OracleComp.inductionOn generalizing used with
  | pure a => simp [countPure]
  | query_bind q next ih => rw [countQuery, map_bind]; exact bind_congr fun a => ih _ _

private theorem countLower {α : Type} (p : WProg α) (used : ℕ) (ac : α × ℕ)
    (h : ac ∈ support (count p used)) : used ≤ ac.2 := by
  induction p using OracleComp.inductionOn generalizing used with
  | pure a => simp [countPure] at h; subst ac; rfl
  | query_bind q next ih =>
    rw [countQuery, mem_support_bind_iff] at h; obtain ⟨a, _, ha⟩ := h
    exact (Nat.le_add_right _ _).trans (ih a _ ha)

private theorem countHash {α : Type} (p : OracleComp HashSpec α) (hn : ∀ a, p ≠ pure a)
    (used : ℕ) (ac : α × ℕ) (h : ac ∈ support (count (liftM p) used)) : used + 1 ≤ ac.2 := by
  induction p using OracleComp.inductionOn with
  | pure a => exact (hn a rfl).elim
  | query_bind q next _ =>
    rw [liftM_bind] at h
    change ac ∈ support (count ((liftM (World.query (.inr q)) : WProg _) >>= _) used) at h
    rw [countQuery, mem_support_bind_iff] at h; obtain ⟨a, _, ha⟩ := h
    exact countLower _ (used + 1) ac ha

private theorem keygenNotPure (sk : SecretKey) (a : Option PublicKey) :
    Skeleton.Spec.program .keygen sk ≠ pure a := by
  intro he
  let H : Hash := fun _ => 0
  have hb : Spec.blocks H (Skeleton.Spec.program .keygen sk) = 0 := by rw [he, blocks_pure]
  change Spec.blocks H (Spec.keygen frozen sk >>= fun pk => pure (some pk)) = 0 at hb
  rw [blocks_bind, blocks_pure, Nat.add_zero, blocks_keygen] at hb
  exact (by decide : treeB (frozen.layer (frozen.d - 1)) ≠ 0) hb

attribute [local irreducible] Skeleton.Spec.program

private theorem countCharge (sk : SecretKey) (op : MSpec.Domain) (used : ℕ) (ac : MSpec.Range op × ℕ)
    (h : ac ∈ support (count (realImpl sk op) used)) : used + charge op ≤ ac.2 := by
  rcases op with ((coin | q) | (kg | msg))
  · exact countLower _ used ac h
  · change ac ∈ support (count (liftM (World.query (.inr q))) used) at h
    rw [show (liftM (World.query (.inr q)) : WProg _) = (liftM (World.query (.inr q)) : WProg _) >>= pure
      from (bind_pure _).symm, countQuery, mem_support_bind_iff] at h
    obtain ⟨a, _, ha⟩ := h; exact countLower _ _ ac ha
  · exact countLower (realImpl sk (.inr (.inl kg))) used ac h
  · exact countLower (realImpl sk (.inr (.inr msg))) used ac h

private theorem countCoins {α : Type} (p : ProbComp α) (used : ℕ) :
    count (liftM p) used = (fun a => (a, used)) <$> (liftM p : WProg α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [countPure]
  | query_bind n next ih =>
    rw [liftM_bind]; change count ((liftM (World.query (.inl n)) : WProg _) >>= _) used = _
    rw [countQuery, map_bind]; exact bind_congr fun a => ih a

private noncomputable def wp {α : Type} (p : WProg α) (s : Cache) (f : α → Cache → ℝ≥0∞) :=
  expectedValue ((simulateQ Circuit.lazyWorld p).run s) (fun z => f z.1 z.2)

private theorem wpPure {α : Type} (a : α) (s : Cache) (f : α → Cache → ℝ≥0∞) :
    wp (pure a) s f = f a s := by simp [wp]

private theorem wpBind {α β : Type} (p : WProg α) (k : α → WProg β) (s : Cache) (f : β → Cache → ℝ≥0∞) :
    wp (p >>= k) s f = wp p s (fun a s' => wp (k a) s' f) := by
  simp only [wp, simulateQ_bind, StateT.run_bind, expectedValue_bind]

private theorem wpMap {α β : Type} (p : WProg α) (k : α → β) (s : Cache) (f : β → Cache → ℝ≥0∞) :
    wp (k <$> p) s f = wp p s (fun a => f (k a)) := by
  simp only [map_eq_pure_bind, wpBind, wpPure]

private theorem wpErase {α : Type} (p : WProg α) (used : ℕ) (s : Cache) (f : α → Cache → ℝ≥0∞) :
    wp p s f = wp (count p used) s (fun ac => f ac.1) := by
  calc _ = wp (Prod.fst <$> count p used) s f := by rw [countErase]
       _ = _ := wpMap _ _ _ _

private theorem wpMono {α : Type} (p : WProg α) (s : Cache) {f g : α → Cache → ℝ≥0∞}
    (h : ∀ a ∈ support p, ∀ s', f a s' ≤ g a s') : wp p s f ≤ wp p s g := by
  apply expectedValue_mono_of_support; intro z hz
  apply h _ (support_simulateQ_run'_subset Circuit.lazyWorld p s ?_)
  rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩

private theorem wpZero {α : Type} (p : WProg α) (s : Cache) : wp p s (fun _ _ => 0) = 0 := by
  simp [wp, expectedValue_def]

private theorem wpEvent {α : Type} (p : WProg α) (s : Cache) (ev : α → Prop) [DecidablePred ev] :
    Pr[ev | (simulateQ Circuit.lazyWorld p).run' s] = wp p s (fun v _ => if ev v then 1 else 0) := by
  rw [← expectedValue_ite_one, StateT.run'_eq, expectedValue_map]; rfl

private theorem wpCoins {α : Type} (p : ProbComp α) (s : Cache) (f : α → Cache → ℝ≥0∞) :
    wp (liftM p) s f = expectedValue p (fun a => f a s) := by
  have hl : (simulateQ Circuit.lazyWorld (liftM p : WProg α)).run s = (fun a => (a, s)) <$> p := by
    induction p using OracleComp.inductionOn with
    | pure a => simp
    | query_bind n next ih =>
      rw [liftM_bind]; change (simulateQ Circuit.lazyWorld ((liftM (World.query (.inl n)) : WProg _) >>= _)).run s = _
      rw [run_simulateQ_query_bind, map_bind]
      change ((fun a => (a, s)) <$> (liftM (unifSpec.query n) : ProbComp _) >>= _) = _
      simp only [map_eq_pure_bind, bind_assoc, pure_bind] at ih ⊢
      exact bind_congr fun a => ih _
  rw [wp, hl, expectedValue_map]

private def within {α : Type} (win : α → Bool) (Q : ℕ) (ac : α × ℕ) : ℝ≥0∞ :=
  if win ac.1 = true ∧ ac.2 ≤ Q then 1 else 0

private def succeeds {α : Type} (win : α → Bool) : Option α → ℝ≥0∞
  | some x => if win x then 1 else 0
  | none => 0

private theorem tooLate {α : Type} (p : WProg α) (win : α → Bool) (Q used : ℕ) (s : Cache) (hu : Q < used) :
    wp (count p used) s (fun ac _ => within win Q ac) ≤ 0 := by
  rw [← wpZero (count p used) s]; apply wpMono; intro ac ha s'
  have hn := countLower p used ac ha
  simp [within, show ¬ ac.2 ≤ Q by omega]

private theorem runCut {α : Type} (sk : SecretKey) (p : MProg α) (win : α → Bool) (Q used budget : ℕ)
    (s : Cache) (hb : Q ≤ used + budget) :
    wp (count (simulateQ (realImpl sk) p) used) s (fun ac _ => within win Q ac) ≤
      wp (simulateQ (realImpl sk) (cut charge p budget)) s (fun o _ => succeeds win o) := by
  induction p using OracleComp.inductionOn generalizing used budget s with
  | pure a =>
    simp only [cut_pure, simulateQ_pure, countPure, wpPure, within, succeeds]
    split_ifs <;> simp_all
  | query_bind op next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, countBind, wpBind, cut_query]; split
    · rename_i hq
      rw [simulateQ_bind, simulateQ_spec_query, wpBind, wpErase (realImpl sk op) used]
      apply wpMono; intro ac ha s'
      have hn := countCharge sk op used ac ha
      exact ih ac.1 ac.2 (budget - charge op) s' (by omega)
    · rename_i hq
      rw [simulateQ_pure, wpPure]; change _ ≤ 0
      rw [← wpZero (count (realImpl sk op) used) s]; apply wpMono; intro ac ha s'
      have hn := countCharge sk op used ac ha
      exact tooLate _ _ Q ac.2 s' (by omega)

private abbrev advReal (sk : SecretKey) :
    QueryImpl (World + SigningSpec sizes) (WriterT (SigningLog sizes) WProg) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) WProg) +
    ShrincsSecurityGame.signingOracle Skeleton.Spec.program sk

private theorem advStep (sk : SecretKey) (op : (World + SigningSpec sizes).Domain) :
    simulateQ (realImpl sk) (advM op).run = (advReal sk op).run := by
  cases op with
  | inl t =>
    change simulateQ (realImpl sk) ((fun x => (x, [])) <$> (liftM (MSpec.query (.inl t)) : MProg _)) =
      (fun x => (x, [])) <$> (liftM (World.query t) : WProg _)
    rw [simulateQ_map, simulateQ_spec_query]; rfl
  | inr m =>
    change simulateQ (realImpl sk) (signImplM.withLogging m).run =
      (ShrincsSecurityGame.signingOracle Skeleton.Spec.program sk m).run
    rw [QueryImpl.run_withLogging_apply, ShrincsSecurityGame.signingOracle_run]
    simp only [signImplM, signM, simulateQ_bind, simulateQ_pure, simulateQ_spec_query]; rfl

private theorem realInteract (sk : SecretKey) {α : Type} (p : OracleComp (World + SigningSpec sizes) α) :
    simulateQ (realImpl sk) (simulateQ advM p).run = (simulateQ (advReal sk) p).run := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind op next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, simulateQ_map, advStep, ih]

private theorem realHash (sk : SecretKey) {α : Type} (p : OracleComp HashSpec α) :
    simulateQ (realImpl sk) (simulateQ (fun q => probeM q) p) = (liftM p : WProg α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, probeM, liftM_bind]
    exact bind_congr fun a => ih a

private theorem contractGame (a : Adversary sizes) : ShrincsSecurityGame.game Skeleton.Spec.program a =
    (liftM ($ᵗ SecretKey : ProbComp SecretKey) : WProg SecretKey) >>= fun sk =>
      (realImpl sk (.inr (.inl ()))) >>= fun pk =>
        Prod.fst <$> simulateQ (realImpl sk) (mrest a pk) := by
  unfold ShrincsSecurityGame.game; refine bind_congr fun sk => ?_; refine bind_congr fun pk => ?_
  cases pk with
  | none => simp [mrest]
  | some pk =>
    simp only [mrest, simulateQ_bind, map_bind, minteract, realInteract, ShrincsSecurityGame.interact]
    refine bind_congr fun r => ?_; cases hr : r.1 with
    | none => simp
    | some forgery => simp only [mcheck, simulateQ_bind, realHash, simulateQ_pure, map_bind, map_pure]

private theorem noLog {α : Type} (p : MProg α) (qs : List MSpec.Domain) :
    Prod.fst <$> (simulateQ (AssemblyCut.logImpl charge) p).run qs = p := by
  induction p using OracleComp.inductionOn generalizing qs with
  | pure a => simp
  | query_bind op next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, AssemblyCut.logImpl,
      StateT.run_modify, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun a => ih _ _

private theorem logProject {α : Type} (sk : SecretKey) (p : MProg α) (qs : List MSpec.Domain) (s : Cache)
    (f : α → Cache → ℝ≥0∞) :
    wp (simulateQ (realImpl sk) ((simulateQ (AssemblyCut.logImpl charge) p).run qs)) s (fun z => f z.1) =
      wp (simulateQ (realImpl sk) p) s f := by
  calc _ = wp (Prod.fst <$> simulateQ (realImpl sk) ((simulateQ (AssemblyCut.logImpl charge) p).run qs)) s f :=
            (wpMap _ _ _ _).symm
       _ = _ := by rw [← simulateQ_map, noLog]

private theorem countLaw {α : Type} (p : WProg α) :
    (simulateQ Circuit.lazyWorld (count p 0)).run' ∅ = (simulateQ countedOracle p).run.run' ∅ := by
  rw [show Circuit.lazyWorld = ShrincsTranscript.shared from rfl, SecBase.FixedCount.project]
  simpa only [Nat.zero_add] using SecBase.Cutoff.run_counted p ∅

private theorem successVerdict (o : Option (Bool × List Message)) :
    (if o.map Prod.fst = some true then (1 : ℝ≥0∞) else 0) = succeeds Prod.fst o := by
  rcases o with _ | ⟨b, msgs⟩ <;> first | rfl | cases b <;> rfl

theorem h1Cut : AssemblyStatements.H1Cut := by
  intro a Q hQ
  classical
  rw [ShrincsSecurityGame.experiment, ← countLaw, wpEvent, contractGame, countBind, countCoins,
    wpBind, wpMap, wpCoins, probEvent_bind_eq_expectedValue]
  apply expectedValue_mono; intro sk
  rw [wpEvent, countBind, wpBind]; simp only [cutG, keygenM, simulateQ_bind, simulateQ_spec_query]
  rw [wpBind, wpErase (realImpl sk (.inr (.inl ()))) 0]; apply wpMono; intro ac hk s
  have hn := countHash (Skeleton.Spec.program .keygen sk) (keygenNotPure sk) 0 ac hk
  rw [countMap, wpMap]
  simp only [successVerdict]
  rw [logProject sk (cut charge (mrest a ac.1) (Q - 1)) [] s (fun o _ => succeeds Prod.fst o)]
  exact runCut sk (mrest a ac.1) Prod.fst Q ac.2 (Q - 1) s (by omega)

end ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs.h1Cut
