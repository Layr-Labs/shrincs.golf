import ShrincsGolfCandidate.Match.UnsentBind
import ShrincsGolfCandidate.Match.RedBillDet9
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJStep
import ShrincsGolfCandidate.S2795.RedDetMain

/-! Fixed-game comparison with refreshed folded leaves. The extraction
law is used only after the real verifier accepts a fresh forgery. -/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2769.Security (ofQ)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (asked BIAS gameSk count_lift simulateQ_fixed_lift footprint_lift_subset finite_bitVec256 within within_prob exists_cover sim_liftM)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

noncomputable def verifyAfter (pk : PublicKey) : Option (Forgery Sizes69) → OracleComp (World + SigningSpec Sizes69) Unit
  | none => pure ()
  | some f => asForger (verifyIdeal pk f.message f.signature) >>= fun _ => pure ()

/-! ### Fixed secrets, fixed hash -/

/-- The real game after the forger. -/
def gameEnd (pk : PublicKey) (x : Option (Forgery Sizes69) × Log) : OracleComp World Bool :=
  match x.1 with
  | none => pure false
  | some f => liftM (checkForgery (sizes := Sizes69) Red.idealProgram pk x.2 f) >>= fun b => pure (decide x.2.WithinLifetime && b)

/-- State the final boolean test for an arbitrary verifier to avoid
reducing the concrete decoder during kernel checking. -/
private def checked (p : OracleComp HashSpec Bool) (b : Bool) : OracleComp HashSpec Bool :=
  ((fun ok => if ok then some () else none) <$> p : OracleComp HashSpec (Option Unit)) >>=
    fun o => pure (o.isSome && b)

private theorem checked_end (h : Hash) (Q u : Nat) (p : OracleComp HashSpec Bool)
    (a b : Bool) :
    runFixed h ((liftM (checked p b) : OracleComp World Bool) >>= fun r => pure (a && r)) u >>= within Q =
      pure (decide ((a = true ∧ evalWithAnswerFn h p = true ∧ b = true) ∧ u + calls h p ≤ Q)) := by
  have e1 : evalWithAnswerFn h (checked p b) = (evalWithAnswerFn h p && b) := by
    unfold checked
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_pure]
    cases evalWithAnswerFn h p <;> rfl
  have e2 : calls h (checked p b) = calls h p := by
    unfold checked
    rw [calls_bind, calls_map]; rfl
  rw [runFixed_bind, runFixed_liftM, e1, e2]
  generalize evalWithAnswerFn h p = ok
  generalize u + calls h p = n
  refine (congrArg (· >>= within Q) (pure_bind _ _)).trans ((pure_bind _ _).trans ?_)
  unfold within
  congr 1
  simp only [Bool.and_eq_true]

/-- What the real game does after the forger, in closed form. -/
theorem end_eq (h : Hash) (pk : PublicKey) (Q : Nat) (f : Forgery Sizes69) (log : Log) (u : Nat) :
    runFixed h (gameEnd pk (some f, log)) u >>= within Q = pure (decide ((log.length ≤ LIFETIME ∧ evalWithAnswerFn h (verifyIdeal pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls h (verifyIdeal pk f.message f.signature) ≤ Q)) := by
  have hh := checked_end h Q u (verifyIdeal pk f.message f.signature)
    (decide log.WithinLifetime) (decide (¬ log.Contains f.message f.signature))
  simp only [decide_eq_true_eq] at hh
  exact hh

/-- Calls of the message hash are never open. -/
theorem openAns_hMsg {w : Plant} {raw : CtrTab} {sd : List GoodDigest} {sw : Words} {q : Query} {a : MRVal × Message} (h : hMsgFrameM q = some a) :
    openAns w raw sd sw q = none := by
  have ht := queryTag_of_hMsgFrameM h
  obtain ⟨n1,n2,n3⟩ := PkG.no_circuit (show S2795.Wire.queryTag q ≠ S2795.TAG_CIRCUIT by rw [ht]; decide)
  have n4 : wotsFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_wots] at ht; exact absurd ht (by decide)
  have n5 : guardFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun g hg => by
    rw [← (S2795.Red.decodeBy_spec hg).2,g.physical,PkACD.queryTag_siteQuery] at ht
    exact absurd ht (by decide)
  have n6 : rootRepFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    obtain ⟨-, rfl⟩ := S2795.Red.decodeBy_spec ha
    rw [rootRepQuery, S2795.Wire.queryTag_wireHRep] at ht
    exact absurd ht (by decide)
  simp only [openAns, n1, n2, n3, n4, n5, n6]

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa

/-- The detached game after the forger. -/
noncomputable def detEnd (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash) (pk : PublicKey) : DetOut (Option (Forgery Sizes69)) → ProbComp DetSt
  | (none, st) => pure st
  | (some (f, rem, srem), st) => Prod.snd <$> simulateQ (fixed base) (detRun w pm raw (verifyAfter pk f) rem srem st)

omit hpa in
theorem detGame_eq (Q : Nat) (adv : Adversary Sizes69) : simulateQ (fixed base) (detGame w pm raw Q adv) =
    simulateQ (fixed base) (detRun w pm raw (adv w.pk) Q LIFETIME ⟨[], [], []⟩) >>= detEnd w pm raw base w.pk := by
  unfold detGame withVerify
  rw [detRun_bind, simulateQ_map, simulateQ_bind, map_bind]
  refine bind_congr fun o => ?_
  rcases o with ⟨_ | ⟨f, rem, srem⟩, st⟩
  · change Prod.snd <$> simulateQ (fixed base) (pure _) = _
    rw [simulateQ_pure, map_pure]; rfl
  · rfl

omit hpa in
theorem detEnd_bad (pk : PublicKey) (o : Option (Option (Forgery Sizes69) × Nat × Nat)) (st : DetSt) (hb : Struck w raw st) :
    Pr[Average.wins w raw | detEnd w pm raw base pk (o, st)] = 1 := by
  rw [probEvent_eq_one_iff]
  refine ⟨by simp, fun y hy => .inl (.inl (.inl ?_))⟩
  rcases o with _ | ⟨f, rem, srem⟩
  · change y ∈ support (pure st) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy; rw [hy]; exact hb
  · change y ∈ support (Prod.snd <$> _) at hy
    rw [support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hb.more (det_stays w pm raw base _ _ _ _ x hx)

/-- **The verifier accepts something new**: then the detached game is won. -/
theorem end_le (hT : TreesOk w.vals w.sr) (Q : Nat) (a : Option (Forgery Sizes69)) (log : Log) (u rem srem : Nat) (st : DetSt)
    (hi : DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw log st) (hu : Q ≤ u + rem) :
    Pr[= true | runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd w.pk (a, log)) u >>= within Q] ≤
      Pr[Average.wins w raw | detEnd w pm raw (refresh w base) w.pk (some (a, rem, srem), st)] := by
  rcases a with _ | f
  · change Pr[= true | pure (false, u) >>= within Q] ≤ _
    simp [within]
  rw [end_eq]
  by_cases hw : (log.length ≤ LIFETIME ∧ evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (verifyIdeal w.pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls (planted w.key (w.tab pa pm raw) base) (verifyIdeal w.pk f.message f.signature) ≤ Q
  swap
  · rw [decide_eq_false hw]; simp
  obtain ⟨⟨-, hver, hnew⟩, hc⟩ := hw
  refine probOutput_le_one.trans (le_of_eq (Eq.symm ?_))
  obtain ⟨o, st', e, hm, hr⟩ := verify_step (α := Bool) hpa (verifyIdeal w.pk f.message f.signature) srem hi (rem := rem) (by omega)
  have e2 : detEnd w pm raw (refresh w base) w.pk (some (some f, rem, srem), st) = pure st' := by
    change Prod.snd <$> simulateQ (fixed (refresh w base)) (detRun w pm raw (asForger _ >>= fun _ => pure ()) rem srem st) = _
    rw [e, map_pure]
  have hwin : Average.wins w raw st' := by
    rcases hr with hb | ⟨hi', hk⟩
    · exact .inl (.inl (.inl hb))
    rcases extract UBind.binding hpa pm base hT st'.sigs st'.checks f.message f.signature (fun x hx => (hi'.sigs x hx).1) (fun ch hch => (hi'.checks ch hch).2) hver
      (fun x hx e => hnew (by rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]; exact (hi'.sigs x hx).2))
      (fun q hq => (hk q hq).imp id fun a => a.imp (fun ⟨r, m, e, _⟩ => by rw [e, hMsgFrameM_wireHMsg]; rfl) fun a => a.2) with h1 | ⟨r, g, hq, hd, hcov, hal, hn⟩
    · exact .inl h1
    · refine .inr ⟨(r, f.message, planted w.key (w.tab pa pm raw) base (wireHMsg (widen r) f.message)), ?_, g, hd, hal, hcov, hn⟩
      rcases hk _ hq with a | ⟨r', m', e, a⟩ | ⟨a, -⟩
      · rw [openAns_hMsg (hMsgFrameM_wireHMsg _ _)] at a; cases a
      · obtain ⟨e1, rfl⟩ := wireHMsg_inj e; obtain rfl := widen_inj e1; exact a
      · rw [hMsgFrameM_wireHMsg] at a; cases a
  rw [e2]; simp [hwin]

/-- **Fixed secrets, fixed hash.** -/
theorem compare (hT : TreesOk w.vals w.sr) (Q : Nat) (adv : Adversary Sizes69) (hall : ∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed (planted w.key (w.tab pa pm raw) base)) (count (gameSk (sizes := Sizes69) Red.idealProgram adv w.key) 0)] ≤
      Pr[Average.wins w raw | simulateQ (fixed (refresh w base)) (detGame w pm raw Q adv)] := by
  have hpk : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (Red.idealProgram .keygen w.key) = some w.pk := by
    change evalWithAnswerFn _ (some <$> keygenIdeal w.key) = _
    rw [evalWithAnswerFn_map, Red.eval_keygen_planted,Plant.tab_vals hpa]; rfl
  have e : runFixed (planted w.key (w.tab pa pm raw) base) (gameSk (sizes := Sizes69) Red.idealProgram adv w.key) 0 >>= within Q =
      realK (planted w.key (w.tab pa pm raw) base) w.key (fun x => runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd w.pk x.1) x.2 >>= within Q)
        (adv w.pk) [] (0 + calls (planted w.key (w.tab pa pm raw) base) (Red.idealProgram .keygen w.key)) := by
    unfold gameSk realK
    rw [runFixed_bind, runFixed_liftM, hpk, pure_bind]
    dsimp only
    rw [runFixed_bind, bind_assoc]
    refine bind_congr fun r => ?_
    obtain ⟨⟨_ | f, log⟩, n⟩ := r <;> rfl
  rw [← within_prob]
  change Pr[= true | runFixed _ _ 0 >>= within Q] ≤ _
  rw [e, detGame_eq]
  let H := planted w.key (w.tab pa pm raw) base
  let K := fun x : (Option (Forgery Sizes69) × Log) × Nat =>
    runFixed H (gameEnd w.pk x.1) x.2 >>= within Q
  refine interact_le (Q := Q) (K := K) (kD := detEnd w pm raw (refresh w base) w.pk) (E := Average.wins w raw)
    hpa hT hall (fun x hx => ?_) (detEnd_bad w.pk) (end_le hpa hT Q)
    (adv w.pk) [] (0 + calls H (Red.idealProgram .keygen w.key)) Q LIFETIME ⟨[],[],[]⟩
    ⟨fun _ hx => (nomatch hx), fun _ hx => (nomatch hx)⟩ (Nat.le_add_left _ _) le_rfl
  dsimp only [K,H]
  obtain ⟨⟨_ | f, log⟩, u⟩ := x
  · change Pr[= true | pure (false, u) >>= within Q] = 0
    simp [within]
  · rw [end_eq, decide_eq_false]
    · simp
    · dsimp only at hx; omega
end

/-- The signer and verifier use the planted oracle. The detached game
receives the unused canonical leaf answers from the same plant. -/
theorem game_le : RefreshedGame refresh :=
  fun _ _ _ _ _ hpa => compare hpa

end ShrincsGolfCandidate.S2769.Red.PkJ

namespace ShrincsGolfCandidate.S2769.Red.PkJ.Exchange
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Red S2769.Scheme S2769.SaltCore
open S2795.Budgets (OnlyQueries extend tableDraw)
open S2795.Wire
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Red (simulateQ_fixed_congr)
open S2769.BudU (tkl adr_circ)
open S2795.Transfer
open scoped ENNReal
noncomputable section
open Classical

section
/-- For a fixed finite set of addresses, exchange the answers outside
the search tape with the corresponding cells in the detached table. -/
def replace (w : Plant) (g : Leak.LeafDraw) : Plant :=
  { w with av := fun s => if Examined w s then w.av s else g s }

variable (w : Plant) (g : Leak.LeafDraw)
local notation "b" => replace w g

theorem vals : (b).vals = Leak.refresh w.vals (b).av := by
  have he : (Leak.refresh w.vals (b).av).av = (b).av := by
    funext s
    cases s <;> first | exact (if_pos trivial).symm | rfl
  change _ = CircuitVals.mk _ _ (Leak.refresh w.vals (b).av).av
  rw [he]; rfl

theorem on_tape {α : Type} {P : Query → Prop} {a c : Memo.Fixed} (f : Nat → Memo.Raw)
    (p : OracleComp HashSpec α) (ks : List Query) (hp : OnlyQueries P p)
    (eq : ∀ q ∈ (Memo.run a f p ks).tape, P q → c q = a q) :
    Memo.run c f p ks = Memo.run a f p ks := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => rfl
  | query_bind q k ih =>
    change P q ∧ ∀ x, OnlyQueries P (k x) at hp
    erw [Memo.query] at eq
    erw [Memo.query,Memo.query]
    dsimp only at eq ⊢
    have e := eq q List.mem_cons_self hp.1
    have h1 : Memo.answer c f ks q = Memo.answer a f ks q := by rw [Memo.answer,Memo.answer,e]
    have h2 : Memo.insert c ks q = Memo.insert a ks q := by rw [Memo.insert,Memo.insert,e]
    rw [h1,h2,ih _ _ (hp.2 _) (fun r hr => eq _ (List.mem_cons_of_mem _ hr))]

theorem run (t : STree) : treeRun (b).vals ((b).sr t) t = treeRun w.vals (w.sr t) t := by
  rw [vals,treeRun,treeRun,refresh_prog]
  refine on_tape _ _ _ (Unsent4.program w.vals t) ?_
  intro q hq ht
  rw [Leak.slot_eq,PkF.slot_raw]
  cases hs : Leak.slot w.vals q with
  | none => rfl
  | some s =>
    obtain ⟨l,tr,lf,n,rfl⟩ := Red.slot_leaf hs
    obtain rfl := slot_tree ht hs
    have hm : Examined w (.htLeaf l tr lf n) := by
      rw [Examined,Leak.slot_key hs]
      exact hq
    exact congrArg some (if_pos hm)

theorem examined (s : Site) : Examined (b) s = Examined w s := by
  cases s <;> simp only [Examined]
  rw [run,canonicalQuery,canonicalQuery,vals,Leak.refresh_parents]

theorem pair (t : STree) : pairA (b).vals ((b).sr t) t = pairA w.vals (w.sr t) t :=
  congrArg Memo.Run.out (run w g t)

theorem calls (t : STree) : callsOf (b).vals ((b).sr t) t = callsOf w.vals (w.sr t) t :=
  congrArg Memo.Run.keys (run w g t)

theorem readAt (t q) : (b).readAt t q = w.readAt t q := by
  rw [Plant.readAt,Plant.readAt,calls]
  rfl

theorem words (raw) : wordsOf (b).vals (b).sr raw = wordsOf w.vals w.sr raw := by
  funext f
  simp only [wordsOf,PkG.word_read,topA,pair,readAt]

theorem top : pairOf (b).vals ((b).sr topTree) topTree = pairOf w.vals (w.sr topTree) topTree := by
  rw [← pairA_none up_top,← pairA_none up_top,pair]

theorem root : rootPair (b).vals (b).sr = rootPair w.vals w.sr := by
  simp only [rootPair,topPair,top]

theorem carry : l3CarryOf (b).vals (b).sr = l3CarryOf w.vals w.sr := by
  unfold l3CarryOf; rw [top]

theorem selected (t k i) : (b).selected t k i = w.selected t k i := by
  simp only [Plant.selected,chosenA,pair]

theorem input (t k i) : (b).input t k i = w.input t k i := by
  rw [Plant.input,Plant.input,selected,vals]
  refine congrArg _ (PkE.SameSearch.made_congr _ _ _ _ _ ?_)
  intro u e
  obtain ⟨p,rfl,hi,_,rfl⟩ := PkE.inputs_cases e
  rfl

theorem off_leaf (p : PosN) (q : Query) (hq : tkl q % 4096 ≠ 256) :
    (b).searchHash (.fts p) q = w.searchHash (.fts p) q := by
  have hn : ∀ v, fixedLeaf v q = none := by
    intro v
    unfold fixedLeaf
    split
    · rename_i l tr lf n xs hf
      have hh := (adr_circ 1 (by decide) 1 l.val tr.val lf.val 0 n.val xs).1
      rw [← (S2795.Red.decodeBy_spec hf).2] at hq
      dsimp only [siteQuery,Fold.wireFoldLeaf] at hq
      rw [hh] at hq
      omega
    · rfl
  rw [Plant.searchHash,Plant.searchHash,calls,Memo.oracle,Memo.oracle,Memo.answer,Memo.answer,hn,hn]
  rfl

theorem start (p : PosN) (k i) : (b).start (.fts p) k i = w.start (.fts p) k i := by
  rw [Plant.start,Plant.start,input]
  refine congrArg (fun f => Option.map f _) ?_
  funext x
  obtain ⟨n,a,y⟩ := x
  dsimp only
  apply congrArg chainNodeOf
  apply off_leaf
  have hh := (PkACD.node_inside ⟨.fts p,k,i,n,a,y⟩).1
  change ((tkl ((STree.fts p).ask k i n a y) = _ ∧ _ ∨ _ ∧ _) ∨ _) at hh
  simp only [NodeCall.q] at hh
  omega

theorem chain (p : PosN) (o d i : Nat) : ∀ n k x,
    evalWithAnswerFn ((b).searchHash (.fts p)) (ftsChainM p.val 0 o d i k n x) =
    evalWithAnswerFn (w.searchHash (.fts p)) (ftsChainM p.val 0 o d i k n x)
  | 0,_,_ => by rw [ftsChainM,evalWithAnswerFn_pure,evalWithAnswerFn_pure]
  | n+1,k,x => by
    have hh : tkl (wireBgsGuard p.val 0 o d i k x) = 768 :=
      (adr_circ 1 (by decide) _ _ _ _ _ _ _).1.trans (by rfl)
    rw [ftsChainM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
      evalWithAnswerFn_hQuery,off_leaf w g _ _ (by rw [hh];decide),chain p o d i n]

theorem guard (p o d i st) : (b).guardAt p o d i st = w.guardAt p o d i st := by
  simp only [Plant.guardAt,start,chain]

theorem early (ds ws c) : EarlyNode ds ws c (b) = EarlyNode ds ws c w := by
  have e : (b).input = w.input := funext fun _ => funext fun _ => funext fun _ => input w g _ _ _
  unfold EarlyNode
  rw [calls,e]

theorem hit (c : NodeCall) (y) : HitNode c y (b) = HitNode c y w := by
  obtain ⟨t,k,i,n,a,z⟩ := c
  cases t <;> simp only [HitNode,start,selected]

theorem merge (p r o i) :
    labelNode (Leak.refresh w.vals (b).av) (.inr (.bgsMerge p r o i)) =
    labelNode w.vals (.inr (.bgsMerge p r o i)) := by
  simp only [labelNode,siteValue,Site.sources]
  split_ifs <;> rfl

theorem edge (p r o d i st hs) :
    labelNode (b).vals (edgeLabel p r o d i st hs) =
    labelNode w.vals (edgeLabel p r o d i st hs) := by
  rw [vals]
  cases st with
  | zero => rw [edgeLabel]; split_ifs <;> first | rfl | exact merge w g _ _ _ _
  | succ => rfl

theorem parent (s : Site) (u : Label) (hu : u ∈ parents s) :
    labelNode (b).vals u = labelNode w.vals u := by
  rw [vals]
  cases s with
  | bgsGuard _ _ _ st =>
    obtain rfl := List.mem_singleton.mp hu
    obtain ⟨_ | n,_⟩ := st <;> rfl
  | bgsMerge | bgsNode =>
    rcases List.mem_cons.mp hu with rfl | h
    · rfl
    · obtain rfl := List.mem_singleton.mp h; rfl
  | bgsEdge =>
    obtain rfl := List.mem_singleton.mp hu
    rw [← vals,edge]
  | htF =>
    rcases List.mem_cons.mp hu with rfl | h
    · exact Leak.refresh_chain ..
    split at h
    · cases h
    rw [foldEnds] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Leak.refresh_chain ..
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact Leak.refresh_chain ..
    · cases h
  | htLeaf =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact Leak.refresh_chain ..

theorem hidden (ds ws s xs) : HiddenMatch (b).vals ds ws s xs = HiddenMatch w.vals ds ws s xs := by
  unfold HiddenMatch
  apply propext
  refine and_congr Iff.rfl ?_
  exact ⟨fun h i u he hn => by rw [← parent w g s u (List.mem_of_getElem? he)]; exact h i u he hn,
    fun h i u he hn => by rw [parent w g s u (List.mem_of_getElem? he)]; exact h i u he hn⟩

theorem output (s : Site) (y) : s.output y (b) = s.output y w := by
  cases s with
  | htLeaf => simp only [Site.output,selected]
  | bgsMerge => simp only [Site.output]; rw [vals,merge]
  | _ => simp only [Site.output]; rw [vals]; rfl

theorem bad (T ds ws q y) : queryBad T ds ws q y (b) = queryBad T ds ws q y w := by
  have he (f) : parentCarry (b).vals (b).sr f = parentCarry w.vals w.sr f := by
    simp only [parentCarry,pair]
  have hg (a : GuardRead) : a.bad ds y (b) = a.bad ds y w := by simp only [GuardRead.bad,guard]
  unfold queryBad
  rcases frame q with _ | ⟨s,xs⟩
  swap
  · exact congrArg₂ Or (hidden w g _ _ _ _) (output w g _ _)
  cases nodeFrame q with
  | some c => exact congrArg₂ Or (early w g _ _ _) (hit w g _ _)
  | none =>
    rcases rootFrame q with _ | _
    swap; · rfl
    rcases prfAny q with _ | ⟨_,_⟩
    swap; · rfl
    rcases S2795.Red.prfMsgFrame q with _ | ⟨_,_⟩
    swap; · rfl
    rcases wotsFrame q with _ | ⟨f,c,x,z⟩ <;> simp only [EarlyMsg,calls,he,hg]

theorem synthetic (cs) : SynHit (b) cs = SynHit w cs := by
  have he (s a z : Site) (hs : s.sources = some (a,z)) :
      labelNode (b).vals (.inr s) = labelNode w.vals (.inr s) := by
    rw [vals]
    cases s <;> try cases hs
    exact merge w g _ _ _ _
  apply propext
  constructor <;> rintro ⟨s,a,z,tp,hs,h⟩ <;> refine ⟨s,a,z,tp,hs,?_⟩
  · rwa [he s a z hs] at h
  · rwa [he s a z hs]

theorem wins (raw) : Average.wins (b) raw = Average.wins w raw := by
  funext st
  simp only [Average.wins,J8.strike,Struck,Check.bad,HWin,words,bad,carry,synthetic]
  rfl

theorem edgeOut_eq (x r d) : edgeOut (b) x r d = edgeOut w x r d := by
  unfold edgeOut staticEdge
  split_ifs <;> simp only [guard,edge]

theorem guardVal_eq (p o i st) : guardVal (b).vals p o i st = guardVal w.vals p o i st := by
  rw [vals]
  unfold guardVal
  split <;> cases st <;> rfl

theorem fts (x) : ftsOut (b) x = ftsOut w x := by
  have he : edgeOut (b) x = edgeOut w x := funext fun _ => funext fun _ => edgeOut_eq w g x _ _
  simp only [ftsOut,selected,guardVal_eq,input,he]

theorem layer (f x) : layerOut (b) f x = layerOut w f x := by
  simp only [layerOut,pair]
  rw [vals]
  simp only [Leak.refresh_chain]

theorem sig (W r x) : sigOf (b) W r x = sigOf w W r x := by
  simp only [sigOf,fts,layer]

theorem sign (pm raw st m) : detSign (b) pm raw st m = detSign w pm raw st m := by
  have he : signDone (b) raw st m = signDone w raw st m := by
    funext x
    rcases x with _ | ⟨r,x⟩
    · rfl
    · rw [signDone,signDone,words,sig]
  rw [detSign,detSign,words,carry,he]

theorem labels (s) :
    (parents s).map (labelNode (b).vals) = (parents s).map (labelNode w.vals) :=
  List.map_congr_left (parent w g s)

theorem canon (s) : canonicalQuery (b).vals s = canonicalQuery w.vals s := by
  rw [canonicalQuery,canonicalQuery,labels]

theorem unused_eq (q) : unused (b) q = unused w q := by
  rcases he : frame q with _ | ⟨s,xs⟩
  · simp only [unused,he]
  · simp only [unused,he]
    rw [labels,examined]

theorem answers (raw sd sw q) : openAns (b) raw sd sw q = openAns w raw sd sw q := by
  rcases he : frame q with _ | ⟨s,xs⟩
  swap
  · simp only [openAns,he]
    rw [labels,examined]
    split
    · rename_i h
      exact congrArg some (if_pos h.2.2)
    · rfl
  have hh (f) : parentCarry (b).vals (b).sr f = parentCarry w.vals w.sr f := by
    simp only [parentCarry,pair]
  have hg (a : GuardRead) : a.hidden sd (b) = a.hidden sd w := by simp only [GuardRead.hidden,guard]
  have hor (t v) : openRead (b) t q v = openRead w t q v := by rw [openRead,openRead,readAt]
  simp only [openAns,he,root,hh,hor,early,hg]
  rfl

theorem call (raw st q) : detCall (b) raw st q = detCall w raw st q := by
  rw [detCall,detCall,words,answers]

theorem detached (pm raw) {α : Type} (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ rem srem st, detRun (b) pm raw p rem srem st =
      detRun w pm raw p rem srem st := by
  induction p using OracleComp.inductionOn with
  | pure => intros; rw [detRun_pure,detRun_pure]
  | query_bind q k ih =>
    intro rem srem st
    rcases q with (c | q) | m
    · rw [detRun_coin,detRun_coin]
      exact bind_congr fun x => ih x _ _ _
    · cases rem with
      | zero => rw [detRun_hash_zero,detRun_hash_zero]
      | succ rem =>
        rw [detRun_hash,detRun_hash,call]
        exact bind_congr fun x => ih _ _ _ _
    · cases rem with
      | zero => simp only [detRun_sign_stop _ _ _ _ _ _ _ _ (.inl rfl)]
      | succ rem =>
        cases srem with
        | zero => simp only [detRun_sign_stop _ _ _ _ _ _ _ _ (.inr rfl)]
        | succ srem =>
          rw [detRun_sign,detRun_sign,sign]
          exact bind_congr fun x => ih _ _ _ _

theorem game (pm raw Q adv) :
    detGame (b) pm raw Q adv = detGame w pm raw Q adv := by
  have he : (b).pk = w.pk := by rw [Plant.pk,Plant.pk,root]; rfl
  rw [detGame,detGame,he,detached]

end

section
abbrev Cell (D : Finset Query) := D → BitVec 256

variable {D : Finset Query}

def pull (w : Plant) (z : Cell D) (s : Site) : BitVec 256 :=
  if h : canonicalQuery w.vals s ∈ D then z ⟨_,h⟩ else w.av s

def put (w : Plant) (z : Cell D) : Cell D := fun q =>
  refresh w (extend D ∅ z) q.val

theorem put_at (w : Plant) (z : Cell D) (q : D) :
    put w z q = ((unused w q.val).map w.av).getD (z q) := by
  simp [put,refresh,extend,q.property]

theorem back_plant (w : Plant) (z : Cell D) :
    let a := replace w (pull w z)
    replace a (pull a (put w z)) = w := by
  intro a
  have he : (replace a (pull a (put w z))).av = w.av := by
    funext s
    change (if Examined a s then a.av s else pull a (put w z) s) = w.av s
    rw [examined]
    by_cases h : Examined w s
    · rw [if_pos h]
      exact if_pos h
    rw [if_neg h,pull]
    have hc : canonicalQuery a.vals s = canonicalQuery w.vals s := canon ..
    split
    · rename_i hD
      rw [put_at]
      dsimp only
      rw [show unused w (canonicalQuery a.vals s) = some s by rw [hc,PkG.unused_eq w s h]]
      rfl
    · rename_i hD
      rw [hc] at hD
      change (if Examined w s then w.av s else pull w z s) = _
      rw [if_neg h,pull,dif_neg hD]
  change Plant.mk w.key w.draws w.co (replace a (pull a (put w z))).av w.sr w.rt = w
  rw [he]

theorem back_cells (w : Plant) (z : Cell D) :
    put (replace w (pull w z)) (put w z) = z := by
  funext q
  rw [put_at,unused_eq,put_at]
  cases hu : unused w q.val with
  | none => rfl
  | some s =>
    obtain ⟨he,hm,_⟩ := PkG.unused_spec hu
    change (if Examined w s then w.av s else pull w z s) = z q
    rw [if_neg hm,pull,dif_pos (he.symm ▸ q.property)]
    exact congrArg z (Subtype.ext he)

def swap (D : Finset Query) : (Plant × Cell D) ≃ (Plant × Cell D) :=
  Function.Involutive.toPerm
    (fun p => (replace p.1 (pull p.1 p.2),put p.1 p.2))
    (fun p => Prod.ext (back_plant p.1 p.2) (back_cells p.1 p.2))

theorem swap_average (D : Finset Query) (F : Plant → Cell D → ℝ≥0∞) :
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) fun z =>
      F (replace w (pull w z)) (put w z)) =
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) (F w)) := by
  let _ : SampleableType (Cell D) := S2795.Budgets.tableSampler D
  let _ : SampleableType (Plant × Cell D) := S2795.Red.finSampler _
  have he := S2795.Red.Gen.ev_equiv (swap D) (fun x => F x.1 x.2)
  rw [S2795.Red.Gen.ev_prod,S2795.Red.Gen.ev_prod] at he
  exact he

/-- Only cells in D are exchanged. Agreement on the footprint suffices
even when the unused canonical addresses extend far beyond D. -/
theorem law (D : Finset Query) (pm : MsgTab) (raw : CtrTab) (Q : Nat) (adv : Adversary Sizes69)
    (hd : ∀ w, footprint (detGame w pm raw Q adv) ⊆ D) :
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) fun z =>
      Pr[Average.wins w raw | simulateQ (fixed (refresh w (extend D ∅ z)))
        (detGame w pm raw Q adv)]) =
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) fun z =>
      Pr[Average.wins w raw | simulateQ (fixed (extend D ∅ z))
        (detGame w pm raw Q adv)]) := by
  refine Eq.trans ?_ (swap_average D fun w z =>
    Pr[Average.wins w raw | simulateQ (fixed (extend D ∅ z)) (detGame w pm raw Q adv)])
  congr 1
  funext w
  congr 1
  funext z
  rw [wins,game]
  refine congrArg (fun p => Pr[Average.wins w raw | p]) (simulateQ_fixed_congr _ fun q hq => ?_)
  have hm := hd w hq
  have he : extend D ∅ (put w z) q = put w z ⟨_,hm⟩ := by simp [extend,hm]
  rw [he]
  rfl

end

end
end ShrincsGolfCandidate.S2769.Red.PkJ.Exchange

namespace ShrincsGolfCandidate.S2769.Red.PkJ

theorem refresh_law : RefreshLaw refresh := Exchange.law

theorem reduction : J6.RealBound openAns :=
  reduction_of_refresh refresh refresh_law game_le

end ShrincsGolfCandidate.S2769.Red.PkJ
