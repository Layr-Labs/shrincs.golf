import ShrincsGolfCandidate.V3.SecPlantedTransfer

namespace ShrincsGolfCandidate.V3.SecPlantedTransfer
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec SecCodec BgsCode
open SecFinalTransfer (ResidualCache)
open SecAdvance (Row)
open SecPlanting (Words)
open private replayPrefix_congr from ShrincsGolfCandidate.V3.SecPlantedTransfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem overlay_index (s : SecAdvance.State) (m : Message) (x : BitVec 256)
    (t : Selective2933.Answers) (i : Nat) (hi : i < 2 ^ 25) :
    (s.cache (reqHMsg i (saltNode x) m)).getD (t (Fin.ofNat (2 ^ 25) i)) =
      Selective2933.overlay (SecAdvance.cellMemo s m x) t (Fin.ofNat (2 ^ 25) i) := by
  let c : SecAdvance.Counter := Fin.ofNat (2 ^ 25) i
  have eq : c.val = i := Nat.mod_eq_of_lt hi
  exact congrArg (fun j => (s.cache (reqHMsg j (saltNode x) m)).getD (t c)) eq.symm

attribute [local irreducible] replayPrefix SecAdvance.stop SecAdvance.install in
theorem openUnadvancedHMsgPrefix {α : Type} (E : Finset Query) (m : Message)
    (s : SecAdvance.State) (r : Row) (clear : ¬ SecAdvance.advance s m r)
    (inside : ∀ i < 2 ^ 25, reqHMsg i (saltNode r.1) m ∈ E)
    (run : Option Nat → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E s.cache words
      run (findFtsCtrF h (saltNode r.1) m) h] =
      𝒮[(do
        let tape ← $ᵗ (SecAdvance.Counter → BitVec 256)
        let row := SecAdvance.effective s m (r.1, tape)
        let words ← $ᵗ Words E
        run (SecAdvance.stop row) (SecTransfer.extend E (SecAdvance.install s m row).cache words))] := by
  classical
  let memo := SecAdvance.cellMemo s m r.1
  let cont (row:Row):ProbComp α := do
    let words ← $ᵗ Words E
    run (SecAdvance.stop row) (SecTransfer.extend E (SecAdvance.install s m row).cache words)
  let wire := fun i=>reqHMsg i (saltNode r.1) m
  have install (tape:Selective2933.Answers) :
      replayPrefix wire hmsgAccept (fun i=>(s.cache (wire i)).getD (tape (Fin.ofNat _ i))) (2^25) 0 s.cache =
        (SecAdvance.stop (r.1, Selective2933.overlay memo tape),
          (SecAdvance.install s m (r.1,Selective2933.overlay memo tape)).cache):=by
    refine Eq.trans ?_ (replayHMsg_install s m (r.1,Selective2933.overlay memo tape))
    apply replayPrefix_congr
    intro i _ hi
    have less:i<2^25:=by simpa only [Nat.zero_add] using hi
    exact overlay_index s m r.1 tape i less
  have law:=openFreshHMsgPrefix E m r.1 s.cache inside run
  dsimp only at law
  have initial:𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E s.cache words
      run (findFtsCtrF h (saltNode r.1) m) h] =
      𝒮[($ᵗ Selective2933.Answers) >>=fun t=>cont (r.1,Selective2933.overlay memo t)]:=by
    simpa only [wire,install,findFtsCtrF,show BGS_GM+1=2^25 by rfl,cont] using law
  refine initial.trans ?_
  have exchange:=Selective2933.transplant_law memo
  have eq:=congrArg (fun dist:SPMF Selective2933.Answers=>dist >>=fun a=>𝒮[cont (r.1,a)]) exchange.symm
  have safe (a:Selective2933.Answers):¬SecAdvance.advance s m (r.1,a):=clear
  simpa only [SecAdvance.effective,safe,if_false,←evalSPMF_bind,bind_map_left,Function.comp_def,
    memo,cont] using eq

end ShrincsGolfCandidate.V3.SecPlantedTransfer

namespace ShrincsGolfCandidate.V3.SecFinish
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec SecCodec BgsCode Digits
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction
open SecPlanting (Circuit Words structuredQueries)
set_option backward.isDefEq.respectTransparency false
set_option exponentiation.threshold 512
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-! Digest completions distinguish the public H_MSG cache from the signer's
PRF_MSG values. Both occupy the same completion table at disjoint tags. -/

structure DigestMemo (sk : SecretKey) (memo : QueryCache HashSpec)
    (state : SecAdvance.State) : Prop where
  digest : ∀ q, tagOf q = 3 → memo q = state.cache q
  prf : ∀ m, memo (reqPrfMsg (skPrfOf sk) m) = (state.signed m).map Prod.fst

theorem DigestMemo.initial (sk : SecretKey) :
    DigestMemo sk ∅ SecAdvance.initial := by
  constructor <;> simp [SecAdvance.initial]

theorem digest_prf_ne (sk : SecretKey) (m : Message) {q : Query} (tag : tagOf q = 3) :
    q ≠ reqPrfMsg (skPrfOf sk) m := by
  intro eq
  rw [eq, tagOf_reqPrfMsg] at tag
  contradiction

theorem DigestMemo.raw {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state)
    (q : Query) (tag : tagOf q = 3) (y : BitVec 256) :
    DigestMemo sk (memo.cacheQuery q y) {state with cache := state.cache.cacheQuery q y} := by
  constructor
  · intro p pt
    by_cases same : p = q
    · subst p
      simp only [QueryCache.cacheQuery_self]
    · simpa only [QueryCache.cacheQuery_of_ne _ _ same] using inv.digest p pt
  · intro m
    simpa only [QueryCache.cacheQuery_of_ne _ _ (Ne.symm (digest_prf_ne sk m tag))] using inv.prf m

def withPrfMemo (sk : SecretKey) (memo : QueryCache HashSpec)
    (state : SecAdvance.State) (m : Message) (x : BitVec 256) : SecAdvance.State :=
  {state with cache := memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) x}

theorem DigestMemo.withPrf_digest {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state)
    (m : Message) (x : BitVec 256) {q : Query} (tag : tagOf q = 3) :
    (withPrfMemo sk memo state m x).cache q = state.cache q := by
  simpa only [withPrfMemo, QueryCache.cacheQuery_of_ne _ _ (digest_prf_ne sk m tag)] using inv.digest q tag

theorem DigestMemo.withPrf_advance {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state)
    (m : Message) (r : Row) :
    SecAdvance.advance (withPrfMemo sk memo state m r.1) m r ↔ SecAdvance.advance state m r := by
  unfold SecAdvance.advance
  apply exists_congr
  intro q
  constructor <;> rintro ⟨matched, cached⟩ <;> refine ⟨matched, ?_⟩
  · obtain ⟨i, rfl⟩ := matched
    simpa only [inv.withPrf_digest m r.1 (tagOf_reqHMsg ..)] using cached
  · obtain ⟨i, rfl⟩ := matched
    simpa only [inv.withPrf_digest m r.1 (tagOf_reqHMsg ..)] using cached

open private prfMsg_injective from ShrincsGolfCandidate.V3.SecPlantedTransfer in
theorem DigestMemo.installed {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state) (m : Message) (r : Row) :
    DigestMemo sk (SecAdvance.install (withPrfMemo sk memo state m r.1) m r).cache
      (SecAdvance.install state m r) := by
  constructor
  · intro p tag
    simp only [install_cache, inv.withPrf_digest m r.1 tag]
  · intro n
    have none : programmedAnswer m r (reqPrfMsg (skPrfOf sk) n) = none := by
      cases h : programmedAnswer m r (reqPrfMsg (skPrfOf sk) n) with
      | none => rfl
      | some v =>
        obtain ⟨i, eq⟩ := SecAdvance.programmedAnswer_address h
        have tags := congrArg tagOf eq
        rw [tagOf_reqHMsg, tagOf_reqPrfMsg] at tags
        exact ((by decide : (3 : Nat) ≠ 2) tags).elim
    rw [install_cache, none, Option.none_or]
    change (memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) r.1) (reqPrfMsg (skPrfOf sk) n) =
      (Function.update state.signed m (some r) n).map Prod.fst
    by_cases eq : n = m
    · subst n
      simp only [QueryCache.cacheQuery_self, Function.update_self, Option.map_some]
    · simpa only [Function.update_of_ne eq,
        QueryCache.cacheQuery_of_ne _ _ (fun h => eq (prfMsg_injective (skPrfOf sk) h))] using inv.prf n

theorem open_fresh_prf {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (memo : QueryCache HashSpec) (m : Message) (inside : reqPrfMsg (skPrfOf sk) m ∈ E)
    (fresh : memo (reqPrfMsg (skPrfOf sk) m) = none) (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E memo words)
      run (h (reqPrfMsg (skPrfOf sk) m)) h] =
    𝒮[($ᵗ BitVec 256) >>= fun x => ($ᵗ Words E) >>= fun words =>
      run x (digestHash sk ordinary
        (SecTransfer.extend E (memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) x) words))] := by
  let q := reqPrfMsg (skPrfOf sk) m
  change memo q = none at fresh
  change 𝒮[($ᵗ Words E) >>= fun words =>
    let h := digestHash sk ordinary (SecTransfer.extend E memo words)
    run (h q) h] = _
  have value (h : Hash) : digestHash sk ordinary h q = h q :=
    if_pos (show DigestRegion sk q from Or.inr ⟨m, rfl⟩)
  simpa only [value, randomOracle.run_eq, fresh, bind_assoc, pure_bind] using
    SecTransfer.extend_sample_query E memo q inside (fun x h => run x (digestHash sk ordinary h))

theorem open_fresh_prefix {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec)
    (state : SecAdvance.State) (inv : DigestMemo sk memo state) (m : Message) (x : BitVec 256)
    (clear : ¬ SecAdvance.advance state m (x, fun _ => 0))
    (run : Option Nat → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E (withPrfMemo sk memo state m x).cache words)
      run (findFtsCtrF h (saltNode x) m) h] =
    𝒮[($ᵗ (SecAdvance.Counter → BitVec 256)) >>= fun tape => ($ᵗ Words E) >>= fun words =>
      let row := SecAdvance.effective state m (x,tape)
      let next := SecAdvance.install (withPrfMemo sk memo state m x) m row
      run (SecAdvance.stop row) (digestHash sk ordinary (SecTransfer.extend E next.cache words))] := by
  have eq (h : Hash) :
      findFtsCtrF (digestHash sk ordinary h) (saltNode x) m = findFtsCtrF h (saltNode x) m := by
    unfold findFtsCtrF
    congr 1
    funext c
    rw [digestHash, if_pos (show DigestRegion sk (reqHMsg c (saltNode x) m) from
      Or.inl (tagOf_reqHMsg ..))]
  simp only [eq]
  have eff (tape:SecAdvance.Counter→BitVec 256):
      SecAdvance.effective (withPrfMemo sk memo state m x) m (x,tape)=SecAdvance.effective state m (x,tape):=by
    classical
    have addr:SecAdvance.cellMemo (withPrfMemo sk memo state m x) m x=SecAdvance.cellMemo state m x:=by
      funext c;exact inv.withPrf_digest m _ (tagOf_reqHMsg ..)
    have adv : SecAdvance.advance (withPrfMemo sk memo state m x) m (x,tape) ↔
        SecAdvance.advance state m (x,tape) := inv.withPrf_advance m (x,tape)
    simp only [SecAdvance.effective,adv,addr]
  simpa only [eff] using openUnadvancedHMsgPrefix E m (withPrfMemo sk memo state m x) (x, fun _ => 0)
    (fun bad => clear ((inv.withPrf_advance m _).mp bad))
    (fun i _ => all ((SecPlanting.mem_structuredQueries _).mpr
      (by rw [reqHMsg, qBlock1]; change 0 < 6; decide)))
    (fun ctr h => run ctr (digestHash sk ordinary h))

end ShrincsGolfCandidate.V3.SecFinish
#print axioms ShrincsGolfCandidate.V3.SecFinish.open_fresh_prefix
