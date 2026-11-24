import ShrincsGolfCandidate.ShrincsSecurityShadowRead

/-! An exact split-world reification of the candidate's programmed lifetime
tape and overwrite flag. It can run after presampling the full SHA2 circuit. -/
namespace ShrincsGolfCandidate.ShrincsSecurityReifiedTape
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateEncoding ShrincsPrivateCoupling
open ShrincsSecurityDigestGame
open ShrincsSecurityDigestBudget (actual charge)
open ShrincsSecurityDigestPrior (request)
open ShrincsSecurityDigestCoupled (mismatch)
open ShrincsSecurityLifetimeTape (Row draw install sample)
open ShrincsSecurityShadowRead
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

structure Shadow where
  table : Cache
  tape : List Row
  flagged : Bool

noncomputable def setRow (st : Shadow) (key : ShrincsSha2.Node × Message) (row : Row) (rest : List Row) : Shadow :=
  ⟨install st.table key row,rest,st.flagged || mismatch st.table (.inr key) row⟩

noncomputable def handler : QueryImpl Marked (StateT Shadow Raw)
  | .inl (.inl coin) => fun st => do
      let v ← query (spec:=SplitWorld) (.inl coin)
      return (v,st)
  | .inl (.inr i) => fun st => do
      let (v,t) ← read i st.table
      return (v,{ st with table := t })
  | .inr key => fun st => match st.table (.inr (.inr key.2)) with
      | some r => do
          let (d,t) ← read (.inl (request key.1 key.2 r)) st.table
          return ((r,d),{ st with table := t })
      | none => match st.tape with
          | row :: rest => pure (row,setRow st key row rest)
          | [] => do
            let row ← coins draw
            return (row,setRow st key row [])

noncomputable def compile {α : Type} (p : Program α) (st : Shadow) : Raw (α × Bool) :=
  (fun x => (x.1,x.2.flagged)) <$> (simulateQ handler p).run st

private theorem next {α : Type} (q : Marked.Domain) (k : Marked.Range q → Program α) (st : Shadow) :
    compile ((liftM (Marked.query q) : Program _) >>= k) st = ((handler q).run st >>= fun v => compile (k v.1) v.2) := by
  unfold compile; rw [simulateQ_query_bind,StateT.run_bind,map_bind]; rfl

private theorem same_mismatch (st : Shadow) (base : Cache) (key : ShrincsSha2.Node × Message) (row : Row) :
    mismatch (overlay base st.table) (.inr key) row = mismatch st.table (.inr key) row := by
  simp [mismatch,overlay,watch,ShrincsSecurityDomainRates.digest_tag]

private theorem repeat_actual (root : ShrincsSha2.Node) (m : Message) (r : BitVec 256) (c : Cache) (h : c (.inr (.inr m)) = some r) :
    (actual (.inr (root,m))).run c = ((SplitSpec.randomOracle (.inl (request root m r))).run c >>= fun st => pure ((r,st.1),st.2)) := by
  change ShrincsSecurityFirstDigest.first root m c (fun r d c' => pure ((r,d),c')) = _
  have step (j : Input) : ordinary false 0 (.inr j) = SplitSpec.randomOracle j := rfl
  unfold ShrincsSecurityFirstDigest.first
  simp only [step,randomOracle.run_eq,h,pure_bind]
  rfl

theorem joint {α β : Type} (p : Program α) (base : Cache) (st : Shadow) (cov : Covers base st.table)
    (k : α × Bool → ProbComp β) :
    exec (compile p st) base (fun x _ => k x) =
      (ShrincsSecurityTapeMonitor.run p (overlay base st.table) st.tape st.flagged >>= fun x => k (x.1,x.2.2)) := by
  induction p using OracleComp.inductionOn generalizing base st with
  | pure a => simp [compile,ShrincsSecurityTapeMonitor.run]
  | query_bind q cont ih =>
    rw [next,exec_bind]
    cases q with
    | inl w =>
      change exec (handler (.inl w) st) base _ = (((ordinary false 0 w).run (overlay base st.table) >>= fun v => ShrincsSecurityTapeMonitor.run (cont v.1) v.2 st.tape st.flagged) >>= _)
      rw [bind_assoc]
      cases w with
      | inl n =>
        change exec ((query (spec:=SplitWorld) (.inl n)) >>= fun v => pure (v,st)) base _ = _
        rw [exec_bind,exec_coin,ordinary_coin,bind_assoc]
        simp only [exec_pure,pure_bind]; apply bind_congr; intro v; exact ih v _ _ cov
      | inr i =>
        change exec (read i st.table >>= fun v => pure (v.1,{ st with table := v.2 })) base _ = _
        rw [exec_bind,ordinary_hash]; simp only [exec_pure,Bool.false_eq_true,if_false]
        apply read_law i base st.table cov
        intro val t' b' h'
        exact ih val b' {st with table:=t'} h'
    | inr key =>
      obtain ⟨root,m⟩ := key
      have hm : overlay base st.table (.inr (.inr m)) = st.table (.inr (.inr m)) := rfl
      change exec (handler (.inr (root,m)) st) base _ = ((if overlay base st.table (.inr (.inr m)) = none then match st.tape with
        | row::rest => ShrincsSecurityTapeMonitor.run (cont row) (install (overlay base st.table) (root,m) row) rest (st.flagged || mismatch (overlay base st.table) (.inr (root,m)) row)
        | [] => draw >>= fun row => ShrincsSecurityTapeMonitor.run (cont row) (install (overlay base st.table) (root,m) row) [] (st.flagged || mismatch (overlay base st.table) (.inr (root,m)) row)
        else (actual (.inr (root,m))).run (overlay base st.table) >>= fun v => ShrincsSecurityTapeMonitor.run (cont v.1) v.2 st.tape (st.flagged || mismatch (overlay base st.table) (.inr (root,m)) v.1)) >>= _)
      cases ht : st.table (.inr (.inr m)) with
      | some r =>
        have ha := repeat_actual root m r (overlay base st.table) (hm.trans ht)
        have flag (row : Row) : mismatch (overlay base st.table) (.inr (root,m)) row = false := by simp [mismatch,hm,ht]
        simp only [handler,ht,hm,Option.some_ne_none,if_false,ha,bind_assoc,pure_bind,flag,Bool.or_false]
        rw [exec_bind]; simp only [exec_pure]
        apply read_law (.inl (request root m r)) base st.table cov
        intro d t' b' hc
        exact ih (r,d) b' {st with table:=t'} hc
      | none =>
        simp only [hm,ht,if_true,handler]
        have go (row : Row) (rest : List Row) : exec (compile (cont row) (setRow st (root,m) row rest)) base (fun x _ => k x) =
            (ShrincsSecurityTapeMonitor.run (cont row) (install (overlay base st.table) (root,m) row) rest
              (st.flagged || mismatch (overlay base st.table) (.inr (root,m)) row) >>= fun x => k (x.1,x.2.2)) := by
          simpa only [setRow,install_overlay,same_mismatch] using ih row base (setRow st (root,m) row rest) (install_covers _ _ _ _ cov)
        cases hd : st.tape with
        | cons row rest => rw [exec_pure]; exact go row rest
        | nil =>
          simp only [hd,exec_bind,exec_coins,exec_pure,bind_assoc]
          apply bind_congr; intro row; exact go row []

/-- For each fixed tape and secret-key monitor, the game with the two
bad flags has the same distribution after the honest circuit is warmed. -/
theorem planted {α : Type} (p : Program α) (tape : List Row) (b : Bool) :
    𝒮[(fun x => (x.1,x.2.2)) <$> ShrincsSecurityTapeMonitor.run p ∅ tape b] =
      𝒮[($ᵗ ShrincsSecurityCircuitLabels.SecretRows) >>= fun s => ($ᵗ ShrincsSecurityHashProgram.Rows) >>= fun r =>
        (simulateQ Shared (compile p ⟨∅,tape,b⟩)).run' (ShrincsSecurityCircuitPreplant.planted s r)] := by
  let t : Shadow := ⟨∅,tape,b⟩
  have h := joint p ∅ t empty pure
  have e : overlay ∅ (∅ : Cache) = ∅ := by funext i; simp [overlay]
  change exec _ ∅ _ = ShrincsSecurityTapeMonitor.run p (overlay ∅ ∅) tape b >>= _ at h
  rw [e] at h
  simp only [exec,bind_pure_comp] at h
  exact (congrArg evalSPMF h.symm).trans (ShrincsSecurityCircuitPreplant.presample _)

end ShrincsGolfCandidate.ShrincsSecurityReifiedTape
#print axioms ShrincsGolfCandidate.ShrincsSecurityReifiedTape.planted
