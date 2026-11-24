import ShrincsGolfCandidate.ShrincsSecurityTapeMonitor
import ShrincsGolfCandidate.ShrincsSecurityCircuitPreplant

/-! Reify mutable message/digest entries separately from the candidate's
ordinary random oracle. Other raw frames are always forwarded unchanged. -/
namespace ShrincsGolfCandidate.ShrincsSecurityShadowRead
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateEncoding ShrincsPrivateCoupling
open ShrincsSecurityDigestPrior (request)
open ShrincsSecurityDomainRates (tag digest_tag target_tag)
open ShrincsSecurityLifetimeTape (Row install)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

abbrev Shared := ShrincsSecurityOracleEmbedding.shared Input
abbrev Raw := OracleComp SplitWorld

def watch : Input → Bool
  | .inl q => decide (tag q = 3)
  | .inr (.inl _) => false
  | .inr (.inr _) => true

theorem digest (root : ShrincsSha2.Node) (m : Message) (r : BitVec 256) : watch (.inl (request root m r)) = true := by simp [watch,digest_tag]
theorem public_site (co : ShrincsSecurityCandidateTargets.Coordinate) : watch (.inl (ShrincsSecurityCandidateTargets.wire co)) = false := by simp [watch,target_tag]

def overlay (base t : Cache) : Cache := fun i => if watch i then t i else base i

def Covers (base t : Cache) := ∀ i, watch i = true → t i = none → base i = none

theorem empty : Covers ∅ ∅ := fun _ _ _ => rfl

theorem install_covers (base t : Cache) (key : ShrincsSha2.Node × Message) (row : Row) (h : Covers base t) : Covers base (install t key row) := by
  intro i hi hclear
  by_cases eq1 : i=.inl (request key.1 key.2 row.1)
  · subst i; simp [install] at hclear
  · rw [install, QueryCache.cacheQuery_of_ne _ _ eq1] at hclear
    by_cases eq2 : i=.inr (.inr key.2)
    · subst i; simp at hclear
    · rw [QueryCache.cacheQuery_of_ne _ _ eq2] at hclear; exact h _ hi hclear

theorem change_watched (base t : Cache) (i : Input) (v : BitVec 256) (h : watch i=true) :
    overlay base (t.cacheQuery i v) = (overlay base t).cacheQuery i v := by
  funext j
  by_cases he : j=i
  · subst j; simp [overlay,h]
  · simp [overlay,QueryCache.cacheQuery_of_ne _ _ he]

theorem install_overlay (base t : Cache) (key : ShrincsSha2.Node × Message) (row : Row) :
    overlay base (install t key row) = install (overlay base t) key row := by
  rw [install,change_watched _ _ _ _ (digest ..),change_watched _ _ _ _ rfl]; rfl

private theorem store (base t : Cache) (i : Input) (v : BitVec 256) :
    overlay (base.cacheQuery i v) (if watch i then t.cacheQuery i v else t) = (overlay base t).cacheQuery i v := by
  funext j
  by_cases he : j=i
  · subst j; cases h : watch i <;> simp [overlay,h]
  · cases h : watch i <;> simp [overlay,h,QueryCache.cacheQuery_of_ne _ _ he]

private theorem store_covers (base t : Cache) (i : Input) (v : BitVec 256) (h : Covers base t) :
    Covers (base.cacheQuery i v) (if watch i then t.cacheQuery i v else t) := by
  intro j hj hn
  by_cases he : j=i
  · subst j; simp [hj] at hn
  · rw [QueryCache.cacheQuery_of_ne _ _ he]
    apply h j hj
    cases hw : watch i <;> simpa [hw,QueryCache.cacheQuery_of_ne _ _ he] using hn

def exec {α β : Type} (p : Raw α) (base : Cache) (k : α → Cache → ProbComp β) : ProbComp β :=
  (simulateQ Shared p).run base >>= fun x => k x.1 x.2

@[simp] theorem exec_pure {α β : Type} (a : α) (base : Cache) (k : α → Cache → ProbComp β) : exec (pure a) base k = k a base := by simp [exec]

theorem exec_bind {α β γ : Type} (p : Raw α) (f : α → Raw β) (b : Cache) (k : β → Cache → ProbComp γ) :
    exec (p >>= f) b k = exec p b (fun a b' => exec (f a) b' k) := by simp [exec,StateT.run_bind,bind_assoc]

theorem exec_coin {α : Type} (n : unifSpec.Domain) (base : Cache) (k : unifSpec.Range n → Cache → ProbComp α) :
    exec (query (spec:=SplitWorld) (.inl n)) base k = (query (spec:=unifSpec) n >>= fun v => k v base) := by
  unfold exec; rw [simulateQ_HasQuery_query]; change ((query (spec:=unifSpec) n >>= fun v => pure (v,base)) >>= _) = _; simp [bind_assoc]

theorem exec_query {α : Type} (i : Input) (base : Cache) (k : BitVec 256 → Cache → ProbComp α) :
    exec (query (spec:=SplitWorld) (.inr i)) base k = ((SplitSpec.randomOracle i).run base >>= fun out => k out.1 out.2) := by
  unfold exec; rw [simulateQ_HasQuery_query]; rfl

def coins {α : Type} (p : ProbComp α) : Raw α := simulateQ (fun n => (query (spec:=SplitWorld) (.inl n) : Raw (unifSpec.Range n))) p

theorem exec_coins {α β : Type} (p : ProbComp α) (base : Cache) (k : α → Cache → ProbComp β) :
    exec (coins p) base k = (p >>= fun x => k x base) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [coins]
  | query_bind q next ih =>
    simp only [coins,simulateQ_query_bind,exec_bind,bind_assoc]
    change exec (query (spec:=SplitWorld) (.inl q)) base (fun v b => exec (coins (next v)) b k) = _
    rw [exec_coin]
    apply bind_congr; intro v; exact ih v

/-- Only override-capable coordinates use the shadow table. In particular,
observing an honest public-circuit or private site leaves the shadow unchanged. -/
def read (i : Input) (t : Cache) : Raw (BitVec 256 × Cache) :=
  match (if watch i then t i else none) with
  | some v => pure (v,t)
  | none => do
    let v ← query (spec:=SplitWorld) (.inr i)
    pure (v,if watch i then t.cacheQuery i v else t)

theorem read_law {α : Type} (i : Input) (base t : Cache) (cov : Covers base t)
    (k : BitVec 256 × Cache → Cache → ProbComp α) (g : BitVec 256 × Cache → ProbComp α)
    (agree : ∀ v t' base', Covers base' t' → k (v,t') base' = g (v,overlay base' t')) :
    exec (read i t) base k = ((SplitSpec.randomOracle i).run (overlay base t) >>= g) := by
  cases hw : watch i with
  | true =>
    cases ht : t i with
    | some v => simp [read,hw,ht,randomOracle.run_eq,overlay,agree _ _ _ cov]
    | none =>
      have hb := cov _ hw ht
      simp only [read,hw,if_true,ht,exec_bind,exec_query,exec_pure,randomOracle.run_eq,hb,overlay,bind_assoc,pure_bind]
      apply bind_congr; intro y
      have hc := store_covers base t i y cov
      have hs := store base t i y
      simp only [hw,if_true] at hc hs
      rw [agree _ _ _ hc,hs]
  | false =>
    have hr : read i t = (query (spec:=SplitWorld) (.inr i) >>= fun v => pure (v,t)) := by simp [read,hw]
    rw [hr,exec_bind,exec_query,randomOracle.run_eq,randomOracle.run_eq]
    simp only [exec_pure,overlay,hw,Bool.false_eq_true,if_false]
    cases hb : base i with
    | some v => simp [pure_bind,agree _ _ _ cov,overlay]
    | none =>
      simp only [bind_assoc,pure_bind]
      apply bind_congr; intro y
      have hc := store_covers base t i y cov
      have hs := store base t i y
      simp only [hw,Bool.false_eq_true,if_false] at hc hs
      rw [agree _ _ _ hc,hs]

end ShrincsGolfCandidate.ShrincsSecurityShadowRead
#print axioms ShrincsGolfCandidate.ShrincsSecurityShadowRead.read_law
