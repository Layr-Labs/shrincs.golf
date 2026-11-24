import ShrincsGolfCandidate.ShrincsSecurityWireDisclosure
import ShrincsGolfCandidate.ShrincsSecurityBlindFresh
import ShrincsGolfCandidate.ShrincsSecurityBlindBilling
import ShrincsGolfCandidate.ShrincsSecurityBlindDisclosure
/-! Run trusted label queries through the selective-disclosure observer and track exactly which labels they publish. -/
namespace ShrincsGolfCandidate.ShrincsSecurityReadProgram
open ShrincsGolf OracleSpec OracleComp ShrincsSecurityHashSites
open ShrincsSecurityBlindHandler (State Ghost Valid)
open ShrincsSecurityBlindDisclosure (Within)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityBlindRates (Blind)
open ShrincsSecurityLabelAccess (Spec)
open ShrincsSecurityWireDisclosure (table)
open ShrincsSecurityQueryPath (path)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 9000

abbrev LabelProgram := ShrincsSecurityLabelAccess.Program
abbrev BlindProgram := ShrincsSecurityBlindHandler.Program

def put (st : State) (u : Source) (x : BitVec 128) : State :=
  {st with seen := Function.update st.seen u (some x)}

def reader : QueryImpl Spec (StateT State BlindProgram) := fun u st => do
  let x ← query (spec := Blind Source) (.inl (.inr (.inl u)))
  pure (ShrincsBytes.unpack x,put st u x)

def run {α : Type} (p : LabelProgram α) (st : State) : BlindProgram (α × State) := (simulateQ reader p).run st

def finish (g : Half) (st : State) (us : List Source) : State := us.foldl (fun s u => put s u (g u)) st

private theorem one {α : Type} (u : Source) (k : ShrincsSha2.Node → LabelProgram α) (st : State) :
    run ((liftM (Spec.query u) : LabelProgram _) >>= k) st =
      ((liftM ((Blind Source).query (.inl (.inr (.inl u)))) : BlindProgram _) >>=
        fun x => run (k (ShrincsBytes.unpack x)) (put st u x)) := by
  unfold run
  rw [run_simulateQ_query_bind]
  simp only [reader,StateT.run,bind_assoc,pure_bind]; rfl

theorem fixed {α : Type} (g : Half) (base : Hash) (p : LabelProgram α) (st : State) (b : Bool) :
    (simulateQ (ShrincsSecurityBlindHandler.fixed g base) (run p st)).run (st.seen,b) =
      pure ((evalWithAnswerFn (table g) p,finish g st (path (table g) p)),
        (finish g st (path (table g) p)).seen,b) := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp [run,finish,path]
  | query_bind u k ih =>
    rw [one,run_simulateQ_query_bind]
    simp only [ShrincsSecurityBlindHandler.fixed,StateT.run,pure_bind]
    exact ih (ShrincsBytes.unpack (g u)) (put st u (g u))

theorem valid {g : Half} {base : Hash} {st : State} (h : Valid g base st) (us : List Source) :
    Valid g base (finish g st us) := by
  induction us generalizing st with
  | nil => exact h
  | cons u us ih =>
    apply ih
    refine ⟨?_,h.cache,h.distinct⟩
    intro w y hy
    by_cases e : w = u
    · subst w; simpa [put] using hy
    · exact h.seen _ _ (by simpa [put,Function.update_of_ne e] using hy)

theorem within {allowed : Source → Prop} {st : State} (h : Within allowed st) (g : Half)
    (us : List Source) (hu : ∀ u ∈ us, allowed u) : Within allowed (finish g st us) := by
  induction us generalizing st with
  | nil => exact h
  | cons w ws ih =>
    apply ih
    · intro u hm
      by_cases e : u = w
      · exact e ▸ hu w List.mem_cons_self
      · exact h u (by simpa [put,Function.update_of_ne e] using hm)
    · exact fun u hm => hu u (List.mem_cons_of_mem _ hm)

theorem tracks {α : Type} (p : LabelProgram α) (st : State) :
    ShrincsSecurityBlindFresh.Tracks (run p st) (fun z c => z.2.cache = c) st.cache := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp only [run,simulateQ_pure,StateT.run_pure]; rfl
  | query_bind u k ih =>
    rw [one]
    exact fun x => ih (ShrincsBytes.unpack x) (put st u x)

theorem cost {α : Type} (p : LabelProgram α) (st : State) (n : Nat) :
    ShrincsSecurityBlindBilling.Bound (run p st) n := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp only [run,simulateQ_pure,StateT.run_pure]; exact trivial
  | query_bind u k ih =>
    rw [one]
    exact ⟨Nat.zero_le _,fun x => ih (ShrincsBytes.unpack x) (put st u x)⟩

end ShrincsGolfCandidate.ShrincsSecurityReadProgram
#print axioms ShrincsGolfCandidate.ShrincsSecurityReadProgram.fixed
#print axioms ShrincsGolfCandidate.ShrincsSecurityReadProgram.within
#print axioms ShrincsGolfCandidate.ShrincsSecurityReadProgram.cost
