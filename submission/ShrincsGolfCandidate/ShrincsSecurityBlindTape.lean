import ShrincsGolfCandidate.ShrincsSecurityBlindExposure
import ShrincsGolfCandidate.ShrincsSecurityBlindBilling
/-! Averaging the unused public-program signing tape is the same law as
sampling its two independent words at each first signing encounter. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindTape
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityBlindExposure (State raw row disclose handle marked initial)
open ShrincsSecurityBlindBilling (answer)
open ShrincsSecurityExposure (Exposed ExposedProgram)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityLifetimeTape (Row draw sample)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
set_option linter.constructorNameAsVariable false

def put (s : State) (t : List Row) : State := {s with shadow:={s.shadow with tape:=t}}
def stamp {α : Type} (t : List Row) (z : α × State) : α × State := (z.1,put z.2 t)

noncomputable def call (g hi : Half) (key : SecretKey) (q : Exposed.Domain) (s : State) : ProbComp (Exposed.Range q × State) := simulateQ (answer g) ((handle hi key q).run s)
noncomputable def exec {α : Type} (g hi : Half) (key : SecretKey) (p : ExposedProgram α) (s : State) : ProbComp (α × State) :=
  stamp [] <$> simulateQ (answer g) ((simulateQ (handle hi key) p).run s)

theorem exec_query {α : Type} (g hi : Half) (key : SecretKey) (q : Exposed.Domain) (k : Exposed.Range q → ExposedProgram α) (s : State) :
    exec g hi key ((liftM (Exposed.query q) : ExposedProgram _) >>= k) s = (call g hi key q s >>= fun z => exec g hi key (k z.1) z.2) := by
  unfold exec call; rw [run_simulateQ_query_bind,simulateQ_bind,map_bind]

theorem coins {α : Type} (g : Half) (p : ProbComp α) : simulateQ (answer g) (ShrincsSecurityBlindExposure.coins p) = p := by
  induction p using OracleComp.inductionOn with
  | pure v => simp [ShrincsSecurityBlindExposure.coins]
  | query_bind n k ih =>
    simp only [ShrincsSecurityBlindExposure.coins,simulateQ_query_bind,simulateQ_bind]
    apply bind_congr; intro v; exact ih v

private theorem raw_put (hi : Half) (logged : Bool) (q : Query) (s : State) (t : List Row) :
    raw hi logged q (put s t) = stamp t <$> raw hi logged q s := by
  cases h : (if ShrincsSecurityShadowRead.watch (.inl q) then s.shadow.table (.inl q) else none) with
  | some v => simp only [raw,put,h,map_pure]; rfl
  | none => simp only [raw,put,h,map_bind,map_pure]; rfl

def New : Exposed.Domain → State → Prop
  | .inl (.inr k), s => s.shadow.table (.inr (.inr k.2))=none
  | _, _ => False

private theorem unchanged (hi : Half) (key : SecretKey) (q : Exposed.Domain) (s : State) (t : List Row) (h : ¬New q s) :
    (handle hi key q).run (put s t) = stamp t <$> (handle hi key q).run s := by
  cases q with
  | inr d => simp only [handle,StateT.run,disclose,map_bind,map_pure]; rfl
  | inl w => cases w with
    | inr k =>
      cases hm : s.shadow.table (.inr (.inr k.2)) with
      | none => exact (h hm).elim
      | some r =>
        change row hi k (put s t) = stamp t <$> row hi k s
        simp only [row,hm,show (put s t).shadow.table=s.shadow.table from rfl,map_bind,map_pure,raw_put,bind_map_left]; rfl
    | inl w => cases w with
      | inl n => simp only [handle,marked,StateT.run,map_bind,map_pure]; rfl
      | inr i => cases i with
        | inr priv => rfl
        | inl q => exact raw_put hi true q {s with keyHit:=s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl q)} t

private theorem cbind {α β : Type} (p : ProbComp α) {k k' : α → ProbComp β} (h : ∀ x,𝒮[k x]=𝒮[k' x]) : 𝒮[p >>= k]=𝒮[p >>= k'] := by
  simp only [evalSPMF_bind]; exact congrArg _ (funext h)

private theorem new_pair {α : Type} (g hi : Half) (key : SecretKey) (pair : ShrincsSha2.Node × Message) (s : State) (h : New (.inl (.inr pair)) s) (t : List Row) (k : Row × State → ProbComp α) :
    (call g hi key (.inl (.inr pair)) (put s t) >>= k) =
    let add := fun (v : Row) => {s with shadow:=ShrincsSecurityReifiedTape.setRow s.shadow pair v [],signed:=(pair,v)::s.signed}
    match t with | [] => draw >>= fun v => k (v,put (add v) []) | v::rest => k (v,put (add v) rest) := by
  change s.shadow.table (.inr (.inr pair.2))=none at h
  cases t with
  | nil => simp only [call,handle,marked,StateT.run,row,put,h,simulateQ_map,coins,bind_map_left]; rfl
  | cons v rest => simp only [call,handle,marked,StateT.run,row,put,h,simulateQ_pure,pure_bind]; rfl

attribute [local irreducible] call ShrincsSecurityDigestPrior.request ShrincsSecurityReifiedTape.setRow

theorem presample {α : Type} (g hi : Half) (key : SecretKey) (p : ExposedProgram α) (s : State) (n : Nat) :
    𝒮[sample n >>= fun t => exec g hi key p (put s t)] = 𝒮[exec g hi key p (put s [])] := by
  induction p using OracleComp.inductionOn generalizing n s with
  | pure v =>
    change 𝒮[sample n >>= fun _ => pure (v,put s [])] = 𝒮[(pure (v,put s []) : ProbComp _)]
    apply evalSPMF_ext; intro y; simp only [probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul]
  | query_bind q k ih =>
    simp only [exec_query]
    by_cases fresh : New q s
    · cases q with
      | inr _ => cases fresh
      | inl w => cases w with
        | inl w => cases w with
          | inl _ => cases fresh
          | inr i => cases i <;> cases fresh
        | inr pair =>
          simp only [new_pair g hi key pair s fresh]
          cases n with
          | zero => simp [sample]
          | succ n =>
            simp only [sample,bind_assoc,pure_bind]
            apply cbind; intro v; exact ih v _ n
    · have hc (t : List Row) : call g hi key q (put s t)=stamp t <$> call g hi key q s := by
        unfold call; rw [unchanged hi key q s t fresh,simulateQ_map]
      simp only [hc,bind_map_left]
      rw [evalSPMF_bind_bind_swap]; apply cbind; intro z; exact ih z.1 z.2 n

end ShrincsGolfCandidate.ShrincsSecurityBlindTape
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindTape.presample
