import ShrincsGolfCandidate.R2a.SecAdvanceBase
import ShrincsGolfCandidate.R2a.SaltCharge

/-!
# R2a selective-salt rate and ledger

The salt guess rate and the amortized ledger of the selective 112-bit salt argument, with R2a's
gate (`gateRate * 2^-112 <= rHi`, `R2a.SaltCharge.charge_fits`). Ported from the V3 S2939 chain
(a-golf `b0b50df`; technique credit twood22, submission 792bdbac).
-/

namespace ShrincsGolfCandidate.R2a.Selective
open ShrincsGolf Requests BgsCode SecAdvance OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 512
set_option backward.isDefEq.respectTransparency false

export SaltCharge (saltRisk gateRate charge_fits)

theorem gate_probability : Pr[fun a:BitVec 256=>hmsgAccept a=true | ($ᵗ BitVec 256)]=gateRate := by
  rw [probEvent_uniformSample,card_hmsgAccept]
  norm_num [gateRate]

theorem uniform_salt (target:Salt) : Pr[fun a:BitVec 256=>saltOf a=target | ($ᵗ BitVec 256)]=saltRisk := by
  unfold saltOf
  rw [←probOutput_map,probOutput_def,BlindCore.uniform_split_low 112 144]
  change Pr[= target | ($ᵗ BitVec 112)]=saltRisk
  norm_num [probOutput_uniformSample,saltRisk]

def readSalt (n:Node):Salt:=n.2.extractLsb' 0 48 ++ n.1

theorem readSalt_node (r:Salt):readSalt (nodeOfSalt r)=r:=by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low:i<64
  · simp only [readSalt,nodeOfSalt,BitVec.getLsbD_append,low,if_true,BitVec.getLsbD_extractLsb',
      decide_true,Bool.true_and,Nat.zero_add]
  · simp only [readSalt,nodeOfSalt,BitVec.getLsbD_append,low,if_false,BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend,BitVec.getLsbD_setWidth,show i-64<48 by omega,show i-64<64 by omega,
      decide_true,Bool.true_and,Nat.zero_add,show 64+(i-64)=i by omega]

theorem actual_salt (x:BitVec 256):saltNode x=nodeOfSalt (saltOf x):=saltNode_eq x

theorem salt_guess (q:Query) (msg:Message) :
    Pr[fun x:BitVec 256=>Matches msg (nodeOfSalt (saltOf x)) q | ($ᵗ BitVec 256)]≤saltRisk := by
  apply (probEvent_mono (q:=fun x=>saltOf x=readSalt (SecCodec.queryNode q 2)) ?_).trans (uniform_salt _).le
  intro x _ hit
  exact (readSalt_node _).symm.trans (congrArg readSalt (matches_randomizer hit))

theorem salt_trace (qs:List Query) (m:Message):
    Pr[fun x:BitVec 256=>∃ q∈qs,Matches m (nodeOfSalt (saltOf x)) q | ($ᵗ BitVec 256)] ≤
      qs.length*saltRisk := by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    simp only [List.mem_cons,exists_eq_or_imp,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm]
    exact (probEvent_or_le _ _ _).trans (add_le_add (salt_guess q m) ih)

end ShrincsGolfCandidate.R2a.Selective

namespace ShrincsGolfCandidate.R2a.Selective.Ledger
open ShrincsGolf Requests BgsCode SecAdvance OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open private expectedValue_bind expectedValue_pure expectedValue_const from ShrincsGolfCandidate.R2a.BlindCore
open private pending settle ledger_partition from ShrincsGolfCandidate.R2a.SecAdvanceBase

/-- Only the two genuinely fresh marginal draws are specified. All other returned data, including
    signing outputs and private state, can depend arbitrarily on the previous adaptive transcript. -/
structure Port (S:Type) where
  answer : QueryImpl TapeSpec (StateT S ProbComp)
  freshRaw : S→Query→Bool
  freshSign : S→Message→Bool
  rawLaw : ∀ s q, freshRaw s q=true → tagOf q=3 →
    Pr[fun out=>hmsgAccept out.1=true | (answer (.inl (.inr q))).run s] ≤ gateRate
  signLaw : ∀ s m, freshSign s m=true → ∀ qs:List Query,
    Pr[fun out=>∃ q∈qs,Matches m (nodeOfSalt (saltOf out.1.1)) q | (answer (.inr m)).run s] ≤
      qs.length*saltRisk

private noncomputable def escrow (qs:List Query):ENNReal:=qs.length*saltRisk

private theorem partition (m:Message) (qs:List Query) :
    escrow (pending m qs)+escrow (settle m qs)=escrow qs := by
  have convert (ls:List Query): (ls.map (fun _=>saltRisk)).sum=escrow ls:=by
    induction ls with
    | nil=>simp [escrow]
    | cons _ _ ih=>simp only [List.map_cons,List.sum_cons,ih,escrow,List.length_cons,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul];apply add_comm
  simpa only [←convert] using ledger_partition (fun _=>saltRisk) m qs

private noncomputable def debt {S:Type} (P:Port S) (s:S) (qs:List Query) :
    (q:TapeSpec.Domain)→TapeSpec.Range q→List Query
  | .inl (.inr q), a=>if P.freshRaw s q && (tagOf q==3) && hmsgAccept a then q::qs else qs
  | .inr m,_=>if P.freshSign s m then settle m qs else qs
  | _,_=>qs

private def mark {S:Type} (P:Port S) (s:S) (qs:List Query) :
    (q:TapeSpec.Domain)→TapeSpec.Range q→Prop
  | .inr m, row=>P.freshSign s m=true ∧ ∃ q∈pending m qs,Matches m (nodeOfSalt (saltOf row.1)) q
  | _,_=>False

private noncomputable def rate : TapeSpec.Domain→ENNReal
  | .inl (.inr q)=>advanceRate q
  | _=>0

private theorem balance {S:Type} (P:Port S) (s:S) (qs:List Query) (q:TapeSpec.Domain) :
    Pr[fun out=>mark P s qs q out.1 | (P.answer q).run s] +
        expectedValue ((P.answer q).run s) (fun out=>escrow (debt P s qs q out.1)) ≤
      rate q+escrow qs := by
  classical
  cases q with
  | inl w=>cases w with
    | inl n=>simp [mark,debt,rate,expectedValue_const]
    | inr q=>
      by_cases fresh:P.freshRaw s q=true
      · by_cases tag:tagOf q=3
        · simp only [mark,probEvent_false,zero_add,rate,advanceRate,tag,if_true,debt,fresh,
            beq_self_eq_true,Bool.true_and]
          have eq (o:BitVec 256×S):escrow (if hmsgAccept o.1 then q::qs else qs) =
              (if hmsgAccept o.1=true then 1 else 0)*saltRisk+escrow qs:=by
            cases hmsgAccept o.1 <;> simp [escrow,Nat.cast_add,add_mul,add_comm]
          simp_rw [eq]
          rw [expectedValue_add,expectedValue_const,expectedValue_mul_const,expectedValue_ite_one]
          simpa using add_le_add ((mul_le_mul' (P.rawLaw s q fresh tag) le_rfl).trans charge_fits) (le_rfl : escrow qs ≤ escrow qs)
        · have b:(tagOf q==3)=false:=by simp [tag]
          simp [mark,debt,rate,advanceRate,tag,b,expectedValue_const]
      · simp [mark,debt,rate,fresh,expectedValue_const]
  | inr m=>
    by_cases fresh:P.freshSign s m=true
    · simp only [mark,fresh,true_and,debt,if_true,rate,zero_add,expectedValue_const]
      exact (add_le_add (P.signLaw s m fresh (pending m qs)) le_rfl).trans (partition m qs).le
    · simp [mark,debt,rate,fresh,expectedValue_const]

structure Result (α S:Type) where
  value:α
  state:S
  calls:ENNReal
  hit:Bool

noncomputable def observed {S α:Type} (P:Port S) (a:OracleComp TapeSpec α):S→List Query→ProbComp (Result α S):=by
  classical
  exact OracleComp.construct (fun v s _=>pure ⟨v,s,0,false⟩) (fun q _ rec s qs=>do
    let (v,s')←(P.answer q).run s
    (fun o=>{o with calls:=rate q+o.calls,hit:=decide (mark P s qs q v)||o.hit}) <$> rec v s' (debt P s qs q v)) a

theorem amortized {S α:Type} (P:Port S) (a:OracleComp TapeSpec α) (s:S) (qs:List Query) :
    Pr[fun z=>z.hit=true | observed P a s qs] ≤ expectedValue (observed P a s qs) Result.calls + escrow qs := by
  classical
  induction a using OracleComp.inductionOn generalizing s qs with
  | pure v=>simp [observed,construct_pure,expectedValue_pure]
  | query_bind q k ih=>
    let next := (P.answer q).run s
    let tail (x:TapeSpec.Range q×S) := observed P (k x.1) x.2 (debt P s qs q x.1)
    let upd (x:TapeSpec.Range q×S) (z:Result α S):Result α S :=
      {z with calls:=rate q+z.calls,hit:=decide (mark P s qs q x.1)||z.hit}
    change Pr[fun z=>z.hit=true | next >>=fun x=>upd x <$> tail x] ≤
      expectedValue (next >>=fun x=>upd x <$> tail x) Result.calls + escrow qs
    rw [probEvent_bind_eq_expectedValue,expectedValue_bind]
    calc
      _ ≤ expectedValue next (fun x=>expectedValue (tail x) Result.calls+
          escrow (debt P s qs q x.1)+(if mark P s qs q x.1 then 1 else 0)) := by
        apply expectedValue_mono_of_support
        intro x _
        rw [probEvent_map]
        by_cases hit:mark P s qs q x.1
        · simp only [hit,if_true]
          exact probEvent_le_one.trans le_add_self
        · simp only [hit,if_false,add_zero,upd,Function.comp_def,decide_false,Bool.false_or]
          exact ih x.1 x.2 (debt P s qs q x.1)
      _ = expectedValue next (fun x=>expectedValue (tail x) Result.calls)+
            (Pr[fun x=>mark P s qs q x.1 | next]+
              expectedValue next (fun x=>escrow (debt P s qs q x.1))) := by
        simp only [expectedValue_add,expectedValue_ite_one];ac_rfl
      _ ≤ expectedValue next (fun x=>expectedValue (tail x) Result.calls)+(rate q+escrow qs) :=
        add_le_add le_rfl (balance P s qs q)
      _ = _ := by
        simp only [map_eq_pure_bind,expectedValue_bind,expectedValue_pure,upd,
          expectedValue_add,expectedValue_const];ac_rfl

/-- All fresh, accepted earlier probes of an adaptively selected signing message are paid once,
    at their original tag-three raw query. Repetitions and failed branches are included. -/
theorem adaptive_bound {S α:Type} (P:Port S) (a:OracleComp TapeSpec α) (s:S) :
    Pr[fun z=>z.hit=true | observed P a s []] ≤ expectedValue (observed P a s []) Result.calls := by
  simpa [escrow] using amortized P a s []

end ShrincsGolfCandidate.R2a.Selective.Ledger
