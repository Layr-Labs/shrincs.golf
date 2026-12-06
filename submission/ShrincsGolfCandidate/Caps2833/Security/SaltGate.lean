import ShrincsGolfCandidate.Caps2833.Security.SaltPrice
import ShrincsGolfCandidate.Caps2833.Security.ForestFrame
import ShrincsGolfCandidate.F5_2871.SaltTape

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Advance
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
noncomputable section

abbrev Answer:=BitVec 256
abbrev Counter:=Fin (2^25)
abbrev Answers:=Counter→Answer
abbrev Memo:=Counter→Option Answer
def hmsgAccept (a:Answer) := (Forest.decode a).isSome
private structure Counts {T:Type} [Fintype T] (f:T→Bool) (n:Nat) where
  yes : Nat
  no : Nat
  total : no + yes = n
  yesEq : Fintype.card {v:T // f v=true} = yes
  noEq : Fintype.card {v:T // f v=false} = no

private def mkCounts {T:Type} [Fintype T] (f:T→Bool) (n:Nat) (hn:Fintype.card T=n) : Counts f n where
  yes := Fintype.card {v:T // f v=true}
  no := Fintype.card {v:T // f v=false}
  total := (F5_2871.Selective.card_split f).trans hn
  yesEq := rfl
  noEq := rfl

private opaque gateCounts : Counts hmsgAccept (2^256) := mkCounts hmsgAccept _ F5_2871.Selective.card_answer
attribute [local irreducible] hmsgAccept

def ACCEPT := gateCounts.yes
def REJECT := gateCounts.no
noncomputable def gateRate:ENNReal := (ACCEPT:ENNReal)/((2^256:Nat):ENNReal)
noncomputable def rejectRate:ENNReal := (REJECT:ENNReal)/((2^256:Nat):ENNReal)

theorem cards : REJECT + ACCEPT = 2^256 := gateCounts.total

theorem accept_pos : 0<ACCEPT := by
  have p:0<Fintype.card {v:Answer // hmsgAccept v=true}:=Fintype.card_pos_iff.mpr ⟨⟨0,by unfold hmsgAccept;rfl⟩⟩
  exact (congrArg (fun n:Nat=>0<n) gateCounts.yesEq).mp p

theorem gate_probability : Pr[fun v:Answer=>hmsgAccept v=true | ($ᵗ Answer)]=gateRate := by
  rw [probEvent_uniformSample,←Fintype.card_subtype,gateCounts.yesEq,F5_2871.Selective.card_answer]
  rfl

attribute [local irreducible] ACCEPT REJECT in
theorem rate_add : rejectRate+gateRate=1 := by
  have split : REJECT + ACCEPT = 2^256 := cards
  rw [rejectRate,gateRate,←ENNReal.add_div,←Nat.cast_add,split]
  exact ENNReal.div_self (by norm_num) (by simp)

attribute [local irreducible] ACCEPT in
theorem gateRate_ne_zero : gateRate≠0:=ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt accept_pos),ENNReal.natCast_ne_top _⟩
theorem gateRate_ne_top : gateRate≠⊤:=ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (by decide))
theorem rejectRate_le_one : rejectRate≤1:=by rw [←rate_add];exact le_self_add
theorem all_reject (U:Finset Counter) : Pr[fun a:Answers=>∀c∈U,hmsgAccept (a c)=false | ($ᵗ Answers)]=rejectRate^U.card :=
  F5_2871.Selective.all_false (ι:=Counter) (β:=Answer) hmsgAccept U REJECT (2^256) gateCounts.noEq F5_2871.Selective.card_answer (by decide)

def overlay (m:Memo) (a:Answers) (c:Counter):Answer:=(m c).getD (a c)
def First (a:Answers) (k:Counter) : Prop:=hmsgAccept (a k)=true ∧ ∀c:Counter,c.val<k.val→hmsgAccept (a c)=false
def conflict (m:Memo) (a:Answers) : Prop:=∃k,First (overlay m a) k ∧ (m k).isSome=true
theorem first_good {a:Answers} {k:Counter} (h:First a k) : hmsgAccept (a k)=true := h.1
theorem first_before {a:Answers} {k:Counter} (h:First a k) : ∀j:Counter,j.val<k.val→hmsgAccept (a j)=false := h.2
#print axioms gate_probability
#print axioms rate_add
end
end ShrincsGolfCandidate.Caps2833.Security.Advance
