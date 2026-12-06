import ShrincsGolfCandidate.Caps2833.Security.JournalInteractInventory
import ShrincsGolfCandidate.Caps2833.Security.HmsgReplay
import ShrincsGolfCandidate.Caps2833.Security.JournalSaltReceipt
import ShrincsGolfCandidate.Caps2833.Security.JournalSecurity

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecTransfer GameLog LabelSession F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

private theorem rows_agree : HmsgTape.isRow = JournalSalt.isRow := by
  funext e;cases e <;>rfl

private theorem flip_filter {A : Type} (P : A→Bool) (xs : List A) :
    xs.reverse.filter P = (xs.filter P).reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h:P a <;>simp [h,ih,List.filter_append]

/-- Every named row in the returned reverse journal supplies an actual sign winner; all legitimate donors occur. -/
theorem rowFacts (E : Finset Query) (all : structuredQueries ⊆ E) (t : Table Vertex)
    (g : Raw E) (z : JointCells.Seeds) (plan : SharedCoins.Plan) (rs : List JournalInventory.Record)
    (win : JournalInventory.Winning t (fullHash E t (projected E g)) z plan rs) :
    let es := (scriptEvents E t (rawHash E g) (fullHash E t (projected E g)) z (game (NoFailedSessions.cleanPlan plan))).reverse
    HmsgTape.rowCount es ≤ F5_2871.OccNumeric.life ∧
    JournalInventory.forestReceipts rs ⊆ HmsgTape.receipts es ∧
    ∀ m x n i y, Event.row m x n (some (i,y)) ∈ es → ∃ r∈rs, wire m x i = receiptQuery r := by
  let b:=rawHash E g
  let h:=fullHash E t (projected E g)
  let es:=scriptEvents E t b h z (game (NoFailedSessions.cleanPlan plan))
  have rows : es.filter isRow=rs.map (receiptRow b z):=winning_rows E all t g z plan rs win
  refine ⟨?_,?_,?_⟩
  · change (es.reverse.filter HmsgTape.isRow).length ≤ _
    rw [rows_agree,flip_filter,rows,List.length_reverse,List.length_map]
    exact win.lifetime
  · intro d chosen
    obtain ⟨r,mem,rfl⟩:=List.mem_map.mp chosen
    have row : receiptRow b z r ∈ es := by
      have inrow : receiptRow b z r ∈ es.filter isRow :=rows ▸ List.mem_map.mpr ⟨r,mem,rfl⟩
      exact (List.mem_filter.mp inrow).1
    have dy:decode (b (receiptQuery r))=some r.receipt.digest:=
      (receipt_stop E all t g z r (win.valid r mem)).choose_spec.2.2.2.2
    exact HmsgTape.included (m:=r.message) (x:=seedOf z r.message) (n:=r.receipt.trials)
      (i:=r.receipt.trials-1) (v:=b (receiptQuery r)) (List.mem_reverse.mpr row) dy
  · intro m x n i y observable
    have inrow : Event.row m x n (some (i,y)) ∈ es.filter isRow :=
      List.mem_filter.mpr ⟨List.mem_reverse.mp observable,rfl⟩
    rw [rows] at inrow
    obtain ⟨r,mem,eq⟩:=List.mem_map.mp inrow
    obtain ⟨j,_,_,paid,qeq,_⟩:=receipt_stop E all t g z r (win.valid r mem)
    simp only [receiptRow,Event.row.injEq,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,_,left,_⟩:=eq
    rw [paid,Nat.add_sub_cancel] at left
    exact ⟨r,mem,left ▸ qeq⟩

#print axioms rowFacts
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk Chronology
open F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833.Occupancy GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
local instance verdictDec : DecidableEq Vertex := Classical.decEq _

abbrev winningEvents (E:Finset Query)(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(plan:SharedCoins.Plan):=
 (scriptEvents E t (rawHash E g) (fullHash E t (projected E g)) z (game (NoFailedSessions.cleanPlan plan))).reverse

def forgeryReceipt (v:Option Bool×Log):Prop:=v.1=some true ∧ HmsgTape.Target v.2.events

structure PaidRows (es:List Event)(rs:List JournalInventory.Record):Prop where
 lifetime:HmsgTape.rowCount es≤F5_2871.OccNumeric.life
 subset:JournalInventory.forestReceipts rs⊆HmsgTape.receipts es
 winners:∀m x n i y,Event.row m x n (some (i,y))∈es→∃r∈rs,wire m x i=receiptQuery r

theorem exact_target {E:Finset Query}(all:structuredQueries⊆E){t:Table Vertex}{g:Raw E}{z:JointCells.Seeds}
 {plan:SharedCoins.Plan}{rs:List JournalInventory.Record}{f:Forgery sizes}{out:Verified}
 (source:Challenge E t (projected E g) (rawHash E g) z plan rs f out)(rows:PaidRows (winningEvents E t g z plan) rs):
 HmsgTape.Target (winningEvents E t g z plan):=by
 let q:=hmsgQuery out.material.salt f.message
 obtain ⟨appears,decoded⟩:=winning_hmsg E all t g z plan f out source.chosen source.forest
 refine ⟨rows.lifetime,q,rawHash E g q,List.mem_reverse.mpr appears,?_,out.decoded,decoded,?_⟩
 · intro m x n i y inside;obtain ⟨r,old,key⟩:=rows.winners m x n i y inside
   exact key ▸ source.missed r old
 · exact bgsCoveredList_mono rows.subset _ source.covered

/-- A winning bounded physical execution supplies the signature, receipts,
public verifier query and every charged winning-prefix event on the same
random tape that will be sampled by `remaining_of_receipt`. -/
theorem receipt_of_cases (E:Finset Query)(all:structuredQueries⊆E)(plan:SharedCoins.Plan)(Q:Nat)
 (forest:∀t g z rs f out s,ForestCase E t (projected E g) z plan rs f out s→
     Challenge E t (projected E g) (rawHash E g) z plan rs f out)
 (rows:∀t g z rs,JournalInventory.Winning t (fullHash E t (projected E g)) z plan rs→PaidRows (winningEvents E t g z plan) rs):
 SignImplication E (NoFailedSessions.cleanPlan plan) Q forgeryReceipt:=by
 intro t g z;dsimp only
 intro survivor
 have yes:=survivor.2.1
 obtain ⟨good,safe⟩:=(survives_iff (CacheWalk.rows_inside E all) t g z _ Q).mp survivor
 obtain ⟨rs,f,out,s,actual⟩:=forest_case E all t g z plan Q good safe
 refine ⟨yes,?_⟩
 rw [active_events E all t g z _ Q survivor.1 yes]
 exact exact_target all (forest t g z rs f out s actual) (rows t g z rs actual.inventory)

#print axioms exact_target
#print axioms receipt_of_cases
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end
