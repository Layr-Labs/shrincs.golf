import ShrincsGolfCandidate.Caps2833.Security.HmsgBill
import ShrincsGolfCandidate.Caps2833.Security.JournalMachine

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgBill
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance SaltAccount
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Deposits paid during a subcomputation fit between its actual incoming and
outgoing SHA journals. This relation includes the charge already paid. -/
def Paid (s t:Chronology.Cursor)(v:ENNReal):Prop:=Journal.saltFee s.requests+v≤Journal.saltFee t.requests
theorem Paid.refl (s:Chronology.Cursor):Paid s s 0:=by simp [Paid]
theorem Paid.trans {s t u:Chronology.Cursor}{a b:ENNReal}(ha:Paid s t a)(hb:Paid t u b):Paid s u (a+b):=by
 unfold Paid at *
 rw [←add_assoc];exact (add_le_add_left ha b).trans hb

theorem raw_journal [DecidableEq Vertex] (E:Finset Query)(t:Table Vertex)(g:Raw E)(q:Query)(s:Chronology.Cursor):
 (Chronology.advance E t g (.inl q) s).2.requests=([q].filter (·∈E))++s.requests:=by
 by_cases inc:q∈E
 · cases h:s.cache.memo q <;>simp [Chronology.advance,inc,h]
 · simp [Chronology.advance,inc]

theorem public_read [DecidableEq Vertex] (E:Finset Query)(t:Table Vertex)(g:Raw E)(q:Query)(s:Chronology.Cursor)
 (c:State)(o:Transition Advance.Answer State)(ho:o∈support (SaltAccount.step E (.inl q) c)):
 Paid s (Chronology.advance E t g (.inl q) s).2 o.fee:=by
 unfold Paid
 rw [raw_journal,bill_append,add_comm]
 exact add_le_add_left (public_bound E c q o ho) _

theorem private_raw [DecidableEq Vertex] (E:Finset Query)(t:Table Vertex)(g:Raw E)(q:Query)(s:Chronology.Cursor):
 Paid s (Chronology.advance E t g (.inl q) s).2 0:=by
 unfold Paid;rw [raw_journal,bill_append,add_zero];exact le_add_self

theorem private_label [DecidableEq Vertex] (E:Finset Query)(t:Table Vertex)(g:Raw E)(d:Vertex)(s:Chronology.Cursor):
 Paid s (Chronology.advance E t g (.inr d) s).2 0:=by exact Paid.refl s

/-- Running arbitrary private work, including any finite initial segment of the
signing salt row, can only increase the recorded credits on the physical side. -/
theorem private_code [DecidableEq Vertex] {A:Type}(E:Finset Query)(t:Table Vertex)(g:Raw E)(p:OracleComp Effects A)(s:Chronology.Cursor):
 Paid s (Chronology.follow E t g p s).2 0:=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>exact Paid.refl _
 | query_bind q tail ih=>
   let v:=Chronology.advance E t g q s
   have one:Paid s v.2 0:=by
    cases q with
    | inl a=>exact private_raw E t g a s
    | inr d=>exact private_label E t g d s
   change Paid s (Chronology.follow E t g (tail v.1) v.2).2 0
   simpa only [zero_add] using one.trans (ih v.1 v.2)

/-- A private draw is unbilled even if the physical execution aborts inside
its row. The subsequent synthetic look-up of a winner costs nothing. -/
theorem private_row [DecidableEq Vertex] {A:Type}(E:Finset Query)(t:Table Vertex)(g:Raw E)(p:OracleComp Effects A)(s:Chronology.Cursor)
 (c:State)(m:Message)(o:Transition (Advance.Answer×Option Nat) State)(ho:o∈support (SaltAccount.step E (.inr m) c)):
 Paid s (Chronology.follow E t g p s).2 o.fee:=by rw [row_fee E c m o ho];exact private_code E t g p s

theorem winner_zero (E:Finset Query)(s:State)(m:Message)(o:Transition (Advance.Answer×Option Nat) State)
 (ho:o∈support (SaltAccount.step E (.inr m) s))(j:Nat)(win:o.result.2=some j)
 (z:Transition Advance.Answer State)(hz:z∈support (SaltAccount.step E (.inl (wire m o.result.1 j)) o.state)):
 z.state=o.state ∧ z.flagged=false ∧ z.fee=0:=by
 obtain ⟨v,hv⟩:=reread E s m o ho j win
 rw [hv,mem_support_pure_iff] at hz
 subst z;exact ⟨rfl,rfl,rfl⟩

/-- The selected region may be the entire cap or a run that ended sooner. This
transfer does not assume that the signer, adversary, or verifier returned. -/
theorem whole_paid [DecidableEq Vertex] {A:Type}(E:Finset Query)(t:Table Vertex)(g:Raw E)
 (p:OracleComp Effects A)(Q:Nat)(n:ENNReal)
 (ok:Paid (Chronology.start t) (Chronology.follow E t g (limited p Q) (Chronology.start t)).2 n):
 n≤Journal.saltFee (Hazard.eval g (Hazard.whole E t p Q)).1.1.2:=by
 change n≤Journal.saltFee (Hazard.eval g (Hazard.execute E t (limited p Q) (Chronology.start t).requests (Chronology.start t).cache (Chronology.start t).bad)).1.1.2
 rw [Chronology.represents]
 simpa [Paid,Chronology.start,Journal.saltFee,Journal.hmsg,Chronology.pack] using ok
#print axioms public_read
#print axioms private_row
#print axioms winner_zero
#print axioms whole_paid
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgBill
