import ShrincsGolfCandidate.Caps2833.Security.ForestFrame
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Logical.Count

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Security.ForestChain
open ShrincsGolf Forest
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem id_bind {α β : Type} (a : Id α) (f : α → Id β) : (a >>= f)=f a := rfl
private theorem id_pure {α : Type} (a : α) : (pure a : Id α)=a := rfl

theorem bounded (raw : BitVec 256) : project false raw < 2^129 :=
  (Logical.project_lt 113 raw).trans_le (by decide)

theorem input {pos tag a b : Nat} (ha : a<2^129) (hb : b<2^129)
    (eq : nodeQuery pos tag a 0 false=nodeQuery pos tag b 0 false) : a=b := by
  simp only [nodeQuery,Bool.false_eq_true,if_false] at eq
  obtain ⟨_,_,lo,mid,_,_,hi,_⟩:=ForestFrame.words eq
  omega

/-- Only references at the very same addressed chain step are compared. -/
def pairs (h : Hash) (pos tag shift : Nat) : Nat → Nat → Nat → Nat → List (Query × Query)
 | _,_,_,0 => []
 | start,a,b,n+1 =>
   let q:=nodeQuery pos (tag+start*2^shift) a 0 false
   let r:=nodeQuery pos (tag+start*2^shift) b 0 false
   (q,r)::pairs h pos tag shift (start+1) (project false (h q)) (project false (h r)) n

def Clean (h : Hash) (ps : List (Query × Query)) : Prop :=
  ∀ q r, (q,r) ∈ ps → project false (h q)=project false (h r) → q=r

theorem recover (h : Hash) (pos tag shift first a b n : Nat)
    (ha : a<2^129) (hb : b<2^129)
    (ok : chainM (m:=Id) h pos tag shift first a n=chainM (m:=Id) h pos tag shift first b n)
    (clean : Clean h (pairs h pos tag shift first a b n)) : a=b := by
  induction n generalizing first a b with
  | zero=>exact ok
  | succ n ih=>
    let q:=nodeQuery pos (tag+first*2^shift) a 0 false
    let r:=nodeQuery pos (tag+first*2^shift) b 0 false
    change Clean h ((q,r)::pairs h pos tag shift (first+1) (project false (h q)) (project false (h r)) n) at clean
    have step:=ih (first+1) (project false (h q)) (project false (h r)) (bounded _) (bounded _) ok
      (fun p t mem eq=>clean p t (List.mem_cons_of_mem _ mem) eq)
    exact input ha hb (clean q r (List.mem_cons_self) step)

theorem collision_of_distinct (h : Hash) (pos tag shift first a b n : Nat)
    (ha : a<2^129) (hb : b<2^129) (ne : a≠b)
    (ok : chainM (m:=Id) h pos tag shift first a n=chainM (m:=Id) h pos tag shift first b n) :
    ∃ q r, (q,r)∈pairs h pos tag shift first a b n ∧ project false (h q)=project false (h r) ∧ q≠r := by
  classical
  by_contra! no
  exact ne (recover h pos tag shift first a b n ha hb ok no)

theorem append (h : Hash) (pos tag shift first a k n : Nat) :
    chainM (m:=Id) h pos tag shift first a (k+n)=
      chainM (m:=Id) h pos tag shift (first+k) (chainM (m:=Id) h pos tag shift first a k) n := by
  induction k generalizing first a with
  | zero=>simp [chainM,id_pure]
  | succ k ih=>
    simp only [Nat.succ_add,chainM,id_bind]
    rw [ih]
    simp only [Nat.add_assoc,Nat.add_comm 1]

/-- The signer exposes exactly the intermediate point of the audited suffix. -/
theorem signed_cut (h : Hash) (pos tag shift node cap digit slot : Nat) (hd : digit≤cap) :
    chainOpen (m:=Id) h pos tag shift cap node (some (slot,cap-digit))=
      (chainM (m:=Id) h pos tag shift 0 node cap,
       [(slot,chainM (m:=Id) h pos tag shift 0 node (cap-digit))]) := by
  change (chainM (m:=Id) h pos tag shift (min (cap-digit) cap) _ (cap-min (cap-digit) cap),_)=_
  rw [Nat.min_eq_left (Nat.sub_le ..)]
  have he : cap-digit+digit=cap := Nat.sub_add_cancel hd
  have e:=append h pos tag shift 0 node (cap-digit) digit
  simp only [he,Nat.zero_add] at e
  have ed : cap-(cap-digit)=digit := by omega
  rw [ed,e]

#print axioms collision_of_distinct
#print axioms signed_cut
end ShrincsGolfCandidate.Caps2833.Security.ForestChain
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestGraph
open ShrincsGolf Forest
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

inductive Width | chain | merkle | full deriving DecidableEq

def Width.read : Width → BitVec 256 → Nat
 | .chain,x=>project false x
 | .merkle,x=>project true x
 | .full,x=>x.toNat

def Width.limit : Width → Nat
 | .chain=>2^129 | .merkle=>2^128 | .full=>2^256

theorem Width.lt (w : Width) (v : BitVec 256) : w.read v<w.limit := by
   cases w with
   | chain=>exact (Logical.project_lt 113 v).trans_le (by decide)
   | merkle=>exact (Logical.project_lt 112 v).trans_le (by decide)
   | full=>exact v.isLt

inductive Expr
 | zero
 | slot (i : Nat)
 | hash (w : Width) (pos tag : Nat) (top : Bool) (a b : Expr)

def Expr.eval (h : Hash) (op : Nat→Nat) : Expr→Nat
 | .zero=>0
 | .slot i=>op i
 | .hash w t tag top a b=>w.read (h (nodeQuery t tag (a.eval h op) (b.eval h op) top))

def slotLimit (i : Nat) := if i<50 then 2^129 else 2^128
def Expr.limit : Expr→Nat
 | .zero=>1 | .slot i=>slotLimit i | .hash w ..=>w.limit

theorem Expr.lt (e : Expr) (h : Hash) (op : Nat→Nat) (fit : ∀i,op i<slotLimit i) : e.eval h op<e.limit := by
   cases e with
   | zero=>exact (by decide : 0<1)
   | slot i=>exact fit i
   | hash w p t top a b=>exact w.lt _

def inputLimit (top : Bool) : Nat := if top then 2^128 else 2^129

def Expr.Well : Expr→Prop
 | .zero|.slot _=>True
 | .hash _ _ _ top a b=>a.limit≤ inputLimit top ∧ b.limit≤ inputLimit top ∧ a.Well ∧ b.Well

/-- All the hash comparisons are between the two particular executions at the
same node of the expression and hence at the same address. -/
def Expr.Checked (h : Hash) (x y : Nat→Nat) : Expr→Prop
 | .zero|.slot _=>True
 | .hash w p t top a b=>
    let q:=nodeQuery p t (a.eval h x) (b.eval h x) top
    let r:=nodeQuery p t (a.eval h y) (b.eval h y) top
    (w.read (h q)=w.read (h r)→q=r) ∧ a.Checked h x y ∧ b.Checked h x y

def Expr.Uses : Expr→Nat→Prop
 | .zero,_=>False
 | .slot j,i=>j=i
 | .hash _ _ _ _ a b,i=>a.Uses i ∨ b.Uses i

theorem inputs (top : Bool) {pos tag a b c d : Nat} (ha : a< inputLimit top) (hb : b< inputLimit top)
    (hc : c< inputLimit top) (hd : d< inputLimit top)
    (eq : nodeQuery pos tag a b top=nodeQuery pos tag c d top) : a=c ∧ b=d := by
   cases top
   · simp only [nodeQuery,inputLimit,Bool.false_eq_true,if_false] at eq ha hb hc hd
     obtain ⟨_,_,u,v,w,x,y,z⟩:=ForestFrame.words eq
     omega
   · simp only [nodeQuery,inputLimit,if_true] at eq ha hb hc hd
     obtain ⟨_,_,u,v,w,x,_,_⟩:=ForestFrame.words eq
     omega

theorem Expr.recover (e : Expr) (h : Hash) (x y : Nat→Nat) (xf : ∀i,x i<slotLimit i)
    (yf : ∀i,y i<slotLimit i) (wf : e.Well) (check : e.Checked h x y)
    (root : e.eval h x=e.eval h y) : ∀ i, e.Uses i→x i=y i := by
   induction e with
   | zero=> intro i contra;exact False.elim contra
   | slot j=> intro i eq;change j=i at eq;subst i;exact root
   | hash w p t top a b ia ib=>
     obtain ⟨q,auditA,auditB⟩:=check
     obtain ⟨aFit,bFit,wA,wB⟩:=wf
     obtain ⟨ea,eb⟩:=inputs top ((a.lt h x xf).trans_le aFit) ((b.lt h x xf).trans_le bFit)
       ((a.lt h y yf).trans_le aFit) ((b.lt h y yf).trans_le bFit) (q root)
     intro i member
     rcases member with left|right
     · exact ia wA auditA ea i left
     · exact ib wB auditB eb i right

#print axioms Expr.recover
end ShrincsGolfCandidate.Caps2833.Security.ForestGraph
end
