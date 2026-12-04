import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardIdealLevel
namespace ShrincsGolfCandidate.Sparse2928.SignGuardIdeal
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign SignGuardClimb
set_option maxRecDepth 17000
set_option maxHeartbeats 1000000

def levels (depth:Nat):(n:Nat)→n≤depth→List (Fin depth)
  | 0,_=>[]
  | n+1,h=>⟨n,by omega⟩::levels depth n (by omega)
theorem allLevels (d:Nat) (small:d≤4):levels d d (Nat.le_refl _)=(List.finRange d).reverse:=by
  interval_cases d <;> rfl

def slice (row:Fin 11) (active:Prop) [Decidable active] (xs:List Label) (slot:Fin 180):Option Label:=
  if active ∧ VerifyForestRows.baseSlot row.val≤slot.val then xs[slot.val-VerifyForestRows.baseSlot row.val]? else none

private theorem appendSlice (row:Fin 11) (active:Prop) [Decidable active] (xs:List Label) (fresh:Label) (n:Nat) (size:xs.length=n)
    (bound:n<4) (i:Fin 180):
    ((slice row active xs i).orElse (fun _=>SignGuardReduce.saved (SignGuardRoute.index row (SignGuardReduce.lev n))
      (if active then some fresh else none) i))=slice row active (xs++[fresh]) i:=by
  let start:=VerifyForestRows.baseSlot row.val
  have p:(SignGuardRoute.index row (SignGuardReduce.lev n)).val=start+n:=by change _+min n 3=_;rw [Nat.min_eq_left (by omega)]
  have eqv:i=SignGuardRoute.index row (SignGuardReduce.lev n) ↔ i.val=start+n:=
    ⟨fun e=>(congrArg Fin.val e).trans p,fun e=>Fin.ext (e.trans p.symm)⟩
  by_cases act:active
  · by_cases low:start ≤ i.val
    · simp only [slice,act,true_and,if_pos (show VerifyForestRows.baseSlot row.val ≤ i.val from low),SignGuardReduce.saved,eqv,if_true]
      have off:(i.val-start < xs.length) ∨ (i.val-start = xs.length) ∨ (xs.length < i.val-start):=by omega
      rcases off with lt|eq|gt
      · rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt,Option.orElse_some]
      · rw [List.getElem?_eq_none (by omega),Option.orElse_none,if_pos (by omega : i.val=start+n),List.getElem?_append_right (by omega)]
        rw [show i.val-start-xs.length=0 by omega];rfl
      · rw [List.getElem?_eq_none (by omega),Option.orElse_none,if_neg (by omega : i.val≠start+n),List.getElem?_eq_none (by simp only [List.length_append,List.length_cons,List.length_nil];omega)]
    · simp only [slice,act,true_and,if_neg (show ¬VerifyForestRows.baseSlot row.val ≤ i.val from low),SignGuardReduce.saved,eqv,if_neg (show i.val≠start+n by omega),Option.orElse_none]
  · simp [slice,act,SignGuardReduce.saved]

theorem fold (h:Hash) (shape:GuardShape) (r:OpenRow shape) (row:Fin 11) (edge:Fin 16)
    (digits:Fin 4→Fin 12) (addr own selected:Word) (who:Nat) (ctx:Alignment shape r row edge digits addr own selected who)
    (n:Nat) (within:n≤shape.depth) (off:Nat) (old source:Table) (prior:List Label) (agree:agreed (2^n) old source):
    let prog:=(levels shape.depth n within).foldlM (guardLevel row r who) (source,prior)
    let actual:=SignGuardReduce.model (fun _=>h) row edge digits addr own selected n off old
    let out:=evalWithAnswerFn h prog
    ∃ fields:List Label,fields.length=n ∧ out.2=fields++prior ∧ actual.plane 0=out.1 0 ∧
      (∀ i,actual.values i=slice row (who=r.owner.addr) fields i):=by
  induction n generalizing off old source prior with
  | zero=>
    intro prog actual out
    refine ⟨[],rfl,rfl,agree 0 (by decide),?_⟩
    intro i;unfold slice;split <;> rfl
  | succ n ih=>
    intro prog actual out
    have small:shape.depth≤4:=by rw [ctx.depth];exact (by decide +kernel:∀ row:Fin 11,VerifyForestRows.depth row.val≤4) row
    let j:Fin shape.depth:=⟨n,by omega⟩
    let l:=SignGuardReduce.lev n
    have fit:l.val=j.val:=Nat.min_eq_left (by omega)
    let init:=evalWithAnswerFn h (guardLevel row r who (source,prior) j)
    let field:=opened h r row j addr source
    let v:=SignGuardLevel.roots (fun _=>h) off row l edge (digits l) addr own selected old
    let firstCapture:=SignGuardLevel.opening (fun _=>h) off row l edge (digits l) addr own selected old
    obtain ⟨matching,cons,found⟩:=getLevel h shape r row edge digits addr own selected who ctx off l j fit old source prior agree
    change agreed (2^n) v init.1 at matching
    change init.2=field::prior at cons
    change firstCapture=(if who=r.owner.addr then some field else none) at found
    let t:=off+SignGuardLevel.count row l
    obtain ⟨fields,sz,suffix,root,slots⟩:=ih (by omega) t v init.1 init.2 matching
    have outEq:out=evalWithAnswerFn h ((levels shape.depth n (by omega)).foldlM (guardLevel row r who) init):=by
      simp only [out,prog,levels,List.foldlM_cons,evalWithAnswerFn_bind];rfl
    refine ⟨fields++[field],by simp [sz],?_,?_,?_⟩
    · rw [outEq];change _=_
      apply suffix.trans
      rw [cons,List.append_assoc];rfl
    · rw [outEq];exact root
    · intro i
      change ((SignGuardReduce.model (fun _=>h) row edge digits addr own selected n t v).values i).orElse
        (fun _=>SignGuardReduce.saved (SignGuardRoute.index row l) firstCapture i)=_
      rw [slots,found];exact appendSlice row (who=r.owner.addr) fields field n sz (by omega) i

theorem complete (h:Hash) (shape:GuardShape) (r:OpenRow shape) (row:Fin 11) (edge:Fin 16)
    (digits:Fin 4→Fin 12) (addr own selected:Word) (who:Nat) (ctx:Alignment shape r row edge digits addr own selected who)
    (off:Nat) (old source:Table) (prior:List Label) (agree:agreed (2^shape.depth) old source):
    let out:=evalWithAnswerFn h ((List.finRange shape.depth).reverse.foldlM (guardLevel row r who) (source,prior))
    let actual:=SignGuardInner.result (fun _=>h) off row edge digits addr own selected old
    ∃ fields:List Label,fields.length=shape.depth ∧ out.2=fields++prior ∧ actual.plane 0=out.1 0 ∧
      ∀ i,actual.values i=slice row (who=r.owner.addr) fields i:=by
  have sm:shape.depth≤4:=by rw [ctx.depth];exact (by decide +kernel:∀ row:Fin 11,VerifyForestRows.depth row.val≤4) row
  have full:=fold h shape r row edge digits addr own selected who ctx shape.depth (Nat.le_refl _) off old source prior agree
  rw [allLevels _ sm] at full
  have eq:SignGuardRoute.upper row+1=shape.depth:=by rw [ctx.depth];exact (by decide +kernel:∀ r:Fin 11,SignGuardRoute.upper r+1=VerifyForestRows.depth r.val) row
  dsimp only [SignGuardInner.result];rw [eq];exact full
end ShrincsGolfCandidate.Sparse2928.SignGuardIdeal
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardIdeal.complete
