-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4GatesFiniteRows
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Adaptive
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.TailFiniteSieve
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156 A156.C4Gates A156.Accepted
theorem lists (caps : List Nat) (n : Nat) : Frozen.words caps n=Fts.lexWords caps n:=by
 induction caps generalizing n with
 | nil=>rfl
 | cons c cs ih=>simp only [Frozen.words,Fts.lexWords,ih]
theorem root_table (g : Fin 2) : Frozen.roots g.val=Fts.rootFullList g.val:=by
 rw [Frozen.roots,Fts.rootFullList,lists,Nat.mod_eq_of_lt g.isLt]
 rfl
theorem root_field (g : Fin 2) (i : Fin 3264) (e : Nat) :
  frozenBooks.roots g i e=A156.Close.books.roots g i e:=by
 simp only [frozenBooks,A156.Close.books,root_table,Fts.rootWord_eq_getD g.val i]
theorem same_triples : ∀ i j,frozenBooks.triples i j=A156.Close.rank3 i j:=by
 decide +kernel
theorem same_ends : ∀ i j,frozenBooks.terminal i j=A156.Tail.readWord i j:=by
 decide +kernel
theorem same_books : frozenBooks=A156.Close.books:=by
 have r : frozenBooks.roots=A156.Close.books.roots :=
  funext (fun g=>funext (fun i=>funext (root_field g i)))
 have s : frozenBooks.triples=A156.Close.books.triples :=
  funext (fun i=>funext (same_triples i))
 have t : frozenBooks.terminal=A156.Close.books.terminal :=
  funext (fun i=>funext (same_ends i))
 change Books.mk frozenBooks.roots frozenBooks.triples frozenBooks.terminal=_
 rw [r,s,t]
end
end A156.Two.Envelope
end
