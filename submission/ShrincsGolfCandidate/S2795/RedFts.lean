import ShrincsGolfCandidate.S2795.RedDiscUse
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (covL)
def asked {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p
@[simp] theorem asked_pure (h : Hash) {α : Type} (a : α) : asked h (pure a : OracleComp HashSpec α) = [] := rfl
@[simp] theorem asked_hQuery (h : Hash) (q : Query) : asked h (hQuery q) = [q] := rfl
theorem asked_bind (h : Hash) {α β : Type} (p : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) :
    asked h (p >>= f) = asked h p ++ asked h (f (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: asked h (k (h q) >>= f) = q :: (asked h (k (h q)) ++ asked h (f (evalWithAnswerFn h (k (h q)))))
    rw [ih (h q)]
def Within (h : Hash) (Q : Query → Prop) {α : Type} (p : OracleComp HashSpec α) : Prop := ∀ q ∈ asked h p, Q q
theorem within_bind {h : Hash} {Q : Query → Prop} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} :
    Within h Q (p >>= f) ↔ Within h Q p ∧ Within h Q (f (evalWithAnswerFn h p)) := by
  unfold Within; rw [asked_bind]; simp only [List.mem_append, or_imp, forall_and]
theorem within_hQuery {h : Hash} {Q : Query → Prop} {q : Query} : Within h Q (hQuery q) ↔ Q q := by simp [Within]
def ftsPos : Site → Option PosN
  | .bgsGuard pos .. | .bgsMerge pos .. | .bgsEdge pos .. | .bgsNode pos .. | .bgsMerkle pos .. => some pos
  | _ => none
structure IsStrike (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (Q : Query → Prop) (s : Site) (xs : List Node) : Prop where
  len : xs.length = (parents s).length
  first : Q (siteQuery s xs)
  rep : ∀ i < siteExtra s, Q (siteRepQuery s i (repVal h (siteRepQuery s) i (h (siteQuery s xs))))
  hit : matchesSite v s (repVal h (siteRepQuery s) (siteExtra s) (h (siteQuery s xs)))
  bad : ¬ (xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u)
def FtsStrike (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (Q : Query → Prop) (pos : PosN) : Prop :=
  ∃ s xs, ftsPos s = some pos ∧ IsStrike h v sd sw Q s xs
def Ok (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (x : Node) (u : Label) : Prop := x = labelNode v u ∧ Disclosed sd sw u
section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {Q : Query → Prop} {pos : PosN}
theorem order_back {f : Nat → Node → Prop} {idx : Nat} {a b : Node} (h0 : f (2 * (idx / 2)) (order idx a b).1)
    (h1 : f (2 * (idx / 2) + 1) (order idx a b).2) : f idx a ∧ f (idx ^^^ 1) b := by
  unfold order at h0 h1
  rw [xor_one_eq]
  split_ifs at h0 h1 ⊢ with e
  · rw [show 2 * (idx / 2) = idx by omega] at h0 h1; exact ⟨h0, h1⟩
  · rw [show 2 * (idx / 2) + 1 = idx by omega] at h1; rw [show 2 * (idx / 2) = idx - 1 by omega] at h0; exact ⟨h1, h0⟩
def TopOk (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (t : Node × Node) : Prop :=
  (∀ hr : r.val = 0, Ok v sd sw t.1 (.inr (.bgsNode pos r ow ⟨0, roundL_pos _⟩ ⟨0, Nat.one_pos⟩ (.inl hr)))) ∧
  (r.val ≠ 0 → Ok v sd sw t.1 (edgeEnd pos r ow ⟨0, roundL_pos _⟩ ⟨0, Nat.two_pos⟩) ∧
    Ok v sd sw t.2 (edgeEnd pos r ow ⟨0, roundL_pos _⟩ ⟨1, Nat.one_lt_two⟩))
def EndOk (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val))
    (i : Nat) (x : Node) : Prop := ∃ hi : i < 2 ^ (d.val + 1), Ok v sd sw x (edgeEnd pos r ow d ⟨i, hi⟩)
def OwnEq (v : CircuitVals) (pos : PosN) (k i : Nat) (x : Node) : Prop := ∃ hk hi, x = labelNode v (.inr (ownerNode pos k i hk hi))
def OwnOk (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (pos : PosN) (k i : Nat) (x : Node) : Prop :=
  ∃ hk hi, Ok v sd sw x (.inr (ownerNode pos k i hk hi))
end
section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {Q : Query → Prop}
def ftsLeafNodeM (g : GoodDigest) (p : ParsedSig) (r : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  if r = 14 then ftsChainM g.pos.nat 14 (g.owner 14) 2 (g.ch.leaf r) (cap 14 2 - (g.ch.digits r).getD 2 0) ((g.ch.digits r).getD 2 0) p.guard
  else hQuery (wireBgsMerge g.pos.nat r (g.owner r) (g.ch.leaf r) t.1 t.2) >>= fun ans => pure (chainNodeOf ans)
end
end ShrincsGolfCandidate.S2795.Red
