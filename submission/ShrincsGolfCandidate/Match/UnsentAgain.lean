import ShrincsGolfCandidate.Match.SkelTop
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.SignerCaps
import ShrincsGolfCandidate.Match.UnsentBud60Main

/-! Inlined from `ShrincsGolfCandidate.Match.UnsentBudMain` (entry-count cut, TOP-C). -/
section
/-! # Budget exports. ProgU is defined in UnsentProgCost. -/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign V)

/-- **Signing budget with the program's searches.** -/
theorem V_signS {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU U) (sk : SecretKey) (msg : Message) : V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_signS60 hL hS hU sk msg
/-- **Keygen budget with the program's search.** -/
theorem V_keygenS {S : SearchFn} (hS : Like S) (sk : SecretKey) : V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 := BudU60.V_keygenS60 hS sk

/-- **Signing budget of the scheme.** -/
theorem V_sign (sk : SecretKey) (msg : Message) : V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16 := BudU60.V_sign60 sk msg
/-- **Keygen budget of the scheme.** -/
theorem V_keygen (sk : SecretKey) : V Match2769.zKey (keygenIdeal sk) ∅ ≤ 2 ^ 16 := BudU60.V_keygen60 sk

end ShrincsGolfCandidate.S2769.BudU
end


/-!
# Winning reads and call domination for the cached signer

The extra read is made only on fresh successes. The length proof counts
every guard visit, even visits to the same address with the same input.
-/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.SearchP
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Budgets (zSign V)
open ShrincsGolfCandidate.S2795.Transfer (calls calls_bind)

theorem eval_again (h : Hash) (U : WordFn) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) :
    evalWithAnswerFn h (againU U c A t k) = evalWithAnswerFn h (U c A t k) := by
  unfold againU
  rw [evalWithAnswerFn_bind]
  rcases evalWithAnswerFn h (U c A t k) with _ | ⟨q, a⟩ <;> rfl

theorem link_again {U : WordFn} (hU : ProgU U) (h : Hash) (c : Ctx) (A : Judge)
    (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    evalWithAnswerFn h (againU U c A t k) = evalWithAnswerFn h (askU fullU c A t k) :=
  (eval_again h U c A t k).trans (hU.same h c A t k ht)

theorem again_len (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    (asked h (askU fullU c A t k)).length ≤ (asked h (againU fullUP c A t k)).length :=
  (againU_refines h c A t k ht).2.1

/-- The signer budget uses the same prices and empty-cache laws as the
ideal program, with the indexed joint search substituted. -/
theorem V_sign_again
    {S : SearchFn} (hL : LinkS S) (hS : Signer.Like S) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealS S (againU fullUP) sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_sign_again60_closed hL hS Prog.prog_fullUP sk msg

namespace Again

def Dom (h : Hash) {α : Type} (p q : OracleComp HashSpec α) : Prop :=
  evalWithAnswerFn h p = evalWithAnswerFn h q ∧ calls h q ≤ calls h p

theorem Dom.refl {h : Hash} {α : Type} {p : OracleComp HashSpec α} : Dom h p p := ⟨rfl, le_rfl⟩

theorem Dom.bind {h : Hash} {α β : Type} {p q : OracleComp HashSpec α}
    {f g : α → OracleComp HashSpec β} (hp : Dom h p q) (hk : ∀ x, Dom h (f x) (g x)) :
    Dom h (p >>= f) (q >>= g) := by
  unfold Dom
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, calls_bind, calls_bind, hp.1]
  exact ⟨(hk _).1, Nat.add_le_add hp.2 (hk _).2⟩

variable (h : Hash)

theorem calls_length {α : Type} (p : OracleComp HashSpec α) : calls h p = (asked h p).length := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = (asked h (k (h q))).length + 1
    rw [ih, Nat.add_comm]

theorem joint (c : Ctx) (A : Judge) (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    Dom h (againU fullUP c A t k) (askU fullU c A t k) :=
  ⟨link_again Prog.prog_fullUP h c A t k ht, by
    rw [calls_length, calls_length]; exact again_len h c A t k ht⟩

theorem top (nds : List (List Node)) :
    Dom h (searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3))
      (searchM (htCtx 3 0 nds) (htShape 3) (htHeight 3)) := by
  have hp : Signer.Plain (htCtx 3 0 nds) := fun _ _ _ => rfl
  have ha := Signer.ask_ht 3 0 (by decide) (by decide) nds
  refine ⟨searchP_eq h _ hp _ _, ?_⟩
  rw [calls_length, calls_length]
  exact searchP_ge h _ hp ha.1 ha.2

theorem keygen (sk : SecretKey) : Dom h (keygenIdealS searchP sk) (keygenIdeal sk) := by
  rw [← keygenIdealS_searchM]
  unfold keygenIdealS htTreeS
  refine Dom.bind ?_ fun _ => Dom.refl
  exact Dom.bind Dom.refl fun _ => Dom.bind (top h _) fun _ => Dom.refl

theorem tree (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) (up : Node) (c : PrefixCache) :
    Dom h (signTreeS (againU fullUP) seed p l up c) (signTreeS (askU fullU) seed p l up c) := by
  have hp : ∀ i < 3, 0 < (htShape i).cap := by decide +kernel
  unfold signTreeS
  dsimp only
  cases c.wins.lookup (l, htTree l p.nat) with
  | some => exact Dom.refl
  | none =>
    refine Dom.bind ?_ fun _ => Dom.refl
    unfold htTreeU
    exact Dom.bind Dom.refl fun _ => Dom.bind (joint h _ _ _ _ (hp l hl)) fun _ => Dom.refl

theorem fts (seed : BitVec 128) (gd : GoodDigest) (sib : Node) :
    Dom h (ftsOfferU (againU fullUP) seed gd sib) (ftsOfferU (askU fullU) seed gd sib) := by
  have hp : ∀ u < 7, 4 ≤ u → 0 < (ftsShape u).cap := by decide +kernel
  have hu : gd.pos.uLog < 7 ∧ 4 ≤ gd.pos.uLog := by
    unfold HTPos.uLog HTPos.sh shallow
    split_ifs <;> decide
  unfold ftsOfferU
  exact Dom.bind Dom.refl fun _ => Dom.bind (joint h _ _ _ _ (hp _ hu.1 hu.2)) fun _ => Dom.refl

theorem attempt (seed : BitVec 128) (t3 : Scheme.Top) (r : MRVal) (gd : GoodDigest) (c : PrefixCache) :
    Dom h (signAttemptS searchP (againU fullUP) seed t3 r gd c)
      (signAttemptS searchM (askU fullU) seed t3 r gd c) := by
  unfold signAttemptS
  dsimp only
  split
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w2, a2, c2⟩)
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w1, a1, c1⟩)
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w0, a0, c0⟩)
  · exact Dom.refl
  exact Dom.bind (fts h _ _ _) fun _ => Dom.refl

theorem loop (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r : MRVal) : ∀ fuel trial rej c,
    Dom h (signLoopS searchP (againU fullUP) seed msg t3 r fuel trial rej c)
      (signLoopS searchM (askU fullU) seed msg t3 r fuel trial rej c)
  | 0, _, _, _ => Dom.refl
  | fuel + 1, trial, rej, c => by
    rw [signLoopS, signLoopS]
    refine Dom.bind Dom.refl fun a => ?_
    have ih := loop seed msg t3 r fuel
    split
    · exact ih _ _ _
    split
    · exact ih _ _ _
    refine Dom.bind (attempt h _ _ _ _ _) ?_
    rintro (c' | sig)
    · dsimp only
      split
      · exact Dom.refl
      exact ih _ _ _
    exact Dom.refl

theorem sparse (seed : BitVec 128) :
    Dom h (Sparse.treeM searchP seed) (Sparse.treeM searchM seed) := by
  unfold Sparse.treeM
  exact Dom.bind Dom.refl fun _ => Dom.bind (top h _) fun _ => Dom.refl

theorem sign (sk : SecretKey) (msg : Message) :
    Dom h (signIdealS searchP (againU fullUP) sk msg) (signIdeal sk msg) := by
  rw [← signIdealS_self]
  unfold signIdealS signWithFuelS
  refine Dom.bind (sparse h _) fun tc => ?_
  dsimp only
  split
  · exact Dom.refl
  exact Dom.bind Dom.refl fun _ => loop h _ _ _ _ _ _ _ _

end Again
end ShrincsGolfCandidate.S2769.BudU

namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec Scheme Bud ShrincsGolfCandidate.S2769.Top
open Red (Sizes69 idealProgram)
open ShrincsGolfCandidate.S2795.Transfer (calls_map)

namespace BudU.Again

/-- All three programs return the ideal answer and cover its query count. -/
theorem program (h : Hash) (p : Program) (i : Input Sizes69 p) :
    Dom h (idealProgramS searchP (againU fullUP) p i) (idealProgram p i) := by
  cases p with
  | keygen =>
    have d := keygen h i
    change Dom h (some <$> keygenIdealS searchP i) (some <$> keygenIdeal i)
    exact ⟨by rw [evalWithAnswerFn_map, evalWithAnswerFn_map, d.1],
      by rw [calls_map, calls_map]; exact d.2⟩
  | sign => exact sign h i.1 i.2
  | verify => exact Dom.refl

end BudU.Again

namespace Top

variable {layout : Layout} {image : Program → Riscv.Image}

/-- Refinement of the indexed searches suffices for the completeness theorem. -/
theorem outputRefinesP (ok : ∀ p, ProgOkP layout image p) : OutputRefines layout image :=
  fun h p i => (ok p h i).1.trans (BudU.Again.program h p i).1

theorem callsDomP (ok : ∀ p, ProgOkP layout image p) : CallsDom layout image := by
  intro h p i
  rw [(ok p h i).2.2.1]
  exact (BudU.Again.program h p i).2

end Top
end ShrincsGolfCandidate.S2769
