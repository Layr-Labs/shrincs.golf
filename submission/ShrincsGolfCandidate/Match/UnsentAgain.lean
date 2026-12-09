import ShrincsGolfCandidate.Match.UnsentProgCost

/-!
# The program asks the accepted pair again (`UnsentAgain.lean`)

`signIdeal` asks the message call of an accepted pair a second time (`Bud.askU`), and security counts the signer's calls. So the program repeats it too: its joint search is `againU fullUP` (`againU`: `BudGen.lean`).
For every hash it returns what `askU fullU` returns (`link_again`) and asks at least as much (`again_len`). The signing sheet of 2,760 pays the repeat (`V_sign_again`).
-/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.SearchP
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks hQuery compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign V V_pure V_bind_le V_of_compBlocks_le onlyQueries_pure onlyQueries_hQuery onlyQueries_bind)

theorem eval_again (h : Hash) (U : WordFn) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) : evalWithAnswerFn h (againU U c A t k) = evalWithAnswerFn h (U c A t k) := by
  unfold againU
  rw [evalWithAnswerFn_bind]
  rcases evalWithAnswerFn h (U c A t k) with _ | ⟨q, a⟩ <;> rfl

/-- The program's joint search with the repeat satisfies `LinkU60` (`BudU60.link_again60`); `same` is the field that `TopP` uses. -/
theorem link_again {U : WordFn} (hU : ProgU U) : BudU60.LinkU60 (againU U) := BudU60.link_again60 hU

/-- **Signing budget with `againU fullUP`**: the repeat is paid by the last call of the tables (`BudU60.tables60_of`). -/
theorem V_sign_again {S : SearchFn} (hL : LinkS S) (hS : Like S) (sk : SecretKey) (msg : Message) : V zSign (signIdealS S (againU fullUP) sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_sign_again60 hL hS Prog.prog_fullUP sk msg

/-- The scheme's joint search asks nothing twice, for every hash. -/
theorem once_up (h : Hash) {l : Nat} (hl : l < 3) (p : HTPos) (nds : List Node) (A : Judge) : (asked h (fullU (upOf p l nds) A (htShape l) (htHeight l))).Nodup := by
  have := once_any (Red.wotsLeafAt ⟨l + 1, by omega⟩ p) (sub_ask p hl nds) A h
  rw [← up_eq p hl nds, Red.SignU.sub_succ p hl] at this
  exact this

/-- **At least the calls of the scheme**, for every hash, twins included. -/
theorem again_len (h : Hash) {l : Nat} (hl : l < 3) (p : HTPos) (nds : List Node) (A : Judge) :
    (asked h (askU fullU (upOf p l nds) A (htShape l) (htHeight l))).length ≤ (asked h (againU fullUP (upOf p l nds) A (htShape l) (htHeight l))).length := by
  have e := fullUP_eq h (upOf p l nds) A (htShape l) (htHeight l) (Prog.cap_pos l hl)
  have n := ((once_up h hl p nds A).subperm (fullUP_mem h (upOf p l nds) A (htShape l) (htHeight l) (Prog.cap_pos l hl))).length_le
  unfold askU againU
  rw [asked_bind, asked_bind, e, List.length_append, List.length_append]
  refine Nat.add_le_add n ?_
  cases evalWithAnswerFn h (fullU (upOf p l nds) A (htShape l) (htHeight l)) with
  | none => exact le_rfl
  | some q => exact le_rfl

end ShrincsGolfCandidate.S2769.BudU
