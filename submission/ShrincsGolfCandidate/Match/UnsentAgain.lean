import ShrincsGolfCandidate.Match.UnsentProgCost

/-!
# The program asks the accepted pair again (`UnsentAgain.lean`)

`signIdeal` asks the message call of an accepted pair a second time (`Bud.askU`), and security counts the signer's calls. So the program repeats it too: its joint search is `againU fullUP` (`againU`: `BudGen.lean`).
For every hash it returns what `askU fullU` returns (`link_again`) and asks at least as much (`again_len`). The signing sheet pays the repeat (`V_sign_again`).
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

theorem link_again {U : WordFn} (hU : ProgU U) : LinkU (againU U) where
  same h l hl p nds A := (eval_again h U _ _ _ _).trans (hU.same h l hl p nds A)
  only hc A t k := onlyQueries_bind (hU.only hc A t k) fun o => by
    rcases o with _ | ⟨q, a⟩
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc ..)) fun _ => onlyQueries_pure _ _
  hard h l hl p nds A := by
    unfold againU
    rw [compBlocks_bind]
    refine Nat.add_le_add (hU.cap h l hl p nds A) ?_
    rcases evalWithAnswerFn h (U (upOf p l nds) A (htShape l) (htHeight l)) with _ | ⟨q, a⟩
    · exact Nat.zero_le _
    · dsimp only
      rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
      exact (one_up p l nds ..).le

/-- The repeat is paid by the last call of `Tables.joint`, as in `tables_scheme`. -/
theorem tables_again {S : SearchFn} {U UF : WordFn} (hS : Like S) (hU : ProgU U) (hF : ProgF UF) : Tables S (againU U) UF nums where
  top := (tables_of hS hU hF).top
  fts := fts_of hF
  joint l hl p nds cr hcr ch h0 := by
    refine (V_bind_le zSign _ _ ch zSign fun x _ => ?_).trans ((mul_le_mul' (joint_ok l hl p nds cr hcr _ (fun h => hU.good h l hl p nds _) (fun h => hU.cap h l hl p nds _) ch h0) le_rfl).trans
      (pow_succ _ _).ge)
    obtain ⟨o, c⟩ := x
    rcases o with _ | ⟨q, a⟩
    · dsimp only; rw [V_pure]; exact one_le_zSign
    · refine (V_of_compBlocks_le zSign one_le_zSign _ 1 (fun h => ?_) _).trans (pow_one _).le
      rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
      exact (one_up p l nds ..).le

/-- **Signing budget with `againU fullUP`** in the trees and `fullUP` in the few-time tops. -/
theorem V_sign_again {S : SearchFn} (hL : LinkS S) (hS : Like S) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealS S (againU fullUP) fullUP sk msg) ∅ ≤ 2 ^ 16 :=
  sign_of hL (link_again Prog.prog_fullUP) Prog.progF_fullUP.toLinkF (tables_again hS Prog.prog_fullUP Prog.progF_fullUP) sk msg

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

/-- The joint search of a few-time top asks nothing twice, for every hash. -/
theorem once_fts (h : Hash) (p : HTPos) (tops : List (Node × Node)) (A : Judge) : (asked h (fullU (ftsUp p tops) A (ftsShape p.uLog) p.uLog)).Nodup := by
  have := once_any (Red.wotsLeafAt 0 p) (fts_ask p tops) A h
  have e : (Red.wotsLeafAt 0 p).sub.shape = ftsShape p.uLog := by rw [Red.SignU.sub_zero p]; exact congrArg ftsShape (Red.SignU.posULog_nat p)
  rw [← fts_eq p tops, fts_height p, e] at this
  exact this

/-- **At least the calls of the scheme** in a few-time top (`fullUA`), for every hash, twins included. -/
theorem lenF (h : Hash) (p : HTPos) (tops : List (Node × Node)) (A : Judge) :
    (asked h (fullUA (ftsUp p tops) A (ftsShape p.uLog) p.uLog)).length ≤ (asked h (fullUP (ftsUp p tops) A (ftsShape p.uLog) p.uLog)).length := by
  obtain ⟨u4, u7⟩ := uLog_lt p
  have n := ((once_fts h p tops A).subperm (fullUP_mem h (ftsUp p tops) A (ftsShape p.uLog) p.uLog (Prog.cap_fts _ u7 u4))).length_le
  rw [← Prog.blocks_len h _ ((onlyQueries_fullUA _ A _ _).2 (only_full (P := fun q => q.blocks = 1) (one_fts_up p tops) A _ _)), compBlocks_fullUA,
    Prog.blocks_len h _ (only_full (P := fun q => q.blocks = 1) (one_fts_up p tops) A _ _)]
  exact n

end ShrincsGolfCandidate.S2769.BudU
