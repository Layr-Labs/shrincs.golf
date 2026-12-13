import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.SkelTop
import ShrincsGolfCandidate.Match.UnsentAgain
import ShrincsGolfCandidate.Match.SignerCaps
import ShrincsGolfCandidate.S2795.RedFts

/-!
# The certificate for programs with other searches (`TopP.lean`)

**Target of the program proofs**: `ProgOkP p` for the three programs. Keygen computes `keygenIdealS searchP`, sign `signIdealS searchP (againU fullUP)`, with the same output, compressions and
calls. `certificate_of_programs` gives the certificate. Its hypotheses about the searches `S` and `U` are `SearchRef` (same result as `searchM`, and every input of `searchM` is asked),
`JointRef` (same result as `askU fullU`, and at least as many calls) and the two budgets.

Security counts the signer's calls, so the program may not make fewer than `signIdeal`. That is why it asks the accepted pair again (`UnsentAgain.lean`).
-/

namespace ShrincsGolfCandidate.S2769.Top

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 idealProgram ideal_secure66)
open ShrincsGolfCandidate.S2769.Bud (SearchFn WordFn askU againU ftsSignS htTreeS htTreeU signTreeS keygenIdealS signAttemptS ftsOfferU signLoopS signWithFuelS signIdealS signIdealS_self compBlocks_verifyIdeal_le)
open ShrincsGolfCandidate.S2769.BudU (upOf sh_lt signAttemptS_flat)
open ShrincsGolfCandidate.S2769.BudU60 (nat_lt)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Red (asked asked_pure asked_bind)
open ShrincsGolfCandidate.S2795.Budgets (V zSign countBlocks compBlocks_map ev_bind ev_map evalWithAnswerFn_countBlocks expectedValue_withRandomOracle_congr)
open ShrincsGolfCandidate.S2795.Transfer (calls calls_pure calls_bind calls_map security_of_ideal)
open scoped BigOperators ENNReal

/-! ### The search -/

/-- The searches that the programs make: trees of the four layers and few-time tops. -/
def Srch (c : Ctx) (t : Tr) (k : Nat) : Prop :=
  (∃ l < 4, ∃ tree < 2 ^ 64, ∃ nds, c = htCtx l tree nds ∧ t = htShape l ∧ k = htHeight l) ∨
  ∃ s < 3, ∃ pos < 2 ^ 40, ∃ tops, c = ftsCtx pos tops ∧ t = ftsShape (4 + s) ∧ k = 4 + s

/-- For every hash, `S` finds what `searchM` finds, and asks every input of `searchM`. -/
structure SearchRef (S : SearchFn) : Prop where
  same : ∀ (h : Hash) {c : Ctx} {t : Tr} {k : Nat}, Srch c t k → evalWithAnswerFn h (S c t k) = evalWithAnswerFn h (searchM c t k)
  asks : ∀ (h : Hash) {c : Ctx} {t : Tr} {k : Nat}, Srch c t k → ∀ q ∈ asked h (searchM c t k), q ∈ asked h (S c t k)

theorem calls_asked (h : Hash) {α : Type} (p : OracleComp HashSpec α) : calls h p = (asked h p).length := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = (asked h (k (h q))).length + 1
    rw [ih, Nat.add_comm]

theorem srch_nodup (h : Hash) {c : Ctx} {t : Tr} {k : Nat} (hs : Srch c t k) : (asked h (searchM c t k)).Nodup := by
  rcases hs with ⟨l, hl, tree, ht, nds, rfl, rfl, rfl⟩ | ⟨s, hs, pos, hp, tops, rfl, rfl, rfl⟩
  · have a := Signer.ask_ht l tree hl ht nds
    exact Signer.search2_nodup h _ _ _ a.1 a.2
  · have a := Signer.ask_fts pos (4 + s) (by omega) (by omega) tops
    exact Signer.search2_nodup h _ _ _ a.1 a.2

/-! ### Same output, at least as many calls -/

/-- `p` returns what `q` returns and makes at least as many calls. -/
def Dom (h : Hash) {α : Type} (p q : OracleComp HashSpec α) : Prop := evalWithAnswerFn h p = evalWithAnswerFn h q ∧ calls h q ≤ calls h p
theorem Dom.rfl {h : Hash} {α : Type} {p : OracleComp HashSpec α} : Dom h p p := ⟨Eq.refl _, le_rfl⟩
theorem Dom.bind {h : Hash} {α β : Type} {p q : OracleComp HashSpec α} {f g : α → OracleComp HashSpec β} (h1 : Dom h p q) (h2 : ∀ a, Dom h (f a) (g a)) :
    Dom h (p >>= f) (q >>= g) := by
  unfold Dom
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, calls_bind, calls_bind, h1.1]
  exact ⟨(h2 _).1, Nat.add_le_add h1.2 (h2 _).2⟩

variable {S : SearchFn} {U : WordFn}

section
variable (R : SearchRef S) (h : Hash)
include R

theorem dom_search {c : Ctx} {t : Tr} {k : Nat} (hs : Srch c t k) : Dom h (S c t k) (searchM c t k) :=
  ⟨R.same h hs, by rw [calls_asked, calls_asked]; exact ((srch_nodup h hs).subperm (R.asks h hs)).length_le⟩
theorem dom_tree (seed : BitVec 128) {l tree : Nat} (hl : l < 4) (ht : tree < 2 ^ 64) (pre : Option Pre) (ds : List Nat) :
    Dom h (htTreeS S seed l tree pre ds) (htTreeM seed l tree pre ds) :=
  Dom.bind Dom.rfl fun _ => Dom.bind (dom_search R h (.inl ⟨l, hl, tree, ht, _, rfl, rfl, rfl⟩)) fun _ => Dom.rfl
theorem dom_fts (seed : BitVec 128) (gd : GoodDigest) : Dom h (ftsSignS S seed gd) (ftsSignS searchM seed gd) :=
  Dom.bind Dom.rfl fun _ => Dom.bind (dom_search R h (.inr ⟨gd.pos.sh, sh_lt _, _, nat_lt _, _, rfl, rfl, rfl⟩)) fun _ => Dom.rfl
/-- **Keygen.** -/
theorem dom_keygen (sk : SecretKey) : Dom h (keygenIdealS S sk) (keygenIdeal sk) :=
  Dom.bind (dom_tree R h _ (by decide) (by decide) _ _) fun _ => Dom.rfl
end

/-! ### The signer -/

/-- For every hash, `U` returns what `askU fullU` returns, and makes at least as many calls: in trees 0 to 2, and in the few-time top (`BudU60.upF`). -/
def JointRef (U : WordFn) : Prop :=
  (∀ (h : Hash), ∀ l < 3, ∀ p nds A, Dom h (U (upOf p l nds) A (htShape l) (htHeight l)) (askU fullU (upOf p l nds) A (htShape l) (htHeight l))) ∧
  ∀ (h : Hash) (p : HTPos) tops A, Dom h (U (BudU60.upF p tops) A (ftsShape p.uLog) p.uLog) (askU fullU (BudU60.upF p tops) A (ftsShape p.uLog) p.uLog)

theorem cap_fts : ∀ u < 7, 4 ≤ u → 0 < (ftsShape u).cap := by decide +kernel

/-- The joint search of the few-time top asks nothing twice (as `BudU.once_up`). -/
theorem once_upF (h : Hash) (p : HTPos) (tops : List (Node × Node)) (A : Judge) : (asked h (fullU (BudU60.upF p tops) A (ftsShape p.uLog) p.uLog)).Nodup := by
  have nd := BudU.once_any (Red.wotsLeafAt 0 p) (BudU60.fts_ask p tops) A h
  have eh : (Red.wotsLeafAt 0 p).sub.height = p.uLog := by rw [Red.SignU.sub_zero p]; exact BudU60.posULog_nat p
  have es : (Red.wotsLeafAt 0 p).sub.shape = ftsShape p.uLog := by
    rw [Red.SignU.sub_zero p]; change ftsShape (Red.posULog p.nat) = _; rw [BudU60.posULog_nat]
  rw [← BudU60.upF_eq, eh, es] at nd
  exact nd

/-- At least the calls of the scheme in the few-time top (as `BudU.again_len`). -/
theorem again_lenF (h : Hash) (p : HTPos) (tops : List (Node × Node)) (A : Judge) :
    (asked h (askU fullU (BudU60.upF p tops) A (ftsShape p.uLog) p.uLog)).length ≤ (asked h (againU fullUP (BudU60.upF p tops) A (ftsShape p.uLog) p.uLog)).length := by
  obtain ⟨h4, h7⟩ := BudU60.uLog_range p
  have hc := cap_fts _ h7 h4
  have e := SearchP.fullUP_eq h (BudU60.upF p tops) A (ftsShape p.uLog) p.uLog hc
  have n := ((once_upF h p tops A).subperm (SearchP.fullUP_mem h (BudU60.upF p tops) A (ftsShape p.uLog) p.uLog hc)).length_le
  unfold askU againU
  rw [asked_bind, asked_bind, e, List.length_append, List.length_append]
  refine Nat.add_le_add n ?_
  cases evalWithAnswerFn h (fullU (BudU60.upF p tops) A (ftsShape p.uLog) p.uLog) with
  | none => exact le_rfl
  | some q => exact le_rfl

/-- **The search of the sign program.** -/
theorem again_ref : JointRef (againU fullUP) :=
  ⟨fun h l hl p nds A =>
    ⟨(BudU.link_again BudU.Prog.prog_fullUP).same h l hl p nds A, by rw [calls_asked, calls_asked]; exact BudU.again_len h hl p nds A⟩,
   fun h p tops A =>
    ⟨(BudU.link_again BudU.Prog.prog_fullUP).sameF h p tops A, by rw [calls_asked, calls_asked]; exact again_lenF h p tops A⟩⟩

section
variable (R : SearchRef S) (J : JointRef U) (h : Hash)
include J in
theorem dom_treeU (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) (ctr : Nat) (pre up : Pre) (ds : List Nat) :
    Dom h (signTreeS U seed p l ctr pre up ds) (signTreeS (askU fullU) seed p l ctr pre up ds) :=
  Dom.bind (Dom.bind Dom.rfl fun _ => Dom.bind (J.1 h l hl p _ _) fun _ => Dom.rfl) fun _ => Dom.rfl
include J in
/-- The few-time top with its offers. -/
theorem dom_offer (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : Dom h (ftsOfferU U seed gd sib) (ftsOfferU (askU fullU) seed gd sib) := by
  unfold ftsOfferU
  refine Dom.bind Dom.rfl fun x => ?_
  rcases x with ⟨tops, g, eds⟩
  exact Dom.bind (J.2 h gd.pos tops _) fun _ => Dom.rfl
include R J
theorem dom_attempt (seed : BitVec 128) (t3 : Scheme.Top) (r : MRVal) (gd : GoodDigest) : Dom h (signAttemptS S U seed t3 r gd) (signAttemptS searchM (askU fullU) seed t3 r gd) := by
  rw [signAttemptS_flat, signAttemptS_flat]
  refine Dom.bind Dom.rfl fun s0 => Dom.bind (dom_offer J h seed gd s0.nd) fun f => ?_
  rcases f with _ | ⟨f, d0⟩
  · exact Dom.rfl
  refine Dom.bind Dom.rfl fun s1 => Dom.bind (dom_treeU J h seed _ (by decide) _ _ _ _) fun x => ?_
  rcases x with c | ⟨o0, d1⟩
  · exact Dom.rfl
  refine Dom.bind Dom.rfl fun s2 => Dom.bind (dom_treeU J h seed _ (by decide) _ _ _ _) fun x => ?_
  rcases x with c | ⟨o1, d2⟩
  · exact Dom.rfl
  refine Dom.bind Dom.rfl fun s3 => Dom.bind (dom_treeU J h seed _ (by decide) _ _ _ _) fun x => ?_
  rcases x with c | ⟨o2, d3⟩ <;> exact Dom.rfl
theorem dom_loop (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) : ∀ fuel trial rej b3 b2,
    Dom h (signLoopS S U seed msg t3 r0 fuel trial rej b3 b2) (signLoopS searchM (askU fullU) seed msg t3 r0 fuel trial rej b3 b2)
  | 0, _, _, _, _ => Dom.rfl
  | fuel + 1, trial, rej, b3, b2 => by
    have ih := dom_loop seed msg t3 r0 fuel (trial + 1)
    rw [signLoopS, signLoopS]
    refine Dom.bind Dom.rfl fun a => ?_
    cases decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) a with
    | none => exact ih _ _ _
    | some gd =>
      dsimp only
      by_cases hb : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hb, if_pos hb]; exact ih _ _ _
      · rw [if_neg hb, if_neg hb]
        refine Dom.bind (dom_attempt R J h seed t3 _ gd) fun r => ?_
        cases r with
        | inr sig => exact Dom.rfl
        | inl l =>
          dsimp only
          by_cases h1 : 3 < l
          · rw [if_pos h1, if_pos h1]; exact Dom.rfl
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : rej + 1 > REJ_CAP
            · rw [if_pos h2, if_pos h2]; exact Dom.rfl
            · rw [if_neg h2, if_neg h2]; exact ih _ _ _
/-- **Signing.** -/
theorem dom_sign (sk : SecretKey) (msg : Message) : Dom h (signIdealS S U sk msg) (signIdeal sk msg) := by
  rw [← signIdealS_self]
  unfold signIdealS signWithFuelS
  have d : Dom h (Sparse.treeM S (skSeedOf sk)) (Sparse.treeM searchM (skSeedOf sk)) :=
    Dom.bind Dom.rfl fun _ => Dom.bind (dom_search R h (.inl ⟨3, by decide, 0, by decide, _, rfl, rfl, rfl⟩)) fun _ => Dom.rfl
  refine Dom.bind d fun t => ?_
  dsimp only
  cases t.1.top with
  | none => exact Dom.rfl
  | some p => exact Dom.bind Dom.rfl fun _ => dom_loop R J h _ _ _ _ _ _ _ _ _
end

/-! ### The programs -/

def CompRefinesS (S : SearchFn) (U : WordFn) (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  (evalWithAnswerFn h ((sub69 layout image).run p input)).compressions = compBlocks h (idealProgramS S U p input)

theorem Dom.map {h : Hash} {α β : Type} {p q : OracleComp HashSpec α} (f : α → β) (d : Dom h p q) : Dom h (f <$> p) (f <$> q) :=
  ⟨by rw [evalWithAnswerFn_map, evalWithAnswerFn_map, d.1], by rw [calls_map, calls_map]; exact d.2⟩

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal signIdealS keygenIdealS

theorem dom_program (R : SearchRef S) (J : JointRef U) (h : Hash) (p : Program) (input : Input Sizes69 p) : Dom h (idealProgramS S U p input) (idealProgram p input) := by
  cases p with
  | keygen => exact (dom_keygen R h input).map some
  | sign => exact dom_sign R J h input.1 input.2
  | verify => exact Dom.rfl

/-! ### Compression budgets -/

private theorem expectedValue_countBlocks_eq_V {α : Type} (z : ENNReal) (oa : OracleComp HashSpec α) :
    expectedValue (withRandomOracle (Prod.snd <$> countBlocks oa)) (fun n => z ^ n) = V z oa ∅ := by
  rw [withRandomOracle, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, ev_map]
  rfl

private theorem evalWithAnswerFn_honest_keygen_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hk : (evalWithAnswerFn h (sub.run .keygen sk)).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkg] at hk
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hk]
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsg : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]

private theorem evalWithAnswerFn_honest_sign_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (hsg : (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkgRun : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkgRun] at hkg
  cases hkgOut : kgRes.output with
  | none => simp [hkgOut] at hkg
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsgRun : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    rw [hsgRun] at hsg
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hsg]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hsg]

theorem compBlocks_idealProgram_verify_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    compBlocks h (idealProgramS S U .verify (msg, pk, sig)) ≤ 2260 :=
  (compBlocks_map h (fun ok : Bool => if ok then some () else none) (verifyIdeal pk msg sig)).trans_le
    (compBlocks_verifyIdeal_le h pk msg sig)

private theorem evalWithAnswerFn_honest_keygen_comp {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefinesS S U layout image) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).compressions .keygen = compBlocks h (keygenIdealS S sk) := by
  apply evalWithAnswerFn_honest_keygen_comp_aux (sub69 layout image) h sk msg
  rw [hcomp h .keygen sk]
  exact compBlocks_map h some (keygenIdealS S sk)

private theorem evalWithAnswerFn_honest_sign_comp {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefinesS S U layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).compressions .sign =
      compBlocks h (signIdealS S U sk msg) := by
  have hkg : (evalWithAnswerFn h ((sub69 layout image).run .keygen sk)).output.isSome := by
    rw [href h .keygen sk]
    change (evalWithAnswerFn h (some <$> keygenIdeal sk)).isSome = true
    rw [evalWithAnswerFn_map]
    rfl
  exact evalWithAnswerFn_honest_sign_comp_aux (sub69 layout image) h sk msg _ hkg (hcomp h .sign (sk, msg))

private theorem withRandomOracle_map' {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    withRandomOracle (f <$> oa) = f <$> withRandomOracle oa := by
  simp only [withRandomOracle, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **Compression budgets**: both are moments now. -/
theorem budgetsS {layout : Layout} {image : Program → Riscv.Image} (H : ∀ sk msg, V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16) (K : ∀ sk, V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16)
    (href : OutputRefines layout image) (hcomp : CompRefinesS S U layout image) : (sub69 layout image).CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat, (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_KEYGEN) = Match2769.zKey ^ n := by
      intro n; unfold Match2769.zKey
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((sub69 layout image).honest sk msg)) (fun r => Match2769.zKey ^ (r.compressions .keygen)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .keygen) <$> (sub69 layout image).honest sk msg)) (fun n => Match2769.zKey ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash, evalWithAnswerFn h ((fun r => r.compressions .keygen) <$> (sub69 layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (keygenIdealS S sk)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_keygen_comp hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq, expectedValue_countBlocks_eq_V Match2769.zKey (keygenIdealS S sk)]
    exact K sk
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat, (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) = zSign ^ n := by
      intro n; unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((sub69 layout image).honest sk msg)) (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> (sub69 layout image).honest sk msg)) (fun n => zSign ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash, evalWithAnswerFn h ((fun r => r.compressions .sign) <$> (sub69 layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (signIdealS S U sk msg)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_sign_comp href hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq, expectedValue_countBlocks_eq_V zSign (signIdealS S U sk msg)]
    exact H sk msg

theorem verifyLimitS {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefinesS S U layout image) : (sub69 layout image).VerificationCompressionLimit := by
  intro h input
  rw [hcomp h .verify input]
  rcases input with ⟨msg, pk, sig⟩
  refine le_trans (Nat.mul_le_mul_left _ (compBlocks_idealProgram_verify_le h msg pk sig)) ?_
  change 5024 * 2260 ≤ 4121 * S_BYTES
  decide

/-- **The certificate** from the three programs, if they use the searches `S` and `U`. -/
theorem certificate_of_programs_of_secure (hsec : ShrincsGolfCandidate.S2795.Transfer.IdealSecure (sizes := Sizes69) idealProgram) {layout : Layout} {image : Program → Riscv.Image} {C : Nat} (R : SearchRef S) (J : JointRef U)
    (H : ∀ sk msg, V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16) (K : ∀ sk, V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16)
    (hadm : (sub69 layout image).Admission) (hok : ∀ p, ProgOkS S U layout image p) (hcyc : (sub69 layout image).VerificationCycles C)
    (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) : ShrincsGolf.Certificate (sub69 layout image) C :=
  have href : OutputRefines layout image := fun h p i => (hok p h i).1.trans (dom_program R J h p i).1
  have hcomp : CompRefinesS S U layout image := fun h p i => (hok p h i).2.1
  { admission := hadm
    completeness := submission_completeness href
    compressionBudgets := budgetsS H K href hcomp
    verificationCycles := hcyc
    verificationCycleLimit := hclim
    verificationCompressionLimit := verifyLimitS hcomp
    security := security_of_ideal (sub := sub69 layout image) (ideal := idealProgram) hsec href fun h p i =>
      (dom_program R J h p i).2.trans (hok p h i).2.2.1.ge
    termination := fun h p i => (hok p h i).2.2.2 }

/-- **The certificate** from the three programs, if they use the searches `S` and `U`. -/
theorem certificate_of_programs (hsec : ShrincsGolfCandidate.S2795.Transfer.IdealSecure (sizes := Sizes69) idealProgram) {layout : Layout} {image : Program → Riscv.Image} {C : Nat} (R : SearchRef S) (J : JointRef U)
    (H : ∀ sk msg, V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16) (K : ∀ sk, V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16)
    (hadm : (sub69 layout image).Admission) (hok : ∀ p, ProgOkS S U layout image p) (hcyc : (sub69 layout image).VerificationCycles C)
    (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) : ShrincsGolf.Certificate (sub69 layout image) C :=
  certificate_of_programs_of_secure hsec R J H K hadm hok hcyc hclim

/-- Compatibility corollary for the older window hypothesis. -/
theorem certificate_of_programs94 (hW : KeyW.Security.WinBill94) {layout : Layout} {image : Program → Riscv.Image} {C : Nat} (R : SearchRef S) (J : JointRef U)
    (H : ∀ sk msg, V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16) (K : ∀ sk, V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16)
    (hadm : (sub69 layout image).Admission) (hok : ∀ p, ProgOkS S U layout image p) (hcyc : (sub69 layout image).VerificationCycles C)
    (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) : ShrincsGolf.Certificate (sub69 layout image) C :=
  certificate_of_programs_of_secure (ideal_secure66 hW) R J H K hadm hok hcyc hclim

end ShrincsGolfCandidate.S2769.Top
