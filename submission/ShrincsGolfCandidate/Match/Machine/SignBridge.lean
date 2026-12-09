import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.S2795.Transfer

/-!
# Order-commutation bridge: `signIdealU` vs `BudGen.signIdealS`

`signAttemptU U_fts U_ht` runs `ftsRoundsM` before `sib0M` (matching `CODE_bgs_sign`), whereas
`BudGen.signAttemptS S U_ht U_fts` runs `sibM ... 0` (= `sib0M`) before `ftsRoundsM`.
Since both computations are independent given a fixed hash oracle `h : Hash`, they agree
on `evalWithAnswerFn h`, `compBlocks h`, and `S2795.Transfer.calls h`.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure)
open ShrincsGolfCandidate.S2795.Transfer (calls calls_bind calls_pure)

private theorem swap_eq {α β γ : Type} (h : Hash)
    (a : OracleComp HashSpec α) (b : OracleComp HashSpec β) (k : α → β → OracleComp HashSpec γ) :
    evalWithAnswerFn h (a >>= fun x => b >>= fun y => k x y) =
      evalWithAnswerFn h (b >>= fun y => a >>= fun x => k x y) ∧
    compBlocks h (a >>= fun x => b >>= fun y => k x y) =
      compBlocks h (b >>= fun y => a >>= fun x => k x y) ∧
    calls h (a >>= fun x => b >>= fun y => k x y) =
      calls h (b >>= fun y => a >>= fun x => k x y) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalWithAnswerFn_bind]
  · simp only [compBlocks_bind]; omega
  · simp only [calls_bind]; omega

private theorem bind_eq₂ {α β : Type} (h : Hash)
    {p q : OracleComp HashSpec α} {f g : α → OracleComp HashSpec β}
    (hp : evalWithAnswerFn h p = evalWithAnswerFn h q ∧ compBlocks h p = compBlocks h q ∧ calls h p = calls h q)
    (hk : evalWithAnswerFn h (f (evalWithAnswerFn h q)) = evalWithAnswerFn h (g (evalWithAnswerFn h q)) ∧
          compBlocks h (f (evalWithAnswerFn h q)) = compBlocks h (g (evalWithAnswerFn h q)) ∧
          calls h (f (evalWithAnswerFn h q)) = calls h (g (evalWithAnswerFn h q))) :
    evalWithAnswerFn h (p >>= f) = evalWithAnswerFn h (q >>= g) ∧
    compBlocks h (p >>= f) = compBlocks h (q >>= g) ∧
    calls h (p >>= f) = calls h (q >>= g) := by
  simp only [evalWithAnswerFn_bind, compBlocks_bind, calls_bind, hp.1, hp.2.1, hp.2.2, hk.1, hk.2.1, hk.2.2, and_self]

theorem signAttemptU_eq_signAttemptS (h : Hash) (S : SearchFn) (U_fts U_ht : WordFn)
    (seed : BitVec 128) (t3 : Scheme.Top) (r : RVal) (gd : GoodDigest) :
    evalWithAnswerFn h (signAttemptU U_fts U_ht seed t3 r gd) =
      evalWithAnswerFn h (signAttemptS S U_ht U_fts seed t3 r gd) ∧
    compBlocks h (signAttemptU U_fts U_ht seed t3 r gd) =
      compBlocks h (signAttemptS S U_ht U_fts seed t3 r gd) ∧
    calls h (signAttemptU U_fts U_ht seed t3 r gd) =
      calls h (signAttemptS S U_ht U_fts seed t3 r gd) := by
  have hsib : sibM seed t3 gd.pos 0 = sib0M seed gd.pos := rfl
  let tail : (List (Node × Node) × Node × List Node) → Pre → OracleComp HashSpec (Nat ⊕ Sig) :=
    fun x s0 => do
      let cr := (auth0Strip 0 s0.nd).2
      let t ← U_fts (upCtx (ftsCtx gd.pos.nat x.1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
        (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog
      match t with
      | none => pure (.inl 0)
      | some (p, a) =>
        let o := openPair p (route gd.pos.uLog (gd.owner 0))
        let f : FtsOut := ⟨nodesOf p, x.2.1, x.2.2, o.1, o.2⟩
        let d0 := (decodeHWotsTarget 0 cr a).getD []
        match ← signRestS U_ht seed t3 gd.pos 3 0 0 s0 d0 with
        | .inl c => pure (.inl c)
        | .inr os => pure (.inr (encodeSig (mkSig r gd.pos f fun l => os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩))))
  have hL : signAttemptU U_fts U_ht seed t3 r gd =
      ftsRoundsM seed gd ROUNDS [] >>= fun x => sib0M seed gd.pos >>= fun s0 => tail x s0 := by
    simp only [signAttemptU, ftsSignU, tail, bind_assoc, pure_bind]
    refine bind_congr fun x => bind_congr fun s0 => bind_congr fun t => ?_
    cases t with
    | none => rfl
    | some pa => rfl
  have hR : signAttemptS S U_ht U_fts seed t3 r gd =
      sib0M seed gd.pos >>= fun s0 => ftsRoundsM seed gd ROUNDS [] >>= fun x => tail x s0 := by
    simp only [signAttemptS, hsib, ftsSignS, tail, bind_assoc]
    refine bind_congr fun s0 => bind_congr fun x => bind_congr fun t => ?_
    cases t with
    | none => rfl
    | some pa => rfl
  rw [hL, hR]
  exact swap_eq h _ _ tail

theorem signLoopU_eq_signLoopS (h : Hash) (S : SearchFn) (U_fts U_ht : WordFn)
    (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : RVal) :
    ∀ fuel trial rej b3 b2,
      evalWithAnswerFn h (signLoopU U_fts U_ht seed msg t3 r0 fuel trial rej b3 b2) =
        evalWithAnswerFn h (signLoopS S U_ht U_fts seed msg t3 r0 fuel trial rej b3 b2) ∧
      compBlocks h (signLoopU U_fts U_ht seed msg t3 r0 fuel trial rej b3 b2) =
        compBlocks h (signLoopS S U_ht U_fts seed msg t3 r0 fuel trial rej b3 b2) ∧
      calls h (signLoopU U_fts U_ht seed msg t3 r0 fuel trial rej b3 b2) =
        calls h (signLoopS S U_ht U_fts seed msg t3 r0 fuel trial rej b3 b2)
  | 0, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | fuel + 1, trial, rej, b3, b2 => by
    unfold signLoopU signLoopS
    refine bind_eq₂ h ⟨rfl, rfl, rfl⟩ ?_
    dsimp only
    cases decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2)
        (evalWithAnswerFn h (S2795.Scheme.hQuery (wireHMsg (rAt r0 trial) msg))) with
    | none => exact signLoopU_eq_signLoopS h S U_fts U_ht seed msg t3 r0 fuel (trial + 1) rej b3 b2
    | some gd =>
      dsimp only
      by_cases hskip : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · simp only [hskip, ↓reduceIte]
        exact signLoopU_eq_signLoopS h S U_fts U_ht seed msg t3 r0 fuel (trial + 1) rej b3 b2
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        refine bind_eq₂ h (signAttemptU_eq_signAttemptS h S U_fts U_ht seed t3 (rAt r0 trial) gd) ?_
        cases evalWithAnswerFn h (signAttemptS S U_ht U_fts seed t3 (rAt r0 trial) gd) with
        | inr sig => exact ⟨rfl, rfl, rfl⟩
        | inl l =>
          dsimp only
          split_ifs <;> first | exact ⟨rfl, rfl, rfl⟩ | exact signLoopU_eq_signLoopS h S U_fts U_ht seed msg t3 r0 fuel (trial + 1) (rej + 1) _ _

theorem signIdealU_eq_signIdealS (h : Hash) (S : SearchFn) (U_fts U_ht : WordFn) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signIdealU S U_fts U_ht sk msg) = evalWithAnswerFn h (signIdealS S U_ht U_fts sk msg) ∧
    compBlocks h (signIdealU S U_fts U_ht sk msg) = compBlocks h (signIdealS S U_ht U_fts sk msg) ∧
    calls h (signIdealU S U_fts U_ht sk msg) = calls h (signIdealS S U_ht U_fts sk msg) := by
  unfold signIdealU signIdealS signWithFuelU signWithFuelS
  refine bind_eq₂ h ⟨rfl, rfl, rfl⟩ ?_
  cases (evalWithAnswerFn h (htTreeS S (skSeedOf sk) 3 0 none [])).top with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some p =>
    refine bind_eq₂ h ⟨rfl, rfl, rfl⟩ ?_
    exact signLoopU_eq_signLoopS h S U_fts U_ht (skSeedOf sk) msg _ _ M_FTS 0 0 [] []

end ShrincsGolfCandidate.S2769.Machine
