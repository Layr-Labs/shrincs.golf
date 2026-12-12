import ShrincsGolfCandidate.Match.BudSearch
import ShrincsGolfCandidate.Match.SparseProof

/-!
# Keygen and signing with any tree search (`BudGen.lean`)

Copies of `keygenIdeal` and `signIdeal` (`SkelScheme.lean`) with two searches as arguments: `S` for the top tree, `U` for the searches that offer their top pairs to
the message hash of the leaf above: the few-time top (to layer 0, `ftsOfferU`) and trees 0 to 2. `U` returns the accepted pair with the answer of its message call, so a
program need not ask that call again. With `searchM` and `askU fullU` they are the originals (`signIdealS_self`).

`ftsSignS` and `signLayersS` are the few-time top without offers and the layers above it with the counter search of 2,762; the signer no longer uses them.

Budgets of 2,760: `UnsentBud60Gen.lean` and the files above it.
-/

set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Wire

/-- **One attempt**: the sibling leaf of layer 0, the few-time top with its offers (code 0), then trees 0 to 2 (code `l + 1`) and layer 3. `S` is not used here; it
searches the top tree (`signWithFuelS`). -/
def signAttemptS (_S : SearchFn) (U : WordFn) (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : GoodDigest) : OracleComp HashSpec (Nat ⊕ Sig) := do
  let s0 ← sibM seed t3 gd.pos 0
  match ← ftsOfferU U seed gd s0.nd with
  | none => pure (.inl 0)
  | some (f, d0) => do
    match ← signRestS U seed t3 gd.pos 3 0 0 s0 d0 with
    | .inl c => pure (.inl c)
    | .inr os => pure (.inr (encodeSig (mkSig r gd.pos f fun l => os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩))))

def signLoopS (S : SearchFn) (U : WordFn) (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : MRVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → OracleComp HashSpec (Option Sig)
  | 0, _, _, _, _ => pure none
  | fuel + 1, trial, rej, bad3, bad2 => do
      let ans ← hQuery (wireHMsg (widen (rAtM r0 trial)) msg)
      match decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => signLoopS S U seed msg t3 r0 fuel (trial + 1) rej bad3 bad2
      | some gd =>
          let lf3 := gd.pos.lf3.val
          let lf2 := gd.pos.lf2.val
          if bad3.contains lf3 || bad2.contains (lf3, lf2) then signLoopS S U seed msg t3 r0 fuel (trial + 1) rej bad3 bad2
          else match ← signAttemptS S U seed t3 (rAtM r0 trial) gd with
            | .inr sig => pure (some sig)
            | .inl l =>
                let b3 := if l = 3 then lf3 :: bad3 else bad3
                let b2 := if l = 2 then (lf3, lf2) :: bad2 else bad2
                if 3 < l then pure none
                else if rej + 1 > REJ_CAP then pure none
                else signLoopS S U seed msg t3 r0 fuel (trial + 1) (rej + 1) b3 b2

theorem erase_sparse (S : SearchFn) (seed : BitVec 128) :
    Prod.fst <$> Sparse.treeM S seed = htTreeS S seed 3 0 none [] := by
  rw [map_eq_bind_pure_comp, Sparse.treeM, htTreeS, bind_assoc, Sparse.erase_leaves seed]
  simp only [bind_assoc, pure_bind, Function.comp_def]

def signWithFuelS (S : SearchFn) (U : WordFn) (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let tc ← Sparse.treeM S (skSeedOf sk)
  let t := tc.1
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signLoopS S U (skSeedOf sk) msg ⟨t.nds, p, tc.2⟩ (rOfAnsM a) fuel 0 0 [] []

def signIdealS (S : SearchFn) (U : WordFn) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := signWithFuelS S U M_FTS sk msg

theorem keygenIdealS_searchM (sk : SecretKey) : keygenIdealS searchM sk = keygenIdeal sk := by
  unfold keygenIdealS keygenIdeal htTreeS htTreeM; rfl

theorem signTreeS_self (seed : BitVec 128) (p : HTPos) (l ctr : Nat) (pre up : Pre) (ds : List Nat) :
    signTreeS (askU fullU) seed p l ctr pre up ds = signTreeM seed p l ctr pre up ds := by
  simp only [signTreeS, htTreeU, signTreeM, askU, bind_assoc, pure_bind]
  refine bind_congr fun lv => bind_congr fun t => ?_
  rcases t with _ | q
  · simp only [pure_bind]
  · simp only [bind_assoc, pure_bind, upCtx, if_true]

theorem ftsOfferU_self (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : ftsOfferU (askU fullU) seed gd sib = ftsOfferM seed gd sib := by
  simp only [ftsOfferU, ftsOfferM, askU, bind_assoc]
  refine bind_congr fun x => ?_
  obtain ⟨tops, g, eds⟩ := x
  dsimp only
  refine bind_congr fun t => ?_
  rcases t with _ | q
  · simp only [pure_bind, Option.map_none]
  · simp only [bind_assoc, pure_bind, Option.map_some, upCtx, if_true]

theorem signAttemptS_self (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : GoodDigest) :
    signAttemptS searchM (askU fullU) seed t3 r gd = signAttemptM seed t3 r gd := by
  simp only [signAttemptS, signAttemptM, signRestS, signTreeS_self, ftsOfferU_self, bind_assoc, pure_bind]
  refine bind_congr fun s0 => bind_congr fun f => ?_
  rcases f with _ | ⟨f, d0⟩
  · rfl
  simp only [bind_assoc]
  refine bind_congr fun s1 => bind_congr fun x => ?_
  rcases x with c | ⟨o0, d1⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun s2 => bind_congr fun x => ?_
  rcases x with c | ⟨o1, d2⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun s3 => bind_congr fun x => ?_
  rcases x with c | ⟨o2, d3⟩
  · simp only [pure_bind]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun o3 => ?_
  congr 5

theorem signLoopS_self (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : MRVal) : ∀ fuel trial rej b3 b2,
    signLoopS searchM (askU fullU) seed msg t3 r0 fuel trial rej b3 b2 = signLoopM seed msg t3 r0 fuel trial rej b3 b2
  | 0, _, _, _, _ => rfl
  | fuel + 1, trial, rej, b3, b2 => by
    rw [signLoopS, signLoopM]
    simp only [signLoopS_self seed msg t3 r0 fuel, signAttemptS_self]
    rfl
theorem signIdealS_self (sk : SecretKey) (msg : Message) : signIdealS searchM (askU fullU) sk msg = signIdeal sk msg := by
  rw [signIdealS, signIdeal, signWithFuelS, signWithFuel]
  simp only [signLoopS_self]
  rfl

end ShrincsGolfCandidate.S2769.Bud
