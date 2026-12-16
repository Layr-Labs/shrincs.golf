-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.BudSearch
import ShrincsGolfCandidate.Match.SparseProof

/-!
# Keygen and signing with any tree search (`BudGen.lean`)

Copies of `keygenIdeal` and `signIdeal` (`SkelScheme.lean`) with two searches as arguments: `S` for the top tree, `U` for the searches that offer their top pairs to
the message hash of the leaf above: the few-time top (to layer 0, `ftsOfferU`) and trees 0 to 2. `U` returns the accepted pair with the answer of its message call, so a
program need not ask that call again. With `searchM` and `askU fullU` they are the originals (`signIdealS_self`).

-/

set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Wire

/-- Cached attempts use joint offers below the fixed top tree. -/
def signAttemptS (_S : SearchFn) (U : WordFn) (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : GoodDigest) (c : PrefixCache) :
    OracleComp HashSpec (PrefixCache ⊕ Sig) := do
  let p := gd.pos
  if c.failed p then return .inl c
  let some (w2, a2, c2) ← signTreeS U seed p 2 (sibling p 3 t3.pair) c
    | return .inl (c.mark p 3)
  let some (w1, a1, c1) ← signTreeS U seed p 1 (sibling p 2 w2.pair) c2
    | return .inl (c2.mark p 2)
  let some (w0, a0, c0) ← signTreeS U seed p 0 (sibling p 1 w1.pair) c1
    | return .inl (c1.mark p 1)
  let some (f, d0) ← ftsOfferU U seed gd (sibling p 0 w0.pair)
    | return .inl (c0.mark p 0)
  let o3 ← signTopM seed t3 p w2.word
  let os := [openLayer p 0 w0 a0 d0, openLayer p 1 w1 a1 w0.word, openLayer p 2 w2 a2 w1.word, o3]
  return .inr (encodeSig (mkSig r p f fun l => os.getD l o3))

def signLoopS (S : SearchFn) (U : WordFn) (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : SaltSeed) :
    Nat → Nat → Nat → PrefixCache → OracleComp HashSpec (Option Sig)
  | 0, _, _, _ => pure none
  | fuel + 1, trial, rej, c => do
      let ans ← hQuery (wireHMsg (widen (saltAt r0 trial)) msg)
      match decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => signLoopS S U seed msg t3 r0 fuel (trial + 1) rej c
      | some gd =>
          if c.banned gd.pos then signLoopS S U seed msg t3 r0 fuel (trial + 1) rej c
          else match ← signAttemptS S U seed t3 (saltAt r0 trial) gd c with
            | .inr sig => pure (some sig)
            | .inl c' =>
                if rej + 1 > REJ_CAP then pure none
                else signLoopS S U seed msg t3 r0 fuel (trial + 1) (rej + 1) c'

theorem erase_sparse (S : SearchFn) (seed : BitVec 128) :
    Prod.fst <$> Sparse.treeM S seed = htTreeS S seed 3 0 := by
  rw [map_eq_bind_pure_comp, Sparse.treeM, htTreeS, bind_assoc, Sparse.erase_leaves seed]
  simp only [bind_assoc, pure_bind, Function.comp_def]

def signWithFuelS (S : SearchFn) (U : WordFn) (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let tc ← Sparse.treeM S (skSeedOf sk)
  let t := tc.1
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signLoopS S U (skSeedOf sk) msg ⟨p, tc.2⟩ (saltSeed a) fuel 0 0 {}

def signIdealS (S : SearchFn) (U : WordFn) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := signWithFuelS S U M_FTS sk msg

theorem keygenIdealS_searchM (sk : SecretKey) : keygenIdealS searchM sk = keygenIdeal sk := by
  unfold keygenIdealS keygenIdeal htTreeS htTreeM; rfl

theorem signTreeS_self (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node) (c : PrefixCache) :
    signTreeS (askU fullU) seed p l up c = signTreeM seed p l up c := by
  unfold signTreeS signTreeM
  dsimp only
  cases c.wins.lookup (l, htTree l p.nat)
  case some => rfl
  simp only [htTreeU, askU, bind_assoc, pure_bind]
  refine bind_congr fun lv => bind_congr fun t => ?_
  cases t <;> simp only [bind_assoc, pure_bind]

theorem ftsOfferU_self (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : ftsOfferU (askU fullU) seed gd sib = ftsOfferM seed gd sib := by
  simp only [ftsOfferU, ftsOfferM, askU, bind_assoc]
  refine bind_congr fun x => ?_
  obtain ⟨tops, g, eds⟩ := x
  dsimp only
  refine bind_congr fun t => ?_
  rcases t with _ | q
  · simp only [pure_bind, Option.map_none]
  · simp only [bind_assoc, pure_bind, Option.map_some, upCtx, if_true]

theorem signAttemptS_self (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : GoodDigest) (c : PrefixCache) :
    signAttemptS searchM (askU fullU) seed t3 r gd c = signAttemptM seed t3 r gd c := by
  simp only [signAttemptS, signAttemptM, signTreeS_self, ftsOfferU_self]
  rfl

theorem signLoopS_self (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : SaltSeed) : ∀ fuel trial rej c,
    signLoopS searchM (askU fullU) seed msg t3 r0 fuel trial rej c = signLoopM seed msg t3 r0 fuel trial rej c
  | 0, _, _, _ => rfl
  | fuel + 1, trial, rej, c => by
    rw [signLoopS, signLoopM]
    simp only [signLoopS_self seed msg t3 r0 fuel, signAttemptS_self]
    rfl
theorem signIdealS_self (sk : SecretKey) (msg : Message) : signIdealS searchM (askU fullU) sk msg = signIdeal sk msg := by
  rw [signIdealS, signIdeal, signWithFuelS, signWithFuel]
  simp only [signLoopS_self]
  rfl

end ShrincsGolfCandidate.S2769.Bud
