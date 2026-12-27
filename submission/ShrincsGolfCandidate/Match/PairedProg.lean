-- Added 2026-12-18 by Kasimir. Compose the paired signer, its encoding,
-- the indexed program and the matching verifier. Controller adapted from
-- BudSearch, BudGen and HtSignStep at public PR 1008, 95b69c39d6fd
-- (PiHiker from matejbester PR 974). Lower-layer and prefix caching logic retained.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.Bind2Dec
set_option debug.skipKernelTC true
-- Adapted 2026-12-18 by Kasimir from BudHard and UnsentBudCost
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open ShrincsGolfCandidate.S54F
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure
  compBlocks_hQuery compBlocks_seqM)
open ShrincsGolfCandidate.S2795.Wire (blocks_wirePrfHt)
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_bind onlyQueries_pure)
open ShrincsGolfCandidate.S2769.BudU (Plain pl_prf pl_seq pl_circ)
proof_archive 4013 "pVbNbuM2EL7nKeZoN6phu3G6za5bNAsUOWx2t/+HRSDQEhURoSmFpOwkbYEec+1T9L3yJJ0hJVmyJcfZJkBCUpy/b2Y+Tq7FilkONuWZ5ktYM3kTLmQW3RgYpHAGF8ykQxhoXP6UrXHFcPV9HGtuDO5WuPuFLSTHdQQKjMWD98zi9o5WWYxfzo4Af6JsmZ97zSkqHJGpS2CwglLwbghzXJ3NYXGPEkLFRWRFpvDsmiuumRQPQl27q7AWNsVLf8ID1xnMvwWdSLc3RUT6RIqHzm7KVhzSW/QGjd4WXN+XRp3JURnsHCbeMhQqyWRM0frbr8HkUlh487oyAqDX8IkuuBiCRmjhAt1uHaQ/kpIAPei4J9LWYV5ofuUMZEt+zY7yrezoQr0kOZSBn7mKaa2qvHQnAzVTLvTIZjmiqygVT4//IEpPj4/wg1CG25Fm6pqDCsprUWeqdhNTYkUmdqINKt2mWIZOf0hyV92p7FXViaY/bFT0rnWnFQiYEYtjZ7rDI/Lj6ijmCUjOkhK2gawR7YVqoLM1yOHIiAeMtNo57I6qnG5UhpyK9Onxb5DwBk6CpjWJ+UjtO/z/Babe/o6LL2EyxD+V1qiwpk5IzCMRczi+4VpxWduKMmNDVIN6WwUkwWrOQSZ180YZLt8JbBG/N9REZ3CeZbK7hLzWS9ioQhUkRZXUCqTykZJZSnWkbVPqHTXTzBeVCrXlJkaedDWJ4TymCIT9jUcwmb7axL2nM0ibuQQn7G9TPBGTshmKEcscMiXv4ZMX2E8Jht92dcIuaTiH1kLzC/sWTQbg4wrp6KNOLmyrWKNMmc1JxHTs6zcAsywkVleI/wKgdaZ2UNytkRV/KYIDhizgCuVD7uigF9fKQAta8OJNhI+x6t+7qu+soQbwtcbDsK+LJGh2RQ9DvBzkNrZEHS7AFmmIxLX1mOhdwWwyxSgnk/EEg57MToBLw+GS2Sidfn36zci3lVNlxOJtW1ULnOMKvTqnJBuqYmna/PIMyPOylRs0b5HSJaSybN82d9GHK3+N6xWTYcQMJ0X0cnpGqj1CZsCnnPxxNsbow+x0OkObWxGP0eF/fcR06QRvnBfxr6PyBD+6DJVbfMWns5kTKaXnqPerV6en5eO+jxjlQSX/R4n7X3iRlg7LoXNiYPUznfB8FzR6oEYflQ/abRlWv/iaYPkZMl2lmNIwbEeG6BzUyXtegEPIcUil1/sqlG+C1YWLzmWs/Rr0d2XVTqh9uU34ORYaOXIQxcMHJAsiV4EofpRMqG6Od6Bnm7uOSGCAtpBAYJAUCtHH4QYPcp0MXSqgPm0KEovQ551hDkVpNjl0tm49UtTEfmYOuiLqHK7dSDUOIAy8kxb9EcwPzep4ggSGvHZHX1xCtoZcP5ZqngjFd4H5LuwOvkbNRaprh1pwlUNYJ2j0YXsg9w1fz+T8DlvGVYHQEQxGQkmqj2EX4DhVHDQuN1DuAXhnYPbwdgDbiwk5Q5C4cXsPGG0Qw+bvczXXCF26oe+zJr0OAPaMe/2to52vn+G4o+X/N370xdA7g/SH4dmmRRet7B1GGy4fjUQeAMp/"
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
namespace ShrincsGolfCandidate.S2769.Bud
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Wire
set_option maxRecDepth 8000
def pairedTreeU (U : WordFn) (seed : BitVec 128) (l tree lf tr parent cr : Nat) :
    OracleComp HashSpec TreeU := do
  let lv ← PairedVerify.NewRow.htLeavesM seed l tree (some lf)
  let ctx := upCtx (htCtx l tree lv.1) (htHeight l) (l + 1) tr parent
  let t ← U ctx (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
  pure ⟨lv.2, t⟩
def pairedTreeS (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node) (c : PrefixCache) :
    OracleComp HashSpec (Option (Selected × Active × PrefixCache)) := do
  let tree := htTree l p.nat
  let lf := p.leafAt l
  match c.wins.lookup (l, tree) with
  | some win =>
    let co ← PairedVerify.NewRow.coefsM seed l tree
    let lv ← PairedVerify.NewRow.htLeafM l tree lf co true
    pure (some (win, lv.2, c))
  | none =>
    let cr := (auth0Strip (l + 1) up).2
    let t ← pairedTreeU U seed l tree lf (htTree (l + 1) p.nat) (p.leafAt (l + 1)) cr
    match t.top with
    | none => pure none
    | some (q, a) =>
      let win : Selected := ⟨q, (decodeHWotsTarget (l + 1) cr a).getD []⟩
      pure (some (win, t.active, { c with wins := ((l,tree), win) :: c.wins }))
theorem payload_checked (t : Nat) (a : BitVec 256) :
    PairedVerify.payload t a = (HT0.checked t a).getD [] := by
  rw [PairedVerify.payload,HT0.offer_words]
  cases HT0.checked t a <;> rfl
def pairedOffer (U : WordFn) (seed : BitVec 128) (gd : PairedVerify.Item) (sib : Node) : OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← PairedVerify.signRounds seed gd ROUNDS []
  let cr := (auth0Strip 0 sib).2
  let k := gd.pos.uLog + 3
  let ctx := ftsCtx gd.pos.nat tops (PairedVerify.digits PairedVerify.books gd 0)
  let t ← U (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (PairedVerify.choose0 cr) (ftsShape gd.pos.uLog) k
  pure (t.map fun x => (openFts (PairedVerify.old gd) x.1 g eds, (HT0.checked cr x.2).getD []))
def pairedAttempt (_S : SearchFn) (U : WordFn) (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : PairedVerify.Item) (c : PrefixCache) :
    OracleComp HashSpec (PrefixCache ⊕ Sig) := do
  let p := gd.pos
  if c.failed p then return .inl c
  let some (w2, a2, c2) ← pairedTreeS U seed p 2 (sibling p 3 t3.pair) c
    | return .inl (c.mark p 3)
  let some (w1, a1, c1) ← pairedTreeS U seed p 1 (sibling p 2 w2.pair) c2
    | return .inl (c2.mark p 2)
  let some (w0, a0, c0) ← pairedTreeS U seed p 0 (sibling p 1 w1.pair) c1
    | return .inl (c1.mark p 1)
  let some (f, d0) ← pairedOffer U seed gd (sibling p 0 w0.pair)
    | return .inl (c0.mark p 0)
  let o3 ← signTopM seed t3 p w2.word
  let os := [PairedVerify.NewRow.openLayer p 0 w0 a0 d0, PairedVerify.NewRow.openLayer p 1 w1 a1 w0.word, PairedVerify.NewRow.openLayer p 2 w2 a2 w1.word, o3]
  return .inr (encodeSig (mkSig r p f fun l => os.getD l o3))
def pairedLoop (S : SearchFn) (U : WordFn) (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : SaltSeed) :
    Nat → Nat → Nat → PrefixCache → OracleComp HashSpec (Option Sig)
  | 0, _, _, _ => pure none
  | fuel + 1, trial, rej, c => do
      let ans ← hQuery (wireHMsg (widen (saltAt r0 trial)) msg)
      match PairedVerify.target (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => pairedLoop S U seed msg t3 r0 fuel (trial + 1) rej c
      | some gd =>
          if c.banned gd.pos then pairedLoop S U seed msg t3 r0 fuel (trial + 1) rej c
          else match ← pairedAttempt S U seed t3 (saltAt r0 trial) gd c with
            | .inr sig => pure (some sig)
            | .inl c' =>
                if rej + 1 > REJ_CAP then pure none
                else pairedLoop S U seed msg t3 r0 fuel (trial + 1) (rej + 1) c'
def pairedFuel (S : SearchFn) (U : WordFn) (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let tc ← Sparse.treeM S (skSeedOf sk)
  let t := tc.1
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      pairedLoop S U (skSeedOf sk) msg ⟨p, tc.2⟩ (saltSeed a) fuel 0 0 {}
def pairedIdeal (S : SearchFn) (U : WordFn) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := pairedFuel S U M_FTS sk msg
theorem pairedOffer_self (seed : BitVec 128) (gd : PairedVerify.Item) (sib : Node) : pairedOffer (askU fullU) seed gd sib = PairedVerify.tryFts seed gd sib := by
  simp only [pairedOffer, PairedVerify.tryFts, askU, bind_assoc]
  refine bind_congr fun x => ?_
  obtain ⟨tops, g, eds⟩ := x
  dsimp only
  refine bind_congr fun t => ?_
  rcases t with _ | q
  · simp only [pure_bind, Option.map_none]
  · simp only [bind_assoc, pure_bind, Option.map_some, upCtx, if_true, payload_checked]
def askFts (gd : PairedVerify.Item) (y : Option (FtsOut × List Nat)) :
    OracleComp HashSpec (Option (FtsOut × List Nat)) :=
  match y with
  | none => pure none
  | some (f,_) => do
    let _ ← hQuery (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 f.top.1 f.top.2)
    pure y
theorem fts_again (U : WordFn) (seed : BitVec 128) (gd : PairedVerify.Item) (sib : Node) :
    pairedOffer (againU U) seed gd sib = pairedOffer U seed gd sib >>= askFts gd := by
  simp only [pairedOffer,againU,bind_assoc]
  refine bind_congr fun ⟨tops,g,eds⟩ => bind_congr fun r => ?_
  rcases r with _ | ⟨q,a⟩
  · simp only [pure_bind]; rfl
  · simp only [pure_bind,bind_assoc,upCtx,if_true]; rfl
end ShrincsGolfCandidate.S2769.Bud
-- Adapted 2026-12-18 by Kasimir from SkelScheme, SparseCorrect and SparseEquiv
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range)
open ShrincsGolfCandidate.S2769.Scheme (Active Selected LayerOut authPath nodesOf)
variable (h : Hash)
proof_archive 5237 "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"
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
-- Adapted 2026-12-18 by Kasimir from Bind and SkelCorrOut
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff climbM pkChainM
  LayerOut sibling htCtx htShape authPath nodesOf leafAtIdx leafRoute openPair route)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafIdx_top leafAt_lt topM)
open Corr
proof_archive 1670 "pVTNbtNAEL73KeZoqyUkFXAoTaVSCRWaNEWp4Ig29jheZe1ddtdpLfXMA3Dh2CtI3LmXN+mTMLNO0yZKmgou9u7Oz/fNb4oZWHS+D5GBPTg+P9MuhsiN6XImrMN0KMf0YCbDqgBR+fxcG1AkPRWe3lNHx550fnYXbRbpFGP6D6xIFB7pwsCxcPnQYALRwHipS4gi1oI/32fadDirRkomJ1jHZNzdAsi0Snsosj4BRrk/t4h0Mq0yQJmWItmhBxUIt0rySkdiFGVVCQl0D4Cek1zIsicnCFEHtiH3R/wwyDJytQ0JYR0cdIEtlCATgs0/VGhriC6kxePTldiM/C69ZNlDGs9hl7nkQil9sSSMoQ2RtinadeYxMxDtuNUhEvBU5d37AETpmggSJYtRv8nDBCRnYn0wklTa8Z0yJ02OCMJQ8ghc1EOl+cbZiibwDFaHR4JOHHNqpsotc23iWWO4TYYbMlqgnSjkRhlkHGUTstem39Bc6s4tn6O2WMAUrczqnqjR9j/jl3/s8SJoLrbr3oLvlSyA7bpN6Ast9Ul7t7mjZQY5wSjYhxdAAZWhmb2F2+sfagfy2+ufgMoh146QWp3wfdgNXMtC+CSHFBNifQcsqBl8HogBXAHNDbKqqSyGy1zidIE84js0JqxBlG5+wVuaysEJ+aFJC7zmhg2fBpLT0H6vZcmRMnNhrcSUQ0se4j/GYM6BtgqJmz21MtVEhWaBtgaMajKuSl4dCyWiV2GMqiHR5dge2nHT8Bml+I30H2kz7b58Bbdfv/3P1grDt7RAnlLtWbwbar6h5OyFQsJLD4J3gHDo1lX+Puc2U1vzPE/vIrCN9TToMzo1QULwQZg6SbnRparD1RklfTjd/J65C8fGxaN9sP+6IfAX"
variable (h : Hash)
proof_archive 1838 "lVVNTxRBEL3zK+pisiObgV0vBlwTBRUjXwkED4Rsmpma7Qm908N0Lyx/wOjVi1cPJnrw7h3/Cb/EVz27wy5fhpDsVHd1Vb33qrpxvholflQxbamUqeWYU1qh17k/4IQ63ecRtUpsbOzvWgfbwN5WHtbQDcS2iPr7LXyxabG1qS642hnJmdTJOnd+EnOK5cG+nD/Yj2DvVrakc80VLxAlvsKWjeX7grTfUuM1mAauamQYvrfWpDsfyFDqsJkC4Ir8ovTGR+sdHC1NrfO8mln7/YoZVhkXAUIZG1bZK08mmtQCkbgTfrtRRD1ydsgCvU0tNfJ6ec9XeSm5XH5s8mJAsjiNIhwX1FrlhauB12aPbMkFZNQU1LwDBXSZBYI0pcqF/S4+76yVWASt+fGdHAowdpv35wcNbO1pVbLQhL3B+UAHzqehmNcBcTB6Nc9dsc28QKdR3MH5whYJh4DaejiiiwhvZWgMXX35Ts/o6tNXxMpejwL2nQw4Us4oQ0dB4c6xM+QDqYyK6dCt9JB7yNWJYRk4pJGG7yWahxzLdMTSfDE2gYhmM7QE45sCyjeyTZyQa8FrthUPSQ71lTv5H6LpJdBiYi3zuh20vsYKqISEnjCmPZp2M2S41UHZjZoAJwFOK2PsOZwmazy5eATk+3R87bmlSBILB4fjhSzMmdjo5eyiHvZJA25qgrirzz9D8jpXyy12wC5f6ka0jLhwybYbPmHfwQN4xxdyOV0+LMkWRhZanTFpmaB6UGrwrVmGUd2gKS2BJjJPshE+/UQ5lu6tQMt15jKM14+g/upLCvUOm/ztqUrtqZBt0kcNFnk5Zsuj3DIY/7q52REZ5ut16elcB2ZA1rnTWYRPcL431YVGheg98a6SK03uA3q8YnnKj2HasGp46qNVwtM1UA1LmcXL3/NC0yJI3cm2dtzDeK47tEQyPY/uzsOYE1u48N/IVlhd/qFmhOgw3J6jUKs6p8M865cW1RJk4Hb9pmy2acB+vT9UZb9SxYCpjz+doUKVmTpjNip47EnRcUh1s0CbkLjgAZRryyWOVZr23egY5PDsmaOFfw=="
attribute [local irreducible] evalWithAnswerFn merkleNodeOf wireHN in
set_option maxHeartbeats 600000 in
proof_archive 3236 "jVbRbuNEFH3vV9y3tWlq2lBW0DZFFLTbFWm3bNHuw6pYbjzOTGqPXXvSpFsqISGtCk+IFx5XQkjAd/An+RLOnXESu+lqSZXGvnfmzL3n3jkzRoq8FBkVkZFhMonpphIiph06UOalGNBW97NbuknJlEJQmsBxHJlb8mSKx5T2aNvHC9vh3CNpjin16eYShpff0b+/4//tGuHjyQK2k0iVT/M8JgmD+cpMqYb2dB6Lqg+7Xd9ZfcY2pzIqBKPi+VCooTT8cunTjgVOhaET2ulRNDbyBGlgMmK5tM6TYCtIhR7C2qP0Kq2cc526NLv7C+4ugs6Ocz3ACtbkze5+pCke73hyh57pI1FepIKmPvstKg+p1Lkjg2Zvf6NjRL946DiQEc1+/nO5aMdOG4zLDkVDm3IaXR/lsYvIG61vIV24yeOgh8J87Yy06SN2U47tAnZ9y+eolRGvXVycjrPnyftB5gMu4buKUvx2+ddvAXNiI4vRo1WQ5Ujm3TDveRkLLJiKKHkWT204qFWSp7GI2/XkQEG534huE6A14OzuJ9JxhwRCeqWM/FJXE1E+0dwrg1Rl50dAHWu6IEW9fZqoUhwez5EVzJv+fADcnIZ3QRtUyShN84mjaYOYZW/BG55b/nX426nQx9T1l6xnthm4yuDRQ2TtMFanthcAh2SCLXy7Pj6gWMeLtuLPA2QyDH3fCNpG6fNMz2bZyEbHFpP3EteZy3N+DfD83ERK0+zd31J1SF7M3v3DvnqZ0OQFALCnQ5IJhsvoSpA8sNOVqULecivuPvqfZaMvtAvr/g6zi7vBeDxQOu4GPCJM6xm7lGdiGC0QD4G43OPAu1ebexTwv0WGNcYOCN5rgrgglDaiRF+Fg6gSDLG3u0+xGKhY2LntOKI5N2FUXay2MOTOuyc2ftDF7LHmrm8IESBe5GMjCDIB1Nkvf2BUOaHXCw+K0T+z7oPaNX9vDpeHzlbgfSi0KKNUvRENunuU8YCP2v4WfWDzgSGtRuthG9VDHBEKnh0Y91wHZpZxS/2Sdo6vyCdhNR4MHkHk3v7KqhjE6ipMTaiShH+ycUoem80kD3l0kVcU+mcWQUyjAZJTrT410F7TxfcTfLfrfuUK2FNKohXtXg/tH/Z7mUDHcMagazlsJk4kSov7WDyJd42seNYXIZDXnJjZqnt5ITSfUtg8Xmlr52Xr2MbK9xua1QqVRUtjCd2dh7ndECKV8C/INxJt72KGOSKRVqKWqY1qw+pSTSm6tcwhwtLp8BTVGCLgcWa9roVHEEAjreEHeiMw3opeVlCu02t6zWRHcRyyq4MgQj5BznaZp3oSFwwwvf1afLiQnF+YRUVYRnooLLdyVPfjsDEOeFoMOWC3dfwOmg2dVqE7RoFFhvKy3CL1Ec2HndUQdcU5iyWEzZUztdwJzodzbozw/fl+iPhodoeCTY7bCZlhN0VBd/UICc/VQydLKL8di/K642hlNFY6ThrNiQpxccL6bxmFpUNvrX2YCXQOtsqSiGxJhMVgzXBUuC5CE9keWjP1rUzouLL97q3cyviYWiiSdlcRv75pte5mOKPdOLeJHz94YfMkQ+jGZchh3cQV7H1Vmfm9zxpe5aZ6/g3WiCuey6YnUL6F6WZ67240vwOy3V6D7NJ9QsWmeKn33cp9AYvhVHO7bsDnu7vyPXRDYOXtQ8yOqEkLAKZ8Ir7vNqIXQuYEL3k0J2Z78/PH7JRJYLAZ+NCyRa41HrztUlWkyjSOknl78oiwnZBsrgmymUfwJqcdOv10+0nwIp8ErMVHnQcz/EADrzqKcSka0FBCVUmHXUJ+cfXENUOmdbN6pwMpMhFwEVk1SlFV83j9gB/sfdEJMCVlnlmNz/I4FJdhzhIPRhz8/wDkRGtA8PEeuOQRqwXL1X8="
attribute [local irreducible] decodeHWots auth0Join wireHWots restM in
proof_archive 731 "hVBBTtwwFN1zird0pFE0RV0hWLBBqKUUxEgsqiryxD+xp46d2g7TFHGBXqBLpK7KOXqTOUm/o6lKB1AjJf7/5f/3nl/S5AN1sHKkUIXB4bbHAU4XFz7e4Ta23FzIEEldmZaB/tPV0EEOSS98D4s6BdQ8cy4T/+2m+XOvCL++TyeDKjJ2ZmLaDsn5duYOQuddYRpoPi0O8RpJk0Nsy8y8uf9pZ9Cb+weQjYR5gaMsWeyBH6EVbymqmev02qfIDEJDrE141KdFIOKqL51MBURfWpLNcYItJvfsuXw1ffeLTB99RxAqzlBzL3RgjRNv1fu3TKJihlYM5Qjmb7xxWSTblSEYUhPrHxbJfg8mq3Qj7bVJ+tjFNYUTx/cVNxRMM57l4N+h5ytjN1w2lR09txwophe2OO9J+AjLkcXjsOTodc1lWOPDY9WKPs+esFdL49QzsL4cKIwfmaYlR0Fa85V2wq/Y7BdIVlPYfPvxV1xxqaLpenhnx60T01SOWgjnU8VvuQ8dih3+/6Q8TmKrf8VWmb+xe78B"
attribute [local irreducible] wireHN wireHWots merkleNodeOf decodeHWots in
proof_archive 2003 "jVXLbttGFN37K+6mAAkrhEi5RfNQCrdFUTRW7ESCuygcgiKHmrHIIT0zsi0I2WZddJNltu139E/8JT1zSUt+BagNg+Sdcx/n3nPHTorGiJqqbC1MWl4VtLFCFPSCflTuVOQUJ99/pE0Lw6+zk8bivcL728x9pED614pe0UFIm9ou/EFTCPr3Mz+BbWA68qGPV3DYFNZ/K+u6AJsLfJ7OPP505uPV+J5kiCCJq2gR3cdtCJ4X4R7hZ8N5TjJjRTFVC1/ccrqqKVs5OWvaXXE+11RohyhwuQ+qqOmiAbaqmcWYRnTz6a8e+A2dvEnfw8ifxyVdRHF0mVV4Jv4Zwkfg+bty8lDbK2F+0ag6uBRGlWumPHk6MfiENObkRLapBQWq7PM7KTQFwXBAw3DwZPx2+ZPMlJ5QoNFh6wsLw5BEZcUdk/dHhWOar5FIZpfoqO/9mIJC5ECltsVsMT9ZR7CEUbzFtR7WZk6yGqQHBZXIykOXVo4nIsEefm2mzNbrvFEaLfE0h7/5d3jZRZRnxigMEh4Bn02dUS0fqnml9IIDgkKUoAFdN+6fbFkQmSv6Q9oIch10+Z08e0niOstdlzg97zMrfYSK06ZMLSJVgkwJ60K4n1MAgvmaQFoVAjxazDOJYkrDcEvGgYl0MyMEgrWRzhw0ntAH+u7gTjkddghsG1XlkNXxir6NE24gm5Q9cnewcY+Ne+zz51ts/BCb9NjkcdzkIXbUY0c99mCHHe2wRpRKo79Yj6hQl2kFFYiqpBTcI2cybf2Af0gZvNJlUxXdzvsGvCTMZpFtW+SHjfnqRvMFUL9tdO67xe25nRROeVLaH25HxS3f6U3oTpn+2UuOdx8Duz8DSAiMWImsp9v0IevYPalSzbpHCWYFFQTXPlG50pTT+LWvP/fLdKSWOItpH1F4u45Lv5D7lGOJOrRkh57Zzac/fUj2tTtatrMwGuyaufNfN1/+1sWAdIy/5ObLP7yE/3e9QhZnwjuBvX7qPkEjfInnWEHKVwZNBQsccLk7jQifFyUi0Ba7W6p+mQhCF2ztKAkfjcNDYvBBzO6+lKNeMX5GSCbPw8iu65p3yEfMK1XP07zRCwN9BTa5bfySG6/mh/21HOAfz7RqOub7FCzpGVmZVVVz5RVwd+DPKPZXXdr/7mjvqMIkrt09bty5Aaky1WLBq89CDs9CpqvjvuLuH6DxXHmUzvR341Y9fMcNsEbWTR5fzulc+TmznL96+sgs362EWX892oMdGlB/OXpBne3dzgkjmPRy0snefw=="
proof_archive 361 "dU87TsQwFOz3FK/cSCgCRIFW0EBDwa+I0kbGeWws2bHXdhBLlANwAsqlhBPQw01yEsZeWlx4Pm88tmPH1rMhI1puBufY0xiYW1rRhYo1Szo6Pp1odDCuqnsbwDX4rYgTLbtENZ3RSQHxksX8+k6HxYKwRhPWKWtbpp+3jDhuYV2LLfu7AR1jG5JWIe47xw1kXaV8XU25ZmlgXVrvyxu8kjrKD3S4K/VbQsOmQOT/Ka3O6WGLMtVH9k9CN1IEDqRhfX8RPwsZ8wf8oy5K1spgILRu1lbo8Defdx+mlNEfmNIPmgEtS+yyE6oPIE4onyF2gN72MoWidfPuc/EL"
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
-- Adapted 2026-12-18 by Kasimir from SkelCodec, SignFacts, SkelScheme and SkelCorrOut
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff LayerOut FtsOut sibling
  htCtx htShape authPath nodesOf sentNodes)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafAt_lt)
open ShrincsGolfCandidate.S2769.Bind2 (lvls_len laySlot_four)
open Corr
proof_archive 4515 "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"
section
variable {h : Hash} {seed : BitVec 128} {gd : Item} (r : MRVal) {f : FtsOut} {q : VT × VT} (hf : FMade h seed gd f q) {o : Nat → LayerOut} {w : Nat → VT × VT} (hm : ∀ l < 4, Emitted h seed gd.pos l (o l) (w l))
include hm
proof_archive 1236 "nVNBbtswELz7FXOUUMOInZ6SGkGB9hDA7QcKg6CjlUiHllSRiW0EBXoM+ox+ovc+JS/pkpIsWXUSIBBgkLuzu8OZtVNUVLRBKZ0ShnI8GFzgq3Q/ECl/NPiA9zEfogImnnjchHGZU5jD3BvLiChLJmVhOS7Tj45heIcZLuZY7UdAtcW3SG0Yp5oGy0vQTt44RGFsuk2gOImobiCMg6jh6BfqKp5MR67PWL9A+OnxJ3b8+9ijPsZ1/oWqW0Ocagnq3FUF39XuNFtIV+feSnrG37QecMRekUxefMJ1vuDmXuGe+hm5TzjDWXx4QM1LB7AoUmF1nvELq9Rbw2g/I1rtkdCNTihuXsBB5un5ivjAa2VuX1kDRiCQ6bZA7hdcUi8BI1taSt4TyF8P2xUGcuouTwuT+GlNdaO8XygPXPLdlkY7oVOLreY56pxjf//A3q0s+3F+GQoW2rqGiUiqolxI68YYRscg3rliQ5msm5wq7YP6cgS9n9HjYd2F/XHN4YEcx6KFZmu2b46hpdGa/zbTmHP/C9ja0upXZ2bPtu719k/jtl267X7kAq844enX7xDvlG/DPQuOTAh3dHKGbaPvXrPPhvUT/PnNC6rGjTFNcujXoHbZzuI1braDZmyQ1Zvy9LSrYNVy9A8="
include hf
theorem sent_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (sentNodes f o).getD (laySlot gd.pos l + j) 0 = (o l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk o) (laySlot gd.pos) (layLen gd.pos) (fpath_spec h hf).1 (fun _ _ => rfl) (fun l hl => blk_len hm hl) hl hj, blk_getD hm hl hj]
omit hm in
theorem sent_fts {j : Nat} (hj : j < gd.pos.uLog) : (sentNodes f o).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [(fpath_spec h hf).1]; exact hj)
omit hf in
theorem top_last : (o 3).path.getLastD 0 = (o 3).path.getD (lvls 3 (gd.pos.leafAt 3) + 1) 0 := by
  have e := path_len hm (l := 3) (by decide)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, e, List.getD_eq_getElem?_getD]; rfl
omit hf in
theorem top_in : InMerkle ((o 3).path.getLastD 0) := by
  rw [top_last hm]; exact getD_in (by decide) (path_in hm (by decide)) _
omit hm in
theorem edges_len : f.edges.length = 46 := by
  obtain ⟨a,b,c,_,_,_,he⟩ := (fpath_spec h hf).2.2.2.1
  rw [he, List.length_append, rounds_length h seed gd 15 le_rfl]; rfl
proof_archive 2358 "fVVLjtNAEN1zilraYsh8wgISMhKfBZ8wILJEg9Wx225nbHdkdwijERIrBDtuwIYFnIA9R8lJeNXtT5LxjCIlTnXVq+p6r8pGSV3KnEIl0iLIxCVdZTSiM2E+k6f4MaNHdN+nq7Az82MIszJTynz88fKLWZpQSUk0WOqKYtL+wEJO0wtJ3jHdhfNTNryJY0DepdCnCXka8c6xGiTSPAPsEY0mNL+8Q6TER0lKI2BEm29fXCUH+0C2CNp8/0VnwdPnj1+czRwARTJMI9niFEDZrwGA20GZCXQc1N8oG9cdiChii/2RsSFcPvDRA20xVOa3CTJZ7Ba6czucJkbhzq5eZItXhUWgySnwcodW+zWg0t4l0+FFYNtzRPFARomsyHPhHLuVxt++ImfyrHfAtanYd1EBPogrY3Bnq0YNKkTKVRHrLKK3oqxkBEI7CnFYrul9GgeFTMhDd3UuE+EfUAQbU97ZzjskKwv8jao0X5IusssaqFJ6TX2qoHswT66bG3QGl59EaEjeMbV2q3R+q3IXnZkfFzDDfYqL13JFH7xwVbKbjiSzK/AsklJCBHB9rSOAec4bDIn4sbFBC9R27PvEwZ7jYSmMclKuT+mIlW7KFYBHqJ64XsTXuftGxyadZbp14h4sXJpmaHrytIPDHd58/UEVIFC7bU6NxFQvDsieysLYIwWp5O7knAQkLrYx+rxaEuxVgngdoaqVCVS6fxG2VqaUIt8/4eIwWdCixXS3Q+qGVRuJ5OQtL2ar3HHo30TyiGbse1tTHYzHPA27/k1FxXPlD4wGKh3SCX2g/ElqaAglHtLbV8E7n9nnrtNayZKHITRlvWW4T80MqOx8zGMFh0IXLR09g4Xj8U7o7vg07W1xmRD0xKW8PqaiLFMZjW8qxo5xs3JCXmEY/27jl1vc8hoAqY3zAszUxJCq0D4E7t4Jzm9iJ+tllpogjStap9h0amit//6SnhvOv/n5G+UccE2bn384Q+3SLNA50+mmbbg/bUMeio9Z1Xti5T+h3EUebzW+BZfWygh2F/ag7PmfoBjWyLTfmxzYDeWc1ExZRveAhwB+YN9Xt8G7eBuBxydpEZ0MKiWyTK95aHpCxg0jNey4W7TKPJdpojhsQg8pLnXOLEAfuwXWAI6D8U0b/5oJOKEukpKOdwE5Xs27ldLYjF5CdxWsOUKd0mF7qaFHXiXQmmfFhhrtW6oRUv2eNf1LfI/27jJtMxr6kbUT66Px6U7V7WK7NhtIXO+o/w=="
omit hm in
proof_archive 722 "fVJBbtswELznFXOUgECHHpO6hdGiSIDEKJBDD4FBUOJSZCyRAknZ9Qd67m9671P6ki5Fw3BSoOCFmJ2dHS4nGfKBRvg5CZ0ibkB7OXyzyaxdPFD44mBQ7SlYfXxE6/0uoleoxt2T7RH43kw+QsPXNVbQTfITblZoj1dAIG0dodKTTEbEiToWM7pu3pUDgY8CQQ9MmR0sjMXqA2N1AV5gXtDNAUaecBb9/Quz035Q+CpDJMU+GufdLcIBz8pqkf1U7RGKOquo3t7mCaXRyD3BOH6lxXtsxKe79f3mKfs1tklBuled3IN/Z3VGWvdgd7SU81Ce6ahfOv1IvayvcemjYNtLtWV7C6CiHSd4NxzPchuZGqmUiHMrOuk6GsRAOhWBMx3PDzYycZrIKSFj9F1h0HfZJSzFntJnURi86nKyozyFVE+Rhfl/Na+odBl72nBm/PnxE3Hw6dGrJRqCf+MaC0qupKXyeXe+Zg0ubiFZQp4f8j/qhdVo2zVzDpyqnELOwKtYFTSmQHJ8W2FhMaTFWX0KytVf"
proof_archive 2036 "jVXNTtwwEL7zFHNMpChil/YCpRW0PVTa0gq4IRQ5yWRt1rFT2wtLxaFH3oJr+wS991F4ko6dZP/5WWkte/J5ZjzfN7bjqA3WoKcuQ1XokuUSIeIG9sGkTp8wB+/g7Gh0nn2PyfZ5gaknZ2IMBsZl2mgLFWgCHEJ+uwPA2TUCP/Vro6eqtJlQwMEiloSHwVuQmJlKwsUloQ1WQiE8PvyupgokHL6nDGqQ6TWTNAo7cnFaOJOA/+789w9ZAmzq+LluMp9/5GjiY9Rxi5I9yv+9QfQGv7jqF9w8PvyhFP79hYIzNaZziQpciPwO3oDjqCDSrSVOlVYFAkqLULWLmGAZOQCwjRQuE5WFG+E4cBes5NjcwIU/T0a2zsXlAeCMFQ6ihjmeVTcl+B0QSWTVkcukI3TAw2Jnw4SJ02E6WHZsub7p8j2kfPNb0DWO2SJAFSLYBgsfouod0PYW4Ku4G2rYVrpLiSMr24L2DKxU6Ys6c9gMqArjKTPlQciFd6t5cH7ax+ooHqP75L3+RKMzckXTyPMxAz5rKYm7arYKKkhyj/e/IJCRhOmMxntPCdERPNiEsvkYfM284Fr2+UJGNI9TwokSW6JE3YBW8hYuRsK6tMY6Y02DqrwEkjufBZQpmEXr8wp0RlFE0ztaxxtjz4fOnc+CdMySPCkSzhKeJ5wmSCrzuW1jYzinFNoq4nIaz6WbwNxQaF+HsFTaZd6khExAm6xiJNdVl+tn8514B/Nx6VRLQuFsw5JvWIoNy2k6DPTurAFhFyJSa4kF8RJvhwxehgxfhuxtgxCglVj+lMRyOQFSmVfXVzQTuvJW5dVrNlx4/jdVlZZl2LfC3/xeCNbudthbL1QQRttwkfSB9uK1vKM527oKDJdGN9utI2Z9rDh+Jko4wnaftHPRhPuLAkSRReVOdIntfZ/6fobISu2OWTHpn4KrcFnCbngP+pZfPstKz8/rF64z8p/hj9d2wPOyfqlll+qyvTEHC0GtyP4p7a6CBq8BDV8D2lRwf022kGOhymHKxZh/q/zb0fGwxha9eo4Lu/Mf"
end
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
-- Adapted 2026-12-18 by Kasimir from SkelCorrect
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff LayerOut FtsOut sibling
  htCtx htShape authPath nodesOf sentNodes pkChainM pkChainM_sum)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg)
open Corr (pad_fwd)
attribute [local irreducible] read authTopJoin decodeSig wireHMsg verifyLayerM verifyM padOK
proof_archive 4295 "7VfNbtw2EL77KeZWqRAWKykBCidKkbQNkiYbu7GbHgJD0K6opWrqx6I2GycIUKBAkWPRS485tn2OvomfpN+QWlmy17GDXHvxijPkx+HMNz9ORUYH+bIUKTmSdulRoqVLjhYQ7NKDvH0hFuQHX0F2EkLy4pD+/RN/sV7yjsetKPDd4HP2/EWi+Gy+xGo/abRIAe3yoqlq2o12iM7e/0pOBtHDVu+tWoYdo1ZYPktaOvvtD3qanIrG7ir0cqB4VqWCT/AvlKkeHsp1ywvI1wNxf4VHD2cJjksyj8QrMjqBXX/BOiLn7P0vpOgu3fJovG1SVxoaY4kyhip7tTI3KddlEFpTSBHBV7zgvVMss0kLB2wkPiQ4PnVH0sBK/bE0tNKglxor2cURFcdwLzUb2zKqdlopqkYU9Eo0eXYaN6uS3m7C+o7e1sdUH3/BAVnNVb54Ik4htK6dCa2TpcBaj8IHQR9cfPdBx/eCWuvgd8aot8WUCp+KgIqQilusGoQJ+5MpJT4lwfh+R7JALycNntTAl5J51ojEMNJZ5414NINN+EpFyTtgMJwdka4KwTT0aOG6NnqSr01WrTys6u+rvGTcbvkcbllsTjE7JChJdZLuPdl4ULNX22bFnJK3oRWvEvVT3sr7pV6L5mEJNjjWtTOaV9WxZvrAGg7GtDNBTT960HB6NrjRqY9/LOtkcXywKhAdF06dMlr/wML3KJnixY7yPxsa8fEH0AGg/Y3zVPDZ8Ih9MIAPAR8Yy8PPhganwgE08hNUBvauMf5qbMvkGXabhLLRcjgNoshA70Y0PwWIXs1ROWSAz1WZVSqlEQDES1GKJlH5G0E9LZHrK9GcepaxEaX5UujWG5Ewop/x43Vki/jXM1ZbDkX0gB8zfDBv0oTS9SX2JTpOVq9jJYoioeieOdms6eXFN8fzvEQyXBLLH6yFMjwyZ1OdFzVVpTrtoeStq1W1Rw+qSk3Kqo05OTzKs7gUSyvNEqUFlp1qu00GjEjevmKDvVwmr1Bv1RVMUcwRPSQJPMS0GGWLKW9dQG2l7N5DLzsAjyvWpBHpaiHup+k1JhOpqUcKKaiQKyrcsr1eNeLo3F3qyi2b4lyt4EhU81HX5GL06HC/0u6F/ri9Ie4iBbryX3Pld4dlDvzuVgdtk+MigITupE5aOVmK9mmi22/RftyJb31lDDdwRxc7SG3IP2oil2YDyEazgW0HzqivXJgRhrODvjAuOJJ3Nmh4/Oy7dHD/6WG8vynw6c2awyb8fYu46BFe7sMhIJBl1ERl4QSBQ++GY8Z+Cvr+wpNGNy91k8EJAyAMXFhsLfquXFRpMleCScqN/Pri5GzbUh9/I5O8hLZEA9V7GZvmuoMyxjnX072at9hNZx/+zjw68ajyqPCQ0R6tkfuQSSwlvgUYLcBoAUYLMLrJ1NmHfxhH6p1NGhrcDPOD4pSM7pEo8jausrjgqciRhVGwWxqR5aXge5nYon98g0sZRzYefR3jBuxVouXqBuibP3hnUBnGJpmMjrM1xwKS3igkDSzRomx7Iy41FLOtKxNNXrZNxX44T2P4Sctqfbkux5Q1FX9bW2MNhRxZbCtMUaWxOGGPqZavB8Ce+Y4pdrt6kan+dTw2RPyKKZtFqViA0e6dTul3Sn+bMuiUwTZl2CnDoXLHPrKr4wOFhzLzu3HkyAw7fY72iekR9yc1vQGWfx2Wb7H8G2AF12EFFis4x+J2AVd35A+tPuxpxUPsJ5QDO5BfLqeDtsP3sq3h2FY+wEb0we9MlK0xSabdejC8m+K4bdJ3+bw9YgpTV8S71nJ0h8TrZNFuppCY5w9yoInxK0VXznAOo4hJIJsxLSprMb6nS6as1aYVReZqJJXLjAUvwT5l5gp74RyU10JlTH1TneKLHUXb6vl/R7lRR+n+m+Zn7HQBw7MgGTcZzAagGUoQ88T+d2gMPW9KV/egx6mAjZ/egfKPtaC81PAfxuDFQtStSLsGM54qGKax/0KhS4DNtgGd54AxDVTi0ZmfbVHP2bZB3/kP"
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
-- Adapted 2026-12-18 by Kasimir from SkelScheme and SkelCorrect
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff LayerOut FtsOut sibling
  htCtx htShape authPath nodesOf sentNodes pkChainM pkChainM_sum PrefixCache
  Selected Active accU upCtx Top signTopM)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2769.Bind (leafAt_lt)
open Corr (Wins WordAt parent parent_keep same_parent)
attribute [local irreducible] decodeHWotsTarget wireHWots evalWithAnswerFn fullU
proof_archive 5368 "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"
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
-- Adapted 2026-12-18 by Kasimir from SkelScheme and SkelCorrect
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff LayerOut FtsOut sibling
  htCtx htShape authPath nodesOf sentNodes pkChainM pkChainM_sum PrefixCache
  Selected Active accU upCtx Top signTopM)
open Corr (cache3 signTopM_made)
proof_archive 1001 "dVPNatwwGLzvU8zRhsX451ICKbQppaVdEpplL6UHV5ZtEdtSZQU30HMPPZVC6QP1TfIkGa1t1ht2DTKfpNHM6NP3FbJEr6rulXOyNW6DoJeywAVeK7eTAkn6IkTgMq5stWFoGW0+7fKGceWB73mQsWB4Y2Wpvl/lopYhLlbgd21z0cgr3Rq8y/v61pAzWODw+OsvbnLby+JWVTx1iULzZCMdjJ9VRWR0zxVVQkRlrhraM3C17GClu7cdItU1ENOhXrcSwZCukXOINMTjz9/7K26tlBvsr2eQ8qLqa6O6ipMMLotMrmy4pwF+HFEHImpze+eB4bFKQhUOkZxRSZYqKYZ0VklPyqSzTvpMJ6YOh4jP6MRLnQRDMuskJ3WSWSc51inXKCYJZx/eun7k5zMv6GMM8Uh/kjueueOZW2cH09pMnllRxudj0LaYcb1/78/ayO5j/iDtpMWb09Uay3V/RWbeO/EEx5s+z3x8n4VpM/tCiYNNi6C9Y7XBo0uU9x0aXL6kgaiS7g0nmg9dsDOmrrj+gKBmffsKDk93yDffIbst/v/j/1lrLFpmbIqz9c9E/eGuNiuf2LGuvbM9lC7qMXkUE9Ggun6GWZ9dDyRHR8ABRx/7zdUT"
section
variable {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3)
include h3
attribute [local irreducible] signTreeM tryFts signTopM openLayer in
set_option maxHeartbeats 1600000 in
proof_archive 2301 "nZbfbpswFMbv+xTnMpGsyIa7Vt1Ubao0bVWnadouogg5YDASAWLIaKa9S2+3J9j9HqVPss+A84ekapqICGyf8/mcn48NtVaFUQuSda0WZR1UaZKriEaGLunuyzeZjWmURGh8wDieQzx+NipOH97JUCv0aNvVNu4/kqZKwX3pUzhp0rwa0+UF4XfTye9ZQNbQSP2Q2fe01jd51Shzm8NgZIPoPe4686fH30ufUWin8XuNp8c/EIBKOMY01zRfY6pVHhdZRLsK6I2qdFFSkWfWpCqztMb9318yDU2HAQTlyqjZFakHGdakQ1geNZuneTSzg6GsVEXKA4bnkvlqlOozSaJJWVTk2YF5luaJ6/HBZIxcqIEABfTLJt14THos9JBrF/E2k6tToy/mtUxzq6ZDj+nSYwlujc+0tLoW3SbGYCEj5SIaZXbMwxrP1xSpMI2w3lju0aq0AzZcE2fIfEj4JF7iVbzEAS+PGm9SytQAmjegJpgULBRnU/MG2ASwCZbghgXRUpyATQyxeQT0SPssWPxVsPgBLEGNcLDEABZnkrOQnw1LDGBxFrCEAxVwSX4CKj5EJYBKIOmzUMXPoKrN+rauHKcDQpwa3hHaxxOz6Hw0p2fA6KgW256csz3M9kBkeonIANpB7lLsCOsTMgUsiGaqpsK3/s9WWFG+cA730tiRTWGisVOtrOq0KFX+Sa6V2Y2AJKeIMzoYtKVKUtggrdYRC7vzSXq2pHsLvy0AvJVy1a3ZksWrnDK6foMgJomq36NR+NveaTypi5LlRaSq+9gR2bbFoN0dNTMnxVn7WtvKIRUXsAurh7Hxmc52pncTuon6CdjS39gDdDuJdsno1vVtwHDqtn88dhcamxpN81oZLGTQ7Yes1UB/V5MWZvBTmYISTtiehOo5YrEqS/A+epIl2J1YHmzvF/wGL44EByAWDSfovp+t1t5P957+vufes6vHQZW3hYGPCo2r8W0ByiwLkkJmlfsmgMGmlK7sm+viPw=="
end
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
-- Adapted 2026-12-18 by Kasimir from SkelScheme and SkelCorrect
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open ShrincsGolfCandidate.S2769.Scheme (PrefixCache Top topSib TreeOut htTreeM htCtx htShape
  keygenIdeal)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg)
open Corr (cache3 eval_sparse_tree eval_tree keygen_eq)
proof_archive 1280 "rVRNj9owEL3zK+bWWEURsJcKaVeiqKvtB4U2q/aIvM4kcQmJZRttV91ee676B/ba/i1+SWeckA3isqpqkLCTmTfvPc+QYgZO59W7ujYLiBxiClN4qf0nVDCevBAQbV1OjxbonMyRzv6Mjte1oa0d0TaRpU8oT8B0ALTeSw/7H79OflcWM/11LlWB4by0UpU4r7cGrqQrEkMVo6Xxuq5gJa3DNNG5IMh7GA1h3Xzh/ALMziJUdYXhXbbDEp7DeAjealkOweKXISgOTOtACKBED7JyVPYnFB92aO8gutUWrxakjXYpVqSddMw8kKYAJASQctEibKVXBXhpc4KKsl0FZXbGNSK58wW5kVCSIXNop2+APKL3QsQTEQrfal+0SPeBOqc++h5sZ58pj+oHSVFgwcoESwLV5bt6i5CnBNE+4qUzUPGNrCpCytPY1A58QbL+rQgvLB22utk3Bpp5j1vjWyzCOTGNeam+3APpWFeWMboLjIIMpzuLe5ElqGfH8jqRzJLowgV8fPVmPZ+tGpn9njheQcbTXYjaAoIoDNJ2Oj6TnssQGeKn3NMU6jbc/qgs+rd4dzoq0yf2OEzPm17lPvUq2J3QmGwxTgxHxd4iMndpVcFjuuGBWxK5jTikMYhX8XjQNWtMzXi4iseuO56ecAnmdFhORmVlszAsbkO7pnJ/Pvr/IT1ywen9w28zZG6T/cOfpmU4AqRo7B/R59v3zuzXKdJl/Fdzj+5wsb68Togccxv8BQ=="
attribute [local irreducible] read target authTopStrip wireHMsg signAttemptM
section
variable {h : Hash} {seed : BitVec 128} {q3 : VT × VT}
  (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3)
include h3
proof_archive 1472 "lZTBbtNAEIbvfYq5YUuWhcgNKFKEQEg0tOAKDqiy1rsT71bO2tldN6TigISEeuYFegSegDuPkidhdm03SZuIEl+ys7Pz//Pt2E5ibXAGVV03uVWlRgHRzJbwGCZoLSsxhsg8pGXGKpchClpTHgVOmLEoMlXGtFhdfYFpixU4o1gFBs+BJ/CccYnHr0GCpZMwHwFPF0pbWH37fgD0wwtWfVBOjrVdoHmpKdNX10dkZ9Id8mZW1z/nowS4Lzfqq62ufwEZuy0awyHYeobgTQ4yq6uvYHxL796zKgnLUiRgUle/YQ6eQjY+Os1PaOMHVWGEgHwslMFXE1KnfwI1mNh7iW8EIl8iYq2Tp3WTkYUGIkf/VLHXbynSprZpNR2l1Hgcp4/ioJl14NeYSkF+A+ZDKJbUg9LO1KHZsBAtd6rWXfcLAkjRz3CJlHP4rE/egAKSAz4Bs4CPN3STO/DzpjV4BgSEcjmzaAFDXdty3kkpSfUD0t0aYetfMgX53xGWb1s0y06/q9N5kIJuzjFTooNo2mogfL7L/0NPhzreu642sjTcY+fnKXQUD1ft0UJOCEoRLP35HbqTYsCEnxh3Hkseni0GQ1YICKtmDdS6Wq5jxTLvWyyoRZ4WTPsx6KaExsyZFjdl1TT3G7K4jzolaywpec8NbHiT7AJBWj9szDmcNW74FMjRXTZ+OP1th6MlajSsUpe4910edyUnvUl6/CtkqG0yIO32ZftwgM4f+MEbut9FD8A2lXK5mtrNYM/qnsPdn7gNctjcK71XIoHjxr+aqf9GpEqfv5ifbXluC+v6xqDXpZnNE/qadKTzag07ibrBz22DvIeXkh0pEmlprA/+Ag=="
end
private theorem same_top (h : Hash) (seed : BitVec 128) :
    nodesL h seed 3 0 = Corr.nodesL h seed 3 0 := rfl
section
attribute [local irreducible] htShape searchM signLoopM htTreeM Corr.nodesL nodesL verifyParsedM
proof_archive 1431 "rVTNbhoxEL7nKebISihC5UaVQxU1TZXQVKJSDxFamfWwtljsxTYkqzSnXvIWObZ5gt77KDxJZ2yWAkmkHsoeWI/n55tvvtmg0Dqcg9elybVZwZ2CAZwLr+7hzs/ofYSFw3CBDRkCnb84xKtloNPcl3QeoveiRHbXfP4snEc50iVZpkusyPRJkHtHcTSuRPVVB/XO+Bt0ZwYUX3DOIXT8bIQor6bgZxn0oZfBCYTsCOjXUf6VaEbOtjOuFQsSbILGwd7OkVvLYBCzrB++w6IPrteFcBxs3bqQbf3w49X0l9bWh/C4+fXjz0W/C4UoFPaj847H+vGJCiVEPXru7ncRweAEJg2BWpqprSTsdSECKE937gauDzHlE21kN0LNfc1c54HY64IK422gnQShDePL4Rt1x1ioYKCr379Aej2vwZqqSQFvXy5ULx2OW49CePQp+b9nYKjbDHgritBSlnfBTSsC7QnaUdiIcIVOT5s8Utb5q52Mpr8RZcYc74qSDHsyzOLEdmX4P/Xz3hRWikmVRviaZFIbCQDJ5iWXGTYlmo8SBZfLkpxiIZqSW+JWHkqsEHhzTtLIedaHSoNOxfd9epk0ILHQknjo7emASWfZq8WGdI7YLr3aEVyCluMiWhfjLQic16EhEk9Z7lcXz1DQEl2PE3DQJjgLNVSgKrgBbAWEbTZePh6Sdh+slekrcBpueeuhY6xEf/msAH8RWAthpESNsV8VzlGXBLQf67espU68mNNy2HocLUl/JAiD7tijcIV6M8zLVD3fPGqxx5rrQknLpuhf8T8RtqGuok9CzvyhjL3w/GjbWRY7G9+SFslNADYaj5srUxjViIHKUZVY5OgP"
end
theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : ParsedSig)
    (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    Encodable sig ∧ evalWithAnswerFn h (verifyParsedM (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true :=
  verify_fuel M_FTS h sk msg sig hs
section
variable {α : Type} (encode : ParsedSig → α) (parse : α → Option ParsedSig)
proof_archive 858 "hVIxTgMxEOzzii0o7qQoD0AECRAIhFAiUVAgdHLsvTsrd7axHUIkCipEzQfSQslHeERewtp3lxCIRGd7Z2dmdywwBycLdaq4FiggcVPYh2vkFv0lLlJIalfQyxU6xwpM6TiyjFd4omsD58yV1wY5JCPjpVbw9UmIYQ+guQ9qZgAjNRzsHUalC4GsApIh4p4g+Qe0Ml+sDZhgYDybVJLvNJAQCd2j0k4vx1pXjYmaeV6CYdZhkIa59CU9P4HSCmF4CGZmEXJWOYzPTtcELEKlMTUOreIKTHRLpZ4vUVus23qGnWurZ0p4Kw2ZWr0+E7QPcSQ2qSLn6uWtdZK0C3FFCsNOMyUDAElJ7WGQ9P8gNntoWx3d8IFVNzTlkXJztGcKyohbx9tJx3k28pLO+5FmF8F2QN0QO4BTXBS4DjhNm6XJKOTtDCkVmCxIx87h9oet/h/ZjD7OHTAPpSO4nngmFayW72GthdbUYfNqtfwIjJuvluF9FgbKZJ4P6Ev8apbKSYF9YJyj8Sja/jbK4IeGcF3UUaf1urWB/iZrQjWkdwTER8b9mrz3DQ=="
end
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
-- Adapted 2026-12-18 by Kasimir from BudGen in Sikloon-btc PR 1008,
-- 95b69c39d6fd, modified 2026-12-16 by PiHiker from matejbester PR
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Scheme (PrefixCache Top keygenIdeal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
proof_archive 706 "dVFNb9NAEL3nV7yjI0WW6IGPQFKJHuBCFdUJF4Si7e7YXmW9u9pZF5A4c+CIxB/sL2G2SVPSgi8ev3kfM+OY7I3KhNxTSDSA1UBNTjZijqZP1mt+F1x7obyxRoh1c/bi+atajblfh7hnLnDyOV8gtW4S/+F8RTokU6x1TwPVw66xnej374PwXhCVTWTWiWjL5FpUTFS0b23+SBrPzl5OUZU5369XgaV2Ul+qLNVY4MtgSGot5SpRa79eKEmdYj6BPA/uDSrFuw3a0bnNFHcpEQ5iomU2tp0vtA+POjLt9TexGn0bnDnxO0qkbdgOEcG7wtWKiaHrL9Zz7ULYiVPlZuhzoYtzrL0scGCCw0BYLO+uAhyN8OkhbDNDGX6Ga+vNVjEHPUMcE20L8FlkZXVP+74OvkuyqIe7KcaPwFyw8+1x0Iw3r5d/5/4nxFAL8lrufUU8unx6cdz+/I2VSkym/OXbH7+edAWX0O+orXfl6MtDdQ8mcHdAE6p9VPHibjr5Aw=="
attribute [local irreducible] tryFts signTreeM encodeSig
proof_archive 1006 "xZAxTsMwFIZ3TvHGRLJQExZUKUWAhMRQgaq2S4Ui13luLRzbsh2VShyAI7B1hROwc5SehJe0Q8vIQLPkz5/3/v+z4xKtxxocVx6r6xixdrEMqCUkAbGCPtyoOEUBWX6ZQhIvyBlbR9KTGo6mXJNetIP3tExakHz0KNXLLRdLTKF/BvQcNUBA7sVyCAkPzxOQjdaTFLpCavBAeQKKbg8IRC3MfnH4e2gwKMA1HmH79g5ohK1whKHRkXoLmK8pI6jagTV6DbMjCHaYy3a/xh6xO/7++0FK9Dsj8JqihfXVUxvqtIr0/v46yieScq5Mxe4aI6Ky5lzY2pXcOb1mh3hthl/BrB0ueQhWdA5dm0HoTGHNwsNV2drKRG8hKeEVtpuPVc54zkS+3Xymp0LIGM+YyE6J0GO8x0TvhAiSVf9VLxsDForBjuOPVT8="
attribute [local irreducible] target signAttemptM
proof_archive 2070 "nVXNjtNADL7vU/hGIqKKwgUVddGCWPG3Am1ZOKAqmk7cZGgyE2amC5U4cEKcOfEm3HmUfRLsSdukbVYstD3MJPZn+/Nn1xdoLFZQC2Uxe2lMnTos5xA5xAxG8Ej5tyhhePd+DFHlcnp0hs6JHOnu79H1janpaOk0EaWfkFsMoyOgz9X3rzBfYgneKlGCxQ8gk04kcCisLM4gEm5xQaZleRFDCMyRCN0e+MM4QAMlqHLNKGd/8zg+HkO9tEj5/IRXtVdGDypRA2ppMpyoPCbIL3AngbT5wfgYZitwqqrB6HIF79ucE9jGTQJqOlM6S+B0qWVAlqaqU1HX5SrpBEu10TgNcTi/28OkSTHhHBMui0OG0uynnXhtOCcqnJBXnXDIVDhn5LRxwbnSCOGxNDpnEjQI7Rj2YRpsCnGJoAoYjQ96fchf8JDCoQMvbI4eIkYs5/cYMRJLX1DbQzIQTWSBFQ48PVAzxiCzOB7cjTmDgPT7F+BnIT3HT/m7zlpTRamCPAv32SptQs5IS3IwE1pTXnk2qA0VQnwtcYPWaY2ap/x+Nn3QF2PXUGNOhnssn3iPVe0DFR1mb0DymlmrtLcGInmLuusaOe1n2SePRn/n6JalT7ZSmq71vWXDXCIPF2v5NgzhGM6fPE8fn7xe2/WywT4tZNIXvUeb/YQx1uZtD8P/W2c3AWcqSsDvrKJnGYpys4sWvF1QWvQvcHW4iJp10/G7ZrMsgsrHYYSfhKyydgtsXtOAhElsFRIgk+Z8StORdPzDuTHg0zvli2DCZeHHUGkaamZC9jTVP7Zebqc22zJ7tB1HORjyqB3tM//P3eb6dvNpuruXTtiG+xsj3f32tk4aa5HwImuWOgurYhT+ElyeQGBPzEqkG1x9+wEZbtoQdTqSx9wtUgcfQ5Mj2mDwVLgi/rss+C+CLdTW19EVL0XJbTrR7hPaUw0FRDeUTpsNQa5V1wdHE6PmqwYu6jNY4CpHvY63iOMgvADa7LnrRBjYn4LwULj1204sElzbxuZ5igcyb5luG1NsxM+MEfQf"
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Bud
theorem wire_roundtrip (sg : ParsedSig) (h : Encodable sg) :
    decodeSig (encodeSig sg) = some sg := Bind2.decode_encode h
theorem reference_correct (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (pairedIdeal searchM (askU fullU) sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (Scheme.keygenIdeal sk)) msg sig) = true :=
  pairedIdeal_correct wire_roundtrip h sk msg sig hs
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
