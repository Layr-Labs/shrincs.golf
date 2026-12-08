import ShrincsGolfCandidate.S2795.RedProjSum
import ShrincsGolfCandidate.S2795.RedSignPlant
import ShrincsGolfCandidate.S2795.RedBillPot

/-!
# The detached game uses only disclosed secrets (`RedRunSeen.lean`)

For plants `a`, `b` that agree on everything disclosed (`Seen`): the same answers are open (`openAns_seen`), the signer finds the same digest
(`l3CarryOf_congr`), and once that digest is signed the signatures are equal (`sigOf_seen`). Hence no lazy simulator is needed.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open scoped ENNReal

variable {sd : List GoodDigest} {sw : Words} {a b : Plant}

theorem Seen.callAns (h : Seen sd sw a b) {s : Site} (hd : MidDisclosed sd sw s) (i : Nat) : callAns b.vals s i = callAns a.vals s i := by
  unfold Red.callAns
  split_ifs
  · exact h.av s (.step s hd)
  · exact h.mv s hd

/-- **One hash call**: the same calls are open, with the same answers. -/
theorem openAns_seen (hc : SignedConsistent sd sw) (h : Seen sd sw a b) (raw : CtrTab) (q : Query) :
    openAns b.vals raw sd sw q = openAns a.vals raw sd sw q := by
  unfold openAns
  rcases frame q with _ | ⟨s, xs⟩
  · rcases repFrame q with _ | ⟨s, i, x⟩
    · rcases wotsFrame q with _ | ⟨f, c, lt, rt⟩
      · rfl
      · dsimp only
        by_cases hf : (sw f).isSome
        · have e1 : msgPair b.vals f = msgPair a.vals f := by
            unfold msgPair; rw [h.labels _ ((disclosed_msgChild hc f 0).2 hf), h.labels _ ((disclosed_msgChild hc f 1).2 hf)]
          have e2 : auth0CarryOf b.vals f = auth0CarryOf a.vals f := by unfold auth0CarryOf; rw [h.labels _ (.sent (sent_auth0 hf))]
          rw [e1, e2]
        · rw [if_neg fun x => hf x.1, if_neg fun x => hf x.1]
    · dsimp only
      by_cases hd : MidDisclosed sd sw s
      · rw [h.callAns hd, h.callAns hd]
      · rw [if_neg fun x => hd x.2, if_neg fun x => hd x.2]
  · dsimp only
    by_cases hd : MidDisclosed sd sw s
    · rw [h.callAns hd, List.map_congr_left fun u hu => h.labels u (hd u hu)]
    · rw [if_neg fun x => hd x.2, if_neg fun x => hd x.2]

/-- **One signature**, once its digest is signed. -/
theorem sigOf_seen {W : CWords} (h : Seen sd (signedWords W.words sd) a b) {g : GoodDigest} (hg : g ∈ sd) (hW : AliveAt W g.pos) (r : RVal) :
    sigOf b.vals W r g = sigOf a.vals W r g := by
  unfold sigOf
  rw [sigVals_congr hg (fun l => ?_) (fun u hu => h.labels u hu)]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hW l)
  rw [signedWords_at hg]; unfold CWords.words; rw [hx]; rfl

theorem tabOk_wordsOf (raw : CtrTab) : TabOk (wordsOf raw).words := fun w ds e => by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨n, -, -, -, h2, h3, -⟩ := searchV_some hx
  exact ⟨decodeHWotsTarget_ok w.l.isLt h2, of_decide_eq_true h3⟩

end ShrincsGolfCandidate.S2795.Red
