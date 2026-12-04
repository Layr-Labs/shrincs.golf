import ShrincsGolfCandidate.BigRung.GroupedScanFacts

namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec

theorem scan_accepted (H : Hash) (m : Message) (p : SigParts) (c : Nat) (cs : List Nat) (top : BitVec 128)
    (found : eval H (scan m p) = some (c,cs,top)) :
    (base p.dctr ≤ c ∧ c < base p.dctr+106) ∧ cs.length=4 ∧
    (∀ i<4, base (p.ctrs.getD i 0)≤cs.getD i 0 ∧ cs.getD i 0 < base (p.ctrs.getD i 0)+106) ∧
    ∀ raw : Bytes frozen.S,
      decodeSig frozen raw=some {p with dctr:=c,ctrs:=cs} → eval H (verify frozen m top raw)=true := by
  cases s : eval H (search (digestInput p.R m) frozen.parseDigest (base p.dctr) 106) with
  | none =>
    simp only [scan,eval_bind,s,eval_pure] at found
    contradiction
  | some result =>
    obtain ⟨c',f⟩ := result
    obtain ⟨low,high,yes,-⟩ := hit H _ _ (fun _ => rfl) s
    cases ls : eval H (scanLayers f.idx p 0 (eval H (forestRoot f p)) frozen.d) with
    | none =>
      simp only [scan,eval_bind,s,ls,eval_pure] at found
      contradiction
    | some result =>
      obtain ⟨cs',last⟩ := result
      simp only [scan,eval_bind,s,ls,eval_pure,Option.some.injEq,Prod.mk.injEq] at found
      obtain ⟨rfl,rfl,rfl⟩ := found
      obtain ⟨len,bounds,replay⟩ := layers_sound H f.idx p frozen.d 0 _ _ _ ls
      refine ⟨⟨low,high⟩,len,?_,?_⟩
      · simpa only [Nat.zero_add,show frozen.d=4 by decide] using bounds
      · intro raw parsed
        have vl := replay {p with dctr:=c',ctrs:=cs'} rfl (fun k _ => by simp)
        simp only [verify,parsed,eval_bind,eval_ask,yes]
        have route : eval H (forestRoot f p) =
            T128 (H (rootsQuery (wordAF 12 0 0 f.idx) (eval H ((List.range frozen.kt).mapM fun t =>
              verifyTree frozen f.idx t (f.cs.getD t 0) (frozen.unrankCodeword (f.ranks.getD t 0))
                (p.fparts.getD t ([],[])))))) := by
          simp only [forestRoot,eval_bind,eval_ask,eval_pure]
        rw [← route,vl]
        simp

end ShrincsGolfCandidate.BigRung.GroupedSpec
