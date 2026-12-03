import ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayer
namespace ShrincsGolfCandidate.ShrincsSecuritySignBodyPrice
open LegacyGolf SLHDSA OracleComp
open ShrincsSecuritySignReferenceLayer (typed core bind_typed pure_typed bound_typed)
open ShrincsFullOracle (prfmsg publicProgram forsSignature hypertreeSign)
abbrev vp := ShrincsSha2.validated
abbrev key := ShrincsSha2.SecretKey
abbrev R (sk : key) (m : List SLHDSA.Byte) := prfmsg core sk.skPrf ShrincsCompact.zeroRandomizer m
abbrev D (sk : key) (m : List SLHDSA.Byte) (r : ShrincsSha2.Node) := publicProgram core (PublicHash.hmsg core r sk.pkSeed sk.pkRoot m)
abbrev F (sk : key) (ps : DigestParts ShrincsSha2.params) := forsSignature core ps.md.toList sk.skSeed sk.pkSeed ps.forsAdrs
abbrev C (sk : key) (ps : DigestParts ShrincsSha2.params) (sig : ForsSigCore ShrincsSha2.params core) := publicProgram core (forsPkFromSigM core sig ps.md.toList sk.pkSeed ps.forsAdrs)
set_option maxRecDepth 16384
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

private theorem boundSum (a b c d e price : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1572720) (hd : d≤137) (he : e≤price) : a+(b+(c+(d+e)))≤1572859+price := by omega

theorem body (h : Hash) (sk : key) (m : List SLHDSA.Byte) (r : ShrincsSha2.Node) (d : SLHDSA.Bytes 23) (sig : ForsSigCore ShrincsSha2.params core) (u : ShrincsSha2.Node) (price : Nat)
    (hr : simulateQ (ShrincsRawOracle.answers h) (R sk m) =r) (hd : simulateQ (ShrincsRawOracle.answers h) (D sk m r)=d)
    (hf : simulateQ (ShrincsRawOracle.answers h) (F sk (splitDigest ShrincsSha2.params d))=sig)
    (hc : simulateQ (ShrincsRawOracle.answers h) (C sk (splitDigest ShrincsSha2.params d) sig)=u)
    (hh : typed h (hypertreeSign vp core u sk.skSeed sk.pkSeed (splitDigest ShrincsSha2.params d))≤price) :
    typed h (ShrincsFullOracle.sign vp core m sk ShrincsCompact.zeroRandomizer) ≤ 1572859+price := by
  let ps := splitDigest ShrincsSha2.params d
  let q := ShrincsRawOracle.answers h
  have ra : typed h (R sk m)≤1 := bound_typed h _ _ (by simp [R,prfmsg,IsTotalQueryBound])
  have da : typed h (D sk m r)≤1 := bound_typed h _ _ (ShrincsFullOracle.publicProgram_calls core _ (by simp [PublicHash.hmsg,IsTotalQueryBound]))
  have fa : typed h (F sk ps)≤1572720 := bound_typed h _ _ (ShrincsFullOracle.candidate1_fors_calls (ps.md.toList) sk.skSeed sk.pkSeed ps.forsAdrs)
  have ca : typed h (C sk ps sig)≤137 := bound_typed h _ _ (ShrincsFullOracle.publicProgram_calls core _ (forsPkFromSigM_isTotalQueryBound core sig ps.md.toList sk.pkSeed ps.forsAdrs))
  rw [ShrincsFullOracle.sign,bind_typed,hr,bind_typed,hd,bind_typed]
  change typed h (R sk m) + (typed h (D sk m r)+(typed h (F sk ps)+typed h (C sk ps (simulateQ q (F sk ps)) >>= fun forsPk => hypertreeSign vp core forsPk sk.skSeed sk.pkSeed ps >>= fun ht => pure (SignatureCore.mk r (simulateQ q (F sk ps)) ht)))) ≤ _
  change simulateQ q (F sk ps)=sig at hf
  rw [hf,bind_typed]
  change typed h (R sk m)+(typed h (D sk m r)+(typed h (F sk ps)+(typed h (C sk ps sig)+typed h (hypertreeSign vp core (simulateQ q (C sk ps sig)) sk.skSeed sk.pkSeed ps >>= fun ht => pure (SignatureCore.mk r sig ht))))) ≤ _
  change simulateQ q (C sk ps sig)=u at hc
  rw [hc,bind_typed,pure_typed,Nat.add_zero]
  exact boundSum _ _ _ _ _ price ra da fa ca hh
end ShrincsGolfCandidate.ShrincsSecuritySignBodyPrice
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignBodyPrice.body
