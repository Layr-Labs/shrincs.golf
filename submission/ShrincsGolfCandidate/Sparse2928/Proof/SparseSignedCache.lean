/- Sparse physical specialization of the public V3 signed digest cache. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePrefixOpening
namespace ShrincsGolfCandidate.V3.SparseSignedCache
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Extraction SecCodec
open SparsePrefixOpening (passes firstCtr)
open ShrincsGolfCandidate.Sparse2928.PublicSign (run)
set_option maxHeartbeats 400000
set_option maxRecDepth 7100

def privateSalt (sk : SecretKey) (m : Message) : Query :=
  _root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m

theorem private_tag (sk : SecretKey) (m : Message) : _root_.Sparse2928.tag (privateSalt sk m)=2 := by
  simp only [privateSalt,_root_.Sparse2928.saltQ,_root_.Sparse2928.tag,word0Of_qBlock1];decide

theorem salt_message (sk : SecretKey) : Function.Injective (privateSalt sk) := by
  intro m n eq
  have w:=qBlock1_words (by simpa only [privateSalt,_root_.Sparse2928.saltQ] using eq)
  exact message_eq_of_words w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2.1

def DigestRegion (sk : SecretKey) (q : Query) : Prop := _root_.Sparse2928.tag q=3 ∨ ∃ m,privateSalt sk m=q

noncomputable def signedHash (base : Hash) (sk : SecretKey) (s : SparseAdvance.State) : Hash := by
  classical
  exact fun q =>
    if _root_.Sparse2928.tag q = 3 then (s.cache q).getD (base q)
    else if address : ∃ m, privateSalt sk m = q then
      ((s.signed (Classical.choose address)).map Prod.fst).getD (base q)
    else base q

theorem signedHash_outside (base : Hash) (sk : SecretKey) (s : SparseAdvance.State)
    (q : Query) (outside : ¬ DigestRegion sk q) : signedHash base sk s q = base q := by
  rw [signedHash, if_neg (fun tag => outside (Or.inl tag)),
    dif_neg (fun prf => outside (Or.inr prf))]

theorem signedHash_prf (base : Hash) (sk : SecretKey) (s : SparseAdvance.State)
    (m : Message) (r : SparseAdvance.Row) (entry : s.signed m = some r) :
    signedHash base sk s (privateSalt sk m) = r.1 := by
  have address : ∃ n, privateSalt sk n = privateSalt sk m := ⟨m, rfl⟩
  rw [signedHash, private_tag, if_neg (by decide : (2 : Nat) ≠ 3), dif_pos address,
    salt_message _ (Classical.choose_spec address), entry]
  rfl

theorem signedHash_digest (base : Hash) (sk : SecretKey) (s : SparseAdvance.State)
    (q : Query) (tag : _root_.Sparse2928.tag q = 3) (x : BitVec 256) (cached : s.cache q = some x) :
    signedHash base sk s q = x := by
  rw [signedHash, if_pos tag, cached, Option.getD_some]

theorem signedHash_row (base : Hash) (sk : SecretKey) (s : SparseAdvance.State)
    (coherent : SparseAdvance.Coherent s) (m : Message) (r : SparseAdvance.Row)
    (entry : s.signed m = some r) (c : SparseAdvance.Counter) (active : SparseAdvance.Active r c) :
    signedHash base sk s (SparseAdvance.digestQuery m r c) = r.2 c :=
  signedHash_digest base sk s _ ((_root_.Sparse2928.digest_domain ..)) _ (coherent m r entry c active)

theorem signedHash_stop (base : Hash) (sk : SecretKey) (s : SparseAdvance.State)
    (coherent : SparseAdvance.Coherent s) (m : Message) (r : SparseAdvance.Row)
    (entry : s.signed m = some r) :
    firstCtr (signedHash base sk s) (loNode r.1) m = SparseAdvance.stop r := by
  let recorded (j : Nat) := passes (r.2 (Fin.ofNat _ j))
  let replayed (j : Nat) := passes (signedHash base sk s (SparseAdvance.wireDigest j (loNode r.1) m))
  have replay (j : Nat) (within : j < 2 ^ 25)
      (active : ∀ k, SparseAdvance.stop r = some k → j ≤ k) : replayed j = recorded j := by
    let c : SparseAdvance.Counter := ⟨j, within⟩
    have idx : Fin.ofNat (2 ^ 25) j = c := Fin.ext (Nat.mod_eq_of_lt within)
    change passes (signedHash base sk s (SparseAdvance.digestQuery m r c)) =
      passes (r.2 (Fin.ofNat _ j))
    rw [signedHash_row base sk s coherent m r entry c active, idx]
  change findCtrAux replayed (2 ^ 25) 0 = SparseAdvance.stop r
  cases halt : SparseAdvance.stop r with
  | none =>
    cases trial : findCtrAux replayed (2 ^ 25) 0 with
    | none => rfl
    | some j =>
      obtain ⟨start, within, accept, _⟩ := findCtrAux_some _ _ _ _ trial
      have no := findCtrAux_none recorded (2 ^ 25) 0 halt j start within
      rw [replay j within (by simp [halt]), no] at accept
      cases accept
  | some j =>
    obtain ⟨start, within, accept, before⟩ := findCtrAux_some recorded (2 ^ 25) 0 j halt
    have active (k : Nat) (le : k ≤ j) :
        ∀ out, SparseAdvance.stop r = some out → k ≤ out := by
      intro out eq
      exact (Option.some.inj (halt.symm.trans eq)) ▸ le
    refine findCtrAux_eq_some _ _ _ j start within ?_ ?_
    · rw [replay j within (active j le_rfl), accept]
    · intro k low high
      rw [replay k (by omega) (active k (Nat.le_of_lt high)), before k low high]


theorem search_row (base : Hash) (sk : SecretKey) (s : SparseAdvance.State)
    (coherent : SparseAdvance.Coherent s) (m : Message) (r : SparseAdvance.Row)
    (entry : s.signed m=some r) :
    let h:=signedHash base sk s
    let q:=fun i=>_root_.Sparse2928.digestQ i (Sparse2928.UpperSecurity.salt h sk m) m
    run h (Sparse2928.PublicSign.search q Sparse2928.SampleTape.decode (2^25) 0)=
      (SparseAdvance.stop r).bind (fun c=>(Sparse2928.SampleTape.decode (r.2 (Fin.ofNat _ c))).map (fun t=>(c,t))) := by
  intro h q
  have prf:=signedHash_prf base sk s m r entry
  have nonce : Sparse2928.UpperSecurity.salt h sk m=packNode16 (loNode r.1) := by
    change (h (privateSalt sk m)).extractLsb' 0 128=_
    rw [show h (privateSalt sk m)=r.1 from prf,SparseAdvance.pack_loNode]
  have first:=Sparse2928.PublicSign.search_ctr h q Sparse2928.SampleTape.decode (2^25) 0
  have physical qn : q qn=SparseAdvance.wireDigest qn (loNode r.1) m := by
    dsimp only [q,SparseAdvance.wireDigest];rw [nonce]
  have samePred : (fun i=>(Sparse2928.SampleTape.decode (h (q i))).isSome)=
      fun i=>passes (h (SparseAdvance.wireDigest i (loNode r.1) m)) := by
    funext i
    exact congrArg (fun v : Query=>passes (h v)) (physical i)
  have sameCtr:=congrArg (fun pred : Nat→Bool=>findCtrAux pred (2^25) 0) samePred
  have finished:=(show firstCtr h (loNode r.1) m=SparseAdvance.stop r from signedHash_stop base sk s coherent m r entry)
  have selected : (run h (Sparse2928.PublicSign.search q Sparse2928.SampleTape.decode (2^25) 0)).map Prod.fst=SparseAdvance.stop r :=
    first.trans (sameCtr.trans finished)
  cases done:run h (Sparse2928.PublicSign.search q Sparse2928.SampleTape.decode (2^25) 0) with
  | none=>rw [done] at selected;rw [←selected];rfl
  | some hit=>
    obtain ⟨c,t⟩:=hit
    rw [done] at selected
    have last : SparseAdvance.stop r=some c:=selected.symm
    have found:=Sparse2928.PublicSign.found h q Sparse2928.SampleTape.decode (2^25) 0 c t done
    let ix : SparseAdvance.Counter:=⟨c,found.2.1⟩
    have active : SparseAdvance.Active r ix:=by
      intro n hn;exact (Option.some.inj (last.symm.trans hn)).le
    have response : h (q c)=r.2 ix:=by
      rw [physical];exact signedHash_row base sk s coherent m r entry ix active
    have idx : (Fin.ofNat (2^25) c : SparseAdvance.Counter)=ix:=Fin.ext (Nat.mod_eq_of_lt ix.isLt)
    have good:=found.2.2
    rw [response] at good
    rw [last,Option.bind_some,idx,good];rfl

end ShrincsGolfCandidate.V3.SparseSignedCache
#print axioms ShrincsGolfCandidate.V3.SparseSignedCache.search_row
