import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointPublicStep
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.SparseBlindGame V3.BlindCore V3.SparseSignedCache
open V3.SecTransfer (extend)
open V3.SecPlanting (Words)
open JointOpening (DigestMemo)
set_option maxHeartbeats 300000
set_option maxRecDepth 6700

theorem cache_same (c : QueryCache HashSpec) (q : Query) (y : BitVec 256) (old : c q=some y) :
    c.cacheQuery q y=c := by
  funext p;by_cases eq:p=q
  · subst p;rw [QueryCache.cacheQuery_self,old]
  · exact QueryCache.cacheQuery_of_ne _ _ eq

theorem open_digest {α : Type} (sk : SecretKey) (normal : Hash) (E : Finset Query)
    (memo : QueryCache HashSpec) (st : SparseAdvance.State) (inv : DigestMemo sk memo st)
    (q : Query) (tag : _root_.Sparse2928.tag q=3) (inside : q∈E)
    (k : BitVec 256→Hash→ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun w=>
      let h:=splitHash sk normal (extend E memo w)
      k (h q) h]=
    𝒮[SparseAdvance.raw q st >>= fun res=>($ᵗ Words E) >>= fun w=>
      k res.1 (splitHash sk normal (extend E (memo.cacheQuery q res.1) w))] := by
  have cell (d : Hash) : @Eq (BitVec 256) (splitHash sk normal d q) (d q) := if_pos (Or.inl tag)
  simp only [cell]
  rw [SecTransfer.extend_sample_query E memo q inside (fun y d=>k y (splitHash sk normal d))]
  simp only [SparseAdvance.raw,bind_map_left,randomOracle.run_eq,inv.digest q tag]
  cases hc:st.cache q with
  | none=>simp only [bind_assoc,pure_bind]
  | some v=>simp only [pure_bind,cache_same memo q v ((inv.digest q tag).trans hc)]

def digestShadow (s : State Site) (q : Query) (y : BitVec 256) : State Site :=
  {s with cache:=s.cache.cacheQuery q y}

def digestState (s : SparseAdvance.State) (q : Query) (y : BitVec 256) : SparseAdvance.State :=
  {s with cache:=s.cache.cacheQuery q y}

theorem digest_step (sk : SecretKey) (g : Table Site) (normal dig : Hash)
    (st : SparseAdvance.State) (s : State Site) (q : Query) (tag : _root_.Sparse2928.tag q=3)
    (y : BitVec 256) (safe : SafeCache sk s) (matched : DigestCache s st)
    (ok : Coherent registered g (plainResidual normal dig st) s) :
    let next:=digestState st q y
    let shadow:=digestShadow s q y
    SafeCache sk shadow ∧ DigestCache shadow next ∧ Coherent registered g (plainResidual normal dig next) shadow := by
  intro next shadow
  obtain ⟨sound,previous,sep⟩:=ok
  have no : registered q=none:=registered_ordinary q (by omega)
  have prev (p : Query) (ne : p≠q) : shadow.cache p=s.cache p := QueryCache.cacheQuery_of_ne _ _ ne
  have cells (p : Query) (ne : p≠q) : next.cache p=st.cache p := QueryCache.cacheQuery_of_ne _ _ ne
  constructor
  · intro p v atp
    by_cases eq:p=q
    · subst p;intro hit;rcases hit with ⟨b,_⟩|⟨b,_⟩ <;> omega
    · exact safe p v ((prev p eq).symm.trans atp)
  constructor
  · intro p v t atp
    by_cases eq:p=q
    · subst p
      have ys : some y=some v:=(QueryCache.cacheQuery_self s.cache q y).symm.trans atp
      exact (QueryCache.cacheQuery_self st.cache q y).trans ys
    · exact (cells p eq).trans (matched p v t ((prev p eq).symm.trans atp))
  refine ⟨sound,?_,?_⟩
  · intro p v atp
    by_cases eq:p=q
    · subst p
      have ys : y=v:=Option.some.inj ((QueryCache.cacheQuery_self s.cache q y).symm.trans atp)
      rw [plainResidual,if_pos tag]
      change v=(st.cache.cacheQuery q y q).getD (dig q)
      rw [QueryCache.cacheQuery_self,Option.getD_some,ys]
    · have val:=previous p v ((prev p eq).symm.trans atp)
      simpa only [plainResidual,cells p eq] using val
  · intro p v f got decoded
    by_cases eq:p=q
    · subst p;rw [no] at decoded;cases decoded
    · exact sep p v f ((prev p eq).symm.trans got) decoded

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.open_digest
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.digest_step
