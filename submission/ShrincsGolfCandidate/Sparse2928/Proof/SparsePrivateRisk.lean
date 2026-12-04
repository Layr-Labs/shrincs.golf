import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperRawWord

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
open scoped ENNReal
set_option maxHeartbeats 800000
set_option maxRecDepth 8400

def payloadPair (q : Query) (j : Nat) : BitVec 128 := readWord q (j+1) ++ readWord q j

theorem pair_one (a b c d e f g h : Word) : payloadPair (qBlock1 a b c d e f g h) 1=c++b := by
  have e1:=block_read a b c d e f g h (1 : Fin 8)
  have e2:=block_read a b c d e f g h (2 : Fin 8)
  exact congrArg₂ BitVec.append e2 e1
theorem pair_two (a b c d e f g h : Word) : payloadPair (qBlock1 a b c d e f g h) 2=d++c := by
  have e2:=block_read a b c d e f g h (2 : Fin 8)
  have e3:=block_read a b c d e f g h (3 : Fin 8)
  exact congrArg₂ BitVec.append e3 e2

theorem seed_payload (sk : SecretKey) (kind l i j : Nat) (t : Word) :
    payloadPair (Frames.seedRequest (Frames.seed sk) kind l i j t) 2=sk.extractLsb' 128 128 := by
  unfold Frames.seedRequest
  rw [pair_two]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [Frames.seed,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and]
  split <;> rename_i hc
  · simp [hc]
  · simp [show k-64<64 by omega,show 192+(k-64)=128+k by omega]

theorem low_pair (x : BitVec 128) : x.extractLsb' 64 64 ++ x.extractLsb' 0 64=x :=
  (V3.BlindCore.splitWord 64 64).left_inv x

theorem salt_payload (key : BitVec 128) (m : Message) :
    payloadPair (_root_.Sparse2928.saltQ key m) 1=key := (pair_one ..).trans (low_pair key)

theorem digest_payload (nonce : BitVec 128) (m : Message) (c : Nat) :
    payloadPair (_root_.Sparse2928.digestQ c nonce m) 1=nonce := (pair_one ..).trans (low_pair nonce)

def SecretHit (sk : SecretKey) (q : Query) : Prop :=
  (_root_.Sparse2928.tag q=1 ∧ sk.extractLsb' 128 128=payloadPair q 2) ∨
  (_root_.Sparse2928.tag q=2 ∧ sk.extractLsb' 0 128=payloadPair q 1)

theorem seed_guess_hit (sk : SecretKey) (kind l i j : Nat) (t : Word) :
    SecretHit sk (Frames.seedRequest (Frames.seed sk) kind l i j t) := by
  left
  refine ⟨?_,(seed_payload sk kind l i j t).symm⟩
  simp only [_root_.Sparse2928.tag,Frames.seedRequest,word0Of_qBlock1,header_tag]

theorem salt_guess_hit (sk : SecretKey) (m : Message) :
    SecretHit sk (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m) := by
  right
  refine ⟨?_,(salt_payload _ _).symm⟩
  simp only [_root_.Sparse2928.tag,_root_.Sparse2928.saltQ,word0Of_qBlock1];decide

noncomputable def privateRate (q : Query) : ENNReal :=
  if _root_.Sparse2928.tag q=1 ∨ _root_.Sparse2928.tag q=2 then V3.BlindCore.risk else 0

theorem raw_key_guess (q : Query) :
    Pr[fun sk : SecretKey=>SecretHit sk q | ($ᵗ SecretKey)] ≤ privateRate q := by
  by_cases seed:_root_.Sparse2928.tag q=1
  · rw [privateRate,if_pos (Or.inl seed)]
    apply (probEvent_mono (fun sk _ yes=>?_)).trans (V3.BlindCore.uniform_high_answer (payloadPair q 2)).le
    rcases yes with ⟨_,v⟩|⟨two,_⟩
    · exact v
    · omega
  · by_cases salt:_root_.Sparse2928.tag q=2
    · rw [privateRate,if_pos (Or.inr salt)]
      apply (probEvent_mono (fun sk _ yes=>?_)).trans (V3.BlindCore.uniform_low_answer (payloadPair q 1)).le
      rcases yes with ⟨one,_⟩|⟨_,v⟩
      · contradiction
      · exact v
    · have miss (sk : SecretKey) : ¬SecretHit sk q:=by rintro (⟨hit,_⟩|⟨hit,_⟩) <;> contradiction
      simp [privateRate,miss,seed,salt]

def AdvanceHit (m : Message) (nonce : BitVec 128) (q : Query) : Prop :=
  ∃ c,_root_.Sparse2928.digestQ c nonce m=q

noncomputable def advanceRate (q : Query) : ENNReal :=
  if _root_.Sparse2928.tag q=3 then V3.BlindCore.risk else 0
noncomputable def wordRate (q : Query) : ENNReal :=
  if _root_.Sparse2928.tag q=4 then V3.BlindCore.risk else 0
noncomputable def circuitRate (q : Query) : ENNReal :=
  if _root_.Sparse2928.tag q=0 then V3.BlindCore.risk+V3.BlindCore.unitRisk else 0

theorem advance_guess (q : Query) (m : Message) :
    Pr[fun y : BitVec 256=>AdvanceHit m (y.extractLsb' 0 128) q | ($ᵗ BitVec 256)]≤advanceRate q := by
  by_cases yes:_root_.Sparse2928.tag q=3
  · rw [advanceRate,if_pos yes]
    apply (probEvent_mono (fun y _ hit=>?_)).trans (V3.BlindCore.uniform_low_answer (payloadPair q 1)).le
    obtain ⟨c,rfl⟩:=hit;exact (digest_payload _ _ c).symm
  · have miss (x : BitVec 256) : ¬AdvanceHit m (x.extractLsb' 0 128) q:=by
      rintro ⟨c,rfl⟩
      exact yes (_root_.Sparse2928.digest_domain ..)
    simp [advanceRate,miss,yes]

theorem rates_per_query (q : Query) : privateRate q+advanceRate q+wordRate q+circuitRate q≤
    V3.BlindCore.risk+V3.BlindCore.unitRisk := by
  unfold privateRate advanceRate wordRate circuitRate
  split_ifs <;> first | omega | simp_all

theorem rates_on_trace (qs : List Query) :
    (qs.map privateRate).sum+(qs.map advanceRate).sum+(qs.map wordRate).sum+(qs.map circuitRate).sum≤
      (qs.length : ENNReal)*(V3.BlindCore.risk+V3.BlindCore.unitRisk) := by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    calc
      _ = (privateRate q+advanceRate q+wordRate q+circuitRate q)+
        ((qs.map privateRate).sum+(qs.map advanceRate).sum+(qs.map wordRate).sum+(qs.map circuitRate).sum):=by ac_rfl
      _ ≤ _:=by rw [add_comm ((qs.length : ENNReal)*_)];exact add_le_add (rates_per_query q) ih

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.raw_key_guess
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.rates_on_trace
