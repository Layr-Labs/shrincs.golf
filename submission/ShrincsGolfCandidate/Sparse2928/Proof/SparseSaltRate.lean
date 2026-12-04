/- Adapted from the public selective-salt proof of the 2,940-byte V3 entry (792bdbac):
   the gate probability, the salt-guess probability and their product. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseAdvanceBase
import ShrincsGolfCandidate.Sparse2928.Proof.SparseGateBridge

namespace ShrincsGolfCandidate.V3.SparseSalt
open ShrincsGolf Requests SparseAdvance OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 512
set_option backward.isDefEq.respectTransparency false

noncomputable abbrev saltRisk : ENNReal := ((2:ENNReal)^112)⁻¹
noncomputable def gateRate : ENNReal := (_root_.Sparse2928.acceptCountF:ENNReal)/(2:ENNReal)^256

theorem gate_model (a:BitVec 256) : gate a=_root_.Sparse2928.hmsgAccept a := by
  simpa only [gate,Sparse2928.SampleTape.decode,Sparse2928.DigestGate.read,Option.isSome_map] using
    _root_.Sparse2928.gate_agrees a

theorem gate_probability : Pr[fun a:BitVec 256=>gate a=true | ($ᵗ BitVec 256)]=gateRate := by
  simp only [gate_model]
  rw [probEvent_uniformSample,_root_.Sparse2928.digest_card]
  norm_num [gateRate]

theorem charge_fits : gateRate*saltRisk ≤ BlindCore.risk := by
  have numeric:_root_.Sparse2928.acceptCountF ≤ 2^240 := by decide
  have bound:(_root_.Sparse2928.acceptCountF:ENNReal) ≤ (2:ENNReal)^240 := by exact_mod_cast numeric
  have pos:(2:ENNReal)^240≠0:=pow_ne_zero _ (by norm_num)
  have finite:(2:ENNReal)^240≠⊤:=ENNReal.pow_ne_top (by norm_num)
  have hi:(2:ENNReal)^16≠0:=pow_ne_zero _ (by norm_num)
  have ht:(2:ENNReal)^112≠0:=pow_ne_zero _ (by norm_num)
  calc
    _ ≤ ((2:ENNReal)^240 / (2:ENNReal)^256)*saltRisk :=
      mul_le_mul' (mul_le_mul' bound le_rfl) le_rfl
    _ = _ := by
      rw [show (256:Nat)=240+16 by decide,pow_add,div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl pos) (Or.inr hi),←mul_assoc,
        ENNReal.mul_inv_cancel pos finite,one_mul]
      change _=((2:ENNReal)^(16+112:Nat))⁻¹
      rw [pow_add,ENNReal.mul_inv (Or.inl hi) (Or.inr ht)]

theorem uniform_salt (target:Salt) : Pr[fun a:BitVec 256=>saltOf a=target | ($ᵗ BitVec 256)]=saltRisk := by
  unfold saltOf
  rw [←probOutput_map,probOutput_def,BlindCore.uniform_split_low 112 144]
  change Pr[= target | ($ᵗ BitVec 112)]=saltRisk
  norm_num [probOutput_uniformSample,saltRisk]

def readSalt (n:Node):Salt:=n.2.extractLsb' 0 48 ++ n.1

theorem readSalt_node (r:Salt):readSalt (nodeOfSalt r)=r:=by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low:i<64
  · simp only [readSalt,nodeOfSalt,BitVec.getLsbD_append,low,if_true,BitVec.getLsbD_extractLsb',
      decide_true,Bool.true_and,Nat.zero_add]
  · simp only [readSalt,nodeOfSalt,BitVec.getLsbD_append,low,if_false,BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend,BitVec.getLsbD_setWidth,show i-64<48 by omega,show i-64<64 by omega,
      decide_true,Bool.true_and,Nat.zero_add,show 64+(i-64)=i by omega]

theorem actual_salt (x:BitVec 256):saltNode x=nodeOfSalt (saltOf x):=by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq;intro i hi
    simp (discharger:=omega) only [saltNode,loNode,nodeOfSalt,saltOf,BitVec.getLsbD_extractLsb',hi,
      Nat.zero_add,show i<112 by omega,decide_true,Bool.true_and]
  · apply BitVec.eq_of_getLsbD_eq;intro i hi
    by_cases low:i<48
    · simp (discharger:=omega) only [saltNode,loNode,nodeOfSalt,saltOf,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
        hi,low,show 16+i<64 by omega,show ¬(16+i<16) by omega,show 16+i-16=i by omega,
        show 64+i<112 by omega,decide_true,decide_false,Bool.not_false,Bool.true_and,Nat.zero_add]
    · simp (discharger:=omega) only [saltNode,loNode,nodeOfSalt,saltOf,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
        hi,low,show ¬(16+i<64) by omega,show ¬(64+i<112) by omega,
        decide_true,decide_false,Bool.false_and,Bool.true_and]

/-- All counters at a raw digest query share the same salt guess, read from the query's nonce field. -/
theorem salt_guess (q:Query) (msg:Message) :
    Pr[fun x:BitVec 256=>Matches msg (nodeOfSalt (saltOf x)) q | ($ᵗ BitVec 256)]≤saltRisk := by
  apply (probEvent_mono (q:=fun x=>saltOf x=
    readSalt (Spec.unpackNode16 (Sparse2928.UpperSecurity.payloadPair q 1))) ?_).trans (uniform_salt _).le
  intro x _ hit
  obtain ⟨c,rfl⟩:=hit
  rw [wireDigest,Sparse2928.UpperSecurity.digest_payload,Spec.unpackNode16_packNode16,readSalt_node]

theorem salt_trace (qs:List Query) (m:Message):
    Pr[fun x:BitVec 256=>∃ q∈qs,Matches m (nodeOfSalt (saltOf x)) q | ($ᵗ BitVec 256)] ≤
      qs.length*saltRisk := by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    simp only [List.mem_cons,exists_eq_or_imp,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm]
    exact (probEvent_or_le _ _ _).trans (add_le_add (salt_guess q m) ih)

end ShrincsGolfCandidate.V3.SparseSalt
#print axioms ShrincsGolfCandidate.V3.SparseSalt.charge_fits
#print axioms ShrincsGolfCandidate.V3.SparseSalt.salt_trace
