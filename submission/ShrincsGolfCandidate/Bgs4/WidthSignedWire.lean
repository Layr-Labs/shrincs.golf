import ShrincsGolfCandidate.Bgs4.WidthReadWitness
import ShrincsGolfCandidate.Bgs4.WidthSignerNone
import ShrincsGolfCandidate.Bgs4.WidthTruePath
import ShrincsGolfCandidate.Bgs4.WidthCodecOracle
import ShrincsGolfCandidate.Bgs4.WidthReceipt
import ShrincsGolfCandidate.Bgs4.WidthTranslate
namespace ShrincsGolfCandidate.Bgs4.WidthSigner
open ShrincsGolf OracleComp OracleSpec Wire Scheme Codebook Security.Circuit
open private htMaxCtr_le_pow24 from ShrincsGolfCandidate.Bgs4.Budgets
set_option maxHeartbeats 600000

theorem live_path {h sk msg v long f gd cs cw} (H : Honest h sk msg v long f gd cs cw)
    (hag : AgreesOnCircuit (WidthProjected.hash h) (skSeedOf sk) (WidthAction.values v)) :
    let p := fields h sk msg v f gd cs cw
    WidthPublic.longPath h p D_LAYERS gd.pos.toNat
      (evalWithAnswerFn (WidthProjected.hash h) (bgsVerifyFtsM gd p.nodes)) (WidthFlags.forest gd) =
        some ((WidthAction.values v).nv topRootSite,WidthFlags.mask gd cw) := by
  apply WidthPublic.canonical_path _ _ _ hag _ _ cs cw H.words rfl
  intro l
  have hc := (evalWithAnswerFn_searchLoop_some _ _ _ _ _ _ _ (H.words l)).2.1
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by simpa only [Nat.zero_add] using hc) (htMaxCtr_le_pow24 l.val))

theorem reconstruct_honest {h sk msg v long f gd cs cw} (H : Honest h sk msg v long f gd cs cw)
    (hag : AgreesOnCircuit (WidthProjected.hash h) (skSeedOf sk) (WidthAction.values v)) :
    evalWithAnswerFn h (WidthPublic.reconstruct msg long)=WidthWire.pack (WidthFlags.mask gd cw) long := by
  let p := fields h sk msg v f gd cs cw
  obtain ⟨hp,hm,_⟩ := parsed_witness H
  rw [WidthPublic.reconstruct_when h msg long p gd hp hm,live_path H hag]
  rfl

theorem public_sign (h : Hash) (sk : SecretKey) (m : Message) :
    evalWithAnswerFn h (WidthPublic.programs .sign (sk,m)) =
      evalWithAnswerFn h (WidthTranslate.post WidthPublic.reconstruct m
        (evalWithAnswerFn h (WidthFull.projectedProgram .sign (sk,m)))) := by
  change evalWithAnswerFn h (WidthPublic.sign (sk,m)) =
    evalWithAnswerFn h (WidthTranslate.post WidthPublic.reconstruct m (evalWithAnswerFn h (WidthProjected.sign (sk,m))))
  cases e : evalWithAnswerFn h (WidthProjected.sign (sk,m)) with
  | none => exact none_of_raw h sk m e
  | some w =>
    let v := WidthEval.assignment h (skSeedOf sk)
    have hag := WidthEval.agrees h (skSeedOf sk)
    obtain ⟨f,gd,cs,cw,H⟩ := honest h sk m v w hag e
    exact H.emitted.trans (reconstruct_honest H hag).symm

theorem filtered_programs (h : Hash) (sk : SecretKey) (msg : Message) (good : WidthBudget.Filtered h sk msg) :
    ∃ (pk : PublicKey) (sig : WidthWire.Short),
      evalWithAnswerFn h (WidthPublic.programs .keygen sk)=some pk ∧
      evalWithAnswerFn h (WidthPublic.programs .sign (sk,msg))=some sig ∧
      evalWithAnswerFn h (WidthPublic.programs .verify (msg,pk,sig))=some () := by
  let v := WidthEval.assignment h (skSeedOf sk)
  have hag := WidthEval.agrees h (skSeedOf sk)
  obtain ⟨w,f,gd,cs,cw,H,packable,signed⟩ := filtered h sk msg good
  let p := fields h sk msg v f gd cs cw
  obtain ⟨hp,hm,_⟩ := parsed_witness H
  refine ⟨_,_,?_,signed,WidthPublic.verify_compressed h msg gd _ w p _ packable hp hm (live_path H hag)⟩
  change evalWithAnswerFn h (WidthProjected.run (keygenIdeal sk))=_
  rw [WidthAction.eval_run]
  exact eval_keygenIdeal_honest hag

#print axioms filtered_programs
#print axioms public_sign
end ShrincsGolfCandidate.Bgs4.WidthSigner
