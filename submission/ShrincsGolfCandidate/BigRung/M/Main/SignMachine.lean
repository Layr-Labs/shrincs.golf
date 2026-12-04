import ShrincsGolfCandidate.BigRung.M.Main.SignPacking
import ShrincsGolfCandidate.BigRung.M.Main.SignLayers
import ShrincsGolfCandidate.BigRung.M.Main.SignHalt

namespace ShrincsGolfCandidate.BigRung.M.Main.SIGN

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open SignStart SignContracts

private theorem afterDigest (H : Hash) (sk : SecretKey) (msg : Message) (n : ℕ) (d : BitVec 256)
    (good : eval H (digestProg (SignStart.randomizer H sk msg) msg) = some (n,SignStart.fieldsOf d)) :
    let R := SignStart.randomizer H sk msg
    eval H (signF sk msg) = (eval H (layerSuffix H sk d)).map (fun ls => encodeSig frozen (signatureParts H sk R n d ls)) ∧
    qtrace H (signF sk msg) = ((randQuery sk msg :: qtrace H (digestProg R msg)) ++ qtrace H (forestSpec sk d)) ++
      qtrace H (layerSuffix H sk d) := by
  intro R
  let out (xs : Option (List Layers.Part)) : Prog (Option (Bytes SIGNATURE_BYTES)) :=
    pure (xs.map (fun ls => encodeSig frozen (signatureParts H sk R n d ls)))
  let finalPart (xs : Option (List Layers.Part)) : Prog (Option (Bytes SIGNATURE_BYTES)) := match xs with
      | none => pure none
      | some ls => pure (some (encodeSig frozen (signatureParts H sk R n d ls)))
  have val (xs) : eval H (finalPart xs) = eval H (out xs) := by cases xs <;> rfl
  have trace (xs) : qtrace H (finalPart xs) = [] := by cases xs <;> rfl
  constructor
  · change eval H (sign frozen sk msg) = _
    simp only [sign,eval_bind,eval_ask]; rw [show eval H (search _ _ _ _) = _ from good]
    simp only [eval_bind]; exact val _
  · change qtrace H (sign frozen sk msg) = _
    simp only [sign,qtrace_bind,qtrace_ask,eval_ask]; rw [show eval H (search _ _ _ _) = _ from good]
    simp only [qtrace_bind]
    change [randQuery sk msg] ++ (qtrace H (digestProg R msg) ++ (qtrace H (forestSpec sk d) ++
      (qtrace H (layerSuffix H sk d) ++ qtrace H (finalPart (eval H (layerSuffix H sk d)))))) = _
    rw [trace (eval H (layerSuffix H sk d))]; simp [List.append_assoc]

structure SignFacts (H : Hash) (sk : SecretKey) (msg : Message) : Prop where
  output : (evalWithAnswerFn H (Image.groupedSubmission.run .sign (sk,msg))).output =
    (evalWithAnswerFn H (Skeleton.Spec.program .sign (sk,msg))).map GroupedWire.pack
  trace : Skeleton.queryTrace H (Image.groupedSubmission.run .sign (sk,msg)) =
    Skeleton.queryTrace H (Skeleton.Spec.program .sign (sk,msg))
  cycles : (evalWithAnswerFn H (Image.groupedSubmission.run .sign (sk,msg))).cycles < CYCLE_LIMIT

theorem signFacts_of_trees (H : Hash) (sk : SecretKey) (msg : Message)
    (streef : StreefSpec H fb.tree sk) (stree : StreeSpec H Blocks.Sign.layers.tree sk) : SignFacts H sk msg := by
  obtain ⟨s,k₁,c₁,rs,kb₁,cb₁,p⟩ := signPrefix H sk msg
  rcases p with ⟨failed,_⟩ | ⟨n,hn,good,admit,pc,ix,inv⟩
  · obtain ⟨out,spec,trace,cycles⟩ := digestFailure H sk msg failed
    exact ⟨by rw [spec]; exact out,trace,by unfold CYCLE_LIMIT; omega⟩
  · let d := H (digestInput (SignStart.randomizer H sk msg) msg n)
    obtain ⟨v,k₂,c₂,rf,kb₂,cb₂,head,sig⟩ := signForest streef hn admit inv pc ix
    obtain ⟨w,k₃,c₃,rl,kb₃,cb₃,ls⟩ := Layers.run H sk stree (digestIndex d).toNat 0 (eval H (forestSpec sk d)).1 v (by decide) head
    change k₃ ≤ 4 * 2^32 at kb₃; change c₃ ≤ 4 * 2^33 at cb₃
    obtain ⟨sv,st⟩ := afterDigest H sk msg n d good
    have whole := (((rs.trans rf).trans rl).of_eq rfl rfl st.symm)
    rcases ls with ⟨failed,fail⟩ | ⟨parts,found,done⟩
    · obtain ⟨out,trace,cost⟩ := boundary H sk msg whole (by change k₁+k₂+k₃ < 2^36; omega) fail.fetch fail.t0
      rw [fail.a0,if_neg (by decide)] at out
      change eval H (layerSuffix H sk d) = none at failed; rw [failed] at sv
      exact ⟨out.trans (congrArg (Option.map GroupedWire.pack) sv.symm),trace,by rw [cost]; unfold CYCLE_LIMIT; omega⟩
    · have output := packedOutput hn (show eval H (layerSuffix H sk d) = some parts from found) sig done.frame
        (fun i => done.parts i (Nat.zero_le _))
      obtain ⟨t,finish,ec,sys,ret,bytes⟩ := successHalt H w done.exit.pc
      obtain ⟨out,trace,cost⟩ := boundary H sk msg ((whole.trans finish).of_eq rfl rfl (List.append_nil _))
        (by change k₁+k₂+k₃+58 < 2^36; omega) ec sys
      rw [ret,if_pos rfl,bytes,output] at out
      rw [show eval H (layerSuffix H sk d) = some parts from found] at sv
      exact ⟨out.trans (congrArg (Option.map GroupedWire.pack) sv.symm),trace,by rw [cost]; unfold CYCLE_LIMIT; omega⟩

end ShrincsGolfCandidate.BigRung.M.Main.SIGN

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SIGN.signFacts_of_trees
