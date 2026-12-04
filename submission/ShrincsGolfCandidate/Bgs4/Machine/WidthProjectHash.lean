import ShrincsGolfCandidate.Bgs4.WidthEval
import ShrincsGolfCandidate.Bgs4.WidthNativeHeader

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme Security.Circuit

/-- On circuit addresses the physical projection preserves all 255 bits except bit 128. -/
def clear (a : BitVec 256) : BitVec 256 := combineSiteAns (seedNode (nodeLo (ansNode a))) (a.extractLsb' 129 127)
def cut (q : Query) : Prop := queryTag q=TAG_CIRCUIT ∧ WidthNativeHeader.test q
instance (q : Query) : Decidable (cut q) := by
  unfold cut WidthNativeHeader.test WidthNativeHeader.branches
  dsimp only
  split <;> infer_instance
def answer (q : Query) (a : BitVec 256) : BitVec 256 := if cut q then clear a else a
def shadow (h : Hash) : Hash := fun q => answer q (h q)

theorem answer_site (s : Site) (xs : List Node) (a : BitVec 256) :
    answer (siteQuery s xs) a = WidthAction.siteReply s a := by
  simp only [answer,cut,queryTag_siteQuery,WidthNativeHeader.test_site,true_and]
  split_ifs with hp
  · simp only [clear,WidthAction.siteReply,WidthAction.node_narrow hp]
  · exact (WidthAction.siteReply_wide hp a).symm

private theorem on_prf (h : Hash) (q : Query) (hq : queryTag q=TAG_PRF) :
    shadow h q=WidthProjected.hash h q := by
  have ne : queryTag q ≠ TAG_CIRCUIT := by rw [hq]; decide
  have nw : queryTag q ≠ TAG_H_WOTS := by rw [hq]; decide
  simp only [shadow,answer,cut,ne,false_and,if_false]
  exact (WidthAction.reply_other _ ne nw _).symm

theorem agrees (h : Hash) (sk : BitVec 128) :
    AgreesOnCircuit (shadow h) sk (WidthAction.values (WidthEval.assignment h sk)) := by
  let v := WidthAction.values (WidthEval.assignment h sk)
  have old := WidthEval.agrees h sk
  refine ⟨?_,?_,?_,?_,?_⟩
  · intros; rw [on_prf _ _ (queryTag_wireBgsPrf ..)];apply old.prfBgsLo
  · intros; rw [on_prf _ _ (queryTag_wireBgsPrf ..)];apply old.prfBgsHi
  · intros; rw [on_prf _ _ (queryTag_wirePrfHt ..)];apply old.prfHtLo
  · intros; rw [on_prf _ _ (queryTag_wirePrfHt ..)];apply old.prfHtHi
  · intro s
    have frame := frame_siteQuery s ((parents s).map (labelNode v)) (List.length_map _)
    have equal : shadow h (canonicalQuery v s)=WidthProjected.hash h (canonicalQuery v s) := by
      change answer (siteQuery s _) _ = WidthAction.reply _ (siteQuery s _) _
      rw [answer_site, WidthAction.reply_frame _ frame]
    exact (congrArg ansNode equal).trans (old.site s)

theorem keygen (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn (shadow h) (keygenIdeal sk) = evalWithAnswerFn h (WidthProjected.keygen sk) := by
  rw [WidthProjected.keygen,WidthAction.eval_run]
  exact (eval_keygenIdeal_honest (agrees h _)).trans (eval_keygenIdeal_honest (WidthEval.agrees h _)).symm

theorem bit_clear (a : BitVec 256) (i : Nat) (hi : i<256) :
    (clear a).getLsbD i = if i=128 then false else a.getLsbD i := by
  simp only [clear,combineSiteAns,seedNode,nodeLo,ansNode,mkNode,BitVec.getLsbD_cast,BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb',Nat.zero_add]
  split_ifs <;> simp_all <;> omega

#print axioms keygen
#print axioms bit_clear
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
