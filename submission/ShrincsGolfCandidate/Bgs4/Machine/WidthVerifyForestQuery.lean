import ShrincsGolfCandidate.Bgs4.Machine.WidthForestLayerQuery
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
import ShrincsGolfCandidate.Bgs4.Machine.WidthGateRun
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftRun
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthForestQuery
open ShrincsGolf OracleComp OracleSpec Security.Circuit Scheme Wire Budgets Codebook
open private bgsVerifyLayersM_succ from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
set_option maxHeartbeats 500000
attribute [local irreducible] Budgets.OnlyQueries Scheme.bgsVerifyLayerM Scheme.bgsVerifyLayersM Scheme.bgsVerifyMerkleM Codebook.bgsUnrank
open private div_pow_lt from ShrincsGolfCandidate.Bgs4.Security.Circuit
abbrev CompatibleQ (q : Query) := ∀ a,WidthProject.answer q a=WidthAction.reply WidthProjected.wots q a
def LayerOK : Prop := ∀ (pos : Fin (2^H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T) (cw : BgsDigits),
  (∀ j : Fin 7,(cw j).val≤bgsCap j.val) → ∀ (child : Option Node),
  (¬ s.val+1<BGS_R → child=none) → (s.val+1<BGS_R → ∃ cr,child=some cr) → ∀ (xs : List Node),
  OnlyQueries CompatibleQ (bgsVerifyLayerM pos s owner leaf cw child xs)

theorem layers (layerOK : LayerOK) (gd : GoodDigest) (nodes : Fin TOTAL_NODES→Node) :
    ∀ rem (child : Option Node), rem≤BGS_R → (rem=BGS_R → child=none) →
      (rem<BGS_R → ∃ r, child=some r) → OnlyQueries CompatibleQ (bgsVerifyLayersM gd nodes rem child) := by
  intro rem
  induction rem with
  | zero => intro cr _ _ _;rw [bgsVerifyLayersM];exact onlyQueries_pure ..
  | succ rem ih =>
    intro child r noneH someH
    have hi : rem<BGS_R := by omega
    have hip : rem-1<BGS_R := by omega
    rw [bgsVerifyLayersM_succ]
    simp only [dif_pos hi,dif_pos hip]
    let j : Fin BGS_R := ⟨rem,hi⟩
    let own : Fin BGS_T := if rem=0 then gd.uIdx else gd.leaves ⟨rem-1,hip⟩
    have ho : own.val=(if rem=0 then gd.uIdx.val else (gd.leaves ⟨rem-1,hip⟩).val) := by
      by_cases a : rem=0 <;> simp [own,a]
    rw [←ho]
    let xs:=sliceNodes nodes (bgsLayerSigBase rem) (BGS_L+1)
    apply @onlyQueries_bind CompatibleQ Node Node (bgsVerifyLayerM gd.pos.toNat rem own.val (gd.leaves j).val
      (bgsUnrank (gd.ranks j)) child xs) (fun a=>bgsVerifyLayersM gd nodes rem (some a))
    · exact layerOK ⟨gd.pos.toNat,gd.pos.isLt⟩ j own (gd.leaves j) (bgsUnrank (gd.ranks j))
        (bgsUnrank_cap (gd.ranks j)) child (fun h=>noneH (by change ¬rem+1<BGS_R at h;omega)) someH xs
    · intro a;exact ih (some a) (by omega) (by omega) (fun _ => ⟨a,rfl⟩)

theorem merkle (pos : Fin (2^H_TOTAL)) :
    ∀ (xs : List Node) (h i : Nat) (cur : Node), h+xs.length≤BGS_U → i<2^(BGS_U-h) →
      OnlyQueries CompatibleQ (bgsVerifyMerkleM pos h i xs cur) := by
  intro xs
  induction xs with
  | nil => intro h idx cur _ _;rw [bgsVerifyMerkleM];exact onlyQueries_pure ..
  | cons x xs ih =>
    intro h i cur len idx
    simp only [List.length_cons] at len
    have hh : h<BGS_U := by omega
    have idx' : i/2<2^(BGS_U-(h+1)) := by
      have a := div_pow_lt idx (by omega : 1≤BGS_U-h)
      simpa only [Nat.pow_one,show BGS_U-h-1=BGS_U-(h+1) by omega] using a
    let site : Site := .bgsMerkle pos ⟨h,hh⟩ ⟨i/2,by rwa [show BGS_U-1-h=BGS_U-(h+1) by omega]⟩
    let left := if i%2=0 then cur else x
    let right := if i%2=0 then x else cur
    rw [bgsVerifyMerkleM]
    apply onlyQueries_bind (onlyQueries_hQuery _ _ |>.2 ?_) (fun a=>ih (h+1) (i/2) _ (by omega) idx')
    exact WidthHooks.answer_frame _ (frame_siteQuery site [left,right] rfl)

theorem trans_forest_of (layerOK : LayerOK) (gd : GoodDigest) (nodes : Fin TOTAL_NODES→Node) :
    WidthLift.trans (bgsVerifyFtsM gd nodes)=WidthProjected.run (bgsVerifyFtsM gd nodes) := by
  apply WidthLift.trans_typed
  unfold bgsVerifyFtsM
  apply @onlyQueries_bind CompatibleQ Node Node (bgsVerifyLayersM gd nodes BGS_R none)
    (fun root=>bgsVerifyMerkleM gd.pos.toNat 0 gd.uIdx.val (sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U) root)
  · exact layers layerOK gd nodes BGS_R none le_rfl (fun _=>rfl) (by omega)
  intro root
  exact merkle ⟨gd.pos.toNat,gd.pos.isLt⟩ _ 0 gd.uIdx.val root (by simp [sliceNodes]) gd.uIdx.isLt
theorem trans_forest (gd : GoodDigest) (nodes : Fin TOTAL_NODES→Node) :
    WidthLift.trans (bgsVerifyFtsM gd nodes)=WidthProjected.run (bgsVerifyFtsM gd nodes) :=
  trans_forest_of layer gd nodes
#print axioms trans_forest
end ShrincsGolfCandidate.Bgs4.Machine.WidthForestQuery
