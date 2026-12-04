import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftRun
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf OracleComp OracleSpec Riscv RiscvZkvm.Rv64 Rv Base Scheme Codebook WidthLift
set_option maxHeartbeats 125000
set_option maxRecDepth 10000

theorem bound_trans {α : Type} (p : OracleComp HashSpec α) (n : Nat) (h : IsTotalQueryBound p n) :
    IsTotalQueryBound (trans p) n := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure x => trivial
  | query_bind q f ih =>
    obtain ⟨positive,next⟩ := isTotalQueryBound_query_bind_iff.mp h
    apply isTotalQueryBound_query_bind_iff.mpr
    exact ⟨positive,fun raw => ih _ _ (next (WidthProject.answer q raw))⟩

theorem walk_calls {img s} {α : Type} {p : OracleComp HashSpec α} {P : Post α}
    (run : Walk img s p P) (n : Nat) (h : IsTotalQueryBound p n) :
    Walk img s p (fun u a c => P u a c ∧ c.calls≤n) := by
  induction run generalizing n with
  | done post => exact .done ⟨post,Nat.zero_le _⟩
  | block st rest ih =>
    apply Walk.block st
    exact (ih n h).conseq (fun _ _ _ hp => ⟨hp.1,by simpa only [ExecCost.add,plain,Nat.zero_add] using hp.2⟩)
  | query op tag valid arg rest ih =>
    obtain ⟨pos,next⟩ := isTotalQueryBound_query_bind_iff.mp h
    apply Walk.query op tag valid arg
    intro raw
    apply (ih raw (n-1) (next raw)).conseq
    rintro t a c ⟨post,ct⟩
    exact ⟨post,by simp only [ExecCost.add,WidthLift.hashCost];omega⟩

theorem count {img s} {α : Type} {p : OracleComp HashSpec α} {m} {P : Post α}
    (run : Run img s p m P) (n : Nat) (bound : IsTotalQueryBound p n) :
    Run img s p m (fun t a c => P t a c ∧ c.calls≤n) := by
  apply (walk_calls run n (bound_trans p n bound)).conseq
  rintro t a real ⟨⟨c,post,bd,rel⟩,h⟩
  exact ⟨c,⟨post,rel.calls ▸ h⟩,bd,rel⟩

private theorem chain_calls (p l o d i s n : Nat) (x : Node) :
    IsTotalQueryBound (bgsGuardChainM p l o d i s n x) n := by
  induction n generalizing s x with
  | zero => trivial
  | succ n ih => exact isTotalQueryBound_query_bind_iff.mpr ⟨by omega,fun _ => ih _ _⟩

private theorem climb_calls (p l o : Nat) (cw : BgsDigits) (xs : List Node)
    (hc : ∀ i : Fin 7,(cw i).val ≤ bgsCap i.val) (n d x : Nat) (rt : Node) (hd : d+n≤6) :
    IsTotalQueryBound (bgsVerifyOwnerClimbM p l o cw xs n d x rt) (9*n) := by
  induction n generalizing d x rt with
  | zero => trivial
  | succ n ih =>
    let j:= BGS_L-1-d
    have hj : j<6 := by dsimp [j,BGS_L];omega
    have hj7 : j<7 := by omega
    have hspan : BGS_L-1-d<7 := hj7
    have cap : bgsCap j≤4 := by interval_cases j <;> decide
    have digit : (cw ⟨j,hj7⟩).val≤bgsCap j := hc ⟨j,hj7⟩
    unfold bgsVerifyOwnerClimbM
    simp only [hspan,↓reduceDIte]
    apply IsTotalQueryBound.mono (isTotalQueryBound_bind (chain_calls ..) (fun _ =>
      isTotalQueryBound_bind (chain_calls ..) (fun _ => (isTotalQueryBound_query_bind_iff (n:=1+9*n)).mpr
       ⟨by omega,fun _ => (ih (d+1) _ _ (by omega)).mono (by omega)⟩)))
    change bgsCap j+((cw ⟨j,hj7⟩).val+(1+9*n))≤9*(n+1);omega

private theorem layer_calls (p l o leaf : Nat) (cw : BgsDigits) (child : Option Node) (xs : List Node)
    (hv : ∀ i : Fin 7,(cw i).val≤bgsCap i.val) :
    IsTotalQueryBound (bgsVerifyLayerM p l o leaf cw child xs) 60 := by
  unfold bgsVerifyLayerM
  apply IsTotalQueryBound.mono (isTotalQueryBound_bind (chain_calls ..) (fun _ =>
    (isTotalQueryBound_query_bind_iff (n:=55)).mpr ⟨by decide,fun _ =>
      climb_calls _ _ _ _ _ hv _ _ _ _ (by decide)⟩))
  have h : (cw ⟨6,by decide⟩).val≤5 := hv _
  omega

open private bgsVerifyLayersM_succ from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
attribute [local irreducible] bgsUnrank bgsVerifyLayerM bgsVerifyOwnerClimbM bgsGuardChainM
private theorem layers_calls (gd : GoodDigest) (nodes) (n : Nat) (child : Option Node) (hn : n≤BGS_R) :
    IsTotalQueryBound (bgsVerifyLayersM gd nodes n child) (60*n) := by
  induction n generalizing child with
  | zero => trivial
  | succ n ih =>
    rw [bgsVerifyLayersM_succ]
    simp only [show n<BGS_R by omega,↓reduceDIte]
    let rw : Fin BGS_R := ⟨n,by omega⟩
    let cw := bgsUnrank (gd.ranks rw)
    let own := if n=0 then gd.uIdx.val else if h : n-1<BGS_R then (gd.leaves ⟨n-1,h⟩).val else 0
    let leaf := (gd.leaves rw).val
    let xs := sliceNodes nodes (bgsLayerSigBase n) (BGS_L+1)
    have cap : ∀ j : Fin 7,(cw j).val≤bgsCap j.val := bgsUnrank_cap _
    have adjustment : 60 + 60*n = 60*(n+1) := by omega
    refine adjustment ▸ ?_
    exact isTotalQueryBound_bind
      (oa:=bgsVerifyLayerM gd.pos.toNat n own leaf cw child xs)
      (ob:=fun rt=>bgsVerifyLayersM gd nodes n (some rt))
      (n₁:=60) (n₂:=60*n) (layer_calls gd.pos.toNat n own leaf cw child xs cap) (fun rt=>ih (some rt) (by omega))

private theorem merkle_calls (p d i : Nat) (xs : List Node) (rt : Node) :
    IsTotalQueryBound (bgsVerifyMerkleM p d i xs rt) xs.length := by
  induction xs generalizing d i rt with
  | nil => trivial
  | cons head tail ih =>
    exact isTotalQueryBound_query_bind_iff.mpr ⟨by simp,fun _ => ih _ _ _⟩

attribute [local irreducible] bgsVerifyLayersM bgsVerifyMerkleM
theorem forest_calls (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    IsTotalQueryBound (bgsVerifyFtsM gd nodes) 486 := by
  unfold bgsVerifyFtsM
  let xs := sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U
  have length : xs.length=6 := by simp [xs,sliceNodes,BGS_U]
  have endBound (rt : Node) : IsTotalQueryBound (bgsVerifyMerkleM gd.pos.toNat 0 gd.uIdx.val xs rt) 6 := by
    rw [←length];exact merkle_calls _ _ _ _ _
  exact isTotalQueryBound_bind (oa:=bgsVerifyLayersM gd nodes BGS_R none)
    (ob:=fun rt=>bgsVerifyMerkleM gd.pos.toNat 0 gd.uIdx.val xs rt)
    (n₁:=480) (n₂:=6) (layers_calls gd nodes BGS_R none le_rfl) endBound

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
