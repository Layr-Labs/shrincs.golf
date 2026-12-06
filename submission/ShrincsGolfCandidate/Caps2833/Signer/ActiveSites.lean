import ShrincsGolfCandidate.Caps2833.Signer.PrivateSites
import ShrincsGolfCandidate.Caps2833.Signer.PoolGeometry

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.PrivateSites
open ShrincsGolf F5Caps2833 OracleSites FrameSites Frames Address Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def lowerGroups (p : Logical.Position) (l : Fin 3) : Nat :=
  leafCount (route p) l*(params (route p) l).len/512

private theorem geometry (p : Logical.Position) (l : Fin 3) : lowerGroups p l=
    match l.val with | 0=>if deep p then 44 else 46 | 1=>44 | _=>21 := by
  fin_cases l <;> by_cases hp : deep p <;>
    simp [lowerGroups,leafCount,height,params,route,deep] at * <;> split_ifs at * <;> first | rfl | omega

theorem lower_active (p : Logical.Position) (l : Fin 3) (group : Nat) (hg : group<lowerGroups p l) :
    (l.castLE (by decide : 3≤5),(physical p (l.castLE (by decide))).1,group)∈Set.range locate := by
  rw [geometry] at hg
  let b:=if deep p then 44 else 46
  fin_cases l
  · have a:group<b:=hg
    have bm:b≤46:=by unfold b;split <;> decide
    refine ⟨(p,⟨12+group,by omega⟩),?_⟩
    simp [locate,cover,b] at *
    split_ifs at * <;> simp_all <;> omega
  · have a:group<44:=hg
    have bm:b≤46:=by unfold b;split <;> decide
    refine ⟨(p,⟨12+b+group,by omega⟩),?_⟩
    simp [locate,cover,b] at *
    split_ifs at * <;> simp_all <;> omega
  · have a:group<21:=hg
    have bm:b≤46:=by unfold b;split <;> decide
    refine ⟨(p,⟨56+b+group,by omega⟩),?_⟩
    simp [locate,cover,b] at *
    split_ifs at * <;> simp_all <;> omega

theorem guard_active (p : Logical.Position) (row g : Nat)
    (bounds : row=5 ∧ g<8 ∨ row=11 ∧ g<4) :
    ((if row=5 then 3 else 4 : Fin 5),flat p,g)∈Set.range locate := by
  rcases bounds with ⟨rfl,h⟩|⟨rfl,h⟩
  · refine ⟨(p,⟨g,by omega⟩),?_⟩
    simp [locate,cover,h]
  · refine ⟨(p,⟨8+g,by omega⟩),?_⟩
    simp [locate,cover,show ¬8+g<8 by omega,show 8+g<12 by omega]

/-- Every word in a real WOTS tree's tape belongs to the single global secret packet table. -/
theorem valid_wots (sk : SecretKey) (p : Logical.Position) (l : Fin 4) (j : Nat) (h : j<tapeLength (route p) l) :
    ∃ x : Point, query (seed sk) x=Logical.privateQuery sk 45 l (treeId p l) j := by
  by_cases top:l.val=3
  · have hl:l=3:=Fin.ext top
    subst l
    have hi:j<3270:=h
    let x:=topBlocks.symm ⟨j,hi⟩
    refine ⟨.inr x,?_⟩
    simpa [x,treeId,physical] using wots_top sk x
  · let k : Fin 3:=⟨l.val,by have:=l.isLt;omega⟩
    have kk : k.castLE (by decide : 3≤4)=l:=Fin.ext rfl
    have hs : j<258*lowerGroups p k:=by simpa only [tapeLength,if_neg top,lowerGroups,k] using h
    let g:=j/258
    have hg:g<lowerGroups p k:=by unfold g;omega
    let a : Active := ⟨(k.castLE (by decide : 3≤5),(physical p l).1,g),by
      rw [←kk];exact lower_active p k _ hg⟩
    let z : Fin 258:=⟨j%258,Nat.mod_lt _ (by decide)⟩
    refine ⟨.inl (a,z),?_⟩
    have q:=wots_lower sk a k rfl z
    have n : 258*g+z.val=j:=by dsimp [z,g];omega
    simpa only [a,k,treeId,n] using q

theorem valid_guard (sk : SecretKey) (p : Logical.Position) (row g : Nat) (j : Fin 258)
    (bounds : row=5 ∧ g<8 ∨ row=11 ∧ g<4) : ∃ x : Point,
    query (seed sk) x=Forest.privateQuery sk (flat p) row (258*g+j.val) := by
  let a : Active:=⟨((if row=5 then 3 else 4 : Fin 5),flat p,g),guard_active p row g bounds⟩
  have k : (a.val.1=3 ∧ row=5) ∨ (a.val.1=4 ∧ row=11) := by
    rcases bounds with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [a]
  exact ⟨.inl (a,j),guard_lower sk a row k j⟩

#print axioms valid_wots
#print axioms valid_guard
end ShrincsGolfCandidate.Caps2833.Signer.PrivateSites
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.PrivateSites
open ShrincsGolf F5Caps2833 OracleSites FrameSites Frames Address Logical PacketLaw
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def pointAt : (p : Packet)→Fin (PacketLaw.blocks (shape p))→Point
 | .inl a,j=>.inl (a,j)
 | .inr (.inl (.inl g)),j=>.inr (.inl (.inl (g,j)))
 | .inr (.inl (.inr ())),j=>.inr (.inl (.inr j))
 | .inr (.inr (.inl g)),j=>.inr (.inr (.inl (g,j)))
 | .inr (.inr (.inr ())),j=>.inr (.inr (.inr j))

theorem regroup_at (f : Point→OracleSites.Digest) (p : Packet) (j : Fin (PacketLaw.blocks (shape p))) :
    regroup f p j=f (pointAt p j) := by
  rcases p with _|((_|⟨⟩)|(_|⟨⟩)) <;>rfl

def GroupAt (l tree : Nat) (loc : Location) (p : Packet) : Prop :=
  group (shape p)=loc.size ∧ loc.slot<group (shape p) ∧
  ∀ (sk : SecretKey) (j : Fin (PacketLaw.blocks (shape p))),
    OracleSites.query (seed sk) (pointAt p j)=Logical.privateQuery sk 45 l tree (loc.first+j.val)

private theorem deep_full_group (v : Nat) (hv:v<2560) :
    ∃P,GroupAt 3 0 ⟨258*(v/512),512,v%512⟩ P := by
  let g:Fin 5:=⟨v/512,by omega⟩
  refine ⟨.inr (.inl (.inl g)),rfl,Nat.mod_lt _ (by decide),?_⟩
  intro sk j
  refine (wots_top sk (.inl (.inl (g,j)))).trans (congrArg (Logical.privateQuery sk 45 3 0) ?_)
  exact (Frames.deep_full g j).trans (by simp only [g,Nat.mul_comm])

private theorem deep_last_group (v : Nat) (hv:2560≤v) (upper:v<2604) :
    ∃P,GroupAt 3 0 ⟨1290,44,v-2560⟩ P := by
  refine ⟨.inr (.inl (.inr ())),rfl,show v-2560<44 by omega,?_⟩
  intro sk j
  refine (wots_top sk (.inl (.inr j))).trans (congrArg (Logical.privateQuery sk 45 3 0) ?_)
  exact (Frames.deep_last j).trans (by rfl)

private theorem short_full_group (v : Nat) (hv:v<3584) :
    ∃P,GroupAt 3 0 ⟨1314+258*(v/512),512,v%512⟩ P := by
  let g:Fin 7:=⟨v/512,by omega⟩
  refine ⟨.inr (.inr (.inl g)),rfl,Nat.mod_lt _ (by decide),?_⟩
  intro sk j
  refine (wots_top sk (.inr (.inl (g,j)))).trans (congrArg (Logical.privateQuery sk 45 3 0) ?_)
  exact (Frames.short_full g j).trans (by simp only [g,Nat.mul_comm])

private theorem short_last_group (v : Nat) (hv:3584≤v) (upper:v<3880) :
    ∃P,GroupAt 3 0 ⟨3120,296,v-3584⟩ P := by
  refine ⟨.inr (.inr (.inr ())),rfl,show v-3584<296 by omega,?_⟩
  intro sk j
  refine (wots_top sk (.inr (.inr j))).trans (congrArg (Logical.privateQuery sk 45 3 0) ?_)
  exact (Frames.short_last j).trans (by rfl)

theorem grouping (p : Logical.Position) (l : Fin 4) (lf c : Nat)
    (lfOk:lf<leafCount (route p) l) (cOk:c<(params (leafRoute (route p) l lf) l).len) :
    ∃P,GroupAt l (treeId p l) (startLocation (leafRoute (route p) l lf) l lf c) P := by
  by_cases top:l.val=3
  · have hl:l=3:=Fin.ext top
    subst l
    have T : treeId p 3=0:=rfl
    rw [T]
    change ∃P,GroupAt 3 0 (startLocation (leafRoute (route p) 3 lf) 3 lf c) P
    have leafBound:lf<318:=lfOk
    by_cases deep:lf<124
    · have cBound:c<21:=by simpa [params,leafRoute,show ¬124≤lf by omega] using cOk
      by_cases good:lf*21+c<2560
      · simpa only [startLocation,if_true,if_pos rfl,if_pos deep,if_pos good] using deep_full_group _ good
      · simpa only [startLocation,if_true,if_pos rfl,if_pos deep,if_neg good] using deep_last_group _ (by omega) (by omega)
    · have cBound:c<20:=by simpa [params,leafRoute,show 124≤lf by omega] using cOk
      by_cases good:(lf-124)*20+c<3584
      · simpa only [startLocation,if_true,if_pos rfl,if_neg deep,if_pos good] using short_full_group _ good
      · simpa only [startLocation,if_true,if_pos rfl,if_neg deep,if_neg good] using short_last_group _ (by omega) (by omega)
  · let k : Fin 3:=⟨l.val,by have:=l.isLt;omega⟩
    have kk:k.castLE (by decide : 3≤4)=l:=Fin.ext rfl
    let v:=lf*(params (route p) l).len+c
    have inside:=loc_fits (route p) l lf c lfOk cOk
    have hv:v/512<lowerGroups p k:=by
      simp only [startLocation,if_neg top,leafRoute,tapeLength,PacketModel.lowWords,PacketModel.highWords,if_true] at inside
      dsimp [v,lowerGroups,k] at *;omega
    let z : Active:=⟨(k.castLE (by decide : 3≤5),(physical p l).1,v/512),by
      rw [←kk];exact lower_active p k _ hv⟩
    refine ⟨.inl z,?_,?_,?_⟩
    · simp [shape,group,startLocation,top]
    · simpa only [shape,group,startLocation,if_neg top] using (Nat.mod_lt (lf*(params (leafRoute (route p) l lf) l).len+c) (by decide : 0<512))
    · intro sk j
      simpa only [pointAt,startLocation,if_neg top,leafRoute,treeId,v,k,z] using wots_lower sk z k rfl j

theorem guard_grouping (d : Forest.Decoded) (r : Fin 12) (g : Nat)
    (bounds : r.val=5 ∧ g<8 ∨ r.val=11 ∧ g<4) :
    ∃P : Packet,shape P=.full ∧ ∀ (sk : SecretKey) (j : Fin (PacketLaw.blocks (shape P))),
      OracleSites.query (seed sk) (pointAt P j)=Forest.privateQuery sk (flat d.position) r.val (258*g+j.val) := by
  let a:Active:=⟨((if r.val=5 then 3 else 4 : Fin 5),flat d.position,g),guard_active d.position r.val g bounds⟩
  have k:(a.val.1=3 ∧ r.val=5) ∨ (a.val.1=4 ∧ r.val=11) := by
    rcases bounds with ⟨eq,_⟩|⟨eq,_⟩ <;> simp [a,eq]
  exact ⟨.inl a,rfl,fun sk j=>guard_lower sk a r.val k j⟩

#print axioms grouping
#print axioms guard_grouping
#print axioms regroup_at
end ShrincsGolfCandidate.Caps2833.Signer.PrivateSites
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

def gathered (h : Hash) (sk : SecretKey) (r : Bool) (l tree : Nat) :=
  List.ofFn (fun lf : Fin (leafCount r l) =>
    evalWithAnswerFn h (leafProgram (startsFrom (tapeFor h sk r l tree)) r l tree lf))

theorem gathered_raw (h : Hash) (sk : SecretKey) (r : Bool) (l : Fin 4) (tree i : Nat)
    (hi : i<leafCount r l) :
    (((gathered h sk r l tree)[i]?).getD default).raw = leafFull h (start h sk) r l tree i := by
  simpa [gathered,List.getElem?_ofFn,hi] using leaf_eval h sk r l tree i hi

theorem reach (h : Hash) (sk : SecretKey) (r : Bool) (l : Fin 4) (tree d i : Nat) (hd : d≤height r l)
    (live : Live r l d i) :
    evalWithAnswerFn h (rowsProgram r l tree (gathered h sk r l tree) (height r l)) d i =
      treeRow h (start h sk) r l tree d i :=
  eval_rows h (start h sk) r l tree _ (gathered_raw h sk r l tree) _ (by omega) d i hd live

theorem live_root (r : Bool) (l : Fin 4) : Live r l (height r l) 0 := by
  unfold Live
  cases r <;> fin_cases l <;> decide +kernel

theorem root_eval (h : Hash) (sk : SecretKey) (r : Bool) (l : Fin 4) (tree : Nat) (sel : Option Nat) :
    (evalWithAnswerFn h (treeProgram sk r l tree sel)).root = treeRoot h sk r l tree := by
  cases sel <;> simp only [treeProgram,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure]
  all_goals exact reach _ _ _ _ _ _ _ (by omega) (live_root ..)

theorem keygen_eval (h : Hash) (sk : SecretKey) :
    BitVec.ofNat 128 (project 112 (evalWithAnswerFn h (treeProgram sk false 3 0 none)).root) = keygen h sk :=
  congrArg (fun raw => BitVec.ofNat 128 (project 112 raw)) (root_eval h sk false 3 0 none)

theorem live_up (r : Bool) (l d i : Nat) (hd : d<height r l) (hv : Live r l d i) :
    Live r l d (if i%2=0 then i+1 else i-1) ∧ Live r l (d+1) (i/2) := by
  have powEq : 2^(height r l-d) = 2^(height r l-(d+1))*2 := by
    rw [show height r l-d = (height r l-(d+1))+1 by omega,pow_succ]
  by_cases sp : l=3 ∧ d=0
  · rcases sp with ⟨rfl,rfl⟩
    simp [Live,height] at *; split <;> omega
  · simp [Live,sp] at *
    split <;> omega

theorem siblings_congr (r : Bool) (l : Nat) (x y : Rows)
    (he : ∀ d i, d≤height r l → Live r l d i → x d i = y d i)
    (n d i : Nat) (hd : d+n≤height r l) (hv : Live r l d i) : siblings x n d i = siblings y n d i := by
  induction n generalizing d i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨ls,lp⟩:=live_up r l d i (by omega) hv
    simp only [siblings,he _ _ (by omega) ls,ih _ _ (by omega) lp]

theorem selected_live (p : Position) (l : Fin 4) :
    Live (route p) l (firstLevel p l) (pathIndex p l) := by
  by_cases ht : l.val=3
  · have el : l=3 := Fin.ext ht
    subst l
    have limit:=p.1.isLt
    by_cases deep : p.1.val<124
    · simp [Live,firstLevel,pathIndex,route,leafId,Address.physical,show ¬124≤p.1.val by omega] at *
      omega
    · simp [Live,firstLevel,pathIndex,route,height,show 124≤p.1.val by omega] at *
      omega
  · simpa [Live,firstLevel,height,ht] using pathIndex_lt p l

theorem selected_lf_lt (p : Position) (l : Fin 4) : leafId p l < leafCount (route p) l := by
  by_cases ht : l.val=3
  · have el : l=3 := Fin.ext ht
    subst l
    simpa [leafCount,leafId,Address.physical] using p.1.isLt
  · simpa [leafCount,height,pathIndex,ht] using pathIndex_lt p l

theorem selected_depth (p : Position) (l : Fin 4) :
    height (route p) l - firstLevel p l = (params (route p) l).height := by
  by_cases ht : l.val=3
  · have el : l=3 := Fin.ext ht
    subst l
    cases er : route p <;> simp [firstLevel,height,er,params]
  · simp [firstLevel,height,ht]

theorem selected_first (p : Position) (l : Fin 4) :
    (l.val=3 ∧ 124 ≤ leafId p l) ↔ (l.val=3 ∧ route p=true) := by
  by_cases ht : l.val=3
  · have el : l=3 := Fin.ext ht
    subst l
    simp [leafId,Address.physical,route]
  · simp [ht]

theorem auth_eval (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) :
    (evalWithAnswerFn h (treeProgram sk (route p) l (treeId p l) (some (leafId p l)))).auth =
      authWith h (start h sk) p l := by
  simp only [treeProgram,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure,selected_first]
  change siblings _ (height (route p) l-firstLevel p l) (firstLevel p l)
    (if l.val=3 ∧ route p=true then leafId p l-62 else leafId p l) = _
  have ei : (if l.val=3 ∧ route p=true then leafId p l-62 else leafId p l)=pathIndex p l := by
    by_cases ht : l.val=3
    · have el : l=3 := Fin.ext ht
      subst l
      simp [pathIndex,leafId,Address.physical]
    · simp [pathIndex,ht]
  unfold authWith
  rw [ei,← selected_depth p l]
  refine siblings_congr (route p) l _ _ (reach h sk (route p) l (treeId p l)) _ _ _ ?_ (selected_live p l)
  have := selected_depth p l
  unfold firstLevel height
  split_ifs <;> omega

theorem captured_eval (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4)
    (c : Fin (params (route p) l).len) (d : Nat) (hd : d≤(params (route p) l).cap c) :
    ((evalWithAnswerFn h (treeProgram sk (route p) l (treeId p l) (some (leafId p l)))).paths[c.val]?).bind
      (fun a => a[d]?) =
      some (HonestLayer.chain (step h l (treeId p l) (leafId p l) c) 0 d
        (start h sk (route p) l (treeId p l) (leafId p l) c)) := by
  let lf:=leafId p l
  let r:=route p
  let tr:=treeId p l
  have hc : c.val < (params (leafRoute r l lf) l).len := by
    simpa [r,lf,leafClass] using c.isLt
  have hd' : d ≤ (params (leafRoute r l lf) l).cap c := by simpa [r,lf,leafClass] using hd
  have eq:=leaf_path h sk r l tr lf ⟨c.val,hc⟩ d (selected_lf_lt p l) hd'
  simp only [treeProgram,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure]
  simp only [List.getElem?_ofFn,selected_lf_lt p l,↓reduceDIte,Option.getD_some]
  simpa only [r,lf,tr,leafClass,tapeFor] using eq

#print axioms captured_eval
#print axioms keygen_eval
#print axioms auth_eval
end ShrincsGolfCandidate.Caps2833.Signer
end
end
