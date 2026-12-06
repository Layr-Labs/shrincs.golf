import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Pool
open ShrincsGolf Logical
set_option autoImplicit false
set_option maxHeartbeats 1300000
/-- The selected top class is the physical 124-leaf cut. The second class follows all
2604 deep coordinates in the joint expanded tape. -/
def base (r : Bool) (l lf : Nat) := if r && decide (l=3) then 20*lf+124 else (params r l).len*lf
def physicalOffset (loc : Location) :=
  if loc.first≥3120 then 6188+loc.slot
  else if loc.first≥1314 then 2604+512*((loc.first-1314)/258)+loc.slot
  else if loc.first=1290 then 2560+loc.slot else 512*(loc.first/258)+loc.slot

theorem upper (r : Bool) (l : Fin 4) (lf c : Nat) (leaf : lf<leafCount r l)
    (chain:c<(params (leafRoute r l lf) l).len) :
    base (leafRoute r l lf) l lf+c<23552 := by
  cases r <;> fin_cases l <;>
    by_cases h:124≤lf <;> simp [base,leafRoute,leafCount,height,params,h] at leaf chain ⊢ <;> omega

theorem top (r:Bool) (lf c:Nat) (leaf:lf<318) (chain:c<(params (leafRoute r 3 lf) 3).len) :
    physicalOffset (startLocation (leafRoute r 3 lf) 3 lf c)=base (leafRoute r 3 lf) 3 lf+c := by
  by_cases h:lf<124
  · have no:¬124≤lf:=by omega
    have cap:c<21:=by simpa [params,leafRoute,no] using chain
    simp [physicalOffset,base,startLocation,leafRoute,params,h,no]
    split_ifs <;> dsimp only at * <;> omega
  · have yes:124≤lf:=by omega
    have cap:c<20:=by simpa [params,leafRoute,yes] using chain
    simp [physicalOffset,base,startLocation,leafRoute,params,h,yes]
    split_ifs <;> dsimp only at * <;> omega

theorem lower (r:Bool) (l : Fin 4) (ne:l.val≠3) (lf c:Nat) :
  let z:=startLocation r l lf c
  512*(z.first/258)+z.slot=base r l lf+c :=by
  simp [startLocation,base,ne,Nat.mul_comm]
  omega

#check top
end ShrincsGolfCandidate.Caps2833.Signer.Pool
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Only indices 0 to 123 exist on the top tree's deepest row. The next row has all 256 entries. -/
def Live (r : Bool) (l d i : Nat) : Prop :=
  if l=3 ∧ d=0 then i<124 else i<2^(height r l-d)

theorem live_zero (r : Bool) (l i : Nat) (hv : Live r l 0 i) : i<leafCount r l := by
  by_cases ht : l=3 <;> simp [Live,leafCount,ht] at * <;> omega

theorem live_children (r : Bool) (l d i : Nat) (hd : d<height r l)
    (hv : Live r l (d+1) i) (mergeAt : ¬(l=3 ∧ d=0 ∧ 62 ≤ i)) :
    Live r l d (2*i) ∧ Live r l d (2*i+1) ∧ i<rowWidth r l (d+1) := by
  have powEq : 2^(height r l-d) = 2^(height r l-(d+1))*2 := by
    rw [show height r l-d = (height r l-(d+1))+1 by omega,pow_succ]
  by_cases special : l=3 ∧ d=0
  · rcases special with ⟨rfl,rfl⟩
    simp [Live,rowWidth] at *
    omega
  · have no : ¬(l=3 ∧ d+1=1) := by omega
    simp [Live,rowWidth,special,no] at *
    omega

theorem row_zero (h : Hash) (s : StartFn) (r : Bool) (l tree i : Nat) :
    treeRow h s r l tree 0 i = leafFull h s r l tree i := by
  by_cases he : l=3 <;> simp [treeRow,he,HonestLayer.full,TopTree.row,topLeaf]

theorem row_child (h : Hash) (s : StartFn) (r : Bool) (l tree d i : Nat)
    (mergeAt : ¬(l=3 ∧ d=0 ∧ 62 ≤ i)) :
  treeRow h s r l tree (d+1) i = h (mergeQuery l (d+1) i tree
      (project 112 (treeRow h s r l tree d (2*i)))
      (project 112 (treeRow h s r l tree d (2*i+1)))) := by
  by_cases ht : l=3
  · subst l
    have hh : ¬(d=0 ∧ 62 ≤ i) := by simpa using mergeAt
    simp [treeRow,TopTree.row,hh,rawMerge,merge]
  · simp only [treeRow,if_neg ht,HonestLayer.full,rawMerge,merge]
    apply congrArg (fun q : Query => h q)
    simp only [if_neg ht]

theorem eval_rows (h : Hash) (s : StartFn) (r : Bool) (l tree : Nat) (leaves : List LeafResult)
    (hl : ∀ i, i<leafCount r l → ((leaves[i]?).getD default).raw = leafFull h s r l tree i)
    (n : Nat) (hn : n≤height r l) (d i : Nat) (hd : d≤n) (live : Live r l d i) :
    evalWithAnswerFn h (rowsProgram r l tree leaves n) d i = treeRow h s r l tree d i := by
  induction n generalizing d i with
  | zero =>
    have hz : d=0 := by omega
    subst d
    exact (hl _ (live_zero _ _ _ live)).trans (row_zero ..).symm
  | succ n ih =>
    simp only [rowsProgram,evalWithAnswerFn_bind,eval_batch,evalWithAnswerFn_pure,Nat.zero_add,eval_ask,storeRow]
    by_cases atRow : d=n+1
    · subst d
      simp only [if_true]
      by_cases shallow : l=3 ∧ n=0 ∧ 62 ≤ i
      · rcases shallow with ⟨rfl,rfl,hi⟩
        have b : i+62<leafCount r 3 := by simp [Live,height] at live;simp [leafCount];omega
        simpa [hi,treeRow,TopTree.row,topLeaf] using hl (i+62) b
      · rcases live_children r l n i (by omega) live shallow with ⟨ha,hb,hc⟩
        simp only [if_neg shallow,List.getElem?_ofFn,hc,↓reduceDIte,Option.getD_some]
        rw [ih (by omega) n (2*i) (by omega) ha,ih (by omega) n (2*i+1) (by omega) hb]
        exact (row_child h s r l tree n i shallow).symm
    · simp only [if_neg atRow]
      exact ih (by omega) d i (by omega) live

#print axioms eval_rows
end ShrincsGolfCandidate.Caps2833.Signer
end
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem plane_congr (x y : Nat → Dig) (first n : Nat)
    (same : ∀ i, i<n → x (first+i)=y (first+i)) :
    PacketModel.plane x first n = PacketModel.plane y first n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PacketModel.plane]
    rw [ih (fun i hi => same i (by omega)),same n (by omega)]

theorem node_congr (g slot : Nat) (x y : Nat → Dig)
    (same : ∀ i, i<PacketModel.lowWords g + PacketModel.highWords g → x i=y i) :
    PacketModel.node g x slot = PacketModel.node g y slot := by
  unfold PacketModel.node
  rw [plane_congr x y 0 _ (by intro i hi;simp;exact same _ (by omega))]
  rw [plane_congr x y (PacketModel.lowWords g) _ (by intro i hi;exact same _ (by omega))]

theorem loc_fits (r : Bool) (l : Fin 4) (lf c : Nat)
    (leaf : lf < leafCount r l.val) (chain : c < (params (leafRoute r l lf) l).len) :
    let loc := startLocation (leafRoute r l lf) l lf c
    loc.first + (PacketModel.lowWords loc.size + PacketModel.highWords loc.size) ≤ tapeLength r l := by
  cases r <;> fin_cases l <;>
    simp [leafCount,height,params,leafRoute,tapeLength,startLocation,
      PacketModel.lowWords,PacketModel.highWords] at * <;>
    (try split_ifs at *) <;> norm_num at * <;> omega

def tapeFor (h : Hash) (sk : SecretKey) (r : Bool) (l tree : Nat) : List Dig :=
  List.ofFn (fun j : Fin (tapeLength r l) => h (privateQuery sk 45 l tree j))

theorem start_tape (h : Hash) (sk : SecretKey) (r : Bool) (l : Fin 4) (tree lf c : Nat)
    (hl : lf < leafCount r l) (hc : c < (params (leafRoute r l lf) l).len) :
    startsFrom (tapeFor h sk r l tree) (leafRoute r l lf) l tree lf c =
      start h sk (leafRoute r l lf) l tree lf c := by
  unfold startsFrom start
  apply node_congr
  intro i hi
  have fit := loc_fits r l lf c hl hc
  change _ ≤ tapeLength r l at fit
  have hi' : (startLocation (leafRoute r l lf) l lf c).first+i < tapeLength r l := by omega
  simp [tapeFor,List.getElem?_ofFn,hi']

#print axioms start_tape
end ShrincsGolfCandidate.Caps2833.Signer
end
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem chain_last (h : Hash) (l tree lf c n j x : Nat) :
    (evalWithAnswerFn h (chainProgram l tree lf c n j x)).last =
      HonestLayer.chain (step h l tree lf c) j n x := by
  induction n generalizing j x with
  | zero => rfl
  | succ n ih =>
    simp only [chainProgram,evalWithAnswerFn_bind,eval_ask,evalWithAnswerFn_pure,
      HonestLayer.chain]
    exact ih _ _

theorem chain_path (h : Hash) (l tree lf c n j x d : Nat) (hd : d≤n) :
    (evalWithAnswerFn h (chainProgram l tree lf c n j x)).path[d]? =
      some (HonestLayer.chain (step h l tree lf c) j d x) := by
  induction n generalizing j x d with
  | zero => obtain rfl : d=0 := by omega
            rfl
  | succ n ih =>
    cases d with
    | zero => simp [chainProgram,HonestLayer.chain,evalWithAnswerFn_bind]
    | succ d =>
      simp only [chainProgram,evalWithAnswerFn_bind,eval_ask,evalWithAnswerFn_pure,
        List.getElem?_cons_succ,HonestLayer.chain]
      exact ih _ _ _ (by omega)

theorem leaf_eval (h : Hash) (sk : SecretKey) (r : Bool) (l : Fin 4) (tree lf : Nat)
    (hl : lf < leafCount r l) :
    (evalWithAnswerFn h (leafProgram (startsFrom (tapeFor h sk r l tree)) r l tree lf)).raw =
      leafFull h (start h sk) r l tree lf := by
  simp only [leafProgram,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure,
    List.map_ofFn,Function.comp_def,chain_last,leafFull,endpoints]
  congr 2
  apply congrArg List.ofFn
  funext c
  rw [start_tape h sk r l tree lf c hl c.isLt]

theorem leaf_path (h : Hash) (sk : SecretKey) (r : Bool) (l : Fin 4) (tree lf : Nat)
    (c : Fin (params (leafRoute r l lf) l).len) (d : Nat)
    (hl : lf < leafCount r l) (hd : d≤(params (leafRoute r l lf) l).cap c) :
    ((evalWithAnswerFn h (leafProgram (startsFrom (tapeFor h sk r l tree)) r l tree lf)).paths[c.val]?).bind
      (fun p => p[d]?) =
      some (HonestLayer.chain (step h l tree lf c) 0 d (start h sk (leafRoute r l lf) l tree lf c)) := by
  simp only [leafProgram,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure,
    List.map_ofFn,Function.comp_def,List.getElem?_ofFn,c.isLt,↓reduceDIte,Option.bind_some]
  rw [chain_path _ _ _ _ _ _ _ _ _ hd,start_tape h sk r l tree lf c hl c.isLt]

#print axioms leaf_eval
#print axioms leaf_path
end ShrincsGolfCandidate.Caps2833.Signer
end
end
