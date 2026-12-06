import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.Caps2833.Verify.MergeResult
import ShrincsGolfCandidate.Caps2833.Verify.HtOracle
import ShrincsGolfCandidate.Caps2833.Verify.ChainLoop
import ShrincsGolfCandidate.Caps2833.Verify.Counts
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Verify.Code

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigitStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev sp : Word := 0xdffc10#64
abbrev src : Word := 0xdffc30#64
abbrev maskAddr : Word := 0xdffda8#64
def slot (j : Fin 23) (k : Nat) : Word := src+BitVec.ofNat 64 (8*(2*j.val+k))
def index (i : Word) (k : Nat) : Word := (((i <<< 1)+BitVec.ofNat 64 k) <<< 32) >>> 29
def placement (j : Fin 23) : Prop :=
  src+index (.ofNat 64 j.val) 1=slot j 1 ∧ src+index (.ofNat 64 j.val) 2=slot j 2 ∧
  (slot j 1).toNat%8=0 ∧ (slot j 2).toNat%8=0 ∧
  accessValid (slot j 1) 8=true ∧ accessValid (slot j 2) 8=true ∧
  slot j 1≠slot j 2 ∧ slot j 1≠maskAddr ∧ slot j 2≠maskAddr

private theorem placed : ∀j,placement j := by unfold placement;decide +kernel

def saved (s : MachineState) := b1bc4 (b1b94 s)

theorem run (s : MachineState) (pc : s.pc=0x1b94#64) (ss : s.getReg .x2=sp)
    (out : s.getReg .x23=src) (j : Fin 23) (sj : s.getReg .x30=.ofNat 64 j.val) :
    Steps verifyImage s 20 20 (saved s) := by
  obtain ⟨a,b,al,bl,av,bv,ab,am,bm⟩:=placed j
  let t:=b1b94 s
  have tstack:t.getReg .x2=sp:=ss
  have ts:t.getReg .x12=slot j 2:=by
    change s.getReg .x23+index (s.getReg .x30) 2=_
    rw [out,sj,b]
  have first:=b1b94_steps s pc (by
    simp [Result.obligs,b1b94Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,out,sj] 
    all_goals fin_cases j <;> decide +kernel)
  have last:=b1bc4_steps t rfl (by 
    simp [Result.obligs,b1bc4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ts,tstack,sp,maskAddr] 
    all_goals exact ⟨Ne.symm bm,by decide,bv⟩)
  exact first.trans last

end ShrincsGolfCandidate.Caps2833.Verify.DigitStore
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigitStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem indices : ∀j : Fin 23,
  src+index (.ofNat 64 j.val) 1=slot j 1 ∧ src+index (.ofNat 64 j.val) 2=slot j 2 ∧
  slot j 1≠slot j 2 ∧ slot j 1≠maskAddr ∧ slot j 2≠maskAddr := by decide +kernel

theorem words (s : MachineState) (ss : s.getReg .x2=sp) (out : s.getReg .x23=src)
    (j : Fin 23) (sj : s.getReg .x30=.ofNat 64 j.val) (v bits : Nat)
    (node : (s.getReg .x10,s.getReg .x12,s.getReg .x11)=ChainModel.nodeOf v)
    (bound : v<Logical.ChainSize) (prev : s.getMem maskAddr=.ofNat 64 bits) (low : bits<2^j.val) :
    ∀ a, (saved s).getMem a =
      if a=maskAddr then .ofNat 64 (bits+(v/2^128)*2^j.val)
      else if a=slot j 2 then .ofNat 64 (v/2^64)
      else if a=slot j 1 then .ofNat 64 v else s.getMem a := by
  obtain ⟨one,two,ab,am,bm⟩:=indices j
  let t:=b1b94 s
  have as1:s.getReg .x23+index (s.getReg .x30) 1=slot j 1:=by rw [out,sj,one]
  have as2:t.getReg .x12=slot j 2:=by change s.getReg .x23+index (s.getReg .x30) 2=_;rw [out,sj,two]
  have m1 (a : Word) : t.getMem a=(if a=s.getReg .x23+index (s.getReg .x30) 1 then s.getReg .x10 else s.getMem a):=by
    simp only [t,b1b94,Result.toState_getMem,b1b94Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,out,sj,index]
    fin_cases j <;>rfl
  have mid:t.getReg .x10=(s.getReg .x12 ||| (s.getReg .x11 <<< 49)):=rfl
  have l : s.getReg .x10=(ChainModel.nodeOf v).1:=congrArg Prod.fst node
  have m : s.getReg .x12=(ChainModel.nodeOf v).2.1:=congrArg (fun x : ChainModel.Node=>x.2.1) node
  have h : s.getReg .x11=(ChainModel.nodeOf v).2.2:=congrArg (fun x : ChainModel.Node=>x.2.2) node
  rw [m,h,NodePacking.middle] at mid
  have ts:t.getReg .x2=sp:=ss
  have idx : (t.getReg .x30).toNat%64=j.val:=by
    change (s.getReg .x30).toNat%64=j.val
    rw [sj,BitVec.toNat_ofNat];have H:=j.isLt;omega
  have top:t.getReg .x11 >>> 15=BitVec.ofNat 64 (v/2^128):=by
    change s.getReg .x11 >>> 15=_
    rw [h,NodePacking.top _ bound]
  have mask:t.getMem maskAddr=.ofNat 64 bits:=by rw [m1,as1,if_neg (Ne.symm am),prev]
  have m2 (u : MachineState) (a : Word) : (b1bc4 u).getMem a=
      (if a=u.getReg .x2+408#64 then
         u.getMem (u.getReg .x2+408#64) ||| ((u.getReg .x11 >>> 15) <<< ((u.getReg .x30).toNat%64))
       else if a=u.getReg .x12 then u.getReg .x10 else u.getMem a) := by
    simp [b1bc4,b1bc4Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval]
  intro a
  change (b1bc4 t).getMem a=_
  rw [m2]
  rw [ts,show sp+408#64=maskAddr from rfl,mask,idx,top,
    NodePacking.update _ _ _ low (NodePacking.top_bit _ bound) j.isLt,as2,mid,m1,as1,l]
  rfl

theorem next (s : MachineState) :
    (saved s).getReg .x30=s.getReg .x30+1 ∧ (saved s).pc=
      (if s.getReg .x30+1==s.getReg .x28 then 0x1d00#64 else 0x1be4#64) := ⟨rfl,rfl⟩

#print axioms words
end ShrincsGolfCandidate.Caps2833.Verify.DigitStore
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open LeafHash
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

private theorem fold_agrees {α β : Type} (xs : List α) (a : β) (f g : β→α→β)
    (ok:∀i∈xs,∀acc,f acc i=g acc i) : xs.foldl f a=xs.foldl g a := by
  induction xs generalizing a with
  | nil=>rfl
  | cons y ys ih=>
    rw [List.foldl_cons,List.foldl_cons,ok y (by simp)]
    exact ih _ (fun j hj z=>ok j (by simp [hj]) z)

/-- The state maintained by the RV endpoint store, including the transposed high bit. -/
theorem high_snoc (xs : List Nat) (v : Nat) : high (xs++[v])=high xs+(v/2^128)*2^xs.length := by
  unfold high
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,List.range_succ,List.foldl_append,
    List.foldl_cons,List.foldl_nil]
  have prior : (List.range xs.length).foldl (fun z i=>z+((xs++[v])[i]!/2^128)*2^i) 0 =
      (List.range xs.length).foldl (fun z i=>z+(xs[i]!/2^128)*2^i) 0 := by
    apply fold_agrees
    intro j hj acc
    have bound:=List.mem_range.mp hj
    have big:j<(xs++[v]).length:=by simp;omega
    rw [getElem!_pos (xs++[v]) j big,getElem!_pos xs j bound,List.getElem_append_left]
  have endAt:xs.length<(xs++[v]).length:=by simp
  rw [prior,getElem!_pos (xs++[v]) xs.length endAt,List.getElem_append_right (Nat.le_refl _)]
  simp

theorem high_small (xs : List Nat) (each:∀x∈xs,x<Logical.ChainSize) : high xs<2^xs.length := by
  induction xs using List.reverseRecOn with
  | nil=>decide +kernel
  | append_singleton ys a ih=>
    rw [high_snoc,List.length_append,List.length_singleton]
    rw [show 2^(ys.length+1)=2^ys.length*2 from pow_succ _ _]
    have head:=ih (fun x hx=>each x (List.mem_append_left _ hx))
    have last:=each a (by simp)
    have bit:a/2^128≤1:=by have b:=NodePacking.top_bit _ last;omega
    have small:a/2^128*2^ys.length≤2^ys.length:=by simpa using Nat.mul_le_mul_right (2^ys.length) bit
    omega

structure State (s : MachineState) (prior : List Nat) (len l lf tree : Nat) : Prop where
  bounds : prior.length≤len ∧ len≤23
  canonical : ∀x∈prior,x<Logical.ChainSize
  header : s.getMem src=BitVec.ofNat 64 (28+256*l+4096*lf+2^24*tree)
  nodes : ∀j : Fin prior.length, let v:=prior[j.val]
    s.getMem (DigitStore.slot ⟨j.val,by have :=j.isLt;omega⟩ 1)=.ofNat 64 v ∧
    s.getMem (DigitStore.slot ⟨j.val,by have :=j.isLt;omega⟩ 2)=.ofNat 64 (v/2^64)
  padding : ∀ (i : Fin 47), (2 * len < i.val) → s.getMem (src+BitVec.ofNat 64 (8*i.val))=0
  transposed : s.getMem DigitStore.maskAddr=.ofNat 64 (high prior)

private theorem same_slot (j k : Fin 23) (a b : Nat) (ha:a=1 ∨ a=2) (hb:b=1 ∨ b=2) :
  DigitStore.slot j a=DigitStore.slot k b ↔ (j=k ∧ a=b) :=by
  constructor
  · intro eq
    have fact:=congrArg BitVec.toNat eq
    simp only [DigitStore.slot,DigitStore.src,BitVec.toNat_add,BitVec.toNat_ofNat] at fact
    have hj:=j.isLt;have hk:=k.isLt
    obtain rfl|rfl:=ha <;>obtain rfl|rfl:=hb <;>constructor
    all_goals first|exact Fin.ext (by omega)|omega
  · rintro ⟨rfl,rfl⟩;rfl

private theorem positions (j:Fin 23) :
  src≠DigitStore.slot j 1 ∧ src≠DigitStore.slot j 2 ∧
  DigitStore.maskAddr≠DigitStore.slot j 1 ∧ DigitStore.maskAddr≠DigitStore.slot j 2 :=by
  fin_cases j <;>decide +kernel

theorem State.snoc {s t : MachineState} {xs : List Nat} {n l lf tree : Nat}
    (prev:State s xs n l lf tree) (more:xs.length<n) (val:Nat) (inside:val<Logical.ChainSize)
    (post:let j:Fin 23:=⟨xs.length,by have := prev.bounds;omega⟩
      ∀ a,t.getMem a=if a=DigitStore.maskAddr then .ofNat 64 (high xs+(val/2^128)*2^j.val)
      else if a=DigitStore.slot j 2 then .ofNat 64 (val/2^64)
      else if a=DigitStore.slot j 1 then .ofNat 64 val else s.getMem a) : State t (xs++[val]) n l lf tree :=by
  let j:Fin 23:=⟨xs.length,by have :=prev.bounds;omega⟩
  have writes (a:Word):t.getMem a=if a=DigitStore.maskAddr then .ofNat 64 (high xs+(val/2^128)*2^j.val)
      else if a=DigitStore.slot j 2 then .ofNat 64 (val/2^64)
      else if a=DigitStore.slot j 1 then .ofNat 64 val else s.getMem a:=post a
  have slots:=positions j
  refine ⟨⟨by simp;omega,prev.bounds.2⟩,?_,?_,?_,?_,?_⟩
  · intro a ha
    obtain h|h:=List.mem_append.mp ha
    · exact prev.canonical a h
    · simpa only [List.mem_singleton.mp h] using inside
  · rw [writes]
    simpa only [if_neg (by decide : src≠DigitStore.maskAddr),if_neg slots.1,if_neg slots.2.1] using prev.header
  · intro k
    let v:Fin 23:=⟨k.val,by have :=prev.bounds;have :=k.isLt;simp at *;omega⟩
    dsimp only
    have ka:=positions v
    have same1:=same_slot v j 1 1 (Or.inl rfl) (Or.inl rfl)
    have same2:=same_slot v j 2 2 (Or.inr rfl) (Or.inr rfl)
    have diff:DigitStore.slot v 1≠DigitStore.slot j 2:=by
      intro eq;exact (by decide : ¬1=2) ((same_slot v j 1 2 (Or.inl rfl) (Or.inr rfl)).mp eq).2
    have diff':DigitStore.slot v 2≠DigitStore.slot j 1:=by
      intro eq;exact (by decide : ¬2=1) ((same_slot v j 2 1 (Or.inr rfl) (Or.inl rfl)).mp eq).2
    change t.getMem (DigitStore.slot v 1)=_ ∧ t.getMem (DigitStore.slot v 2)=_
    rw [writes (DigitStore.slot v 1),writes (DigitStore.slot v 2)]
    simp only [if_neg (Ne.symm ka.2.2.1),if_neg (Ne.symm ka.2.2.2),if_neg diff,if_neg diff',same1,same2,and_true]
    by_cases atEnd:v=j
    · have e:k.val=xs.length:=congrArg Fin.val atEnd
      have obs:(xs++[val])[k.val]=val:=by
        rw [List.getElem_append_right (Nat.le_of_eq e.symm)]
        simp only [e,Nat.sub_self,List.getElem_cons_zero]
      simp only [if_pos atEnd,obs,true_and,and_true]
    · have klt:k.val<xs.length:=by
        have lim:k.val<xs.length+1:=k.isLt.trans_le (by simp)
        by_contra no;exact atEnd (Fin.ext (by change k.val=xs.length;omega))
      simp only [if_neg atEnd,List.getElem_append_left klt]
      exact prev.nodes ⟨k.val,klt⟩
  · intro i tail
    have p:src+BitVec.ofNat 64 (8*i.val)≠DigitStore.maskAddr:=by
      intro e;have v:=congrArg BitVec.toNat e;have bound:=i.isLt
      simp only [src,DigitStore.maskAddr,BitVec.toNat_add,BitVec.toNat_ofNat] at v;omega
    have g (k:Nat) (hk:k≤2) : src+BitVec.ofNat 64 (8*i.val)≠DigitStore.slot j k:=by
      intro e;have v:=congrArg BitVec.toNat e;have hi:=i.isLt;have hj:=j.isLt
      simp only [src,DigitStore.src,DigitStore.slot,BitVec.toNat_add,BitVec.toNat_ofNat] at v
      have jl:j.val<n:=more;omega
    rw [writes,if_neg p,if_neg (g 2 (by decide)),if_neg (g 1 (by decide)),prev.padding i tail]
  · rw [writes,if_pos rfl,high_snoc]

#print axioms State.snoc
#print axioms high_snoc
#print axioms high_small
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrefix
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block LeafHash
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem fixed :
    Chain.Outside src ∧ Chain.Outside DigitStore.maskAddr ∧
    (∀j:Fin 23,Chain.Outside (DigitStore.slot j 1) ∧ Chain.Outside (DigitStore.slot j 2)) ∧
    (∀i:Fin 47,Chain.Outside (src+BitVec.ofNat 64 (8*i.val))) :=by
  unfold Chain.Outside
  decide +kernel

theorem State.keep {s t:MachineState} {xs:List Nat} {n l lf tree:Nat}
    (a:State s xs n l lf tree) (frame:∀q,Chain.Outside q→t.getMem q=s.getMem q):
    State t xs n l lf tree :=by
  obtain ⟨head,top,atNode,pad⟩:=fixed
  refine ⟨a.bounds,a.canonical,?_,?_,?_,?_⟩
  · rw [frame _ head,a.header]
  · intro j
    let k:Fin 23:=⟨j.val,by have :=j.isLt;have :=a.bounds;omega⟩
    obtain ⟨f,g⟩:=atNode k
    dsimp only
    rw [frame _ f,frame _ g];exact a.nodes j
  · intro i hi
    rw [frame _ (pad i),a.padding i hi]
  · rw [frame _ top,a.transposed]
#print axioms State.keep
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrefix
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 LeafHash
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem pair_at (xs : List Nat) (i : Nat) (h : i<xs.length) :
    (body xs)[2*i]?=some xs[i] ∧ (body xs)[2*i+1]?=some (xs[i]/2^64) := by
  induction xs generalizing i with
  | nil=>simp at h
  | cons a xs ih=>
    cases i with
    | zero=>exact ⟨rfl,rfl⟩
    | succ i=>
      have hit : i<xs.length:=by simp at h;omega
      obtain ⟨lo,hi⟩:=ih i hit
      rw [show 2*(i+1)=2*i+2 by omega,show 2*i+2+1=(2*i+1)+2 by omega]
      exact ⟨lo,hi⟩

private theorem append_at {α : Type} (x y:List α) (j:Nat) (h:j<x.length) :
    (x++y)[j]?=x[j]? := by
  have full : j<(x++y).length:=by simp;omega
  rw [List.getElem?_eq_getElem full,List.getElem?_eq_getElem h,List.getElem_append_left]

private theorem append_right_at {α : Type} (x y:List α) (j:Nat) (h:x.length≤j) :
    (x++y)[j]?=y[j-x.length]? := by
  by_cases inRange:j<(x++y).length
  · have rem:j-x.length<y.length:=by simp at inRange;omega
    rw [List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem rem,List.getElem_append_right h]
  · have rem:y.length≤j-x.length:=by simp at inRange;omega
    rw [List.getElem?_eq_none (Nat.le_of_not_gt inRange),List.getElem?_eq_none rem]

theorem State.finished {s:MachineState} {xs:List Nat} {n l lf tree:Nat} (state:State s xs n l lf tree)
    (len:xs.length=n) : HashFrame.wordsAt s src 48 (fun i=>(words l lf tree xs)[i.val]?.getD 0) := by
  intro i
  have il:=i.isLt
  have sz:=state.bounds.2
  have bsize:=body_size xs
  change s.getMem (src+BitVec.ofNat 64 (8*i.val))=BitVec.ofNat 64 ((words l lf tree xs)[i.val]?.getD 0)
  cases hidx:i.val with
  | zero=>change s.getMem (src+0#64)=_
          rw [BitVec.add_zero];exact state.header
  | succ k=>
    change s.getMem (src+BitVec.ofNat 64 (8*(k+1)))=
      BitVec.ofNat 64 (((body xs++List.replicate (46-(body xs).length) 0++[high xs])[k]?).getD 0)
    by_cases inBody:k<2*xs.length
    · have hsmall:k<(body xs++List.replicate (46-(body xs).length) 0).length:=by simp;omega
      rw [append_at _ _ _ hsmall,append_at _ _ _ (by omega)]
      let j:Fin xs.length:=⟨k/2,by omega⟩
      obtain ⟨low,high⟩:=state.nodes j
      obtain ⟨lowAt,highAt⟩:=pair_at xs j.val j.isLt
      by_cases even:k%2=0
      · have hk:k=2*j.val:=by dsimp [j];omega
        rw [hk,lowAt]
        exact low
      · have hk:k=2*j.val+1:=by dsimp [j];omega
        rw [hk,highAt]
        exact high
    · have padded:(body xs++List.replicate (46-(body xs).length) 0).length=46 := by simp;omega
      by_cases last:k=46
      · subst k
        rw [append_right_at _ _ _ (by omega),padded]
        exact state.transposed
      · have range:k<46:=by omega
        rw [append_at _ _ _ (by omega),append_right_at _ _ _ (by omega)]
        have h1:k-(body xs).length<46-(body xs).length:=by omega
        have h2:k-(body xs).length<(List.replicate (46-(body xs).length) 0).length:=by simpa using h1
        rw [List.getElem?_eq_getElem h2,List.getElem_replicate]
        exact state.padding ⟨k+1,by omega⟩ (by change 2*n<k+1;omega)

#print axioms State.finished
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrefix
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.OracleCosts
open ShrincsGolf Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem chain_blocks (h : Hash) (l lf tree c n i v : Nat) :
    qBlocks h (HtOracle.chain l lf tree c n i v)=n := by
  induction n generalizing i v with
  | zero=>rfl
  | succ n ih=>
    rw [HtOracle.chain,qBlocks_bind]
    change 1+qBlocks h (HtOracle.chain l lf tree c n _ _)=_
    rw [ih];omega

theorem vector_blocks {α β : Type} (h : Hash) (f : α → OracleComp HashSpec β) (xs : List α) :
    qBlocks h (HtOracle.vector f xs)=(xs.map (fun x=>qBlocks h (f x))).sum := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [HtOracle.vector,qBlocks_bind,qBlocks_bind,qBlocks_pure,ih]
    simp

private theorem indices (n : Nat) (a b : List Nat) (ha:a.length=n) (hb:b.length=n) :
    List.ofFn (fun j : Fin n=>(a[j.val]?).getD 0-(b[j.val]?).getD 0)=List.zipWith Nat.sub a b := by
  induction n generalizing a b with
  | zero=>have ea:a=[]:=List.length_eq_zero_iff.mp ha;have eb:b=[]:=List.length_eq_zero_iff.mp hb;subst a;subst b;rfl
  | succ n ih=>
    cases a with
    | nil=>simp at ha
    | cons h t=>
      cases b with
      | nil=>simp at hb
      | cons j u=>
        rw [List.ofFn_succ]
        simp only [Fin.val_zero,List.getElem?_cons_zero,Option.getD_some,Fin.val_succ,List.getElem?_cons_succ,List.zipWith_cons_cons]
        rw [ih t u (by simpa using ha) (by simpa using hb)];rfl

theorem ends_blocks (h : Hash) (r : Bool) (l : Fin 4) (tree lf rank : Nat) (xs : List Nat)
    (inside : rank<(params r l.val).words) :
    qBlocks h (HtOracle.ends r l.val tree lf rank xs)=Counts.chainBlocks r l rank := by
  let z:=params r l.val
  let ds:=WotsRank.unrank 7 z.caps z.weight rank
  obtain ⟨_,size,_⟩:=Counts.accepted_digits r l rank inside
  have shape:=layerFacts r l
  have eq:=indices z.len z.caps ds shape.2.2.2.2.2.1 size
  have cap (j : Fin z.len) : z.cap j.val=(z.caps[j.val]?).getD 0:=(caps_array z j.val shape.2.2.2.2.1 j.isLt).symm
  simp only [HtOracle.ends,vector_blocks,List.map_ofFn,Function.comp_def,chain_blocks]
  change (List.ofFn (fun c : Fin z.len=>z.cap c.val-(ds[c.val]?).getD 0)).sum=_
  simp only [cap]
  rw [eq];rfl

theorem path_blocks (h : Hash) (l tree : Nat) (xs : List Nat) (d i : Nat) (raw : Dig) :
    qBlocks h (HtOracle.climb l tree xs d i raw)=xs.length := by
  induction xs generalizing d i raw with
  | nil=>rfl
  | cons a xs ih=>
    rw [HtOracle.climb,qBlocks_bind,ih]
    have block (q : Query) : qBlocks h (liftM (OracleSpec.query (spec:=HashSpec) q))=q.blocks:=rfl
    rw [block];split <;>change 1+xs.length=xs.length+1 <;>omega

#print axioms ends_blocks
#print axioms path_blocks
end ShrincsGolfCandidate.Caps2833.Verify.OracleCosts
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.OracleCosts
open ShrincsGolf Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def bound (r : Bool) (l : Fin 4) :=
  let z:=params r l.val
  1+(z.caps.sum-z.weight)+6+z.height

private theorem answer (h : Hash) (q : Query) :
    evalWithAnswerFn h (liftM (OracleSpec.query (spec:=HashSpec) q))=h q:=rfl

private theorem one (h : Hash) (l lf tree counter : Nat) (child : Dig) :
    qBlocks h (liftM (OracleSpec.query (spec:=HashSpec) (digestQuery l lf tree counter child)))=1:=rfl

private theorem six (h : Hash) (l lf tree : Nat) (ends : List Nat) :
    qBlocks h (liftM (OracleSpec.query (spec:=HashSpec) (leafQuery l lf tree ends)))=6:=rfl

theorem layer_bound (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (o : Opening)
   (pathSize : o.outer.length=(params (route p) l.val).height-1) :
   qBlocks h (HtOracle.opening p l child o)≤bound (route p) l := by
   let z:=params (route p) l.val
   have shape:=layerFacts (route p) l
   have hw:0<z.words:=shape.2.1
   have hh:0<z.height:=shape.2.2.2.1
   unfold HtOracle.opening
   rw [qBlocks_bind,one,answer]
   cases hit:readRank (params (route p) l.val) (project 112 (h (digestQuery l.val (leafId p l) (treeId p l) o.counter child))) with
   | none=>simp [qBlocks_pure,bound] <;> omega
   | some pair=>
     rcases pair with ⟨carry,rank⟩
     have inside:rank<z.words:=by
       unfold readRank at hit
       split at hit
       · contradiction
       · cases hit;exact Nat.mod_lt _ hw
     by_cases bad:o.quotient*(params (route p) l.val).divisor+carry≥MerkleSize
     · simp [bad,qBlocks_pure,bound] <;> omega
     · simp only [bad,if_false,qBlocks_bind,six,qBlocks_pure,Nat.add_zero,ends_blocks _ _ _ _ _ _ _ inside,path_blocks,List.length_cons,pathSize]
       rw [Counts.chainBlocks_exact _ _ _ inside]
       change 1 + ((z.caps.sum-z.weight) + (6+(z.height-1+1))) ≤ 1+(z.caps.sum-z.weight)+6+z.height
       omega

theorem bind_limit {α β : Type} (h : Hash) (m : OracleComp HashSpec (Option α))
    (f : α → OracleComp HashSpec (Option β)) (A B : Nat)
    (first : qBlocks h m≤A) (tail : ∀a,qBlocks h (f a)≤B) :
    qBlocks h (HtOracle.bindSome m f)≤A+B := by
  rw [HtOracle.bindSome,qBlocks_bind]
  cases evalWithAnswerFn h m with
  | none=>simp [qBlocks_pure];omega
  | some a=>exact Nat.add_le_add first (tail a)

theorem ht_bound (h : Hash) (p : Position) (child : Dig) (m : Wire.Material) :
  qBlocks h (HtOracle.verify p child (htNodes (route p) m))≤(if route p then 1797 else 1799) := by
  let r:=route p
  have oneLayer (l : Fin 4) (v : Dig) : qBlocks h (HtOracle.opening p l v (layerNodes r m l))≤bound r l:=
    layer_bound _ _ _ _ _ (by simp [layerNodes,r])
  have four:=bind_limit h _ _ _ _ (oneLayer 0 child) (fun a=>
    bind_limit h _ _ _ _ (oneLayer 1 a) (fun b=>
      bind_limit h _ _ _ _ (oneLayer 2 b) (oneLayer 3)))
  change qBlocks h (HtOracle.bindSome _ _)≤_
  have total:bound r 0+(bound r 1+(bound r 2+bound r 3))=(if r then 1797 else 1799):=by
    cases r <;>decide +kernel
  rw [←total]
  exact four

#print axioms ht_bound
end ShrincsGolfCandidate.Caps2833.Verify.OracleCosts
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Reconstruct
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Meaning of the actual RV64IM unsigned high-half multiplication. -/
theorem high_mul (x y : Word) : (rv64_mulhu x y).toNat=(x.toNat*y.toNat)/2^64 := by
  have prod:x.toNat*y.toNat<2^128:=by
    calc x.toNat*y.toNat ≤ x.toNat*2^64 := Nat.mul_le_mul_left _ (Nat.le_of_lt y.isLt)
         _ < 2^64*2^64 := Nat.mul_lt_mul_of_pos_right x.isLt (by decide)
         _=2^128:=by decide
  have high:(x.toNat*y.toNat)/2^64<2^64:=(Nat.div_lt_iff_lt_mul (by decide)).mpr prod
  have h1:x.toNat<2^128:=lt_trans x.isLt (by decide)
  have h2:y.toNat<2^128:=lt_trans y.isLt (by decide)
  simp only [rv64_mulhu,BitVec.truncate,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    BitVec.toNat_mul,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt prod,
    Nat.shiftRight_eq_div_pow]

/-- Reads the quotient's two words then multiplies by the layer radix. -/
theorem pair_mul (lo hi radix : Word) (room:pairNat lo hi*radix.toNat<2^128) :
  pairNat (lo*radix) (rv64_mulhu lo radix+(hi*radix))=pairNat lo hi*radix.toNat := by
  let n:=lo.toNat*radix.toNat
  let m:=hi.toNat*radix.toNat
  have expand:pairNat lo hi*radix.toNat=m*2^64+n:=by dsimp only [pairNat,m,n];ring
  rw [expand] at room ⊢
  have split:=Nat.div_add_mod n (2^64)
  have high:m+n/2^64<2^64:=by omega
  have msmall:m<2^64:=by omega
  change (rv64_mulhu lo radix+hi*radix).toNat*2^64+(lo*radix).toNat=_
  rw [BitVec.toNat_add,high_mul,BitVec.toNat_mul,BitVec.toNat_mul]
  change ((n/2^64+(m%2^64))%2^64)*2^64+(n%2^64)=_
  rw [Nat.mod_eq_of_lt msmall,Nat.mod_eq_of_lt (by omega : n/2^64+m<2^64)]
  omega

/-- The extra carry from the checked 16-bit decoder is added into the two-word product. -/
theorem add_carry (lo hi radix digit : Word)
    (room:pairNat lo hi*radix.toNat+digit.toNat<2^128) :
  let valueLo:=lo*radix
  let valueHi:=rv64_mulhu lo radix+hi*radix
  pairNat (valueLo+digit) (valueHi+borrow (valueLo+digit) valueLo)=pairNat lo hi*radix.toNat+digit.toNat := by
  have fits:pairNat lo hi*radix.toNat<2^128:=by omega
  let a:=lo*radix
  let b:=rv64_mulhu lo radix+hi*radix
  have add:=pair_add_mod a b digit 0#64
  rw [BitVec.add_zero,show pairNat digit 0#64=digit.toNat from by simp [pairNat],show pairNat a b=pairNat lo hi*radix.toNat from pair_mul _ _ _ fits,
    Nat.mod_eq_of_lt room] at add
  exact add

#print axioms add_carry
end ShrincsGolfCandidate.Caps2833.Verify.Reconstruct
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.SiblingGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev sp:Word:=0xdffe70#64
abbrev limit:Word:=0x8ceeffffffffffff#64
abbrev zero32 (x : Word) : Word := (x <<< 32) >>> 32

theorem zero32_nat (a : Nat) (room:a<2^32) : zero32 (.ofNat 64 a)=.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [zero32,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq];omega

theorem key (l h : Word) : (BitVec.ult limit h)=decide (Logical.MerkleSize≤pairNat l h) := by
  have range:=l.isLt
  have ar : limit.toNat<h.toNat ↔ Logical.MerkleSize≤pairNat l h:=by
    change 10155335684743757823<h.toNat ↔ 36079*2^112≤h.toNat*2^64+l.toNat
    have quotient:(h.toNat*2^64+l.toNat)/2^64=h.toNat:=by
      rw [Nat.mul_comm h.toNat (2^64),Nat.mul_add_div (by decide : 0<2^64),Nat.div_eq_of_lt range,Nat.add_zero]
    rw [show 36079*2^112=10155335684743757824*2^64 from by decide,
        ←Nat.le_div_iff_mul_le (by decide),quotient]
    omega
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    exact decide_eq_true (ar.mp (of_decide_eq_true yes))
  · intro yes
    exact decide_eq_true (ar.mpr (of_decide_eq_true yes))

private theorem low (x d : Word) : ((if BitVec.ult (x+d) x then 1#64 else 0#64):Word)=borrow (x+d) x := by
  simp only [borrow,BitVec.ult,decide_eq_true_eq]
  split <;>rfl

theorem finish (s : MachineState) (p:s.pc=0x17bc#64) (ss:s.getReg .x2=sp)
    (mx:s.getMem (sp+16)=limit) (lo hi radix carry : Word)
    (loReg:s.getReg .x14=lo*radix) (hiReg:s.getReg .x16=rv64_mulhu lo radix+hi*radix)
    (acc:s.getReg .x13 >>> 32=carry) (fit:pairNat lo hi*radix.toNat+carry.toNat<2^128) :
    let t:=b17bc s
    Steps verifyImage s 6 6 t ∧
    pairNat (t.getReg .x19) (t.getReg .x9)=pairNat lo hi*radix.toNat+carry.toNat ∧
    t.pc=(if Logical.MerkleSize≤pairNat lo hi*radix.toNat+carry.toNat then 0x1a2c#64 else 0x17d4#64) ∧
    (∀ a,t.getMem a=s.getMem a) := by
  let t:=b17bc s
  have go:=b17bc_steps s p (by simp [Result.obligs,b17bcSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp] <;> decide)
  have high:t.getReg .x9=s.getReg .x16+borrow (s.getReg .x14+(s.getReg .x13 >>> 32)) (s.getReg .x14):=by
    change s.getReg .x16+((if BitVec.ult (s.getReg .x14+(s.getReg .x13 >>> 32)) (s.getReg .x14) then 1#64 else 0#64):Word)=_
    rw [low]
  have lower:t.getReg .x19=s.getReg .x14+(s.getReg .x13 >>> 32):=rfl
  have value : pairNat (t.getReg .x19) (t.getReg .x9)=pairNat lo hi*radix.toNat+carry.toNat:=by
    rw [high,lower,hiReg,loReg,acc]
    exact Reconstruct.add_carry lo hi radix carry fit
  have cond:t.pc=(if BitVec.ult (s.getMem (s.getReg .x2+16)) (t.getReg .x9) then 0x1a2c#64 else 0x17d4#64):=rfl
  rw [ss,mx,key (t.getReg .x19),value] at cond
  exact ⟨go,value,by simpa only [decide_eq_true_eq] using cond,fun _=>rfl⟩

#print axioms finish
end ShrincsGolfCandidate.Caps2833.Verify.SiblingGuard
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.VectorRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Composition along the exact order consumed by the WOTS chain loop. Carry the
    already packed endpoints and the unprocessed indices in the physical invariant. -/
theorem vector {α : Type} (f:α→OracleComp HashSpec Nat) (budget cycles:α→Nat)
    (inv:MachineState→List Nat→List α→Prop)
    (next:∀ s xs k ks,inv s xs (k::ks) →
      SimRun verifyImage s (f k) (budget k)
        (fun t ans fee=>inv t (xs++[ans]) ks ∧ fee.cycles≤cycles k))
    (start:MachineState) (prior:List Nat) (todo:List α) (initial:inv start prior todo) :
    SimRun verifyImage start (HtOracle.vector f todo) (todo.map budget).sum
      (fun t ys fee=>inv t (prior++ys) [] ∧ fee.cycles≤(todo.map cycles).sum) :=by
  induction todo generalizing start prior with
  | nil=>
    apply (SimRun.of_steps_val ([]:List Nat) (Steps.refl (image:=verifyImage) start)).conseq le_rfl
    rintro t ys fee ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simpa only [List.append_nil] using initial,le_rfl⟩
  | cons k ks ih=>
    have h:=next start prior k ks initial
    have result:=h.bind (m₂:=(ks.map budget).sum)
      (ideal₂:=fun ans=>List.cons ans <$> HtOracle.vector f ks)
      (P₂:=fun _ ans _ t zs fee=>inv t (prior++zs) [] ∧ fee.cycles≤(ks.map cycles).sum)
      (fun t ans _ got _=>by
        have tail:=ih t (prior++[ans]) got.1
        apply ((tail.map (List.cons ans))).conseq le_rfl
        rintro u zs fee ⟨ys,⟨done,spent⟩,rfl⟩ _
        exact ⟨by simpa only [List.append_assoc,List.singleton_append] using done,spent⟩)
    have form : HtOracle.vector f (k::ks)=(f k >>= fun ans=>List.cons ans <$> HtOracle.vector f ks) :=by
      simp only [HtOracle.vector,map_eq_bind_pure_comp,Function.comp_def]
    rw [form]
    apply result.conseq le_rfl
    rintro t ys fee ⟨_,_,a,b,ha,_,hb,_,rfl⟩ _
    exact ⟨hb.1,Nat.add_le_add ha.2 hb.2⟩

#print axioms vector
end ShrincsGolfCandidate.Caps2833.Verify.VectorRun
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.EndRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 650000

def chainN (z:Layer) (rank:Nat) (k:Fin z.len):=z.cap k.val-digits z rank k.val

private theorem affine {α:Type} (xs:List α) (f:α→Nat) (a b:Nat):
    (xs.map (fun x=>a+b*f x)).sum=a*xs.length+b*(xs.map f).sum :=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,ih];ring

theorem total (r:Bool) (l:Fin 4) (rank:Nat) (inside:rank<(params r l.val).words) :
    let z:=params r l.val
    ((List.ofFn (fun j:Fin z.len=>j)).map (chainN z rank)).sum=z.caps.sum-z.weight :=by
  let z:=params r l.val
  let h:Hash:=fun _=>0
  have count:=OracleCosts.ends_blocks h r l 0 0 rank [] inside
  rw [Counts.chainBlocks_exact r l rank inside] at count
  unfold HtOracle.ends at count
  rw [OracleCosts.vector_blocks] at count
  simp only [OracleCosts.chain_blocks] at count
  exact count

/-- Cost of the concrete RV digit path (setup, hashes and endpoint store), over
    the exact nonlinear digits and in wire order for every accepted rank. -/
theorem vector (r:Bool) (l:Fin 4) (tree lf rank:Nat) (opens:List Nat)
    (inside:rank<(params r l.val).words)
    (inv:MachineState→List Nat→List (Fin (params r l.val).len)→Prop)
    (step:∀ s xs k ks,inv s xs (k::ks) →
      let z:=params r l.val
      let d:=digits z rank k.val
      SimRun verifyImage s (HtOracle.chain l lf tree k.val (chainN z rank k) d (opens[k.val]?.getD 0))
        (53+26*chainN z rank k)
        (fun t ans fee=>inv t (xs++[ans]) ks ∧ fee.cycles≤62+167*chainN z rank k))
    (s:MachineState) (initial:inv s [] (List.ofFn (fun k=>k))) :
    let z:=params r l.val
    SimRun verifyImage s (HtOracle.ends r l tree lf rank opens)
      (53*z.len+26*(z.caps.sum-z.weight))
      (fun t xs fee=>inv t xs [] ∧ fee.cycles≤62*z.len+167*(z.caps.sum-z.weight)) :=by
  let z:=params r l.val
  let xs:=List.ofFn (fun k:Fin z.len=>k)
  let f:=fun k:Fin z.len=>HtOracle.chain l lf tree k.val (chainN z rank k) (digits z rank k.val) (opens[k.val]?.getD 0)
  have joined:=VectorRun.vector f (fun k=>53+26*chainN z rank k) (fun k=>62+167*chainN z rank k) inv step s [] xs initial
  have all: (xs.map (chainN z rank)).sum=z.caps.sum-z.weight:=total r l rank inside
  have len:xs.length=z.len:=List.length_ofFn
  have mn:=(affine xs (chainN z rank) 53 26)
  have mc:=(affine xs (chainN z rank) 62 167)
  rw [len,all] at mn mc
  rw [mn] at joined
  apply joined.conseq le_rfl
  rintro t items price ⟨state,cost⟩ _
  exact ⟨state,by rwa [mc] at cost⟩

#print axioms vector
end ShrincsGolfCandidate.Caps2833.Verify.EndRun
end
