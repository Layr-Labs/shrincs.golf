import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Verify.MergeResult
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafLogical
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafSpills

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.DigitStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev sp : Word := 0xdffb30#64
abbrev src : Word := 0xdffb50#64
abbrev maskAddr : Word := 0xdffcc8#64
def slot (j : Fin 23) (k : Nat) : Word := src+BitVec.ofNat 64 (8*(2*j.val+k))
def index (i : Word) (k : Nat) : Word := (((i <<< 1)+BitVec.ofNat 64 k) <<< 32) >>> 29
def placement (j : Fin 23) : Prop :=
  src+index (.ofNat 64 j.val) 1=slot j 1 ∧ src+index (.ofNat 64 j.val) 2=slot j 2 ∧
  (slot j 1).toNat%8=0 ∧ (slot j 2).toNat%8=0 ∧
  accessValid (slot j 1) 8=true ∧ accessValid (slot j 2) 8=true ∧
  slot j 1≠slot j 2 ∧ slot j 1≠maskAddr ∧ slot j 2≠maskAddr

private theorem placed : ∀j,placement j := by unfold placement;decide +kernel

def saved (s : MachineState) := b23f0 (b23c0 s)

theorem run (s : MachineState) (pc : s.pc=0x23c0#64) (ss : s.getReg .x2=sp)
    (out : s.getReg .x23=src) (j : Fin 23) (sj : s.getReg .x30=.ofNat 64 j.val) :
    Steps signImage s 20 20 (saved s) := by
  obtain ⟨a,b,al,bl,av,bv,ab,am,bm⟩:=placed j
  let t:=b23c0 s
  have tstack:t.getReg .x2=sp:=ss
  have ts:t.getReg .x12=slot j 2:=by
    change s.getReg .x23+index (s.getReg .x30) 2=_
    rw [out,sj,b]
  have first:=b23c0_steps s pc (by
    simp [Result.obligs,b23c0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,out,sj] 
    all_goals fin_cases j <;> decide +kernel)
  have last:=b23f0_steps t rfl (by 
    simp [Result.obligs,b23f0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ts,tstack,sp,maskAddr] 
    all_goals exact ⟨Ne.symm bm,by decide,bv⟩)
  exact first.trans last

end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.DigitStore
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.DigitStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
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
  let t:=b23c0 s
  have as1:s.getReg .x23+index (s.getReg .x30) 1=slot j 1:=by rw [out,sj,one]
  have as2:t.getReg .x12=slot j 2:=by change s.getReg .x23+index (s.getReg .x30) 2=_;rw [out,sj,two]
  have m1 (a : Word) : t.getMem a=(if a=s.getReg .x23+index (s.getReg .x30) 1 then s.getReg .x10 else s.getMem a):=by
    simp only [t,b23c0,Result.toState_getMem,b23c0Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,out,sj,index]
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
  have m2 (u : MachineState) (a : Word) : (b23f0 u).getMem a=
      (if a=u.getReg .x2+408#64 then
         u.getMem (u.getReg .x2+408#64) ||| ((u.getReg .x11 >>> 15) <<< ((u.getReg .x30).toNat%64))
       else if a=u.getReg .x12 then u.getReg .x10 else u.getMem a) := by
    simp [b23f0,b23f0Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval]
  intro a
  change (b23f0 t).getMem a=_
  rw [m2]
  rw [ts,show sp+408#64=maskAddr from rfl,mask,idx,top,
    NodePacking.update _ _ _ low (NodePacking.top_bit _ bound) j.isLt,as2,mid,m1,as1,l]
  rfl

theorem next (s : MachineState) :
    (saved s).getReg .x30=s.getReg .x30+1 ∧ (saved s).pc=
      (if s.getReg .x30+1==s.getReg .x28 then 0x252c#64 else 0x2410#64) := ⟨rfl,rfl⟩

#print axioms words
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.DigitStore
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash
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
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrefix
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem pair_at (xs : List Nat) (i : Nat) (h : i<xs.length) :
    (ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs)[2*i]?=some xs[i] ∧ (ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs)[2*i+1]?=some (xs[i]/2^64) := by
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
      BitVec.ofNat 64 (((ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs++List.replicate (46-(ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs).length) 0++[high xs])[k]?).getD 0)
    by_cases inBody:k<2*xs.length
    · have hsmall:k<(ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs++List.replicate (46-(ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs).length) 0).length:=by simp;omega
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
    · have padded:(ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs++List.replicate (46-(ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs).length) 0).length=46 := by simp;omega
      by_cases last:k=46
      · subst k
        rw [append_right_at _ _ _ (by omega),padded]
        exact state.transposed
      · have range:k<46:=by omega
        rw [append_at _ _ _ (by omega),append_right_at _ _ _ (by omega)]
        have h1:k-(ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs).length<46-(ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs).length:=by omega
        have h2:k-(ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs).length<(List.replicate (46-(ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash.body xs).length) 0).length:=by simpa using h1
        rw [List.getElem?_eq_getElem h2,List.getElem_replicate]
        exact state.padding ⟨k+1,by omega⟩ (by change 2*n<k+1;omega)

#print axioms State.finished
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrefix
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafInitialize
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev pad (k:Fin 7):Word := LeafPrologue.sp+BitVec.ofNat 64 (360+8*k.val)

theorem clear (s:MachineState) (stk:s.getReg .x2=LeafPrologue.sp) (k:Fin 7) :
    (b22c8 s).getMem (pad k)=0#64 :=by
  simp only [b22c8,Result.toState_getMem,b22c8Sym.res,memEval,Addr.eval,E.eval,stk]
  fin_cases k <;>rfl

theorem zeros (s:MachineState) (stk:s.getReg .x2=LeafPrologue.caller) :
    ∀k:Fin 7,(LeafPrologue.lengthState s).getMem (pad k)=0#64 :=by
  have sp:(b2298 s).getReg .x2=LeafPrologue.sp:=by change s.getReg .x2+0xfffffffffffffda0#64=_;rw [stk];rfl
  exact clear (b2298 s) sp

theorem write (s:MachineState) (stk:s.getReg .x2=LeafPrologue.sp) (l lf tree:Nat)
    (layer:s.getReg .x8=.ofNat 64 (256*l+4096*lf)) (site:s.getReg .x14=.ofNat 64 tree) :
    (b2320 s).getMem LeafHash.src=BitVec.ofNat 64 (28+256*l+4096*lf+2^24*tree) ∧
    ∀k:Fin 7,(b2320 s).getMem (pad k)=s.getMem (pad k) :=by
  have addr:s.getReg .x2+32#64=LeafHash.src:=by rw [stk];rfl
  constructor
  · simp only [b2320,Result.toState_getMem,b2320Sym.res,memEval,E.eval,Addr.eval,BinOp.eval,addr,if_true,layer,site]
    change (BitVec.ofNat 64 tree <<< 24)+BitVec.ofNat 64 (256*l+4096*lf)+BitVec.ofNat 64 28=_
    rw [show (BitVec.ofNat 64 tree <<< 24)=BitVec.ofNat 64 (tree*2^24) by
      apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega]
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64);omega
  · intro k
    have ne:∀i:Fin 7,pad i≠LeafHash.src:=by decide +kernel
    simp only [b2320,Result.toState_getMem,b2320Sym.res,memEval,Addr.eval,E.eval,addr,if_neg (ne k)]

theorem rest (s:MachineState) (r:Bool) (k:Fin 4) (x:Word) :
    (LeafBegin.ready s r k).getMem x=(b2320 s).getMem x :=by
  by_cases h:LeafBegin.branch r k=true
  · rw [LeafBegin.ready,LeafBegin.picked,if_pos h];rfl
  · rw [LeafBegin.ready,LeafBegin.picked,if_neg h];rfl

theorem empty (s:MachineState) (r:Bool) (k:Fin 4) (lf tree:Nat) (stk:s.getReg .x2=LeafPrologue.sp)
    (layer:s.getReg .x8=.ofNat 64 (256*k.val+4096*lf)) (site:s.getReg .x14=.ofNat 64 tree)
    (q:∀i:Fin 7,s.getMem (pad i)=0#64) :
    LeafPrefix.State (LeafBegin.ready s r k) [] (params r k.val).len k.val lf tree :=by
  have limits:∀(r:Bool) (k:Fin 4),20≤(params r k.val).len ∧ (params r k.val).len≤23:=by intro r (k:Fin 4);cases r <;>fin_cases k <;>decide +kernel
  obtain ⟨header,pads⟩:=write s stk k.val lf tree layer site
  refine ⟨⟨by simp,(limits r k).2⟩,by simp,(rest s r k _).trans header,?_,?_,?_⟩
  · intro x;exact Fin.elim0 x
  · intro i late
    have lo:41≤ i.val:=by have z:=(limits r k).1;omega
    let j:Fin 7:=⟨i.val-41,by have z:=i.isLt;omega⟩
    have atPos: LeafHash.src+BitVec.ofNat 64 (8*i.val)=pad j:=by
      change BitVec.ofNat 64 14678864+BitVec.ofNat 64 _=BitVec.ofNat 64 14678832+BitVec.ofNat 64 _
      rw [←BitVec.ofNat_add,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);dsimp [j];omega
    rw [atPos,rest,pads,q];rfl
  · change (LeafBegin.ready s r k).getMem (pad 6)=0#64
    rw [rest,pads,q]

#check empty
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafInitialize
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafInitialize
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def away (x:Word) := x.toNat<LeafPrologue.sp.toNat ∨ LeafPrologue.caller.toNat≤x.toNat

theorem prologue_memory (s:MachineState) (stk:s.getReg .x2=LeafPrologue.caller) (x:Word) (hx:away x) :
    (LeafPrologue.lengthState s).getMem x=s.getMem x :=by
  exact LeafPrologue.outside s stk x hx

theorem setup_memory (s:MachineState) (r:Bool) (k:Fin 4) (stk:s.getReg .x2=LeafPrologue.sp)
    (x:Word) (hx:x≠LeafHash.src) : (LeafBegin.ready s r k).getMem x=s.getMem x:=by
  rw [rest]
  have atSrc:s.getReg .x2+32#64=LeafHash.src:=by rw [stk];rfl
  simp only [b2320,b2320Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,atSrc,if_neg hx]

theorem ready_memory (s:MachineState) (r:Bool) (k:Fin 4) (stk:s.getReg .x2=LeafPrologue.caller)
    (x:Word) (hx:away x) : (LeafBegin.ready (LeafPrologue.lengthState s) r k).getMem x=s.getMem x :=by
  have ss:(LeafPrologue.lengthState s).getReg .x2=LeafPrologue.sp:=by change s.getReg .x2+0xfffffffffffffda0#64=_;rw [stk];rfl
  have ne:x≠LeafHash.src:=by rintro rfl;exact (by unfold away;decide : ¬away LeafHash.src) hx
  exact (setup_memory _ _ _ ss x ne).trans (prologue_memory s stk x hx)

theorem ready_saves (s:MachineState) (r:Bool) (k:Fin 4) (stk:s.getReg .x2=LeafPrologue.caller) :
    LeafHash.Saved s (LeafBegin.ready (LeafPrologue.lengthState s) r k) :=by
  have ss:(LeafPrologue.lengthState s).getReg .x2=LeafPrologue.sp:=by change s.getReg .x2+0xfffffffffffffda0#64=_;rw [stk];rfl
  intro q o sl
  have ne:LeafHash.sp+BitVec.ofNat 64 o≠LeafHash.src:=by cases q <;>simp [LeafHash.slot] at sl <;>subst o <;>decide +kernel
  exact (setup_memory _ _ _ ss _ ne).trans (LeafPrologue.saved s stk q o sl)

#check ready_memory
#check ready_saves
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafInitialize
end
