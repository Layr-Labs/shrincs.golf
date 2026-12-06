import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA
import ShrincsGolfCandidate.Caps2833.Verify.MergeResult
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLogical
import ShrincsGolfCandidate.Caps2833.Signer.DigestInput
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafSpills
import ShrincsGolfCandidate.Caps2833.Signer.CopyTriple

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.DigitStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev sp : Word := 0xdffc80#64
abbrev src : Word := 0xdffca0#64
abbrev maskAddr : Word := 0xdffe18#64
def slot (j : Fin 23) (k : Nat) : Word := src+BitVec.ofNat 64 (8*(2*j.val+k))
def index (i : Word) (k : Nat) : Word := (((i <<< 1)+BitVec.ofNat 64 k) <<< 32) >>> 29
def placement (j : Fin 23) : Prop :=
  src+index (.ofNat 64 j.val) 1=slot j 1 ∧ src+index (.ofNat 64 j.val) 2=slot j 2 ∧
  (slot j 1).toNat%8=0 ∧ (slot j 2).toNat%8=0 ∧
  accessValid (slot j 1) 8=true ∧ accessValid (slot j 2) 8=true ∧
  slot j 1≠slot j 2 ∧ slot j 1≠maskAddr ∧ slot j 2≠maskAddr

private theorem placed : ∀j,placement j := by unfold placement;decide +kernel

def saved (s : MachineState) := b17c8 (b1798 s)

theorem run (s : MachineState) (pc : s.pc=0x1798#64) (ss : s.getReg .x2=sp)
    (out : s.getReg .x23=src) (j : Fin 23) (sj : s.getReg .x30=.ofNat 64 j.val) :
    Steps keygenImage s 20 20 (saved s) := by
  obtain ⟨a,b,al,bl,av,bv,ab,am,bm⟩:=placed j
  let t:=b1798 s
  have tstack:t.getReg .x2=sp:=ss
  have ts:t.getReg .x12=slot j 2:=by
    change s.getReg .x23+index (s.getReg .x30) 2=_
    rw [out,sj,b]
  have first:=b1798_steps s pc (by
    simp [Result.obligs,b1798Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,out,sj] 
    all_goals fin_cases j <;> decide +kernel)
  have last:=b17c8_steps t rfl (by 
    simp [Result.obligs,b17c8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ts,tstack,sp,maskAddr] 
    all_goals exact ⟨Ne.symm bm,by decide,bv⟩)
  exact first.trans last

end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.DigitStore
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.DigitStore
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
  let t:=b1798 s
  have as1:s.getReg .x23+index (s.getReg .x30) 1=slot j 1:=by rw [out,sj,one]
  have as2:t.getReg .x12=slot j 2:=by change s.getReg .x23+index (s.getReg .x30) 2=_;rw [out,sj,two]
  have m1 (a : Word) : t.getMem a=(if a=s.getReg .x23+index (s.getReg .x30) 1 then s.getReg .x10 else s.getMem a):=by
    simp only [t,b1798,Result.toState_getMem,b1798Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,out,sj,index]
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
  have m2 (u : MachineState) (a : Word) : (b17c8 u).getMem a=
      (if a=u.getReg .x2+408#64 then
         u.getMem (u.getReg .x2+408#64) ||| ((u.getReg .x11 >>> 15) <<< ((u.getReg .x30).toNat%64))
       else if a=u.getReg .x12 then u.getReg .x10 else u.getMem a) := by
    simp [b17c8,b17c8Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval]
  intro a
  change (b17c8 t).getMem a=_
  rw [m2]
  rw [ts,show sp+408#64=maskAddr from rfl,mask,idx,top,
    NodePacking.update _ _ _ low (NodePacking.top_bit _ bound) j.isLt,as2,mid,m1,as1,l]
  rfl

theorem next (s : MachineState) :
    (saved s).getReg .x30=s.getReg .x30+1 ∧ (saved s).pc=
      (if s.getReg .x30+1==s.getReg .x28 then 0x1904#64 else 0x17e8#64) := ⟨rfl,rfl⟩

#print axioms words
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.DigitStore
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash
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
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrefix
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem pair_at (xs : List Nat) (i : Nat) (h : i<xs.length) :
    (ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs)[2*i]?=some xs[i] ∧ (ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs)[2*i+1]?=some (xs[i]/2^64) := by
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
      BitVec.ofNat 64 (((ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs++List.replicate (46-(ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs).length) 0++[high xs])[k]?).getD 0)
    by_cases inBody:k<2*xs.length
    · have hsmall:k<(ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs++List.replicate (46-(ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs).length) 0).length:=by simp;omega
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
    · have padded:(ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs++List.replicate (46-(ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs).length) 0).length=46 := by simp;omega
      by_cases last:k=46
      · subst k
        rw [append_right_at _ _ _ (by omega),padded]
        exact state.transposed
      · have range:k<46:=by omega
        rw [append_at _ _ _ (by omega),append_right_at _ _ _ (by omega)]
        have h1:k-(ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs).length<46-(ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs).length:=by omega
        have h2:k-(ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs).length<(List.replicate (46-(ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash.body xs).length) 0).length:=by simpa using h1
        rw [List.getElem?_eq_getElem h2,List.getElem_replicate]
        exact state.padding ⟨k+1,by omega⟩ (by change 2*n<k+1;omega)

#print axioms State.finished
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrefix
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafInitialize
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev pad (k:Fin 7):Word := LeafPrologue.sp+BitVec.ofNat 64 (360+8*k.val)

theorem clear (s:MachineState) (stk:s.getReg .x2=LeafPrologue.sp) (k:Fin 7) :
    (b16a0 s).getMem (pad k)=0#64 :=by
  simp only [b16a0,Result.toState_getMem,b16a0Sym.res,memEval,Addr.eval,E.eval,stk]
  fin_cases k <;>rfl

theorem zeros (s:MachineState) (stk:s.getReg .x2=LeafPrologue.caller) :
    ∀k:Fin 7,(LeafPrologue.lengthState s).getMem (pad k)=0#64 :=by
  have sp:(b1670 s).getReg .x2=LeafPrologue.sp:=by change s.getReg .x2+0xfffffffffffffda0#64=_;rw [stk];rfl
  exact clear (b1670 s) sp

theorem write (s:MachineState) (stk:s.getReg .x2=LeafPrologue.sp) (l lf tree:Nat)
    (layer:s.getReg .x8=.ofNat 64 (256*l+4096*lf)) (site:s.getReg .x14=.ofNat 64 tree) :
    (b16f8 s).getMem LeafHash.src=BitVec.ofNat 64 (28+256*l+4096*lf+2^24*tree) ∧
    ∀k:Fin 7,(b16f8 s).getMem (pad k)=s.getMem (pad k) :=by
  have addr:s.getReg .x2+32#64=LeafHash.src:=by rw [stk];rfl
  constructor
  · simp only [b16f8,Result.toState_getMem,b16f8Sym.res,memEval,E.eval,Addr.eval,BinOp.eval,addr,if_true,layer,site]
    change (BitVec.ofNat 64 tree <<< 24)+BitVec.ofNat 64 (256*l+4096*lf)+BitVec.ofNat 64 28=_
    rw [show (BitVec.ofNat 64 tree <<< 24)=BitVec.ofNat 64 (tree*2^24) by
      apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega]
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64);omega
  · intro k
    have ne:∀i:Fin 7,pad i≠LeafHash.src:=by decide +kernel
    simp only [b16f8,Result.toState_getMem,b16f8Sym.res,memEval,Addr.eval,E.eval,addr,if_neg (ne k)]

theorem rest (s:MachineState) (r:Bool) (k:Fin 4) (x:Word) :
    (LeafBegin.ready s r k).getMem x=(b16f8 s).getMem x :=by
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
      change BitVec.ofNat 64 14679200+BitVec.ofNat 64 _=BitVec.ofNat 64 14679168+BitVec.ofNat 64 _
      rw [←BitVec.ofNat_add,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);dsimp [j];omega
    rw [atPos,rest,pads,q];rfl
  · change (LeafBegin.ready s r k).getMem (pad 6)=0#64
    rw [rest,pads,q]

#check empty
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafInitialize
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafInitialize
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
  simp only [b16f8,b16f8Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,atSrc,if_neg hx]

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
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafInitialize
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/-- Only the accumulator and SHA temporaries are overwritten by the complete private-mode digit. -/
def registerChanges : List Reg := [.x5,.x10,.x11,.x12,.x24,.x25,.x26,.x27]

theorem readyReg (s:MachineState) (r:Reg) (h:r ∉ registerChanges) : (ready s).getReg r=s.getReg r := by
  have q2410 (u:MachineState) : (b17e8 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b17e8Sym.res.st) (by decide +kernel) u _ r h
  have q2428 (u:MachineState) : (b1800 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1800Sym.res.st) (by decide +kernel) u _ r h
  have q243c (u:MachineState) : (b1814 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1814Sym.res.st) (by decide +kernel) u _ r h
  have q2450 (u:MachineState) : (b1828 u).getReg r=u.getReg r:=
    (setPC_regsPreserved registerChanges _ _ r h).trans (setReg_regsPreserved (clob:=registerChanges) (rd:=.x25) (by decide) u _ r h)
  have q2454 (u:MachineState) : (b182c u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b182cSym.res.st) (by decide +kernel) u _ r h
  have q2464 (u:MachineState) : (b183c u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b183cSym.res.st) (by decide +kernel) u _ r h
  have q248c (u:MachineState) : (b1864 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1864Sym.res.st) (by decide +kernel) u _ r h
  have q249c (u:MachineState) : (b1874 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1874Sym.res.st) (by decide +kernel) u _ r h
  have q24a0 (u:MachineState) : (b1878 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1878Sym.res.st) (by decide +kernel) u _ r h
  exact (q24a0 _).trans ((q249c _).trans ((q248c _).trans ((q2464 _).trans ((q2454 _).trans ((q2450 _).trans ((q243c _).trans ((q2428 _).trans (q2410 s))))))))

private theorem memory (s:MachineState) (ss:s.getReg .x2=Chain.sp) (last:s.getReg .x31=Chain.sp+480#64)
    (x:Word) (hx:Outside x) : (b183c s).getMem x=s.getMem x := by
  change memEval s b183cSym.res.st.mem x=_
  apply memEval_eq_of_ne;intro e he
  simp only [b183cSym.res,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Addr.eval,E.eval,ss,last];rintro rfl;exact absurd hx (by unfold Outside;decide)

theorem readyMem (s:MachineState) (ss:s.getReg .x2=Chain.sp) (last:s.getReg .x31=Chain.sp+480#64)
    (x:Word) (out:Outside x) : (ready s).getMem x=s.getMem x := by
  let t:=b182c (SeedLoad.finish s)
  change (b183c t).getMem x=s.getMem x
  exact memory t ss last x out

theorem saved_regs (s:MachineState) (r:Reg) (nr:r∉.x30::registerChanges) :
    (DigitStore.saved s).getReg r=s.getReg r := by
  have a (u:MachineState) : (b1798 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1798Sym.res.st) (by decide +kernel) u _ r nr
  have b (u:MachineState) : (b17c8 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b17c8Sym.res.st) (by decide +kernel) u _ r nr
  exact (b _).trans (a s)

theorem unchanged (s:MachineState) (l lf tree ch:Nat) (w:Work s l lf tree ch) {t : MachineState}
    (regs:RegsPreserved clobbered (ready s) t) (mem:∀a, Outside a→t.getMem a=(ready s).getMem a) :
    (∀r,r∉registerChanges→t.getReg r=s.getReg r) ∧ (∀a,Outside a→t.getMem a=s.getMem a) := by
  refine ⟨?_,fun a out=>(mem a out).trans (readyMem s w.stack w.last a out)⟩
  intro r nr
  have nc:r∉clobbered:=by intro inside;apply nr;cases r <;>first|decide|exact False.elim (by simpa [clobbered] using inside)
  exact (regs r nc).trans (readyReg s r nr)

#check unchanged
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem transport {s t : MachineState} {xs : List Nat} {n l lf tree : Nat}
    (prior : LeafPrefix.State s xs n l lf tree) (frame : ∀a,Outside a→t.getMem a=s.getMem a) :
    LeafPrefix.State t xs n l lf tree := by
  refine ⟨prior.bounds,prior.canonical,(frame _ (by unfold Outside;decide)).trans prior.header,?_,?_,
    (frame _ (by unfold Outside;decide)).trans prior.transposed⟩
  · intro j
    let k:Fin 23:=⟨j.val,by have :=j.isLt;have :=prior.bounds;omega⟩
    have low:∀ k:Fin 23, Outside (DigitStore.slot k 1) ∧ Outside (DigitStore.slot k 2):=by
      unfold Outside DigitStore.slot;decide +kernel
    exact ⟨(frame _ (low k).1).trans (prior.nodes j).1,(frame _ (low k).2).trans (prior.nodes j).2⟩
  · intro i late
    have ok : ∀ j:Fin 47, Outside (LeafHash.src+BitVec.ofNat 64 (8*j.val)):=by unfold Outside;decide +kernel
    exact (frame _ (ok i)).trans (prior.padding i late)

def slots (k : Fin 23) (x : Word) : Prop :=
  x≠DigitStore.maskAddr ∧ x≠DigitStore.slot k 2 ∧ x≠DigitStore.slot k 1

/-- One complete chronological noncapture digit performs its physical seed read, all n SHA
calls, node projection, bit transposition and the actual last/next-chain branch. -/
theorem one (s : MachineState) (pc:s.pc=0x17e8#64) (i : Fin 23552)
    (l lf tree:Nat) (k:Fin 23) (n v len : Nat) (w : Work s l lf tree k) (src : SeedLoad.Source s i)
    (cap : (s.getWord32 (SeedLoad.capAddr s)).zeroExtend 64=BitVec.ofNat 64 n)
    (positive : 0<n) (small : n<70) (bound : v<Logical.ChainSize)
    (value : (s.getMem (SeedLoad.addr i),s.getMem (SeedLoad.addr i+8),s.getMem (SeedLoad.addr i+16))=nodeOf v)
    (out:s.getReg .x23=DigitStore.src) (max:s.getReg .x28=.ofNat 64 len)
    (xs:List Nat) (pr:LeafPrefix.State s xs len l lf tree) (index:xs.length=k.val) (active:k.val<len) :
    SimRun keygenImage s (chainProgram l tree lf k n 0 v) (53+26*n) (fun u ans z=>
      u.pc=(if k.val+1=len then 0x1904#64 else 0x17e8#64) ∧ u.getReg .x30=.ofNat 64 (k.val+1) ∧
      LeafPrefix.State u (xs++[ans.last]) len l lf tree ∧ ans.last<Logical.ChainSize ∧
      (∀ r,r ∉ .x30::registerChanges→u.getReg r=s.getReg r) ∧
      (∀ a,Outside a→slots k a→u.getMem a=s.getMem a) ∧ z=⟨53+26*n,62+167*n,n,n⟩) := by
  have body:=chain_run s pc i l lf tree k n v w src cap positive small bound value
  rw [show 53+26*n=33+26*n+20 by omega]
  apply body.then_steps_var (M:=20)
  rintro t ans fee ⟨here,node,size,frame,reg,mem,rfl⟩ _
  obtain ⟨gr,gm⟩:=unchanged s l lf tree k w reg mem
  have out':t.getReg .x23=DigitStore.src:=(gr _ (by decide)).trans out
  have idx':t.getReg .x30=.ofNat 64 k.val:=(gr _ (by decide)).trans w.index
  have len':t.getReg .x28=.ofNat 64 len:=(gr _ (by decide)).trans max
  have prt:=transport pr gm
  have bits:=LeafPrefix.high_small xs pr.canonical
  rw [index] at bits
  have write:=DigitStore.words t frame.stack out' k idx' ans.last (LeafHash.high xs) node size prt.transposed bits
  have snoc:=prt.snoc (by omega) ans.last size (by dsimp only;simpa only [index] using write)
  obtain ⟨nextReg,branch⟩:=DigitStore.next t
  rw [idx',len'] at branch
  have plus:BitVec.ofNat 64 k.val+1=BitVec.ofNat 64 (k.val+1):= by rw [BitVec.ofNat_add];rfl
  have same:(BitVec.ofNat 64 (k.val+1)==BitVec.ofNat 64 len)=decide (k.val+1=len):=by
    have a:=k.isLt;have q:=pr.bounds.2
    by_cases h:k.val+1=len
    · simp [h]
    · have ne:BitVec.ofNat 64 (k.val+1)≠BitVec.ofNat 64 len:=by
        intro e;have eq:=congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at eq;omega
      rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false h]
  refine ⟨20,20,_,by decide,DigitStore.run t here frame.stack out' k idx',?_,?_,snoc,size,?_,?_,?_⟩
  · simpa only [plus,same,decide_eq_true_eq] using branch
  · exact nextReg.trans (congrArg (·+1) idx' |>.trans plus)
  · intro r hr
    exact (saved_regs t r hr).trans (gr r (fun h=>hr (List.mem_cons_of_mem _ h)))
  · intro a ext neq
    rw [write,if_neg neq.1,if_neg neq.2.1,if_neg neq.2.2,gm a ext]
  · simp [ExecCost.add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

#check one
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def Cold (x:Word) : Prop := x.toNat<Chain.sp.toNat ∨ Chain.sp.toNat+512≤x.toNat

theorem cold (x:Word) (j:Fin 23) (c:Cold x) : Outside x ∧ slots j x := by
  have inside:∀j:Fin 23,¬Cold (DigitStore.slot j 1) ∧ ¬Cold (DigitStore.slot j 2):=by unfold Cold DigitStore.slot;decide +kernel
  have mid:¬Cold DigitStore.maskAddr:=by unfold Cold;decide
  constructor
  · rcases c with lo|hi
    · exact .inl (lt_of_lt_of_le lo (by decide))
    · exact .inr (le_trans (by decide) hi)
  · exact ⟨fun h=>mid (h ▸ c),fun h=>(inside j).2 (h ▸ c),fun h=>(inside j).1 (h ▸ c)⟩

structure Static (s:MachineState) (l lf tree origin len:Nat) (capBase:Word) : Prop where
  stack : s.getReg .x2=Chain.sp
  last : s.getReg .x31=Chain.sp+480#64
  noCapture : s.getReg .x19=0#64
  radix : s.getReg .x21=36079#64
  factor : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  head : s.getReg .x8=.ofNat 64 (24+256*l+4096*lf)
  treeWord : s.getReg .x14=.ofNat 64 tree
  seedOrigin : s.getReg .x29=.ofNat 64 origin
  base : s.getReg .x18=0x220000#64
  shift : s.getReg .x9=0x1800000000#64
  privateMode : s.getReg .x17=0#64
  out : s.getReg .x23=DigitStore.src
  lenReg : s.getReg .x28=.ofNat 64 len
  caps : s.getReg .x13=capBase

theorem Static.keep {s t:MachineState} {l lf tree origin len:Nat} {capBase:Word}
    (a:Static s l lf tree origin len capBase) (r:∀ r,r ∉ .x30::registerChanges→t.getReg r=s.getReg r) :
    Static t l lf tree origin len capBase := by
  constructor <;> first | exact (r _ (by decide)).trans a.stack | exact (r _ (by decide)).trans a.last |
    exact (r _ (by decide)).trans a.noCapture | exact (r _ (by decide)).trans a.radix | exact (r _ (by decide)).trans a.factor |
    exact (r _ (by decide)).trans a.stride | exact (r _ (by decide)).trans a.head | exact (r _ (by decide)).trans a.treeWord |
    exact (r _ (by decide)).trans a.seedOrigin | exact (r _ (by decide)).trans a.base | exact (r _ (by decide)).trans a.shift |
    exact (r _ (by decide)).trans a.privateMode | exact (r _ (by decide)).trans a.out | exact (r _ (by decide)).trans a.lenReg |
    exact (r _ (by decide)).trans a.caps

abbrev capAt (p:Word) (k:Nat) := p+BitVec.ofNat 64 (4*k)
structure Material (s:MachineState) (origin len:Nat) (capBase:Word) (lim seed:Nat→Nat) : Prop where
  room : origin+len≤23552
  widths(k:Nat)(hk:k<len) : 0<lim k ∧ lim k<70
  word(k:Nat)(hk:k<len) : (s.getWord32 (capAt capBase k)).zeroExtend 64=BitVec.ofNat 64 (lim k)
  span(k:Nat)(hk:k<len) : accessValid (capAt capBase k) 4=true ∧ Cold (alignToDword (capAt capBase k))
  valid(k:Nat)(hk:k<len) : seed k<Logical.ChainSize
  pool(k:Nat)(hk:k<len) : let p:=SeedLoad.addr (origin+k)
    (s.getMem p,s.getMem (p+8),s.getMem (p+16))=nodeOf (seed k)

theorem Material.keep {s t:MachineState} {o len:Nat} {p:Word} {lim seed:Nat→Nat} (m:Material s o len p lim seed)
    (f:∀x,Cold x→t.getMem x=s.getMem x) : Material t o len p lim seed := by
  refine ⟨m.room,m.widths,?_,m.span,m.valid,?_⟩
  · intro j hj;have same:t.getWord32 (capAt p j)=s.getWord32 (capAt p j):=by
      unfold MachineState.getWord32;rw [f _ (m.span j hj).2]
    rw [same];exact m.word j hj
  · intro k hk;dsimp only
    have H:=m.room
    have enough(i:Fin 3):Cold (SeedLoad.addr (o+k)+BitVec.ofNat 64 (8*i.val)):=by
      apply Or.inl
      have n:=i.isLt
      simp only [SeedLoad.addr,←BitVec.ofNat_add,BitVec.toNat_ofNat]
      change _ < 0xdffc80
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have zero:Cold (SeedLoad.addr (o+k)):=by simpa using enough 0
    rw [f _ zero,f _ (show Cold (SeedLoad.addr (o+k)+8) from enough 1),f _ (show Cold (SeedLoad.addr (o+k)+16) from enough 2)]
    exact m.pool k hk

theorem actualCap {s:MachineState} (idx:Nat) (p:Word) (r:s.getReg .x30=.ofNat 64 idx) (b:s.getReg .x13=p) :
    SeedLoad.capAddr s=capAt p idx := by
  rw [SeedLoad.capAddr,r,b];congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

#check Material.keep
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
end
