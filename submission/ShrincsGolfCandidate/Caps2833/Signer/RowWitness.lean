import ShrincsGolfCandidate.Caps2833.Signer.RowControl
import ShrincsGolfCandidate.Caps2833.Signer.TreeRaw
import ShrincsGolfCandidate.Caps2833.Signer.AuthLoop
import ShrincsGolfCandidate.Caps2833.Signer.LeafSite
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection OracleSpec OracleComp
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem certified (s:MachineState) (l tree d base n:Nat) (v:Nat→Logical.Dig)
    (lo:0<base) (slots:base+n≤1024) (width:n≤base) (nonzero:0<n)
    (pc:s.pc=0x16e0#64) (r:Cursor s l d tree base 0 n) (values:input s base 0 n v) :
    SimRun signImage s (batch (fun k=>ask (message l tree d v k)) n 0) (63*n)
      (fun t xs z=>Done s t l tree d base 0 n xs z ∧ (n=1 → rawAt t rootBuffer (xs.headD 0))) :=by
  by_cases singleRow:n=1
  · subst n
    let a:Fin 2047:=⟨2*(base+0),by omega⟩
    let b:Fin 2048:=⟨base+0,by omega⟩
    obtain ⟨left,right⟩:=values 0 le_rfl (by decide)
    have one:=merge_round s pc l d 0 tree r.toFixed a b r.first r.parent r.domain (v 0) (v 1) left right
    have mapped:=one.map (fun x:Logical.Dig=>[x])
    rw [map_eq_bind_pure_comp] at mapped
    simp only [batch,pure_bind]
    apply mapped.conseq (by decide)
    rintro u xs z ⟨raw,⟨rfl,node,frame,branch,rfl⟩,rfl⟩ _
    refine ⟨⟨?_,cursor_step raw r,⟨node,trivial⟩,rfl,single frame,merge_regs s raw,by simp⟩,?_⟩
    · simpa only [r.left,show (BitVec.ofNat 64 1)+0xffffffffffffffff#64=0#64 from rfl,if_true] using branch
    · intro _;exact final_raw s tree r.toFixed raw b r.parent rfl
  · have row:=run s l tree d base 0 n v lo (by omega) (by omega)
      (by rw [if_neg (Nat.ne_of_gt nonzero)];exact pc) r values
    apply row.conseq (Nat.le_refl _)
    intro t xs z done _;exact ⟨done,fun one=>False.elim (singleRow one)⟩

#check certified
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection OracleSpec OracleComp
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem segment (s:MachineState) (l:Fin 4) (h:Fin 10) (d tree:Nat) (v:Nat→Logical.Dig)
    (p:s.pc=0x16b0#64) (pre:Entry s l d tree h) (inc:s.getReg .x13=4096#64)
    (children:input s (2^h.val) 0 (extent l h) v) :
    SimRun signImage s (batch (fun j=>ask (message l.val tree d v j)) (extent l h) 0)
      (12+63*extent l h) (fun u xs z=>SegmentDone s u l h d tree xs z) :=by
  let t:=enterRow s l h
  obtain ⟨take,arrive⟩:=incoming s p l h d tree pre
  have carry:=init_carries s l h d tree pre inc
  obtain ⟨n,w,sz⟩:=bounds l h
  have kids:input t (2^h.val) 0 (extent l h) v:=by
    intro i start stop;obtain ⟨left,right⟩:=children i start stop
    exact ⟨read_node (entry_mem s l h) _ _ left,read_node (entry_mem s l h) _ _ right⟩
  have core:=certified t l.val tree d (2^h.val) (extent l h) v (by positivity) sz w n arrive (cursor_at s l h d tree pre) kids
  let N:=extent l h
  have whole:=SimRun.steps_then take core
  rw [show 12+63*extent l h=10+63*extent l h+2 by omega]
  apply whole.then_steps_var (M:=2)
  rintro u xs z ⟨c,⟨done,root⟩,_,rfl⟩ _
  have ct:=carry.keep done.cursor.toFixed done.regs
  obtain ⟨endRun,after,_,mem⟩:=close u done.pc l h d tree ct
  refine ⟨2,2,b17dc u,le_rfl,endRun,after,final_carries u done.pc l h d tree ct,?_,done.length,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.add_zero] using out_mem mem _ _ done.values
  · intro a ext dest apart;exact (mem a).trans ((done.side a ext dest (by simpa only [Nat.add_zero] using apart)).trans (entry_mem s l h a))
  · exact (done.regs .x8 (by decide)).trans (entry_regs s l h .x8 (by decide))
  · exact (done.regs .x26 (by decide)).trans (entry_regs s l h .x26 (by decide))
  · intro hr;have keep:=root hr;unfold rawAt;rw [mem,mem,mem,mem];exact keep
  · rw [done.bill];simp [ExecCost.add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;>omega

#check segment
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem positive (r:Bool)(k:Fin 4) : 0<height r k.val:=by decide +revert +kernel

theorem execute (s:MachineState) (p:s.pc=0x16b0#64) (r:Bool) (k:Fin 4) (tree:Nat) (ls:List LeafResult)
    (mode:Mode s r k 0 tree) (inputs:Loaded s r k ls) (d:Nat) (active:d≤height r k.val) :
    SimRun signImage s (rowsProgram r k.val tree ls d) (65000*d)
      (fun t rows z=>Snap s t r k d tree ls rows z) :=by
  induction d with
  | zero=>
    rw [rowsProgram]
    apply (SimRun.of_steps_val _ (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro u entries z ⟨rfl,rfl,rfl⟩ _
    have pos:=positive r k
    exact ⟨by rw [if_neg (by omega)];exact p,mode,(initial inputs).1,(initial inputs).2,rfl,rfl,fun eq=>by omega,fun _ _ _ _=>rfl,le_rfl⟩
  | succ d ih=>
    have act:d<height r k.val:=by omega
    let h:=index r k d
    let n:=rowWidth r k.val (d+1)
    have hwidth:Row.extent k h=n:=(measure r k d act).1
    have le:=Row.bounds k h
    have eqBase:2^h.val=base r k (d+1):=rfl
    let cont (old:Rows) : OracleComp HashSpec Rows := do
      let xs ← batch (fun j=>ask (Row.message k.val tree (d+1) (old d) j)) n 0
      pure (updated k d old ls xs)
    have all:=(ih (by omega)).bind (m₂:=12+63*n) (ideal₂:=cont)
      (P₂:=fun _ _ c t rows z=> Snap s t r k (d+1) tree ls rows (c.add z))
      (fun t old c prev _=>by
        have atStart:t.pc=0x16b0#64:=by simpa only [if_neg (Nat.ne_of_lt act)] using prev.pc
        have kids:Row.input t (2^h.val) 0 (Row.extent k h) (old d):=by
          rw [eqBase,hwidth];exact frame_input t r k d act old prev.data
        have one:=Row.segment t k h (d+1) tree (old d) atStart (setup r k d tree act prev.control) prev.control.stepTag kids
        have mapped:=one.map (updated k d old ls)
        rw [map_eq_bind_pure_comp] at mapped
        rw [hwidth] at mapped
        apply mapped.conseq (Nat.le_refl _)
        rintro u entries2 fee ⟨xs,pr,rfl⟩ _
        have outputs:Row.output u (base r k (d+1)) xs:=pr.values
        have side:Row.frame t u (base r k (d+1)) n:=by simpa only [eqBase,hwidth] using pr.side
        have len:xs.length=n:=pr.length.trans hwidth
        obtain ⟨data,carry⟩:=commit r k d act old ls xs prev.data prev.shallow len outputs side
        have final:=measure r k d act
        refine ⟨?_,moved r k d tree pr.control,data,carry,pr.keepLayer.trans prev.keepLayer,pr.keepSelected.trans prev.keepSelected,?_,?_,?_⟩
        · rw [pr.pc]
          by_cases done:d+1=height r k.val
          · rw [if_pos (final.2.1.mpr done),if_pos done]
          · rw [if_neg (fun eq=>done (final.2.1.mp eq)),if_neg done]
        · intro done
          have terminal:=pr.raw (final.2.2 done)
          have value:updated k d old ls xs (d+1) 0=xs.headD 0:=by
            cases xs <;>simp [updated,storeRow]
          rw [value];exact terminal
        · intro a sc rb outside
          have fits:base r k (d+1)+n≤2048:=by rw [←eqBase,←hwidth];omega
          exact (side _ sc rb (external_free _ _ fits _ outside)).trans (prev.mem a sc rb outside)
        · have cost:=pr.fees
          have prv:=prev.time
          simp only [cost,ExecCost.add,ORACLE_QUERY_RISCV_CYCLES]
          omega)
    rw [rowsProgram]
    apply all.conseq (by rw [←hwidth];omega)
    rintro t rows fee ⟨u,v,c1,c2,_,_,ready,_,rfl⟩ _
    exact ready

#print axioms execute
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes TreeHash.RowsArena
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/-- Canonical row lookup for a one-based binary heap. Only live cells will be read. -/
def flatten (h:Nat) (rows:Rows) (i:Nat):Dig:=rows (h-i.log2) (i-2^i.log2)

theorem flatten_row (h d:Nat) (rows:Rows) (j:Nat) (hd:d≤h) (hj:j<2^(h-d)) :
    flatten h rows (2^(h-d)+j)=rows d j:=by
  have pos:0<(2:Nat)^(h-d):=Nat.two_pow_pos _
  have log:(2^(h-d)+j).log2=h-d:= (Nat.log2_eq_iff (by omega)).2 ⟨by omega,by rw [pow_succ];omega⟩
  simp only [flatten,log,show h-(h-d)=d by omega,Nat.add_sub_cancel_left]

theorem path_loaded {s:MachineState} (r:Bool) (k:Fin 4) (rows:Rows)
    (ready:Ready s r k (height r k.val) rows) (n level index:Nat)
    (size:level+n=height r k.val) (bounds:index<2^n) (valid:Live r k.val level index):
    livePath s (flatten (height r k.val) rows) n (2^n+index):=by
  induction n generalizing level index with
  | zero=>trivial
  | succ n ih=>
    have lim:=live_up r k.val level index (by omega) valid
    have sib:sibling index<2^(n+1):=by unfold sibling;rw [pow_succ] at bounds ⊢;split <;>omega
    have span:height r k.val-level=n+1:=by omega
    rw [livePath,sibling_row,next_row]
    refine ⟨?_,ih (level+1) (index/2) (by omega) (by rw [pow_succ] at bounds;omega) lim.2⟩
    have here:=ready level (by omega) (sibling index) lim.1
    unfold base at here
    rw [←span,flatten_row _ _ _ _ (by omega) (by rwa [span])]
    exact here

theorem selected_live_path {s:MachineState} (p:Logical.Position) (k:Fin 4) (rows:Rows)
    (ready:Ready s (route p) k (height (route p) k.val) rows):
    let r:=route p
    let index:=leaf r k.val (leafId p k)
    let len:=(params r k.val).height
    let heap:=flatten (height r k.val) rows
    livePath s heap len index ∧ fromHeap heap len index=siblings rows len (firstLevel p k) (pathIndex p k):=by
  dsimp only
  rw [(origin p k).1]
  have size:=(origin p k).2
  exact ⟨path_loaded (route p) k rows ready _ _ _ size (pathIndex_lt p k) (selected_live p k),
    read_path _ _ _ _ _ (pathIndex_lt p k) (by
      intro d hd j hj
      have e:(params (route p) k.val).height-d=height (route p) k.val-(firstLevel p k+d):=by omega
      rw [e] at hj ⊢
      exact flatten_row _ _ _ _ (by omega) hj)⟩

#print axioms selected_live_path
end ShrincsGolfCandidate.Caps2833.Signer.Heap
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Pick (s t:MachineState) (r:Bool) (k:Fin 4) (j:Nat):Prop where
  pc : t.pc=0x1818#64
  index : t.getReg .x12=.ofNat 64 (leaf r k.val j)
  layer : t.getReg .x8=.ofNat 64 k.val
  stack : t.getReg .x2=0xdffd90#64
  frame(a:Word) : t.getMem a=s.getMem a

private theorem extend (a b:Nat) (hn:a+b<2^31):
    (((BitVec.ofNat 64 a).truncate 32+(BitVec.ofNat 64 b).truncate 32).signExtend 64)=BitVec.ofNat 64 (a+b):=by
  let v:BitVec 32:=(BitVec.ofNat 64 a).truncate 32+(BitVec.ofNat 64 b).truncate 32
  have num:v.toNat=a+b:=by
    simp only [v,BitVec.truncate,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  have ms:v.msb=false:=by rw [BitVec.msb_eq_decide,num];exact decide_eq_false (by omega)
  change v.signExtend 64=_
  rw [BitVec.signExtend_eq_setWidth_of_msb_false ms]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,num,BitVec.toNat_ofNat]

private theorem index_math (r:Bool) (k:Fin 4) (j:Fin 1024):
  (BitVec.ofNat 64 j.val).slt 0#64=false ∧
  (123#64).ult (.ofNat 64 j.val)=decide (124≤j.val) ∧
  (j.val<124 → (BitVec.ofNat 64 j.val ||| 512#64)=BitVec.ofNat 64 (512+j.val)) ∧
  (((BitVec.ofNat 64 j.val).truncate 32+194#32).signExtend 64)=BitVec.ofNat 64 (194+j.val) ∧
  (((BitVec.ofNat 64 (2^height r k.val)).truncate 32+(BitVec.ofNat 64 j.val).truncate 32).signExtend 64)=BitVec.ofNat 64 (2^height r k.val+j.val) ∧
  (BitVec.ofNat 64 (2^height r k.val+j.val)).ult 2#64=false:=by
  have lim:=j.isLt
  have upper:=(TreeHash.RowsArena.capacity r k).2
  have lower:∀(b:Bool)(i:Fin 4),2≤2^height b i.val:=by decide +kernel
  have low:=lower r k
  have j64:j.val<2^64:=by omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [BitVec.slt_zero_eq_msb,BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt j64];exact decide_eq_false (by omega)
  · change decide (123<(BitVec.ofNat 64 j.val).toNat)=_;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt j64];rfl
  · intro cut
    have facts:∀z:Fin 124,(BitVec.ofNat 64 z.val ||| 512#64)=.ofNat 64 (512+z.val):=by decide +kernel
    exact facts ⟨j.val,cut⟩
  · exact (extend j.val 194 (by omega)).trans (by rw [Nat.add_comm])
  · exact extend _ _ (by omega)
  · change decide ((BitVec.ofNat 64 (2^height r k.val+j.val)).toNat<2)=false
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2^height r k.val+j.val<2^64)];exact decide_eq_false (by omega)

theorem pick (s:MachineState) (r:Bool) (k:Fin 4) (j:Fin 1024)
    (pc:s.pc=0x17e4#64) (stk:s.getReg .x2=0xdffd90#64) (l:s.getReg .x8=.ofNat 64 k.val)
    (which:s.getReg .x26=.ofNat 64 j.val) (bias:k.val≠3 → s.getMem (0xdffd90#64+8#64)=.ofNat 64 (2^height r k.val)):
    ∃n t,n≤7 ∧ Steps signImage s n n t ∧ Pick s t r k j.val:=by
  let a:=b17e4 s
  let b:=b17e8 a
  obtain ⟨neg,upper,lor,plus,merge,atleast⟩:=index_math r k j
  have ap:a.pc=0x17e8#64:=by change (if (s.getReg .x26).slt 0#64 then _ else _)=_;rw [which,neg];rfl
  have front:Steps signImage s 3 3 b:=(b17e4_steps s pc (by trivial)).trans (b17e8_steps a ap (by trivial))
  have eq:(s.getReg .x8==3#64)=decide (k.val=3):=by rw [l];exact (by decide +kernel : ∀j:Fin 4,(BitVec.ofNat 64 j.val==3#64)=decide (j.val=3)) k
  by_cases top:k.val=3
  · have bp:b.pc=0x17f0#64:=by change (if s.getReg .x8 != 3#64 then _ else _)=_;simp [bne,eq,top,E.eval]
    let u:=b17f0 b
    have cs:=b17f0_steps b bp (by trivial)
    by_cases small:j.val<124
    · have br:u.pc=0x17f8#64:=by change (if (123#64).ult (s.getReg .x26) then _ else _)=_;rw [which,upper,decide_eq_false (by omega : ¬124≤j.val)];rfl
      have value:(b17f8 u).getReg .x12=.ofNat 64 (leaf r k.val j.val):=by
        change s.getReg .x26 ||| 512#64=_;rw [which,lor small,leaf,if_pos top,if_pos small]
      exact ⟨7,_,le_rfl,(front.trans cs).trans (b17f8_steps u br (by trivial)),rfl,value,l,stk,fun _=>rfl⟩
    · have br:u.pc=0x1814#64:=by change (if (123#64).ult (s.getReg .x26) then _ else _)=_;rw [which,upper,decide_eq_true (by omega : 124≤j.val)];rfl
      have value:(b1814 u).getReg .x12=.ofNat 64 (leaf r k.val j.val):=by
        change (((s.getReg .x26).truncate 32+194#32).signExtend 64)=_
        rw [which,plus,leaf,if_pos top,if_neg small];congr 1;omega
      exact ⟨6,_,by decide,(front.trans cs).trans (b1814_steps u br (by trivial)),rfl,value,l,stk,fun _=>rfl⟩
  · have bp:b.pc=0x1800#64:=by change (if s.getReg .x8 != 3#64 then _ else _)=_;simp [bne,eq,top,E.eval]
    have bstack:b.getReg .x2=0xdffd90#64:=stk
    have good:=b1800_steps b bp (by simp [Result.obligs,b1800Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,bstack] <;>decide)
    have value:(b1800 b).getReg .x12=.ofNat 64 (leaf r k.val j.val):=by
      change (((s.getMem (s.getReg .x2+8#64)).truncate 32+(s.getReg .x26).truncate 32).signExtend 64)=_
      rw [stk,bias top,which,merge,leaf,if_neg top]
    have br:(b1800 b).pc=0x1818#64:=by
      change (if !((((s.getMem (s.getReg .x2+8#64)).truncate 32+(s.getReg .x26).truncate 32).signExtend 64).ult 2#64) then _ else _)=_
      rw [stk,bias top,which,merge,atleast];rfl
    exact ⟨7,_,le_rfl,front.trans good,br,value,l,stk,fun _=>rfl⟩

#print axioms pick
end ShrincsGolfCandidate.Caps2833.Signer.Heap
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000

def merkleValue (v:Nat):Word×Word×Word:=(.ofNat 64 v,.ofNat 64 (v/2^64%2^48),.ofNat 64 (v/2^112))
theorem fields(raw:Dig):triple 48 raw=merkleValue (project 112 raw):=by
  let t:=triple 48 raw
  have a:=t.1.isLt
  have b:t.2.1.toNat<2^48:=by
    change (((ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 1)<<<16)>>>16).toNat<2^48
    rw [bv_shl_shr_toNat _ _ (by decide)];exact Nat.mod_lt _ (by decide)
  have c:=t.2.2.isLt
  have v:t.1.toNat+2^64*t.2.1.toNat+2^112*t.2.2.toNat=project 112 raw:=project_eq 48 (Or.inl rfl) raw
  change t=_
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq;change t.1.toNat=(_ % 2^64);rw [←v];omega
  · apply Prod.ext
    · apply BitVec.eq_of_toNat_eq;change t.2.1.toNat=(_/2^64%2^48)%2^64;rw [←v];omega
    · apply BitVec.eq_of_toNat_eq;change t.2.2.toNat=(_/2^112)%2^64;rw [←v];omega

def material (s:MachineState) : Nat → List Nat → Prop
 | _,[]=>True
 | k,z::zs=>(s.getMem (output k),s.getMem (output k+8),s.getMem (output k+16))=merkleValue z ∧ material s (k+1) zs

theorem material_path {s:MachineState}(heap:Nat→Dig)(n i k:Nat)(p:atPath s heap n i k):material s k (fromHeap heap n i):=by
  induction n generalizing i k with
  | zero=>trivial
  | succ n ih=>exact ⟨p.1.trans (fields _),ih (i/2) (k+1) p.2⟩

theorem material_congr {s t:MachineState}(k:Nat)(xs:List Nat) (old:material s k xs)
    (fr:∀a,t.getMem a=s.getMem a):material t k xs:=by
  induction xs generalizing k with
  | nil=>trivial
  | cons x xs ih=>exact ⟨by rw [fr,fr,fr];exact old.1,ih _ old.2⟩
#print axioms material_path
end ShrincsGolfCandidate.Caps2833.Signer.Heap
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev half(x:Nat):=x/2^64
abbrev l3(x:Nat):=half x/B
abbrev l2(x:Nat):=half x%B
abbrev l1(x:Nat):=x%2^64/B
abbrev l0(x:Nat):=x%2^64%B
structure Parts(x:Nat):Prop where
  small3:l3 x<B
  small2:l2 x<B
  small1:l1 x<B
  small0:l0 x<B
  hi:l3 x*B+l2 x=half x
  lo:l1 x*B+l0 x=x%2^64
  join:((l3 x*B+l2 x)*B+l1 x)*B+l0 x=x

theorem parts(x:Nat) (small:x<2^128):Parts x:=by
  obtain ⟨hb1,hb0,h⟩:=two_limbs (half x) (by change x/2^64<2^64;omega)
  obtain ⟨bb1,bb0,l⟩:=two_limbs (x%2^64) (Nat.mod_lt _ (by decide))
  refine ⟨hb1,hb0,bb1,bb0,h,l,?_⟩
  rw [h]
  calc
    _ = half x*2^64+(l1 x*B+l0 x) := by unfold B;ring
    _ = x := by rw [l,Nat.mul_comm (half x)];exact Nat.div_add_mod _ _

theorem high_fields (x:Nat)(small:x<2^128):
   ((W (x/2^112) <<< 48) ||| W (x/2^64%2^48))= W (half x):=by
  apply BitVec.eq_of_toNat_eq
  have b:x/2^112<2^16:=by omega
  have low:=Nat.mod_lt (x/2^64) (by decide : 2^48>0)
  have cut:x/2^112*2^48<2^64:=by omega
  have digits:(x/2^64/2^48)*2^48+x/2^64%2^48=x/2^64:=by rw [Nat.mul_comm,Nat.div_add_mod]
  have div:x/2^64/2^48=x/2^112:=by rw [Nat.div_div_eq_div_mul];rfl
  rw [div] at digits
  simp only [W,half,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : x/2^112<2^64),Nat.mod_eq_of_lt (by omega : x/2^64%2^48<2^64),
    Nat.mod_eq_of_lt (by omega : x/2^64<2^64),Nat.mod_eq_of_lt cut]
  have packed:=Nat.shiftLeft_add_eq_or_of_lt (i:=48) (b:=x/2^64%2^48) low (x/2^112)
  simp only [Nat.shiftLeft_eq] at packed
  exact packed.symm.trans digits

structure ValueInput (s:MachineState)(x:Nat):Prop where
  high:hiWord s=W (l3 x*B+l2 x)
  mid:s.getReg .x13 &&& 0xffffffff#64=W (l2 x)
  tail:(s.getReg .x13).truncate 32=(W (l2 x)).truncate 32
  low:s.getReg .x10=W (l1 x*B+l0 x)

theorem extracted (s:MachineState)(x:Nat)(small:x<2^128)
    (read:(s.getReg .x10,s.getReg .x13,s.getReg .x12)=Heap.merkleValue x):ValueInput s x:=by
  have lo:=congrArg Prod.fst read
  have mi:=congrArg (fun z:Word×Word×Word=>z.2.1) read
  have hi:=congrArg (fun z:Word×Word×Word=>z.2.2) read
  change s.getReg .x10=W x at lo
  change s.getReg .x13=W (x/2^64%2^48) at mi
  change s.getReg .x12=W (x/2^112) at hi
  have p:=parts x small
  have mod:(x/2^64%2^48)%B=l2 x:=by unfold l2 half B;omega
  refine ⟨by rw [hiWord,hi,mi,high_fields x small,p.hi],by rw [mi,bottom _ _ (by change x/2^64%2^48<2^64;omega) mod],
     by rw [mi,truncate_low _ _ mod],?_⟩
  rw [p.lo,lo]
  apply BitVec.eq_of_toNat_eq;simp only [W,BitVec.toNat_ofNat,Nat.mod_mod]

theorem reported (d x:Nat)(small:x<2^128)(dp:0<d):
  let h:=highQ d (l3 x) (l2 x)
  let l:=lowQ d (l3 x) (l2 x) (l1 x) (l0 x)
  h=(x/d)/2^64 ∧ l=x/d%2^64 ∧ R d (lastR d (l3 x) (l2 x) (l1 x)) (l0 x)=x%d:=by
  dsimp only
  have p:=parts x small
  have law:=exact4 d _ _ _ _ dp p.small3 p.small2 p.small1 p.small0
  have full:=congrArg Prod.fst law
  have last:=congrArg Prod.snd law
  simp only [quotient4,Prod.fst,Prod.snd,p.join] at full last
  obtain ⟨q3,r3⟩:=quotient_pair d 0 _ dp dp p.small3
  obtain ⟨q2,r2⟩:=quotient_pair d _ _ dp r3 p.small2
  obtain ⟨q1,r1⟩:=quotient_pair d _ _ dp r2 p.small1
  obtain ⟨q0,r0⟩:=quotient_pair d _ _ dp r1 p.small0
  let h:=highQ d (l3 x) (l2 x)
  let a:=Q d (middleR d (l3 x) (l2 x)) (l1 x)
  let b:=Q d (lastR d (l3 x) (l2 x) (l1 x)) (l0 x)
  change (h*B+a)*B+b=x/d at full
  change a<B at q1;change b<B at q0
  change h=x/d/2^64 ∧ a*B+b=x/d%2^64 ∧ _
  have lowbound:a*B+b<2^64:=(limb_pair _ _ q1 q0).1
  have combine:x/d=2^64*h+(a*B+b):=by
    rw [←full];unfold B;ring
  rw [combine,Nat.mul_add_div (by decide : 2^64>0),Nat.div_eq_of_lt lowbound,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt lowbound]
  exact ⟨rfl,rfl,last⟩
#print axioms extracted
#print axioms reported
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev after (s:MachineState):=b1b74 (b1b44 (b1b14 s))
abbrev lastQ(d x:Nat):=Q d (lastR d (l3 x) (l2 x) (l1 x)) (l0 x)
structure Divided (s t:MachineState)(d x:Nat)(k:Fin 4):Prop where
 pc:t.pc=0x1ba0#64
 low:t.getMem (store k)=W (x/d)
 high:t.getMem (store k+8#64)=W (x/d/2^64)
 digit:t.getReg .x12=W (lastQ d x)
 next:t.getReg .x13=s.getMem (sp+32#64)+s.getReg .x21
 registers:RegsPreserved [.x12,.x13,.x14,.x15,.x16] s t
 frame(a:Word)(lo:a≠store k)(hi:a≠store k+8#64):t.getMem a=s.getMem a

theorem run(s:MachineState)(r:Bool)(k:Fin 4)(x:Nat)(pc:s.pc=0x1b14#64)(small:x<2^128)
    (read:(s.getReg .x10,s.getReg .x13,s.getReg .x12)=Heap.merkleValue x)
    (den:s.getReg .x11=W (params r k.val).divisor)(mask:s.getReg .x29=0xffffffff#64)(stk:s.getReg .x2=sp)
    (layer:s.getReg .x20=W k.val)(base:s.getMem (sp+40#64)=0x11ba0#64):
    Steps signImage s 35 56 (after s) ∧ Divided s (after s) (params r k.val).divisor x k:=by
  let d:=(params r k.val).divisor
  have limits:∀(b:Bool)(j:Fin 4),2≤(params b j.val).divisor ∧ (params b j.val).divisor<2^31:=by decide +kernel
  obtain ⟨minimum,db⟩:=limits r k
  have dp:0<d:=lt_of_lt_of_le (by decide : 0<2) minimum
  let u:=b1b14 s;let v:=b1b44 u
  have p:=parts x small
  have init:=extracted s x small read
  obtain ⟨take,pc1,up⟩:=upper s pc d _ _ minimum db p.small3 p.small2 init.high init.mid init.tail den mask
  obtain ⟨pass,pc2,mid⟩:=middle u pc1 d _ _ (l1 x) (l0 x) dp db p.small3 p.small2 p.small1 p.small0 up init.low den mask
  have bas:v.getMem (sp+40#64)=0x11ba0#64:=by exact (show v.getMem (sp+40#64)=s.getMem _ from rfl).trans base
  obtain ⟨emit,endPC,w⟩:=write v pc2 d _ _ _ _ dp db p.small3 p.small2 p.small1 p.small0 mid den mask k stk layer bas
  obtain ⟨hi,lo,_⟩:=reported d x small dp
  have low:W (x/d%2^64)=W (x/d):=by apply BitVec.eq_of_toNat_eq;simp only [W,BitVec.toNat_ofNat,Nat.mod_mod]
  have regs(q:Reg)(h:q∉[Reg.x12,.x13,.x14,.x15,.x16]):(after s).getReg q=s.getReg q:=by
    let bad:List Reg:=[.x12,.x13,.x14,.x15,.x16]
    have a:RegsPreserved bad s u:=SymState.regsPreserved (st:=b1b14Sym.res.st) (by decide +kernel) s _
    have b:RegsPreserved bad u v:=SymState.regsPreserved (st:=b1b44Sym.res.st) (by decide +kernel) u _
    have c:RegsPreserved bad v (after s):=SymState.regsPreserved (st:=b1b74Sym.res.st) (by decide +kernel) v _
    exact (c q h).trans ((b q h).trans (a q h))
  refine ⟨(take.trans pass).trans emit,endPC,(w.low.trans (congrArg W lo)).trans low,w.high.trans (congrArg W hi),
    w.q0,?_,regs,?_⟩
  · exact w.next
  · intro a l h;exact (w.frame a l h).trans (show v.getMem a=s.getMem a from rfl)
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem digit_mod(d x:Nat)(dp:0<d)(small:x<2^128):x/d%B=lastQ d x:=by
  have p:=parts x small
  obtain ⟨_,r3⟩:=quotient_pair d 0 _ dp dp p.small3
  obtain ⟨_,r2⟩:=quotient_pair d _ _ dp r3 p.small2
  obtain ⟨_,r1⟩:=quotient_pair d _ _ dp r2 p.small1
  obtain ⟨q0,_⟩:=quotient_pair d _ _ dp r1 p.small0
  have lo:=(reported d x small dp).2.1
  have m:=congrArg (·%B) lo
  change (_*B+lastQ d x)%B=(x/d%2^64)%B at m
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt q0] at m
  have rem:(x/d%2^64)%B=x/d%B:=by unfold B;omega
  exact rem.symm.trans m.symm

private theorem quota_decomposition(q d x:Nat)(digit:x/d%B=q):
    x=q*d+((x/d/B)*d*B+x%d):=by
  let h:=x/d/B
  have split:x/d=q+h*B:=by
    rw [←digit, Nat.mul_comm h B];exact (Nat.mod_add_div _ _).symm
  calc
    x=x/d*d+x%d:=by rw [Nat.mul_comm (x/d) d];exact (Nat.div_add_mod _ _).symm
    _=q*d+(h*d*B+x%d):=by rw [split];ring
private theorem cancel_word(x p d h z:Nat)(full:x=p*d+(h*B+z)):
    W x-W p*W d = W (h*B+z):=by
  have a:=congrArg (BitVec.ofNat 64) full
  rw [BitVec.ofNat_add,BitVec.ofNat_mul] at a
  change W x=W p*W d+W (h*B+z) at a
  rw [a];exact add_sub_cancel_left _ _
private theorem mask_low(h z:Nat)(hz:z<B):W (h*B+z) &&& 0xffffffff#64=W z:=by
  have low(n:Nat):(W n).toNat%B=n%B:=by
    simp only [W,BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd _ (show B ∣ 2^64 from ⟨B,by decide +kernel⟩)
  exact (lower _).trans (congrArg W ((low _).trans ((Nat.mul_add_mod_self_right h B z).trans (Nat.mod_eq_of_lt hz))))
private theorem rem_with(q d x:Nat)(dp:0<d)(sm:d<B)(digit:x/d%B=q):
   (W x-W q*W d) &&& 0xffffffff#64=W (x%d):=by
  exact (congrArg (fun v:Word=>v &&& 0xffffffff#64) (cancel_word x q d (x/d/B*d) (x%d) (quota_decomposition q d x digit))).trans
    (mask_low _ _ (lt_trans (Nat.mod_lt x dp) sm))
theorem remainder_mask(d x:Nat)(dp:0<d)(sm:d<B)(small:x<2^128):
   (W x-W (lastQ d x)*W d) &&& 0xffffffff#64=W (x%d):=
  rem_with _ _ _ dp sm (digit_mod d x dp small)
#print axioms remainder_mask
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end
