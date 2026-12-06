import ShrincsGolfCandidate.Caps2833.Signer.Stage.EntryState
import ShrincsGolfCandidate.Caps2833.Signer.CopyRegisters

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical SignLeaf PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open private words address from ShrincsGolfCandidate.Caps2833.KG.LeafMaterial
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
private theorem cell (r:Bool)(k:Fin 4)(xs:List Dig)(s:MachineState)(full:Groups.Full s r k xs (Groups.count r k))
   (lf c:Nat)(leaf:lf<leafCount r k.val)(ch:c<(params (leafRoute r k.val lf) k.val).len)(b:Fin 3):
  let rt:=leafRoute r k.val lf
  s.getMem (PacketContract.slot 0x220000#64 (Pool.base rt k.val lf+c) b.val)=
    field (startsFrom xs rt k.val 0 lf c) b.val:=by
  by_cases top:k.val=3
  · have eq:k=(3:Fin 4):=Fin.ext top
    subst k
    have pool:KG.LeafMaterial.PoolAt s xs:=KG.PoolTranscript.completed (fun i ih j hj m=>full i.val ih j hj m)
    have rt:leafRoute r 3 lf=leafRoute false 3 lf:=by rfl
    have lfSmall:lf<318:=leaf
    have pos:=address lf c lfSmall (rt ▸ ch)
    change Pool.base (leafRoute false 3 lf) 3 lf+c=_ ∧ _ at pos
    obtain ⟨index,bounded,valid⟩:=pos
    change s.getMem (PacketContract.slot 0x220000#64 (Pool.base (leafRoute r 3 lf) 3 lf+c) b.val)=field (startsFrom xs (leafRoute r 3 lf) 3 0 lf c) b.val
    rw [rt,index]
    exact (pool _ bounded b).trans (congrArg (fun z=>field z b.val) (KG.Pool.full_pool xs _ lf c lfSmall valid 0))
  · have rt:leafRoute r k.val lf=r:=by simp [leafRoute,top]
    dsimp only;rw [rt]
    rw [rt] at ch
    let x:=(params r k.val).len*lf+c
    have coord:Pool.base r k.val lf+c=x:=by cases r <;>simp [Pool.base,top,x]
    have range:x<leafCount r k.val*(params r k.val).len:=by
      have u:=Nat.mul_le_mul_right (params r k.val).len (show lf+1≤leafCount r k.val by omega)
      rw [Nat.add_mul,Nat.one_mul] at u
      dsimp [x];rw [Nat.mul_comm (params r k.val).len lf];omega
    have chunks:∀r:Bool,∀k:Fin 4,k.val≠3→leafCount r k.val*(params r k.val).len=512*Groups.count r k:=by decide +kernel
    rw [chunks r k top] at range
    have live:x/512<Groups.count r k:=by omega
    have q:=full (x/512) live (x%512) (by simp [Groups.desc,top,Nat.mod_lt]) b
    change s.getMem (PacketContract.slot (Groups.dest k (x/512)) (x%512) b.val)=_ at q
    have addr:PacketContract.slot (Groups.dest k (x/512)) (x%512) b.val=PacketContract.slot 0x220000#64 x b.val:=by
      simp only [PacketContract.slot,Groups.dest,Groups.desc,if_neg top,←BitVec.ofNat_add]
      apply congrArg (BitVec.ofNat 64);omega
    rw [addr] at q;rw [coord]
    convert q using 1
    unfold startsFrom startLocation Groups.gval
    simp only [if_neg top,Groups.desc,Nat.mul_comm lf (params r k.val).len,x]
private theorem capRange(r:Bool)(k:Fin 4)(j:Fin 23)(live:j.val<(params r k.val).len):
  0<(params r k.val).cap j.val ∧ (params r k.val).cap j.val<70:=by decide +revert +kernel
private theorem capSpace(r:Bool)(k:Fin 4)(j:Fin 23):
  accessValid (Private.capAt (LeafBegin.capSrc r k) j.val) 4=true ∧ Private.Cold (alignToDword (Private.capAt (LeafBegin.capSrc r k) j.val)):=by
  unfold Private.Cold;decide +revert +kernel
theorem resident(s:MachineState)(r:Bool)(k:Fin 4)(tree:Nat)(xs:List Dig)(ro:rodata s)
 (completed:Groups.Full s r k xs (Groups.count r k)):LeafSite.Resident s (startsFrom xs) r k tree:=by
 constructor
 · intro j hj;exact Static.len ro _ _
 · intro lf hj
   let rt:=leafRoute r k.val lf
   let z:=params rt k.val
   change Private.Material s (Pool.base rt k.val lf) z.len (LeafBegin.capSrc rt k) z.cap (startsFrom xs rt k.val tree lf)
   have all:∀u:Bool,∀k:Fin 4,0<(params u k.val).len ∧ (params u k.val).len≤23:=by decide +kernel
   have len:0<z.len ∧ z.len≤23:=all rt k
   refine ⟨?_,fun c live=>capRange rt k ⟨c,by omega⟩ live,?_,fun c live=>capSpace rt k ⟨c,by omega⟩,?_,?_⟩
   · have room:=Pool.upper r k lf (z.len-1) hj (by change z.len-1<z.len;omega)
     change Pool.base rt k.val lf+(z.len-1)<23552 at room
     change Pool.base rt k.val lf+z.len≤23552;omega
   · intro c live;apply BitVec.eq_of_toNat_eq
     have value:=Static.cap ro rt k c live
     have max:=(capRange rt k ⟨c,by omega⟩ live).2
     change ((s.getWord32 (Private.capAt (LeafBegin.capSrc rt k) c)).setWidth 64).toNat=(BitVec.ofNat 64 ((params rt k.val).cap c)).toNat
     rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,value]
   · intro c live;exact (PacketModel.node_lt _ _ _).trans_eq (by decide : PacketModel.lowRadix*PacketModel.radix=ChainSize)
   · intro c live
     let pos:=Pool.base rt k.val lf+c
     have atWord(i:Fin 3):s.getMem (SeedLoad.addr pos+BitVec.ofNat 64 (8*i.val))=field (startsFrom xs rt k.val tree lf c) i.val:=by
       have addr:SeedLoad.addr pos+BitVec.ofNat 64 (8*i.val)=PacketContract.slot 0x220000#64 pos i.val:=by
          change BitVec.ofNat 64 (0x220000+24*pos)+BitVec.ofNat 64 (8*i.val)=BitVec.ofNat 64 0x220000+BitVec.ofNat 64 (24*pos+8*i.val)
          rw [←BitVec.ofNat_add,←BitVec.ofNat_add,Nat.add_assoc]
       rw [addr];exact cell r k xs s completed lf c hj live i
     exact (congrArg₂ Prod.mk (by simpa using atWord 0) (congrArg₂ Prod.mk (atWord 1) (atWord 2))).trans (words _)
#print axioms resident
end ShrincsGolfCandidate.Caps2833.Signer.Stage
