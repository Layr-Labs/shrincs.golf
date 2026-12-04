import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtAuth
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtSweep
namespace ShrincsGolfCandidate.Sparse2928.SignHtReduce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits SignHtLevels SignHtPairHash
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

theorem sibling_range (l:Fin 4) (i:Fin 1024) (h:Fin 10) (ii:i.val<htN l) (hh:h.val<htH l):
    SignHtAuth.sibling i h<count l h.val:=by
  have eq:htN l=2^(htH l):=by clear * - l;revert l;decide +kernel
  rw [eq] at ii
  unfold SignHtAuth.sibling count
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rwa [←Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt hh)]
  · exact Nat.one_lt_pow (by omega) (by decide)

theorem sigNat (s:Fin 180) (j:Fin 3): (SignHtWalk.lane s j).toNat=0xffe178+24*s.val+8*j.val:=by
  unfold SignHtWalk.lane;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have:=s.isLt;have:=j.isLt;omega)]
theorem matrix_before (i:Nat) (hi:i<1024) (k:Fin 3) (s:Fin 180):SignHtWalk.nonlane (lane i k.val) s:=by
  intro j eq;have a:=congrArg BitVec.toNat eq;rw [numeric i hi k,sigNat] at a;have:=k.isLt;have:=j.isLt;omega

theorem enter (s:MachineState) (l:Fin 4) (tg:Fin 1024) (tree:Word) (h:Fin 10) (hh:h.val<htH l) (ti:tg.val<htN l)
    (st:Level s l tg tree h.val) (v:Nat→Node) (row:Nodes s (count l h.val) v):
    ∃ t,Steps Images.signImage s 31 31 t ∧ Inner t l tg tree h.val 0 ∧
      SignHtWalk.Written s t (SignHtAuth.field l h) (Frames.asWide (v (SignHtAuth.sibling tg h))):=by
  let i:=SignHtAuth.sibling tg h
  have si:i<count l h.val:=sibling_range l tg h ti hh
  have words:=row i si
  have ep:=st.pc.trans (if_neg (Nat.ne_of_lt hh))
  obtain ⟨u,p,pc,reg,save⟩:=SignHtAuth.run s l tg h (v i) ⟨ep,st.common.stack,st.common.save,st.common.index,st.level,st.common.proof,st.common.matrix,(congrArg s.getMem (BitVec.add_zero (slot i)).symm).trans (words 0),words 1,words 2⟩ hh
  have before (a:Word) (lo:a.toNat<0xffe178):SignHtWalk.nonlane a (SignHtAuth.field l h):=by
    intro j eq;rw [eq,sigNat] at lo;omega
  have base:Base u l tg tree:=by
    constructor
    all_goals first
      | exact (reg _ (by decide)).trans st.common.stack
      | exact (reg _ (by decide)).trans st.common.treeReg
      | exact (reg _ (by decide)).trans st.common.root
      | exact (reg _ (by decide)).trans st.common.req
      | exact (reg _ (by decide)).trans st.common.ht
      | exact (reg _ (by decide)).trans st.common.one
      | exact (reg _ (by decide)).trans st.common.step
      | exact (reg _ (by decide)).trans st.common.increase
      | exact (reg _ (by decide)).trans st.common.readBase
      | exact (reg _ (by decide)).trans st.common.writeBase
      | exact (reg _ (by decide)).trans st.common.proof
      | exact (reg _ (by decide)).trans st.common.index
      | exact (reg _ (by decide)).trans st.common.matrix
      | exact (save.mem _ (before _ (by decide))).trans st.common.save
  obtain ⟨t,q,ins,mem⟩:=SignHtLevels.enter u l tg tree h hh pc ((reg _ (by decide)).trans st.level)
    ((reg _ (by decide)).trans st.header) ((reg _ (by decide)).trans st.width) base
  exact ⟨t,p.trans q,ins,⟨fun k=>(mem _).trans (save.values k),fun x no=>(mem _).trans (save.mem x no)⟩⟩

end ShrincsGolfCandidate.Sparse2928.SignHtReduce
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtReduce.enter
