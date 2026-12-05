import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerRun
namespace ShrincsGolfCandidate.Sparse2928.SignOwnersRow
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign VerifyForestRows
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
open private together from ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardReduce
noncomputable def native (h:Hash) (off:Nat) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (src:Table) (j:Fin 256):=
  SignOwnerMeaning.model h (off+SignOwnerMeaning.price r*j.val) sk co r j src
def active (f:Fin 256→SignGuardReduce.RowResult) (i:Fin 180) (j:Nat):Option Label:=
  if b:j<256 then (f ⟨j,b⟩).values i else none
structure Progress (s t:MachineState) (r:Fin 11) (j:Nat) (f:Fin 256→SignGuardReduce.RowResult):Prop where
  pc:t.pc=if j=(SignOwnerConfig.count r).val then 0x1800 else 0x19a4
  index:t.getReg .x18=BitVec.ofNat 64 j
  reader:t.getReg .x23=0xffdf98
  frame:SignOwnerConfig.Frame s t
  cells(i:Fin 256):i.val < j→SignRowTransitions.openWord t i ((f i).plane 0)
  saved:SignGuardReduce.Slots s t (fun i=>SignGuardNodes.opening (active f i) j)
private theorem clear (i:Fin 256) (q:Fin 3):SignOwnerConfig.safe (SignForestCopyTable.word i.val q):=by
  unfold SignOwnerConfig.safe;revert i q;decide +kernel
private theorem apart (i j:Fin 256) (h:i≠j) (q:Fin 3):SignOwnerStore.foreign (SignForestCopyTable.word i.val q) j.val:=by
  intro k eq
  have m:=congrArg BitVec.toNat eq
  have num (a:Fin 256) (b:Fin 3):(SignOwnerStore.lane a.val b.val).toNat=0xffac98+24*a.val+8*b.val:=by revert a b;decide +kernel
  change (SignOwnerStore.lane i.val q.val).toNat=(SignOwnerStore.lane j.val k.val).toNat at m
  rw [num,num] at m
  apply h;apply Fin.ext;have:=q.isLt;have:=k.isLt;omega
theorem loop (h:Hash) (off:Nat) (s:MachineState) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (src:Table)
    (base:SignOwnerConfig.Base s sk co r src) (j:Nat) (bound:j ≤ (SignOwnerConfig.count r).val):
    let f:=native h off sk co r src
    ∃ t k c,Trace Images.signImage (fun _=>h) off s k c (SignOwnerMeaning.price r*j) (SignOwnerMeaning.price r*j) t ∧
      k ≤ 160000*j ∧ c ≤ 160000*j ∧ Progress s t r j f:=by
  intro f
  induction j with
  | zero=>
    obtain ⟨_,cfg⟩:=base.config
    have num:(SignOwnerConfig.count r).val≠0:=(by decide +kernel:∀r:Fin 11,(SignOwnerConfig.count r).val≠0) r
    exact ⟨s,0,0,by simpa only [Nat.mul_zero] using Trace.empty (image:=Images.signImage) off s,by simp,by simp,
      (if_neg (Ne.symm num)).symm ▸ cfg.pc,cfg.firstOwner,base.fixed.reader,SignOwnerConfig.Frame.refl s,fun _ bad=>False.elim (Nat.not_lt_zero _ bad),fun _ _=>rfl⟩
  | succ j ih=>
    obtain ⟨u,k,c,prior,bk,bc,z⟩:=ih (by omega)
    have lim: (SignOwnerConfig.count r).val ≤ 256 :=by have:=(SignOwnerConfig.count r).isLt;omega
    let ix:Fin 256:=⟨j,by omega⟩
    obtain ⟨t,kk,cc,path,bk2,bc2,v⟩:=SignOwnerRun.one h (off+SignOwnerMeaning.price r*j) s u sk co r ix src base z.frame
      (z.pc.trans (if_neg (by omega))) z.index z.reader
    change SignOwnerRun.After u t ix r (f ix) at v
    have full:=(prior.trans path).costs rfl rfl (Nat.mul_succ _ _).symm (Nat.mul_succ _ _).symm
    refine ⟨t,_,_,full,by rw [Nat.mul_succ];omega,by rw [Nat.mul_succ];omega,v.pc,v.idx,v.reader,
      z.frame.trans ⟨v.regs,fun a ha=>v.mem a ha.1 (SignOwnerConfig.ownerAway ha ix)⟩,?_,?_⟩
    · intro i lt q
      by_cases eq:i=ix
      · subst i;exact v.root q
      · have diff:i.val≠j:=fun d=>eq (Fin.ext d)
        exact (v.mem _ (clear i q) (apart i ix eq q)).trans (z.cells i (by omega) q)
    · have merged:=together z.saved v.slots
      intro i q
      have bound_j : j<256 := ix.isLt
      simpa only [SignGuardNodes.opening,active,dif_pos bound_j] using merged i q
end ShrincsGolfCandidate.Sparse2928.SignOwnersRow
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnersRow.loop
