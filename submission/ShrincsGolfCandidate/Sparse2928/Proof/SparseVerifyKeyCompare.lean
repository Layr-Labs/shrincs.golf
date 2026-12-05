import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyKeyLanes
namespace ShrincsGolfCandidate.Sparse2928.VerifyKeyCompare
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyKeyLanes VerifyKeyBytes
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

private theorem reject (s:MachineState) (i:Fin 15) (pk n:Fin 2→Word) (h:Scan s i.castSucc pk n)
    (bad:¬equal pk n i.castSucc):
    ∃ k t,Steps Images.verifyImage s k k t ∧ k≤5 ∧ t.pc=0x22c8 ∧ t.getReg .x10=0 ∧ VerifyTail.Return t:=by
  let u:=(prog i.castSucc).toState s
  have pc:u.pc=badPC i.castSucc:=(stepPC s i pk n h).trans (if_neg bad)
  have prior:=ordinary s i.castSucc pk n h
  have m:=memory s i.castSucc pk n h
  have bound:∀ i:Fin 15,len i.castSucc≤4:=by decide +kernel
  by_cases z:i.val=7 ∨ i.val=8
  · have uq : u.pc=0x22c8:=pc.trans (if_pos z)
    have uz : u.getReg .x10=0:=by
      rcases z with a|a
      · have v:i=7:=Fin.ext a;subst i;rfl
      · have v:i=8:=Fin.ext a;subst i;exact h.zero rfl
    exact ⟨_,_,prior,by have :=bound i;omega,uq,uz,m.saved⟩
  · have uq:u.pc=0x22c4:=pc.trans (if_neg z)
    have finish:=failStep u uq
    exact ⟨_,_,prior.trans finish,by have :=bound i;omega,rfl,rfl,⟨m.sp,m.saved.innermost,m.saved.outermost⟩⟩

private theorem last (s:MachineState) (pk n:Fin 2→Word) (h:Scan s 15 pk n):
    let t:=(prog 15).toState s
    Steps Images.verifyImage s 5 5 t ∧ t.pc=0x22c8 ∧ t.getReg .x10=(if equal pk n 15 then 1 else 0) ∧ VerifyTail.Return t:=by
  intro t
  refine ⟨ordinary s 15 pk n h,rfl,?_,(memory s 15 pk n h).saved⟩
  change (if BitVec.ult ((byteWord (s.getMem 40) 7) ^^^ taken (s.getReg .x11) 7) 1 then 1 else 0)=_
  rw [bits,h.keyHi,h.high (by decide)]
  have eq (u v:Word): (u^^^v).ult 1 ↔ u=v := by
    rw [← BitVec.xor_eq_zero_iff,BitVec.ult_iff_toNat_lt]
    have z:(u^^^v).toNat=0 ↔ u^^^v=0:=⟨fun h=>BitVec.eq_of_toNat_eq h,fun h=>by rw [h];rfl⟩
    exact (show (u^^^v).toNat<1 ↔ (u^^^v).toNat=0 by omega).trans z
  change (if _ then _ else _)=(if byteWord (pk 1) 7=byteWord (n 1) 7 then _ else _)
  simp only [eq]

def TailEq (pk n:Fin 2→Word) (i:Fin 16):Prop:=∀ j:Fin 16,i.val≤j.val→equal pk n j
instance (pk n:Fin 2→Word) (i:Fin 16):Decidable (TailEq pk n i):=inferInstanceAs (Decidable (∀ j:Fin 16,_→equal pk n j))

theorem scan (s:MachineState) (i:Fin 16) (pk n:Fin 2→Word) (h:Scan s i pk n):
    ∃ k t,Steps Images.verifyImage s k k t ∧ k≤5*(16-i.val) ∧
    t.pc=0x22c8 ∧ t.getReg .x10=(if TailEq pk n i then 1 else 0) ∧ VerifyTail.Return t := by
  by_cases c:i.val+1<16
  · let j:Fin 15:=⟨i.val,by omega⟩
    have ie:j.castSucc=i:=Fin.ext rfl
    have h0:Scan s j.castSucc pk n:=ie.symm ▸ h
    by_cases b:equal pk n i
    · let u:=(prog j.castSucc).toState s
      have next:=success s j pk n h0 (ie.symm ▸ b)
      obtain ⟨k,t,run,bd,p,r,ret⟩:=scan u j.succ pk n next
      have same:TailEq pk n i ↔ TailEq pk n j.succ:=by
        constructor
        · intro a x hx;exact a x (by change i.val+1≤x.val at hx;omega)
        · intro a x hx;by_cases same:x.val=i.val
          · exact (Fin.ext same).symm ▸ b
          · exact a x (by change i.val+1≤x.val;omega)
      have prior:=ordinary s j.castSucc pk n h0
      have limit:len j.castSucc≤4:=(by decide +kernel :∀ j:Fin 15,len j.castSucc≤4) j
      refine ⟨_,_,prior.trans run,?_,p,?_,ret⟩
      · change k≤5*(16-(i.val+1)) at bd;omega
      · simpa only [same] using r
    · obtain ⟨k,t,path,lim,p,r,ret⟩:=reject s j pk n h0 (ie.symm ▸ b)
      have bad:¬TailEq pk n i:=fun a=>b (a i le_rfl)
      exact ⟨k,t,path,by omega,p,r.trans (if_neg bad).symm,ret⟩
  · have eq:i=15:=Fin.ext (by omega)
    subst i
    have iff:TailEq pk n 15 ↔ equal pk n 15:=by
      constructor
      · exact fun a=>a 15 le_rfl
      · intro a j lim;have eq:j=15:=Fin.ext (by omega);subst j;exact a
    obtain ⟨path,pc,r,ret⟩:=last s pk n h
    refine ⟨5,_,path,by decide,pc,?_,ret⟩
    simpa only [iff] using r
termination_by 16-i.val

end ShrincsGolfCandidate.Sparse2928.VerifyKeyCompare
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyKeyCompare.scan
