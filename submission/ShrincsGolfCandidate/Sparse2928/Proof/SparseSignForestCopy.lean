import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireMemory
namespace ShrincsGolfCandidate.Sparse2928.SignForestCopy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon SignWireCopy SignWireBytes
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
private theorem plus (n:Nat):W n+1=W (n+1):=(BitVec.ofNat_add n 1).symm
theorem one (s : MachineState) (src dst total i : Nat) (within:i<total) (srcLim:src+total≤2^24)
    (dstLim:dst+total≤2^24) (cur:Cursor s src dst total i) :
    ∃ t,Steps Images.signImage s 6 6 t ∧ Cursor t src dst total (i+1) ∧
      (∀ r,keep r→t.getReg r=s.getReg r) ∧
      (∀a:Word,a≠alignToDword (W (dst+i))→t.getMem a=s.getMem a) ∧
      ∀ a,t.getByte a=if a=W (dst+i) then SignWireCopy.get s (src+i) else s.getByte a := by
  have pc:=cur.pc.trans (if_neg (Nat.ne_of_lt within))
  have h0:=loadStep s pc (by rw [cur.source];exact byte_valid (by omega))
  let u:=load s
  have upc:u.pc=0x2e50 := by change s.pc+4=_;rw [pc];rfl
  have h1:=path_steps middle (s:=u) trivial (init_entry u upc)
  let v:=middle.res.toState u
  have vdst:v.getReg .x13=W (dst+i):=cur.dest
  have h2:=storeStep v rfl (by rw [vdst];exact byte_valid (by omega))
  let z:=store v
  have h3:=block_steps last (s:=z) (codeAt_drop Images.signImage 0x2e5c 1943 rfl (by decide)) trivial (init_entry z rfl)
  let t:=last.res.toState z
  refine ⟨t,((h0.trans h1).trans h2).trans h3,⟨?_,?_,?_,cur.stop⟩,?_,?_,?_⟩
  · change (if !(s.getReg .x13+1==s.getReg .x12) then (0x2e4c:Word) else 0x2e64)=pcAt (i+1) total
    rw [cur.dest,cur.stop,plus,show dst+i+1=dst+(i+1) by omega]
    by_cases e:i+1=total
    · simp [pcAt,e]
    · have ne:W (dst+(i+1))≠W (dst+total) := by
        intro he;have h:=congrArg BitVec.toNat he
        simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show dst+(i+1)<2^64 by omega),
          Nat.mod_eq_of_lt (show dst+total<2^64 by omega)] at h;omega
      simp [pcAt,e,ne]
  · change s.getReg .x11+1=W _;rw [cur.source,plus];congr 1 <;> omega
  · change s.getReg .x13+1=W _;rw [cur.dest,plus];congr 1 <;> omega
  · intro r hr;cases r <;> first | rfl | cases (show false=true from hr)
  · intro a ne
    change (v.setMem (alignToDword (v.getReg .x13)) _).getMem a=s.getMem a
    rw [getMem_setMem,vdst,if_neg ne];rfl
  · intro a
    have val:(v.getReg .x14).truncate 8=SignWireCopy.get s (src+i) := by
      change (((s.getByte (s.getReg .x11)).zeroExtend 64).truncate 8)=_
      rw [cur.source];apply BitVec.eq_of_getLsbD_eq;intro k hk
      simp [SignWireCopy.get,BitVec.truncate,BitVec.zeroExtend,hk,show k<64 by omega]
    change (v.setByte (v.getReg .x13) _).getByte a=_
    rw [byte_at,val,vdst]
    rfl

theorem copies (s : MachineState) (src dst total : Nat) (srcLim : src+total≤2^24) (dstLim : dst+total≤2^24)
    (aligned : dst%8=0) (disjoint : src+total≤dst ∨ dst+total≤src) (cur : Cursor s src dst total 0) (n : Nat) (bound:n≤total) :
    ∃ t,Steps Images.signImage s (n*6) (n*6) t ∧ Cursor t src dst total n ∧ Copied s t src dst n ∧
      ∀a:Word,a.toNat<dst ∨ dst+total≤a.toNat→t.getMem a=s.getMem a := by
  induction n with
  | zero =>
    exact ⟨s,.refl s,cur,⟨fun _ _ => rfl,fun a=>by simp [written]⟩,fun _ _=>rfl⟩
  | succ n ih =>
    obtain ⟨t,path,now,copied,frame⟩:=ih (by omega)
    obtain ⟨u,extra,next,regs,word,bytes⟩:=one t src dst total n (by omega) srcLim dstLim now
    have srcW:(W (src+n)).toNat=src+n:=Nat.mod_eq_of_lt (by omega)
    have dstW:(W (dst+n)).toNat=dst+n:=Nat.mod_eq_of_lt (by omega)
    refine ⟨u,(path.trans extra).of_eq (Nat.succ_mul n 6).symm (Nat.succ_mul n 6).symm,next,
      ⟨fun r hr=>(regs r hr).trans (copied.regs r hr),?_⟩,?_⟩
    rotate_left
    · intro a ha
      have ne:a≠alignToDword (W (dst+n)):=by intro e;rw [e,alignToDword_toNat,dstW] at ha;omega
      exact (word a ne).trans (frame a ha)
    intro a
    rw [bytes]
    by_cases eq:a=W (dst+n)
    · subst a;rw [if_pos rfl,if_pos (show written _ dst (n+1) by unfold written;rw [dstW];omega),dstW,
        Nat.add_sub_cancel_left]
      unfold SignWireCopy.get
      rw [copied.mem,if_neg]
      intro inc;unfold written at inc;rw [srcW] at inc;omega
    · rw [if_neg eq,copied.mem]
      have neq:a.toNat≠dst+n := fun h=>eq (BitVec.eq_of_toNat_eq (h.trans dstW.symm))
      have same:written a dst n↔written a dst (n+1):=by unfold written;omega
      rw [if_congr same rfl rfl]

end ShrincsGolfCandidate.Sparse2928.SignForestCopy
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestCopy.copies
