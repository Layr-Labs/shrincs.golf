import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerBegin
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerStore
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafGeometry
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerConfig
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb VerifyForestRows
set_option maxRecDepth 14000
set_option maxHeartbeats 950000
def count (r:Fin 11):Fin 257:=⟨if r.val=0 then 64 else 256,by split <;> decide⟩
def two (r:Fin 11):Bool:=r.val<10
abbrev slot (r:Fin 11):=VerifyForestRows.slot r (last r)
def coords (r:Fin 11):Word:=SignDecodePut.slot r.val (depth r.val)
def registers (j:Reg) := [Reg.x2,.x8,.x20,.x21,.x22,.x24,.x25,.x27].contains j
def safe (a:Word):Prop:=
    (a.toNat<0xffaa88 ∨ 0xffaad0≤a.toNat) ∧ (a.toNat<0xffaae8 ∨ 0xffac98≤a.toNat) ∧
    (a.toNat<0xffdc98 ∨ 0xffdcf8≤a.toNat) ∧ (a.toNat<0xffe178 ∨ 0xfff258≤a.toNat)
def lasting (a:Word):Prop:=safe a ∧ (a.toNat<0xffac98 ∨ 0xffc498≤a.toNat)
local instance (a:Word):Decidable (safe a):=by unfold safe;infer_instance
local instance (a:Word):Decidable (lasting a):=by unfold lasting;infer_instance
structure Frame (s t:MachineState):Prop where
  regs (j:Reg):registers j=true→t.getReg j=s.getReg j
  mem (a:Word):lasting a→t.getMem a=s.getMem a
theorem Frame.refl (s:MachineState):Frame s s:=⟨fun _ _=>rfl,fun _ _=>rfl⟩
theorem Frame.trans {s t u:MachineState} (a:Frame s t) (b:Frame t u):Frame s u:=
  ⟨fun r hr=>(b.regs r hr).trans (a.regs r hr),fun x hx=>(b.mem x hx).trans (a.mem x hx)⟩
theorem sweep_safe (a:Word) (ok:safe a):SignOwnerSweep.safe a:=by
  unfold safe SignOwnerSweep.safe SignOwnerLeaf.protect SignLeafFirst.zone SignLeafFinish.zone at *
  rcases ok with ⟨a0,a1,a2,a3⟩;exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,a2⟩⟩,by omega⟩
theorem notSlot (a:Word) (s:Fin 180) (ok:safe a):nonlane a s:=by
  intro q eq;rw [eq] at ok
  have v:0xffe178≤(SignLeafClimb.lane s q).toNat ∧ (SignLeafClimb.lane s q).toNat<0xfff258:=by
    clear * - s q;revert s q;decide +kernel
  have arg:=ok.2.2.2;omega
theorem begin_safe {a:Word} (s:safe a):SignOwnerBegin.protect a:=by
  exact ⟨s.1,by have:=s.2.1;omega⟩
theorem guard_safe {a:Word} (s:safe a):SignGuardParents.protectedMem a:=by
  rcases s with ⟨x,y,z,v⟩;unfold SignGuardParents.protectedMem SignGuardPair.area
  exact ⟨⟨by change a.toNat<0xffdcb8 ∨ 0xffdcf8≤a.toNat;omega,by change a.toNat<0xffaae8 ∨ 0xffab08≤a.toNat;omega⟩,by omega⟩
theorem guard_away {a:Word} (s:safe a):SignGuardReduce.away a:=by
  intro i q;exact notSlot a i s q
theorem ownerAway {a:Word} (s:lasting a) (i:Fin 256):SignOwnerStore.foreign a i.val:=by
  intro q eq;rw [eq] at s
  have core:0xffac98≤(SignOwnerStore.lane i.val q.val).toNat ∧ (SignOwnerStore.lane i.val q.val).toNat<0xffc498:=by
    clear * - i q;revert i q;decide +kernel
  have :=s.2;omega
theorem prev_safe (j:Fin 256) (q:Fin 3):lasting (SignLeafData.lane j.val q.val):=by
  unfold lasting safe;revert j q;decide +kernel
private theorem pEdge (r:Fin 11):lasting (alignToDword (SignGuardData.edgePtr r)):=by unfold lasting safe;revert r;decide +kernel
private theorem pOwner (r:Fin 11):lasting (alignToDword (SignOwnerBegin.ownerPtr r)):=by unfold lasting safe;revert r;decide +kernel
private theorem pDigit (r:Fin 11) (j:Fin 5):lasting (alignToDword (SignDecodePut.slot r.val j.val)):=by unfold lasting safe;revert r j;decide +kernel
theorem digit32 (s:MachineState) (co:DigestGate.Coordinates) (r:Fin 11) (j:Fin 5) (hj:j.val≤depth r.val) (p:SignDecodeView.Reader s co):
    s.getWord32 (SignDecodePut.slot r.val j.val)=BitVec.ofNat 32 (rawDigit co r j):=by
  have e:(s.getWord32 (SignDecodePut.slot r.val j.val)).toNat=rawDigit co r j:=by
    unfold rawDigit;split
    next below=>exact p.middle ⟨_,below⟩ j
    next no=>
      have ten:r.val=10:=by have:=r.isLt;omega
      have cap:j.val≤3:=by simpa only [depth,ten,if_true] using hj
      simp only [ten,Nat.min_eq_left cap]
      exact p.terminal ⟨j.val,Nat.lt_succ_of_le cap⟩
  rw [←e];simp
structure Base (s:MachineState) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (src:PublicSign.Table):Prop where
  stack:s.getReg .x2=sp
  fixed:SignRowStart.Fixed s
  fields:SignDecodeView.Reader s co
  key0:s.getMem 16=(Frames.seed sk).1
  key1:s.getMem 24=(Frames.seed sk).2
  previous (i:Fin 256) (q:Fin 3):s.getMem (SignLeafData.lane i.val q.val)=SignGuardPair.which (src i.val) q
  config:∃ v,SignRowConfig.Output v s r
theorem Frame.word {s t:MachineState} (f:Frame s t) (x:Word) (ok:lasting (alignToDword x)):t.getWord32 x=s.getWord32 x:=
  congrArg (fun w=>extractWord32 w (byteOffset x/4)) (f.mem _ ok)
theorem addrFit (r:Fin 11):(SignGuardData.edgePtr r)=SignRowConfig.W (0xffdfd0+4*r.val) ∧ coords r=SignRowConfig.W (0xffdffc+20*r.val+4*depth r.val) ∧
  SignLeafGather.count (two r)=SignRowConfig.inputs r ∧ (capLast r).val=(if r.val=10 then 11 else 6):=by
  revert r;decide +kernel
end ShrincsGolfCandidate.Sparse2928.SignOwnerConfig
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnerConfig.digit32
