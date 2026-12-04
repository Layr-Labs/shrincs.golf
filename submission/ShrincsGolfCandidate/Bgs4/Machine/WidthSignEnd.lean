import ShrincsGolfCandidate.Bgs4.Machine.WidthSignHtState
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignPack
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Images Wire Scheme Codebook WidthSignLegacy
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
private def failCode := [0x00100293#32,0x00100513#32]
private def endCode := [0x00100293#32]
shrincs_block failBlock := symRun {} failCode 0x10c0 3
shrincs_block endBlock := symRun {} endCode 0x23e4 2
private theorem failAt : CodeAt image 0x10c0 failCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem endAt : CodeAt image 0x23e4 endCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def Halted (t : MachineState) (v : Option WidthWire.Short) : Prop :=
  fetch image t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧ WidthSignPack.output t=v

theorem fail (s : MachineState) (pc : s.pc=SG_PC_sign_fail) :
    SimRun image s (pure (none : Option WidthWire.Short)) 2 (fun t v c => Halted t v ∧ c.cycles≤2) := by
  let t := failBlock.res.toState s
  have st : Steps image s 2 2 t := symRun_sound failBlock failAt s pc trivial
  have ec : CodeAt image 0x10c8#64 [0x00000073#32] := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have endp : fetch image t=some (.base .ECALL) := by rw [CodeAt.fetch_at ec 0 _ rfl t (by rfl)];rfl
  apply (SimRun.of_steps_val (none : Option WidthWire.Short) st).conseq le_rfl
  rintro u z c ⟨rfl,rfl,rfl⟩ _
  exact ⟨⟨endp,rfl,rfl⟩,le_rfl⟩

theorem finish (skSeed r : BitVec 128) (ctr : Nat) (gd : GoodDigest) (s : MachineState)
    (state : Option WidthPublic.Acc) (lim : ctr<M_FTS) (out : WidthSignHt.Finish skSeed r ctr s state) :
    SimRun image s (pure (state >>= WidthPublic.signPlan.finish r ctr gd)) 4310
      (fun t v c => Halted t v ∧ c.cycles≤4310) := by
  cases state with
  | none => exact (fail s out).conseq (by decide) (fun _ _ _ ⟨h,c⟩ _ => ⟨h,by omega⟩)
  | some acc =>
    obtain ⟨⟨ns,cs⟩,fs⟩ := acc
    obtain ⟨pc,_,inv,flags,flen,cl,fc,htc⟩ := out
    obtain ⟨u,st,entry,ra,raw,valid,pm,words⟩ := before skSeed r ctr ns cs fs s pc lim inv flags cl fc htc flen
    obtain ⟨v,n,m,st2,nsz,msz,vpc,encoded⟩ := WidthSignPack.pack u entry ra _ valid raw fs flen pm words
    let t := endBlock.res.toState v
    have st3 : Steps image v 1 1 t := symRun_sound endBlock endAt v vpc trivial
    have ec : CodeAt image 0x23e8#64 [0x00000073#32] := CodeAt.of_take (by decide) (by decide) (by decide) rfl
    have endp : fetch image t=some (.base .ECALL) := by rw [CodeAt.fetch_at ec 0 _ rfl t (by rfl)];rfl
    let wire := WidthWire.pack fs (encodeSig (fields r ctr ns cs))
    change SimRun image s (pure wire) 4310 _
    apply (SimRun.of_steps_val wire ((st.trans st2).trans st3)).conseq (by omega)
    rintro w z c ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨endp,rfl,encoded⟩,by change 106+m+1≤4310;omega⟩
#print axioms finish
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignEnd
