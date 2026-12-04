import ShrincsGolfCandidate.V3.Compact2943.VerifyPreludeTypes
import ShrincsGolfCandidate.V3.Compact2943.VerifyScan
import ShrincsGolfCandidate.V3.Compact2943.VerifyLoaded
import ShrincsGolfCandidate.V3.Compact2943.VerifyTailAux
namespace ShrincsGolfCandidate.V3.Compact2943.VerifySelected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Requests
open VerifyBars (W)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure StoreReady (m : Message) (pk : PublicKey) (s : Wire.Short) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc=0x1db4
  words : VerifyMixed.Words st (VerifyTail.tailWord s 0) (VerifyTail.tailWord s 1)
    (VerifyTail.tailWord s 2) (VerifyTail.tailWord s 3)
  counters : VerifyRaw.RawRegs st (Counters.decode (Wire.compactView s).counters)
  groupR : st.getReg .x24=W (8*(Wire.compactView s).group.toNat)
  jR : st.getReg .x25=W j
  buf : st.getReg .x26=8192
  saved : VerifyMixed.Saves (VerifyTail.loaded m pk s) st
  memory : ∀ a,¬VerifyTail.scratch a → st.getMem a=(VerifyTail.loaded m pk s).getMem a

theorem run (answer : Tape) (i : Nat) (m : Message) (pk : PublicKey) (s : Wire.Short)
    (u : MachineState) (init : VerifyPrelude.Ready (VerifyTail.loaded m pk s) u (Wire.compactView s).counters)
    (base : ((((VerifyTail.tailWord s 2) <<< 30) >>> 39) &&& 0xfffffffffffffff8#64) =
       W (8*(Wire.compactView s).group.toNat)) :
    let q := Wire.compactView s
    let sel := VerifyScan.scanOn answer i m (Views.randomizer q.lowNodes) (8*q.group.toNat) 7 0
    ∃ k c t,k≤280 ∧ c≤1300 ∧ sel.2≤7 ∧ sel.1≤7 ∧
      Trace VerifyImage.image answer i u k c sel.2 sel.2 t ∧ StoreReady m pk s sel.1 t := by
  intro q sel
  let d := VerifyBlocks.packet.res.toState u
  have pkt : Steps VerifyImage.image u 32 32 d := VerifyBlocks.packet_steps u init.pc
  have baseW : u.getReg .x18=VerifyTail.tailWord s 2 := init.words.w2.trans (VerifyTail.tail2 m pk s)
  have fit : (((u.getReg .x18 <<< 30) >>> 39) &&& 0xfffffffffffffff8#64) = W (8*q.group.toNat) := by
    rw [baseW];exact base
  obtain ⟨pc,st,preg,pmem⟩ := VerifyPacket.ready u m (Views.randomizer q.lowNodes)
    (8*q.group.toNat) fit ((VerifyLoaded.inputs m pk s).of_mem init.mem)
  have room : 8*q.group.toNat+7<2^25 := by have bound:=q.group.isLt;omega
  obtain ⟨ks,cs,count,off,t,path,hk,hc,hq,_,ho,atStore,idx,sreg,smem,eq⟩ :=
    VerifyScan.run answer i d m _ _ 7 0 st pc rfl room
  change (off,count)=sel at eq
  have eqO := congrArg Prod.fst eq
  have eqQ := congrArg Prod.snd eq
  change off=sel.1 at eqO
  change count=sel.2 at eqQ
  subst off count
  refine ⟨_,_,t,by omega,by omega,hq,ho,Trace.ordinary pkt path,?_⟩
  have preserved (reg : Reg) (hs : reg∉[.x5,.x10,.x11,.x12,.x13,.x14,.x25,.x27])
      (hp : reg∉[.x5,.x24,.x25,.x26,.x28,.x29,.x30,.x31]) : t.getReg reg=u.getReg reg :=
    (sreg reg hs).trans (preg reg hp)
  refine ⟨atStore,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,
    (sreg _ (by decide)).trans st.baseR,idx,(sreg _ (by decide)).trans st.buf,?_,?_⟩
  · exact (preserved _ (by decide) (by decide)).trans (init.words.w0.trans (VerifyTail.tail0 m pk s))
  · exact (preserved _ (by decide) (by decide)).trans (init.words.w1.trans (VerifyTail.tail1 m pk s))
  · exact (preserved _ (by decide) (by decide)).trans baseW
  · exact (preserved _ (by decide) (by decide)).trans (init.words.w3.trans (VerifyTail.tail3 m pk s))
  · exact (preserved _ (by decide) (by decide)).trans init.counters.c0
  · exact (preserved _ (by decide) (by decide)).trans init.counters.c1
  · exact (preserved _ (by decide) (by decide)).trans init.counters.c2
  · exact (preserved _ (by decide) (by decide)).trans init.counters.c3
  · intro reg hh
    apply Eq.trans _ (init.regs reg hh)
    simp only [VerifyMixed.saved,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact preserved _ (by decide) (by decide)
  · intro a ha
    apply Eq.trans (smem a ?_)
    · exact (pmem a (fun bad => ha (by
        simp only [VerifyPacket.buffer,List.mem_cons,List.not_mem_nil,or_false] at bad
        rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold VerifyTail.scratch <;> decide))).trans (init.mem a)
    · intro bad
      apply ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with rfl|rfl|rfl|rfl|rfl <;> unfold VerifyTail.scratch <;> decide

end ShrincsGolfCandidate.V3.Compact2943.VerifySelected
