import ShrincsGolfCandidate.Wct5.Machine.GroupedWotsLow
import ShrincsGolfCandidate.Wct5.Machine.GroupedWotsDecode
import ShrincsGolfCandidate.Wct5.Machine.GroupedWotsRetryEffects

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedWotsTrial
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5 Wire Scheme Codebook
open Images Rv Helpers CodebookHelpers GroupedVerifyRetry GroupedWotsSearch GroupedSearchSim

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

private def Ready (origin : MachineState) (l tree leaf base : Nat) (cur : Node)
    (s : MachineState) (i rem : Nat) : Prop :=
  i+rem=base+2 ∧ base ≤ i ∧ RegsPreserved clobbered origin s ∧ InputFrame origin s ∧
  match rem with
  | 0 => s.pc=0x12cc#64
  | _+1 => HashState s l tree leaf i cur

private theorem round {origin s : MachineState} {l tree leaf base i rem : Nat} {cur : Node}
    (aligned : base%2=0) (bounded : base<2^24)
    (ready : Ready origin l tree leaf base cur s i (rem+1)) (ans : BitVec 256) :
    ∃ t k c, Steps verifyImage (writeHash s ans) k c t ∧ k ≤ 159 ∧ c ≤ 290 ∧
      match decodeWots l ans with
      | some d => Hit origin t l tree leaf i cur d
      | none => Ready origin l tree leaf base cur t (i+1) rem := by
  obtain ⟨range,lower,regs0,frame0,st⟩ := ready
  obtain ⟨u,k,c,steps,hk,hc,regs,mem,post⟩ := after_answer st ans
  have ru : RegsPreserved clobbered origin u := regs0.trans regs (fun _ h => h) (fun _ h => h)
  have fu : InputFrame origin u := fun a ha => (mem a (by omega)).trans (frame0 a ha)
  cases valid : decodeWots l ans with
  | some d =>
    rw [valid] at post
    exact ⟨u,k,c,steps,by omega,by omega,⟨post.1,ru,fu,post.2,decodeWots_valid valid⟩⟩
  | none =>
    rw [valid] at post
    have header : u.getMem 4096#64 = word l tree leaf i cur 0 :=
      (mem _ (by decide)).trans (st.words 0 (by decide))
    have lowBits : (((u.getMem 4096#64) >>> 24) &&& 1#64) = BitVec.ofNat 64 (i%2) := by rw [header,header_low]
    cases rem with
    | zero =>
      have low : i%2=1 := by omega
      have stop := wotsExhaust_steps u post (by rw [lowBits,low])
      have endr : RegsPreserved clobbered u (exhausted u) :=
        (SymState.regsPreserved (clob := clobbered) (st := wotsGuardSym.res.st) rfl u _).trans
          (SymState.regsPreserved (clob := clobbered) (st := wotsEndSym.res.st) rfl _ _)
          (fun _ h => h) (fun _ h => h)
      refine ⟨exhausted u,k+7,c+7,steps.trans stop,by omega,by omega,by
        refine ⟨by omega,by omega,ru.trans endr (fun _ h => h) (fun _ h => h),?_,wotsEnd_pc _⟩
        exact fun a ha => (exhausted_input u a ha).trans (fu a ha)⟩
    | succ rem =>
      have low : i%2≠1 := by omega
      have notLast : (((u.getMem 4096#64) >>> 24) &&& 1#64) ≠ 1#64 := by
        rw [lowBits]
        intro eq
        have n := congrArg BitVec.toNat eq
        have range8 := Nat.mod_lt i (by decide : 0<2)
        change i%2%18446744073709551616=1 at n
        rw [Nat.mod_eq_of_lt (by omega)] at n
        exact low n
      have retry := wotsNext_steps u post notLast
      have setup : Steps verifyImage (wotsNext u) 5 5 (rehash u) := wotsHashSteps _ (wotsNext_pc u)
      have nextRegs := ru.trans (rehash_regs u) (fun _ h => h) (fun _ h => h)
      have nextFrame : InputFrame origin (rehash u) := fun a ha =>
        (rehash_mem u a (by intro e; subst a; contradiction)).trans (fu a ha)
      have nextWords : AtWords (rehash u) l tree leaf (i+1) cur := by
        intro j hj
        by_cases hz : j=0
        · subst j
          change (rehash u).getMem 4096#64 = _
          rw [rehash_zero, header, header_increment (by omega)]
        · have address := buffer_word_address j hj
          have ne : ADDR_HBUF+BitVec.ofNat 64 (8*j)≠4096#64 := by
            intro eq; rw [eq] at address; change 4096=4096+8*j at address; omega
          rw [rehash_mem u _ ne,mem _ (by omega),st.words j hj,word_independent _ _ _ _ _ _ hz]
      obtain ⟨hpc,h5,h10,h11,h12⟩ := wotsHash_args u
      exact ⟨rehash u,k+11+5,c+11+5,(steps.trans retry).trans setup,by omega,by omega,by
        exact ⟨by omega,by omega,nextRegs,nextFrame,⟨hpc,h5,h10,h11,h12,nextWords,(rehash_regs u .x22 (by decide)).trans ((regs .x22 (by decide)).trans st.layer),st.layer_lt⟩⟩⟩

/-- Two adjacent raw WOTS counters are attempted in ascending order. The first
    success leaves all decoded chain digits ready for the verifier's tree routine. -/
theorem search (origin : MachineState) (l tree leaf base : Nat) (cur : Node)
    (aligned : base%2=0) (bounded : base<2^24) (state : HashState origin l tree leaf base cur) :
    SimRun verifyImage origin (searchLoop (fun i => wireHWots l tree leaf i cur) (decodeWots l) 2 base) (160*2)
      (fun t value c => c.cycles ≤ 420*2 ∧ match value with
        | some (i,d) => Hit origin t l tree leaf i cur d
        | none => t.pc=0x12cc#64 ∧ InputFrame origin t) := by
  let q := fun i => wireHWots l tree leaf i cur
  refine (GroupedSearchSim.search (image := verifyImage) q (decodeWots l) (Ready origin l tree leaf base cur)
      (fun t i d => Hit origin t l tree leaf i cur d) (fun t => t.pc=0x12cc#64 ∧ InputFrame origin t) 160 420 ?_ ?_ 2 base origin ?_).conseq le_rfl ?_
  · intro s i r
    exact ⟨r.2.2.2.2,r.2.2.2.1⟩
  · intro s i rem r
    have st : HashState s l tree leaf i cur := r.2.2.2.2
    have fetchHash : fetch verifyImage s = some (.base .ECALL) := by unfold fetch; rw [st.pc]; rfl
    have admissible := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 st.src st.len st.dest le_rfl
      (by decide) (by decide) (by decide) (by decide)
    have equiv := SimRun.of_hash fetchHash st.operation admissible (query_of_words st.src st.len st.words)
    unfold attempt
    let P := fun t (v : Option WotsDigits) (c : ExecCost) => c.cycles ≤ 290 ∧ match v with
        | some d => Hit origin t l tree leaf i cur d
        | none => Ready origin l tree leaf base cur t (i+1) rem
    refine (SimRun.bind equiv (m₂:=159) (P₂:=fun _ _ _ => P) ?_).conseq (by decide) ?_
    · intro written ans c1 hpost _
      rcases hpost with ⟨rfl,rfl⟩
      obtain ⟨u,k,c,steps,hk,hc,condition⟩ := round aligned bounded r ans
      exact (SimRun.of_steps_val (decodeWots l ans) steps).conseq hk
        (by rintro _ _ _ ⟨rfl,rfl,rfl⟩ _;exact ⟨hc,condition⟩)
    · rintro t v total ⟨written,ans,c1,c2,⟨rfl,rfl⟩,_,⟨hc,cond⟩,_,rfl⟩ _
      refine ⟨?_,by cases v <;> exact cond⟩
      change 130+c2.cycles ≤ 420
      omega
  · exact ⟨rfl,le_rfl,fun _ _=>rfl,fun _ _=>rfl,state⟩
  · rintro t (_ | ⟨i,d⟩) c h _ <;> exact h

end ShrincsGolfCandidate.Wct5.Machine.GroupedWotsTrial
