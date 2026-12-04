import ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyRetry
import ShrincsGolfCandidate.Wct5.Machine.GroupedSearchSim
import ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedHmsgSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Helpers Rv Images CodebookHelpers GroupedVerifyRetry

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

abbrev Decoded := GoodDigest
abbrev Frame (s t : MachineState) := ∀ a : Word, a.toNat < 4096 → t.getMem a = s.getMem a
abbrev Digest (ans : BitVec 256) (s : MachineState) :=
  ∀ k < 4, s.getMem (ADDR_DIG + BitVec.ofNat 64 (8*k)) = ans.extractLsb' (64*k) 64

def words (c : Nat) (r : BitVec 128) (msg : Message) (j : Nat) : Word :=
  if j=0 then BitVec.ofNat 64 (3+(c%2^32)*2^32)
  else if j=1 then r.extractLsb' 0 64 else if j=2 then r.extractLsb' 64 64
  else if j=3 then msg.extractLsb' 0 64 else if j=4 then msg.extractLsb' 64 64
  else if j=5 then msg.extractLsb' 128 64 else if j=6 then msg.extractLsb' 192 64 else 0

structure Args (s : MachineState) : Prop where
  pc : s.pc = 0x106c#64
  tag : s.getReg .x5 = 0#64
  src : s.getReg .x10 = 4096#64
  size : s.getReg .x11 = 64#64
  dst : s.getReg .x12 = 0x1240#64

abbrev Buffer (s : MachineState) (c : Nat) (r : BitVec 128) (m : Message) :=
  ∀ j < 8, s.getMem (4096#64 + BitVec.ofNat 64 (8*j)) = words c r m j

theorem buffer_of_query (s : MachineState) (c : Nat) (r : BitVec 128) (m : Message) (h : Args s)
    (q : hashInput s = wireHMsg c r m) : Buffer s c r m := by
  rw [hashInput_eq_mkQuery s 4096#64 1 le_rfl h.src h.size (by decide) (by decide)] at q
  change mkQuery 1 _ _ = mkQuery 1 _ (words c r m) at q
  intro j hj
  have word := congrArg (fun x : Query => unpackWord x.2 j) q
  rwa [query_word _ _ _ hj,query_word _ _ _ hj] at word

theorem query_of_buffer (s : MachineState) (c : Nat) (r : BitVec 128) (m : Message) (h : Args s)
    (b : Buffer s c r m) : hashInput s = wireHMsg c r m := by
  rw [hashInput_eq_mkQuery s 4096#64 1 le_rfl h.src h.size (by decide) (by decide)]
  exact mkQuery_congr b

private theorem selector (i : Nat) (hi : i < 2^32) (r : BitVec 128) (m : Message) :
    ((words i r m 0 >>> 32) &&& 7#64).toNat = i%8 := by
  change (((BitVec.ofNat 64 (3+(i%2^32)*2^32)) >>> 32) &&& 7#64).toNat = _
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hi]
  change ((3+i*4294967296)%18446744073709551616/4294967296) &&& (2^3-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem word_zero (i : Nat) (r : BitVec 128) (m : Message) :
    words i r m 0 = BitVec.ofNat 64 (3+(i%2^32)*2^32) := rfl

private theorem add_constant (a : Nat) :
    BitVec.ofNat 64 a + 4294967296#64 = BitVec.ofNat 64 (a+4294967296) :=
  BitVec.ofNat_add_ofNat a 4294967296

private theorem next_word_nat {B i : Nat} (hi : i+1 < B) :
    (3+(i%B)*B)+B = 3+((i+1)%B)*B := by
  rw [Nat.mod_eq_of_lt (by omega : i<B),Nat.mod_eq_of_lt hi,Nat.add_mul,Nat.one_mul,Nat.add_assoc]

private theorem bump (i : Nat) (hi : i+1 < 2^32) (r : BitVec 128) (m : Message) :
    words i r m 0 + 4294967296#64 = words (i+1) r m 0 := by
  rw [word_zero,word_zero,add_constant]
  exact congrArg (BitVec.ofNat 64) (next_word_nat hi)

private theorem ecallAt : CodeAt verifyImage 0x106c#64 [0x00000073#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem jumpAt : CodeAt verifyImage 0x1070#64 [0x6bc000ef#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem mem_below (s : MachineState) (ans : BitVec 256) (h : Args s) (a : Word)
    (ha : a.toNat < 0x1240) : (writeHash s ans).getMem a = s.getMem a := by
  apply writeHash_getMem_ne <;> rw [h.dst] <;> intro h <;> subst a <;> contradiction

private theorem outDigest (s : MachineState) (ans : BitVec 256) (h : Args s) : Digest ans (writeHash s ans) := by
  have hu := writeHash_getMem_words s ans
  rw [h.dst] at hu
  intro k hk
  have hs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · exact hu.1
  · exact hu.2.1
  · exact hu.2.2.1
  · exact hu.2.2.2

/-- Execute the original digest validation together with the modified result branch. -/
private theorem decoder (s : MachineState) (a : BitVec 256) (ha : Args s) :
    ∃ t k, Steps verifyImage (writeHash s a) k k t ∧ k ≤ 29 ∧
      t.pc = (if (decodeHMsg a).isSome then 0x1078#64 else 0x198c#64) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ u,t.getMem u = (writeHash s a).getMem u := by
  let v := writeHash s a
  have hp : v.pc=0x1070#64 := by dsimp only [v]; rw [writeHash_pc,ha.pc]; decide
  have jf : fetch verifyImage v = some (.base (.JAL .x1 0x6bc#21)) := (jumpAt.fetch v hp).trans rfl
  let x := (v.setReg .x1 (v.pc+4#64)).setPC (v.pc + signExtend21 0x6bc#21)
  have jstep : Steps verifyImage v 1 1 x := Steps.of_jal_ra jf
  have xp : x.pc = VR_PC_check_hmsg := by change v.pc+_=_; rw [hp]; decide
  have xr : x.getReg .x1 = 0x1074#64 := by
    dsimp only [x]; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),hp]; decide
  have xm : ∀ u,x.getMem u=v.getMem u := fun _ => rfl
  have dig := outDigest s a ha
  obtain ⟨k,y,hk,hstep,hyp,hy10,hyreg,hymem⟩ := checkHMsg_spec codeAt_checkHMsg_verify a x xp
    ((xm _).trans (dig 0 (by decide))) ((xm _).trans (dig 1 (by decide)))
    ((xm _).trans (dig 2 (by decide))) ((xm _).trans (dig 3 (by decide)))
  have yp : y.pc=0x1074#64 := by rw [hyp,xr]; decide
  refine ⟨msgPostState y,1+k+1,(jstep.trans hstep).trans (msgPostSteps _ yp),by omega,?_,?_,?_⟩
  · rw [msgPost_pc,hy10]; cases decodeHMsg a <;> rfl
  · change y.getReg .x2 = _
    rw [hyreg .x2 (by decide)]
    dsimp only [x]; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact writeHash_getReg _ _ _
  · intro u; exact (hymem u).trans (xm u)

structure Pending (origin s : MachineState) (r : BitVec 128) (m : Message) (i : Nat) : Prop where
  args : Args s
  buf : Buffer s i r m
  sp : s.getReg .x2 = origin.getReg .x2
  frame : Frame origin s

def Ready (origin : MachineState) (r : BitVec 128) (m : Message) (stop : Nat)
    (s : MachineState) (i rem : Nat) :=
  if rem=0 then s.pc = 0x12cc#64 else i+rem=stop ∧ rem≤8 ∧ Pending origin s r m i

def Hit (origin t : MachineState) (_i : Nat) (v : Decoded) :=
  t.pc=0x1078#64 ∧ t.getReg .x2=origin.getReg .x2 ∧ Frame origin t ∧
    ∃ ans, decodeHMsg ans = some v ∧ Digest ans t

/-- An exact simulation for one H_msg candidate including its decoder, its branch,
    and preparation of the next hash when there is another candidate. -/
private theorem trial (origin : MachineState) (r : BitVec 128) (m : Message) (stop : Nat)
    (aligned : stop%8=0) (bounded : stop<2^32) (s : MachineState) (i rem : Nat)
    (h : Ready origin r m stop s i (rem+1)) :
    SimRun verifyImage s (GroupedSearchSim.attempt (fun c => wireHMsg c r m) decodeHMsg i) 50
      (fun t result cost => cost.cycles ≤ 200 ∧ match result with
        | some d => Hit origin t i d
        | none => Ready origin r m stop t (i+1) rem) := by
  change i+(rem+1)=stop ∧ rem+1≤8 ∧ Pending origin s r m i at h
  obtain ⟨hi,hr,hs⟩ := h
  have hq := query_of_buffer s i r m hs.args hs.buf
  have he : fetch verifyImage s = some (.base .ECALL) := (ecallAt.fetch s hs.args.pc).trans rfl
  have hv := hashArgumentsValid_of s 4096#64 0x1240#64 1 hs.args.src hs.args.size hs.args.dst
    (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold GroupedSearchSim.attempt
  refine (SimRun.bind (SimRun.of_hash he hs.args.tag hv hq) (m₂ := 49)
    (P₂ := fun _ ans _ t v c => v = decodeHMsg ans ∧ c.cycles ≤ 49 ∧
      match v with
      | some d => Hit origin t i d
      | none => Ready origin r m stop t (i+1) rem) ?_).conseq (by decide) ?_
  · intro after ans c hc _
    obtain ⟨rfl,rfl⟩ := hc
    obtain ⟨t,k,hsteps,hk,hp,hsp,hmem⟩ := decoder s ans hs.args
    have frame : Frame origin t := fun u hu =>
      (hmem u).trans ((mem_below s ans hs.args u (by omega)).trans (hs.frame _ hu))
    have hb : Buffer t i r m := by
      intro j hj
      rw [hmem,mem_below s ans hs.args _ (by interval_cases j <;> decide)]
      exact hs.buf j hj
    cases hd : decodeHMsg ans with
    | some d =>
      simp only [hd, Option.isSome_some,if_true] at hp
      have dg : Digest ans t := fun k' hk' => (hmem _).trans (outDigest s ans hs.args _ hk')
      exact (SimRun.of_steps_val (some d) hsteps).conseq (by omega)
        (by rintro _ _ _ ⟨rfl,rfl,rfl⟩ _; exact ⟨rfl,by simpa using hk.trans (by decide : 29≤49),
          hp,hsp.trans hs.sp,frame,ans,hd,dg⟩)
    | none =>
      simp only [hd,Option.isSome_none,Bool.false_eq_true,if_false] at hp
      have header : t.getMem 4096#64 = words i r m 0 := hb 0 (by decide)
      have hsbits := selector i (by omega) r m
      rw [← header] at hsbits
      by_cases hz : rem=0
      · have ee : (((t.getMem 4096#64) >>> 32) &&& 7#64)=7#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [hsbits]; change i%8=7; omega
        have walk := hsteps.trans (msgExhaust_steps t hp ee)
        exact (SimRun.of_steps_val (none : Option Decoded) walk).conseq (by omega)
          (by rintro _ _ _ ⟨rfl,rfl,rfl⟩ _; refine ⟨rfl,by change k+7≤49; omega,?_⟩
              simpa [Ready,hz] using msgEnd_pc (msgGuardState t))
      · have ne : (((t.getMem 4096#64) >>> 32) &&& 7#64)≠7#64 := by
          intro e; rw [e] at hsbits; change 7=i%8 at hsbits; omega
        let v := msgHashState (msgNext t)
        have walk := (hsteps.trans (msgNext_steps t hp ne)).trans (msgHashSteps (msgNext t) (msgNext_pc t))
        have av : Args v := by
          obtain ⟨a,b,c,d,e⟩ := msgHash_args t
          exact ⟨a,b,c,d,e⟩
        have vb : Buffer v (i+1) r m := by
          intro j hj
          change (msgNext t).getMem (4096#64+BitVec.ofNat 64 (8*j)) = _
          by_cases z : j=0
          · subst j
            change (msgNext t).getMem 4096#64 = _
            rw [msgNext_header,header,bump i (by omega)]
          · rw [msgNext_frame t _ (by interval_cases j <;> first | omega | decide),hb j hj]
            simp [words,z]
        have vf : Frame origin v := by
          intro u hu
          change (msgNext t).getMem u=_
          rw [msgNext_frame t u (by intro e; subst u; contradiction),frame _ hu]
        have vp : Pending origin v r m (i+1) := ⟨av,vb,hsp.trans hs.sp,vf⟩
        refine (SimRun.of_steps_val (none : Option Decoded) walk).conseq ?_ ?_
        · change k+11+5≤49; omega
        · rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
          refine ⟨rfl,?_,?_⟩
          · change k+11+5≤49; omega
          · rw [Ready,if_neg hz]; exact ⟨by omega,by omega,vp⟩
  · rintro _ _ _ ⟨_,ans,c1,c2,⟨_,rfl⟩,_,⟨_,hcy,ht⟩,_,rfl⟩ _
    refine ⟨?_,ht⟩
    simp only [ExecCost.add,blocks_wireHMsg,ORACLE_QUERY_RISCV_CYCLES]
    omega

/-- The 8-way verifier at its first hash. All eight rejected digests consume their
    exact public oracle queries and transfer directly to the standard failure path. -/
theorem search8 (s : MachineState) (c : Nat) (r : BitVec 128) (m : Message)
    (ha : Args s) (hq : hashInput s = wireHMsg c r m) (hc : c%8=0) (lim : c < 2^28) :
    SimRun verifyImage s (searchLoop (fun i => wireHMsg i r m) decodeHMsg 8 c) 400
      (fun t result cost => cost.cycles ≤ 1600 ∧ match result with
        | some (i,d) => Hit s t i d
        | none => t.pc=0x12cc#64) := by
  have hh := GroupedSearchSim.search (image:=verifyImage) (fun i => wireHMsg i r m) decodeHMsg
    (Ready s r m (c+8)) (Hit s) (fun t => t.pc=0x12cc#64) 50 200
    (fun _ _ h => by simpa [Ready] using h)
    (fun z j n hj => (trial s r m (c+8) (by omega) (by omega) z j n hj).conseq le_rfl
      (by intro t v cost h _; cases v <;> exact h)) 8 c s
  refine (hh ⟨rfl,by decide,ha,buffer_of_query s c r m ha hq,rfl,fun _ _=>rfl⟩).conseq le_rfl ?_
  intro t v cost h _
  cases v with
  | none => exact h
  | some pair => cases pair; exact h

end ShrincsGolfCandidate.Wct5.Machine.GroupedHmsgSim
