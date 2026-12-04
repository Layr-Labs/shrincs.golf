import ShrincsGolfCandidate.Bgs4.Machine.WidthFinal
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyNodes
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme
open private nodeLo_eq_iff from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
abbrev image := WidthImages.verifyImage
private def first := [0x02003283#32,0x005b9c63#32]
private def second := [0x02803283#32,0x005c1863#32]
private def yes := [0x00100293#32,0x00000513#32,0x2fd0006f#32]
private def hop := [0x00001097#32,0xc50080e7#32]
private def no := [0x00100293#32,0x00100513#32]
private def halt := [0x00100293#32]
shrincs_block pk0 := symRun {} first 0x14dc 3
shrincs_block pk1 := symRun {} second 0x14e4 3
shrincs_block ok := symRun {} yes 0x14ec 4
shrincs_block callFinal := symRun {} hop 0x1ff0 3
shrincs_block bad := symRun {} no 0x14f8 3
shrincs_block ending := symRun {} halt 0x1ff8 2
private theorem firstAt : CodeAt image 0x14dc first :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem secondAt : CodeAt image 0x14e4 second :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem yesAt : CodeAt image 0x14ec yes :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem hopAt : CodeAt image 0x1ff0 hop :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem noAt : CodeAt image 0x14f8 no :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem haltAt : CodeAt image 0x1ff8 halt :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem finAt : CodeAt image 0x2c40 WidthFinal.code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem packed_value (s : MachineState) (p : BitVec 119) (h : WidthEmit.Packed s.getMem p) :
    WidthFinal.bitmap (s.getMem 0x20000#64) (s.getMem 0x20008#64)=p.toNat := by
  let a := s.getMem 0x20000#64
  let b := s.getMem 0x20008#64
  have w : (b.extractLsb' 0 55 ++ a)=p := by
    apply BitVec.eq_of_getLsbD_eq;intro j hj
    rw [←h j hj]
    simp only [BitVec.getLsbD_append,WidthEmit.atBit]
    by_cases lo : j<64
    · simp only [if_pos lo, Nat.div_eq_of_lt lo,Nat.mod_eq_of_lt lo];rfl
    · have d : j/64=1 := by omega
      have m : j%64=j-64 := by omega
      simp (disch:=omega) only [if_neg lo,BitVec.getLsbD_extractLsb',d,m,Nat.zero_add,
        decide_eq_true,decide_true,Bool.true_and];rfl
  obtain eq := congrArg BitVec.toNat w
  simp only [BitVec.toNat_append,BitVec.extractLsb'_toNat,Nat.shiftRight_zero] at eq
  have small : a.toNat<2^64 := a.isLt
  rw [←Nat.shiftLeft_add_eq_or_of_lt (i:=64) small,Nat.shiftLeft_eq] at eq
  change a.toNat+2^64*(b.toNat%2^55)=p.toNat
  omega

private theorem failSteps (s : MachineState) (pc : s.pc=0x14f8#64) :
    ∃ t,Steps image s 2 2 t ∧ fetch image t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧ t.getReg .x10=1#64 := by
  refine ⟨bad.res.toState s,symRun_sound bad noAt s pc trivial,?_,rfl,rfl⟩
  have loaded : CodeAt image 0x1500#64 [0x00000073#32] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  rw [CodeAt.fetch_at loaded 0 _ rfl _ (by rfl)];rfl

theorem fail (s : MachineState) (pc : s.pc=0x14f8#64) :
    SimRun image s (pure (none : Option Unit)) 2 (fun t v c => fetch image t=some (.base .ECALL) ∧
      t.getReg .x5=1#64 ∧ (if t.getReg .x10=0#64 then some () else none)=v ∧ c.cycles≤2) := by
  obtain ⟨t,st,endp,r5,r10⟩ := failSteps s pc
  apply (SimRun.of_steps_val (none : Option Unit) st).conseq le_rfl
  rintro u a c ⟨rfl,rfl,rfl⟩ _
  exact ⟨endp,r5,by rw [r10];decide,le_rfl⟩
private theorem pkSteps (pk : PublicKey) (top : Node) (s : MachineState)
    (key : ∀ i<2, s.getMem (BitVec.ofNat 64 (32+8*i))=pk.extractLsb' (64*i) 64)
    (pc : s.pc=0x14dc#64) (r23 : s.getReg .x23=nodeLo0 top) (r24 : s.getReg .x24=nodeLo1 top) :
    ∃ t n,Steps image s n n t ∧ n≤4 ∧ t.pc=(if nodeLo top=pk then 0x14ec#64 else 0x14f8#64) ∧
      ∀ w,t.getMem w=s.getMem w := by
  have k0 : s.getMem 32#64=pk.extractLsb' 0 64 := key 0 (by decide)
  have k1 : s.getMem 40#64=pk.extractLsb' 64 64 := key 1 (by decide)
  let s1 := pk0.res.toState s
  have st1 : Steps image s 2 2 s1 := symRun_sound pk0 firstAt s pc trivial
  have pc1 : s1.pc=(if nodeLo0 top ≠ pk.extractLsb' 0 64 then 0x14f8#64 else 0x14e4#64) := by
    change (if (s.getReg .x23 != s.getMem 32#64) then _ else _) = _
    rw [r23,k0];simp only [bne_iff_ne]
    split <;> rfl
  by_cases lo : nodeLo0 top=pk.extractLsb' 0 64
  · have en1 : s1.pc=0x14e4#64 := by simpa [lo] using pc1
    let s2 := pk1.res.toState s1
    have st2 : Steps image s1 2 2 s2 := symRun_sound pk1 secondAt s1 en1 trivial
    refine ⟨s2,4,st1.trans st2,le_rfl,?_,fun w => rfl⟩
    change (if (s.getReg .x24 != s.getMem 40#64) then _ else _) = _
    rw [r24,k1]
    by_cases hi : nodeLo1 top=pk.extractLsb' 64 64
    · have yes := (nodeLo_eq_iff top pk).mpr ⟨lo,hi⟩
      simp [hi,yes,E.eval]
    · have no : nodeLo top≠pk := fun h => hi ((nodeLo_eq_iff top pk).mp h).2
      simp [hi,no,E.eval]
  · have ne : nodeLo top ≠ pk := fun h => lo ((nodeLo_eq_iff top pk).mp h).1
    exact ⟨s1,2,st1,by decide,by simpa [lo,ne] using pc1,fun w => rfl⟩

private theorem goodSteps (s : MachineState) (pc : s.pc=0x14ec#64) :
    ∃ t, Steps image s 25 25 t ∧ fetch image t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧
    (t.getReg .x10=0#64 ↔ (WidthFinal.cursor s).toNat≤119 ∧
      WidthFinal.bitmap (s.getMem 0x20000#64) (s.getMem 0x20008#64)<2^(WidthFinal.cursor s).toNat) := by
  let t1 := ok.res.toState s
  have a : Steps image s 3 3 t1 := symRun_sound ok yesAt s pc trivial
  let t2 := callFinal.res.toState t1
  have b : Steps image t1 2 2 t2 := symRun_sound callFinal hopAt t1 (by rfl) trivial
  obtain ⟨t3,c,pc3,ans,_,_⟩ := WidthFinal.final_compact finAt t2 (by rfl)
  have ra : t2.getReg .x1=0x1ff8#64 := by rfl
  have ret : t3.pc=0x1ff8#64 := by rw [pc3,ra];rfl
  let t4 := ending.res.toState t3
  have d : Steps image t3 1 1 t4 := symRun_sound ending haltAt t3 ret trivial
  have loaded : CodeAt image 0x1ffc#64 [0x00000073#32] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  exact ⟨t4,((a.trans b).trans c).trans d,by rw [CodeAt.fetch_at loaded 0 _ rfl _ (by rfl)];rfl,rfl,ans⟩

def endResult (sig : WidthWire.Short) (pk : PublicKey) (flags : List Bool) (top : Node) : Option Unit := do
  let _ ← WidthWire.unpack flags sig
  if nodeLo top=pk then some () else none

theorem pk (sig : WidthWire.Short) (key : PublicKey) (flags : List Bool) (top : Node) (s : MachineState)
    (inputs : WidthVerifyInterface.HtInputs sig key flags s) (len : flags.length=184)
    (pc : s.pc=0x14dc#64) (r23 : s.getReg .x23=nodeLo0 top) (r24 : s.getReg .x24=nodeLo1 top) :
    SimRun image s (pure (endResult sig key flags top)) 40 (fun t v c => fetch image t=some (.base .ECALL) ∧
      t.getReg .x5=1#64 ∧ (if t.getReg .x10=0#64 then some () else none)=v ∧ c.cycles≤40) := by
  obtain ⟨t,n,st,bd,entry,mem⟩ := pkSteps key top s inputs.key pc r23 r24
  by_cases same : nodeLo top=key
  · rw [if_pos same] at entry
    obtain ⟨u,st2,halted,x5,ans⟩ := goodSteps t entry
    have cur : (WidthFinal.cursor t).toNat=WidthBits.lanes flags := by
      simpa only [WidthFinal.cursor,mem,WidthEmit.cursor] using inputs.cursor
    rw [cur,mem,mem,packed_value s _ inputs.packed] at ans
    have readable : u.getReg .x10=0#64 ↔ WidthWire.Readable flags sig :=
      ⟨fun h => ⟨len,(ans.mp h).1,(ans.mp h).2,inputs.rankValid⟩,
       fun h => ans.mpr ⟨h.2.1,h.2.2.1⟩⟩
    apply (SimRun.of_steps_val (endResult sig key flags top) (st.trans st2)).conseq (by omega)
    rintro w z c ⟨rfl,rfl,rfl⟩ _
    refine ⟨halted,x5,?_,by change n+25≤40;omega⟩
    by_cases acc : WidthWire.Readable flags sig
    · simp [endResult,WidthWire.unpack,acc,same,readable.mpr acc]
    · simp [endResult,WidthWire.unpack,acc,readable.not.mpr acc]
  · rw [if_neg same] at entry
    obtain ⟨u,st2,halted,x5,x10⟩ := failSteps t entry
    apply (SimRun.of_steps_val (endResult sig key flags top) (st.trans st2)).conseq (by omega)
    rintro w z c ⟨rfl,rfl,rfl⟩ _
    refine ⟨halted,x5,?_,by change n+2≤40;omega⟩
    cases e : WidthWire.unpack flags sig <;> simp [endResult,e,same,x10]
#print axioms pk

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyEnd
