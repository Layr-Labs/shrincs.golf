import ShrincsGolfCandidate.Match.Machine.FoldCalls
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false
namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
section SWa
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
/-! ### Yukon S-Wa: the merged walk body (after the key generator's v7, `FoldKg7`)
One body serves plain and absorbing walks: the absorbing body with `beq x17,x0,+20` after the two `hi`
words. A plain walk runs with `x17 = 0`, so the gate skips the four absorbing words every step; an absorbing
walk's `x17` is its table pointer, which is never 0. Each step costs one step and one cycle more than the
unmerged walk. -/
variable {image : Image} {base : Word} {tab : Nat}
def wStepsPer (p : Bool) := stepsPer p + 1
def wCyclesPer (p : Bool) := cyclesPer p + 1
structure WStepAt (image : Image) (base : Word) : Prop where
  hi : CodeAt image base hiCode
  gate : CodeAt image (base+8#64) [Trace.Compact.wGateWord]
  load : CodeAt image (base+12#64) [0x0008d503#32]
  ptr : CodeAt image (base+16#64) Trace.Compact.ptrCode30
  store : CodeAt image (base+28#64) storeCode
  hash : CodeAt image (base+40#64) [0x00000073#32]
  back : CodeAt image (base+44#64) Trace.Compact.wStepBack
theorem wStepCode_length : Trace.Compact.wStepCode.length = 23 := rfl
theorem wStepAt (hc : CodeAt image base Trace.Compact.wStepCode) :
    WStepAt image base := by
  have h := CodeAt.sub hc 0 2 (by simp [wStepCode_length])
  rw [show BitVec.ofNat 64 (4*0) = 0#64 by rfl,BitVec.add_zero] at h
  exact ⟨h,CodeAt.sub hc 2 1 (by simp [wStepCode_length]),CodeAt.sub hc 3 1 (by simp [wStepCode_length]),
    CodeAt.sub hc 4 3 (by simp [wStepCode_length]),CodeAt.sub hc 7 3 (by simp [wStepCode_length]),
    CodeAt.sub hc 10 1 (by simp [wStepCode_length]),CodeAt.sub hc 11 12 (by simp [wStepCode_length])⟩
structure WalkAtW (tab : Nat) (base ex : Word) (l : Fin 4) (lf c st n : Nat) (x : Node) (s : MachineState) : Prop where
  pc : s.pc = if n = 0 then ex else base
  regs : NodeRegs s .x28 .x29 .x30 x
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  x16 : s.getReg .x16 = BitVec.ofNat 64 n
  x25 : s.getReg .x25 = 1#64 <<< 33
  x27 : s.getReg .x27 = 135#64
  src : if c < (row91 l).plain then s.getReg .x10 = 0x1000#64 ∧ s.getReg .x17 = 0#64
    else s.getReg .x17 = pointerBase tab l c n
shrincs_block gateStepW := symRun {} [Trace.Compact.wGateWord] 0x1000#64 1
shrincs_block ptrStep30 := symRun {} Trace.Compact.ptrCode30 0x1000#64 3
shrincs_block stepBackS := symRun {} Trace.Compact.wStepBack 0x26dc#64 12
abbrev ptrRegs30 : List Reg := [.x6,.x10,.x17,.x30]
theorem pointer_ne_zero (l : Fin 4) (valid : Site tab l) {c st n : Nat} (hc : c < (row91 l).size)
    (height : st + (n+1) = (row91 l).top c) : pointerBase tab l c (n+1) ≠ 0#64 := by
  have b := valid
  unfold Site at b
  have i : c - (row91 l).plain < 9 := by unfold S54F.Row.size at hc; omega
  have k : n+1 < htW l := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width at height
    change st + (n+1) = htW l - _ - 1 at height
    omega
  have := Nat.mul_le_mul_right (htW l*4) i
  rw [Nat.succ_mul] at this
  have lo : RO_FOLD_ODD = 0xff3c90 := rfl
  have mem : MEMORY_BYTES = 2^24 := rfl
  intro e
  have e' := congrArg BitVec.toNat e
  unfold pointerBase tabOffset at e'
  rw [bv_ofNat_toNat_of_lt (by omega)] at e'
  simp at e'
private theorem upperStep3 (x y z : Node) :
    (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| upperPair y z =
      BitVec.ofNat 64 (hiMaskOf [x,y,z]) <<< 40 := by
  have hm : hiMaskOf [x,y,z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by
    simp [hiMaskOf]; ring
  rw [hm,upperPair]
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  generalize nodeHiBit x = a at *
  generalize nodeHiBit y = b at *
  generalize nodeHiBit z = d at *
  interval_cases a <;> interval_cases b <;> interval_cases d <;> decide
theorem walk_prepareW (l : Fin 4) (valid : Site tab l) {c st n tree lf : Nat} {s : MachineState}
    {v : S54F.Table} {x : Node} {ex : Word} (code : WStepAt image base)
    (hc : c < (row91 l).size) (height : st + (n+1) = (row91 l).top c)
    (b : BuffersBase tab l tree c v s) (h : WalkAtW tab base ex l lf c st (n+1) x s) :
    ∃ t k, k = (if plainAt l c then 3 else 7) ∧ Steps image s k k t ∧ t.pc = base + 28#64 ∧
      RegsPreserved ptrRegs30 s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
      t.getReg .x6 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)) ∧
      (c < (row91 l).plain → t.getReg .x17 = 0#64) ∧
      ((row91 l).plain ≤ c → t.getReg .x17 = pointerBase tab l c n) := by
  have pc : s.pc = base := by simpa using h.pc
  have run := symRun_reloc hiStep rfl code.hi s pc trivial
  let u := hiStep.res.st.toState s (hiStep.res.pc.eval s + (base - 0x1000#64))
  have pu : u.pc = base + 8#64 := bv_reloc_eq base _ _ rfl
  have ru : RegsPreserved ptrRegs30 s u := SymState.regsPreserved rfl s _
  have u6 : u.getReg .x6 = (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| packHdr0 0 KIND_F_HT l lf c st 0 := by
    rw [← h.regs.2.2,← h.x13]; rfl
  have u17 : u.getReg .x17 = s.getReg .x17 := rfl
  have rung := symRun_reloc gateStepW rfl code.gate u pu trivial
  let g := gateStepW.res.st.toState u (gateStepW.res.pc.eval u + ((base+8#64) - 0x1000#64))
  have rg : ∀ r, g.getReg r = u.getReg r := fun r => by cases r <;> rfl
  have rgp : RegsPreserved ptrRegs30 u g := fun r _ => rg r
  have pg : g.pc = if u.getReg .x17 = 0#64 then base + 28#64 else base + 12#64 := by
    by_cases hz : u.getReg .x17 = 0#64
    · rw [if_pos hz]
      simp only [g,Result.toState,SymState.toState_pc,gateStepW.res,E.eval,CmpOp.eval,RegFile.get]
      simp [hz]; bv_omega
    · rw [if_neg hz]
      simp only [g,Result.toState,SymState.toState_pc,gateStepW.res,E.eval,CmpOp.eval,RegFile.get]
      simp [hz]; bv_omega
  have g6 : g.getReg .x6 = u.getReg .x6 := rg .x6
  have src := h.src
  by_cases plain : c < (row91 l).plain
  · rw [if_pos plain] at src
    have eq : plainAt l c = true := decide_eq_true plain
    have z17 : u.getReg .x17 = 0#64 := u17.trans src.2
    refine ⟨g,3,by rw [eq]; rfl,run.trans rung,by rw [pg,if_pos z17],ru.trans rgp (fun _ h => h) (fun _ h => h),
      fun _ => rfl,?_,?_,fun _ => (rg .x17).trans z17,by omega⟩
    · rw [sourceAt,if_pos plain,rg .x10]; exact src.1
    · rw [g6,u6,BitVec.or_comm,siblings,if_pos plain,show hiMaskOf [x] = nodeHiBit x by simp [hiMaskOf]]
      exact packHdr0_or_hiMask _ _ _ _ _ _ (by have := nodeHiBit_lt2 x; omega)
  rw [if_neg plain] at src
  have flag : plainAt l c = false := decide_eq_false plain
  have nz : u.getReg .x17 ≠ 0#64 := by rw [u17,src]; exact pointer_ne_zero l valid hc height
  have pg' : g.pc = base + 12#64 := by rw [pg,if_neg nz]
  have lo : (row91 l).plain ≤ c := by omega
  obtain ⟨acc,load,dec⟩ := lookup_source_base l valid b.ro hc lo height
  let a := sourceAt (row91 l) c st
  let z := (g.setReg .x10 (BitVec.ofNat 64 a)).setPC (g.pc+4)
  have gs : g.getReg .x17 = pointerBase tab l c (n+1) := (rg .x17).trans (u17.trans src)
  have su : Steps image g 1 1 z := by
    have hf : fetch image g = some (.base (.LHU .x10 .x17 0)) :=
      (CodeAt.fetch_at code.load 0 0x0008d503#32 rfl g (by simpa using pg')).trans rfl
    have eq : ordinaryStep g (.base (.LHU .x10 .x17 0)) = some z := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,gs,show signExtend12 0 = 0#64 from rfl,
        BitVec.add_zero,acc,↓reduceIte,execInstrBr]
      exact congrArg (fun w => some ((g.setReg .x10 w).setPC (g.pc+4))) load
    exact Steps.step hf eq (Steps.refl _)
  have pz : z.pc = base + 16#64 := by
    change g.pc + 4#64 = _
    rw [pg',BitVec.add_assoc]; rfl
  have rz : RegsPreserved ptrRegs30 g z :=
    setReg_regsPreserved (clob := ptrRegs30) (rd := .x10) (by decide) g (BitVec.ofNat 64 a)
  let i := (row91 l).ix c st
  have early := (row91 l).earlier lo ((row91 l).top c-1-st)
  change i < (row91 l).m+3 ∧ (row91 l).left i < c ∧ (¬ (row91 l).pad i → (row91 l).left i+1 < c) at early
  have shape := (row91 l).shape.1
  have addr : z.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA i) := by
    change BitVec.ofNat 64 (sourceAt (row91 l) c st) + _ = _
    rw [sourceAt,if_neg plain,BitVec.ofNat_add,BitVec.add_assoc]; exact BitVec.add_zero _
  have sz := symRun_reloc ptrStep30 rfl code.ptr z pz (by
    simp only [Result.obligs,ptrStep30.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,and_true]
    exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
  let t := ptrStep30.res.st.toState z (ptrStep30.res.pc.eval z + ((base+16#64)-0x1000#64))
  have pt : t.pc = base + 28#64 :=
    bv_reloc_off base _ _ _ (by simp only [ptrStep30.res,E.eval]; decide)
  have rt : RegsPreserved ptrRegs30 z t := SymState.regsPreserved rfl z _
  have sub : ∀ r ∈ ptrRegs30, r ∈ ptrRegs30 := fun _ g => g
  refine ⟨t,7,by rw [flag]; rfl,((run.trans rung).trans su).trans sz,pt,
    ((ru.trans rgp sub sub).trans rz sub sub).trans rt sub sub,fun _ => rfl,rfl,?_,fun h => absurd h plain,fun _ => ?_⟩
  · have bits := (b.pairs i early.1).bits early.2.1
    have right : (if (row91 l).left i+1 < c then ((row91 l).pair v i).2 else 0) = ((row91 l).pair v i).2 := by
      split
      · rfl
      next hbad => rw [S54F.Row.pair, if_pos (by by_contra hp; exact hbad (early.2.2 hp))]
    rw [right] at bits
    have z6 : z.getReg .x6 = u.getReg .x6 := g6
    change z.getReg .x6 ||| z.getMem (z.getReg .x10 + 18446744073709551608#64) = _
    have mem : ∀ q, z.getMem q = s.getMem q := fun _ => rfl
    rw [addr,mem,bits,z6,u6,BitVec.or_comm _ (packHdr0 ..),BitVec.or_assoc,upperStep3,
      siblings,if_neg plain]
    exact packHdr0_or_hiMask _ _ _ _ _ _ ((hiMaskOf_lt_pow _).trans_le (by exact show 2^3 ≤ 2^24 by decide))
  · have z17 : z.getReg .x17 = pointerBase tab l c (n+1) := gs
    rw [← dec,← z17]; rfl
theorem walk_store2 (code : CodeAt image base storeCode)
    {s : MachineState} {a : Nat} {x : Node} {header : Word}
    (pc : s.pc = base) (ha : a+64 ≤ 0x1000000) (h8 : a%8 = 0)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 a) (x6 : s.getReg .x6 = header)
    (x28 : s.getReg .x28 = nodeLo0 x) (x29 : s.getReg .x29 = nodeLo1 x) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = base+12#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ p, p ≠ BitVec.ofNat 64 a → p ≠ BitVec.ofNat 64 (a+16) → p ≠ BitVec.ofNat 64 (a+24) →
        t.getMem p = s.getMem p) ∧ t.getMem (BitVec.ofNat 64 a) = header ∧
      t.getMem (BitVec.ofNat 64 (a+16)) = nodeLo0 x ∧ t.getMem (BitVec.ofNat 64 (a+24)) = nodeLo1 x := by
  have a16 : BitVec.ofNat 64 a + 16#64 = BitVec.ofNat 64 (a+16) := bv_ofNat_add _ _
  have a24 : BitVec.ofNat 64 a + 24#64 = BitVec.ofNat 64 (a+24) := bv_ofNat_add _ _
  have st := symRun_reloc storeStep rfl code s pc (by
    simp only [Result.obligs,storeStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a16,a24,BitVec.add_zero,x10]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,st,bv_reloc_eq base _ _ rfl,fun r => by cases r <;> rfl,?_,?_,?_,?_⟩
  · intro p h0 h16 h24
    simp only [Result.toState, SymState.toState_getMem, storeStep.res, memEval, Addr.eval,
      E.eval, a16,a24,BitVec.add_zero,x10,if_neg h0,if_neg h16,if_neg h24]
  all_goals
    simp only [Result.toState, SymState.toState_getMem, storeStep.res, memEval, Addr.eval,
      E.eval, a16,a24,BitVec.add_zero,x10,x6,x28,x29,if_true]
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
theorem walk_postW (l : Fin 4) {c st n lf : Nat} {R : Word} (code : WStepAt image 0x26b0#64)
    (hst : st+n+1 ≤ (row91 l).top c) {s : MachineState} {ans : BitVec 256}
    (pc : s.pc = 0x26b0#64 + 44#64)
    (x7 : s.getReg .x7 &&& ~~~1#64 = R)
    (x12 : s.getReg .x12 = ADDR_HOUT)
    (x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0)
    (x16 : s.getReg .x16 = BitVec.ofNat 64 (n+1))
    (x25 : s.getReg .x25 = 1#64 <<< 33)
    (x27 : s.getReg .x27 = 135#64) (out : HoutAt s ans) :
    ∃ t, Steps image s 12 15 t ∧ t.pc = R ∧
      NodeRegs t .x28 .x29 .x30 (chainNodeOf ans) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+1) 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x6,.x13,.x16,.x28,.x29,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have b := (row91 l).shape.2.2.1
  unfold S54F.Row.top S54F.Row.width at hst
  have run := symRun_sound stepBackS code.back s pc (by
    simp only [Result.obligs,stepBackS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x12,ADDR_HOUT]
    decide)
  let r := stepBackS.res
  let t := r.toState s
  have t16 : t.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [t,r,Result.toState_getReg,stepBackS.res,RegFile.get,E.eval,BinOp.eval,x16]
    exact bv_add_neg_one (by omega)
  have run' : Steps image s 12 15 t := by
    simpa only [t,r,stepBackS.res] using run
  refine ⟨t,run',?_,?_,?_,t16,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact x7
  · have a : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 := out 0 (by decide)
    have b : s.getMem (ADDR_HOUT+8#64) = ans.extractLsb' 64 64 := out 1 (by decide)
    have d : s.getMem (ADDR_HOUT+16#64) = ans.extractLsb' 128 64 := out 2 (by decide)
    obtain ⟨e0,e1,e2⟩ := chainNodeOf_parts ans
    refine ⟨?_,?_,?_⟩ <;> simp only [t,r,Result.toState_getReg,stepBackS.res,RegFile.get,E.eval,BinOp.eval,x12,x27,a,b,d]
    exacts [e0.symm,e1.symm,e2.symm]
  · simp only [t,r,Result.toState_getReg,stepBackS.res,RegFile.get,E.eval,BinOp.eval,x13,x25]
    exact packHdr0_add_step _ _ _ _ _ (by omega)
theorem body_stepW (l : Fin 4) (valid : Site tab l) {c st n tree lf : Nat} {s : MachineState}
    {v : S54F.Table} {x : Node} {ex R : Word} (code : WStepAt image 0x26b0#64)
    (hlo : lf < 1024) (hc : c < (row91 l).size)
    (height : st + (n+1) = (row91 l).top c)
    (b : BuffersBase tab l tree c v s) (h7 : s.getReg .x7 &&& ~~~1#64 = R)
    (h : WalkAtW tab 0x26b0#64 ex l lf c st (n+1) x s) :
    SimRun image s (hQuery ((row91 l).query (address tree lf) v c st x)) (wStepsPer (plainAt l c))
      (fun t ans k => WalkAtW tab R R l lf c (st+1) n (chainNodeOf ans) t ∧
        WalkFrame l c s t ∧ k = ⟨wStepsPer (plainAt l c),wCyclesPer (plainAt l c),1,1⟩) := by
  obtain ⟨u,j,hj,su,pu,ru,mu,u10,u6,u17p,u17⟩ := walk_prepareW l valid code hc height b h
  have bd := sourceBounds (row91 l) c st
  obtain ⟨w,sw,pw,rw,mw,w0,w2,w3⟩ := walk_store2 code.store pu (by omega) bd.1 u10 u6
    ((ru .x28 (by decide)).trans h.regs.1) ((ru .x29 (by decide)).trans h.regs.2.1)
  let a := sourceAt (row91 l) c st
  have unchanged (d : Nat) (hd : d = 8 ∨ 32 ≤ d ∧ d < 64) :
      w.getMem (BitVec.ofNat 64 (a+d)) = s.getMem (BitVec.ofNat 64 (a+d)) := by
    unfold a
    rw [mw _ (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))
      (ofNat_ne (by omega) (by omega) (by omega)),mu]
  have w10 := (rw .x10).trans u10
  have w11 := (rw .x11).trans ((ru _ (by decide)).trans h.x11)
  have w12 := (rw .x12).trans ((ru _ (by decide)).trans h.x12)
  obtain ⟨treeMem,tail⟩ := tail_payload l b st
  have hq := walk_query l hlo w10 w11 w0 ((unchanged 8 (by omega)).trans treeMem) w2 w3 (v := v) (by
    intro i hi
    rw [Nat.add_assoc,unchanged _ (by omega),← Nat.add_assoc]
    exact tail i hi)
  have hf : fetch image w = some (.base .ECALL) :=
    (CodeAt.fetch_at code.hash 0 0x00000073#32 rfl w (by rw [pw,BitVec.add_assoc]; simp)).trans decode_ecall
  have hv := hashArgumentsValid_of w _ ADDR_HOUT 1 w10 w11 w12 le_rfl
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact bd.1)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hh := SimRun.of_hash hf ((rw .x5).trans ((ru _ (by decide)).trans h.x5)) hv hq
  refine ((SimRun.steps_then (su.trans sw) hh).then_steps_var (M := 12) ?_).conseq
    (by rw [hj]; cases plainAt l c <;> decide) (fun _ _ _ e _ => e)
  rintro _ ans _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  let z := writeHash w ans
  have pz : z.pc = 0x26b0#64 + 44#64 := by
    rw [show z = writeHash w ans by rfl,writeHash_pc,pw,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have out : HoutAt z ans := by
    have hw := writeHash_getMem_words w ans
    rw [w12] at hw
    intro i hi
    interval_cases i
    exacts [hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
  have rz (r : Reg) : z.getReg r = u.getReg r := (writeHash_getReg _ _ _).trans (rw r)
  have rs : RegsPreserved ptrRegs30 s z := fun r hr => (rz r).trans (ru r hr)
  obtain ⟨t,run,pt,node,t13,t16,rt,mt⟩ := walk_postW l (R := R) code (by omega) pz
    (by rw [rs .x7 (by decide)]; exact h7)
    ((rs _ (by decide)).trans h.x12) ((rs _ (by decide)).trans h.x13)
    ((rs _ (by decide)).trans h.x16) ((rs _ (by decide)).trans h.x25)
    ((rs _ (by decide)).trans h.x27) out
  have regs : RegsPreserved walkRegs s t := rs.trans rt (by decide) (by decide)
  refine ⟨_,_,_,le_rfl,run,⟨by simp [pt],node,(regs _ (by decide)).trans h.x5,
    (regs _ (by decide)).trans h.x11,
    (regs _ (by decide)).trans h.x12,t13,t16,(regs _ (by decide)).trans h.x25,
    (regs _ (by decide)).trans h.x27,?_⟩,⟨regs,?_⟩,?_⟩
  · split
    · exact ⟨(rt _ (by decide)).trans ((rz _).trans (u10.trans (by rw [sourceAt,if_pos (by assumption)]))),
        (rt _ (by decide)).trans ((rz _).trans (u17p (by assumption)))⟩
    · exact (rt _ (by decide)).trans ((rz _).trans (u17 (by omega)))
  · intro p hp
    have hz : z.getMem p = w.getMem p := by
      have := hp.1
      apply writeHash_getMem_ne <;> rw [w12] <;> rintro rfl <;> revert this <;> decide
    rw [mt,hz,mw,mu]
    all_goals
      have keep := hp.2 st
      dsimp only at keep
      intro eq
      have := congrArg BitVec.toNat eq
      rw [bv_ofNat_toNat_of_lt (by omega)] at this
      omega
  · have one : ((row91 l).query (address tree lf) v c st x).blocks = 1 := by
      unfold S54F.Row.query; split <;> rfl
    rw [hj,one]
    cases plainAt l c <;> rfl
theorem WalkAtW.rebase {b b' ex ex' : Word} {l : Fin 4} {lf c st n : Nat} {x : Node} {s : MachineState}
    (eb : b = b') (ee : ex = ex') (h : WalkAtW tab b ex l lf c st n x s) :
    WalkAtW tab b' ex' l lf c st n x s := eb ▸ ee ▸ h
shrincs_block ordCallS := symRun {} (Trace.Compact.ordLoop.take 1) 0x270c#64 1
shrincs_block ordBneS := symRun {} ((Trace.Compact.ordLoop.drop 1).take 1) 0x2710#64 1
shrincs_block l0BeqS := symRun {} (Trace.Compact.loop0Tail.take 1) 0x2728#64 1
shrincs_block l0CallS := symRun {} ((Trace.Compact.loop0Tail.drop 1).take 1) 0x272c#64 1
shrincs_block l0JmpS := symRun {} ((Trace.Compact.loop0Tail.drop 2).take 1) 0x2730#64 1
shrincs_block l3BeqS := symRun {} (Trace.Compact.loop3Tail.take 1) 0x2760#64 1
shrincs_block l3CallS := symRun {} ((Trace.Compact.loop3Tail.drop 1).take 1) 0x2764#64 1
shrincs_block l3JmpS := symRun {} ((Trace.Compact.loop3Tail.drop 2).take 1) 0x2768#64 1
theorem run13W (l : Fin 4) (c : Nat)
    (valid : Site tab l) (step : CodeAt image 0x26b0 Trace.Compact.wStepCode)
    (ord : CodeAt image 0x270c Trace.Compact.ordLoop) {tree lf : Nat} {v : S54F.Table}
    (hlo : lf < 1024) (hc : c < (row91 l).size) (n st : Nat) (height : st + n = (row91 l).top c)
    {s : MachineState} {x : Node} (b : BuffersBase tab l tree c v s)
    (h : WalkAtW tab 0x270c#64 0x2714#64 l lf c st n x s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c n st x) (stepsPer (plainAt l c)*n + 3*n)
      fun t w k => t.pc = 0x2714#64 ∧ t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+n) 0 ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧
        k = ⟨stepsPer (plainAt l c)*n + 3*n,cyclesPer (plainAt l c)*n + 3*n,n,n⟩ := by
  have code := wStepAt step
  have cCall : CodeAt image 0x270c#64 (Trace.Compact.ordLoop.take 1) := CodeAt.sub ord 0 1 (by decide)
  have cBne : CodeAt image 0x2710#64 ((Trace.Compact.ordLoop.drop 1).take 1) := CodeAt.sub ord 1 1 (by decide)
  induction n generalizing st s x with
  | zero =>
    rw [S54F.Row.walkM,Nat.mul_zero,Nat.mul_zero]
    refine (SimRun.of_steps_val (fun _ : Nat => x) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simpa using h.pc,h.x13,h.regs,⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩,by simp⟩
  | succ n ih =>
    rw [S54F.Row.walkM]
    have hpc : s.pc = 0x270c#64 := by simpa using h.pc
    have st1 := symRun_sound ordCallS cCall s hpc trivial
    let s1 := ordCallS.res.toState s
    have r1 : RegsPreserved [.x7] s s1 := SymState.regsPreserved rfl s _
    have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have b1 : BuffersBase tab l tree c v s1 := b.keep valid ⟨r1.mono (by decide), fun _ _ => m1 _⟩
    have h1 : WalkAtW tab 0x26b0#64 0x26b0#64 l lf c st (n+1) x s1 :=
      ⟨by simp [s1,ordCallS.res]; rfl, nrKeep h.regs r1 (by decide),
       (r1 _ (by decide)).trans h.x5, (r1 _ (by decide)).trans h.x11,
       (r1 _ (by decide)).trans h.x12, (r1 _ (by decide)).trans h.x13,
       (r1 _ (by decide)).trans h.x16, (r1 _ (by decide)).trans h.x25,
       (r1 _ (by decide)).trans h.x27,
       by rw [r1 .x10 (by decide), r1 .x17 (by decide)]; exact h.src⟩
    have one := body_stepW l valid (R := 0x2710#64) code hlo hc height b1
      (by simp only [s1,ordCallS.res,Result.toState_getReg,RegFile.get,E.eval]; decide) h1
    have bneStep : ∀ (t : MachineState) (ans : BitVec 256),
        WalkAtW tab 0x2710#64 0x2710#64 l lf c (st+1) n (chainNodeOf ans) t →
        Steps image t 1 1 (ordBneS.res.toState t) ∧
          WalkAtW tab 0x270c#64 0x2714#64 l lf c (st+1) n (chainNodeOf ans) (ordBneS.res.toState t) ∧
          WalkFrame l c t (ordBneS.res.toState t) := by
      intro t ans ht
      have tpc : t.pc = 0x2710#64 := by rw [ht.pc]; split_ifs <;> rfl
      have st2 := symRun_sound ordBneS cBne t tpc trivial
      let t2 := ordBneS.res.toState t
      have r2 : RegsPreserved [] t t2 := SymState.regsPreserved rfl t _
      have m2 : ∀ a, t2.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
      have hpc2 : t2.pc = if n = 0 then 0x2714#64 else 0x270c#64 := by
        simp only [t2, Result.toState_pc, ordBneS.res, E.eval, CmpOp.eval, RegFile.get, ht.x16, bne_iff_ne]
        by_cases hn : n = 0
        · subst hn; simp
        · have : BitVec.ofNat 64 n ≠ 0#64 := ofNat_ne (by
            have := (row91 l).shape.2.2.1; unfold S54F.Row.top S54F.Row.width at height; omega) (by decide) hn
          simp [hn, this]
      refine ⟨st2, ⟨hpc2, nrKeep ht.regs r2 (by decide),
        (r2 _ (by decide)).trans ht.x5, (r2 _ (by decide)).trans ht.x11,
        (r2 _ (by decide)).trans ht.x12, (r2 _ (by decide)).trans ht.x13,
        (r2 _ (by decide)).trans ht.x16, (r2 _ (by decide)).trans ht.x25,
        (r2 _ (by decide)).trans ht.x27,
        by rw [r2 .x10 (by decide), r2 .x17 (by decide)]; exact ht.src⟩,
        ⟨r2.mono (by decide), fun _ _ => m2 _⟩⟩
    have stepFull := (SimRun.steps_then st1 one).bind
      (m₂ := 1 + (stepsPer (plainAt l c) * n + 3 * n))
      (P₂ := fun t _ _ u y k => ∃ c1, (∃ w : Nat → Node, (u.pc = 0x2714#64 ∧
          u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+1+n) 0 ∧
          NodeRegs u .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c (ordBneS.res.toState t) u ∧
          c1 = ⟨stepsPer (plainAt l c)*n + 3*n,cyclesPer (plainAt l c)*n + 3*n,n,n⟩) ∧
          y = fun i => if i = st then x else w i) ∧
        c1.steps ≤ stepsPer (plainAt l c)*n + 3*n ∧ k = (⟨1,1,0,0⟩ : ExecCost).add c1)
      fun t ans _ ht _ => by
        obtain ⟨_, ⟨ht1, f1, _⟩, _, _⟩ := ht
        obtain ⟨st2, ht2, f2⟩ := bneStep t ans ht1
        exact SimRun.steps_then st2 (simMapBind (ih (st+1) (by omega)
          ((b1.keep valid f1).keep valid f2) ht2) (fun w i => if i = st then x else w i))
    refine stepFull.conseq (by simp only [wStepsPer, ordCallS.res]; rw [Nat.mul_succ,Nat.mul_succ]; omega) ?_
    rintro u _ k ⟨t,a,k1,k2,⟨k1',⟨ht1,f1,rfl⟩,_,rfl⟩,_,⟨k2',⟨w,⟨pu,u13,nu,f3,rfl⟩,rfl⟩,_,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    have f1' : WalkFrame l c s t := WalkFrame.trans ⟨r1.mono (by decide), fun _ _ => m1 _⟩ f1
    obtain ⟨_, _, f2⟩ := bneStep t a ht1
    refine ⟨pu, by rw [show st+(n+1) = st+1+n by omega]; exact u13, nu, ?_, ?_⟩
    · exact WalkFrame.trans f1' (WalkFrame.trans f2 f3)
    · simp only [ExecCost.add,wStepsPer,wCyclesPer,ordCallS.res,Nat.mul_succ,ExecCost.mk.injEq]
      omega
end SWa
namespace Trace.Compact
open SFit (activeBase activeCount bitmap cacheEnd points)
set_option maxHeartbeats 2000000
variable {image : Image} {base : Word} {l : Fin 4} {c tree lf src dst i j n : Nat}
    {s t u : MachineState} {x : S54F.Sends} {v : S54F.Table} {tr : Bool} {tab : Nat}
def blk (i n : Nat) := (loopWords.drop i).take n
shrincs_block bEnt := symRun {} (blk 0 1) 0x29c4#64 1
shrincs_block bHead := symRun {} (blk 1 10) 0x29c8#64 10
shrincs_block bEvenPre := symRun {} (blk 11 4) 0x29f0#64 4
shrincs_block bEvenL0 := symRun {} (blk 15 4) 0x2a00#64 4
shrincs_block bEvenL2 := symRun {} (blk 16 3) 0x2a04#64 3
shrincs_block bOdd := symRun {} (blk 19 4) 0x2a10#64 4
shrincs_block bShort := symRun {} (blk 23 3) 0x2a20#64 3
shrincs_block bLong := symRun {} (blk 24 2) 0x2a24#64 2
shrincs_block bKind := symRun {} (blk 26 6) 0x2a2c#64 6
shrincs_block bFlag := symRun {} (blk 32 1) 0x2a44#64 1
shrincs_block bCall := symRun {} (blk 33 1) 0x2a48#64 1
shrincs_block bRec := symRun {} (blk 34 7) 0x2a4c#64 7
shrincs_block bSlot := symRun {} (blk 41 9) 0x2a68#64 9
shrincs_block bH0 := symRun {} (blk 50 5) 0x2a8c#64 5
shrincs_block bNext := symRun {} (blk 61 2) 0x2ab8#64 2
shrincs_block bH1 := symRun {} (blk 55 8) 0x2aa0#64 8
shrincs_block bRoot := symRun {} (blk 63 10) 0x2ac0#64 10
/-- Yukon S-Wa: every walk returns to the tail at 0x2a4c. -/
def retPC (_ : Bool) : Word := 0x2a4c#64
def HeadOK (l : Fin 4) (c : Nat) (tr : Bool) : Prop :=
  (anchor l tr &&& 264#64 == 0#64) = decide (l.val % 2 = 0) ∧
  (l.val % 2 = 0 →
    (l.val = 0 → (if BitVec.slt 0#64 (W c + 18446744073709551605#64) then 1#64 else 0#64) + 52#64 = W ((row91 l).top c)) ∧ (l.val = 2 → (if BitVec.ult 0#64 (W c) then 1#64 else 0#64) + 52#64 = W ((row91 l).top c)) ∧
    BitVec.slt 0#64 ((W c + 18446744073709551605#64) * 216#64) = !plainAt l c ∧
    (plainAt l c = false → (W c + 18446744073709551605#64) * 216#64 + 18446744073709551612#64 =
      W (tabOffset l (c-(row91 l).plain) ((row91 l).top c)))) ∧
  (l.val % 2 = 1 →
    ((if BitVec.ult (W c) 2#64 then 1#64 else 0#64) == 0#64) = decide (2 ≤ c) ∧
    (2 ≤ c → 42#64 - (if BitVec.ult (W c) 2#64 then 1#64 else 0#64) = W ((row91 l).top c)) ∧ (c < 2 → 42#64 - (if BitVec.ult (anchor l tr &&& 264#64) 100#64 then 1#64 else 0#64) = W ((row91 l).top c)) ∧
    BitVec.slt 0#64 ((W c + 18446744073709551604#64) * 172#64) = !plainAt l c ∧
    (plainAt l c = false → (W c + 18446744073709551604#64) * 172#64 + 18446744073709551612#64 =
      W (tabOffset l (c-(row91 l).plain) ((row91 l).top c)))) ∧
  ((anchor l tr + 4#64) &&& 18446744073709551614#64) = north (anchor l tr) true ∧
  JumpOK (north (anchor l tr) true) (walkPC l tr)
instance (l : Fin 4) (c : Nat) (tr : Bool) : Decidable (HeadOK l c tr) := by
  unfold HeadOK; infer_instance
theorem head_ok (l : Fin 4) (c : Nat) (tr : Bool) (md : GoodMode l tr) (hc : c < (row91 l).size) :
    HeadOK l c tr := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Fin 22) (m : Bool), GoodMode a m → b.val < (row91 a).size →
      HeadOK a b.val m := by decide +kernel
  exact all l ⟨c,cl⟩ tr md hc
def TailOK (l : Fin 4) (c : Nat) (tr : Bool) : Prop :=
  (anchor l tr &&& 8#64) >>> 3 = W (l.val % 2) ∧
  (!BitVec.slt (W c - W (l.val % 2)) 18#64) = decide ((row91 l).plain+6 ≤ c) ∧
  (c < (row91 l).plain+6 →
    (W c + ((((if BitVec.ult (W c) 13#64 then 1#64 else 0#64) ^^^ 1#64) &&& W (l.val % 2)))) * 36#64 =
      W (72*pairIndex (row91 l) c + 36*memberIndex (row91 l) c) ∧
    (W c + ((((if BitVec.ult (W c) 13#64 then 1#64 else 0#64) ^^^ 1#64) &&& W (l.val % 2)))) &&& 1#64 =
      W (memberIndex (row91 l) c)) ∧
  ((row91 l).plain+6 ≤ c →
    ((W c - W (l.val % 2)) <<< 3) + ((W c - W (l.val % 2)) <<< 4) + 18446744073709551184#64 =
      W (24*(c-((row91 l).plain+6))) ∧
    ((W c - W (l.val % 2)) <<< 3) + ((W c - W (l.val % 2)) <<< 4) + 18446744073709551192#64 =
      W (24*(c-((row91 l).plain+6))+8) ∧
    ((W c - W (l.val % 2)) <<< 3) + ((W c - W (l.val % 2)) <<< 4) + 18446744073709551200#64 =
      W (24*(c-((row91 l).plain+6))+16) ∧
    (W c - W (l.val % 2) != 20#64) = decide (c+1 < (row91 l).size))
instance (l : Fin 4) (c : Nat) (tr : Bool) : Decidable (TailOK l c tr) := by
  unfold TailOK; infer_instance
theorem tail_ok (l : Fin 4) (c : Nat) (tr : Bool) (md : GoodMode l tr) (hc : c < (row91 l).size) :
    TailOK l c tr := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Fin 22) (m : Bool), GoodMode a m → b.val < (row91 a).size →
      TailOK a b.val m := by decide +kernel
  exact all l ⟨c,cl⟩ tr md hc
theorem blk_at (h : CodeAt image 0x29c4 loopWords) (i n : Nat) {pc : Word}
    (e : 0x29c4#64 + BitVec.ofNat 64 (4*i) = pc ∧ i + n ≤ loopWords.length) :
    CodeAt image pc (blk i n) := by
  obtain ⟨e1,e2⟩ := e
  have := CodeAt.sub h i n e2
  subst e1; exact this
theorem res_pc (r : Result) (s : MachineState) : (r.toState s).pc = r.pc.eval s := rfl
theorem link_regs {s u t : MachineState} {a : Word} (ru : RegsPreserved walkRegs s u)
    (rt : RegsPreserved [.x4,.x17] u t) (h4 : t.getReg .x4 = a) :
    RegsPreserved walkRegs (s.setReg .x4 a) t := by
  intro r hr
  by_cases e : r = .x4
  · subst e; rw [h4,MachineState.getReg_setReg_eq (by decide)]
  · have n17 : r ∉ [Reg.x4,Reg.x17] := by
      intro hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with h|h
      · exact e h
      · subst h; exact hr (by decide)
    rw [rt r n17,ru r hr,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e)]
structure PreCall (tab : Nat) (l : Fin 4) (lf c : Nat) (tr : Bool) (z : Node) (s : MachineState) : Prop where
  pc : s.pc = if plainAt l c then 0x2a44#64 else 0x2a48#64
  x8 : s.getReg .x8 = anchor l tr
  node : NodeRegs s .x28 .x29 .x30 z
  x10 : s.getReg .x10 = 0x1000#64
  x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0
  x16 : s.getReg .x16 = W ((row91 l).top c)
  x17 : plainAt l c = false → s.getReg .x17 = pointerBase tab l c ((row91 l).top c)
/-- Yukon S-Wa: the call costs one more step for a plain chain (`addi x17,x0,0`). -/
def callStepsW (l : Fin 4) (c : Nat) : Nat := if plainAt l c then 3 else 2
theorem call_run (md : GoodMode l tr) (hc : c < (row91 l).size) (links : Sites image)
    (code : CodeAt image 0x29c4 loopWords) {z : Node} (h : PreCall tab l lf c tr z s) :
    ∃ t, Steps image s (callStepsW l c) (callStepsW l c) t ∧ t.pc = walkPC l tr ∧ t.getReg .x4 = retPC (plainAt l c) ∧
      RegsPreserved [.x4,.x17] s t ∧
      (c < (row91 l).plain → t.getReg .x17 = 0#64) ∧ ((row91 l).plain ≤ c → t.getReg .x17 = s.getReg .x17) ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨_,_,_,hn,hj⟩ := head_ok l c tr md hc
  have s0 := links.entry l tr md
  have link : jumpAt image (north (anchor l tr) true) (walkPC l tr) :=
    CodeAt.sub s0 1 1 (by simp [headerBlock])
  have call (y : MachineState) (py : y.pc = 0x2a48#64) (y8 : y.getReg .x8 = anchor l tr) :
      ∃ t, Steps image y 2 2 t ∧ t.pc = walkPC l tr ∧ t.getReg .x4 = 0x2a4c#64 ∧
        RegsPreserved [.x4] y t ∧ ∀ a, t.getMem a = y.getMem a := by
    have st := symRun_sound bCall (blk_at code 33 1 (by decide)) y py trivial
    generalize e : bCall.res.toState y = u at st
    have pu : u.pc = north (anchor l tr) true := by
      rewrite [← e]; rw [← hn,← y8]; rfl
    have j := jump_run hj link pu
    refine ⟨_,st.trans j,rfl,?_,?_,?_⟩
    · rw [MachineState.getReg_setPC]; rewrite [← e]; rfl
    · intro r hr
      rw [MachineState.getReg_setPC]; rewrite [← e]
      exact SymState.regsPreserved (clob := [.x4]) rfl y _ r hr
    · intro a; rewrite [← e]; rfl
  have pc := h.pc
  unfold callStepsW
  by_cases plain : c < (row91 l).plain
  · have hp : plainAt l c = true := decide_eq_true plain
    rw [hp] at pc ⊢
    simp only [if_true] at pc ⊢
    have st := symRun_sound bFlag (blk_at code 32 1 (by decide)) s pc trivial
    generalize e : bFlag.res.toState s = u at st
    have pu : u.pc = 0x2a48#64 := by rewrite [← e]; rfl
    have u8 : u.getReg .x8 = anchor l tr := by rewrite [← e]; exact h.x8
    have u17 : u.getReg .x17 = 0#64 := by rewrite [← e]; rfl
    have ru : RegsPreserved [.x17] s u := by rewrite [← e]; exact SymState.regsPreserved rfl s _
    have mu : ∀ a, u.getMem a = s.getMem a := by rewrite [← e]; exact SymState.memEq_of_nil rfl s _
    obtain ⟨t,st2,pt,t4,rt,mt⟩ := call u pu u8
    refine ⟨t,st.trans st2,pt,t4,ru.trans rt (by decide) (by decide),fun _ => ?_,fun h => absurd h (by omega),
      fun a => (mt a).trans (mu a)⟩
    rw [rt .x17 (by decide)]; exact u17
  · have hp : plainAt l c = false := decide_eq_false plain
    rw [hp] at pc ⊢
    simp only [Bool.false_eq_true,if_false] at pc ⊢
    obtain ⟨t,st2,pt,t4,rt,mt⟩ := call s pc h.x8
    exact ⟨t,st2,pt,t4,rt.mono (by decide),fun h => absurd h plain,fun _ => rt .x17 (by decide),mt⟩
theorem hdr_word (hlo : lf < 1024) (hc : c < 22) {tree src dst : Nat} {x : S54F.Sends} {v : S54F.Table}
    (g : GenAtBase tab l tree lf src dst x c v s) :
    (W c <<< 28) ||| s.getReg .x24 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
  have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
  rw [BitVec.or_comm] at hdr
  rw [g.x24]; exact hdr
theorem ptr_word {m k : Word} {off : Nat} (h : m + k = W off) :
    (m + W tab) + k = W (tab + off) := by
  rw [BitVec.add_assoc,BitVec.add_comm (W tab),← BitVec.add_assoc,h,BitVec.add_comm,W,W,W,bv_ofNat_add]
private theorem layer_bit50 (l : Fin 4) (lf : Nat) (ev : l.val % 2 = 0) :
    BitVec.slt (((W l.val <<< 12) ||| (W lf <<< 16)) <<< 50) 0#64 = decide (l.val = 2) := by
  have hb : ((W l.val <<< 12) ||| (W lf <<< 16)) <<< 50 = W l.val <<< 62 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or]
    by_cases h62 : 62 ≤ i
    · simp [show i < 64 by omega, show ¬ i < 50 by omega, show ¬ i < 62 by omega,
            show i - 50 < 64 by omega, show ¬ i - 50 < 12 by omega, show i - 50 < 16 by omega,
            show i - 50 - 12 = i - 62 by omega]
    · by_cases h50 : 50 ≤ i
      · simp [show i < 64 by omega, show ¬ i < 50 by omega, show i < 62 by omega,
              show i - 50 < 64 by omega, show i - 50 < 12 by omega, show i - 50 < 16 by omega]
      · simp [show i < 50 by omega, show i < 62 by omega]
  rw [hb]
  have h : l.val = 0 ∨ l.val = 2 := by omega
  rcases h with h0 | h2
  · rw [h0]; decide
  · rw [h2]; decide
theorem pre_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size) (md : GoodMode l tr)
    (code : CodeAt image 0x29c4 loopWords)
    (pc : s.pc = 0x29c8#64) (x13 : s.getReg .x13 = W c) (mode : s.getReg .x8 = anchor l tr)
    (g : GenAtBase tab l tree lf src dst x c v s) :
    ∃ u, Steps image s (headS l c - 2) (headS l c + 1) u ∧ PreCall tab l lf c tr (x c) u ∧
      RegsPreserved walkRegs s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  obtain ⟨hpar,hev,hod,_⟩ := head_ok l c tr md hc
  have ad : s.getReg .x21 + ((s.getReg .x13 <<< 3) + (s.getReg .x13 <<< 4)) = W (src+24*c) := by
    rw [g.x21,x13,index_sum c cl]; exact bv_ofNat_add _ _
  have h8 := sp.src8
  have lim := sp.srcHi
  have s1 := symRun_sound bHead (blk_at code 1 10 (by decide)) s pc (by
    change accessValid (s.getReg .x21 + ((s.getReg .x13 <<< 3) + (s.getReg .x13 <<< 4)) + 16#64) 8 = true ∧
      accessValid (s.getReg .x21 + ((s.getReg .x13 <<< 3) + (s.getReg .x13 <<< 4)) + 8#64) 8 = true ∧
      accessValid (s.getReg .x21 + ((s.getReg .x13 <<< 3) + (s.getReg .x13 <<< 4)) + 0#64) 8 = true
    rw [ad]
    have v (k : Nat) (h : k ≤ 16) (e : k%8 = 0) :
        accessValid (W (src+24*c) + W k) 8 = true := by
      rw [W,W,bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
    exact ⟨v 16 le_rfl rfl,v 8 (by decide) rfl,v 0 (by decide) rfl⟩)
  generalize e1 : bHead.res.toState s = t1 at s1
  have p1 : t1.pc = if (s.getReg .x8 &&& 264#64 == 0#64) = true then 0x29f0#64 else 0x2a10#64 := by
    rewrite [← e1]
    change (if ((s.getReg .x8 &&& 264#64) != 0#64) = true then 0x2a10#64 else 0x29f0#64) = _
    by_cases h : s.getReg .x8 &&& 264#64 = 0#64 <;> simp [h]
  rw [mode,hpar] at p1
  have r1 : RegsPreserved [.x6,.x7,.x10,.x16,.x28,.x29,.x30] s t1 := by
    rewrite [← e1]; exact SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := by rewrite [← e1]; exact SymState.memEq_of_nil rfl s _
  have n1 : NodeRegs t1 .x28 .x29 .x30 (x c) := by
    have inp : NodeAt s (W (src+24*c)) (x c) := g.inputs c hc
    rw [← ad] at inp
    rewrite [← e1]; exact inp
  have q1 : t1.getReg .x10 = 0x1000#64 := by rewrite [← e1]; exact g.x26
  have k1 : t1.getReg .x13 = W c := (r1 _ (by decide)).trans x13
  have a1 : t1.getReg .x8 = anchor l tr := (r1 _ (by decide)).trans mode
  have y1 : t1.getReg .x24 = s.getReg .x24 := r1 _ (by decide)
  have w1 : t1.getReg .x23 = W tab := (r1 _ (by decide)).trans g.x23
  have v1 : t1.getReg .x7 = anchor l tr &&& 264#64 := by
    rewrite [← e1]; change s.getReg .x8 &&& 264#64 = _; rw [mode]
  by_cases ev : l.val % 2 = 0
  ·
    obtain ⟨cnt0,cnt2,knd,ptr⟩ := hev ev
    rw [if_pos (by simpa using ev)] at p1
    have s2a := symRun_sound bEvenPre (blk_at code 11 4 (by decide)) t1 p1 trivial
    generalize e2a : bEvenPre.res.toState t1 = t2a at s2a
    have r2a : RegsPreserved [.x6,.x7,.x17] t1 t2a := by
      rewrite [← e2a]; exact SymState.regsPreserved rfl t1 _
    have m2a : ∀ a, t2a.getMem a = t1.getMem a := by rewrite [← e2a]; exact SymState.memEq_of_nil rfl t1 _
    have hbit : BitVec.slt (t1.getReg .x24 <<< 50) 0#64 = decide (l.val = 2) := by
      rw [y1, g.x24]; exact layer_bit50 l lf ev
    have p2a : t2a.pc = if l.val = 2 then 0x2a04#64 else 0x2a00#64 := by
      have q : t2a.pc = E.eval t1 bEvenPre.res.pc := by rewrite [← e2a]; exact res_pc _ _
      rw [show bEvenPre.res.pc = E.ite .lt (.bin .sll (.reg .x24) (.c 50#64)) (.c 0#64) (.c 10756#64) (.c 10752#64) from rfl] at q
      have h50 : (50#64 : Word).toNat % 64 = 50 := rfl
      simp only [E.eval, CmpOp.eval, BinOp.eval, h50] at q
      rw [q, hbit]; by_cases h2 : l.val = 2 <;> simp [h2]
    have x13_2a : t2a.getReg .x13 = W c := (r2a _ (by decide)).trans k1
    have x24_2a : t2a.getReg .x24 = s.getReg .x24 := (r2a _ (by decide)).trans y1
    have x23_2a : t2a.getReg .x23 = W tab := (r2a _ (by decide)).trans w1
    have x17_2a : t2a.getReg .x17 = W c + 18446744073709551605#64 := by
      rewrite [← e2a]; change t1.getReg .x13 + 18446744073709551605#64 = _; rw [k1]
    have x6_2a : t2a.getReg .x6 = if BitVec.ult 0#64 (W c) then 1#64 else 0#64 := by
      rewrite [← e2a]; change (if BitVec.ult 0#64 (t1.getReg .x13) then 1#64 else 0#64) = _; rw [k1]
    by_cases h2 : l.val = 2
    · rw [if_pos h2] at p2a
      have s2b := symRun_sound bEvenL2 (blk_at code 16 3 (by decide)) t2a p2a trivial
      generalize e2b : bEvenL2.res.toState t2a = t2b at s2b
      have r2b : RegsPreserved [.x6,.x16] t2a t2b := by
        rewrite [← e2b]; exact SymState.regsPreserved rfl t2a _
      have m2b : ∀ a, t2b.getMem a = t2a.getMem a := by rewrite [← e2b]; exact SymState.memEq_of_nil rfl t2a _
      have p2b : t2b.pc = 0x2a2c#64 := by rewrite [← e2b]; rfl
      have x6_2b : t2b.getReg .x6 = 216#64 := by rewrite [← e2b]; rfl
      have x17_2b : t2b.getReg .x17 = W c + 18446744073709551605#64 := (r2b _ (by decide)).trans x17_2a
      have x16_2b : t2b.getReg .x16 = W ((row91 l).top c) := by
        rewrite [← e2b]; change t2a.getReg .x6 + 52#64 = _; rw [x6_2a]; exact cnt2 h2
      have s4 := symRun_sound bKind (blk_at code 26 6 (by decide)) t2b p2b trivial
      generalize e4 : bKind.res.toState t2b = t2 at s4
      have r4 : RegsPreserved [.x6,.x13,.x17] t2b t2 := by
        rewrite [← e4]; exact SymState.regsPreserved rfl t2b _
      have r2 : RegsPreserved [.x6,.x7,.x13,.x16,.x17] t1 t2 :=
        (RegsPreserved.trans (c := [.x6,.x7,.x16,.x17]) r2a r2b (by decide) (by decide)).trans r4 (by decide) (by decide)
      have hs : headS l c - 2 = 10 + (4 + 3 + 6) := by unfold headS; rw [if_neg (by omega), if_pos ev]
      have hk : headS l c + 1 = 10 + (4 + 3 + 9) := by unfold headS; rw [if_neg (by omega), if_pos ev]
      refine ⟨t2,(s1.trans ((s2a.trans s2b).trans s4)).of_eq hs.symm hk.symm,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
      · rewrite [← e4]
        change (if BitVec.slt 0#64 (t2b.getReg .x17 * t2b.getReg .x6) = true then 0x2a48#64 else 0x2a44#64) = _
        rw [x17_2b,x6_2b,knd]; cases plainAt l c <;> rfl
      · exact (r2 _ (by decide)).trans a1
      · exact nrKeep n1 r2 (by decide)
      · exact (r2 _ (by decide)).trans q1
      · rewrite [← e4]
        change (t2b.getReg .x13 <<< 28) ||| t2b.getReg .x24 = _
        rw [(r2b _ (by decide)).trans x13_2a,(r2b _ (by decide)).trans x24_2a]; exact hdr_word hlo cl g
      · exact (r4 _ (by decide)).trans x16_2b
      · intro hp
        rewrite [← e4]
        change (t2b.getReg .x17 * t2b.getReg .x6 + t2b.getReg .x23) + 18446744073709551612#64 = _
        rw [x17_2b,x6_2b,(r2b _ (by decide)).trans x23_2a]; exact ptr_word (ptr hp)
      · exact r1.trans r2 (by decide) (by decide)
      · intro a
        rewrite [← e4]
        exact (SymState.memEq_of_nil rfl t2b _ a).trans ((m2b a).trans ((m2a a).trans (m1 a)))
    · have h0 : l.val = 0 := by omega
      rw [if_neg h2] at p2a
      have s2b := symRun_sound bEvenL0 (blk_at code 15 4 (by decide)) t2a p2a trivial
      generalize e2b : bEvenL0.res.toState t2a = t2b at s2b
      have r2b : RegsPreserved [.x6,.x16] t2a t2b := by
        rewrite [← e2b]; exact SymState.regsPreserved rfl t2a _
      have m2b : ∀ a, t2b.getMem a = t2a.getMem a := by rewrite [← e2b]; exact SymState.memEq_of_nil rfl t2a _
      have p2b : t2b.pc = 0x2a2c#64 := by rewrite [← e2b]; rfl
      have x6_2b : t2b.getReg .x6 = 216#64 := by rewrite [← e2b]; rfl
      have x17_2b : t2b.getReg .x17 = W c + 18446744073709551605#64 := (r2b _ (by decide)).trans x17_2a
      have x16_2b : t2b.getReg .x16 = W ((row91 l).top c) := by
        rewrite [← e2b]
        change (if BitVec.slt 0#64 (t2a.getReg .x17) then 1#64 else 0#64) + 52#64 = _
        rw [x17_2a]; exact cnt0 h0
      have s4 := symRun_sound bKind (blk_at code 26 6 (by decide)) t2b p2b trivial
      generalize e4 : bKind.res.toState t2b = t2 at s4
      have r4 : RegsPreserved [.x6,.x13,.x17] t2b t2 := by
        rewrite [← e4]; exact SymState.regsPreserved rfl t2b _
      have r2 : RegsPreserved [.x6,.x7,.x13,.x16,.x17] t1 t2 :=
        (RegsPreserved.trans (c := [.x6,.x7,.x16,.x17]) r2a r2b (by decide) (by decide)).trans r4 (by decide) (by decide)
      have hs : headS l c - 2 = 10 + (4 + 4 + 6) := by unfold headS; rw [if_pos h0]
      have hk : headS l c + 1 = 10 + (4 + 4 + 9) := by unfold headS; rw [if_pos h0]
      refine ⟨t2,(s1.trans ((s2a.trans s2b).trans s4)).of_eq hs.symm hk.symm,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
      · rewrite [← e4]
        change (if BitVec.slt 0#64 (t2b.getReg .x17 * t2b.getReg .x6) = true then 0x2a48#64 else 0x2a44#64) = _
        rw [x17_2b,x6_2b,knd]; cases plainAt l c <;> rfl
      · exact (r2 _ (by decide)).trans a1
      · exact nrKeep n1 r2 (by decide)
      · exact (r2 _ (by decide)).trans q1
      · rewrite [← e4]
        change (t2b.getReg .x13 <<< 28) ||| t2b.getReg .x24 = _
        rw [(r2b _ (by decide)).trans x13_2a,(r2b _ (by decide)).trans x24_2a]; exact hdr_word hlo cl g
      · exact (r4 _ (by decide)).trans x16_2b
      · intro hp
        rewrite [← e4]
        change (t2b.getReg .x17 * t2b.getReg .x6 + t2b.getReg .x23) + 18446744073709551612#64 = _
        rw [x17_2b,x6_2b,(r2b _ (by decide)).trans x23_2a]; exact ptr_word (ptr hp)
      · exact r1.trans r2 (by decide) (by decide)
      · intro a
        rewrite [← e4]
        exact (SymState.memEq_of_nil rfl t2b _ a).trans ((m2b a).trans ((m2a a).trans (m1 a)))
  ·
    have od : l.val % 2 = 1 := by omega
    obtain ⟨sh,cl2,cs2,knd,ptr⟩ := hod od
    rw [if_neg (by simpa using ev)] at p1
    have s2 := symRun_sound bOdd (blk_at code 19 4 (by decide)) t1 p1 trivial
    generalize e2 : bOdd.res.toState t1 = t2 at s2
    have r2 : RegsPreserved [.x6,.x16,.x17] t1 t2 := by
      rewrite [← e2]; exact SymState.regsPreserved rfl t1 _
    have p2 : t2.pc = if 2 ≤ c then 0x2a24#64 else 0x2a20#64 := by
      rewrite [← e2]
      change (if ((if BitVec.ult (t1.getReg .x13) 2#64 then 1#64 else 0#64) == 0#64) = true
        then 0x2a24#64 else 0x2a20#64) = _
      rw [k1,sh]; by_cases h2 : 2 ≤ c <;> simp [h2]
    have m2 : ∀ a, t2.getMem a = t1.getMem a := by rewrite [← e2]; exact SymState.memEq_of_nil rfl t1 _
    have x17 : t2.getReg .x17 = W c + 18446744073709551604#64 := by
      rewrite [← e2]; change t1.getReg .x13 + 18446744073709551604#64 = _; rw [k1]
    have x16_2 : t2.getReg .x16 = 42#64 := by rewrite [← e2]; rfl
    have x6_2 : t2.getReg .x6 = if BitVec.ult (W c) 2#64 then 1#64 else 0#64 := by
      rewrite [← e2]; change (if BitVec.ult (t1.getReg .x13) 2#64 then 1#64 else 0#64) = _; rw [k1]
    have x7_2 : t2.getReg .x7 = anchor l tr &&& 264#64 := (r2 _ (by decide)).trans v1
    have mid : ∃ t3, Steps image t2 (if c < 2 then 3 else 2) (if c < 2 then 3 else 2) t3 ∧
        t3.pc = 0x2a2c#64 ∧ t3.getReg .x6 = 172#64 ∧ t3.getReg .x16 = W ((row91 l).top c) ∧
        RegsPreserved [.x6,.x16] t2 t3 ∧ ∀ a, t3.getMem a = t2.getMem a := by
      by_cases h2 : 2 ≤ c
      · rw [if_pos h2] at p2; rw [if_neg (show ¬ c < 2 by omega)]
        have s3 := symRun_sound bLong (blk_at code 24 2 (by decide)) t2 p2 trivial
        refine ⟨_,s3,rfl,rfl,?_,SymState.regsPreserved rfl t2 _,SymState.memEq_of_nil rfl t2 _⟩
        change t2.getReg .x16 - t2.getReg .x6 = _
        rw [x16_2,x6_2]; exact cl2 h2
      · rw [if_neg h2] at p2; rw [if_pos (show c < 2 by omega)]
        have s3 := symRun_sound bShort (blk_at code 23 3 (by decide)) t2 p2 trivial
        refine ⟨_,s3,rfl,rfl,?_,SymState.regsPreserved rfl t2 _,SymState.memEq_of_nil rfl t2 _⟩
        change t2.getReg .x16 - (if BitVec.ult (t2.getReg .x7) 100#64 then 1#64 else 0#64) = _
        rw [x16_2,x7_2]; exact cs2 (by omega)
    obtain ⟨t3,s3,p3,x6',x16',r3,m3⟩ := mid
    have s4 := symRun_sound bKind (blk_at code 26 6 (by decide)) t3 p3 trivial
    generalize e4 : bKind.res.toState t3 = t4 at s4
    have r4 : RegsPreserved [.x6,.x13,.x17] t3 t4 := by
      rewrite [← e4]; exact SymState.regsPreserved rfl t3 _
    have r23 : RegsPreserved [.x6,.x16,.x17] t1 t3 := r2.trans r3 (by decide) (by decide)
    have x17' : t3.getReg .x17 = W c + 18446744073709551604#64 := (r3 _ (by decide)).trans x17
    have hs : headS l c - 2 = 10 + (4 + (if c < 2 then 3 else 2) + 6) := by
      unfold headS; rw [if_neg (by omega), if_neg ev]; split_ifs <;> omega
    have hk : headS l c + 1 = 10 + (4 + (if c < 2 then 3 else 2) + 9) := by
      unfold headS; rw [if_neg (by omega), if_neg ev]; split_ifs <;> omega
    refine ⟨t4,(s1.trans ((s2.trans s3).trans s4)).of_eq hs.symm hk.symm,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    · rewrite [← e4]
      change (if BitVec.slt 0#64 (t3.getReg .x17 * t3.getReg .x6) = true then 0x2a48#64 else 0x2a44#64) = _
      rw [x17',x6',knd]; cases plainAt l c <;> rfl
    · exact (r4 _ (by decide)).trans ((r23 _ (by decide)).trans a1)
    · exact nrKeep n1 (RegsPreserved.trans (c := [.x6,.x13,.x16,.x17]) r23 r4 (by decide) (by decide)) (by decide)
    · exact (r4 _ (by decide)).trans ((r23 _ (by decide)).trans q1)
    · rewrite [← e4]
      change (t3.getReg .x13 <<< 28) ||| t3.getReg .x24 = _
      rw [(r23 _ (by decide)).trans k1,(r23 _ (by decide)).trans y1]; exact hdr_word hlo cl g
    · exact (r4 _ (by decide)).trans x16'
    · intro hp
      rewrite [← e4]
      change (t3.getReg .x17 * t3.getReg .x6 + t3.getReg .x23) + 18446744073709551612#64 = _
      rw [x17',x6',(r23 _ (by decide)).trans w1]; exact ptr_word (ptr hp)
    · exact r1.trans (RegsPreserved.trans (c := [.x6,.x13,.x16,.x17]) r23 r4 (by decide) (by decide)) (by decide) (by decide)
    · intro a
      rewrite [← e4]
      exact (SymState.memEq_of_nil rfl t3 _ a).trans ((m3 a).trans ((m2 a).trans (m1 a)))
theorem head_run {ex : Word} (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size) (md : GoodMode l tr)
    (links : Sites image) (code : CodeAt image 0x29c4 loopWords)
    (pc : s.pc = 0x29c8#64) (x13 : s.getReg .x13 = W c) (mode : s.getReg .x8 = anchor l tr)
    (g : GenAtBase tab l tree lf src dst x c v s) :
    ∃ t, Steps image s (headS l c + (if plainAt l c then 1 else 0)) (headS l c + 3 + (if plainAt l c then 1 else 0)) t ∧
      WalkAtW tab (walkPC l tr) ex l lf c 0 ((row91 l).top c) (x c) t ∧
      RegsPreserved walkRegs (s.setReg .x4 (retPC (plainAt l c))) t ∧ ∀ a, t.getMem a = s.getMem a := by
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  obtain ⟨u,su,hu,ru,mu⟩ := pre_run sp hlo hc md code pc x13 mode g
  obtain ⟨t,st,pt,t4,rt,p17,a17,mt⟩ := call_run md hc links code hu
  have reg : RegsPreserved (.x4 :: walkRegs) s t := ru.trans rt (by decide) (by decide)
  have h2 : 2 ≤ headS l c := by unfold headS; omega
  refine ⟨t,(su.trans st).of_eq (by unfold callStepsW; split_ifs <;> omega) (by unfold callStepsW; split_ifs <;> omega),
    ⟨?_,nrKeep hu.node rt (by decide),
    (reg _ (by decide)).trans g.x5,(reg _ (by decide)).trans g.x11,(reg _ (by decide)).trans g.x12,
    (rt _ (by decide)).trans hu.x13,(rt _ (by decide)).trans hu.x16,
    (reg _ (by decide)).trans g.x25,(reg _ (by decide)).trans g.x27,?_⟩,link_regs ru rt t4,
    fun a => (mt a).trans (mu a)⟩
  · rw [if_neg nz]; exact pt
  · split
    next h => exact ⟨(rt _ (by decide)).trans hu.x10,p17 h⟩
    next h => exact (a17 (by omega)).trans (hu.x17 (decide_eq_false h))
theorem hdr_c (K l lf c st : Nat) (hc : c < 32) :
    ((packHdr0 0 K l lf c st 0 >>> 28) &&& 31#64 : Word) = W c := by
  apply BitVec.eq_of_toNat_eq
  have e : (31#64 : Word).toNat = 2 ^ 5 - 1 := rfl
  have t : (packHdr0 0 K l lf c st 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 +
      (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 + (st % 128) * 2 ^ 33 := by
    unfold packHdr0; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [BitVec.toNat_and,e,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,t,
    Nat.shiftRight_eq_div_pow,W,bv_ofNat_toNat_of_lt (by omega)]; omega
theorem swap_add (A D K : Word) : (A + D) + K = D + (A + K) := by
  rw [BitVec.add_assoc,BitVec.add_comm D K,← BitVec.add_assoc,BitVec.add_comm]
theorem back36 (a : Nat) (h : a + 36 < 2^64) : W (a+36) + 18446744073709551580#64 = W a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,W,W,bv_ofNat_toNat_of_lt h,bv_ofNat_toNat_of_lt (n := a) (by omega)]
  change (a + 36 + 18446744073709551580) % 2^64 = a
  omega
theorem h0_run {z : Node} {i : Nat} (hi : i < 10) (code : CodeAt image 0x2a8c#64 (blk 50 5))
    (pc : u.pc = 0x2a8c#64) (x6 : u.getReg .x6 = W (pairA i)) (nd : NodeRegs u .x28 .x29 .x30 z) :
    ∃ t, Steps image u 5 5 t ∧ t.pc = 0x2ab8#64 ∧ RegsPreserved [.x30] u t ∧
      PairWrite u t i 0 z := by
  replace x6 : u.getReg .x6 = BitVec.ofNat 64 (pairA i) := x6
  have a40 : BitVec.ofNat 64 (pairA i) + 40#64 = BitVec.ofNat 64 (pairA i+40) := bv_ofNat_add _ _
  have a48 : BitVec.ofNat 64 (pairA i) + 48#64 = BitVec.ofNat 64 (pairA i+48) := bv_ofNat_add _ _
  have run := symRun_sound bH0 code u pc (by
    simp only [Result.obligs,bH0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x6,a40,a48,
      BitVec.add_zero]
    unfold pairA
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,rfl,SymState.regsPreserved rfl u _,?_,?_,?_⟩
  · intro a ha hb hd
    rw [Result.toState,SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [bH0.res,List.forall_mem_cons,Addr.eval,E.eval,x6,a40,a48,BitVec.add_zero,
      List.not_mem_nil,false_implies,implies_true,and_true]
    unfold pairA at *
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [lowAt,show pairA i+40+16*0+8=pairA i+48 by omega,show pairA i+40+16*0=pairA i+40 by omega]
    simp only [Result.toState,SymState.toState_getMem,bH0.res,memEval,Addr.eval,E.eval,x6,a40,a48,
      BitVec.add_zero,nodeLo0,nd.1,nd.2.1,if_true]
    unfold pairA
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl⟩
  · simp only [Result.toState,SymState.toState_getMem,bH0.res,memEval,Addr.eval,E.eval,x6,a40,a48,
      BitVec.add_zero,if_true,BinOp.eval,nd.2.2,↓reduceIte]
    rfl
theorem h1_run {z : Node} {i : Nat} (hi : i < 10) (code : CodeAt image 0x2aa0#64 (blk 55 8))
    (pc : u.pc = 0x2aa0#64) (x6 : u.getReg .x6 = W (pairA i+36)) (nd : NodeRegs u .x28 .x29 .x30 z) :
    ∃ t, Steps image u 8 8 t ∧ t.pc = 0x29c8#64 ∧ RegsPreserved [.x7,.x13,.x30] u t ∧
      t.getReg .x13 = u.getReg .x13 + 1#64 ∧ PairWrite u t i 1 z := by
  replace x6 : u.getReg .x6 = BitVec.ofNat 64 (pairA i+36) := x6
  have a20 : BitVec.ofNat 64 (pairA i+36) + 20#64 = BitVec.ofNat 64 (pairA i+56) := by
    rw [show (20#64 : Word) = BitVec.ofNat 64 20 from rfl,bv_ofNat_add]
  have a28 : BitVec.ofNat 64 (pairA i+36) + 28#64 = BitVec.ofNat 64 (pairA i+64) := by
    rw [show (28#64 : Word) = BitVec.ofNat 64 28 from rfl,bv_ofNat_add]
  have am : BitVec.ofNat 64 (pairA i+36) + 18446744073709551580#64 = BitVec.ofNat 64 (pairA i) :=
    back36 _ (by unfold pairA; omega)
  have run := symRun_sound bH1 code u pc (by
    simp only [Result.obligs,bH1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x6,a20,a28,am]
    unfold pairA
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,rfl,SymState.regsPreserved rfl u _,rfl,?_,?_,?_⟩
  · intro a ha hb hd
    rw [Result.toState,SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [bH1.res,List.forall_mem_cons,Addr.eval,E.eval,x6,a20,a28,am,
      List.not_mem_nil,false_implies,implies_true,and_true]
    unfold pairA at *
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [lowAt,show pairA i+40+16*1+8=pairA i+64 by omega,show pairA i+40+16*1=pairA i+56 by omega]
    simp only [Result.toState,SymState.toState_getMem,bH1.res,memEval,Addr.eval,E.eval,x6,a20,a28,am,
      nodeLo0,nd.1,nd.2.1,if_true]
    unfold pairA
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl⟩
  · simp only [Result.toState,SymState.toState_getMem,bH1.res,memEval,Addr.eval,E.eval,x6,a20,a28,am,
      if_true,BinOp.eval,nd.2.2,Nat.one_ne_zero,↓reduceIte,Addr.toE_eval]
    rfl
theorem root_run (sp : Space src dst) {z : Node} {k : Nat} (hk : k < 3)
    (code : CodeAt image 0x2ac0#64 (blk 63 10)) (pc : u.pc = 0x2ac0#64)
    (x9 : u.getReg .x9 = W dst) {q : Word}
    (a0 : (q <<< 3) + (q <<< 4) + 18446744073709551184#64 = W (24*k))
    (a8 : (q <<< 3) + (q <<< 4) + 18446744073709551192#64 = W (24*k+8))
    (a16 : (q <<< 3) + (q <<< 4) + 18446744073709551200#64 = W (24*k+16))
    (x16 : u.getReg .x16 = q) (nd : NodeRegs u .x28 .x29 .x30 z) :
    ∃ t, Steps image u 10 10 t ∧ t.pc = (if (q != 20#64) = true then 0x29c8#64 else 0x2ae8#64) ∧
      RegsPreserved [.x6,.x7,.x13] u t ∧ t.getReg .x13 = u.getReg .x13 + 1#64 ∧
      RootWrite dst u t k z := by
  have := sp.dst8
  have := sp.dstHi
  have b0 : (q <<< 3) + (q <<< 4) + W dst + 18446744073709551184#64 = W (dst+24*k) := by
    rw [swap_add,a0,W,W,W,bv_ofNat_add]
  have b8 : (q <<< 3) + (q <<< 4) + W dst + 18446744073709551192#64 = W (dst+24*k+8) := by
    rw [swap_add,a8,W,W,W,bv_ofNat_add,Nat.add_assoc]
  have b16 : (q <<< 3) + (q <<< 4) + W dst + 18446744073709551200#64 = W (dst+24*k+16) := by
    rw [swap_add,a16,W,W,W,bv_ofNat_add,Nat.add_assoc]
  have run := symRun_sound bRoot code u pc (by
    simp only [Result.obligs,bRoot.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,x9,x16]
    change accessValid ((q <<< 3) + (q <<< 4) + W dst + 18446744073709551200#64) 8 = true ∧
      accessValid ((q <<< 3) + (q <<< 4) + W dst + 18446744073709551192#64) 8 = true ∧
      accessValid ((q <<< 3) + (q <<< 4) + W dst + 18446744073709551184#64) 8 = true
    rw [b0,b8,b16]; unfold W
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,?_,SymState.regsPreserved rfl u _,rfl,?_,?_⟩
  · rw [res_pc,show bRoot.res.pc = E.ite .ne (.reg .x16) (.c 20#64) (.c 10696#64) (.c 10984#64) from rfl]
    simp only [E.eval,CmpOp.eval,x16]
  · intro a ha
    rw [Result.toState,SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [bRoot.res,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      Addr.eval,E.eval,BinOp.eval,x9,x16]
    change a ≠ (q <<< 3) + (q <<< 4) + W dst + 18446744073709551200#64 ∧
      a ≠ (q <<< 3) + (q <<< 4) + W dst + 18446744073709551192#64 ∧
      a ≠ (q <<< 3) + (q <<< 4) + W dst + 18446744073709551184#64
    rw [b0,b8,b16]; unfold W
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · have e0 : ∀ y : Word, (BitVec.ofNat 64 (dst+24*k) = y) = (y = BitVec.ofNat 64 (dst+24*k)) :=
      fun _ => propext eq_comm
    rw [NodeAt,show BitVec.ofNat 64 (dst+24*k) + 8#64 = BitVec.ofNat 64 (dst+24*k+8) from bv_ofNat_add _ _,
      show BitVec.ofNat 64 (dst+24*k) + 16#64 = BitVec.ofNat 64 (dst+24*k+16) from bv_ofNat_add _ _]
    simp only [Result.toState,SymState.toState_getMem,bRoot.res,memEval,Addr.eval,E.eval,BinOp.eval,x9,x16,
      show (3#64 : Word).toNat % 64 = 3 from rfl,show (4#64 : Word).toNat % 64 = 4 from rfl]
    rw [b0,b8,b16,← nd.1,← nd.2.1,← nd.2.2]; unfold W
    have n1 : BitVec.ofNat 64 (dst+24*k) ≠ BitVec.ofNat 64 (dst+24*k+16) := ofNat_ne (by omega) (by omega) (by omega)
    have n2 : BitVec.ofNat 64 (dst+24*k) ≠ BitVec.ofNat 64 (dst+24*k+8) := ofNat_ne (by omega) (by omega) (by omega)
    have n3 : BitVec.ofNat 64 (dst+24*k+8) ≠ BitVec.ofNat 64 (dst+24*k+16) := ofNat_ne (by omega) (by omega) (by omega)
    simp only [n1,n2,n3,if_false,if_true,and_self]
theorem PairWrite.pre {u' : MachineState} {z : Node} {i h : Nat} (p : PairWrite u' t i h z)
    (m : ∀ a, u'.getMem a = u.getMem a) : PairWrite u t i h z :=
  ⟨fun a h1 h2 h3 => (p.mem a h1 h2 h3).trans (m a),p.low,by rw [p.bits,m]⟩
theorem RootWrite.pre {u' : MachineState} {z : Node} {k : Nat} (p : RootWrite dst u' t k z)
    (m : ∀ a, u'.getMem a = u.getMem a) : RootWrite dst u t k z :=
  ⟨fun a h => (p.mem a h).trans (m a),p.node⟩
theorem PairWrite.post {t' : MachineState} {z : Node} {i h : Nat} (p : PairWrite u t i h z)
    (m : ∀ a, t'.getMem a = t.getMem a) : PairWrite u t' i h z :=
  ⟨fun a h1 h2 h3 => (m a).trans (p.mem a h1 h2 h3),by unfold lowAt; rw [m,m]; exact p.low,
    by rw [m]; exact p.bits⟩
theorem one_step (c : Nat) : W c + 1#64 = W (c+1) := bv_ofNat_add _ _
theorem tail_run (sp : Space src dst) (hc : c < (row91 l).size) (md : GoodMode l tr)
    (code : CodeAt image 0x29c4 loopWords) {z : Node} {st : Nat}
    (pc : u.pc = 0x2a4c#64) (x13 : u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0)
    (mode : u.getReg .x8 = anchor l tr) (x9 : u.getReg .x9 = W dst) (x22 : u.getReg .x22 = 0x3600#64)
    (nd : NodeRegs u .x28 .x29 .x30 z) :
    ∃ t, Steps image u (tailS l c) (tailS l c + (if c < (row91 l).plain+6 then 3 else 0)) t ∧
      t.pc = (if c+1 < (row91 l).size then 0x29c8#64 else 0x2ae8#64) ∧
      (c+1 < (row91 l).size → t.getReg .x13 = W (c+1)) ∧
      RegsPreserved walkRegs u t ∧ Saved dst (row91 l) c u t z := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have sz : (row91 l).size = (row91 l).plain+9 := rfl
  obtain ⟨hp7,hbr,hpair,hroot⟩ := tail_ok l c tr md hc
  have s1 := symRun_sound bRec (blk_at code 34 7 (by decide)) u pc trivial
  generalize e1 : bRec.res.toState u = u1 at s1
  have r1 : RegsPreserved [.x6,.x7,.x13,.x16] u u1 := by
    rewrite [← e1]; exact SymState.regsPreserved rfl u _
  have m1 : ∀ a, u1.getMem a = u.getMem a := by rewrite [← e1]; exact SymState.memEq_of_nil rfl u _
  have hc' : (packHdr0 0 KIND_F_HT l lf c st 0 >>> 28) &&& 31#64 = W c := hdr_c _ _ _ _ _ (by omega)
  have k1 : u1.getReg .x13 = W c := by
    rewrite [← e1]; change (u.getReg .x13 >>> 28) &&& 31#64 = _; rw [x13]; exact hc'
  have p7 : u1.getReg .x7 = W (l.val % 2) := by
    rewrite [← e1]; change (u.getReg .x8 &&& 8#64) >>> 3 = _; rw [mode]; exact hp7
  have q16 : u1.getReg .x16 = W c - W (l.val % 2) := by
    rewrite [← e1]
    change ((u.getReg .x13 >>> 28) &&& 31#64) - ((u.getReg .x8 &&& 8#64) >>> 3) = _
    rw [x13,mode,hc',hp7]
  have p1 : u1.pc = if c < (row91 l).plain+6 then 0x2a68#64 else 0x2ac0#64 := by
    rewrite [← e1]
    rw [res_pc,show bRec.res.pc = E.ite .ge (.bin .sub (.bin .and (.bin .srl (.reg .x13) (.c 28#64))
      (.c 31#64)) (.bin .srl (.bin .and (.reg .x8) (.c 8#64)) (.c 3#64))) (.c 18#64) (.c 10944#64)
      (.c 10856#64) from rfl]
    simp only [E.eval,CmpOp.eval,BinOp.eval,x13,mode,show (28#64 : Word).toNat % 64 = 28 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [hc',hp7,hbr]
    by_cases h : (row91 l).plain+6 ≤ c
    · simp [h,show ¬ c < (row91 l).plain+6 by omega]
    · simp [h,show c < (row91 l).plain+6 by omega]
  have n1 : NodeRegs u1 .x28 .x29 .x30 z := nrKeep nd r1 (by decide)
  by_cases hcp : c < (row91 l).plain+6
  · rw [if_pos hcp] at p1
    obtain ⟨hx6,hx16⟩ := hpair hcp
    have s2 := symRun_sound bSlot (blk_at code 41 9 (by decide)) u1 p1 trivial
    generalize e2 : bSlot.res.toState u1 = u2 at s2
    have r2 : RegsPreserved [.x6,.x16] u1 u2 := by
      rewrite [← e2]; exact SymState.regsPreserved rfl u1 _
    have m2 : ∀ a, u2.getMem a = u1.getMem a := by rewrite [← e2]; exact SymState.memEq_of_nil rfl u1 _
    have hi : pairIndex (row91 l) c < 10 := by
      have := (row91 l).shape.1; unfold pairIndex; split <;> omega
    have hh : memberIndex (row91 l) c ≤ 1 := by unfold memberIndex; split <;> omega
    have w22 : u1.getReg .x22 = 0x3600#64 := (r1 _ (by decide)).trans x22
    have x6v : u2.getReg .x6 = W (pairA (pairIndex (row91 l) c) + 36*memberIndex (row91 l) c) := by
      rewrite [← e2]
      change (u1.getReg .x13 + (((if BitVec.ult (u1.getReg .x13) 13#64 then 1#64 else 0#64) ^^^ 1#64) &&&
        u1.getReg .x7)) * 36#64 + u1.getReg .x22 = _
      rw [k1,p7,hx6,w22,W,W,show (0x3600#64 : Word) = BitVec.ofNat 64 0x3600 from rfl,bv_ofNat_add]
      unfold pairA; congr 1; omega
    have p2 : u2.pc = if memberIndex (row91 l) c = 0 then 0x2a8c#64 else 0x2aa0#64 := by
      rewrite [← e2]
      rw [res_pc,show bSlot.res.pc = E.ite .ne (.bin .and (.bin .add (.reg .x13) (.bin .and (.bin .xor
        (.bin .sltu (.reg .x13) (.c 13#64)) (.c 1#64)) (.reg .x7))) (.c 1#64)) (.c 0#64) (.c 10912#64)
        (.c 10892#64) from rfl]
      simp only [E.eval,CmpOp.eval,BinOp.eval,k1,p7]
      have hx16' : (W c + (((if (W c).ult 13#64 = true then 1 else 0) ^^^ 1#64) &&& W (l.val % 2))) &&& 1#64 =
        W (memberIndex (row91 l) c) := hx16
      rw [hx16']
      interval_cases (memberIndex (row91 l) c) <;> rfl
    have n2 : NodeRegs u2 .x28 .x29 .x30 z := nrKeep n1 r2 (by decide)
    have more : c+1 < (row91 l).size := by omega
    have k2 : u2.getReg .x13 = W c := (r2 _ (by decide)).trans k1
    by_cases h0 : memberIndex (row91 l) c = 0
    · rw [if_pos h0] at p2
      rw [h0,Nat.mul_zero,Nat.add_zero] at x6v
      obtain ⟨u3,s3,p3,r3,pw⟩ := h0_run hi (blk_at code 50 5 (by decide)) p2 x6v n2
      have s4 := symRun_sound bNext (blk_at code 61 2 (by decide)) u3 p3 trivial
      have ts : tailS l c = 7 + (9 + (5 + 2)) := by unfold tailS; rw [if_pos hcp,if_pos h0]
      refine ⟨_,(s1.trans (s2.trans (s3.trans s4))).of_eq ts.symm (by rw [ts,if_pos hcp]; rfl),
        by rw [if_pos more]; rfl,fun _ => ?_,?_,?_⟩
      · change u3.getReg .x13 + 1#64 = _
        rw [r3 _ (by decide),k2,one_step]
      · exact r1.trans (RegsPreserved.trans (c := [.x6,.x16,.x30,.x13]) r2
          (RegsPreserved.trans (c := [.x30,.x13]) r3 (SymState.regsPreserved (clob := [.x13]) rfl u3 _)
            (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
      · rw [Saved,if_pos hcp,h0]
        exact PairWrite.post (PairWrite.pre pw (fun a => (m2 a).trans (m1 a)))
          (SymState.memEq_of_nil rfl u3 _)
    · have h1 : memberIndex (row91 l) c = 1 := by omega
      rw [if_neg h0] at p2
      rw [h1,Nat.mul_one] at x6v
      obtain ⟨u3,s3,p3,r3,k3,pw⟩ := h1_run hi (blk_at code 55 8 (by decide)) p2 x6v n2
      have ts : tailS l c = 7 + (9 + 8) := by unfold tailS; rw [if_pos hcp,if_neg h0]
      refine ⟨_,(s1.trans (s2.trans s3)).of_eq ts.symm (by rw [ts,if_pos hcp]; rfl),
        by rw [if_pos more]; exact p3,fun _ => by rw [k3,k2,one_step],?_,?_⟩
      · exact r1.trans (RegsPreserved.trans (c := [.x6,.x16,.x7,.x13,.x30]) r2 r3 (by decide) (by decide))
          (by decide) (by decide)
      · rw [Saved,if_pos hcp,h1]
        exact PairWrite.pre pw (fun a => (m2 a).trans (m1 a))
  · rw [if_neg hcp] at p1
    obtain ⟨a0,a8,a16,last⟩ := hroot (by omega)
    have hk : c-((row91 l).plain+6) < 3 := by omega
    obtain ⟨u2,s2,p2,r2,k2,rw2⟩ := root_run sp hk (blk_at code 63 10 (by decide)) p1
      ((r1 _ (by decide)).trans x9) a0 a8 a16 q16 n1
    have ts : tailS l c = 7 + 10 := by unfold tailS; rw [if_neg hcp]
    refine ⟨u2,(s1.trans s2).of_eq ts.symm (by rw [ts,if_neg hcp]; rfl),?_,fun _ => by rw [k2,k1,one_step],
      r1.trans r2 (by decide) (by decide),?_⟩
    · rw [p2,last]; by_cases h : c+1 < (row91 l).size <;> simp [h]
    · rw [Saved,if_neg hcp]
      exact RootWrite.pre rw2 m1
/-! Yukon P4b / S-FOLD-BANK: the shared traced/top walk calling `wStepCode` at 0x26b0. -/
def costW (l : Fin 4) (c i n : Nat) : ExecCost := (cost l c i n).add ⟨3*n+(n+1),3*n+(n+1),0,0⟩
theorem advance_walkW {b ex : Word} {z : Node} {st n : Nat} (q : Put l i z s t)
    (pc : t.pc = headPC base l) (h : WalkAtW (tabBase l) b ex l lf c st n z s) :
    WalkAtW (tabBase l) (headPC base l) (headPC base l) l lf c st n z t := by
  have r := q.regs
  refine ⟨by rw [pc]; split_ifs <;> rfl,nrKeep h.regs r (by decide),(r _ (by decide)).trans h.x5,
    (r _ (by decide)).trans h.x11,(r _ (by decide)).trans h.x12,
    (r _ (by decide)).trans h.x13,(r _ (by decide)).trans h.x16,
    (r _ (by decide)).trans h.x25,(r _ (by decide)).trans h.x27,?_⟩
  rw [r .x10 (by decide),r .x17 (by decide)]
  exact h.src
theorem walk13W {st : Nat} {z : Node} (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (step : CodeAt image 0x26b0 wStepCode) (link : CodeAt image (target l) (traceLoop l))
    (height : st + n = (row91 l).top c) (hi : i+n < limit l)
    (g : GenAt l tree lf src dst x c v s) (cur : Cursor l i s)
    (h : WalkAtW (tabBase l) (target l) (target l) l lf c st n z s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c n st z) (costW l c i n).steps
      fun t a k => t.pc = 0x2714#64 ∧ t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+n) 0 ∧
        NodeRegs t .x28 .x29 .x30 (a ((row91 l).top c)) ∧ GenAt l tree lf src dst x c v t ∧
        Trace.Move l dst i (i+n+1) s t ∧ (∀ j ≤ n, Point l (i+n+1) (i+j) t (a (st+j))) ∧
        k = costW l c i n := by
  have wstep := wStepAt step
  have putAt : CodeAt image (target l) (putCode l) := by
    unfold target traceLoop loop3 loop0 at link
    unfold target putCode
    cases ht : isTop l <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at link ⊢
    · exact (split_code link).1
    · exact (split_code link).1
  have beqStep : ∀ (t : MachineState) (m : Nat), t.pc = headPC (target l) l →
      t.getReg .x16 = BitVec.ofNat 64 m → m ≤ (row91 l).top c →
      ∃ t1, Steps image t 1 1 t1 ∧
        t1.pc = (if m = 0 then 0x2714#64 else headPC (target l) l + 4#64) ∧
        RegsPreserved [] t t1 ∧ ∀ a, t1.getMem a = t.getMem a := by
    intro t m tpc t16 hm
    have hm64 : m < 2^64 := by
      have := (row91 l).shape.2.2.1; unfold S54F.Row.top S54F.Row.width at hm; omega
    unfold target traceLoop loop3 loop0 at link
    unfold target headPC putCode at tpc ⊢
    cases ht : isTop l
    · rw [ht] at link tpc; simp only [Bool.false_eq_true,if_false] at link tpc ⊢
      have cTail : CodeAt image 0x2728#64 loop0Tail := (split_code link).2
      have cBeq : CodeAt image 0x2728#64 (loop0Tail.take 1) := CodeAt.sub cTail 0 1 (by decide)
      have st1 := symRun_sound l0BeqS cBeq t tpc trivial
      refine ⟨_, st1, ?_, SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
      simp only [Result.toState_pc, l0BeqS.res, E.eval, CmpOp.eval, RegFile.get, t16, beq_iff_eq]
      by_cases h0 : m = 0
      · subst h0; decide
      · rw [if_neg (ofNat_ne hm64 (by decide) h0), if_neg h0]; decide
    · rw [ht] at link tpc; simp only [if_true] at link tpc ⊢
      have cTail : CodeAt image 0x2760#64 loop3Tail := (split_code link).2
      have cBeq : CodeAt image 0x2760#64 (loop3Tail.take 1) := CodeAt.sub cTail 0 1 (by decide)
      have st1 := symRun_sound l3BeqS cBeq t tpc trivial
      refine ⟨_, st1, ?_, SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
      simp only [Result.toState_pc, l3BeqS.res, E.eval, CmpOp.eval, RegFile.get, t16, beq_iff_eq]
      by_cases h0 : m = 0
      · subst h0; decide
      · rw [if_neg (ofNat_ne hm64 (by decide) h0), if_neg h0]; decide
  have callStep : ∀ (t : MachineState), t.pc = headPC (target l) l + 4#64 →
      ∃ t1, Steps image t 1 1 t1 ∧ t1.pc = 0x26b0#64 ∧
        t1.getReg .x7 &&& ~~~1#64 = headPC (target l) l + 8#64 ∧
        RegsPreserved [.x7] t t1 ∧ ∀ a, t1.getMem a = t.getMem a := by
    intro t tpc
    unfold target traceLoop loop3 loop0 at link
    unfold target headPC putCode at tpc ⊢
    cases ht : isTop l
    · rw [ht] at link tpc; simp only [Bool.false_eq_true,if_false] at link tpc ⊢
      have cTail : CodeAt image 0x2728#64 loop0Tail := (split_code link).2
      have cCall : CodeAt image 0x272c#64 ((loop0Tail.drop 1).take 1) := CodeAt.sub cTail 1 1 (by decide)
      have st1 := symRun_sound l0CallS cCall t tpc trivial
      exact ⟨_, st1, rfl, by simp only [Result.toState_getReg,l0CallS.res,RegFile.get,E.eval]; decide,
        SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
    · rw [ht] at link tpc; simp only [if_true] at link tpc ⊢
      have cTail : CodeAt image 0x2760#64 loop3Tail := (split_code link).2
      have cCall : CodeAt image 0x2764#64 ((loop3Tail.drop 1).take 1) := CodeAt.sub cTail 1 1 (by decide)
      have st1 := symRun_sound l3CallS cCall t tpc trivial
      exact ⟨_, st1, rfl, by simp only [Result.toState_getReg,l3CallS.res,RegFile.get,E.eval]; decide,
        SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
  let jmpSt : MachineState → MachineState := fun t =>
    if isTop l then l3JmpS.res.toState t else l0JmpS.res.toState t
  have jmpStep : ∀ (t : MachineState), t.pc = headPC (target l) l + 8#64 →
      Steps image t 1 1 (jmpSt t) ∧ (jmpSt t).pc = target l ∧
        RegsPreserved [] t (jmpSt t) ∧ ∀ a, (jmpSt t).getMem a = t.getMem a := by
    intro t tpc
    unfold target traceLoop loop3 loop0 at link
    unfold target headPC putCode at tpc
    unfold target
    dsimp only [jmpSt]
    cases ht : isTop l
    · rw [ht] at link tpc; simp only [Bool.false_eq_true,if_false] at link tpc ⊢
      have cTail : CodeAt image 0x2728#64 loop0Tail := (split_code link).2
      have cJmp : CodeAt image 0x2730#64 ((loop0Tail.drop 2).take 1) := CodeAt.sub cTail 2 1 (by decide)
      have st1 := symRun_sound l0JmpS cJmp t tpc trivial
      exact ⟨st1, rfl, SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
    · rw [ht] at link tpc; simp only [if_true] at link tpc ⊢
      have cTail : CodeAt image 0x2760#64 loop3Tail := (split_code link).2
      have cJmp : CodeAt image 0x2768#64 ((loop3Tail.drop 2).take 1) := CodeAt.sub cTail 2 1 (by decide)
      have st1 := symRun_sound l3JmpS cJmp t tpc trivial
      exact ⟨st1, rfl, SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
  induction n generalizing st s z i with
  | zero =>
    have hp : s.pc = target l := by simpa using h.pc
    obtain ⟨t,k,run,pt,hk,q⟩ := put_run (i := i) hi putAt hp h.regs cur
    have pt' : t.pc = headPC (target l) l := pt
    obtain ⟨t1,st1,pt1,r1,m1⟩ := beqStep t 0 pt' ((q.regs .x16 (by decide)).trans h.x16) (by omega)
    rw [if_pos rfl] at pt1
    have gt := q.retain sp hc.le g
    have f1 : WalkFrame l c t t1 := ⟨r1.mono (by decide), fun _ _ => m1 _⟩
    have gt1 : GenAt l tree lf src dst x c v t1 :=
      retain sp hc.le gt (r1.mono (by decide)) (fun _ _ => m1 _) (BuffersBase.keep (tabBounds l) gt.bufs f1) f1.padding
    have m_t1 : Trace.Move l dst (i+1) (i+1) t t1 :=
      move_same sp q.cursor (by omega) (r1.mono (by decide)) (fun _ _ => m1 _)
    rw [S54F.Row.walkM]
    refine (SimRun.of_steps_val (fun _ : Nat => z) (run.trans st1)).conseq (by simp [costW,cost,ExecCost.add]; omega) ?_
    rintro u a k' ⟨rfl,rfl,rfl⟩ _
    refine ⟨pt1,(r1 .x13 (by decide)).trans ((q.regs .x13 (by decide)).trans h.x13),
      nrKeep (nrKeep h.regs q.regs (by decide)) r1 (by decide),gt1,q.move.trans m_t1,?_,?_⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact m_t1.keep i (by omega) z q.point
    · simp [costW,cost,ExecCost.add]; omega
  | succ n ih =>
    have hp : s.pc = target l := by simpa using h.pc
    obtain ⟨t,k,run,pt,hk,q⟩ := put_run (by omega : i < limit l) putAt hp h.regs cur
    have pt' : t.pc = headPC (target l) l := pt
    obtain ⟨t1,st1,pt1,r1,m1⟩ := beqStep t (n+1) pt' ((q.regs .x16 (by decide)).trans h.x16) (by omega)
    rw [if_neg (by omega)] at pt1
    obtain ⟨t2,st2,pt2,r2_7,r2,m2⟩ := callStep t1 pt1
    have r12 : RegsPreserved [.x7] t t2 := r1.trans r2 (by decide) (by decide)
    have m12 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
    have gt := q.retain sp hc.le g
    have f12 : WalkFrame l c t t2 := ⟨r12.mono (by decide), fun _ _ => m12 _⟩
    have gt2 : GenAt l tree lf src dst x c v t2 :=
      retain sp hc.le gt (r12.mono (by decide)) (fun _ _ => m12 _) (BuffersBase.keep (tabBounds l) gt.bufs f12) f12.padding
    have h2 : WalkAtW (tabBase l) 0x26b0#64 0x26b0#64 l lf c st (n+1) z t2 := by
      have ht := advance_walkW q pt' h
      exact ⟨by simp [pt2], nrKeep ht.regs r12 (by decide),
        (r12 _ (by decide)).trans ht.x5, (r12 _ (by decide)).trans ht.x11,
        (r12 _ (by decide)).trans ht.x12, (r12 _ (by decide)).trans ht.x13,
        (r12 _ (by decide)).trans ht.x16, (r12 _ (by decide)).trans ht.x25,
        (r12 _ (by decide)).trans ht.x27,
        by rw [r12 .x10 (by decide), r12 .x17 (by decide)]; exact ht.src⟩
    have one := body_stepW l (tabBounds l) wstep hlo hc height gt2.bufs r2_7 h2
    have mid {u : MachineState} (f : WalkFrame l c t u) :
        GenAt l tree lf src dst x c v u ∧ Trace.Move l dst (i+1) (i+1) t u :=
      ⟨retain sp hc.le gt (f.1.mono (by decide))
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr))) (BuffersBase.keep (tabBounds l) gt.bufs f) f.padding,
       move_same sp q.cursor (by omega) f.1
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr)))⟩
    have endEq : i+1+n+1 = i+(n+1)+1 := by omega
    have mono := put_mono l (show i+1 ≤ i+1+n+1 by omega)
    rw [S54F.Row.walkM]
    refine ((SimRun.steps_then ((run.trans st1).trans st2) one).bind
      (m₂ := 1 + (costW l c (i+1) n).steps)
      (P₂ := fun u _ _ y b k' => ∃ c1, (∃ a : Nat → Node, (y.pc = 0x2714#64 ∧
          y.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+1+n) 0 ∧
          NodeRegs y .x28 .x29 .x30 (a ((row91 l).top c)) ∧ GenAt l tree lf src dst x c v y ∧
          Trace.Move l dst (i+1) (i+1+n+1) (jmpSt u) y ∧
          (∀ j ≤ n, Point l (i+1+n+1) (i+1+j) y (a (st+1+j))) ∧ c1 = costW l c (i+1) n) ∧
          b = fun j => if j = st then z else a j) ∧
        c1.steps ≤ (costW l c (i+1) n).steps ∧ k' = (⟨1,1,0,0⟩ : ExecCost).add c1)
      (fun u ans _ hu _ => by
        obtain ⟨_, ⟨hu1, f1, _⟩, _, _⟩ := hu
        obtain ⟨st3, pu2, r3, m3⟩ := jmpStep u (by rw [hu1.pc]; split_ifs <;> rfl)
        have f3 : WalkFrame l c u (jmpSt u) := ⟨r3.mono (by decide), fun _ _ => m3 _⟩
        have ft : WalkFrame l c t (jmpSt u) := (f12.trans f1).trans f3
        have hu2 : WalkAtW (tabBase l) (target l) (target l) l lf c (st+1) n (chainNodeOf ans) (jmpSt u) :=
          ⟨by rw [pu2]; split_ifs <;> rfl, nrKeep hu1.regs r3 (by decide),
           (r3 _ (by decide)).trans hu1.x5, (r3 _ (by decide)).trans hu1.x11,
           (r3 _ (by decide)).trans hu1.x12, (r3 _ (by decide)).trans hu1.x13,
           (r3 _ (by decide)).trans hu1.x16, (r3 _ (by decide)).trans hu1.x25,
           (r3 _ (by decide)).trans hu1.x27,
           by rw [r3 .x10 (by decide), r3 .x17 (by decide)]; exact hu1.src⟩
        exact SimRun.steps_then st3 (simMapBind (ih (st := st+1) (i := i+1) (by omega) (by omega)
          (mid ft).1 (mid ft).2.cursor hu2) (fun a j => if j = st then z else a j)))).conseq
        (by simp only [costW,cost,wStepsPer,ExecCost.add,Nat.mul_succ,endEq] at mono ⊢; omega) ?_
    rintro y _ k' ⟨u,ans,_,_,⟨_,⟨hw,f,rfl⟩,_,rfl⟩,_,⟨_,⟨a,⟨py,y13,ny,gy,m,pts,rfl⟩,rfl⟩,_,rfl⟩,_,rfl⟩ _
    obtain ⟨_, _, r3, m3⟩ := jmpStep u (by rw [hw.pc]; split_ifs <;> rfl)
    have f3 : WalkFrame l c u (jmpSt u) := ⟨r3.mono (by decide), fun _ _ => m3 _⟩
    have mu := (mid ((f12.trans f).trans f3)).2
    rw [← endEq]
    refine ⟨py,by rw [show st+(n+1) = st+1+n by omega]; exact y13,
      by simpa only [if_neg (show (row91 l).top c ≠ st by omega)] using ny,gy,(q.move.trans mu).trans m,?_,?_⟩
    · rintro (_|j) hj
      · simp only [Nat.add_zero,if_true]
        exact (mu.trans m).keep i (by omega) z q.point
      · dsimp only
        rw [if_neg (by omega),show i+j.succ = i+1+j by omega,show st+j.succ = st+1+j by omega]
        exact pts j (by omega)
    · simp only [costW,cost,wStepsPer,wCyclesPer,ExecCost.add,Nat.mul_succ,endEq,ExecCost.mk.injEq] at mono ⊢
      omega
theorem gen_congr {s t : MachineState} (g : GenAtBase tab l tree lf src dst x c v s)
    (hr : RegsPreserved walkRegs s t) (m : ∀ a, t.getMem a = s.getMem a) :
    GenAtBase tab l tree lf src dst x c v t := by
  have node (a : Word) (y : Node) (h : NodeAt s a y) : NodeAt t a y := by
    unfold NodeAt at *
    rw [m,m,m]; exact h
  have bu : BuffersBase tab l tree c v t := by
    have h := g.bufs
    refine ⟨fun i hi => (m _).trans (h.ro i hi),(m _).trans h.treeWord,
      fun hc i hi => (m _).trans (h.zeros hc i hi),?_⟩
    intro i hi
    have p := h.pairs i hi
    refine ⟨(m _).trans p.treeWord,?_,?_,fun a => (m _).trans (p.bits a)⟩
    · intro a
      exact ⟨(m _).trans (p.fst a).1,(m _).trans (p.fst a).2⟩
    · intro a
      exact ⟨(m _).trans (p.snd a).1,(m _).trans (p.snd a).2⟩
  exact ⟨fun i hi => node _ _ (g.inputs i hi),bu,
    fun i hi => (m _).trans (g.zeros i hi),fun i hi => node _ _ (g.outs i hi),
    (hr _ (by decide)).trans g.x5,(hr _ (by decide)).trans g.x9,(hr _ (by decide)).trans g.x11,
    (hr _ (by decide)).trans g.x12,(hr _ (by decide)).trans g.x21,(hr _ (by decide)).trans g.x22,
    (hr _ (by decide)).trans g.x23,(hr _ (by decide)).trans g.x24,(hr _ (by decide)).trans g.x25,
    (hr _ (by decide)).trans g.x26,(hr _ (by decide)).trans g.x27⟩
theorem weaken' (h : Trace.Move l dst i j s t) : Move l dst i j s t :=
  ⟨h.regs.mono (by decide),h.mem,h.cursor,h.keep,h.le⟩
theorem chain_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (bankAt : Sites image) (code : CodeAt image 0x29c4 loopWords)
    (mode : s.getReg .x8 = saved l) (pc : s.pc = 0x29c8#64) (x13 : s.getReg .x13 = W c)
    (hi : i+(row91 l).top c < limit l)
    (g : GenAt l tree lf src dst x c v s) (cur : Cursor l i s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (fee l i c).steps fun t w k =>
      t.pc = (if c+1 < (row91 l).size then 0x29c8#64 else 0x2ae8#64) ∧
      (c+1 < (row91 l).size → t.getReg .x13 = W (c+1)) ∧
      GenAt l tree lf src dst x (c+1) (Function.update v c w) t ∧
      Move l dst i (i+(row91 l).top c+1) s t ∧
      (∀ j < PairedVerify.NewRow.width l c, Point l (i+(row91 l).top c+1) (i+j) t (w j)) ∧ k = fee l i c := by
  have back : CodeAt image 0x2714#64 ret := CodeAt.sub bankAt.ordBody 2 1 (by decide)
  obtain ⟨u,run,wu,ru,mu⟩ := head_run (tr := true) (ex := target l) sp hlo hc (Or.inl rfl)
    bankAt code pc x13 mode g
  let a := s.setReg .x4 (retPC (plainAt l c))
  have fr : WalkFrame l c a u := ⟨ru,fun j _ => mu j⟩
  have ga := linkedGen (retPC (plainAt l c)) g
  have gu := retain sp hc.le ga (ru.mono (by decide)) (fun j _ => mu j)
    (ga.bufs.keep (tabBounds l) fr) fr.padding
  have mv := linkedMove (dst := dst) (retPC (plainAt l c)) cur
  have m := move_same sp mv.cursor (by omega) ru (fun j _ => mu j)
  have walk := walk13W sp hlo hc bankAt.stepBody (bankAt.traceBody l) (st := 0) (Nat.zero_add _) hi gu m.cursor wu
  rw [S54F.Row.start,Nat.sub_self]
  refine SimRun.conseq ((SimRun.steps_then run walk).then_steps_var
    (M := 1 + tailS l c) ?_)
    (by simp only [fee,loopS,costW,ExecCost.add]; split_ifs <;> omega) (fun _ _ _ h _ => h)
  rintro y w k ⟨_,⟨py,y13,node,gy,my,pts,rfl⟩,_,rfl⟩ _
  have r4 : y.getReg .x4 = 0x2a4c#64 := by
    rw [my.regs .x4 (by decide),ru .x4 (by decide)]
    exact MachineState.getReg_setReg_eq (by decide)
  let y2 := y.setPC 0x2a4c#64
  have rb : Steps image y 1 1 y2 := by
    have r := return_step back py
    rwa [r4,show (0x2a4c#64 &&& ~~~1#64 : Word) = 0x2a4c#64 by decide] at r
  have x8 : y2.getReg .x8 = anchor l true := by
    change y.getReg .x8 = _
    rw [my.regs .x8 (by decide),ru .x8 (by decide)]
    exact mode
  have nd : NodeRegs y2 .x28 .x29 .x30 (w ((row91 l).top c)) := by simpa [NodeRegs,y2] using node
  have gy2 := leave_gen 0x2a4c#64 gy
  obtain ⟨t,st,pt,t13,rt,out⟩ := tail_run (tr := true) (lf := lf) sp hc (Or.inl rfl) code
    (show y2.pc = 0x2a4c#64 from rfl) (by change y.getReg .x13 = _; exact y13) x8 gy2.x9 gy2.x22 nd
  have mr : Trace.Move l dst (i+0+(row91 l).top c+1) (i+0+(row91 l).top c+1) y y2 :=
    move_same sp my.cursor (by omega) (by intro r _; rfl) (fun _ _ => rfl)
  have mt := move_same sp mr.cursor (by omega) rt (Saved.frame sp out hc).1
  refine ⟨_,_,_,le_rfl,rb.trans st,⟨pt,t13,
    GenAtBase.advance (tabBounds l) sp hc gy2 ⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩ rt out,
    by simpa using ((mv.trans (weaken' m)).trans (weaken' my)).trans (weaken' (mr.trans mt)),?_,?_⟩⟩
  · intro j hj
    rw [← width] at hj
    exact (mr.trans mt).keep _ (by omega) _ (by simpa using pts j (by omega))
  · simp only [fee,loopS,loopC,costW,ExecCost.add,ExecCost.mk.injEq]
    split_ifs <;> omega
theorem ordinary_chain (valid : Site tab l) (space : Space src dst)
    (hlo : lf < 1024) (hc : c < (row91 l).size)
    (bankAt : Sites image) (code : CodeAt image 0x29c4 loopWords)
    (low : l.val < 3) (mode : s.getReg .x8 = ordinary l) (pc : s.pc = 0x29c8#64) (x13 : s.getReg .x13 = W c)
    (h : GenAtBase tab l tree lf src dst x c v s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (plainFee l c).steps fun t w k =>
      t.pc = (if c+1 < (row91 l).size then 0x29c8#64 else 0x2ae8#64) ∧
      (c+1 < (row91 l).size → t.getReg .x13 = W (c+1)) ∧
      GenAtBase tab l tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved clob s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainFee l c := by
  have back : CodeAt image 0x2714#64 ret := CodeAt.sub bankAt.ordBody 2 1 (by decide)
  obtain ⟨u,run,wu,ru,mu⟩ := head_run (tr := false) (ex := 0x2714#64) space hlo hc (Or.inr low)
    bankAt code pc x13 mode h
  let a := s.setReg .x4 (retPC (plainAt l c))
  have fr : WalkFrame l c a u := ⟨ru,fun j _ => mu j⟩
  have ga := linkedGen (retPC (plainAt l c)) h
  have walk := run13W l c valid bankAt.stepBody bankAt.ordBody (tree := tree) hlo hc ((row91 l).top c) 0 (Nat.zero_add _)
    (ga.bufs.keep valid fr) wu
  rw [S54F.Row.start,Nat.sub_self]
  have g1 := loopS_ge l c
  have g2 := loopC_ge l c
  refine SimRun.conseq ((SimRun.steps_then run walk).then_steps_var
    (M := 1 + tailS l c) ?_)
    (by simp only [plainFee,charge,loopS,ExecCost.add] at g1 ⊢; split_ifs at g1 ⊢ <;> omega) (fun _ _ _ h _ => h)
  rintro y w _ ⟨_,⟨py,y13,node,fy,rfl⟩,_,rfl⟩ _
  have f := fr.trans fy
  have r4 : y.getReg .x4 = 0x2a4c#64 := by
    rw [f.1 .x4 (by decide)]
    exact MachineState.getReg_setReg_eq (by decide)
  let y2 := y.setPC 0x2a4c#64
  have rb : Steps image y 1 1 y2 := by
    have r := return_step back py
    rwa [r4,show (0x2a4c#64 &&& ~~~1#64 : Word) = 0x2a4c#64 by decide] at r
  have x8 : y2.getReg .x8 = anchor l false := by
    change y.getReg .x8 = _
    rw [f.1 .x8 (by decide)]
    exact mode
  have nd : NodeRegs y2 .x28 .x29 .x30 (w ((row91 l).top c)) := by simpa [NodeRegs,y2] using node
  obtain ⟨t,st,pt,t13,rg,out⟩ := tail_run (tr := false) (lf := lf) space hc (Or.inr low) code
    (show y2.pc = 0x2a4c#64 from rfl) (by change y.getReg .x13 = _; exact y13) x8
    ((f.1 .x9 (by decide)).trans ga.x9) ((f.1 .x22 (by decide)).trans ga.x22) nd
  have f' : WalkFrame l c a y2 := ⟨f.1,fun i h => f.2 i h⟩
  refine ⟨_,_,_,le_rfl,rb.trans st,⟨pt,t13,ga.advance valid space hc f' rg out,?_,?_,?_⟩⟩
  · exact (linkedMode s (retPC (plainAt l c))).trans
      (f'.1.trans (c := walkRegs) rg (fun _ z => z) (fun _ z => z)) (by decide) (by decide)
  · exact (f'.mem.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [plainFee,charge,loopS,loopC,ExecCost.add,ExecCost.mk.injEq] at g1 g2 ⊢
    split_ifs at g1 g2 ⊢ <;> omega
theorem ent_run (code : CodeAt image 0x29c4 loopWords) (pc : s.pc = 0x29c4#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x29c8#64 ∧ t.getReg .x13 = W 0 ∧
      RegsPreserved walkRegs s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound bEnt (blk_at code 0 1 (by decide)) s pc trivial,rfl,rfl,
    SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
theorem loop_end : next 0x29c4#64 loopWords = 0x2ae8#64 := by decide
theorem prefix_run (sp : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (code : CodeAt image 0x29c4 loopWords) (mode : s.getReg .x8 = saved l)
    (pc : s.pc = 0x29c4#64) (g : GenAt l tree lf src dst x 0 (fun _ _ => 0) s)
    (cur : Cursor l i s) (hc : c ≤ (row91 l).size) (hi : i+offset l c ≤ limit l) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (bodyPrice l i c).steps
      fun t v k => (c < (row91 l).size → t.pc = 0x29c8#64 ∧ t.getReg .x13 = W c) ∧
        (c = (row91 l).size → t.pc = 0x2ae8#64) ∧
        t.getReg .x8 = saved l ∧ GenAt l tree lf src dst x c v t ∧
        Move l dst i (i+offset l c) s t ∧
        (∀ a < c, ∀ j < PairedVerify.NewRow.width l a, Point l (i+offset l c) (i+offset l a+j) t (v a j)) ∧
        k = bodyPrice l i c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM]
    have zero : bodyPrice l i 0 = ⟨1,1,0,0⟩ := by simp [bodyPrice,total,offset,extraS,extraC,ExecCost.add]
    rw [zero]
    obtain ⟨t0,s0,p0,k0,r0,m0⟩ := ent_run code pc
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) s0).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    have mv := move_same sp cur (by simp [offset] at hi; omega) r0 (fun j _ => m0 j)
    refine ⟨fun _ => ⟨p0,k0⟩,fun h => absurd h (by have := (row91 l).shape.1; unfold S54F.Row.size; omega),
      (r0 _ (by decide)).trans mode,gen_congr g r0 m0,by simpa [offset] using weaken' mv,
      fun _ h => False.elim (by omega),rfl⟩
  | succ c ih =>
    rw [S54F.Row.runM,price_succ,offset,← Nat.add_assoc,← Nat.add_assoc]
    rw [offset] at hi
    refine ((ih (by omega) (by omega)).bind (fun t v _ h _ =>
      simMapBind (chain_run sp hlo hc sites code h.2.2.1 (h.1 (by omega)).1 (h.1 (by omega)).2
        (by omega) h.2.2.2.1 h.2.2.2.2.1.cursor)
        (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,x8,_,m,prev,rfl⟩,_,⟨w,⟨p,p13,g',m',pts,rfl⟩,rfl⟩,_,rfl⟩ _
    refine ⟨fun h => ⟨by rw [p,if_pos h],p13 h⟩,fun h => by rw [p,if_neg (by omega)],
      (m'.regs .x8 (by decide)).trans x8,g',m.trans m',?_,rfl⟩
    intro a ha j hj
    by_cases h : a = c
    · subst a
      rw [Function.update_self]
      exact pts j hj
    rw [Function.update_of_ne h]
    have earlier := offset_mono l (show a+1 ≤ c by omega)
    rw [offset] at earlier
    rw [← width] at hj
    exact m'.keep _ (by omega) _ (prev a (by omega) j (by rwa [width] at hj))
theorem leaf_run {co : List Nat} (sp : Space src dst) (hlo : lf < htN l)
    (sites : Sites image) (origin : base = core l) (mode : s.getReg .x8 = saved l)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (g : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s)
    (cur : Cursor l (first l lf) s) :
    SimRun image s (PairedVerify.NewRow.htLeafM l tree lf co true) (bodyPrice l (first l lf) (row91 l).size).steps
      fun t y k => t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧
        (∀ i < 3, NodeAt t (W (dst+24*i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧ Move l dst (first l lf) (afterLeaf l lf) s t ∧
        Recorded l lf y.2 t ∧ k = bodyPrice l (first l lf) (row91 l).size := by
  subst origin
  have bound : lf < 1024 := hlo.trans_le (by fin_cases l <;> decide)
  have size : (row91 l).size = htL l := (row91 l).shape.2.1
  have hi : first l lf + offset l (row91 l).size ≤ limit l := by
    rw [count,first,limit]
    split
    next h =>
      have : l = 3 := Fin.ext (of_decide_eq_true h)
      subst l
      change lf < 412 at hlo
      change lf*946+946 ≤ 389752
      omega
    · simp
  rw [generate_eq]
  refine (simMapBind (prefix_run sp bound sites link mode pc g cur le_rfl hi) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨_,pt,_,g',m,p,e⟩,rfl⟩ _
  rw [count] at m p
  refine ⟨(pt rfl).trans loop_end.symm,rfl,?_,g'.restart,m,⟨?_,?_,?_⟩,e⟩
  · intro j hj
    have nd := g'.outs j (by unfold S54F.Row.size; omega)
    interval_cases j <;> exact nd
  · simp [PairedVerify.NewRow.saved]
  · intro c hc
    change ((PairedVerify.NewRow.saved l v).getD c []).length = _
    rw [saved_chain v hc]; simp
  · intro c hc j hj
    change Point _ _ _ _ (((PairedVerify.NewRow.saved l v).getD c []).getD j 0)
    rw [saved_chain v hc]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,if_true,
      Option.map_some,Option.getD_some]
    exact p c (by omega) j hj
theorem ordinary_prefix (valid : Site tab l) (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (code : CodeAt image 0x29c4 loopWords) (low : l.val < 3)
    (mode : s.getReg .x8 = ordinary l)
    (pc : s.pc = 0x29c4#64) (h : GenAtBase tab l tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 l).size) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (plainPrice l c).steps
      fun t v k => (c < (row91 l).size → t.pc = 0x29c8#64 ∧ t.getReg .x13 = W c) ∧
        (c = (row91 l).size → t.pc = 0x2ae8#64) ∧ t.getReg .x8 = ordinary l ∧
        GenAtBase tab l tree lf src dst x c v t ∧
        RegsPreserved clob s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainPrice l c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show plainPrice l 0 = ⟨1,1,0,0⟩ by simp [plainPrice,total,extraS,extraC,ExecCost.add]]
    obtain ⟨t0,s0,p0,k0,r0,m0⟩ := ent_run code pc
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) s0).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨fun _ => ⟨p0,k0⟩,fun e => absurd e (by have := (row91 l).shape.1; unfold S54F.Row.size; omega),
      (r0 _ (by decide)).trans mode,gen_congr h r0 m0,r0.mono (by decide),fun a _ => m0 a,rfl⟩
  | succ c ih =>
    rw [S54F.Row.runM,plainPrice_succ]
    refine ((ih (by omega)).bind (fun t v _ ht _ =>
      simMapBind (ordinary_chain valid space hlo (by omega) sites code low ht.2.2.1 (ht.1 (by omega)).1
        (ht.1 (by omega)).2 ht.2.2.2.1) (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,x8,_,r1,m1,rfl⟩,_,⟨w,⟨p,p13,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨fun e => ⟨by rw [p,if_pos e],p13 e⟩,fun e => by rw [p,if_neg (by omega)],
      (r2 .x8 (by decide)).trans x8,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩
theorem ordinary_leaf (valid : Site tab l) {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (origin : base = core l) (low : l.val < 3) (mode : s.getReg .x8 = ordinary l)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (h : GenAtBase tab l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (PairedVerify.NewRow.htLeafM l tree lf co false) (plainPrice l (row91 l).size).steps fun t y k =>
      t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab l tree 0 (fun _ _ => 0) t ∧ RegsPreserved clob s t ∧
      MemEqOutside (genRange dst) s t ∧ k = plainPrice l (row91 l).size := by
  subst origin
  rw [generate_eq]
  refine (simMapBind (ordinary_prefix valid space hlo sites link low mode pc h _ le_rfl) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨_,p,_,g,r,m,e⟩,rfl⟩ _
  refine ⟨(p rfl).trans loop_end.symm,rfl,rfl,?_,g.restart,r,m,e⟩
  intro i hi
  have endAt := g.outs i (by unfold S54F.Row.size; omega)
  interval_cases i <;> exact endAt
end Trace.Compact
end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
