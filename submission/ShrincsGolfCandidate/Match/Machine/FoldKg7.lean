-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version.
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Added 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
import ShrincsGolfCandidate.Match.Machine.FoldKg6
/-! Keygen-only generation body with one chain loop.
The leaf of `FoldKg6` is unchanged (same words, same call base in `x8`); only the header region
at `0x16a0` is shorter:
- the absorbing entry (`0x16a0`) steps `x17` and falls into the plain entry (`0x16a4`): `x10 = x26`,
  the three start loads, the source step, the count and the field header;
- the loop at `0x16c4` is the plain loop of `FoldRun` with `andi x7,x8,4 ; bne x7,x0,+20` after the
  two `hi` words: with bit 2 of `x8` set (plain chains, `x8 = 0x160c`) the branch skips the four
  absorbing words; with it clear (`x8 = 0x1608`) they run as in the absorbing loop of `FoldRun`;
- the loop exits to the shared return at `0x1724`.
The gated loop lemmas below follow `walk_prepare`, `walk_post`, `body_step` and `run_chain_base`
of `FoldRun`; `x7` is clobbered by the gate, which `walkRegs` already allows. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Image} {base : Word} {tab : Nat}

/-! ### The gated loop

One loop body serves both chain kinds. After the two `hi` words, `andi x7,x8,4; bne x7,x0,+20`
skips the four absorbing words (`lhu`, pointer step, load, `or`) when bit 2 of `x8` is set.
The store, the hash and the back words are the ones of the plain loop; the back branch returns
92 bytes to the loop head, and the loop exits 96 bytes past it. -/

def gateCode : List (BitVec 32) := [0x00447393#32,0x00039a63#32]
def gBranchCode : List (BitVec 32) := (backCode true).take 11 ++ [0xfa0812e3#32]
def gLoopCode : List (BitVec 32) :=
  hiCode ++ gateCode ++ (0x0008d503#32 :: ptrCode) ++ storeCode ++ [0x00000073#32] ++ gBranchCode

def gStepsPer (p : Bool) := if p then 20 else 24
def gCyclesPer (p : Bool) := if p then 152 else 156
def gLoopPC (base : Word) (n : Nat) : Word := if n = 0 then base + 96#64 else base

structure GBodyAt (image : Image) (base : Word) : Prop where
  hi : CodeAt image base hiCode
  gate : CodeAt image (base+8#64) gateCode
  load : CodeAt image (base+16#64) [0x0008d503#32]
  ptr : CodeAt image (base+20#64) ptrCode
  store : CodeAt image (base+32#64) storeCode
  hash : CodeAt image (base+44#64) [0x00000073#32]
  back : CodeAt image (base+48#64) gBranchCode

theorem gBodyAt (hc : CodeAt image base gLoopCode) : GBodyAt image base := by
  refine ⟨?_,CodeAt.sub hc 2 2 (by decide),CodeAt.sub hc 4 1 (by decide),CodeAt.sub hc 5 3 (by decide),
    CodeAt.sub hc 8 3 (by decide),CodeAt.sub hc 11 1 (by decide),CodeAt.sub hc 12 12 (by decide)⟩
  have h := CodeAt.sub hc 0 2 (by decide)
  rw [show BitVec.ofNat 64 (4*0) = 0#64 by rfl,BitVec.add_zero] at h
  exact h

/-- `WalkAtBase` for the gated loop: the exit is 96 bytes past the head for both kinds, and bit 2
of `x8` tells the kind. -/
structure WalkAtG (tab : Nat) (base : Word) (l : Fin 4) (lf c st n : Nat) (x : Node) (s : MachineState) : Prop where
  pc : s.pc = gLoopPC base n
  regs : NodeRegs s .x28 .x29 .x30 x
  x5 : s.getReg .x5 = 0#64
  x8 : (s.getReg .x8 &&& 4#64 != 0#64) = plainAt l c
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  x16 : s.getReg .x16 = BitVec.ofNat 64 n
  x25 : s.getReg .x25 = 1#64 <<< 33
  x27 : s.getReg .x27 = 135#64
  src : if c < (row91 l).plain then s.getReg .x10 = 0x1000#64 else s.getReg .x17 = pointerBase tab l c n

shrincs_block gateStep := symRun {} gateCode 0x1000#64 2
shrincs_block gBackStep := symRun {} gBranchCode 0x1000#64 12

/-- `FoldRun.upper_step` (private there). -/
private theorem upper_stepG (x y z : Node) :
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

theorem walk_prepareG (l : Fin 4) (valid : Site tab l) {c st n tree lf : Nat} {s : MachineState}
    {v : S54F.Table} {x : Node} (code : GBodyAt image base) (hc : c < (row91 l).size)
    (height : st + (n+1) = (row91 l).top c)
    (b : BuffersBase tab l tree c v s) (h : WalkAtG tab base l lf c st (n+1) x s) :
    ∃ t k, k = (if plainAt l c then 4 else 8) ∧ Steps image s k k t ∧ t.pc = base + 32#64 ∧
      RegsPreserved ptrRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
      t.getReg .x6 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)) ∧
      ((row91 l).plain ≤ c → t.getReg .x17 = pointerBase tab l c n) := by
  have pc : s.pc = base := by simpa [gLoopPC] using h.pc
  have run := symRun_reloc hiStep rfl code.hi s pc trivial
  let u := hiStep.res.st.toState s (hiStep.res.pc.eval s + (base - 0x1000#64))
  have pu : u.pc = base + 8#64 := bv_reloc_eq base _ _ rfl
  have ru : RegsPreserved ptrRegs s u := SymState.regsPreserved rfl s _
  have u6 : u.getReg .x6 = (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| packHdr0 0 KIND_F_HT l lf c st 0 := by
    rw [← h.regs.2.2,← h.x13]; rfl
  -- the gate
  have rung := symRun_reloc gateStep rfl code.gate u pu trivial
  let g := gateStep.res.st.toState u (gateStep.res.pc.eval u + ((base+8#64) - 0x1000#64))
  have rg : RegsPreserved [.x7] u g := SymState.regsPreserved rfl u _
  have rgp : RegsPreserved ptrRegs u g := rg.mono (by decide)
  have u8 : u.getReg .x8 = s.getReg .x8 := ru .x8 (by decide)
  have pg : g.pc = if plainAt l c then base + 32#64 else base + 16#64 := by
    have e8 := h.x8
    simp only [g,Result.toState,SymState.toState_pc,gateStep.res,E.eval,CmpOp.eval,BinOp.eval,
      RegFile.get,RegFile.set,u8,e8]
    cases plainAt l c
    · exact bv_reloc_off base _ _ _ rfl
    · exact bv_reloc_off base _ _ _ rfl
  have g6 : g.getReg .x6 = u.getReg .x6 := rg .x6 (by decide)
  have src := h.src
  by_cases plain : c < (row91 l).plain

  · rw [if_pos plain] at src
    have eq : plainAt l c = true := decide_eq_true plain
    refine ⟨g,4,by rw [eq]; rfl,run.trans rung,by rw [pg,eq]; rfl,ru.trans rgp (fun _ h => h) (fun _ h => h),
      fun _ => rfl,?_,?_,by omega⟩
    · rw [sourceAt,if_pos plain,rg .x10 (by decide)]; exact src
    · rw [g6,u6,BitVec.or_comm,siblings,if_pos plain,show hiMaskOf [x] = nodeHiBit x by simp [hiMaskOf]]
      exact packHdr0_or_hiMask _ _ _ _ _ _ (by have := nodeHiBit_lt2 x; omega)

  rw [if_neg plain] at src
  have flag : plainAt l c = false := decide_eq_false plain
  have pg' : g.pc = base + 16#64 := by rw [pg,flag]; rfl
  have lo : (row91 l).plain ≤ c := by omega
  obtain ⟨acc,load,dec⟩ := lookup_source_base l valid b.ro hc lo height
  let a := sourceAt (row91 l) c st
  let z := (g.setReg .x10 (BitVec.ofNat 64 a)).setPC (g.pc+4)
  have gs : g.getReg .x17 = pointerBase tab l c (n+1) := (rg .x17 (by decide)).trans src
  have su : Steps image g 1 1 z := by
    have hf : fetch image g = some (.base (.LHU .x10 .x17 0)) :=
      (CodeAt.fetch_at code.load 0 0x0008d503#32 rfl g (by simpa using pg')).trans rfl
    have eq : ordinaryStep g (.base (.LHU .x10 .x17 0)) = some z := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,gs,show signExtend12 0 = 0#64 from rfl,
        BitVec.add_zero,acc,↓reduceIte,execInstrBr]
      exact congrArg (fun w => some ((g.setReg .x10 w).setPC (g.pc+4))) load
    exact Steps.step hf eq (Steps.refl _)

  have pz : z.pc = base + 20#64 := by
    change g.pc + 4#64 = _
    rw [pg',BitVec.add_assoc]; rfl
  have rz : RegsPreserved ptrRegs g z :=
    setReg_regsPreserved (clob := ptrRegs) (rd := .x10) (by decide) g (BitVec.ofNat 64 a)
  let i := (row91 l).ix c st
  have early := (row91 l).earlier lo ((row91 l).top c-1-st)
  change i < (row91 l).m+3 ∧ (row91 l).left i < c ∧ (¬ (row91 l).pad i → (row91 l).left i+1 < c) at early
  have shape := (row91 l).shape.1
  have addr : z.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA i) := by
    change BitVec.ofNat 64 (sourceAt (row91 l) c st) + _ = _
    rw [sourceAt,if_neg plain,BitVec.ofNat_add,BitVec.add_assoc]; exact BitVec.add_zero _

  have sz := symRun_reloc ptrStep rfl code.ptr z pz (by
    simp only [Result.obligs,ptrStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,and_true]
    exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))

  let t := ptrStep.res.st.toState z (ptrStep.res.pc.eval z + ((base+20#64)-0x1000#64))
  have pt : t.pc = base + 32#64 :=
    bv_reloc_off base _ _ _ (by simp only [ptrStep.res,E.eval]; decide)
  have rt : RegsPreserved ptrRegs z t := SymState.regsPreserved rfl z _
  have sub : ∀ r ∈ ptrRegs, r ∈ ptrRegs := fun _ g => g
  refine ⟨t,8,by rw [flag]; rfl,((run.trans rung).trans su).trans sz,pt,
    ((ru.trans rgp sub sub).trans rz sub sub).trans rt sub sub,fun _ => rfl,rfl,?_,fun _ => ?_⟩
  · have bits := (b.pairs i early.1).bits early.2.1
    have right : (if (row91 l).left i+1 < c then ((row91 l).pair v i).2 else 0) = ((row91 l).pair v i).2 := by
      split
      · rfl
      next hbad => rw [S54F.Row.pair, if_pos (by by_contra hp; exact hbad (early.2.2 hp))]
    rw [right] at bits
    have z6 : z.getReg .x6 = u.getReg .x6 := g6
    change z.getReg .x6 ||| z.getMem (z.getReg .x10 + 18446744073709551608#64) = _
    have mem : ∀ q, z.getMem q = s.getMem q := fun _ => rfl
    rw [addr,mem,bits,z6,u6,BitVec.or_comm _ (packHdr0 ..),BitVec.or_assoc,upper_stepG,
      siblings,if_neg plain]
    exact packHdr0_or_hiMask _ _ _ _ _ _ ((hiMaskOf_lt_pow _).trans_le (by exact show 2^3 ≤ 2^24 by decide))
  · have z17 : z.getReg .x17 = pointerBase tab l c (n+1) := gs
    rw [← dec,← z17]; rfl

theorem walk_postG (l : Fin 4) {c st n lf : Nat} (code : GBodyAt image base)
    (hst : st+n+1 ≤ (row91 l).top c) {s : MachineState} {ans : BitVec 256}
    (pc : s.pc = base + 48#64)
    (x12 : s.getReg .x12 = ADDR_HOUT)
    (x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0)
    (x16 : s.getReg .x16 = BitVec.ofNat 64 (n+1))
    (x25 : s.getReg .x25 = 1#64 <<< 33)
    (x27 : s.getReg .x27 = 135#64) (out : HoutAt s ans) :
    ∃ t, Steps image s 12 15 t ∧ t.pc = gLoopPC base n ∧
      NodeRegs t .x28 .x29 .x30 (chainNodeOf ans) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+1) 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x6,.x13,.x16,.x28,.x29,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have b := (row91 l).shape.2.2.1
  unfold S54F.Row.top S54F.Row.width at hst

  have run := symRun_reloc gBackStep rfl code.back s pc (by
    simp only [Result.obligs,gBackStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x12,ADDR_HOUT]
    decide)

  let t := gBackStep.res.st.toState s (gBackStep.res.pc.eval s + ((base+48#64)-0x1000#64))
  have t16 : t.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [t,SymState.toState_getReg,gBackStep.res,RegFile.get,E.eval,BinOp.eval,x16]
    exact bv_add_neg_one (by omega)
  refine ⟨_,run,?_,?_,?_,t16,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · have h16 : (s.getReg .x16 + 18446744073709551615#64) = BitVec.ofNat 64 n := t16
    simp only [Result.toState, SymState.toState_pc, gBackStep.res, RegFile.get,
      E.eval, BinOp.eval, CmpOp.eval, h16, bne_iff_ne, gLoopPC]
    by_cases hn : n = 0
    · rw [hn,if_pos rfl, if_neg (by simp)]
      exact bv_reloc_off base _ _ _ rfl
    · rw [if_pos (ofNat_ne (b := 0) (by omega) (by decide) hn),if_neg hn]
      exact (bv_reloc_off base _ _ 0#64 rfl).trans (BitVec.add_zero base)
  · have a : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 := out 0 (by decide)
    have b : s.getMem (ADDR_HOUT+8#64) = ans.extractLsb' 64 64 := out 1 (by decide)
    have d : s.getMem (ADDR_HOUT+16#64) = ans.extractLsb' 128 64 := out 2 (by decide)
    obtain ⟨e0,e1,e2⟩ := chainNodeOf_parts ans
    refine ⟨?_,?_,?_⟩ <;> simp only [SymState.toState_getReg,gBackStep.res,RegFile.get,E.eval,BinOp.eval,x12,x27,a,b,d]
    exacts [e0.symm,e1.symm,e2.symm]
  · simp only [SymState.toState_getReg,gBackStep.res,RegFile.get,E.eval,BinOp.eval,x13,x25]
    exact packHdr0_add_step _ _ _ _ _ (by omega)

theorem body_stepG (l : Fin 4) (valid : Site tab l) {c st n tree lf : Nat} {s : MachineState}
    {v : S54F.Table} {x : Node} (code : GBodyAt image base) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (height : st + (n+1) = (row91 l).top c)
    (b : BuffersBase tab l tree c v s) (h : WalkAtG tab base l lf c st (n+1) x s) :
    SimRun image s (hQuery ((row91 l).query (address tree lf) v c st x)) (gStepsPer (plainAt l c))
      (fun t ans k => WalkAtG tab base l lf c (st+1) n (chainNodeOf ans) t ∧ WalkFrame l c s t ∧
        k = ⟨gStepsPer (plainAt l c),gCyclesPer (plainAt l c),1,1⟩) := by
  obtain ⟨u,j,hj,su,pu,ru,mu,u10,u6,u17⟩ := walk_prepareG l valid code hc height b h
  have bd := sourceBounds (row91 l) c st
  obtain ⟨w,sw,pw,rw,mw,w0,w2,w3⟩ := walk_store code.store pu (by omega) bd.1 u10 u6 (nrKeep h.regs ru (by decide))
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

  have pz : z.pc = base + 48#64 := by
    rw [show z = writeHash w ans by rfl,writeHash_pc,pw,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have out : HoutAt z ans := by
    have hw := writeHash_getMem_words w ans
    rw [w12] at hw
    intro i hi
    interval_cases i
    exacts [hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
  have rz (r : Reg) : z.getReg r = u.getReg r := (writeHash_getReg _ _ _).trans (rw r)
  have rs : RegsPreserved ptrRegs s z := fun r hr => (rz r).trans (ru r hr)
  obtain ⟨t,run,pt,node,t13,t16,rt,mt⟩ := walk_postG l code (by omega) pz
    ((rs _ (by decide)).trans h.x12) ((rs _ (by decide)).trans h.x13)
    ((rs _ (by decide)).trans h.x16) ((rs _ (by decide)).trans h.x25)
    ((rs _ (by decide)).trans h.x27) out
  have regs : RegsPreserved walkRegs s t := rs.trans rt (by decide) (by decide)
  refine ⟨_,_,_,le_rfl,run,⟨pt,node,(regs _ (by decide)).trans h.x5,
    by rw [regs _ (by decide)]; exact h.x8,(regs _ (by decide)).trans h.x11,
    (regs _ (by decide)).trans h.x12,t13,t16,(regs _ (by decide)).trans h.x25,
    (regs _ (by decide)).trans h.x27,?_⟩,⟨regs,?_⟩,?_⟩
  · split
    · exact (rt _ (by decide)).trans ((rz _).trans (u10.trans (by rw [sourceAt,if_pos (by assumption)])))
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

/-- `RunChainX17` of `FoldKg3` for the gated loop: the exit is 96 bytes past the head. -/
def RunChainG (tab : Nat) (image : Image) (base : Word) (l : Fin 4) (c : Nat) : Prop :=
  ∀ {tree lf : Nat} {v : S54F.Table}, lf < 1024 → c < (row91 l).size →
    ∀ (n st : Nat), st + n = (row91 l).top c →
    ∀ {s : MachineState} {x : Node}, BuffersBase tab l tree c v s → WalkAtG tab base l lf c st n x s →
    SimRun image s ((row91 l).walkM (address tree lf) v c n st x) (gStepsPer (plainAt l c)*n)
      fun t w k => t.pc = base + 96#64 ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧
        k = ⟨gStepsPer (plainAt l c)*n,gCyclesPer (plainAt l c)*n,n,n⟩ ∧
        ((row91 l).plain ≤ c → t.getReg .x17 = pointerBase tab l c 0)

theorem run_chainG (l : Fin 4) (c : Nat)
    (valid : Site tab l) (link : CodeAt image base gLoopCode) : RunChainG tab image base l c := by
  intro tree lf v hlo hc n st height s x b h
  have code := gBodyAt link
  induction n generalizing st s x with
  | zero =>
    rw [S54F.Row.walkM,Nat.mul_zero]
    refine (SimRun.of_steps_val (fun _ : Nat => x) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    refine ⟨by simpa [gLoopPC] using h.pc,h.regs,⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩,by simp,fun hp => ?_⟩
    have src := h.src
    rw [if_neg (by omega)] at src
    exact src
  | succ n ih =>
    rw [S54F.Row.walkM]
    refine ((body_stepG l valid code hlo hc height b h).bind (fun t a _ ht _ =>
      simMapBind (ih (st+1) (by omega) (b.keep valid ht.2.1) ht.1)
        (fun w i => if i = st then x else w i))).conseq (by rw [Nat.mul_succ,Nat.add_comm]) ?_
    rintro u _ k ⟨t,a,k1,k2,⟨_,f1,rfl⟩,_,⟨w,⟨pu,nu,f2,rfl,p17⟩,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    refine ⟨pu,nu,f1.trans f2,?_,p17⟩
    simp only [ExecCost.add,Nat.mul_succ,Nat.add_comm 1]
    rw [Nat.add_comm (gStepsPer _), Nat.add_comm (gCyclesPer _)]

/-! ### Header region -/

/-- The plain entry at `0x16a4`: `x10 = x26`, the three start loads, the source step, the count
and the field header (the seven shared words of `FoldKg6`). -/
def headCode7 : List (BitVec 32) :=
  [0x000d0513#32,0x000abe03#32,0x008abe83#32,0x010abf03#32,0x018a8a93#32,0x02a00813#32,
   0x000c0693#32,0x01fc0c33#32]

/-- The words from `0x16a0`: the absorbing entry, the plain entry, the loop and the return. -/
def kgHdrs7Code : List (BitVec 32) := [preHead6] ++ (headCode7 ++ (gLoopCode ++ kgRet))

structure KgHdrs7 (im : Image) : Prop where
  pre : CodeAt im 0x16a0#64 [preHead6]
  head : CodeAt im 0x16a4#64 headCode7
  body : CodeAt im 0x16c4#64 (gLoopCode ++ kgRet)

theorem kgHdrs7_of {im : Image} (h : CodeAt im 0x16a0#64 kgHdrs7Code) : KgHdrs7 im := by
  unfold kgHdrs7Code at h
  obtain ⟨pre,r1⟩ := split_code h
  obtain ⟨head,body⟩ := split_code r1
  exact ⟨pre,head,body⟩

/-! ### Small steps -/

private theorem call_step7 {a : MachineState}
    (hf : fetch image a = some (.base (.JALR .x4 .x8 152#12))) :
    Steps image a 1 1
      ((a.setReg .x4 (a.pc + 4#64)).setPC ((a.getReg .x8 + signExtend12 152#12) &&& ~~~1#64)) := by
  have hs : ordinaryStep a (.base (.JALR .x4 .x8 152#12)) =
      some ((a.setReg .x4 (a.pc + 4#64)).setPC ((a.getReg .x8 + signExtend12 152#12) &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem return_step7 {s : MachineState} (link : CodeAt image base kgRet)
    (h : s.pc = base) : Steps image s 1 1 (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x4 0#12)) :=
    (CodeAt.fetch_at link 0 0x00020067#32 rfl s (by simpa using h)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x4 0#12)) =
      some (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem call_regs7 (s : MachineState) (a p : Word) :
    RegsPreserved [.x4] s ((s.setReg .x4 a).setPC p) := by
  intro r h
  rw [MachineState.getReg_setPC]
  exact x4_regs s a r h

private theorem not_mem_of_sub7 {r : Reg} {l m : List Reg} (hl : ∀ q ∈ l, q ∈ m)
    (hr : r ∉ m) : r ∉ l := fun hm => hr (hl r hm)

/-! ### The call and the header -/

/-! ### Header steps -/

shrincs_block headBlk7 := symRun {} headCode7 0x16a4#64 8

/-- Steps from the call to the loop: the call, the absorbing `x17` step, the entry words. -/
def hdSteps7 (p : Bool) : Nat := if p then 9 else 10

/-- The absorbing entry steps `x17`; the plain entry starts at the shared head. -/
theorem entry_run7 (bodies : KgHdrs7 image) (p : Bool) {u : MachineState}
    (hu : u.pc = kgTarget6 p) :
    ∃ t, Steps image u (if p then 0 else 1) (if p then 0 else 1) t ∧ t.pc = 0x16a4#64 ∧
      RegsPreserved [.x17] u t ∧ (∀ a, t.getMem a = u.getMem a) ∧
      t.getReg .x17 = (if p then u.getReg .x17 else u.getReg .x17 + 340#64) := by
  cases p
  · refine ⟨_,symRun_sound preBlk6 bodies.pre u (hu.trans rfl) trivial,?_,
      SymState.regsPreserved rfl u _,SymState.memEq_of_nil rfl u _,?_⟩
    · simp only [Result.toState,SymState.toState_pc,preBlk6.res,E.eval]
    · simp only [Result.toState,SymState.toState_getReg,preBlk6.res,RegFile.get,RegFile.set,
        E.eval,BinOp.eval,Bool.false_eq_true,if_false]
  · exact ⟨u,Steps.refl _,hu.trans rfl,RegsPreserved.refl _ _,fun _ => rfl,by simp⟩

theorem begin_run7 {tree lf src dst c : Nat} {s : MachineState}
    {x : S54F.Sends} {v : S54F.Table} (space : Space src dst)
    (hc : c < (row91 3).size) (h : At6 tab tree lf src dst x c v s) (pc : s.pc = kgSite5 c)
    (call : CodeAt image (kgSite5 c) [callW6]) (bodies : KgHdrs7 image) :
    ∃ t, Steps image s (hdSteps7 (plainAt 3 c)) (hdSteps7 (plainAt 3 c)) t ∧
      WalkAtG tab 0x16c4#64 3 lf c 0 ((row91 3).top c) (x c) t ∧
      RegsPreserved (.x21 :: .x24 :: walkRegs) (s.setReg .x4 (kgSite5 c + 4#64)) t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+24*(c+1)) ∧
      t.getReg .x24 = packHdr0 0 KIND_F_HT 3 lf (c+1) 0 0 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have cl : c < 22 := hc
  have top : (row91 3).top c = 42 := by
    change 43 - (if c < 0 then 1 else 0) - 1 = 42
    rw [if_neg (by omega)]
  -- the call
  obtain ⟨tgt,_⟩ := kg_checked6 c cl
  have hf : fetch image s = some (.base (.JALR .x4 .x8 152#12)) :=
    (CodeAt.fetch_at call 0 callW6 rfl s (by rw [pc]; simp)).trans rfl
  have st2 := call_step7 hf
  rw [pc,h.x8,tgt] at st2
  generalize hu2 : (s.setReg .x4 (kgSite5 c + 4#64)).setPC (kgTarget6 (plainAt 3 c)) = u2 at st2
  have p2 : u2.pc = kgTarget6 (plainAt 3 c) := by rw [← hu2]; rfl
  have r2 : RegsPreserved [.x4] s u2 := by rw [← hu2]; exact call_regs7 s _ _
  have a2 : u2.getReg .x4 = kgSite5 c + 4#64 := by
    rw [← hu2,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]
  have m2 : ∀ a, u2.getMem a = s.getMem a := by rw [← hu2]; exact fun _ => rfl
  have keep2 (r : Reg) (a : r ≠ .x4) : u2.getReg r = s.getReg r := r2 r (by simpa using a)
  have fx (r : Reg) (a8 : r ≠ .x8) (a9 : r ≠ .x9) (a14 : r ≠ .x14) (a15 : r ≠ .x15)
      (a21 : r ≠ .x21) (a24 : r ≠ .x24) : s.getReg r = (fix5 src lf dst s).getReg r :=
    (fix5_reg a8 a9 a14 a15 a21 a24).symm
  -- the absorbing entry
  obtain ⟨u2',st2',p2',r2',m2',e17⟩ := entry_run7 bodies (plainAt 3 c) p2
  have keep2' (r : Reg) (a4 : r ≠ .x4) (a17 : r ≠ .x17) : u2'.getReg r = s.getReg r :=
    (r2' r (by simpa using a17)).trans (keep2 r a4)
  have x21 : u2'.getReg .x21 = BitVec.ofNat 64 (src+24*c) :=
    (keep2' _ (by decide) (by decide)).trans h.x21
  have addr (a : Nat) : Addr.eval u2' ⟨some (.reg .x21),BitVec.ofNat 64 a⟩ =
      BitVec.ofNat 64 (src+24*c+a) := by
    change u2'.getReg .x21 + _ = _
    rw [x21]; exact bv_ofNat_add _ _
  -- the shared head
  have st3 := symRun_sound headBlk7 bodies.head u2' p2' (by
    simp only [Result.obligs,headBlk7.res,Oblig.all,Oblig.holds,addr]
    have := space.src8
    have := space.srcHi
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  generalize hu3 : headBlk7.res.toState u2' = u3 at st3
  have e8 : u2'.getReg .x8 = kgBase6 c := (keep2' _ (by decide) (by decide)).trans h.x8
  have p3 : u3.pc = 0x16c4#64 := by
    rw [← hu3]
    simp only [Result.toState,SymState.toState_pc,headBlk7.res,E.eval]
  have r3 : RegsPreserved [.x6,.x10,.x13,.x16,.x21,.x24,.x28,.x29,.x30] u2' u3 := by
    rw [← hu3]; exact SymState.regsPreserved rfl u2' _
  have m3 : ∀ a, u3.getMem a = u2'.getMem a := by
    rw [← hu3]; exact SymState.memEq_of_nil rfl u2' _
  have k3 : u3.getReg .x16 = 42#64 := by
    rw [← hu3]
    simp only [Result.toState,SymState.toState_getReg,headBlk7.res,RegFile.get,RegFile.set,E.eval]
  have h13 : u3.getReg .x13 = u2'.getReg .x24 := by
    rw [← hu3]
    simp only [Result.toState,SymState.toState_getReg,headBlk7.res,RegFile.get,RegFile.set,E.eval]
  have h21 : u3.getReg .x21 = u2'.getReg .x21 + 24#64 := by
    rw [← hu3]
    simp only [Result.toState,SymState.toState_getReg,headBlk7.res,RegFile.get,RegFile.set,E.eval,
      BinOp.eval]
  have h24 : u3.getReg .x24 = u2'.getReg .x24 + u2'.getReg .x31 := by
    rw [← hu3]
    simp only [Result.toState,SymState.toState_getReg,headBlk7.res,RegFile.get,RegFile.set,E.eval,
      BinOp.eval]
  have s10 : u3.getReg .x10 = u2'.getReg .x26 := by
    rw [← hu3]
    simp only [Result.toState,SymState.toState_getReg,headBlk7.res,RegFile.get,RegFile.set,E.eval,
      BinOp.eval]
  have n3 : NodeRegs u3 .x28 .x29 .x30 (x c) := by
    have inp : NodeAt u2' (BitVec.ofNat 64 (src+24*c)) (x c) := by
      have i0 : NodeAt s (BitVec.ofNat 64 (src+24*c)) (x c) := h.gen.inputs c hc
      unfold NodeAt at i0 ⊢
      rw [m2',m2',m2',m2,m2,m2]
      exact i0
    rw [NodeAt,bv_ofNat_add,bv_ofNat_add] at inp
    rw [← hu3]
    unfold NodeRegs
    simp only [Result.toState,SymState.toState_getReg,headBlk7.res,RegFile.get,RegFile.set,
      E.eval,Addr.toE_eval,BinOp.eval,x21,bv_ofNat_add]
    exact inp
  have hsteps : 1 + (if plainAt 3 c then 0 else 1) + 8 = hdSteps7 (plainAt 3 c) := by
    unfold hdSteps7; cases plainAt 3 c <;> rfl
  refine ⟨u3,((st2.trans st2').trans st3).of_eq hsteps hsteps,
    ⟨?_,n3,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [gLoopPC,if_neg (by omega)]; exact p3
  · rw [r3 _ (by decide),keep2' _ (by decide) (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x5
  · rw [r3 _ (by decide),e8]
    by_cases hp : c < 13
    · rw [base6_plain hp,show plainAt 3 c = true from decide_eq_true (by rw [plain3]; exact hp)]
      decide
    · rw [base6_abs (c := c) (by omega),show plainAt 3 c = false from decide_eq_false (by rw [plain3]; exact hp)]
      decide
  · rw [r3 _ (by decide),keep2' _ (by decide) (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x11
  · rw [r3 _ (by decide),keep2' _ (by decide) (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x12
  · rw [h13,keep2' _ (by decide) (by decide),h.x24]
    rfl
  · rw [k3,top]
  · rw [r3 _ (by decide),keep2' _ (by decide) (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x25
  · rw [r3 _ (by decide),keep2' _ (by decide) (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x27
  · split
    next plain =>
      rw [s10,keep2' _ (by decide) (by decide),
        fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.gen.x26
    next abs =>
      have hp : plainAt 3 c = false := decide_eq_false abs
      rw [r3 .x17 (by decide),e17]
      simp only [hp,Bool.false_eq_true,if_false]
      rw [r2 _ (by decide),top]
      exact h.x17 (by omega)
  · intro r hr
    by_cases e : r = .x4
    · subst e
      rw [r3 _ (by decide),r2' _ (by decide),a2,MachineState.getReg_setReg_eq (by decide)]
    · rw [r3 r (not_mem_of_sub7 (by decide) hr),r2' r (not_mem_of_sub7 (by decide) hr),
        r2 r (by simpa using e),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e)]
  · rw [h21,x21,show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  · rw [h24,keep2' _ (by decide) (by decide),keep2' _ (by decide) (by decide),h.x24,h.x31]
    exact hdr3_succ lf c (by omega)
  · intro a
    rw [m3,m2',m2]

def charge7 (c : Nat) : ExecCost :=
  let n := (row91 3).top c
  let p := plainAt 3 c
  ⟨hdSteps7 p + 1 + gStepsPer p*n + ext5 c,hdSteps7 p + 1 + gCyclesPer p*n + ext5 c,n,n⟩

def total7 : Nat → ExecCost
  | 0 => ⟨0,0,0,0⟩
  | c+1 => (total7 c).add (charge7 c)

theorem piece_run7 {lf src dst c tree : Nat} {s : MachineState} {x : S54F.Sends}
    {v : S54F.Table} (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (hc : c < (row91 3).size) (bodies : KgHdrs7 image)
    (call : CodeAt image (kgSite5 c) [callW6]) (fin : EndOK6 image tab dst c)
    (pc : s.pc = kgSite5 c) (h : At6 tab tree lf src dst x c v s) :
    SimRun image s ((row91 3).walkM (address tree lf) v c ((row91 3).top c)
      ((row91 3).start (row91 3).top c) (x c)) (charge7 c).steps fun t w k =>
      t.pc = kgStart5 (c+1) ∧ At6 tab tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved (.x4 :: .x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
      MemEqOutside (genRange dst) s t ∧ k = charge7 c := by
  have cl : c < 22 := hc
  obtain ⟨body,back⟩ := split_code bodies.body
  obtain ⟨u,run,wu,ru,x21u,x24u,mu⟩ := begin_run7 space hc h pc call bodies
  let a := s.setReg .x4 (kgSite5 c+4#64)
  have ga : GenAtBase tab 3 tree lf src dst x c v (fix5 src lf dst a) :=
    h.gen.congr3 (fun r hr => fix5_setReg _ r hr) (fun _ => rfl)
  have fr : WalkFrame 3 c (fix5 src lf dst a) (fix5 src lf dst u) :=
    ⟨fix5_regs (ru.mono (by decide)),fun j _ => mu j⟩
  have bu : BuffersBase tab 3 tree c v u := bufs_mem (ga.bufs.keep valid fr) (fun _ => rfl)
  have walk := run_chainG 3 c valid body (tree := tree) hlo hc ((row91 3).top c) 0
    (Nat.zero_add _) bu wu
  rw [S54F.Row.start,Nat.sub_self]
  have steps : (charge7 c).steps = hdSteps7 (plainAt 3 c)+gStepsPer (plainAt 3 c)*(row91 3).top c+(1+ext5 c) := by
    simp only [charge7]; omega
  rw [steps]
  refine (SimRun.steps_then run walk).then_steps_var (M := 1+ext5 c) ?_
  rintro y w _ ⟨_,⟨py,node,fy,rfl,y17⟩,_,rfl⟩ _
  let pc' := kgSite5 c + 4#64
  have rb : Steps image y 1 1 (y.setPC pc') := by
    have retpc : y.getReg .x4 &&& ~~~1#64 = pc' := by
      rw [fy.1 .x4 (by decide),ru .x4 (by decide)]
      change (s.setReg .x4 (kgSite5 c+4#64)).getReg .x4 &&& ~~~1#64 = kgSite5 c + 4#64
      rw [MachineState.getReg_setReg_eq (by decide)]
      exact (kg_checked6 c cl).2.1
    have py' : y.pc = next 0x16c4#64 gLoopCode := by
      rw [py]; rfl
    exact retpc ▸ return_step7 back py'
  have nd : NodeRegs (y.setPC pc') .x28 .x29 .x30 (w ((row91 3).top c)) := by
    simpa [NodeRegs] using node
  have ray : RegsPreserved (.x21 :: .x24 :: walkRegs) a (y.setPC pc') := by
    intro r hr
    rw [MachineState.getReg_setPC,
      fy.1 r (fun m => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))]
    exact ru r hr
  have back' (r : Reg) (hr : r ∉ .x21 :: .x24 :: walkRegs) (h4 : r ≠ .x4) :
      (y.setPC pc').getReg r = s.getReg r := by
    rw [ray r hr]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h4)
  have y9 : (y.setPC pc').getReg .x9 = BitVec.ofNat 64 (dst+24*(c-19)) := by
    rw [back' _ (by decide) (by decide)]; exact h.x9
  have y14 : c < 19 → (y.setPC pc').getReg .x14 =
      BitVec.ofNat 64 (pairA (pairIndex (row91 3) c)) := fun hc' => by
    rw [back' _ (by decide) (by decide)]; exact h.x14 hc'
  have y15 : (y.setPC pc').getReg .x15 = kgEnd5 dst c := by
    rw [back' _ (by decide) (by decide)]; exact h.x15
  have y23 : (y.setPC pc').getReg .x23 = BitVec.ofNat 64 tab := by
    rw [back' _ (by decide) (by decide)]
    exact (fix5_reg (src := src) (lf := lf) (dst := dst) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).symm.trans h.gen.x23
  have y8 : (y.setPC pc').getReg .x8 = kgBase6 c := by
    rw [back' _ (by decide) (by decide)]; exact h.x8
  have y22 : (y.setPC pc').getReg .x22 = 0x3600#64 := by
    rw [back' _ (by decide) (by decide)]
    exact (fix5_reg (src := src) (lf := lf) (dst := dst) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).symm.trans h.gen.x22
  obtain ⟨t,st,pt,rg,out,t8,t9,t14,t15,t17a,t17b⟩ :=
    fin (y := y.setPC pc') (x := w ((row91 3).top c)) rfl nd y8 y9 y14 y15 y22 y23
  have fr2 : WalkFrame 3 c (fix5 src lf dst a) (fix5 src lf dst (y.setPC pc')) :=
    ⟨fix5_regs (ray.mono (by decide)),fun j hj => (fy.2 j hj).trans (mu j)⟩
  have gen' : GenAtBase tab 3 tree lf src dst x (c+1) (Function.update v c w)
      (fix5 src lf dst t) :=
    ga.advance valid space hc fr2 (fix5_regs (rg.mono (by decide)))
      (saved_mem out (fun _ => rfl) (fun _ => rfl))
  have tr (r : Reg) (hr : r ∉ .x8 :: .x9 :: .x14 :: .x15 :: walkRegs) : t.getReg r = y.getReg r := by
    rw [rg r hr,MachineState.getReg_setPC]
  refine ⟨_,_,_,le_rfl,rb.trans st,pt,⟨gen',t8,t9,t14,t15,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [tr _ (by decide),fy.1 _ (by decide)]; exact x21u
  · rw [tr _ (by decide),fy.1 _ (by decide)]; exact x24u
  · rw [tr _ (by decide),← MachineState.getReg_setPC (v := pc'),back' _ (by decide) (by decide)]
    exact h.x31
  · intro hp
    by_cases e : c = 12
    · subst e; exact t17a rfl
    · rw [t17b e,MachineState.getReg_setPC,y17 (by rw [plain3] at hp ⊢; omega)]
      exact ptr_step (by rw [plain3] at hp ⊢; omega)
  · intro r hr
    have h4 : r ≠ .x4 := fun e => hr (e ▸ List.mem_cons_self ..)
    rw [rg r (not_mem_of_sub7 (by decide) hr),back' r (not_mem_of_sub7 (by decide) hr) h4]
  · have m1 : MemEqOutside chRng s (y.setPC pc') := fr2.mem
    exact (m1.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [charge7,ExecCost.add,ExecCost.mk.injEq]; omega

theorem prefix_run7 {lf src dst tree : Nat} {s : MachineState} {x : S54F.Sends}
    (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgHdrs7 image) (code : CodeAt image kgLeaf5 leafCode6)
    (pc : s.pc = kgStart5 0) (h : At6 tab tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 3).size) :
    SimRun image s ((row91 3).runM (address tree lf) (row91 3).top x c) (total7 c).steps
      fun t v k => t.pc = kgStart5 c ∧ At6 tab tree lf src dst x c v t ∧
        RegsPreserved (.x4 :: .x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
        MemEqOutside (genRange dst) s t ∧ k = total7 c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show total7 0 = ⟨0,0,0,0⟩ from rfl]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,h,RegsPreserved.refl _ _,MemEqOutside.refl _ _,rfl⟩
  | succ c ih =>
    have cl : c < 22 := by have := size3; omega
    rw [S54F.Row.runM,show total7 (c+1) = (total7 c).add (charge7 c) from rfl]
    refine ((ih (by omega)).bind (fun t v _ ht _ =>
      simMapBind (piece_run7 valid space hlo (by rw [size3]; exact cl) bodies (call_at6 code c cl)
        (end_ok6 code space c cl) (ht.1.trans (start_site5 cl)) ht.2.1)
        (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,r1,m1,rfl⟩,_,⟨w,⟨p,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨p,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

/-- The chain invariant at the first chain, after `addi x14,x22,0 ; addi x15,x22,432 ; auipc x8,0`. -/
theorem setup_run7 {tree lf src dst : Nat} {x : S54F.Sends} {s : MachineState} (hlo : lf < 1024)
    (code : CodeAt image kgLeaf5 leafCode6) (pc : s.pc = kgLeaf5)
    (g : GenAtBase tab 3 tree lf src dst x 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = kgStart5 0 ∧ RegsPreserved [.x8,.x14,.x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ At6 tab tree lf src dst x 0 (fun _ _ => 0) t := by
  have st := symRun_sound setupBlk5 (sub_at6 code 0 3 (by decide)) s pc trivial
  have rg : RegsPreserved [.x8,.x14,.x15] s (setupBlk5.res.toState s) :=
    SymState.regsPreserved rfl s _
  have mt : ∀ a, (setupBlk5.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  refine ⟨_,st,?_,rg,mt,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [Result.toState,SymState.toState_pc,setupBlk5.res,E.eval]; decide
  · refine g.congr4 (fun r hr => ?_) mt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · exact g.x9.symm
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · exact g.x21.symm
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · exact g.x24.symm
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
  · simp only [Result.toState,SymState.toState_getReg,setupBlk5.res,RegFile.get,RegFile.set,E.eval]
    decide
  · rw [rg _ (by decide),g.x9]; rfl
  · intro _
    simp only [Result.toState,SymState.toState_getReg,setupBlk5.res,RegFile.get,RegFile.set,E.eval,
      BinOp.eval]
    rw [g.x22]; decide
  · simp only [Result.toState,SymState.toState_getReg,setupBlk5.res,RegFile.get,RegFile.set,E.eval,
      BinOp.eval]
    rw [g.x22,end5_plain (by omega)]
    decide
  · rw [rg _ (by decide),g.x21]; rfl
  · rw [rg _ (by decide),g.x24,hdr3_zero lf hlo]
  · rw [rg _ (by decide)]; exact x31
  · intro hp; exact absurd hp (by decide)

/-- Entire keygen generation body. Only the two scratch regions and the 72-byte output may
change. `x4` holds the last return address, `x21` the next leaf's starts and `x9` the next leaf's
output; `x8`, `x14`, `x15` and `x24` are spent. -/
theorem leaf_run7 {lf src dst tree : Nat} {s : MachineState} (valid : Site tab 3)
    {co : List Nat} (space : Space src dst) (hlo : lf < 1024) (bodies : KgHdrs7 image)
    (link : CodeAt image kgLeaf5 leafCode6) (pc : s.pc = kgLeaf5)
    (h : GenAtBase tab 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) :
    SimRun image s (htLeafM ((3 : Fin 4) : Nat) tree lf co false)
      (3 + (total7 (row91 3).size).steps) fun t y k =>
      t.pc = 0x1694#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab 3 tree 0 (fun _ _ => 0) t ∧
      RegsPreserved (.x4 :: .x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+528) ∧ t.getReg .x9 = BitVec.ofNat 64 (dst+72) ∧
      t.getReg .x31 = 0x10000000#64 ∧ MemEqOutside (genRange dst) s t ∧
      k = (⟨3,3,0,0⟩ : ExecCost).add (total7 (row91 3).size) := by
  obtain ⟨s1,st,p1,r1,m1,h1⟩ := setup_run7 hlo link pc h x31
  rw [generate_eq]
  refine SimRun.steps_then st (simMapBind (prefix_run7 valid space hlo bodies link p1 h1 _ le_rfl) _)
    |>.conseq le_rfl ?_
  rintro t y k ⟨k',⟨v,⟨p,g,r,m,e⟩,rfl⟩,_,rfl⟩ _
  refine ⟨p.trans rfl,rfl,rfl,?_,bufs_mem g.gen.restart (fun _ => rfl),?_,?_,?_,g.x31,?_,?_⟩
  · intro i hi
    have endAt := g.gen.outs i (by unfold S54F.Row.size; omega)
    interval_cases i <;> exact endAt
  · exact (r1.mono (by decide)).trans r (fun _ z => z) (fun _ z => z)
  · rw [g.x21,size3]
  · rw [g.x9,size3]
  · intro a ha; exact (m a ha).trans (m1 a)
  · rw [e]

set_option maxHeartbeats 600000 in
/-- The keygen image only carries the odd table. -/
theorem leaf_run_keygen7 {image : Image} {s : MachineState}
    {tree lf src dst : Nat} {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgHdrs7 image) (link : CodeAt image kgLeaf5 leafCode6) (pc : s.pc = kgLeaf5)
    (h : GenAtBase 0xfff9f0 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) :
    SimRun image s (htLeafM 3 tree lf co false) (3 + (total7 (row91 3).size).steps) fun t y k =>
      t.pc = 0x1694#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase 0xfff9f0 3 tree 0 (fun _ _ => 0) t ∧
      RegsPreserved (.x4 :: .x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+528) ∧ t.getReg .x9 = BitVec.ofNat 64 (dst+72) ∧
      t.getReg .x31 = 0x10000000#64 ∧ MemEqOutside (genRange dst) s t ∧
      k = (⟨3,3,0,0⟩ : ExecCost).add (total7 (row91 3).size) :=
  leaf_run7 (tab := 0xfff9f0) (co := co) (by unfold Site; decide) space hlo bodies link pc h x31

theorem leaf_charge7 : (⟨3,3,0,0⟩ : ExecCost).add (total7 (row91 3).size) = ⟨20361,142329,924,924⟩ := by
  decide +kernel

theorem leaf_steps7 : 3 + (total7 (row91 3).size).steps = 20361 := by decide +kernel

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
