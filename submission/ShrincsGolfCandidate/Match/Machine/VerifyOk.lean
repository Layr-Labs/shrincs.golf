-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version, for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
-- Modified 2026-12-19 (Yukon, verify L): the layer loop chain by chain: `chain_head`, `chain_header`, one walk for plain and table chains (`walk_step` 23 steps, 25 cycles), the save paths (`ctl_run`; `CtlFacts` checked for every chain) and `advance`.
-- Modified 2026-12-16. Use counted verifier chain, pair and table cursors.
-- Modified 2026-12-16. Share verifier pair saves using the x17 pair pointer.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share verifier chain header and pointer setup across both schedules.
-- Modified 2026-12-16 by ty-perbole. Share indexed verifier-chain loads.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.FtsVer
import ShrincsGolfCandidate.Match.Machine.SmMerge
import ShrincsGolfCandidate.Match.Machine.HtVer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

def siblings (r : S54F.Row) (v : S54F.Table) (c st : Nat) : List Node :=
  if c < r.plain then [] else
    let pair := r.pair v (r.ix c st)
    [pair.1,pair.2]

def sourceAt (r : S54F.Row) (c st : Nat) : Nat :=
  if c < r.plain then 0x1000 else pairA (r.ix c st) + 8

theorem sourceBounds (r : S54F.Row) (c st : Nat) :
    sourceAt r c st % 8 = 0 ∧ sourceAt r c st + 64 ≤ 0x38d0 := by
  unfold sourceAt
  split
  · decide
  next h =>
    have := (r.earlier (c := c) (by omega) (r.top c - 1 - st)).1
    have := r.shape.1
    unfold pairA S54F.Row.ix
    omega

def Clean (l : Fin 4) (c : Nat) (a : Word) : Prop :=
  (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) ∧
  ∀ st, let src := sourceAt (row91 l) c st
        a.toNat ≠ src ∧ a.toNat ≠ src+16 ∧ a.toNat ≠ src+24

def WalkFrame (l : Fin 4) (c : Nat) (s t : MachineState) : Prop :=
  RegsPreserved walkRegs s t ∧ ∀ a, Clean l c a → t.getMem a = s.getMem a

theorem WalkFrame.trans {l : Fin 4} {c : Nat} {s t u : MachineState}
    (h : WalkFrame l c s t) (k : WalkFrame l c t u) : WalkFrame l c s u :=
  ⟨h.1.trans k.1 (fun _ z => z) (fun _ z => z), fun a ha => (k.2 a ha).trans (h.2 a ha)⟩

theorem frame_mem {l : Fin 4} {c : Nat} {s t : MachineState}
    (h : ∀ a, Clean l c a → t.getMem a = s.getMem a) : MemEqOutside chRng s t := by
  intro a ha
  have := ha (0x1000,0x1060) (by simp)
  have := ha (0x3600,0x38d0) (by simp)
  apply h
  refine ⟨by omega, fun st => ?_⟩
  have b := (sourceBounds (row91 l) c st).2
  dsimp only
  unfold sourceAt at b ⊢
  simp only [pairA] at b ⊢; split_ifs at b ⊢ <;> omega

theorem frame_pair {l : Fin 4} {c : Nat} {s t : MachineState} (h : ∀ a, Clean l c a → t.getMem a = s.getMem a)
    {i d : Nat} (hi : i < 10) (hd : d = 0 ∨ d = 16 ∨ 40 ≤ d ∧ d ≤ 64) :
    t.getMem (BitVec.ofNat 64 (pairA i + d)) = s.getMem (BitVec.ofNat 64 (pairA i + d)) := by
  apply h
  unfold Clean
  rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]
  refine ⟨by unfold pairA; omega, fun st => ?_⟩
  simp only [sourceAt,pairA]
  split <;> omega

theorem frame_data {l : Fin 4} {c : Nat} {s t : MachineState} (h : ∀ a, Clean l c a → t.getMem a = s.getMem a)
    {tree : Nat} {v : S54F.Table} {i : Nat} (hi : i < 10)
    (p : PairAt (row91 l) tree c v i s) : PairAt (row91 l) tree c v i t := by
  refine ⟨(frame_pair h hi (Or.inr (Or.inl rfl))).trans p.treeWord,?_,?_,?_⟩
  · intro hc
    obtain ⟨e,f⟩ := p.fst hc
    rw [lowAt,show pairA i+40+8=pairA i+48 by omega]
    exact ⟨(frame_pair h hi (by omega)).trans e,(frame_pair h hi (by omega)).trans f⟩
  · intro hc
    obtain ⟨e,f⟩ := p.snd hc
    rw [lowAt,show pairA i+56+8=pairA i+64 by omega]
    exact ⟨(frame_pair h hi (by omega)).trans e,(frame_pair h hi (by omega)).trans f⟩
  · intro hc
    exact (frame_pair h hi (Or.inl rfl)).trans (p.bits hc)

structure Buffers (l : Fin 4) (tree c : Nat) (v : S54F.Table) (s : MachineState) : Prop where
  ro : RodataAt s
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : c < (row91 l).plain → ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairs : ∀ i < (row91 l).m + 3, PairAt (row91 l) tree c v i s

theorem Buffers.keep {l : Fin 4} {tree c : Nat} {v : S54F.Table} {s t : MachineState}
    (b : Buffers l tree c v s) (h : ∀ a, Clean l c a → t.getMem a = s.getMem a) : Buffers l tree c v t := by
  refine ⟨?_,?_,?_,fun i hi => frame_data h (by have := (row91 l).shape.1; omega) (b.pairs i hi)⟩
  · apply VerifyTopP.ro_keep b.ro
    rintro a ⟨r, hr, ha, _⟩
    rw [List.mem_singleton.mp hr] at ha
    apply frame_mem h
    simp only [chRng,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    simp only [RO_FOLD_ODD] at ha; omega
  · refine (h _ ?_).trans b.treeWord
    refine ⟨by decide,fun st => ?_⟩
    simp only [sourceAt,pairA,BitVec.reduceToNat]
    split <;> omega
  · intro hc i hi
    refine (h _ ?_).trans (b.zeros hc i hi)
    unfold Clean
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [sourceAt,if_pos hc]
    exact ⟨by omega,fun _ => by omega⟩

theorem lookup_source (l : Fin 4) {c st n : Nat} {s : MachineState}
    (ro : RodataAt s) (hc : c < (row91 l).size) (lo : (row91 l).plain ≤ c)
    (height : st + (n+1) = (row91 l).top c) :
    accessValid (pointer l c (n+1)) 2 = true ∧
    (s.getHalfword (pointer l c (n+1))).zeroExtend 64 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
    pointer l c (n+1) + 18446744073709551612#64 = pointer l c n := by
  have b := tabBounds l
  have mem : MEMORY_BYTES = 2^24 := rfl
  have i : c - (row91 l).plain < 9 := by unfold S54F.Row.size at hc; omega
  have k : n+1 < htW l := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width at height
    change st + (n+1) = htW l - _ - 1 at height
    omega
  refine ⟨?_,?_,?_⟩
  · have := Nat.mul_le_mul_right (htW l*4) i
    rw [Nat.succ_mul,← Nat.mul_assoc] at this
    rw [Nat.mul_comm 4] at b
    unfold pointer tabOffset
    rw [← Nat.mul_assoc]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · rw [pointer,(fold_entry ro l i k).1,sourceAt,if_neg (by omega)]
    simp only [payload, Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,
      Nat.add_sub_of_le lo,S54F.Row.ix,show (row91 l).top c-1-st=n by omega]
  · have e : pointer l c (n+1) = pointer l c n + 4#64 := by
      unfold pointer tabOffset
      rw [bv_ofNat_add _ 4]
      congr 1; omega
    rw [e,BitVec.add_assoc]
    exact BitVec.add_zero _

private theorem upper_step (x y z : Node) :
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

abbrev ptrRegs : List Reg := [.x6,.x7,.x10,.x17]

theorem walk_prepare (l : Fin 4) {c st n tree lf : Nat} {s : MachineState} {v : S54F.Table} {x : Node}
    (hc : c < (row91 l).size) (height : st + (n+1) = (row91 l).top c)
    (b : Buffers l tree c v s) (h : WalkAt l lf c st (n+1) x s) :
    ∃ t k, k ≤ 7 ∧ Steps verifyImage s k k t ∧ t.pc = foldPC 80 ∧
      RegsPreserved ptrRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
      t.getReg .x6 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)) ∧
      (if c < (row91 l).plain then t.getReg .x17 = 0#64 else t.getReg .x17 = pointer l c n) := by
  have pc : s.pc = foldPC 73 := by simpa [loopPC] using h.pc
  have run := piece_run hiStep (by decide) s pc trivial
  let u := hiStep.res.toState s
  have ru : RegsPreserved [.x6] s u := SymState.regsPreserved rfl s _
  have u6 : u.getReg .x6 = (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| packHdr0 0 KIND_F_HT l lf c st 0 := by
    rw [← h.regs.2.2,← h.x13]; rfl
  have src := h.src
  by_cases plain : c < (row91 l).plain
  · rw [if_pos plain] at src
    have pu : u.pc = foldPC 80 := by
      simp only [u, Result.toState_pc, hiStep.res, E.eval, CmpOp.eval, RegFile.get, src.2]; rfl
    refine ⟨u,3,by decide,run,pu,ru.mono (by decide),fun _ => rfl,?_,?_,?_⟩
    · rw [sourceAt,if_pos plain]; exact (ru .x10 (by decide)).trans src.1
    · rw [u6,BitVec.or_comm,siblings,if_pos plain,show hiMaskOf [x] = nodeHiBit x by simp [hiMaskOf]]
      exact packHdr0_or_hiMask _ _ _ _ _ _ (by have := nodeHiBit_lt2 x; omega)
    · rw [if_pos plain]; exact (ru .x17 (by decide)).trans src.2
  rw [if_neg plain] at src
  have lo : (row91 l).plain ≤ c := by omega
  obtain ⟨acc,load,dec⟩ := lookup_source l b.ro hc lo height
  have nz : pointer l c (n+1) ≠ 0#64 := by
    have bb := tabBounds l
    have i9 : c - (row91 l).plain < 9 := by unfold S54F.Row.size at hc; omega
    have hw : htW l ≤ 54 := by fin_cases l <;> decide
    have hbase : tabBase l ≤ 0xff42a0 := by fin_cases l <;> decide
    have ht : (row91 l).top c < 54 := by
      unfold S54F.Row.top S54F.Row.width; have := (row91 l).shape.2.2.1; omega
    have hn : n + 1 ≤ 54 := by omega
    have m1 := Nat.mul_le_mul i9.le (show htW l * 4 ≤ 216 by omega)
    have pos : 0 < tabBase l := lt_of_lt_of_le (by decide) bb.2.1
    unfold pointer tabOffset
    rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl]
    exact ofNat_ne (by omega) (by decide) (by omega)
  have pu : u.pc = foldPC 76 := by
    simp only [u, Result.toState_pc, hiStep.res, E.eval, CmpOp.eval, RegFile.get, src]
    simp [nz]; rfl
  let a := sourceAt (row91 l) c st
  let z := (u.setReg .x10 (BitVec.ofNat 64 a)).setPC (u.pc+4)
  have su : Steps verifyImage u 1 1 z := by
    have hf : fetch verifyImage u = some (.base (.LHU .x10 .x17 0)) :=
      (CodeAt.fetch_at codeAt_fold 76 0x0008d503#32 rfl u pu).trans rfl
    have us : u.getReg .x17 = pointer l c (n+1) := (ru .x17 (by decide)).trans src
    have eq : ordinaryStep u (.base (.LHU .x10 .x17 0)) = some z := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,us,show signExtend12 0 = 0#64 from rfl,
        BitVec.add_zero,acc,↓reduceIte,execInstrBr]
      exact congrArg (fun w => some ((u.setReg .x10 w).setPC (u.pc+4))) load
    exact Steps.step hf eq (Steps.refl _)
  have pz : z.pc = foldPC 77 := by change u.pc + 4 = _; rw [pu]; exact nextPC 76
  have rz : RegsPreserved ptrRegs u z :=
    setReg_regsPreserved (clob := ptrRegs) (rd := .x10) (by decide) u (BitVec.ofNat 64 a)
  let i := (row91 l).ix c st
  have early := (row91 l).earlier lo ((row91 l).top c-1-st)
  change i < (row91 l).m+3 ∧ (row91 l).left i < c ∧ (¬ (row91 l).pad i → (row91 l).left i+1 < c) at early
  have shape := (row91 l).shape.1
  have addr : z.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA i) := by
    change BitVec.ofNat 64 (sourceAt (row91 l) c st) + _ = _
    rw [sourceAt,if_neg plain,BitVec.ofNat_add,BitVec.add_assoc]; exact BitVec.add_zero _
  have sz := piece_run ptrStep (by decide) z pz (by
    simp only [Result.obligs,ptrStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,and_true]
    exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
  let t := ptrStep.res.toState z
  have rt : RegsPreserved ptrRegs z t := SymState.regsPreserved rfl z _
  have sub : ∀ r ∈ ptrRegs, r ∈ ptrRegs := fun _ g => g
  refine ⟨t,7,le_rfl,(run.trans su).trans sz,rfl,((ru.mono (by decide)).trans rz sub sub).trans rt sub sub,fun _ => rfl,rfl,?_,?_⟩
  · have closed : Closed (row91 l) c i := by
      unfold Closed
      by_cases hp : (row91 l).pad i
      · exact Or.inl ⟨hp, early.2.1⟩
      · exact Or.inr (early.2.2 hp)
    have bits := (b.pairs i early.1).bits closed
    have z6 : z.getReg .x6 = u.getReg .x6 := rfl
    change z.getReg .x6 ||| z.getMem (z.getReg .x10 + 18446744073709551608#64) = _
    have mem : ∀ q, z.getMem q = s.getMem q := fun _ => rfl
    rw [addr,mem,bits,z6,u6,BitVec.or_comm _ (packHdr0 ..),BitVec.or_assoc,upper_step,
      siblings,if_neg plain]
    exact packHdr0_or_hiMask _ _ _ _ _ _ ((hiMaskOf_lt_pow _).trans_le (by exact show 2^3 ≤ 2^24 by decide))
  · rw [if_neg plain]
    have z17 : z.getReg .x17 = pointer l c (n+1) := (ru .x17 (by decide)).trans src
    rw [← dec,← z17]; rfl

theorem tail_payload (l : Fin 4) {c tree : Nat} {s : MachineState} {v : S54F.Table}
    (b : Buffers l tree c v s) (st : Nat) :
    let a := sourceAt (row91 l) c st
    s.getMem (BitVec.ofNat 64 (a+8)) = BitVec.ofNat 64 tree ∧
    ∀ j < 4, s.getMem (BitVec.ofNat 64 (a+32+8*j)) = nodesPayloadWord (siblings (row91 l) v c st) j := by
  dsimp only [sourceAt,siblings]
  split
  next h =>
    refine ⟨b.treeWord,?_⟩
    intro j hj
    exact (b.zeros h j hj).trans (by interval_cases j <;> rfl)
  next h =>
    let i := (row91 l).ix c st
    have e := (row91 l).earlier (c := c) (by omega) ((row91 l).top c-1-st)
    change i < (row91 l).m+3 ∧ (row91 l).left i < c ∧ (¬ (row91 l).pad i → (row91 l).left i+1 < c) at e
    have p := b.pairs i e.1
    obtain ⟨u0,u1⟩ := p.fst e.2.1
    obtain ⟨w0,w1⟩ := p.snd (or_iff_not_imp_left.mpr e.2.2)
    refine ⟨p.treeWord,?_⟩
    intro j hj
    interval_cases j
    exacts [u0,u1,w0,w1]

theorem walk_query (l : Fin 4) {tree lf c st : Nat} {s : MachineState} {v : S54F.Table} {x : Node}
    (hlo : lf < 1024) (x10 : s.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 l) c st))
    (x11 : s.getReg .x11 = 64#64)
    (w0 : s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st)) =
      packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)))
    (w1 : s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st+8)) = BitVec.ofNat 64 tree)
    (w2 : s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st+16)) = nodeLo0 x)
    (w3 : s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st+24)) = nodeLo1 x)
    (tail : ∀ j < 4, s.getMem (BitVec.ofNat 64 (sourceAt (row91 l) c st+32+8*j)) =
      nodesPayloadWord (siblings (row91 l) v c st) j) :
    hashInput s = (row91 l).query (address tree lf) v c st x := by
  have eq : (row91 l).query (address tree lf) v c st x =
      wireCircuit 1 (by decide) KIND_F_HT l (address tree lf).tree.val lf c st (x :: siblings (row91 l) v c st) := by
    have hl : (address tree lf).leaf.val = lf := Nat.mod_eq_of_lt (by omega)
    rw [S54F.Row.query,hl,siblings]; split <;> rfl
  have ht : BitVec.ofNat 64 (address tree lf).tree.val = BitVec.ofNat 64 tree := by
    change BitVec.ofNat 64 (tree % 2^64) = _
    exact BitVec.eq_of_toNat_eq (by simp)
  have bd := sourceBounds (row91 l) c st
  rw [eq,wireCircuit]
  apply hashInput_eq_mkQuery s _ 1 le_rfl _ x10 x11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact bd.1)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  rw [← ht] at w1
  intro j hj
  rw [bv_ofNat_add]
  change j < 8 at hj
  interval_cases j
  · exact w0
  · exact w1
  · exact w2
  · exact w3
  · exact tail 0 (by decide)
  · exact tail 1 (by decide)
  · exact tail 2 (by decide)
  · exact tail 3 (by decide)


theorem walk_step (l : Fin 4) {c st n tree lf : Nat} {s : MachineState} {v : S54F.Table} {x : Node}
    (hlo : lf < 1024) (hc : c < (row91 l).size) (height : st + (n+1) = (row91 l).top c)
    (b : Buffers l tree c v s) (h : WalkAt l lf c st (n+1) x s) :
    SimRun verifyImage s (hQuery ((row91 l).query (address tree lf) v c st x)) 23
      (fun t ans k => WalkAt l lf c (st+1) n (chainNodeOf ans) t ∧ WalkFrame l c s t ∧ Cost k 25 1) := by
  obtain ⟨u,j,hj,su,pu,ru,mu,u10,u6,u17⟩ := walk_prepare l hc height b h
  have bd := sourceBounds (row91 l) c st
  obtain ⟨w,sw,pw,rw,mw,w0,w2,w3⟩ := walk_store pu (by omega) bd.1 u10 u6 (nrKeep h.regs ru (by decide))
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
  have hf : fetch verifyImage w = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_fold 83 0x00000073#32 rfl w pw).trans decode_ecall
  have hv := hashArgumentsValid_of w _ ADDR_HOUT 1 w10 w11 w12 le_rfl
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact bd.1)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hh := SimRun.of_hash hf ((rw .x5).trans ((ru _ (by decide)).trans h.x5)) hv hq
  refine ((SimRun.steps_then (su.trans sw) hh).then_steps_var (M := 12) ?_).conseq
    (by omega) (fun _ _ _ e _ => e)
  rintro _ ans _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  let z := writeHash w ans
  have pz : z.pc = foldPC 84 := by
    rw [show z = writeHash w ans by rfl,writeHash_pc,pw,nextPC]
  have out : HoutAt z ans := by
    have hw := writeHash_getMem_words w ans
    rw [w12] at hw
    intro i hi
    interval_cases i
    exacts [hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
  have rz (r : Reg) : z.getReg r = u.getReg r := (writeHash_getReg _ _ _).trans (rw r)
  have rs : RegsPreserved ptrRegs s z := fun r hr => (rz r).trans (ru r hr)
  obtain ⟨t,run,pt,node,t13,t16,rt,mt⟩ := walk_post l hc (by omega) pz
    ((rs _ (by decide)).trans h.x12) ((rs _ (by decide)).trans h.x13)
    ((rs _ (by decide)).trans h.x16) ((rs _ (by decide)).trans h.x25)
    ((rs _ (by decide)).trans h.x27) out
  have regs : RegsPreserved walkRegs s t := rs.trans rt (by decide) (by decide)
  refine ⟨_,_,_,le_rfl,run,⟨pt,node,(regs _ (by decide)).trans h.x5,(regs _ (by decide)).trans h.x11,
    (regs _ (by decide)).trans h.x12,t13,t16,(regs _ (by decide)).trans h.x25,
    (regs _ (by decide)).trans h.x27,?_⟩,⟨regs,?_⟩,?_⟩
  · split
    next plain =>
      rw [if_pos plain] at u17
      refine ⟨(rt _ (by decide)).trans ((rz _).trans (u10.trans (by rw [sourceAt,if_pos plain]))),
        (rt _ (by decide)).trans ((rz _).trans u17)⟩
    next plain =>
      rw [if_neg plain] at u17
      exact (rt _ (by decide)).trans ((rz _).trans u17)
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
    simp only [Cost, ExecCost.add, one]
    omega

/-- The suffix walk retains the whole S54F trace in the model. The registers need only its top. -/
theorem walk_run (l : Fin 4) {c tree lf : Nat} {v : S54F.Table} (hlo : lf < 1024)
    (hc : c < (row91 l).size) (n st : Nat) (height : st + n = (row91 l).top c)
    {s : MachineState} {x : Node} (b : Buffers l tree c v s)
    (h : WalkAt l lf c st n x s) :
    SimRun verifyImage s ((row91 l).walkM (address tree lf) v c n st x) (23*n)
      (fun t w k => t.pc = foldPC 96 ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧ Cost k (25*n) n) := by
  induction n generalizing st s x with
  | zero =>
    rw [S54F.Row.walkM,Nat.mul_zero]
    exact simPure _ (Steps.refl s) ⟨by simpa [loopPC] using h.pc,h.regs,⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩,
      costMono (costSteps _ _) (by omega) le_rfl⟩
  | succ n ih =>
    rw [S54F.Row.walkM]
    refine ((walk_step l hlo hc height b h).bind (fun t a _ ht _ =>
      simMapBind (ih (st+1) (by omega) (b.keep ht.2.1.2) ht.1)
        (fun w i => if i = st then x else w i))).conseq (by omega) ?_
    rintro u _ k ⟨t,a,k1,k2,⟨_,f1,c1⟩,_,⟨w,⟨pu,nu,f2,c2⟩,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    exact ⟨pu,nu,f1.trans f2,costMono (costAdd c1 c2) (by omega) (by omega)⟩

theorem validDigit (l : Fin 4) {ds : List Nat} (ok : WotsOK l ds)
    {c : Nat} (hc : c < (row91 l).size) :
    ds.getD c 0 ≤ (row91 l).top c ∧ (row91 l).top c < 54 := by
  have d := ((wotsOK_iff l ds).mp ok).2.1 c hc
  have width := (htL_le _ l.isLt).2.2.1
  change ds.getD c 0 < (row91 l).width c at d
  unfold S54F.Row.top
  refine ⟨by omega,?_⟩
  unfold S54F.Row.width
  change htW l - _ - 1 < 54
  omega


theorem pair_slots (r : S54F.Row) {c i : Nat} (hi : i < r.m+3) :
    (r.left i = c ↔ c < r.plain+6 ∧ pairIndex r c = i ∧ memberIndex r c = 0) ∧
    (¬r.pad i → (r.left i+1 = c ↔ c < r.plain+6 ∧ pairIndex r c = i ∧ memberIndex r c = 1)) ∧
    (c < r.plain+6 → pairIndex r c = i → memberIndex r c = 1 → ¬r.pad i) := by
  have := r.shape.1
  unfold S54F.Row.left S54F.Row.pad pairIndex memberIndex
  split_ifs <;> omega


theorem root_prefix (r : S54F.Row) (v : S54F.Table) (w : Nat → Node) {c : Nat}
    (lo : r.plain+6 ≤ c) (hc : c < r.size) :
    let j := c - (r.plain+6)
    (r.roots (Function.update v c w)).take (j+1) = (r.roots v).take j ++ [w (r.top c)] := by
  unfold S54F.Row.size at hc
  rcases (show c = r.plain+6 ∨ c = r.plain+7 ∨ c = r.plain+8 by omega) with rfl|rfl|rfl <;>
    simp [S54F.Row.roots,S54F.Row.endAt,Function.update_apply]

private theorem next_high (xs : List Node) (x : Node) (len : xs.length ≤ 2) :
    (BitVec.ofNat 64 (hiMaskOf xs) <<< 40) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< (40+xs.length)) =
      BitVec.ofNat 64 (hiMaskOf (xs++[x])) <<< 40 := by
  have app : hiMaskOf (xs++[x]) = hiMaskOf xs + 2^xs.length * nodeHiBit x := by
    simp [hiMaskOf,List.zipIdx_append]; ring
  have hm := hiMaskOf_lt_pow xs
  have hx := nodeHiBit_lt2 x
  rw [app]
  generalize hiMaskOf xs = m at *
  generalize nodeHiBit x = b at *
  generalize xs.length = k at *
  interval_cases k <;> (have hm4 : m < 4 := lt_of_lt_of_le hm (by decide)) <;> interval_cases m <;> try contradiction
  all_goals interval_cases b <;> decide


/-! ### Chain head: node, digit, table pointer; header -/

shrincs_block loadStep := symRun {} (foldPiece 52 6) (foldPC 52) 6
shrincs_block tableStep := symRun {} (foldPiece 58 3) (foldPC 58) 3
shrincs_block selStep := symRun {} (foldPiece 61 1) (foldPC 61) 1
shrincs_block headerStep := symRun {} (foldPiece 62 11) (foldPC 62) 11

abbrev headRegs : List Reg := [.x16,.x17,.x23,.x28,.x29,.x30]

theorem chain_head (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s : MachineState} {ds : List Nat} {v : S54F.Table}
    (ok : WotsOK l ds) (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s) :
    ∃ t k, k ≤ 10 ∧ Steps verifyImage s k k t ∧
      t.pc = (if ds.getD c 0 = 0 then foldPC 96 else foldPC 62) ∧
      NodeRegs t .x28 .x29 .x30 (sent p l c) ∧ t.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) ∧
      t.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1)) ∧
      (if c < (row91 l).plain then t.getReg .x17 = 0#64 else t.getReg .x17 = pointer l c (ds.getD c 0)) ∧
      RegsPreserved headRegs s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have cL : c < htL l := hc.trans_eq (row91 l).shape.2.1
  have len := htL_le _ l.isLt
  have cnt := validDigit l ok hc
  have ix : 1+htChainOff l+c < 133 := by omega
  have shape := (row91 l).shape
  have node := V.node h.fr _ _ (V.sig.chains _ ix)
    (by unfold slotA Saf; omega) (by unfold slotA Saf; omega) (by unfold slotA Saf; omega)
  have dig := h.dig c cL
  have x21 := h.loop.x21
  have x20 := h.loop.x20
  have a8 : BitVec.ofNat 64 (slotA (1+htChainOff l+c)) + 8#64 = BitVec.ofNat 64 (slotA (1+htChainOff l+c) + 8) := bv_ofNat_add _ _
  have a16 : BitVec.ofNat 64 (slotA (1+htChainOff l+c)) + 16#64 = BitVec.ofNat 64 (slotA (1+htChainOff l+c) + 16) := bv_ofNat_add _ _
  have d20 : ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c) = BitVec.ofNat 64 (0x1260 + 8*c) := by
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
  have pc : s.pc = foldPC 52 := by rw [h.pc, chainIndex, if_pos hc]
  have run := piece_run loadStep (by decide) s pc (by
    simp only [Result.obligs, loadStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x21, x20, d20, a8, a16,
      BitVec.add_zero]
    repeat' first | constructor | exact ofNat_valid (by unfold slotA; omega) (by unfold slotA; omega) | exact ofNat_valid (by omega) (by omega))
  let u := loadStep.res.toState s
  have ru : RegsPreserved [.x16,.x17,.x28,.x29,.x30] s u := SymState.regsPreserved rfl s _
  have nd : NodeRegs u .x28 .x29 .x30 (sent p l c) := by
    refine ⟨?_,?_,?_⟩ <;> simp only [u, Result.toState_getReg, loadStep.res, RegFile.get, RegFile.set, E.eval,
      Addr.toE_eval, Addr.eval, BinOp.eval, BitVec.add_zero, x21, a8, a16, sent]
    exacts [node.1, node.2.1, node.2.2]
  have u16 : u.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := by
    simp only [u, Result.toState_getReg, loadStep.res, RegFile.get, RegFile.set, E.eval,
      Addr.toE_eval, Addr.eval, BitVec.add_zero, x20]
    exact dig
  have u17 : u.getReg .x17 = 0#64 := by
    simp only [u, Result.toState_getReg, loadStep.res, RegFile.get, RegFile.set, E.eval]
  have bnd : (row91 l).plain < 2^64 := by omega
  have upc : u.pc = if c < (row91 l).plain then foldPC 61 else foldPC 58 := by
    have cmp : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 (row91 l).plain) = decide (c < (row91 l).plain) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2^64 by omega), bv_ofNat_toNat_of_lt bnd]
    simp only [u, Result.toState_pc, loadStep.res, E.eval, CmpOp.eval, RegFile.get, h.loop.x14, h.loop.x26, cmp]
    by_cases plain : c < (row91 l).plain
    · rw [if_pos plain]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
    · rw [if_neg plain]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
  -- the table step
  have mid : ∃ w k, k ≤ 3 ∧ Steps verifyImage u k k w ∧ w.pc = foldPC 61 ∧
      RegsPreserved [.x17,.x23] u w ∧ (∀ a, w.getMem a = u.getMem a) ∧
      w.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1)) ∧
      (if c < (row91 l).plain then w.getReg .x17 = 0#64 else w.getReg .x17 = pointer l c (ds.getD c 0)) := by
    by_cases plain : c < (row91 l).plain
    · rw [if_pos plain] at upc
      refine ⟨u, 0, by decide, Steps.refl u, upc, RegsPreserved.refl _ _, fun _ => rfl, ?_, by rw [if_pos plain]; exact u17⟩
      rw [(ru .x23 (by decide)).trans h.loop.x23, cursor23, cursor23,
        show c - (row91 l).plain = 0 by omega, show c + 1 - (row91 l).plain = 0 by omega]
    · rw [if_neg plain] at upc
      have st := piece_run tableStep (by decide) u upc trivial
      refine ⟨_, 3, le_rfl, st, rfl, SymState.regsPreserved rfl _ _, fun _ => rfl, ?_, ?_⟩
      · simp only [Result.toState_getReg, tableStep.res, RegFile.get, RegFile.set, E.eval, BinOp.eval]
        rw [(ru .x23 (by decide)).trans h.loop.x23, (ru .x31 (by decide)).trans h.loop.x31, bv_ofNat_add,
          cursor23, cursor23, show c + 1 - (row91 l).plain = (c - (row91 l).plain) + 1 by omega]
        congr 1; ring
      · rw [if_neg plain]
        simp only [Result.toState_getReg, tableStep.res, RegFile.get, RegFile.set, E.eval, BinOp.eval,
          BitVec.reduceToNat, Nat.reduceMod]
        rw [u16, (ru .x23 (by decide)).trans h.loop.x23, bv_shl_ofNat_eq _ 2 (by decide) (by omega), bv_ofNat_add,
          pointer, tabOffset, cursor23]
        congr 1; omega
  obtain ⟨w, k, hk, sw, pw, rw, mw, w23, w17⟩ := mid
  have ss := piece_run selStep (by decide) w pw trivial
  let t := selStep.res.toState w
  have w16 : w.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := (rw .x16 (by decide)).trans u16
  have pt : t.pc = if ds.getD c 0 = 0 then foldPC 96 else foldPC 62 := by
    by_cases z : ds.getD c 0 = 0
    · rw [if_pos z]
      simp only [t, Result.toState_pc, selStep.res, E.eval, CmpOp.eval, RegFile.get, w16, z]; rfl
    · rw [if_neg z]
      have : BitVec.ofNat 64 (ds.getD c 0) ≠ 0#64 := by
        rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl]; exact ofNat_ne (by omega) (by decide) z
      simp only [t, Result.toState_pc, selStep.res, E.eval, CmpOp.eval, RegFile.get, w16]
      split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
  have rt : RegsPreserved [] w t := SymState.regsPreserved rfl _ _
  refine ⟨t, 6 + k + 1, by omega, (run.trans sw).trans ss, pt, nrKeep (nrKeep nd rw (by decide)) rt (by decide),
    (rt _ (by simp)).trans w16, (rt _ (by simp)).trans w23, ?_,
    (ru.trans rw (c := headRegs) (by decide) (by decide)).trans rt (by decide) (by decide), fun a => (mw a).trans rfl⟩
  split
  next plain => rw [if_pos plain] at w17; exact (rt _ (by simp)).trans w17
  next plain => rw [if_neg plain] at w17; exact (rt _ (by simp)).trans w17

/- The width and cut are descriptor words 4 and 7. SLTU subtracts one
from the top precisely when the current chain is below the cut. -/
set_option maxHeartbeats 1600000 in
private theorem setup_top (l : Fin 4) (c : Nat) (hc : c < 22) :
    BitVec.ofNat 64 (htW l) + 18446744073709551615#64 -
      (if (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 (htCut l)) then (1 : Word) else 0) =
      BitVec.ofNat 64 ((row91 l).top c) := by
  fin_cases l <;> interval_cases c <;> decide

theorem chain_header (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s u : MachineState} {ds : List Nat} {v : S54F.Table}
    (hlo : lf < 1024) (ok : WotsOK l ds) (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) (nz : ds.getD c 0 ≠ 0)
    (pc : u.pc = foldPC 62)
    (node : NodeRegs u .x28 .x29 .x30 (sent p l c))
    (x16 : u.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0))
    (x17 : if c < (row91 l).plain then u.getReg .x17 = 0#64 else u.getReg .x17 = pointer l c (ds.getD c 0))
    (ru : RegsPreserved headRegs s u) (mu : ∀ a, u.getMem a = s.getMem a) :
    ∃ t, Steps verifyImage u 11 11 t ∧
      WalkAt l lf c ((row91 l).start (fun i => ds.getD i 0) c) (ds.getD c 0) (sent p l c) t ∧
      RegsPreserved [.x6,.x7,.x10,.x13] u t ∧ ∀ q, t.getMem q = u.getMem q := by
  have len := htL_le _ l.isLt
  have cl : c < htL l := hc.trans_eq (row91 l).shape.2.1
  have cnt := validDigit l ok hc
  have x9 := (ru .x9 (by decide)).trans h.lr.x9
  have addr4 : u.getReg .x9 + 32#64 = BitVec.ofNat 64 (0xfffa70+128*l.val+8*4) := by
    rw [x9]; exact bv_ofNat_add _ 32
  have addr7 : u.getReg .x9 + 56#64 = BitVec.ofNat 64 (0xfffa70+128*l.val+8*7) := by
    rw [x9]; exact bv_ofNat_add _ 56
  have width : u.getMem (u.getReg .x9 + 32#64) = BitVec.ofNat 64 (htW l) := by
    rw [addr4,mu]; exact V.row h.fr l.isLt 4 (by decide)
  have cut : u.getMem (u.getReg .x9 + 56#64) = BitVec.ofNat 64 (htCut l) := by
    rw [addr7,mu]; exact V.row h.fr l.isLt 7 (by decide)
  have start := piece_run headerStep (by decide) u pc (by
    simp only [Result.obligs,headerStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      addr4,addr7,and_true]
    exact ⟨ofNat_valid (by omega) (by omega),ofNat_valid (by omega) (by omega)⟩)
  let w := headerStep.res.toState u
  have x14 : u.getReg .x14 = BitVec.ofNat 64 c := (ru .x14 (by decide)).trans h.loop.x14
  have header : w.getReg .x13 =
      packHdr0 0 KIND_F_HT l lf c ((row91 l).start (fun i => ds.getD i 0) c) 0 := by
    have x24 := (ru .x24 (by decide)).trans h.x24
    have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr
    change ((u.getReg .x14 <<< (28 : Nat)) ||| u.getReg .x24) |||
      ((u.getMem (u.getReg .x9 + 32#64) + 18446744073709551615#64 -
      (if (u.getReg .x14).ult (u.getMem (u.getReg .x9 + 56#64)) then (1 : Word) else 0) -
        u.getReg .x16) <<< (33 : Nat)) = _
    rw [width,cut,x14,x24,baseHdr,hdr,setup_top l c (by omega),x16,bv_ofNat_sub cnt.1 (by omega)]
    exact packHdr0_or_step _ _ _ _ _ (by omega)
  have rw' : RegsPreserved [.x6,.x7,.x10,.x13] u w := SymState.regsPreserved rfl u _
  have rs (r : Reg) (h1 : r ∉ [.x6,.x7,.x10,.x13]) (h2 : r ∉ headRegs) : w.getReg r = s.getReg r :=
    (rw' r h1).trans (ru r h2)
  refine ⟨w,start,⟨by rw [loopPC,if_neg nz]; rfl,
    nrKeep node rw' (by decide),(rs .x5 (by decide) (by decide)).trans h.x5,
    (rs .x11 (by decide) (by decide)).trans h.x11,(rs .x12 (by decide) (by decide)).trans h.x12,
    header,(rw' .x16 (by decide)).trans x16,
    (rs .x25 (by decide) (by decide)).trans h.x25,(rs .x27 (by decide) (by decide)).trans h.x27,?_⟩,rw',fun q => rfl⟩
  split
  next plain =>
    rw [if_pos plain] at x17
    exact ⟨rfl, (rw' .x17 (by decide)).trans x17⟩
  next plain =>
    rw [if_neg plain] at x17
    exact (rw' .x17 (by decide)).trans x17

/-! ### Saving the end of a chain and moving to the next one -/

def slotAddr (l : Fin 4) (c : Nat) := blockOf l c + 24 + 16 * slotOf l c
abbrev closes (l : Fin 4) (c : Nat) : Prop :=
  c < (row91 l).plain+6 ∧ (c+1 = (row91 l).plain ∨ memberIndex (row91 l) c = 1)

/-- Facts about chain `c` that fix the path through the save code; checked for every chain. -/
abbrev CtlFacts (l : Fin 4) (c : Nat) : Prop :=
  (blockOf l c % 8 = 0 ∧ 0xff8 ≤ blockOf l c ∧ blockOf l c + 72 ≤ 0x38d0) ∧
  slotOf l c < 3 ∧
  (0x2000 ≤ blockOf l c ↔ c < (row91 l).plain+6) ∧
  (closes l c ↔ (c < (row91 l).plain+6 ∧ (c+1 = (row91 l).plain ∨ slotOf l c + 1 = 3))) ∧
  ((row91 l).plain+6 ≤ c → c + 1 ≠ (row91 l).plain) ∧
  (¬ closes l c → blockOf l (c+1) = blockOf l c ∧ slotOf l (c+1) = slotOf l c + 1 ∧
     (c + 1 < (row91 l).size ↔ (slotOf l c + 1 ≠ 3 ∨ c < (row91 l).plain + 6)) ∧
     (c < (row91 l).plain+6 → memberIndex (row91 l) c = 0 ∧ memberIndex (row91 l) (c+1) = 1 ∧
        c + 1 < (row91 l).plain+6)) ∧
  (closes l c → c + 1 < (row91 l).size ∧
     (c + 1 = (row91 l).plain+6 → blockOf l (c+1) = 0xff8 ∧ slotOf l (c+1) = 0) ∧
     (c + 1 ≠ (row91 l).plain+6 → blockOf l (c+1) = blockOf l c + 72 ∧ slotOf l (c+1) = 1 ∧
        memberIndex (row91 l) (c+1) = 0 ∧ c + 1 < (row91 l).plain+6))

set_option maxHeartbeats 1600000 in
theorem ctl_facts (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) : CtlFacts l c := by
  have hs : (row91 l).size ≤ 22 := by fin_cases l <;> decide
  have h22 : c < 22 := by omega
  fin_cases l <;> interval_cases c <;> first
    | exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | (exfalso; revert hc; decide)

shrincs_block ctl1 := symRun {} (foldPiece 96 12) (foldPC 96) 12
shrincs_block ctl2 := symRun {} (foldPiece 108 2) (foldPC 108) 2
shrincs_block ctl3 := symRun {} (foldPiece 110 2) (foldPC 110) 2
shrincs_block ctl4 := symRun {} (foldPiece 112 4) (foldPC 112) 4
shrincs_block ctl5 := symRun {} (foldPiece 116 4) (foldPC 116) 4
shrincs_block ctlInit := symRun {} (foldPiece 50 2) (foldPC 50) 2

abbrev ctlRegs : List Reg := [.x1,.x6,.x7,.x14,.x15,.x20,.x21,.x22]

private theorem shift_amt {j : Nat} (hj : j < 3) : (BitVec.ofNat 64 j + 40#64).toNat % 64 = 40 + j := by
  interval_cases j <;> rfl

private theorem bv_eq_iff {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this,
   fun h => h ▸ rfl⟩

def CtlPost (l : Fin 4) (c : Nat) (u t : MachineState) : Prop :=
  let acc := u.getReg .x1 ||| (u.getReg .x30 <<< (40 + slotOf l c))
  t.pc = foldPC (chainIndex l (c+1)) ∧ RegsPreserved ctlRegs u t ∧
  t.getReg .x14 = BitVec.ofNat 64 (c+1) ∧ t.getReg .x15 = BitVec.ofNat 64 (blockOf l (c+1)) ∧
  t.getReg .x22 = BitVec.ofNat 64 (slotOf l (c+1)) ∧
  t.getReg .x20 = u.getReg .x20 + 8#64 ∧ t.getReg .x21 = u.getReg .x21 + 32#64 ∧
  t.getReg .x1 = (if closes l c then (if c + 1 = (row91 l).plain+6 then u.getReg .x24 else 0#64) else acc) ∧
  ∀ a : Word, t.getMem a = if a = BitVec.ofNat 64 (slotAddr l c) then u.getReg .x28
    else if a = BitVec.ofNat 64 (slotAddr l c + 8) then u.getReg .x29
    else if closes l c ∧ a = BitVec.ofNat 64 (blockOf l c) then acc else u.getMem a

set_option maxHeartbeats 1600000 in
theorem ctl_run (l : Fin 4) {c : Nat} (hc : c < (row91 l).size) {u : MachineState} (pc : u.pc = foldPC 96)
    (x12 : u.getReg .x12 = ADDR_HOUT)
    (x14 : u.getReg .x14 = BitVec.ofNat 64 c) (x15 : u.getReg .x15 = BitVec.ofNat 64 (blockOf l c))
    (x22 : u.getReg .x22 = BitVec.ofNat 64 (slotOf l c)) (x26 : u.getReg .x26 = BitVec.ofNat 64 (row91 l).plain) :
    ∃ t k, k ≤ 27 ∧ Steps verifyImage u k k t ∧ CtlPost l c u t := by
  obtain ⟨⟨b8, blo, bhi⟩, sl, pr, ci, rnp, on, cn⟩ := ctl_facts l c hc
  have shape := (row91 l).shape.1
  have hs : (row91 l).size ≤ 22 := by fin_cases l <;> decide
  have sa : BitVec.ofNat 64 (slotOf l c) <<< 4 + BitVec.ofNat 64 (blockOf l c) = BitVec.ofNat 64 (blockOf l c + 16 * slotOf l c) := by
    rw [bv_shl_ofNat_eq _ 4 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  have s24 : BitVec.ofNat 64 (blockOf l c + 16 * slotOf l c) + 24#64 = BitVec.ofNat 64 (slotAddr l c) := by
    rw [bv_ofNat_add]; unfold slotAddr; congr 1; omega
  have s32 : BitVec.ofNat 64 (blockOf l c + 16 * slotOf l c) + 32#64 = BitVec.ofNat 64 (slotAddr l c + 8) := by
    rw [bv_ofNat_add]; unfold slotAddr; congr 1; omega
  have run1 := piece_run ctl1 (by decide) u pc (by
    simp only [Result.obligs, ctl1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x15, x22,
      BitVec.reduceToNat, Nat.reduceMod, sa, s24, s32]
    refine ⟨ofNat_valid ?_ ?_, ofNat_valid ?_ ?_⟩ <;> unfold slotAddr <;> omega)
  let u1 := ctl1.res.toState u
  let acc := u.getReg .x1 ||| (u.getReg .x30 <<< (40 + slotOf l c))
  have r1 : RegsPreserved ctlRegs u u1 := SymState.regsPreserved rfl _ _
  have e14 : u1.getReg .x14 = BitVec.ofNat 64 (c+1) := by
    simp only [u1, Result.toState_getReg, ctl1.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, x14]
    exact bv_ofNat_add _ _
  have e15 : u1.getReg .x15 = BitVec.ofNat 64 (blockOf l c) := by
    simp only [u1, Result.toState_getReg, ctl1.res, RegFile.get, RegFile.set, E.eval, x15]
  have e22 : u1.getReg .x22 = BitVec.ofNat 64 (slotOf l c + 1) := by
    simp only [u1, Result.toState_getReg, ctl1.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, x22]
    exact bv_ofNat_add _ _
  have e20 : u1.getReg .x20 = u.getReg .x20 + 8#64 := by
    simp only [u1, Result.toState_getReg, ctl1.res, RegFile.get, RegFile.set, E.eval, BinOp.eval]
  have e21 : u1.getReg .x21 = u.getReg .x21 + 32#64 := by
    simp only [u1, Result.toState_getReg, ctl1.res, RegFile.get, RegFile.set, E.eval, BinOp.eval]
  have e1 : u1.getReg .x1 = acc := by
    simp only [u1, acc, Result.toState_getReg, ctl1.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, x22,
      shift_amt sl]
  have e26 : u1.getReg .x26 = BitVec.ofNat 64 (row91 l).plain := (r1 .x26 (by decide)).trans x26
  have em (a : Word) : u1.getMem a = if a = BitVec.ofNat 64 (slotAddr l c) then u.getReg .x28
      else if a = BitVec.ofNat 64 (slotAddr l c + 8) then u.getReg .x29 else u.getMem a := by
    simp only [u1, Result.toState_getMem, ctl1.res, memEval, Addr.eval, E.eval, BinOp.eval, x15, x22,
      BitVec.reduceToNat, Nat.reduceMod, sa, s24, s32]
    have nes : BitVec.ofNat 64 (slotAddr l c + 8) ≠ BitVec.ofNat 64 (slotAddr l c) :=
      ofNat_ne (by unfold slotAddr; omega) (by unfold slotAddr; omega) (by omega)
    by_cases h1 : a = BitVec.ofNat 64 (slotAddr l c + 8)
    · subst h1; simp [nes]
    · simp [h1]
  have bs (a : Nat) (h : a = slotAddr l c ∨ a = slotAddr l c + 8) :
      BitVec.ofNat 64 (blockOf l c) ≠ BitVec.ofNat 64 a :=
    ofNat_ne (by omega) (by unfold slotAddr at h; omega) (by unfold slotAddr at h; omega)
  have post_of : ∀ t : MachineState, t.pc = foldPC (chainIndex l (c+1)) →
      (∀ r, r ∉ [.x1,.x6,.x7,.x15,.x22] → t.getReg r = u1.getReg r) →
      t.getReg .x15 = BitVec.ofNat 64 (blockOf l (c+1)) → t.getReg .x22 = BitVec.ofNat 64 (slotOf l (c+1)) →
      t.getReg .x1 = (if closes l c then (if c + 1 = (row91 l).plain+6 then u.getReg .x24 else 0#64) else acc) →
      (∀ a, t.getMem a = if closes l c ∧ a = BitVec.ofNat 64 (blockOf l c) then acc else u1.getMem a) →
      CtlPost l c u t := by
    intro t pt rt t15 t22 t1 tm
    have sub : ([.x1,.x6,.x7,.x15,.x22] : List Reg) ⊆ ctlRegs := by decide
    refine ⟨pt, fun r hr => (rt r (fun hm => hr (sub hm))).trans (r1 r hr), (rt .x14 (by decide)).trans e14,
      t15, t22, (rt .x20 (by decide)).trans e20, (rt .x21 (by decide)).trans e21, t1, fun a => ?_⟩
    rw [tm, em]
    by_cases h0 : a = BitVec.ofNat 64 (slotAddr l c)
    · rw [if_pos h0, if_neg (fun h => bs _ (Or.inl rfl) (h.2.symm.trans h0)), if_pos h0]
    by_cases h8 : a = BitVec.ofNat 64 (slotAddr l c + 8)
    · rw [if_neg h0, if_pos h8, if_neg (fun h => bs _ (Or.inr rfl) (h.2.symm.trans h8)), if_neg h0, if_pos h8]
    rw [if_neg h0, if_neg h8, if_neg h0, if_neg h8]
  have p1 : u1.pc = if c + 1 = (row91 l).plain then foldPC 110 else foldPC 108 := by
    simp only [u1, Result.toState_pc, ctl1.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, RegFile.set,
      x14, x26, bv_ofNat_add]
    by_cases h : c + 1 = (row91 l).plain
    · rw [if_pos h, h]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
    · have : BitVec.ofNat 64 (c+1) ≠ BitVec.ofNat 64 (row91 l).plain := fun e => h ((bv_eq_iff (by omega) (by omega)).mp e)
      rw [if_neg h]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
  -- the block is full: either the three roots are done, or store the high bits and open the next block
  have full : ∀ f k, Steps verifyImage u k k f → f.pc = foldPC 110 → k ≤ 14 →
      (∀ r, r ≠ .x7 → f.getReg r = u1.getReg r) → (∀ a, f.getMem a = u1.getMem a) →
      (closes l c ↔ c < (row91 l).plain+6) → (¬ closes l c → slotOf l c + 1 = 3) →
      ∃ t k, k ≤ 27 ∧ Steps verifyImage u k k t ∧ CtlPost l c u t := by
    intro f k sf pf hk ef mf cc nc
    have run3 := piece_run ctl3 (by decide) f pf trivial
    let f3 := ctl3.res.toState f
    have r3 : RegsPreserved [.x7] f f3 := SymState.regsPreserved rfl _ _
    have f3r (r : Reg) (h : r ≠ .x7) : f3.getReg r = u1.getReg r := (r3 r (by simpa using h)).trans (ef r h)
    have p3 : f3.pc = if c < (row91 l).plain+6 then foldPC 112 else foldPC 120 := by
      simp only [f3, Result.toState_pc, ctl3.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, RegFile.set,
        (ef .x15 (by decide)).trans e15, BitVec.reduceToNat, Nat.reduceMod]
      have hb : (BitVec.ofNat 64 (blockOf l c) >>> 13) = BitVec.ofNat 64 (blockOf l c / 2^13) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (by omega)]
      rw [hb]
      by_cases h : c < (row91 l).plain+6
      · have : BitVec.ofNat 64 (blockOf l c / 2^13) ≠ 0#64 := by
          rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl]
          exact ofNat_ne (by omega) (by decide) (by have := pr.mpr h; omega)
        rw [if_pos h]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
      · have : blockOf l c / 2^13 = 0 := by have := mt pr.mp h; omega
        rw [if_neg h, this]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
    by_cases pair : c < (row91 l).plain+6
    · rw [if_pos pair] at p3
      have cl := cc.mpr pair
      obtain ⟨nx, tr, ntr⟩ := cn cl
      have f15 : f3.getReg .x15 = BitVec.ofNat 64 (blockOf l c) := (f3r .x15 (by decide)).trans e15
      have run4 := piece_run ctl4 (by decide) f3 p3 (by
        simp only [Result.obligs, ctl4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, f15, BitVec.add_zero]
        exact ofNat_valid b8 (by omega))
      let f4 := ctl4.res.toState f3
      have r4 : RegsPreserved [.x7,.x15] f3 f4 := SymState.regsPreserved rfl _ _
      have m4 (a : Word) : f4.getMem a = if a = BitVec.ofNat 64 (blockOf l c) then acc else u1.getMem a := by
        simp only [f4, Result.toState_getMem, ctl4.res, memEval, Addr.eval, E.eval, BitVec.add_zero, f15]
        rw [f3r .x1 (by decide), e1]
        by_cases ha : a = BitVec.ofNat 64 (blockOf l c)
        · rw [if_pos ha, if_pos ha]
        · rw [if_neg ha, if_neg ha]; exact mf a
      have mt4 (a : Word) : f4.getMem a = if closes l c ∧ a = BitVec.ofNat 64 (blockOf l c) then acc else u1.getMem a := by
        rw [m4]
        by_cases ha : a = BitVec.ofNat 64 (blockOf l c)
        · rw [if_pos ha, if_pos ⟨cl, ha⟩]
        · rw [if_neg ha, if_neg (fun h => ha h.2)]
      have p4 : f4.pc = if c + 1 = (row91 l).plain+6 then foldPC 116 else foldPC 50 := by
        simp only [f4, Result.toState_pc, ctl4.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, RegFile.set,
          f3r .x14 (by decide), f3r .x26 (by decide), e14, e26, bv_ofNat_add]
        by_cases h : c + 1 = (row91 l).plain+6
        · rw [if_pos h, h]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
        · have : BitVec.ofNat 64 (c+1) ≠ BitVec.ofNat 64 ((row91 l).plain+6) :=
            fun e => h ((bv_eq_iff (by omega) (by omega)).mp e)
          rw [if_neg h]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
      have sub4 : ([.x7,.x15] : List Reg) ⊆ [.x1,.x6,.x7,.x15,.x22] := by decide
      have keep4 (r : Reg) (h : r ∉ [.x1,.x6,.x7,.x15,.x22]) : f4.getReg r = u1.getReg r :=
        (r4 r (fun hm => h (sub4 hm))).trans (f3r r (by rintro rfl; exact h (by decide)))
      have ci' : chainIndex l (c+1) = 52 := by rw [chainIndex, if_pos nx]
      by_cases T : c + 1 = (row91 l).plain+6
      · rw [if_pos T] at p4
        obtain ⟨b1, s1⟩ := tr T
        have run5 := piece_run ctl5 (by decide) f4 p4 trivial
        let t := ctl5.res.toState f4
        have r5 : RegsPreserved [.x1,.x7,.x15,.x22] f4 t := SymState.regsPreserved rfl _ _
        have sub5 : ([.x1,.x7,.x15,.x22] : List Reg) ⊆ [.x1,.x6,.x7,.x15,.x22] := by decide
        refine ⟨t, k + 2 + 4 + 4, by omega, ((sf.trans run3).trans run4).trans run5, post_of t ?_ ?_ ?_ ?_ ?_ ?_⟩
        · rw [ci']; rfl
        · intro r h; exact (r5 r (fun hm => h (sub5 hm))).trans (keep4 r h)
        · rw [b1]
          simp only [t, Result.toState_getReg, ctl5.res, RegFile.get, RegFile.set, E.eval, BinOp.eval]
          rw [keep4 .x12 (by decide), (r1 .x12 (by decide)), x12]; rfl
        · rw [s1]; rfl
        · rw [if_pos cl, if_pos T]
          simp only [t, Result.toState_getReg, ctl5.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, BitVec.add_zero]
          rw [keep4 .x24 (by decide), (r1 .x24 (by decide))]
        · intro a; exact (show t.getMem a = f4.getMem a from rfl).trans (mt4 a)
      · rw [if_neg T] at p4
        obtain ⟨b1, s1, _, _⟩ := ntr T
        have runI := piece_run ctlInit (by decide) f4 p4 trivial
        let t := ctlInit.res.toState f4
        have rI : RegsPreserved [.x1,.x22] f4 t := SymState.regsPreserved rfl _ _
        have subI : ([.x1,.x22] : List Reg) ⊆ [.x1,.x6,.x7,.x15,.x22] := by decide
        refine ⟨t, k + 2 + 4 + 2, by omega, ((sf.trans run3).trans run4).trans runI, post_of t (by rw [ci']; rfl)
          (fun r h => (rI r (fun hm => h (subI hm))).trans (keep4 r h)) ?_ ?_ ?_ (fun a => (show t.getMem a = f4.getMem a from rfl).trans (mt4 a))⟩
        · rw [rI .x15 (by decide)]
          simp only [f4, Result.toState_getReg, ctl4.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, f15]
          rw [b1, bv_ofNat_add]
        · rw [s1]; rfl
        · rw [if_pos cl, if_neg T]; rfl
    · -- the roots are done
      rw [if_neg pair] at p3
      have ncl : ¬ closes l c := fun h => pair (cc.mp h)
      obtain ⟨b1, s1, sz, _⟩ := on ncl
      have last : c + 1 = (row91 l).size := by have := nc ncl; omega
      refine ⟨f3, k + 2, by omega, sf.trans run3, post_of f3 ?_ ?_ ?_ ?_ ?_ ?_⟩
      · rw [p3, chainIndex, if_neg (by omega)]
      · intro r h; exact f3r r (by rintro rfl; exact h (by decide))
      · rw [f3r .x15 (by decide), e15, b1]
      · rw [f3r .x22 (by decide), e22, s1]
      · rw [if_neg ncl, f3r .x1 (by decide), e1]
      · intro a; rw [if_neg (fun h => ncl h.1)]; exact (show f3.getMem a = f.getMem a from rfl).trans (mf a)
  by_cases A : c + 1 = (row91 l).plain
  · rw [if_pos A] at p1
    have cl : closes l c := ⟨by omega, Or.inl A⟩
    exact full u1 12 run1 p1 (by decide) (fun r _ => rfl) (fun a => rfl) ⟨fun h => h.1, fun _ => cl⟩
      (fun h => absurd cl h)
  · rw [if_neg A] at p1
    have run2 := piece_run ctl2 (by decide) u1 p1 trivial
    let u2 := ctl2.res.toState u1
    have r2 : RegsPreserved [.x7] u1 u2 := SymState.regsPreserved rfl _ _
    have p2 : u2.pc = if slotOf l c + 1 = 3 then foldPC 110 else foldPC 52 := by
      simp only [u2, Result.toState_pc, ctl2.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, RegFile.set, e22]
      by_cases h : slotOf l c + 1 = 3
      · rw [if_pos h, h]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
      · have : BitVec.ofNat 64 (slotOf l c + 1) ≠ BitVec.ofNat 64 3 := fun e => h ((bv_eq_iff (by omega) (by omega)).mp e)
        rw [if_neg h]; split <;> first | rfl | (exfalso; simp_all <;> omega) | (exfalso; omega)
    by_cases B : slotOf l c + 1 = 3
    · rw [if_pos B] at p2
      exact full u2 14 (run1.trans run2) p2 (by decide) (fun r h => r2 r (by simpa using h)) (fun a => rfl)
        ⟨fun h => h.1, fun h => ci.mpr ⟨h, Or.inr B⟩⟩ (fun _ => B)
    · rw [if_neg B] at p2
      have ncl : ¬ closes l c := fun h => by have := (ci.mp h).2; omega
      obtain ⟨b1, s1, sz, _⟩ := on ncl
      refine ⟨u2, 14, by decide, run1.trans run2, post_of u2 ?_ ?_ ?_ ?_ ?_ ?_⟩
      · rw [p2, chainIndex, if_pos (sz.mpr (Or.inl B))]
      · intro r h; exact r2 r (fun hm => h ((by decide : ([.x7] : List Reg) ⊆ [.x1,.x6,.x7,.x15,.x22]) hm))
      · rw [r2 .x15 (by decide), e15, b1]
      · rw [r2 .x22 (by decide), e22, s1]
      · rw [if_neg ncl, r2 .x1 (by decide), e1]
      · intro a; rw [if_neg (fun h => ncl h.1)]; rfl


/-! ### The invariant after the save -/

theorem acc_next (l : Fin 4) (lf : Nat) (v : S54F.Table) (w : Nat → Node) {c : Nat} (hc : c < (row91 l).size) :
    (if closes l c then (if c + 1 = (row91 l).plain+6 then baseHdr l lf else 0#64)
      else accOf l lf v c ||| (BitVec.ofNat 64 (nodeHiBit (w ((row91 l).top c))) <<< (40 + slotOf l c))) =
      accOf l lf (Function.update v c w) (c+1) := by
  obtain ⟨_, sl, pr, ci, rnp, on, cn⟩ := ctl_facts l c hc
  have shape := (row91 l).shape.1
  have hsz : (row91 l).size = (row91 l).plain + 9 := rfl
  by_cases cl : closes l c
  · rw [if_pos cl]
    obtain ⟨nx, tr, ntr⟩ := cn cl
    by_cases T : c + 1 = (row91 l).plain+6
    · rw [if_pos T, accOf, if_neg (by omega), T, Nat.sub_self, List.take_zero]
      simp [hiMaskOf]
    · rw [if_neg T, accOf, if_pos (ntr T).2.2.2, if_neg (by rw [(ntr T).2.2.1]; decide)]
  · rw [if_neg cl]
    obtain ⟨_, s1, _, mem⟩ := on cl
    by_cases pair : c < (row91 l).plain+6
    · obtain ⟨m0, m1, p1⟩ := mem pair
      rw [accOf, if_pos pair, if_neg (by rw [m0]; decide), accOf, if_pos p1, if_pos m1, Nat.add_sub_cancel,
        slotOf, if_pos pair, m0, BitVec.zero_or]
      simp [S54F.Row.endAt]
    · have hj : c - ((row91 l).plain+6) < 3 := by omega
      rw [accOf, if_neg pair, accOf, if_neg (by omega), slotOf, if_neg pair,
        show c + 1 - ((row91 l).plain+6) = (c - ((row91 l).plain+6)) + 1 by omega,
        root_prefix _ _ _ (by omega) hc]
      have len : ((((row91 l).roots v).take (c - ((row91 l).plain+6))).length) = c - ((row91 l).plain+6) := by
        rw [List.length_take, show ((row91 l).roots v).length = 3 from rfl]; omega
      have nh := next_high (((row91 l).roots v).take (c - ((row91 l).plain+6))) (w ((row91 l).top c)) (by rw [len]; omega)
      rw [len] at nh
      rw [BitVec.or_assoc, nh]

theorem pairs_next (l : Fin 4) {tree lf c : Nat} {v : S54F.Table} {w : Nat → Node} {u t : MachineState}
    (hc : c < (row91 l).size) (i : Nat) (hi : i < (row91 l).m+3)
    (old : PairAt (row91 l) tree c v i u)
    (nd : NodeRegs u .x28 .x29 .x30 (w ((row91 l).top c)))
    (x1 : u.getReg .x1 = accOf l lf v c)
    (tm : ∀ a : Word, t.getMem a = if a = BitVec.ofNat 64 (slotAddr l c) then u.getReg .x28
      else if a = BitVec.ofNat 64 (slotAddr l c + 8) then u.getReg .x29
      else if closes l c ∧ a = BitVec.ofNat 64 (blockOf l c) then
        u.getReg .x1 ||| (u.getReg .x30 <<< (40 + slotOf l c)) else u.getMem a) :
    PairAt (row91 l) tree (c+1) (Function.update v c w) i t := by
  obtain ⟨le,re,pad⟩ := pair_slots (c := c) (row91 l) hi
  obtain ⟨⟨b8, blo, bhi⟩, -⟩ := ctl_facts l c hc
  have shape := (row91 l).shape.1
  have hsz : (row91 l).size = (row91 l).plain + 9 := rfl
  have pi10 : i < 10 := by omega
  -- addresses of block i
  have av (d : Nat) (hd : d ≤ 64) : (BitVec.ofNat 64 (pairA i + d)).toNat = pairA i + d :=
    bv_ofNat_toNat_of_lt (by unfold pairA; omega)
  by_cases same : c < (row91 l).plain+6 ∧ pairIndex (row91 l) c = i
  · have blk : blockOf l c = pairA i := by rw [blockOf, if_pos same.1, same.2]
    have hh : memberIndex (row91 l) c ≤ 1 := by unfold memberIndex; split <;> omega
    have slt : slotAddr l c = pairA i + 40 + 16 * memberIndex (row91 l) c := by
      unfold slotAddr; rw [blk, slotOf, if_pos same.1]; omega
    have ne (d e : Nat) (hd : d ≤ 64) (he : e ≤ 64) (h : d ≠ e) :
        BitVec.ofNat 64 (pairA i + d) ≠ BitVec.ofNat 64 (pairA i + e) :=
      ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by omega)
    have keep (d : Nat) (hd : d ≤ 64) (h1 : d ≠ 40 + 16 * memberIndex (row91 l) c)
        (h2 : d ≠ 48 + 16 * memberIndex (row91 l) c) (h3 : d ≠ 0) :
        t.getMem (BitVec.ofNat 64 (pairA i + d)) = u.getMem (BitVec.ofNat 64 (pairA i + d)) := by
      rw [tm, slt, show pairA i + 40 + 16 * memberIndex (row91 l) c + 8 = pairA i + (48 + 16 * memberIndex (row91 l) c) by omega,
        show pairA i + 40 + 16 * memberIndex (row91 l) c = pairA i + (40 + 16 * memberIndex (row91 l) c) by omega,
        if_neg (ne _ _ hd (by omega) h1), if_neg (ne _ _ hd (by omega) h2), blk,
        if_neg (fun h => ne _ _ hd (by omega) h3 (by rw [Nat.add_zero]; exact h.2))]
    have wlow : lowAt t (pairA i + 40 + 16 * memberIndex (row91 l) c) (w ((row91 l).top c)) := by
      constructor
      · rw [tm, ← slt, if_pos rfl]; exact nd.1
      · rw [tm, ← slt, if_neg (ofNat_ne (by rw [slt]; unfold pairA; omega) (by rw [slt]; unfold pairA; omega) (by omega)), if_pos rfl]
        exact nd.2.1
    have wbits : closes l c → t.getMem (BitVec.ofNat 64 (pairA i)) =
        u.getReg .x1 ||| (u.getReg .x30 <<< (40 + slotOf l c)) := by
      intro cl
      have n0 : BitVec.ofNat 64 (pairA i) ≠ BitVec.ofNat 64 (slotAddr l c) := by
        rw [slt]; exact ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by omega)
      have n8 : BitVec.ofNat 64 (pairA i) ≠ BitVec.ofNat 64 (slotAddr l c + 8) := by
        rw [slt]; exact ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by omega)
      rw [tm, if_neg n0, if_neg n8, if_pos ⟨cl, by rw [blk]⟩]
    have hb : u.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (w ((row91 l).top c))) := nd.2.2
    have so : slotOf l c = memberIndex (row91 l) c + 1 := by rw [slotOf, if_pos same.1]
    by_cases h0 : memberIndex (row91 l) c = 0
    · have eq := le.mpr ⟨same.1,same.2,h0⟩
      have fst : ((row91 l).pair (Function.update v c w) i).1 = w ((row91 l).top c) := by
        simp [S54F.Row.pair,S54F.Row.endAt,eq]
      refine ⟨(keep 16 (by decide) (by omega) (by omega) (by omega)).trans old.treeWord, fun _ => ?_, ?_, ?_⟩
      · rw [fst, show pairA i + 40 = pairA i + 40 + 16 * memberIndex (row91 l) c by omega]; exact wlow
      · intro second
        have hp : (row91 l).pad i := second.resolve_right (by omega)
        have before := old.snd (Or.inl hp)
        simp only [S54F.Row.pair,if_pos hp,lowAt] at before ⊢
        rw [keep 56 (by decide) (by omega) (by omega) (by omega),
          show pairA i + 56 + 8 = pairA i + 64 by omega, keep 64 (by decide) (by omega) (by omega) (by omega)]
        rw [show pairA i + 56 + 8 = pairA i + 64 by omega] at before
        exact before
      · intro closed
        have hp : (row91 l).pad i := by
          unfold Closed at closed
          rcases closed with ⟨hp, _⟩ | h2
          · exact hp
          · omega
        have cl : closes l c := by
          refine ⟨same.1, Or.inl ?_⟩
          have := same.2; have := eq
          unfold S54F.Row.pad at hp; unfold S54F.Row.left at eq; unfold pairIndex at same
          split_ifs at eq same <;> omega
        rw [wbits cl, x1, accOf, if_pos same.1, if_neg (by omega), BitVec.zero_or, hb, so, h0, fst,
          S54F.Row.pair, if_pos hp, upperPair]
        rw [show (BitVec.ofNat 64 (nodeHiBit 0) <<< 42) = 0#64 by decide, BitVec.or_zero]
    · have one : memberIndex (row91 l) c = 1 := by omega
      have hp := pad same.1 same.2 one
      have eq := (re hp).mpr ⟨same.1,same.2,one⟩
      have fst : ((row91 l).pair (Function.update v c w) i).1 = ((row91 l).pair v i).1 := by
        simp [S54F.Row.pair,S54F.Row.endAt,Function.update_of_ne (show (row91 l).left i ≠ c by omega)]
      have snd : ((row91 l).pair (Function.update v c w) i).2 = w ((row91 l).top c) := by
        simp [S54F.Row.pair,S54F.Row.endAt,if_neg hp,eq]
      refine ⟨(keep 16 (by decide) (by omega) (by omega) (by omega)).trans old.treeWord, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
      · rw [fst,lowAt,keep 40 (by decide) (by omega) (by omega) (by omega),
          show pairA i + 40 + 8 = pairA i + 48 by omega, keep 48 (by decide) (by omega) (by omega) (by omega)]
        have := old.fst (by omega)
        rw [lowAt, show pairA i + 40 + 8 = pairA i + 48 by omega] at this
        exact this
      · rw [snd, show pairA i + 56 = pairA i + 40 + 16 * memberIndex (row91 l) c by omega]; exact wlow
      · have cl : closes l c := ⟨same.1, Or.inr one⟩
        rw [wbits cl, x1, accOf, if_pos same.1, if_pos one, hb, so, one, fst, snd, upperPair,
          show c - 1 = (row91 l).left i by omega]
        simp [S54F.Row.pair, S54F.Row.endAt, if_neg hp]
  · have other : c < (row91 l).plain+6 → pairIndex (row91 l) c ≠ i := fun h e => same ⟨h,e⟩
    have keep (d : Nat) (hd : d ≤ 64) :
        t.getMem (BitVec.ofNat 64 (pairA i + d)) = u.getMem (BitVec.ofNat 64 (pairA i + d)) := by
      have ix : c < (row91 l).plain+6 → pairIndex (row91 l) c < 10 := by
        intro h; unfold pairIndex; split <;> omega
      have bd : blockOf l c ≠ pairA i + d ∧ blockOf l c + 24 ≤ slotAddr l c ∧
          (slotAddr l c + 8 < pairA i ∨ pairA i + 64 < slotAddr l c) := by
        unfold slotAddr blockOf slotOf
        split
        next h =>
          have hne := other h; have := ix h
          have hm : memberIndex (row91 l) c ≤ 1 := by unfold memberIndex; split <;> omega
          unfold pairA
          rcases Nat.lt_or_gt_of_ne hne with lt | gt
          · refine ⟨by omega, by omega, Or.inl ?_⟩
            have : pairIndex (row91 l) c + 1 ≤ i := lt
            nlinarith
          · refine ⟨by omega, by omega, Or.inr ?_⟩
            have : i + 1 ≤ pairIndex (row91 l) c := gt
            nlinarith
        next h => unfold pairA; omega
      have bs : slotAddr l c + 16 ≤ 0x38d0 := by
        unfold slotAddr blockOf slotOf; split
        next h => have := ix h; have : memberIndex (row91 l) c ≤ 1 := (by unfold memberIndex; split <;> omega); unfold pairA; omega
        next h => omega
      rw [tm, if_neg (ofNat_ne (by unfold pairA; omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by unfold pairA; omega) (by omega) (by omega)),
        if_neg (fun h => bd.1 (by have := congrArg BitVec.toNat h.2; rw [av d hd, bv_ofNat_toNat_of_lt (by omega)] at this; omega))]
    have ne : (row91 l).left i ≠ c := fun eq => same ⟨(le.mp eq).1,(le.mp eq).2.1⟩
    have ne2 : ¬(row91 l).pad i → (row91 l).left i+1 ≠ c := by
      intro hp eq
      obtain ⟨a,b,_⟩ := (re hp).mp eq
      exact same ⟨a,b⟩
    have pair : (row91 l).pair (Function.update v c w) i = (row91 l).pair v i := by
      unfold S54F.Row.pair S54F.Row.endAt
      rw [Function.update_of_ne ne]
      split
      · rfl
      next h => rw [Function.update_of_ne (ne2 h)]
    refine ⟨(keep 16 (by decide)).trans old.treeWord,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [pair,lowAt,show pairA i+40+8=pairA i+48 by omega,keep 40 (by decide),keep 48 (by decide)]
      exact old.fst (by omega)
    · rw [pair,lowAt,show pairA i+56+8=pairA i+64 by omega,keep 56 (by decide),keep 64 (by decide)]
      exact old.snd (by by_cases hp : (row91 l).pad i; exact Or.inl hp; have h2 := h.resolve_left hp; have := ne2 hp; exact Or.inr (by omega))
    · rw [pair,show pairA i=pairA i+0 by rfl,keep 0 (by decide),Nat.add_zero]
      apply old.bits
      unfold Closed at h ⊢
      by_cases hp : (row91 l).pad i
      · left; exact ⟨hp, by omega⟩
      · have := ne2 hp; right; omega


theorem words_next (l : Fin 4) {c : Nat} {v : S54F.Table} {w : Nat → Node} {s u t : MachineState} {X : Word}
    (hc : c < (row91 l).size)
    (words : ∀ i < c - ((row91 l).plain+6), lowAt s (0x1010 + 16*i) (((row91 l).roots v).getD i 0))
    (fu : ∀ a, Clean l c a → u.getMem a = s.getMem a)
    (nd : NodeRegs u .x28 .x29 .x30 (w ((row91 l).top c)))
    (tm : ∀ a : Word, t.getMem a = if a = BitVec.ofNat 64 (slotAddr l c) then u.getReg .x28
      else if a = BitVec.ofNat 64 (slotAddr l c + 8) then u.getReg .x29
      else if closes l c ∧ a = BitVec.ofNat 64 (blockOf l c) then X else u.getMem a) :
    ∀ i < c + 1 - ((row91 l).plain+6),
      lowAt t (0x1010 + 16*i) (((row91 l).roots (Function.update v c w)).getD i 0) := by
  intro i hi
  have hsz : (row91 l).size = (row91 l).plain + 9 := rfl
  have lo : (row91 l).plain+6 ≤ c := by omega
  have ncl : ¬ closes l c := fun h => by unfold closes at h; omega
  have slt : slotAddr l c = 0x1010 + 16 * (c - ((row91 l).plain+6)) := by
    unfold slotAddr blockOf slotOf; rw [if_neg (by omega), if_neg (by omega)]; try omega
  have read (ys : List Node) (m : Nat) (lt : i < m) : (ys.take m).getD i 0 = ys.getD i 0 := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_take,lt]
  have he := root_prefix (row91 l) v w lo hc
  dsimp only at he
  rw [← read _ (c - ((row91 l).plain+6) + 1) (by omega), he]
  have len : (((row91 l).roots v).take (c - ((row91 l).plain+6))).length = c - ((row91 l).plain+6) := by
    rw [List.length_take, show ((row91 l).roots v).length = 3 from rfl]; omega
  have nb (d : Nat) (hd : d < 0x1040) (h1 : d ≠ slotAddr l c) (h2 : d ≠ slotAddr l c + 8) :
      t.getMem (BitVec.ofNat 64 d) = u.getMem (BitVec.ofNat 64 d) := by
    rw [tm, if_neg (ofNat_ne (by omega) (by omega) h1), if_neg (ofNat_ne (by omega) (by omega) h2),
      if_neg (fun h => ncl h.1)]
  by_cases earlier : i < c - ((row91 l).plain+6)
  · rw [List.getD_append _ _ _ _ (by omega), read _ _ earlier]
    have keep (d : Nat) (hd : d = 0x1010+16*i ∨ d = 0x1010+16*i+8) :
        t.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
      have small : (BitVec.ofNat 64 d).toNat = d := bv_ofNat_toNat_of_lt (by omega)
      rw [nb d (by omega) (by omega) (by omega)]
      apply fu
      rw [Clean,small]
      refine ⟨by omega,fun st => ?_⟩
      simp only [sourceAt,if_neg (show ¬c < (row91 l).plain by omega),pairA]
      omega
    rw [lowAt,keep _ (Or.inl rfl),keep _ (Or.inr rfl)]
    exact words i earlier
  · rw [List.getD_append_right _ _ _ _ (by omega),show i = c - ((row91 l).plain+6) by omega,len,Nat.sub_self]
    constructor
    · rw [tm, ← slt, if_pos rfl]; exact nd.1
    · rw [tm, ← slt, if_neg (ofNat_ne (by rw [slt]; omega) (by rw [slt]; omega) (by omega)), if_pos rfl]
      exact nd.2.1

theorem advance (V : Env s0 gd p authTop) (l : Fin 4) {tree lf c : Nat} {s u t : MachineState} {ds : List Nat}
    {v : S54F.Table} {w : Nat → Node}
    (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s)
    (ru : RegsPreserved (.x23 :: walkRegs) s u) (fu : ∀ a, Clean l c a → u.getMem a = s.getMem a)
    (u23 : u.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1)))
    (nd : NodeRegs u .x28 .x29 .x30 (w ((row91 l).top c)))
    (post : CtlPost l c u t) :
    ChainAt s0 l tree lf ds (c+1) (Function.update v c w) t ∧ RegsPreserved lfClob s t ∧ MemEqOutside chRng s t := by
  obtain ⟨pt, rt, t14, t15, t22, t20, t21, t1, tm⟩ := post
  obtain ⟨⟨b8, blo, bhi⟩, sl, pr, ci, rnp, on, cn⟩ := ctl_facts l c hc
  have regs : RegsPreserved ((.x23 :: walkRegs) ++ ctlRegs) s t := ru.trans rt (by decide) (by decide)
  have keepU (r : Reg) (hr : r ∉ (.x23 :: walkRegs : List Reg)) : u.getReg r = s.getReg r := ru r hr
  have data : Buffers l tree c v u := Buffers.keep ⟨V.rodata h.fr,h.treeWord,h.zeros,h.pairs⟩ fu
  have shape := (row91 l).shape.1
  have hsz : (row91 l).size = (row91 l).plain + 9 := rfl
  have ix : c < (row91 l).plain+6 → pairIndex (row91 l) c < 10 := by
    intro h; unfold pairIndex; split <;> omega
  have sbd : 0x1010 ≤ slotAddr l c ∧ slotAddr l c + 16 ≤ 0x38d0 ∧
      (c < (row91 l).plain+6 → 0x3600 ≤ slotAddr l c) ∧ (¬ c < (row91 l).plain+6 → slotAddr l c + 16 ≤ 0x1040) := by
    unfold slotAddr slotOf blockOf; split
    next hp =>
      have := ix hp
      have : memberIndex (row91 l) c ≤ 1 := by unfold memberIndex; split <;> omega
      unfold pairA; omega
    next hp => omega
  have bp : c < (row91 l).plain+6 → 0x3600 ≤ blockOf l c := by
    intro hp; unfold blockOf; rw [if_pos hp]; unfold pairA; omega
  have tmo (a : Word) (h1 : a.toNat ≠ slotAddr l c) (h2 : a.toNat ≠ slotAddr l c + 8)
      (h3 : closes l c → a.toNat ≠ blockOf l c) : t.getMem a = u.getMem a := by
    rw [tm, if_neg (fun e => h1 (by rw [e, bv_ofNat_toNat_of_lt (by omega)])),
      if_neg (fun e => h2 (by rw [e, bv_ofNat_toNat_of_lt (by omega)])),
      if_neg (fun e => h3 e.1 (by rw [e.2, bv_ofNat_toNat_of_lt (by omega)]))]
  have mem : MemEqOutside chRng s t := by
    intro a ha
    have r1 := ha (0x1000,0x1060) (by simp)
    have r3 := ha (0x3600,0x38d0) (by simp)
    rw [tmo a (by omega) (by omega) (fun cl => by have := bp cl.1; omega)]
    exact frame_mem fu a ha
  refine ⟨⟨pt, h.fr.step mem (by simp), h.lr.keep regs (by decide), ?_,
    (regs .x5 (by decide)).trans h.x5, (regs .x11 (by decide)).trans h.x11, (regs .x12 (by decide)).trans h.x12,
    ⟨t14, t15, ?_, ?_, t22, (rt .x23 (by decide)).trans u23, (regs .x26 (by decide)).trans h.loop.x26,
      (regs .x31 (by decide)).trans h.loop.x31⟩,
    ?_, (regs .x24 (by decide)).trans h.x24, (regs .x25 (by decide)).trans h.x25, (regs .x27 (by decide)).trans h.x27,
    ?_, ?_, ?_, ?_⟩, regs.mono (by decide), mem⟩
  · intro i hi
    have bound := (htL_le _ l.isLt).1
    refine (mem _ ?_).trans (h.dig i hi)
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)]
    simp only [chRng, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  · rw [t20, keepU .x20 (by decide), h.loop.x20, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
      bv_ofNat_add, show 8*c+8 = 8*(c+1) by ring]
  · rw [t21, keepU .x21 (by decide), h.loop.x21, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    unfold slotA; congr 1
  · rw [t1, keepU .x24 (by decide), h.x24, keepU .x1 (by decide), h.x1, nd.2.2]
    exact acc_next l lf v w hc
  · rw [show (0x1008#64 : Word) = BitVec.ofNat 64 0x1008 from rfl,
      tmo _ (by rw [bv_ofNat_toNat_of_lt (by decide)]; omega) (by rw [bv_ofNat_toNat_of_lt (by decide)]; omega)
        (fun cl => by rw [bv_ofNat_toNat_of_lt (by decide)]; have := pr.mpr cl.1; omega)]
    exact data.treeWord
  · intro lt i hi
    rw [tmo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; have := sbd.2.2.1 (by omega); omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; have := sbd.2.2.1 (by omega); omega)
        (fun cl => by rw [bv_ofNat_toNat_of_lt (by omega)]; have := pr.mpr cl.1; omega)]
    exact data.zeros (by omega) i hi
  · intro i hi
    exact pairs_next l hc i hi (data.pairs i hi) nd ((keepU .x1 (by decide)).trans h.x1) tm
  · exact words_next l hc h.words fu nd tm

theorem chain_spec : ChainSpec := by
  intro s0 gd p authTop V l s tree lf ds v c hlo ok hc h
  obtain ⟨u, k1, hk1, su, pu, nd, u16, u23, u17, ru, mu⟩ := chain_head V l ok hc h
  have reach : SimRun verifyImage s ((row91 l).walkM (address tree lf) v c (ds.getD c 0)
      ((row91 l).start (fun i => ds.getD i 0) c) (sent p l c)) (21 + 23 * ds.getD c 0)
      (fun t w k => t.pc = foldPC 96 ∧ NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧
        RegsPreserved (.x23 :: walkRegs) s t ∧ t.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1)) ∧
        (∀ a, Clean l c a → t.getMem a = s.getMem a) ∧ Cost k (21 + 25 * ds.getD c 0) (ds.getD c 0)) := by
    by_cases nz : ds.getD c 0 = 0
    · rw [if_pos nz] at pu
      rw [nz, S54F.Row.walkM]
      refine (SimRun.of_steps_val _ su).conseq (by omega) ?_
      rintro t w k ⟨rfl,rfl,rfl⟩ _
      exact ⟨pu, nd, ru.mono (by decide), u23, fun a _ => mu a, costMono (costSteps _ _) (by omega) (by decide)⟩
    rw [if_neg nz] at pu
    obtain ⟨z, sz, hz, rz, mz⟩ := chain_header V l hlo ok hc h nz pu nd u16 u17 ru mu
    have height : (row91 l).start (fun i => ds.getD i 0) c + ds.getD c 0 = (row91 l).top c :=
      Nat.sub_add_cancel (validDigit l ok hc).1
    have data : Buffers l tree c v s := ⟨V.rodata h.fr,h.treeWord,h.zeros,h.pairs⟩
    have fz : ∀ a, Clean l c a → z.getMem a = s.getMem a := fun a _ => (mz a).trans (mu a)
    have run := walk_run l hlo hc _ _ height (data.keep fz) hz
    refine (SimRun.steps_then (su.trans sz) run).conseq (by omega) ?_
    rintro t w k ⟨k',⟨pt,nt,ft,ct⟩,_,rfl⟩ _
    have rzs : RegsPreserved (.x23 :: walkRegs) s z := ru.trans rz (by decide) (by decide)
    refine ⟨pt, nt, rzs.trans ft.1 (by decide) (by decide), ?_, fun a ha => (ft.2 a ha).trans (fz a ha),
      costMono (costAdd (costSteps _ _) ct) (by omega) (by omega)⟩
    exact (ft.1 .x23 (by decide)).trans ((rz .x23 (by decide)).trans u23)
  refine (reach.then_steps_var (M := 27) (Q := _) ?_).conseq (by unfold walkBudget; omega) (fun _ _ _ a _ => a)
  rintro u w k ⟨pu, nd, ru, u23, fu, ck⟩ _
  have keep (r : Reg) (hr : r ∉ (.x23 :: walkRegs : List Reg)) : u.getReg r = s.getReg r := ru r hr
  obtain ⟨t, j, hj, run, post⟩ := ctl_run l hc pu ((keep .x12 (by decide)).trans h.x12)
    ((keep .x14 (by decide)).trans h.loop.x14)
    ((keep .x15 (by decide)).trans h.loop.x15) ((keep .x22 (by decide)).trans h.loop.x22)
    ((keep .x26 (by decide)).trans h.loop.x26)
  obtain ⟨at', regs, mem⟩ := advance V l hc h ru fu u23 nd post
  exact ⟨j,j,t,hj,run,at',regs,mem,
    costMono (costAdd ck (costSteps _ _)) (by unfold walkBudget; omega) (by omega)⟩

theorem covered_spec : CoveredSpec := covered_of_chain chain_spec

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

/-! The installed verifier, with the shared round merge linked. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv OracleComp

theorem bgsVerify_spec : Survive.VerifyTopP.BgsVerifySpec :=
  bgsVerify_of FtsVerP.mergeRun_survive

section
variable (HT : Survive.VerifyTopP.HtSpec) {image : Program → Image}
include HT

theorem verify_ok_of_ht (hv : image .verify = Survive.verifyImage) :
    Top.ProgOkP layout69 image .verify :=
  Survive.progOkP_of bgsVerify_spec HT hv

theorem verify_cycles_shared_of_ht (hv : image .verify = Survive.verifyImage) :
    (Top.sub69 layout69 image).VerificationCycles 550800 :=
  Survive.verify_cycles_of bgsVerify_spec HT hv

theorem verify_compressions_of_ht (hv : image .verify = Survive.verifyImage)
    (h : Hash) (input : Input Red.Sizes69 .verify) :
    (evalWithAnswerFn h ((Top.sub69 layout69 image).run .verify input)).compressions ≤ 2259 :=
  Survive.verify_compressions_of bgsVerify_spec HT hv h input

end

theorem verify_of_covered_packed (X : Survive.HtVer.CoveredSpec) (PK : Survive.HtVer.PackedSpec)
    {image : Program → Image} (hv : image .verify = Survive.verifyImage) :
    Top.ProgOkP layout69 image .verify ∧
    (Top.sub69 layout69 image).VerificationCycles 550800 ∧
    ∀ (h : Hash) (input : Input Red.Sizes69 .verify),
      (evalWithAnswerFn h ((Top.sub69 layout69 image).run .verify input)).compressions ≤ 2259 := by
  have ht := Survive.htVerify_iface_of X PK
  exact ⟨verify_ok_of_ht ht hv, verify_cycles_shared_of_ht ht hv, verify_compressions_of_ht ht hv⟩

theorem htVerify_spec : Survive.VerifyTopP.HtSpec :=
  Survive.htVerify_of_chain Survive.HtVer.chain_spec

variable {image : Program → Image}

theorem verify_ok (hv : image .verify = Survive.verifyImage) :
    Top.ProgOkP layout69 image .verify :=
  verify_ok_of_ht htVerify_spec hv

theorem verify_cycles_shared (hv : image .verify = Survive.verifyImage) :
    (Top.sub69 layout69 image).VerificationCycles 550800 :=
  verify_cycles_shared_of_ht htVerify_spec hv

theorem verify_compressions (hv : image .verify = Survive.verifyImage)
    (h : Hash) (input : Input Red.Sizes69 .verify) :
    (evalWithAnswerFn h ((Top.sub69 layout69 image).run .verify input)).compressions ≤ 2259 :=
  verify_compressions_of_ht htVerify_spec hv h input

end ShrincsGolfCandidate.S2769.Machine

