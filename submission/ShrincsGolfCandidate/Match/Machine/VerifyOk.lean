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
  RegsPreserved (.x1 :: walkRegs) s t ∧ ∀ a, Clean l c a → t.getMem a = s.getMem a

theorem WalkFrame.trans {l : Fin 4} {c : Nat} {s t u : MachineState}
    (h : WalkFrame l c s t) (k : WalkFrame l c t u) : WalkFrame l c s u :=
  ⟨h.1.trans k.1 (fun _ z => z) (fun _ z => z), fun a ha => (k.2 a ha).trans (h.2 a ha)⟩

theorem WalkFrame.mem {l : Fin 4} {c : Nat} {s t : MachineState}
    (h : WalkFrame l c s t) : MemEqOutside chRng s t := by
  intro a ha
  have := ha (0x1000,0x1060) (by simp)
  have := ha (0x3600,0x38d0) (by simp)
  apply h.2
  refine ⟨by omega, fun st => ?_⟩
  have b := (sourceBounds (row91 l) c st).2
  dsimp only
  unfold sourceAt at b ⊢
  simp only [pairA] at b ⊢; split_ifs at b ⊢ <;> omega

theorem WalkFrame.pair {l : Fin 4} {c : Nat} {s t : MachineState} (h : WalkFrame l c s t)
    {i d : Nat} (hi : i < 10) (hd : d = 0 ∨ d = 16 ∨ 40 ≤ d ∧ d ≤ 64) :
    t.getMem (BitVec.ofNat 64 (pairA i + d)) = s.getMem (BitVec.ofNat 64 (pairA i + d)) := by
  apply h.2
  unfold Clean
  rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]
  refine ⟨by unfold pairA; omega, fun st => ?_⟩
  simp only [sourceAt,pairA]
  split <;> omega

theorem WalkFrame.data {l : Fin 4} {c : Nat} {s t : MachineState} (h : WalkFrame l c s t)
    {tree : Nat} {v : S54F.Table} {i : Nat} (hi : i < 10)
    (p : PairAt (row91 l) tree c v i s) : PairAt (row91 l) tree c v i t := by
  refine ⟨(h.pair hi (Or.inr (Or.inl rfl))).trans p.treeWord,?_,?_,?_⟩
  · intro hc
    obtain ⟨e,f⟩ := p.fst hc
    rw [lowAt,show pairA i+40+8=pairA i+48 by omega]
    exact ⟨(h.pair hi (by omega)).trans e,(h.pair hi (by omega)).trans f⟩
  · intro hc
    obtain ⟨e,f⟩ := p.snd hc
    rw [lowAt,show pairA i+56+8=pairA i+64 by omega]
    exact ⟨(h.pair hi (by omega)).trans e,(h.pair hi (by omega)).trans f⟩
  · intro hc
    exact (h.pair hi (Or.inl rfl)).trans (p.bits hc)

structure Buffers (l : Fin 4) (tree c : Nat) (v : S54F.Table) (s : MachineState) : Prop where
  ro : RodataAt s
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : c < (row91 l).plain → ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairs : ∀ i < (row91 l).m + 3, PairAt (row91 l) tree c v i s

theorem Buffers.keep {l : Fin 4} {tree c : Nat} {v : S54F.Table} {s t : MachineState}
    (b : Buffers l tree c v s) (h : WalkFrame l c s t) : Buffers l tree c v t := by
  refine ⟨?_,?_,?_,fun i hi => h.data (by have := (row91 l).shape.1; omega) (b.pairs i hi)⟩
  · apply VerifyTopP.ro_keep b.ro
    rintro a ⟨r, hr, ha, _⟩
    rw [List.mem_singleton.mp hr] at ha
    apply h.mem
    simp only [chRng,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    simp only [RO_FOLD_ODD] at ha; omega
  · refine (h.2 _ ?_).trans b.treeWord
    refine ⟨by decide,fun st => ?_⟩
    simp only [sourceAt,pairA,BitVec.reduceToNat]
    split <;> omega
  · intro hc i hi
    refine (h.2 _ ?_).trans (b.zeros hc i hi)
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
    ∃ t k, k ≤ 6 ∧ Steps verifyImage s k k t ∧ t.pc = foldPC (storeIndex l c) ∧
      RegsPreserved ptrRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
      t.getReg .x6 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)) ∧
      ((row91 l).plain ≤ c → t.getReg .x17 = pointer l c n) := by
  obtain ⟨bound,sym,more,_⟩ := checkedStep l c hc
  have pc : s.pc = foldPC (bodyIndex l c) := by simpa [loopPC] using h.pc
  have len : bodyIndex l c + 2 ≤ 176 := by unfold storeIndex at bound; split at bound <;> omega
  have run := piece_run sym len s pc trivial
  let u := (seqResult hiStep.res (bodyIndex l c+2)).toState s
  have ru : RegsPreserved ptrRegs s u := SymState.regsPreserved rfl s _
  have u6 : u.getReg .x6 = (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| packHdr0 0 KIND_F_HT l lf c st 0 := by
    rw [← h.regs.2.2,← h.x13]; rfl
  have src := h.src
  by_cases plain : c < (row91 l).plain
  · rw [if_pos plain] at more src
    refine ⟨u,2,by decide,run,by rw [more]; rfl,ru,fun _ => rfl,?_,?_,by omega⟩
    · rw [sourceAt,if_pos plain]; exact src
    · rw [u6,BitVec.or_comm,siblings,if_pos plain,show hiMaskOf [x] = nodeHiBit x by simp [hiMaskOf]]
      exact packHdr0_or_hiMask _ _ _ _ _ _ (by have := nodeHiBit_lt2 x; omega)
  rw [if_neg plain] at more src
  have lo : (row91 l).plain ≤ c := by omega
  obtain ⟨acc,load,dec⟩ := lookup_source l b.ro hc lo height
  let a := sourceAt (row91 l) c st
  let z := (u.setReg .x10 (BitVec.ofNat 64 a)).setPC (u.pc+4)
  have su : Steps verifyImage u 1 1 z := by
    have hf : fetch verifyImage u = some (.base (.LHU .x10 .x17 0)) :=
      (CodeAt.fetch_at codeAt_fold _ _ more.1 u rfl).trans rfl
    have us : u.getReg .x17 = pointer l c (n+1) := src
    have eq : ordinaryStep u (.base (.LHU .x10 .x17 0)) = some z := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,us,show signExtend12 0 = 0#64 from rfl,
        BitVec.add_zero,acc,↓reduceIte,execInstrBr]
      exact congrArg (fun w => some ((u.setReg .x10 w).setPC (u.pc+4))) load
    exact Steps.step hf eq (Steps.refl _)
  have pz : z.pc = foldPC (bodyIndex l c+3) := nextPC (bodyIndex l c+2)
  have rz : RegsPreserved ptrRegs u z :=
    setReg_regsPreserved (clob := ptrRegs) (rd := .x10) (by decide) u (BitVec.ofNat 64 a)
  let i := (row91 l).ix c st
  have early := (row91 l).earlier lo ((row91 l).top c-1-st)
  change i < (row91 l).m+3 ∧ (row91 l).left i < c ∧ (¬ (row91 l).pad i → (row91 l).left i+1 < c) at early
  have shape := (row91 l).shape.1
  have addr : z.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA i) := by
    change BitVec.ofNat 64 (sourceAt (row91 l) c st) + _ = _
    rw [sourceAt,if_neg plain,BitVec.ofNat_add,BitVec.add_assoc]; exact BitVec.add_zero _
  have sz := piece_run more.2 (by unfold storeIndex at bound; rw [if_neg plain] at bound; omega) z pz (by
    simp only [Result.obligs,seqResult,ptrStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,and_true]
    exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
  let t := (seqResult ptrStep.res (storeIndex l c)).toState z
  have rt : RegsPreserved ptrRegs z t := SymState.regsPreserved rfl z _
  have sub : ∀ r ∈ ptrRegs, r ∈ ptrRegs := fun _ g => g
  refine ⟨t,6,le_rfl,(run.trans su).trans sz,rfl,(ru.trans rz sub sub).trans rt sub sub,fun _ => rfl,rfl,?_,fun _ => ?_⟩
  · have bits := (b.pairs i early.1).bits early.2.1
    have right : (if (row91 l).left i+1 < c then ((row91 l).pair v i).2 else 0) = ((row91 l).pair v i).2 := by
      split
      · rfl
      next hbad => rw [S54F.Row.pair, if_pos (by by_contra hp; exact hbad (early.2.2 hp))]
    rw [right] at bits
    have z6 : z.getReg .x6 = u.getReg .x6 := rfl
    change z.getReg .x6 ||| z.getMem (z.getReg .x10 + 18446744073709551608#64) = _
    have mem : ∀ q, z.getMem q = s.getMem q := fun _ => rfl
    rw [addr,mem,bits,z6,u6,BitVec.or_comm _ (packHdr0 ..),BitVec.or_assoc,upper_step,
      siblings,if_neg plain]
    exact packHdr0_or_hiMask _ _ _ _ _ _ ((hiMaskOf_lt_pow _).trans_le (by exact show 2^3 ≤ 2^24 by decide))
  · have z17 : z.getReg .x17 = pointer l c (n+1) := src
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
    SimRun verifyImage s (hQuery ((row91 l).query (address tree lf) v c st x)) 22
      (fun t ans k => WalkAt l lf c (st+1) n (chainNodeOf ans) t ∧ WalkFrame l c s t ∧ Cost k 24 1) := by
  obtain ⟨u,j,hj,su,pu,ru,mu,u10,u6,u17⟩ := walk_prepare l hc height b h
  have bd := sourceBounds (row91 l) c st
  obtain ⟨w,sw,pw,rw,mw,w0,w2,w3⟩ := walk_store l hc pu (by omega) bd.1 u10 u6 (nrKeep h.regs ru (by decide))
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
    (CodeAt.fetch_at codeAt_fold _ _ (checkedStep l c hc).2.2.2.2.1 w pw).trans decode_ecall
  have hv := hashArgumentsValid_of w _ ADDR_HOUT 1 w10 w11 w12 le_rfl
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact bd.1)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hh := SimRun.of_hash hf ((rw .x5).trans ((ru _ (by decide)).trans h.x5)) hv hq
  refine ((SimRun.steps_then (su.trans sw) hh).then_steps_var (M := 12) ?_).conseq
    (by omega) (fun _ _ _ e _ => e)
  rintro _ ans _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  let z := writeHash w ans
  have pz : z.pc = foldPC (storeIndex l c+4) := by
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
    (regs _ (by decide)).trans h.x27,(regs _ (by decide)).trans h.link,?_⟩,⟨regs.mono (by decide),?_⟩,?_⟩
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
    simp only [Cost, ExecCost.add, one]
    omega

private theorem return_site (l : Fin 4) (c : Nat) :
    CodeAt verifyImage (foldPC (endIndex l c)) [0x00008067#32] := by
  have bound : endIndex l c + 1 ≤ 176 := by
    unfold endIndex storeIndex bodyIndex
    split <;> decide
  have ret : (foldWords.drop (endIndex l c)).take 1 = [0x00008067#32] := by
    unfold endIndex storeIndex bodyIndex
    split <;> decide +kernel
  have h := CodeAt.sub codeAt_fold (endIndex l c) 1 (by rw [foldWords_length]; exact bound)
  rw [ret] at h
  exact h

private theorem foldPC_mask (i : Nat) : foldPC i &&& ~~~1#64 = foldPC i := by
  apply bv_and_not_one_of_even
  simp only [foldPC, BitVec.toNat_add, VF_PC_fold, BitVec.toNat_ofNat]
  omega

/-- The suffix walk retains the whole S54F trace in the model. The registers need only its top. -/
theorem walk_run (l : Fin 4) {c tree lf : Nat} {v : S54F.Table} (hlo : lf < 1024)
    (hc : c < (row91 l).size) (n st : Nat) (height : st + n = (row91 l).top c)
    {s : MachineState} {x : Node} (b : Buffers l tree c v s)
    (h : WalkAt l lf c st n x s) :
    SimRun verifyImage s ((row91 l).walkM (address tree lf) v c n st x) (22*n+1)
      (fun t w k => t.pc = foldPC (afterIndex l c) ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧ Cost k (24*n+1) n) := by
  induction n generalizing st s x with
  | zero =>
    rw [S54F.Row.walkM,Nat.mul_zero]
    have step := Steps.of_ret (return_site l c) 0 rfl s (by simpa [loopPC] using h.pc)
    refine simPure _ step ⟨?_,h.regs,⟨fun _ _ => rfl,fun _ _ => rfl⟩,costSteps _ _⟩
    change s.getReg .x1 &&& ~~~1#64 = _
    rw [h.link, foldPC_mask]
  | succ n ih =>
    rw [S54F.Row.walkM]
    refine ((walk_step l hlo hc height b h).bind (fun t a _ ht _ =>
      simMapBind (ih (st+1) (by omega) (b.keep ht.2.1) ht.1)
        (fun w i => if i = st then x else w i))).conseq (by omega) ?_
    rintro u _ k ⟨t,a,k1,k2,⟨_,f1,c1⟩,_,⟨w,⟨pu,nu,f2,c2⟩,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    exact ⟨pu,nu,f1.trans f2,costMono (costAdd c1 c2) (by omega) (by omega)⟩

/-! ### Entry and exit instructions for the rolled chain loop -/

def pairIndex (r : S54F.Row) (c : Nat) :=
  if c < r.plain then c/2 else r.m+(c-r.plain)/2
def memberIndex (r : S54F.Row) (c : Nat) :=
  if c < r.plain then c%2 else (c-r.plain)%2

private def loopLoadCode : List (BitVec 32) :=
  [0x000abe03#32, 0x008abe83#32, 0x010abf03#32, 0x020a8a93#32, 0x000a3803#32,
   0x008a0a13#32, 0x00147513#32, 0x00c50513#32, 0x02a76263#32]
private def absZeroCode : List (BitVec 32) := [0x00080863#32]
private def absCallCode : List (BitVec 32) := [0x00080863#32, 0x00070693#32, 0x000f8313#32, 0x12c000ef#32]
private def absAdvCode : List (BitVec 32) := [0x002f9313#32, 0x00430313#32, 0x006b8bb3#32, 0x01c0006f#32]
private def plainZeroCode : List (BitVec 32) := [0x00080c63#32]
private def plainCallCode : List (BitVec 32) :=
  [0x00080c63#32, 0x00070693#32, 0x0384b383#32, 0x007733b3#32, 0x407f8333#32, 0x0a0000ef#32]
private def walkPlainSetupCode : List (BitVec 32) :=
  [0x01c69693#32, 0x0186e6b3#32, 0x41030333#32, 0x02131313#32, 0x0066e6b3#32, 0x000d0513#32]
private def walkAbsSetupCode : List (BitVec 32) :=
  [0x01c69693#32, 0x0186e6b3#32, 0x41030333#32, 0x02131313#32, 0x0066e6b3#32, 0x00281893#32, 0x017888b3#32]
private def saveHeadCode : List (BitVec 32) := [0x00147513#32, 0x00c50513#32, 0x00650393#32, 0x04777c63#32]
private def saveSidePlainCode : List (BitVec 32) := [0x00070313#32, 0x00a76463#32]
private def saveSideAbsCode : List (BitVec 32) := [0x00070313#32, 0x00a76463#32, 0x40a70333#32]
private def sideCheckCode : List (BitVec 32) := [0x00137313#32, 0x02031263#32]
private def saveLeftCode : List (BitVec 32) :=
  [0x03cb3423#32, 0x03db3823#32, 0x029f1f13#32, 0x01eb3023#32, 0x00170313#32, 0x04a31663#32]
private def saveLeftIncCode : List (BitVec 32) := [0x048b0b13#32, 0x0440006f#32]
private def saveRightCode : List (BitVec 32) :=
  [0x03cb3c23#32, 0x05db3023#32, 0x02af1f13#32, 0x000b3303#32,
   0x006f6f33#32, 0x01eb3023#32, 0x048b0b13#32, 0x0240006f#32]
private def saveRootCode : List (BitVec 32) :=
  [0x40770333#32, 0x00431513#32, 0x00ad0533#32, 0x01c53823#32,
   0x01d53c23#32, 0x02830313#32, 0x006f1f33#32, 0x01e7e7b3#32]
private def loopNextCode : List (BitVec 32) := [0x00170713#32, 0x00338393#32, 0xf0776ce3#32]

shrincs_block loopLoadBlk := symRun {} loopLoadCode (foldPC 59) 9
shrincs_block absZeroBlk := symRun {} absZeroCode (foldPC 68) 1
shrincs_block absCallBlk := symRun {} (absCallCode.drop 1) (foldPC 69) 3
shrincs_block absAdvBlk := symRun {} absAdvCode (foldPC 72) 4
shrincs_block plainZeroBlk := symRun {} plainZeroCode (foldPC 76) 1
shrincs_block plainCallBlk := symRun {} (plainCallCode.drop 1) (foldPC 77) 5
shrincs_block walkPlainSetupBlk := symRun {} walkPlainSetupCode (foldPC 121) 6
shrincs_block walkAbsSetupBlk := symRun {} walkAbsSetupCode (foldPC 146) 7
shrincs_block saveHeadBlk := symRun {} saveHeadCode (foldPC 82) 4
shrincs_block saveSidePlainBlk := symRun {} saveSidePlainCode (foldPC 86) 2
shrincs_block saveSideAbsBlk := symRun {} [0x40a70333#32] (foldPC 88) 1
shrincs_block sideCheckBlk := symRun {} sideCheckCode (foldPC 89) 2
shrincs_block saveLeftBlk := symRun {} saveLeftCode (foldPC 91) 6
shrincs_block saveLeftIncBlk := symRun {} saveLeftIncCode (foldPC 97) 2
shrincs_block saveRightBlk := symRun {} saveRightCode (foldPC 99) 8
shrincs_block saveRootBlk := symRun {} saveRootCode (foldPC 107) 8
shrincs_block loopNextBlk := symRun {} loopNextCode (foldPC 115) 3

private theorem eq_loopLoad : foldPiece 59 9 = loopLoadCode := rfl
private theorem eq_absZero : foldPiece 68 1 = absZeroCode := rfl
private theorem eq_absCall : foldPiece 69 3 = absCallCode.drop 1 := rfl
private theorem eq_absAdv : foldPiece 72 4 = absAdvCode := rfl
private theorem eq_plainZero : foldPiece 76 1 = plainZeroCode := rfl
private theorem eq_plainCall : foldPiece 77 5 = plainCallCode.drop 1 := rfl
private theorem eq_walkPlainSetup : foldPiece 121 6 = walkPlainSetupCode := rfl
private theorem eq_walkAbsSetup : foldPiece 146 7 = walkAbsSetupCode := rfl
private theorem eq_saveHead : foldPiece 82 4 = saveHeadCode := rfl
private theorem eq_saveSidePlain : foldPiece 86 2 = saveSidePlainCode := rfl
private theorem eq_saveSideAbs : foldPiece 88 1 = [0x40a70333#32] := rfl
private theorem eq_sideCheck : foldPiece 89 2 = sideCheckCode := rfl
private theorem eq_saveLeft : foldPiece 91 6 = saveLeftCode := rfl
private theorem eq_saveLeftInc : foldPiece 97 2 = saveLeftIncCode := rfl
private theorem eq_saveRight : foldPiece 99 8 = saveRightCode := rfl
private theorem eq_saveRoot : foldPiece 107 8 = saveRootCode := rfl
private theorem eq_loopNext : foldPiece 115 3 = loopNextCode := rfl

private theorem run_fold {i n : Nat} {code : List (BitVec 32)} {r : Result}
    (sym : symRun {} code (foldPC i) n = some r)
    (eq : foldPiece i n = code) (bound : i+n ≤ 176)
    (s : MachineState) (pc : s.pc = foldPC i) (ob : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) := by
  have hc := CodeAt.sub codeAt_fold i n (by rw [foldWords_length]; exact bound)
  rw [show (foldWords.drop i).take n = code from eq] at hc
  exact symRun_sound sym hc s pc ob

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

private theorem plain_word (l : Fin 4) :
    (BitVec.ofNat 64 l.val &&& 1#64) + 12#64 = BitVec.ofNat 64 (row91 l).plain := by
  fin_cases l <;> rfl

private theorem plain6_word (l : Fin 4) :
    (BitVec.ofNat 64 l.val &&& 1#64) + 18#64 = BitVec.ofNat 64 ((row91 l).plain + 6) := by
  fin_cases l <;> rfl

private theorem plain_top_eq (l : Fin 4) (c : Nat) (hc : c < (row91 l).plain) :
    BitVec.ofNat 64 (htW l - 1) -
      (if (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 (htCut l)) then 1#64 else 0#64) =
      BitVec.ofNat 64 ((row91 l).top c) := by
  have h13 : c < 13 := by have := (row91 l).shape.1; omega
  fin_cases l <;> interval_cases c <;> first | omega | decide

private theorem abs_top_eq (l : Fin 4) (c : Nat) (hc : ¬ c < (row91 l).plain) :
    BitVec.ofNat 64 (htW l - 1) = BitVec.ofNat 64 ((row91 l).top c) := by
  have hcut : (row91 l).cuts ≤ (row91 l).plain := by fin_cases l <;> decide
  rw [S54F.Row.top, S54F.Row.width, if_neg (by omega), Nat.sub_zero]; rfl

abbrev loadRegs : List Reg := [.x10,.x16,.x20,.x21,.x28,.x29,.x30]
abbrev initRegs : List Reg := [.x1,.x6,.x7,.x10,.x13,.x17]

theorem chain_load (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s : MachineState} {ds : List Nat} {v : S54F.Table}
    (ok : WotsOK l ds) (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s) :
    ∃ t, Steps verifyImage s 10 10 t ∧
      t.pc = (if ds.getD c 0 = 0 then foldPC (afterIndex l c)
              else if c < (row91 l).plain then foldPC 77 else foldPC 69) ∧
      NodeRegs t .x28 .x29 .x30 (sent p l c) ∧
      t.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) ∧
      t.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (c + 1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l) + 32 * (c + 1)) ∧
      RegsPreserved loadRegs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have cL : c < htL l := hc.trans_eq (row91 l).shape.2.1
  have len := htL_le _ l.isLt
  have cnt := validDigit l ok hc
  have ix : 1+htChainOff l+c < 133 := by omega
  have hpc : s.pc = foldPC 59 := by rw [h.pc, chainIndex, if_pos hc]
  have addr (k : Nat) : s.getReg .x21 + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (slotA (1+htChainOff l+c)+k) := by
    rw [h.x21, bv_ofNat_add]; congr 1; unfold slotA; omega
  have a0 : s.getReg .x21 = BitVec.ofNat 64 (slotA (1+htChainOff l+c)) := by
    have := addr 0; simpa using this
  have a8 : BitVec.ofNat 64 (slotA (1+htChainOff l+c)) + 8#64 = BitVec.ofNat 64 (slotA (1+htChainOff l+c)+8) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have a16 : BitVec.ofNat 64 (slotA (1+htChainOff l+c)) + 16#64 = BitVec.ofNat 64 (slotA (1+htChainOff l+c)+16) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
  have hnode := V.node h.fr _ _ (V.sig.chains _ ix)
    (by unfold slotA Saf; omega) (by unfold slotA Saf; omega) (by unfold slotA Saf; omega)
  have dig := h.dig c cL
  have x20e : s.getReg .x20 = BitVec.ofNat 64 (0x1260 + 8 * c) := by
    rw [h.x20, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
  have st1 := run_fold loopLoadBlk eq_loopLoad (by decide) s hpc (by
    simp only [Result.obligs, loopLoadBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, a0, a8, a16, x20e]
    unfold slotA
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  let u := loopLoadBlk.res.toState s
  have ru : RegsPreserved loadRegs s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u16 : u.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := by
    simp only [u, Result.toState_getReg, loopLoadBlk.res, RegFile.get, E.eval, Addr.toE_eval,
      Addr.eval, BitVec.add_zero, h.x20, dig]
  have u20 : u.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (c + 1)) := by
    simp only [u, Result.toState_getReg, loopLoadBlk.res, RegFile.get, E.eval, BinOp.eval, h.x20,
      BitVec.add_assoc]
    congr 1; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 8 * c + 8 = 8 * (c + 1) by omega]
  have u21 : u.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l) + 32 * (c + 1)) := by
    simp only [u, Result.toState_getReg, loopLoadBlk.res, RegFile.get, E.eval, BinOp.eval, h.x21]
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add,
      show slotA (1 + htChainOff l) + 32 * c + 32 = slotA (1 + htChainOff l) + 32 * (c + 1) by omega]
  have unode : NodeRegs u .x28 .x29 .x30 (sent p l c) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [u, Result.toState_getReg, loopLoadBlk.res, RegFile.get, E.eval, Addr.toE_eval,
        Addr.eval, BinOp.eval, BitVec.add_zero, a0, a8, a16]
    exacts [hnode.1, hnode.2.1, hnode.2.2]
  have upc : u.pc = if c < (row91 l).plain then foldPC 76 else foldPC 68 := by
    have hult : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 (row91 l).plain) = decide (c < (row91 l).plain) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2^64 by omega),
        bv_ofNat_toNat_of_lt (show (row91 l).plain < 2^64 by fin_cases l <;> decide)]
    simp only [u, Result.toState_pc, loopLoadBlk.res, E.eval, CmpOp.eval, BinOp.eval,
      h.x14, h.lr.x8, plain_word l, hult]
    by_cases hp : c < (row91 l).plain <;> simp [hp, foldPC] <;> rfl
  have eq0 : (BitVec.ofNat 64 (ds.getD c 0) == 0#64) = decide (ds.getD c 0 = 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
      bv_ofNat_toNat_of_lt (show ds.getD c 0 < 2^64 by omega)]; rfl
  by_cases hp : c < (row91 l).plain
  · rw [if_pos hp] at upc
    have st2 := run_fold plainZeroBlk eq_plainZero (by decide) u upc trivial
    have r2 : RegsPreserved [] u (plainZeroBlk.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨plainZeroBlk.res.toState u, st1.trans st2, ?_, nrKeep unode r2 (by decide),
      (r2 .x16 (by decide)).trans u16, (r2 .x20 (by decide)).trans u20, (r2 .x21 (by decide)).trans u21,
      ru.trans r2 (by decide) (by decide), mu⟩
    simp only [Result.toState_pc, plainZeroBlk.res, E.eval, CmpOp.eval, u16, eq0, afterIndex, if_pos hp]
    by_cases nz : ds.getD c 0 = 0 <;> simp [nz, foldPC] <;> rfl
  · rw [if_neg hp] at upc
    have st2 := run_fold absZeroBlk eq_absZero (by decide) u upc trivial
    have r2 : RegsPreserved [] u (absZeroBlk.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨absZeroBlk.res.toState u, st1.trans st2, ?_, nrKeep unode r2 (by decide),
      (r2 .x16 (by decide)).trans u16, (r2 .x20 (by decide)).trans u20, (r2 .x21 (by decide)).trans u21,
      ru.trans r2 (by decide) (by decide), mu⟩
    simp only [Result.toState_pc, absZeroBlk.res, E.eval, CmpOp.eval, u16, eq0, afterIndex, if_neg hp]
    by_cases nz : ds.getD c 0 = 0 <;> simp [nz, foldPC] <;> rfl

theorem chain_start_run (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s u : MachineState} {ds : List Nat} {v : S54F.Table}
    (hlo : lf < 1024) (ok : WotsOK l ds) (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) (nz : ds.getD c 0 ≠ 0)
    (pc : u.pc = if c < (row91 l).plain then foldPC 77 else foldPC 69)
    (node : NodeRegs u .x28 .x29 .x30 (sent p l c))
    (x16 : u.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0))
    (ru : RegsPreserved loadRegs s u) (mu : ∀ a, u.getMem a = s.getMem a) :
    ∃ t, Steps verifyImage u (if c < (row91 l).plain then 11 else 10)
        (if c < (row91 l).plain then 11 else 10) t ∧
      WalkAt l lf c ((row91 l).start (fun i => ds.getD i 0) c) (ds.getD c 0) (sent p l c) t ∧
      RegsPreserved initRegs u t ∧ ∀ a, t.getMem a = u.getMem a := by
  have cL : c < htL l := hc.trans_eq (row91 l).shape.2.1
  have len := htL_le _ l.isLt
  have cnt := validDigit l ok hc
  have u14 : u.getReg .x14 = BitVec.ofNat 64 c := (ru .x14 (by decide)).trans h.x14
  have u24 : u.getReg .x24 = baseHdr l lf := (ru .x24 (by decide)).trans h.x24
  have u31 : u.getReg .x31 = BitVec.ofNat 64 (htW l - 1) := (ru .x31 (by decide)).trans h.x31
  have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
  rw [BitVec.or_comm] at hdr
  by_cases hp : c < (row91 l).plain
  · rw [if_pos hp] at pc ⊢
    have x9 := (ru .x9 (by decide)).trans h.lr.x9
    have addr : u.getReg .x9 + 56#64 = BitVec.ofNat 64 (0xfffa70+128*l.val+8*7) := by
      rw [x9]; exact bv_ofNat_add _ _
    have mem : u.getMem (u.getReg .x9 + 56#64) = BitVec.ofNat 64 (htCut l) := by
      rw [addr, mu]; exact V.row h.fr l.isLt 7 (by decide)
    have st1 := run_fold plainCallBlk eq_plainCall (by decide) u pc (by
      simp only [Result.obligs, plainCallBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, addr, and_true]
      exact ofNat_valid (by omega) (by omega))
    let w := plainCallBlk.res.toState u
    have st2 := run_fold walkPlainSetupBlk eq_walkPlainSetup (by decide) w rfl trivial
    let t := walkPlainSetupBlk.res.toState w
    have rw1 : RegsPreserved [.x1,.x6,.x7,.x13] u w := SymState.regsPreserved rfl u _
    have rw2 : RegsPreserved [.x6,.x10,.x13] w t := SymState.regsPreserved rfl w _
    have rt : RegsPreserved initRegs u t := rw1.trans rw2 (by decide) (by decide)
    have rs : RegsPreserved (loadRegs ++ initRegs) s t := ru.trans rt (by decide) (by decide)
    have w6 : w.getReg .x6 = BitVec.ofNat 64 ((row91 l).top c) := by
      simp only [w, Result.toState_getReg, plainCallBlk.res, RegFile.get, E.eval, BinOp.eval,
        Addr.toE_eval, Addr.eval, u31, u14, mem]
      exact plain_top_eq l c hp
    have w13 : w.getReg .x13 = BitVec.ofNat 64 c := by
      simp only [w, Result.toState_getReg, plainCallBlk.res, RegFile.get, E.eval, u14]
    have w16 : w.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := (rw1 .x16 (by decide)).trans x16
    have w24 : w.getReg .x24 = baseHdr l lf := (rw1 .x24 (by decide)).trans u24
    have w26 : w.getReg .x26 = 0x1000#64 := (rw1 .x26 (by decide)).trans ((ru .x26 (by decide)).trans h.x26)
    refine ⟨t, st1.trans st2, ⟨by rw [loopPC, if_neg nz, bodyIndex, if_pos hp]; rfl,
      nrKeep node rt (by decide),
      (rs _ (by decide)).trans h.x5, (rs _ (by decide)).trans h.x11, (rs _ (by decide)).trans h.x12,
      ?_, (rt _ (by decide)).trans x16, (rs _ (by decide)).trans h.x25, (rs _ (by decide)).trans h.x27,
      by rw [afterIndex, if_pos hp]; exact (rw2 .x1 (by decide)).trans rfl, ?_⟩, rt, fun _ => rfl⟩
    · simp only [t, Result.toState_getReg, walkPlainSetupBlk.res, RegFile.get, E.eval, BinOp.eval,
        w13, w24, w6, w16, baseHdr, hdr, BitVec.reduceToNat, Nat.reduceMod]
      rw [bv_ofNat_sub cnt.1 (by omega)]
      exact packHdr0_or_step _ _ _ _ _ (by omega)
    · rw [if_pos hp]
      simp only [t, Result.toState_getReg, walkPlainSetupBlk.res, RegFile.get, E.eval, w26]
  · rw [if_neg hp] at pc ⊢
    have st1 := run_fold absCallBlk eq_absCall (by decide) u pc trivial
    let w := absCallBlk.res.toState u
    have st2 := run_fold walkAbsSetupBlk eq_walkAbsSetup (by decide) w rfl trivial
    let t := walkAbsSetupBlk.res.toState w
    have rw1 : RegsPreserved [.x1,.x6,.x13] u w := SymState.regsPreserved rfl u _
    have rw2 : RegsPreserved [.x6,.x13,.x17] w t := SymState.regsPreserved rfl w _
    have rt : RegsPreserved initRegs u t := rw1.trans rw2 (by decide) (by decide)
    have rs : RegsPreserved (loadRegs ++ initRegs) s t := ru.trans rt (by decide) (by decide)
    have w6 : w.getReg .x6 = BitVec.ofNat 64 ((row91 l).top c) := by
      simp only [w, Result.toState_getReg, absCallBlk.res, RegFile.get, E.eval, u31]
      exact abs_top_eq l c hp
    have w13 : w.getReg .x13 = BitVec.ofNat 64 c := by
      simp only [w, Result.toState_getReg, absCallBlk.res, RegFile.get, E.eval, u14]
    have w16 : w.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := (rw1 .x16 (by decide)).trans x16
    have w23 : w.getReg .x23 = BitVec.ofNat 64 (tabPtr l c) :=
      (rw1 .x23 (by decide)).trans ((ru .x23 (by decide)).trans h.x23)
    have w24 : w.getReg .x24 = baseHdr l lf := (rw1 .x24 (by decide)).trans u24
    refine ⟨t, st1.trans st2, ⟨by rw [loopPC, if_neg nz, bodyIndex, if_neg hp]; rfl,
      nrKeep node rt (by decide),
      (rs _ (by decide)).trans h.x5, (rs _ (by decide)).trans h.x11, (rs _ (by decide)).trans h.x12,
      ?_, (rt _ (by decide)).trans x16, (rs _ (by decide)).trans h.x25, (rs _ (by decide)).trans h.x27,
      by rw [afterIndex, if_neg hp]; exact (rw2 .x1 (by decide)).trans rfl, ?_⟩, rt, fun _ => rfl⟩
    · simp only [t, Result.toState_getReg, walkAbsSetupBlk.res, RegFile.get, E.eval, BinOp.eval,
        w13, w24, w6, w16, baseHdr, hdr, BitVec.reduceToNat, Nat.reduceMod]
      rw [bv_ofNat_sub cnt.1 (by omega)]
      exact packHdr0_or_step _ _ _ _ _ (by omega)
    · rw [if_neg hp]
      simp only [t, Result.toState_getReg, walkAbsSetupBlk.res, RegFile.get, E.eval, BinOp.eval,
        w16, w23, BitVec.reduceToNat, Nat.reduceMod]
      rw [bv_shl_ofNat_eq _ 2 (by decide) (by omega), bv_ofNat_add, pointer, tabOffset, tabPtr, if_neg hp]
      congr 1; omega

abbrev saveRegs : List Reg := [.x6,.x7,.x10,.x14,.x15,.x22,.x23,.x30]

structure PairWrite (u t : MachineState) (i h : Nat) (x : Node) : Prop where
  mem : ∀ a : Word, a.toNat ≠ pairA i → a.toNat ≠ pairA i+40+16*h → a.toNat ≠ pairA i+48+16*h →
    t.getMem a = u.getMem a
  low : lowAt t (pairA i+40+16*h) x
  bits : t.getMem (BitVec.ofNat 64 (pairA i)) =
    if h = 0 then BitVec.ofNat 64 (nodeHiBit x) <<< 41
    else (BitVec.ofNat 64 (nodeHiBit x) <<< 42) ||| u.getMem (BitVec.ofNat 64 (pairA i))

structure RootWrite (u t : MachineState) (i : Nat) (x : Node) : Prop where
  mem : ∀ a : Word, a.toNat ≠ 0x1010+16*i → a.toNat ≠ 0x1018+16*i → t.getMem a = u.getMem a
  low : lowAt t (0x1010+16*i) x
  bits : t.getReg .x15 = u.getReg .x15 ||| (BitVec.ofNat 64 (nodeHiBit x) <<< (40+i))

def Saved (r : S54F.Row) (c : Nat) (u t : MachineState) (x : Node) : Prop :=
  if c < r.plain+6 then PairWrite u t (pairIndex r c) (memberIndex r c) x
  else RootWrite u t (c-(r.plain+6)) x

private theorem pairPtr_next (r : S54F.Row) (c : Nat) (hc : c < r.size) :
    pairPtr r (c + 1) =
      if c < r.plain + 6 then
        if memberIndex r c = 0 ∧ c + 1 ≠ r.plain then pairPtr r c else pairPtr r c + 1
      else pairPtr r c := by
  have := r.shape.1
  unfold S54F.Row.size at hc
  unfold pairPtr memberIndex
  split_ifs <;> omega

private theorem pairPtr_eq_pairIndex (r : S54F.Row) (c : Nat) (hc : c < r.plain + 6) :
    pairPtr r c = pairIndex r c := by
  unfold pairPtr pairIndex
  split_ifs <;> omega

private theorem tabPtr_next (l : Fin 4) (c : Nat) :
    tabPtr l (c + 1) = if c < (row91 l).plain then tabPtr l c else tabPtr l c + 4 * htW l := by
  unfold tabPtr
  by_cases h1 : c < (row91 l).plain
  · by_cases h2 : c + 1 < (row91 l).plain
    · simp [h1, h2]
    · have : c + 1 - (row91 l).plain = 0 := by omega
      simp [h1, h2, this]
  · have h2 : ¬ c + 1 < (row91 l).plain := by omega
    simp only [if_neg h1, if_neg h2]
    have : c + 1 - (row91 l).plain = (c - (row91 l).plain) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]; omega

set_option maxHeartbeats 400000 in
theorem chain_save (l : Fin 4) {c : Nat} {u : MachineState} {x : Node}
    (hc : c < (row91 l).size) (pc : u.pc = foldPC (afterIndex l c))
    (x8 : u.getReg .x8 = BitVec.ofNat 64 l.val)
    (x14 : u.getReg .x14 = BitVec.ofNat 64 c)
    (x22 : u.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)))
    (x23 : u.getReg .x23 = BitVec.ofNat 64 (tabPtr l c))
    (x26 : u.getReg .x26 = 0x1000#64)
    (x31 : u.getReg .x31 = BitVec.ofNat 64 (htW l - 1))
    (nd : NodeRegs u .x28 .x29 .x30 x) :
    ∃ t k, k ≤ (if c < (row91 l).plain then 19 else 24) ∧ Steps verifyImage u k k t ∧
      t.pc = foldPC (chainIndex l (c+1)) ∧
      t.getReg .x14 = BitVec.ofNat 64 (c + 1) ∧
      (c < (row91 l).plain + 6 → t.getReg .x15 = u.getReg .x15) ∧
      t.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) (c + 1))) ∧
      t.getReg .x23 = BitVec.ofNat 64 (tabPtr l (c + 1)) ∧
      RegsPreserved saveRegs u t ∧ Saved (row91 l) c u t x := by
  have shape := (row91 l).shape.1
  have hsz : (row91 l).size = (row91 l).plain + 9 := rfl
  have hw := (htL_le _ l.isLt).2.2.1
  have hw1 := (htL_le _ l.isLt).2.2.2.1
  have hsz_lt : (row91 l).size < 25 := by fin_cases l <;> decide
  -- Phase 1: advance x23 if absorbed (72..75, 4 steps) -> land at 82
  have h82 : ∃ u1 k1, k1 = (if c < (row91 l).plain then 0 else 4) ∧
      Steps verifyImage u k1 k1 u1 ∧ u1.pc = foldPC 82 ∧
      RegsPreserved [.x6,.x23] u u1 ∧ (∀ a, u1.getMem a = u.getMem a) ∧
      u1.getReg .x23 = BitVec.ofNat 64 (tabPtr l (c + 1)) := by
    by_cases hp : c < (row91 l).plain
    · rw [afterIndex, if_pos hp] at pc
      rw [if_pos hp, tabPtr_next, if_pos hp]
      exact ⟨u, 0, rfl, Steps.refl u, pc, RegsPreserved.refl _ _, fun _ => rfl, x23⟩
    · rw [afterIndex, if_neg hp] at pc
      rw [if_neg hp, tabPtr_next, if_neg hp]
      have st := run_fold absAdvBlk eq_absAdv (by decide) u pc trivial
      refine ⟨absAdvBlk.res.toState u, 4, rfl, st, rfl, SymState.regsPreserved rfl u _,
        fun _ => rfl, ?_⟩
      simp only [Result.toState_getReg, absAdvBlk.res, RegFile.get, E.eval, BinOp.eval,
        x23, x31, BitVec.reduceToNat, Nat.reduceMod]
      rw [bv_shl_ofNat_eq _ 2 (by decide) (by omega),
        show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, bv_ofNat_add]
      congr 1; omega
  obtain ⟨u1, k1, hk1, st1, p1, r1, m1, u1_23⟩ := h82
  have u1_8 : u1.getReg .x8 = BitVec.ofNat 64 l.val := (r1 .x8 (by decide)).trans x8
  have u1_14 : u1.getReg .x14 = BitVec.ofNat 64 c := (r1 .x14 (by decide)).trans x14
  have u1_15 : u1.getReg .x15 = u.getReg .x15 := r1 .x15 (by decide)
  have u1_22 : u1.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)) := (r1 .x22 (by decide)).trans x22
  have u1_26 : u1.getReg .x26 = 0x1000#64 := (r1 .x26 (by decide)).trans x26
  have u1_nd : NodeRegs u1 .x28 .x29 .x30 x := nrKeep nd r1 (by decide)
  -- Phase 2: saveHead (82..85, 4 steps)
  have st2 := run_fold saveHeadBlk eq_saveHead (by decide) u1 p1 trivial
  let u2 := saveHeadBlk.res.toState u1
  have r2 : RegsPreserved [.x7,.x10] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := fun _ => rfl
  have u2_10 : u2.getReg .x10 = BitVec.ofNat 64 (row91 l).plain := by
    simp only [u2, Result.toState_getReg, saveHeadBlk.res, RegFile.get, E.eval, BinOp.eval,
      u1_8, plain_word l]
  have u2_7 : u2.getReg .x7 = BitVec.ofNat 64 ((row91 l).plain + 6) := by
    simp only [u2, Result.toState_getReg, saveHeadBlk.res, RegFile.get, E.eval, BinOp.eval,
      u1_8, plain6_word l]
  have u2_14 : u2.getReg .x14 = BitVec.ofNat 64 c := (r2 .x14 (by decide)).trans u1_14
  have u2_15 : u2.getReg .x15 = u.getReg .x15 := (r2 .x15 (by decide)).trans u1_15
  have u2_22 : u2.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)) := (r2 .x22 (by decide)).trans u1_22
  have u2_23 : u2.getReg .x23 = BitVec.ofNat 64 (tabPtr l (c + 1)) := (r2 .x23 (by decide)).trans u1_23
  have u2_26 : u2.getReg .x26 = 0x1000#64 := (r2 .x26 (by decide)).trans u1_26
  have u2_nd : NodeRegs u2 .x28 .x29 .x30 x := nrKeep u1_nd r2 (by decide)
  have hult6 : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 ((row91 l).plain + 6)) = decide (c < (row91 l).plain + 6) := by
    simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show (row91 l).plain + 6 < 2^64 by omega)]
  have p2 : u2.pc = if (row91 l).plain + 6 ≤ c then foldPC 107 else foldPC 86 := by
    simp only [u2, Result.toState_pc, saveHeadBlk.res, E.eval, CmpOp.eval, BinOp.eval,
      u1_14, u1_8, plain6_word l, hult6]
    by_cases hrt : (row91 l).plain + 6 ≤ c
    · rw [if_pos hrt, decide_eq_false (by omega)]; rfl
    · rw [if_neg hrt, decide_eq_true (by omega)]; rfl
  -- Phase 3: save to pair or root -> land at 115
  have h115 : ∃ u3 k3, k3 ≤ (if c < (row91 l).plain then 12 else 13) ∧
      Steps verifyImage u2 k3 k3 u3 ∧ u3.pc = foldPC 115 ∧
      u3.getReg .x7 = BitVec.ofNat 64 ((row91 l).plain + 6) ∧
      u3.getReg .x14 = BitVec.ofNat 64 c ∧
      (c < (row91 l).plain + 6 → u3.getReg .x15 = u.getReg .x15) ∧
      u3.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) (c + 1))) ∧
      u3.getReg .x23 = BitVec.ofNat 64 (tabPtr l (c + 1)) ∧
      RegsPreserved [.x6,.x10,.x15,.x22,.x30] u2 u3 ∧ Saved (row91 l) c u u3 x := by
    by_cases hpair : c < (row91 l).plain + 6
    · rw [if_neg (by omega)] at p2
      have i_eq : pairPtr (row91 l) c = pairIndex (row91 l) c := pairPtr_eq_pairIndex _ _ hpair
      have hi10 : pairIndex (row91 l) c < 10 := by unfold pairIndex; split <;> omega
      -- 86..87 (plain) or 86..88 (absorbed)
      have st3a := run_fold saveSidePlainBlk eq_saveSidePlain (by decide) u2 p2 trivial
      let u2a := saveSidePlainBlk.res.toState u2
      have r2a : RegsPreserved [.x6] u2 u2a := SymState.regsPreserved rfl u2 _
      have hult : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 (row91 l).plain) = decide (c < (row91 l).plain) := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2^64 by omega),
          bv_ofNat_toNat_of_lt (show (row91 l).plain < 2^64 by omega)]
      have p2a : u2a.pc = if c < (row91 l).plain then foldPC 89 else foldPC 88 := by
        simp only [u2a, Result.toState_pc, saveSidePlainBlk.res, E.eval, CmpOp.eval, u2_14, u2_10, hult]
        by_cases hp : c < (row91 l).plain <;> simp [hp, foldPC] <;> rfl
      have h89 : ∃ u2b k2b, k2b = (if c < (row91 l).plain then 2 else 3) ∧
          Steps verifyImage u2 k2b k2b u2b ∧ u2b.pc = foldPC 89 ∧
          RegsPreserved [.x6] u2 u2b ∧ (∀ a, u2b.getMem a = u.getMem a) ∧
          u2b.getReg .x6 = BitVec.ofNat 64 (if c < (row91 l).plain then c else c - (row91 l).plain) := by
        by_cases hp : c < (row91 l).plain
        · rw [if_pos hp] at p2a ⊢
          refine ⟨u2a, 2, rfl, st3a, p2a, r2a, fun a => (m2 a).trans (m1 a), ?_⟩
          rw [if_pos hp]
          simp only [u2a, Result.toState_getReg, saveSidePlainBlk.res, RegFile.get, E.eval, u2_14]
        · rw [if_neg hp] at p2a ⊢
          have st3b := run_fold saveSideAbsBlk eq_saveSideAbs (by decide) u2a p2a trivial
          have r2ab : RegsPreserved [.x6] u2a (saveSideAbsBlk.res.toState u2a) := SymState.regsPreserved rfl u2a _
          refine ⟨saveSideAbsBlk.res.toState u2a, 3, rfl, st3a.trans st3b, rfl,
            r2a.trans r2ab (by decide) (by decide),
            fun a => (m2 a).trans (m1 a), ?_⟩
          rw [if_neg hp]
          simp only [Result.toState_getReg, saveSideAbsBlk.res, RegFile.get, E.eval, BinOp.eval,
            (r2a .x14 (by decide)).trans u2_14, (r2a .x10 (by decide)).trans u2_10]
          exact bv_ofNat_sub (by omega) (by omega)
      obtain ⟨u2b, k2b, hk2b, st2b, p2b, r2b, m2b, u2b_6⟩ := h89
      -- 89..90 sideCheck
      have st2c := run_fold sideCheckBlk eq_sideCheck (by decide) u2b p2b trivial
      let u2c := sideCheckBlk.res.toState u2b
      have r2bc : RegsPreserved [.x6] u2b u2c := SymState.regsPreserved rfl u2b _
      have r2c : RegsPreserved [.x6] u2 u2c :=
        r2b.trans r2bc (by decide) (by decide)
      have m2c : ∀ a, u2c.getMem a = u.getMem a := m2b
      have hmod1 : (BitVec.ofNat 64 (if c < (row91 l).plain then c else c - (row91 l).plain) &&& 1#64) =
          BitVec.ofNat 64 (memberIndex (row91 l) c) := by
        unfold memberIndex; split_ifs with hp
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_and, bv_ofNat_toNat_of_lt (show c < 2^64 by omega),
            BitVec.reduceToNat, Nat.and_one_is_mod, bv_ofNat_toNat_of_lt (show c % 2 < 2^64 by omega)]
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_and, bv_ofNat_toNat_of_lt (show c - (row91 l).plain < 2^64 by omega),
            BitVec.reduceToNat, Nat.and_one_is_mod, bv_ofNat_toNat_of_lt (show (c - (row91 l).plain) % 2 < 2^64 by omega)]
      have hmem_ne : (BitVec.ofNat 64 (memberIndex (row91 l) c) != 0#64) = decide (memberIndex (row91 l) c ≠ 0) := by
        rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
          bv_ofNat_toNat_of_lt (show memberIndex (row91 l) c < 2^64 by unfold memberIndex; split <;> omega)]; rfl
      have p2c : u2c.pc = if memberIndex (row91 l) c = 0 then foldPC 91 else foldPC 99 := by
        simp only [u2c, Result.toState_pc, sideCheckBlk.res, E.eval, CmpOp.eval, BinOp.eval,
          u2b_6, hmod1, hmem_ne]
        by_cases hm : memberIndex (row91 l) c = 0 <;> simp [hm] <;> rfl
      have u2c_22 : u2c.getReg .x22 = BitVec.ofNat 64 (pairA (pairIndex (row91 l) c)) := by
        rw [← i_eq]; exact (r2c .x22 (by decide)).trans u2_22
      have u2c_nd : NodeRegs u2c .x28 .x29 .x30 x := nrKeep u2_nd r2c (by decide)
      have u2c_14 : u2c.getReg .x14 = BitVec.ofNat 64 c := (r2c .x14 (by decide)).trans u2_14
      have u2c_10 : u2c.getReg .x10 = BitVec.ofNat 64 (row91 l).plain := (r2c .x10 (by decide)).trans u2_10
      have u2c_7 : u2c.getReg .x7 = BitVec.ofNat 64 ((row91 l).plain + 6) := (r2c .x7 (by decide)).trans u2_7
      have u2c_15 : u2c.getReg .x15 = u.getReg .x15 := (r2c .x15 (by decide)).trans u2_15
      have u2c_23 : u2c.getReg .x23 = BitVec.ofNat 64 (tabPtr l (c + 1)) := (r2c .x23 (by decide)).trans u2_23
      set pi := pairIndex (row91 l) c
      have pa40 : BitVec.ofNat 64 (pairA pi) + 40#64 = BitVec.ofNat 64 (pairA pi + 40) := by
        rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, bv_ofNat_add]
      have pa48 : BitVec.ofNat 64 (pairA pi) + 48#64 = BitVec.ofNat 64 (pairA pi + 48) := by
        rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add]
      have pa56 : BitVec.ofNat 64 (pairA pi) + 56#64 = BitVec.ofNat 64 (pairA pi + 56) := by
        rw [show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, bv_ofNat_add]
      have pa64 : BitVec.ofNat 64 (pairA pi) + 64#64 = BitVec.ofNat 64 (pairA pi + 64) := by
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
      by_cases hm : memberIndex (row91 l) c = 0
      · rw [if_pos hm] at p2c
        have st3 := run_fold saveLeftBlk eq_saveLeft (by decide) u2c p2c (by
          simp only [Result.obligs, saveLeftBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, BitVec.add_zero, u2c_22, pa40, pa48]
          unfold pairA
          repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
        let u3a := saveLeftBlk.res.toState u2c
        have r3a : RegsPreserved [.x6,.x30] u2c u3a := SymState.regsPreserved rfl u2c _
        have pw3a : PairWrite u u3a pi 0 x := by
          refine ⟨?_, ?_, ?_⟩
          · intro a ha hb hd
            rw [← m2c a]
            apply memEval_eq_of_ne
            simp only [saveLeftBlk.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval,
              BitVec.add_zero, u2c_22, pa40, pa48, List.not_mem_nil, false_implies, implies_true, and_true]
            unfold pairA at *
            repeat' constructor
            all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
          · rw [lowAt, Nat.mul_zero, Nat.add_zero, show pairA pi + 40 + 8 = pairA pi + 48 by omega]
            simp only [u3a, Result.toState, SymState.toState_getMem, saveLeftBlk.res, memEval,
              Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, u2c_22, pa40, pa48, u2c_nd.1, u2c_nd.2.1, if_true]
            repeat' rw [if_neg (ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega))]
            exact ⟨rfl, rfl⟩
          · simp only [u3a, Result.toState, SymState.toState_getMem, saveLeftBlk.res, memEval,
              Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, u2c_22, pa40, pa48, u2c_nd.2.2, if_true]
            rfl
        have hne_eq : (BitVec.ofNat 64 c + 1#64 != BitVec.ofNat 64 (row91 l).plain) = decide (c + 1 ≠ (row91 l).plain) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Bool.eq_iff_iff]
          simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
            bv_ofNat_toNat_of_lt (show c + 1 < 2^64 by omega),
            bv_ofNat_toNat_of_lt (show (row91 l).plain < 2^64 by omega)]
        have p3a : u3a.pc = if c + 1 ≠ (row91 l).plain then foldPC 115 else foldPC 97 := by
          simp only [u3a, Result.toState_pc, saveLeftBlk.res, E.eval, CmpOp.eval, BinOp.eval,
            u2c_14, u2c_10, hne_eq]
          by_cases hlast : c + 1 ≠ (row91 l).plain <;> simp [hlast] <;> rfl
        by_cases hlast : c + 1 ≠ (row91 l).plain
        · rw [if_pos hlast] at p3a
          refine ⟨u3a, k2b + 2 + 6, by rw [hk2b]; split_ifs <;> omega,
            (st2b.trans st2c).trans st3, p3a,
            (r3a .x7 (by decide)).trans u2c_7, (r3a .x14 (by decide)).trans u2c_14,
            fun _ => (r3a .x15 (by decide)).trans u2c_15, ?_,
            (r3a .x23 (by decide)).trans u2c_23,
            r2c.trans r3a (by decide) (by decide), ?_⟩
          · rw [pairPtr_next _ _ hc, if_pos hpair, if_pos ⟨hm, hlast⟩, i_eq]
            exact (r3a .x22 (by decide)).trans u2c_22
          · rw [Saved, if_pos hpair, hm]; exact pw3a
        · rw [if_neg hlast] at p3a
          have st3b := run_fold saveLeftIncBlk eq_saveLeftInc (by decide) u3a p3a trivial
          have r3b : RegsPreserved [.x22] u3a (saveLeftIncBlk.res.toState u3a) := SymState.regsPreserved rfl u3a _
          have r3ab : RegsPreserved [.x6,.x22,.x30] u2c (saveLeftIncBlk.res.toState u3a) := r3a.trans r3b (by decide) (by decide)
          refine ⟨saveLeftIncBlk.res.toState u3a, k2b + 2 + 6 + 2, by rw [hk2b]; split_ifs <;> omega,
            ((st2b.trans st2c).trans st3).trans st3b, rfl,
            (r3ab .x7 (by decide)).trans u2c_7, (r3ab .x14 (by decide)).trans u2c_14,
            fun _ => (r3ab .x15 (by decide)).trans u2c_15, ?_,
            (r3ab .x23 (by decide)).trans u2c_23,
            r2c.trans r3ab (by decide) (by decide), ?_⟩
          · rw [pairPtr_next _ _ hc, if_pos hpair, if_neg (fun ⟨_, h⟩ => hlast h), i_eq]
            simp only [Result.toState_getReg, saveLeftIncBlk.res, RegFile.get, E.eval, BinOp.eval,
              (r3a .x22 (by decide)).trans u2c_22]
            rw [show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, bv_ofNat_add,
              show pairA pi + 72 = pairA (pi + 1) by unfold pairA; omega]
          · rw [Saved, if_pos hpair, hm]; exact ⟨pw3a.mem, pw3a.low, pw3a.bits⟩
      · have hm1 : memberIndex (row91 l) c = 1 := by
          have : memberIndex (row91 l) c < 2 := by unfold memberIndex; split <;> omega
          omega
        rw [if_neg hm] at p2c
        have st3 := run_fold saveRightBlk eq_saveRight (by decide) u2c p2c (by
          simp only [Result.obligs, saveRightBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, BitVec.add_zero, u2c_22, pa56, pa64]
          unfold pairA
          repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
        let u3 := saveRightBlk.res.toState u2c
        have r3 : RegsPreserved [.x6,.x22,.x30] u2c u3 := SymState.regsPreserved rfl u2c _
        refine ⟨u3, k2b + 2 + 8, by rw [hk2b]; split_ifs <;> omega,
          (st2b.trans st2c).trans st3, rfl,
          (r3 .x7 (by decide)).trans u2c_7, (r3 .x14 (by decide)).trans u2c_14,
          fun _ => (r3 .x15 (by decide)).trans u2c_15, ?_,
          (r3 .x23 (by decide)).trans u2c_23,
          r2c.trans r3 (by decide) (by decide), ?_⟩
        · rw [pairPtr_next _ _ hc, if_pos hpair, if_neg (fun ⟨h, _⟩ => hm h), i_eq]
          simp only [u3, Result.toState_getReg, saveRightBlk.res, RegFile.get, E.eval, BinOp.eval,
            u2c_22]
          rw [show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, bv_ofNat_add,
            show pairA pi + 72 = pairA (pi + 1) by unfold pairA; omega]
        · rw [Saved, if_pos hpair, hm1, show pairIndex (row91 l) c = pi from rfl]
          refine ⟨?_, ?_, ?_⟩
          · intro a ha hb hd
            rw [← m2c a]
            apply memEval_eq_of_ne
            simp only [saveRightBlk.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval,
              BitVec.add_zero, u2c_22, pa56, pa64, List.not_mem_nil, false_implies, implies_true, and_true]
            unfold pairA at *
            repeat' constructor
            all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
          · rw [lowAt, show pairA pi + 40 + 16 * 1 = pairA pi + 56 by omega,
              show pairA pi + 56 + 8 = pairA pi + 64 by omega]
            simp only [u3, Result.toState, SymState.toState_getMem, saveRightBlk.res, memEval,
              Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, u2c_22, pa56, pa64, u2c_nd.1, u2c_nd.2.1, if_true]
            repeat' rw [if_neg (ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega))]
            exact ⟨rfl, rfl⟩
          · simp only [u3, Result.toState, SymState.toState_getMem, saveRightBlk.res, memEval,
              Addr.eval, E.eval, BinOp.eval, Addr.toE_eval, BitVec.add_zero, u2c_22, pa56, pa64, u2c_nd.2.2,
              if_true, Nat.one_ne_zero, ↓reduceIte]
            repeat' rw [if_neg (ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega))]
            rw [m2c]; rfl
    · -- Root save (107..114, 8 steps)
      rw [if_pos (by omega)] at p2
      set j := c - ((row91 l).plain + 6)
      have hj : c - ((row91 l).plain + 6) = j := rfl
      have hj3 : j < 3 := by omega
      have hsub : u2.getReg .x14 - u2.getReg .x7 = BitVec.ofNat 64 j := by
        rw [u2_14, u2_7]; exact bv_ofNat_sub (by omega) (by omega)
      have hbase : u2.getReg .x26 + ((u2.getReg .x14 - u2.getReg .x7) <<< ((4#64).toNat % 64)) =
          BitVec.ofNat 64 (0x1000 + 16 * j) := by
        rw [u2_26, hsub]; interval_cases j <;> rfl
      have h16 : BitVec.ofNat 64 (0x1000 + 16 * j) + 16#64 = BitVec.ofNat 64 (0x1010 + 16 * j) := by
        interval_cases j <;> rfl
      have h24 : BitVec.ofNat 64 (0x1000 + 16 * j) + 24#64 = BitVec.ofNat 64 (0x1018 + 16 * j) := by
        interval_cases j <;> rfl
      have st3 := run_fold saveRootBlk eq_saveRoot (by decide) u2 p2 (by
        simp only [Result.obligs, saveRootBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, hbase, h16, h24]
        interval_cases j <;> decide)
      let u3 := saveRootBlk.res.toState u2
      have r3 : RegsPreserved [.x6,.x10,.x15,.x30] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 8, by split_ifs <;> omega, st3, rfl,
        (r3 .x7 (by decide)).trans u2_7, (r3 .x14 (by decide)).trans u2_14,
        fun h => absurd h hpair, ?_, (r3 .x23 (by decide)).trans u2_23,
        r3.mono (by decide), ?_⟩
      · rw [pairPtr_next _ _ hc, if_neg hpair]
        exact (r3 .x22 (by decide)).trans u2_22
      · rw [Saved, if_neg hpair, hj]
        refine ⟨?_, ?_, ?_⟩
        · intro a ha hb
          rw [← m1 a, ← m2 a]
          apply memEval_eq_of_ne
          simp only [saveRootBlk.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval,
            hbase, h16, h24, List.not_mem_nil, false_implies, implies_true, and_true]
          interval_cases j <;> constructor <;> rintro rfl <;> revert ha hb <;> decide
        · rw [lowAt, show 0x1010 + 16 * j + 8 = 0x1018 + 16 * j by omega]
          simp only [u3, Result.toState, SymState.toState_getMem, saveRootBlk.res, memEval,
            Addr.eval, E.eval, BinOp.eval, hbase, h16, h24, u2_nd.1, u2_nd.2.1, if_true]
          interval_cases j <;> (try rw [if_neg (by decide)]) <;> exact ⟨rfl, trivial⟩
        · simp only [u3, Result.toState_getReg, saveRootBlk.res, RegFile.get, E.eval, BinOp.eval,
            u2_15, u2_nd.2.2, hsub]
          interval_cases j <;> rfl
  obtain ⟨u3, k3, hk3, st3, p3, u3_7, u3_14, u3_15, u3_22, u3_23, r3, hsave⟩ := h115
  -- Phase 4: loopNext (115..117, 3 steps)
  have st4 := run_fold loopNextBlk eq_loopNext (by decide) u3 p3 trivial
  let t := loopNextBlk.res.toState u3
  have r4 : RegsPreserved [.x7,.x14] u3 t := SymState.regsPreserved rfl u3 _
  have t14 : t.getReg .x14 = BitVec.ofNat 64 (c + 1) := by
    simp only [t, Result.toState_getReg, loopNextBlk.res, RegFile.get, E.eval, BinOp.eval,
      u3_14, bv_ofNat_add]
  have hult_sz : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (row91 l).size) =
      decide (c + 1 < (row91 l).size) := by
    simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c + 1 < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show (row91 l).size < 2^64 by omega)]
  have tpc : t.pc = foldPC (chainIndex l (c + 1)) := by
    simp only [t, Result.toState_pc, loopNextBlk.res, E.eval, CmpOp.eval, BinOp.eval,
      u3_14, u3_7, bv_ofNat_add, show (row91 l).plain + 6 + 3 = (row91 l).size by omega, hult_sz,
      chainIndex]
    by_cases hlt : c + 1 < (row91 l).size <;> simp [hlt] <;> rfl
  have r12 : RegsPreserved [.x6,.x7,.x10,.x23] u u2 := r1.trans r2 (by decide) (by decide)
  have r13 : RegsPreserved saveRegs u u3 := r12.trans r3 (by decide) (by decide)
  have r14 : RegsPreserved saveRegs u t := r13.trans r4 (by decide) (by decide)
  refine ⟨t, k1 + 4 + k3 + 3, by rw [hk1]; split_ifs at hk3 ⊢ <;> omega,
    ((st1.trans st2).trans st3).trans st4, tpc, t14,
    fun hp => (r4 .x15 (by decide)).trans (u3_15 hp),
    (r4 .x22 (by decide)).trans u3_22, (r4 .x23 (by decide)).trans u3_23, r14, ?_⟩
  unfold Saved at hsave ⊢
  split_ifs at hsave ⊢
  · exact ⟨hsave.mem, hsave.low, hsave.bits⟩
  · obtain ⟨hm, hl, hb⟩ := hsave
    exact ⟨hm, hl, (r4 .x15 (by decide)).trans hb⟩

variable {r : S54F.Row} {u t : MachineState} {c tree i : Nat} {w : Nat → Node} {v : S54F.Table}

theorem Saved.frame {x : Node} (h : Saved r c u t x) (hc : c < r.size) :
    MemEqOutside chRng u t ∧ t.getMem 0x1008#64 = u.getMem 0x1008#64 ∧
    (c < r.plain+6 → ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x1020+8*i)) = u.getMem (BitVec.ofNat 64 (0x1020+8*i))) := by
  have := r.shape.1
  unfold S54F.Row.size at hc
  unfold Saved at h
  split at h
  · have mem := h.mem
    have ix : pairIndex r c < 10 := by unfold pairIndex; split <;> omega
    have hh : memberIndex r c ≤ 1 := by unfold memberIndex; split <;> omega
    simp only [pairA] at mem
    refine ⟨fun a ha => ?_,?_,fun _ j hj => ?_⟩
    · have := ha (0x3600,0x38d0) (by simp)
      apply mem <;> omega
    · apply mem <;> simp only [BitVec.reduceToNat] <;> omega
    ·
      apply mem <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · refine ⟨fun a ha => ?_,?_,by omega⟩
    · have := ha (0x1000,0x1060) (by simp)
      apply h.mem <;> omega
    · apply h.mem <;> simp only [BitVec.reduceToNat] <;> omega

theorem pair_slots (r : S54F.Row) {c i : Nat} (hi : i < r.m+3) :
    (r.left i = c ↔ c < r.plain+6 ∧ pairIndex r c = i ∧ memberIndex r c = 0) ∧
    (¬r.pad i → (r.left i+1 = c ↔ c < r.plain+6 ∧ pairIndex r c = i ∧ memberIndex r c = 1)) ∧
    (c < r.plain+6 → pairIndex r c = i → memberIndex r c = 1 → ¬r.pad i) := by
  have := r.shape.1
  unfold S54F.Row.left S54F.Row.pad pairIndex memberIndex
  split_ifs <;> omega

theorem pair_preserve {x : Node} (hc : c < r.size) (hi : i < r.m+3) (save : Saved r c u t x)
    (other : c < r.plain+6 → pairIndex r c ≠ i) :
    ∀ d ≤ 64, t.getMem (BitVec.ofNat 64 (pairA i+d)) = u.getMem (BitVec.ofNat 64 (pairA i+d)) := by
  have := r.shape.1
  intro d hd
  unfold Saved at save
  split at save
  next h =>
    have := other h
    have : memberIndex r c ≤ 1 := by unfold memberIndex; split <;> omega
    apply save.mem <;> unfold pairA <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  next h =>
    apply save.mem <;> unfold pairA <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    all_goals
      have bound : c - (r.plain+6) < 3 := by unfold S54F.Row.size at hc; omega
      omega

set_option maxHeartbeats 480000 in
theorem pair_update (hc : c < r.size) (hi : i < r.m+3) (old : PairAt r tree c v i u)
    (save : Saved r c u t (w (r.top c))) : PairAt r tree (c+1) (Function.update v c w) i t := by
  obtain ⟨le,re,pad⟩ := pair_slots (c := c) r hi
  have shape := r.shape.1
  by_cases same : c < r.plain+6 ∧ pairIndex r c = i
  · have wr := save
    rw [Saved,if_pos same.1,same.2] at wr
    have hh : memberIndex r c ≤ 1 := by unfold memberIndex; split <;> omega
    by_cases h : memberIndex r c = 0
    · have eq := le.mpr ⟨same.1,same.2,h⟩
      rw [h] at wr
      have fst : (r.pair (Function.update v c w) i).1 = w (r.top c) := by
        simp [S54F.Row.pair,S54F.Row.endAt,eq]
      refine ⟨?_,fun _ => ?_,?_,fun _ => ?_⟩
      · rw [wr.mem,old.treeWord] <;> unfold pairA <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
      · rw [fst]; exact wr.low
      · intro second
        have hp : r.pad i := second.resolve_right (by omega)
        have before := old.snd (Or.inl hp)
        simp only [S54F.Row.pair,if_pos hp,lowAt] at before ⊢
        rw [wr.mem,wr.mem (BitVec.ofNat 64 (pairA i+56+8))]
        · exact before
        all_goals unfold pairA; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · rw [wr.bits,if_pos rfl,fst,if_neg (by omega),upperPair]
        rw [show (BitVec.ofNat 64 (nodeHiBit 0) <<< 42) = 0#64 by decide,BitVec.or_zero]
    · have one : memberIndex r c = 1 := by omega
      have hp := pad same.1 same.2 one
      have eq := (re hp).mpr ⟨same.1,same.2,one⟩
      rw [one] at wr
      have fst : (r.pair (Function.update v c w) i).1 = (r.pair v i).1 := by
        simp [S54F.Row.pair,S54F.Row.endAt,Function.update_of_ne (show r.left i ≠ c by omega)]
      have snd : (r.pair (Function.update v c w) i).2 = w (r.top c) := by
        simp [S54F.Row.pair,S54F.Row.endAt,if_neg hp,eq]
      refine ⟨?_,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
      · rw [wr.mem,old.treeWord] <;> unfold pairA <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
      · rw [fst,lowAt,wr.mem,wr.mem (BitVec.ofNat 64 (pairA i+40+8))]
        · exact old.fst (by omega)
        all_goals unfold pairA; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · rw [snd]; exact wr.low
      · rw [wr.bits,if_neg (by decide),old.bits (by omega),if_neg (by omega),fst,
          if_pos (by omega),snd,upperPair,upperPair,
          show (BitVec.ofNat 64 (nodeHiBit 0) <<< 42) = 0#64 by decide,BitVec.or_zero,BitVec.or_comm]
  · have other : c < r.plain+6 → pairIndex r c ≠ i := fun h e => same ⟨h,e⟩
    have keep := pair_preserve hc hi save other
    have ne : r.left i ≠ c := fun eq => same ⟨(le.mp eq).1,(le.mp eq).2.1⟩
    have ne2 : ¬r.pad i → r.left i+1 ≠ c := by
      intro hp eq
      obtain ⟨a,b,_⟩ := (re hp).mp eq
      exact same ⟨a,b⟩
    have pair : r.pair (Function.update v c w) i = r.pair v i := by
      unfold S54F.Row.pair S54F.Row.endAt
      rw [Function.update_of_ne ne]
      split
      · rfl
      next h => rw [Function.update_of_ne (ne2 h)]
    refine ⟨(keep 16 (by decide)).trans old.treeWord,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [pair,lowAt,show pairA i+40+8=pairA i+48 by omega,keep 40 (by decide),keep 48 (by decide)]
      exact old.fst (by omega)
    · rw [pair,lowAt,show pairA i+56+8=pairA i+64 by omega,keep 56 (by decide),keep 64 (by decide)]
      exact old.snd (by by_cases hp : r.pad i; exact Or.inl hp; have h2 := h.resolve_left hp; have := ne2 hp; exact Or.inr (by omega))
    · rw [pair,show pairA i=pairA i+0 by rfl,keep 0 (by decide),Nat.add_zero,old.bits (by omega)]
      by_cases hp : r.pad i
      · simp [S54F.Row.pair,hp]
      · have := ne2 hp
        by_cases before : r.left i+1 < c
        · rw [if_pos before, if_pos (by omega)]
        · rw [if_neg before, if_neg (by omega)]

theorem root_prefix (r : S54F.Row) (v : S54F.Table) (w : Nat → Node)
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

theorem root_extend (l : Fin 4) {lf : Nat} {s : MachineState}
    (hc : c < (row91 l).size) (lo : (row91 l).plain+6 ≤ c)
    (x15 : s.getReg .x15 = baseHdr l lf |||
      (BitVec.ofNat 64 (hiMaskOf (((row91 l).roots v).take (c - ((row91 l).plain+6)))) <<< 40))
    (words : ∀ i < c - ((row91 l).plain+6), lowAt s (0x1010 + 16*i) (((row91 l).roots v).getD i 0))
    (u15 : u.getReg .x15 = s.getReg .x15)
    (fmem : ∀ p, Clean l c p → u.getMem p = s.getMem p)
    (save : Saved (row91 l) c u t (w ((row91 l).top c))) :
    let n := c+1 - ((row91 l).plain+6)
    let roots := (row91 l).roots (Function.update v c w)
    t.getReg .x15 = baseHdr l lf ||| (BitVec.ofNat 64 (hiMaskOf (roots.take n)) <<< 40) ∧
    ∀ i < n, lowAt t (0x1010 + 16*i) (roots.getD i 0) := by
  intro n roots
  let j := c-((row91 l).plain+6)
  let xs := ((row91 l).roots v).take j
  have j3 : j < 3 := by unfold j; unfold S54F.Row.size at hc; omega
  have ne : n = j+1 := by unfold n j; omega
  have len : xs.length = j := by unfold xs; rw [List.length_take,
      show ((row91 l).roots v).length = 3 from rfl, min_eq_left (by omega)]
  have he : roots.take (j+1) = xs ++ [w ((row91 l).top c)] := root_prefix _ _ _ lo hc
  rw [Saved,if_neg (by omega)] at save
  change RootWrite u t j _ at save
  rw [ne,he,save.bits]
  constructor
  · rw [u15, x15, BitVec.or_assoc, ← next_high _ _ (by omega), len]
  · intro i hi
    have read (ys : List Node) (m : Nat) (lt : i < m) : (ys.take m).getD i 0 = ys.getD i 0 := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_take,lt]
    rw [← read roots _ hi,he]
    by_cases earlier : i < j
    · rw [List.getD_append _ _ _ _ (by omega),read _ _ earlier]
      have keep (d : Nat) (hd : d = 0x1010+16*i ∨ d = 0x1010+16*i+8) :
          t.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
        have small : (BitVec.ofNat 64 d).toNat = d := bv_ofNat_toNat_of_lt (by omega)
        rw [save.mem _ (by rw [small]; omega) (by rw [small]; omega)]
        apply fmem
        rw [Clean,small]
        refine ⟨by omega,fun st => ?_⟩
        simp only [sourceAt,if_neg (show ¬c < (row91 l).plain by omega),pairA]
        omega
      rw [lowAt,keep _ (Or.inl rfl),keep _ (Or.inr rfl)]
      exact words i earlier
    · rw [List.getD_append_right _ _ _ _ (by omega),show i = j by omega,len,Nat.sub_self]
      exact save.low

abbrev walkChainRegs : List Reg := [.x1,.x6,.x7,.x10,.x13,.x16,.x17,.x20,.x21,.x28,.x29,.x30]

private theorem Buffers.of_mem {l : Fin 4} {tree c : Nat} {v : S54F.Table} {s u : MachineState}
    (b : Buffers l tree c v s) (h : ∀ a, Clean l c a → u.getMem a = s.getMem a) :
    Buffers l tree c v u := by
  have hb := Buffers.keep b (t := {u with regs := s.regs}) ⟨RegsPreserved.refl _ _, h⟩
  exact ⟨hb.ro, hb.treeWord, hb.zeros, fun i hi => let p := hb.pairs i hi; ⟨p.treeWord, p.fst, p.snd, p.bits⟩⟩

theorem advance (V : Env s0 gd p authTop) (l : Fin 4) {lf : Nat} {s : MachineState} {ds : List Nat}
    (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s)
    (freg : RegsPreserved walkChainRegs s u) (fmem : ∀ p, Clean l c p → u.getMem p = s.getMem p)
    (u20 : u.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (c + 1)))
    (u21 : u.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l) + 32 * (c + 1)))
    (pc : t.pc = foldPC (chainIndex l (c+1)))
    (t14 : t.getReg .x14 = BitVec.ofNat 64 (c + 1))
    (t15 : c < (row91 l).plain + 6 → t.getReg .x15 = u.getReg .x15)
    (t22 : t.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) (c + 1))))
    (t23 : t.getReg .x23 = BitVec.ofNat 64 (tabPtr l (c + 1)))
    (rg : RegsPreserved saveRegs u t)
    (save : Saved (row91 l) c u t (w ((row91 l).top c))) :
    ChainAt s0 l tree lf ds (c+1) (Function.update v c w) t ∧
    RegsPreserved lfClob s t ∧ MemEqOutside chRng s t := by
  have regs : RegsPreserved (walkChainRegs ++ saveRegs) s t := freg.trans rg (by decide) (by decide)
  obtain ⟨ft,treeKeep,zeroKeep⟩ := save.frame hc
  have wf : WalkFrame l c s {u with regs := s.regs} := ⟨RegsPreserved.refl _ _, fmem⟩
  have mem := wf.mem.trans ft
  have data : Buffers l tree c v u := Buffers.of_mem ⟨V.rodata h.fr,h.treeWord,h.zeros,h.pairs⟩ fmem
  refine ⟨⟨pc,h.fr.step mem (by simp),h.lr.keep regs (by decide),?_,
    (regs _ (by decide)).trans h.x5,(regs _ (by decide)).trans h.x11,
    (regs _ (by decide)).trans h.x12,t14,?_,
    (rg .x20 (by decide)).trans u20,(rg .x21 (by decide)).trans u21,t22,t23,
    (regs _ (by decide)).trans h.x24,(regs _ (by decide)).trans h.x25,
    (regs _ (by decide)).trans h.x26,(regs _ (by decide)).trans h.x27,
    (regs _ (by decide)).trans h.x31,treeKeep.trans data.treeWord,
    fun lt i hi => (zeroKeep (by omega) i hi).trans (data.zeros (by omega) i hi),
    fun i hi => pair_update hc hi (data.pairs i hi) save,?_⟩,regs.mono (by decide),mem⟩
  · intro i hi
    have bound := (htL_le _ l.isLt).1
    refine (mem _ ?_).trans (h.dig i hi)
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)]
    simp only [chRng, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  · by_cases hp : c < (row91 l).plain + 6
    · have h0 : c + 1 - ((row91 l).plain + 6) = 0 := by omega
      have h0' : c - ((row91 l).plain + 6) = 0 := by omega
      rw [h0, List.take_zero, t15 hp, freg .x15 (by decide), h.x15, h0', List.take_zero]
    · exact (root_extend l hc (by omega) h.x15 h.words (freg .x15 (by decide)) fmem save).1
  · intro i hi
    exact (root_extend l hc (by omega) h.x15 h.words (freg .x15 (by decide)) fmem save).2 i hi

theorem chain_walk (V : Env s0 gd p authTop) (l : Fin 4) {lf : Nat} {s : MachineState} {ds : List Nat}
    (hlo : lf < 1024) (ok : WotsOK l ds) (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) :
    SimRun verifyImage s ((row91 l).walkM (address tree lf) v c (ds.getD c 0)
      ((row91 l).start (fun i => ds.getD i 0) c) (sent p l c))
      ((if c < (row91 l).plain then 22 else 21) + 24*ds.getD c 0)
      (fun t w k => t.pc = foldPC (afterIndex l c) ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧
        RegsPreserved walkChainRegs s t ∧ (∀ p, Clean l c p → t.getMem p = s.getMem p) ∧
        t.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (c + 1)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l) + 32 * (c + 1)) ∧
        Cost k ((if c < (row91 l).plain then 22 else 21) + 24*ds.getD c 0) (ds.getD c 0)) := by
  obtain ⟨u,su,pu,nd,x16,u20,u21,ru,mu⟩ := chain_load V l ok hc h
  by_cases nz : ds.getD c 0 = 0
  · rw [if_pos nz] at pu
    rw [nz,S54F.Row.walkM]
    refine (SimRun.of_steps_val _ su).conseq (by split_ifs <;> decide) ?_
    rintro t w k ⟨rfl,rfl,rfl⟩ _
    exact ⟨pu,nd,ru.mono (by decide),fun a _ => mu a,u20,u21,
      costMono (costSteps _ _) (by split_ifs <;> decide) (by decide)⟩
  rw [if_neg nz] at pu
  obtain ⟨z,sz,hz,rz,mz⟩ := chain_start_run V l hlo ok hc h nz pu nd x16 ru mu
  have f : WalkFrame l c u z := ⟨rz.mono (by decide), fun a _ => mz a⟩
  have height : (row91 l).start (fun i => ds.getD i 0) c + ds.getD c 0 = (row91 l).top c :=
    Nat.sub_add_cancel (validDigit l ok hc).1
  have data : Buffers l tree c v z :=
    Buffers.of_mem ⟨V.rodata h.fr,h.treeWord,h.zeros,h.pairs⟩ (fun a _ => (mz a).trans (mu a))
  have run := walk_run l hlo hc _ _ height data hz
  refine (SimRun.steps_then (su.trans sz) run).conseq (by split_ifs <;> omega) ?_
  rintro t w k ⟨k',⟨pt,nt,ft,ct⟩,_,rfl⟩ _
  have fr : RegsPreserved (.x1 :: walkRegs) u t := (f.trans ft).1
  refine ⟨pt, nt, ru.trans fr (by decide) (by decide),
    fun p hp => (ft.2 p hp).trans ((mz p).trans (mu p)),
    (fr .x20 (by decide)).trans u20, (fr .x21 (by decide)).trans u21,
    costMono (costAdd (costSteps _ _) ct) (by split_ifs <;> omega) (by omega)⟩

theorem chain_spec : ChainSpec := by
  intro s0 gd p authTop V l s tree lf ds v c hlo ok hc h
  refine ((chain_walk V l hlo ok hc h).then_steps_var (M := if c < (row91 l).plain then 19 else 24)
    (Q := _) ?_).conseq (by unfold walkBudget; split_ifs <;> omega) (fun _ _ _ a _ => a)
  rintro u w k ⟨pu,nd,freg,fmem,u20,u21,ck⟩ _
  obtain ⟨t,j,hj,run,pt,t14,t15,t22,t23,rt,save⟩ := chain_save l hc pu
    ((freg .x8 (by decide)).trans h.lr.x8) ((freg .x14 (by decide)).trans h.x14)
    ((freg .x22 (by decide)).trans h.x22) ((freg .x23 (by decide)).trans h.x23)
    ((freg .x26 (by decide)).trans h.x26) ((freg .x31 (by decide)).trans h.x31) nd
  obtain ⟨at',regs,mem⟩ := advance V l hc h freg fmem u20 u21 pt t14 t15 t22 t23 rt save
  refine ⟨_,_,_,hj,run,at',regs,mem,?_⟩
  by_cases hp : c < (row91 l).plain
  · rw [if_pos hp] at ck hj
    exact costMono (costAdd ck (costSteps _ _)) (by unfold walkBudget; omega) (by omega)
  · rw [if_neg hp] at ck hj
    exact costMono (costAdd ck (costSteps _ _)) (by unfold walkBudget; omega) (by omega)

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
