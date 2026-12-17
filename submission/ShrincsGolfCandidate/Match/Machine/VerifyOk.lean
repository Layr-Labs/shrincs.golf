-- Modified 2026-12-17 (Yukon, link V1): verifier fold rolled into counted pair/mask loops (829 -> 214 words), after ty-perbole's PR 1006 (submission d31e404c); fold code and proofs adapted from their files; base Yukon link U3 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-16. Use counted verifier chain, pair and table cursors.
-- Modified 2026-12-16. Share verifier pair saves using the x17 pair pointer.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share verifier chain header and pointer setup across both schedules.
-- Modified 2026-12-16 by ty-perbole. Share indexed verifier-chain loads.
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
  have len : bodyIndex l c + 2 ≤ 214 := by unfold storeIndex at bound; split at bound <;> omega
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
  have bound : endIndex l c + 1 ≤ 214 := by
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

/-! ### Entry and exit instructions for each unrolled chain -/

def location (r : Reg) (a : Nat) : Addr := ⟨some (.reg r),BitVec.ofNat 64 a⟩

abbrev loadRegs : List Reg := [.x1,.x10,.x13,.x16,.x17,.x28,.x29,.x30]
abbrev launchRegs : List Reg := [.x1,.x13,.x17]

structure SetupRegs (l : Fin 4) (c : Nat) (s : MachineState) : Prop where
  ra : s.getReg .x1 = foldPC (afterIndex l c)
  idx : s.getReg .x13 = BitVec.ofNat 64 c
  tab : s.getReg .x17 = if c < (row91 l).plain then 0#64
    else BitVec.ofNat 64 (tabBase l) + BitVec.ofNat 64 ((c-(row91 l).plain)*(htW l*4))

/-- One load of the chain number, one optional table address, and a linking
jump. The plain path executes the missing third instruction at index 148. -/
def launchN (l : Fin 4) (c : Nat) := if c < (row91 l).plain then 2 else 3

def launchResult (l : Fin 4) (c : Nat) : Result :=
  let rs := RegFile.init.set .x13 (addC (.reg .x14) (BitVec.ofNat 64 (c-cursor14 l c)))
  let rs := if c < (row91 l).plain then rs else rs.set .x17 (.reg .x23)
  let link := rs.set .x1 (.c (foldPC (afterIndex l c)))
  ⟨⟨link,[],[]⟩,.c (foldPC (if c < (row91 l).plain then 148 else 149)),
    .jump,launchN l c,launchN l c⟩

def launchAt (l : Fin 4) (c : Nat) : Prop :=
  let i := chainIndex l c
  let n := launchN l c
  i+n ≤ 214 ∧ symRun {} (foldPiece i n) (foldPC i) n = some (launchResult l c)

shrincs_block clearPlain := symRun {} (foldPiece 148 1) (foldPC 148) 1
shrincs_block indexedLoad := symRun {} (foldPiece 149 9) (foldPC 149) 9

section
-- Keep the independent symbolic executions from competing for memory.
set_option Elab.async false
set_option maxHeartbeats 850000
private theorem evenLaunch0 (c : Nat) (lo : 0 ≤ c) (hi : c < 4) : launchAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenLaunch4 (c : Nat) (lo : 4 ≤ c) (hi : c < 8) : launchAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenLaunch8 (c : Nat) (lo : 8 ≤ c) (hi : c < 12) : launchAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenLaunch12 (c : Nat) (lo : 12 ≤ c) (hi : c < 17) : launchAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenLaunch17 (c : Nat) (lo : 17 ≤ c) (hi : c < 21) : launchAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenLaunch (c : Nat) (hc : c < 21) : launchAt 0 c := by
  by_cases h0 : c < 4
  · exact evenLaunch0 c (by omega) h0
  by_cases h4 : c < 8
  · exact evenLaunch4 c (by omega) h4
  by_cases h8 : c < 12
  · exact evenLaunch8 c (by omega) h8
  by_cases h12 : c < 17
  · exact evenLaunch12 c (by omega) h12
  exact evenLaunch17 c (by omega) hc

private theorem oddLaunch0 (c : Nat) (lo : 0 ≤ c) (hi : c < 4) : launchAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddLaunch4 (c : Nat) (lo : 4 ≤ c) (hi : c < 8) : launchAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddLaunch8 (c : Nat) (lo : 8 ≤ c) (hi : c < 13) : launchAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddLaunch13 (c : Nat) (lo : 13 ≤ c) (hi : c < 18) : launchAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddLaunch18 (c : Nat) (lo : 18 ≤ c) (hi : c < 22) : launchAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddLaunch (c : Nat) (hc : c < 22) : launchAt 1 c := by
  by_cases h0 : c < 4
  · exact oddLaunch0 c (by omega) h0
  by_cases h4 : c < 8
  · exact oddLaunch4 c (by omega) h4
  by_cases h8 : c < 13
  · exact oddLaunch8 c (by omega) h8
  by_cases h13 : c < 18
  · exact oddLaunch13 c (by omega) h13
  exact oddLaunch18 c (by omega) hc

end

theorem checkedLaunch (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) : launchAt l c := by
  fin_cases l
  exacts [evenLaunch c hc, oddLaunch c hc, evenLaunch c hc, oddLaunch c hc]


def pairSite (h : Nat) := if h = 0 then 136 else 141
def pairRet (h : Nat) := if h = 0 then 140 else 147

/-- The chain has already returned. Reuse x1 for the save return link
and copy the current pair address from x15 to x17. -/
def pairCall (h : Nat) (pc : Word) : Result :=
  let rs := RegFile.init.set .x17 (.reg .x15)
  ⟨⟨rs.set .x1 (.c pc),[],[]⟩,.c (foldPC (pairSite h)),.jump,2,2⟩

def pairResult (h : Nat) (pc : Word) : Result :=
  let a := location .x17 0
  let b := location .x17 (40+16*h)
  let d := location .x17 (48+16*h)
  let bit := E.bin .sll (.reg .x30) (.c (BitVec.ofNat 64 (41+h)))
  let high := if h = 0 then bit else E.bin .or bit a.toE.ld
  let rs := RegFile.init.set .x30 high
  let rs := if h = 0 then rs else rs.set .x6 a.toE.ld
  ⟨⟨rs,[(a,high),(d,.reg .x29),(b,.reg .x28)],[.valid a 8,.valid d 8,.valid b 8]⟩,
    .c pc,.fuel,4+2*h,4+2*h⟩

private theorem pair_checked (h : Nat) (hh : h ≤ 1) :
    pairSite h + (4+2*h) ≤ 214 ∧
    symRun {} (foldPiece (pairSite h) (4+2*h)) (foldPC (pairSite h)) (4+2*h) =
      some (pairResult h (foldPC (pairRet h))) ∧
    foldWords[pairRet h]? = some 0x00008067#32 := by
  interval_cases h <;> exact ⟨by decide,rfl,rfl⟩

def rootResult (h : Nat) (pc : Word) : Result :=
  let b := location .x26 (16+16*h)
  let d := location .x26 (24+16*h)
  let bit := E.bin .sll (.reg .x30) (.c (BitVec.ofNat 64 (40+h)))
  let high := E.bin .or (.reg (if h = 0 then .x24 else .x15)) bit
  ⟨⟨(RegFile.init.set .x30 bit).set .x15 high,[(d,.reg .x29),(b,.reg .x28)],
    [.valid d 8,.valid b 8]⟩,.c pc,.fuel,4,4⟩

def endResult (l : Fin 4) (c : Nat) : Result :=
  let pc := foldPC (postSaveIndex l c)
  if c < (row91 l).plain+6 then pairCall (memberIndex (row91 l) c) pc
  else rootResult (c-((row91 l).plain+6)) pc

def partsAt (l : Fin 4) (c : Nat) : Prop :=
  let j := afterIndex l c
  let k := (endResult l c).steps
  j+k ≤ 214 ∧ symRun {} (foldPiece j k) (foldPC j) k = some (endResult l c)

section
-- Keep the independent symbolic executions from competing for memory.
set_option Elab.async false
set_option maxHeartbeats 850000
private theorem evenParts0 (c : Nat) (lo : 0 ≤ c) (hi : c < 4) : partsAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenParts4 (c : Nat) (lo : 4 ≤ c) (hi : c < 8) : partsAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenParts8 (c : Nat) (lo : 8 ≤ c) (hi : c < 12) : partsAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenParts12 (c : Nat) (lo : 12 ≤ c) (hi : c < 17) : partsAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenParts17 (c : Nat) (lo : 17 ≤ c) (hi : c < 21) : partsAt 0 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem evenParts (c : Nat) (hc : c < 21) : partsAt 0 c := by
  by_cases h0 : c < 4
  · exact evenParts0 c (by omega) h0
  by_cases h4 : c < 8
  · exact evenParts4 c (by omega) h4
  by_cases h8 : c < 12
  · exact evenParts8 c (by omega) h8
  by_cases h12 : c < 17
  · exact evenParts12 c (by omega) h12
  exact evenParts17 c (by omega) hc

private theorem oddParts0 (c : Nat) (lo : 0 ≤ c) (hi : c < 4) : partsAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddParts4 (c : Nat) (lo : 4 ≤ c) (hi : c < 8) : partsAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddParts8 (c : Nat) (lo : 8 ≤ c) (hi : c < 13) : partsAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddParts13 (c : Nat) (lo : 13 ≤ c) (hi : c < 18) : partsAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddParts18 (c : Nat) (lo : 18 ≤ c) (hi : c < 22) : partsAt 1 c := by
  interval_cases c <;> exact ⟨by decide,rfl⟩

private theorem oddParts (c : Nat) (hc : c < 22) : partsAt 1 c := by
  by_cases h0 : c < 4
  · exact oddParts0 c (by omega) h0
  by_cases h4 : c < 8
  · exact oddParts4 c (by omega) h4
  by_cases h8 : c < 13
  · exact oddParts8 c (by omega) h8
  by_cases h13 : c < 18
  · exact oddParts13 c (by omega) h13
  exact oddParts18 c (by omega) hc

end

theorem checkedParts (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) : partsAt l c := by
  fin_cases l
  exacts [evenParts c hc, oddParts c hc, evenParts c hc, oddParts c hc]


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

theorem launch_setup (l : Fin 4) {tree lf c : Nat} {s : MachineState}
    {ds : List Nat} {v : S54F.Table} (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = foldPC 149 ∧ SetupRegs l c t ∧
      RegsPreserved launchRegs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨lim,sym⟩ := checkedLaunch l c hc
  have run := piece_run sym lim s h.pc trivial
  let u := (launchResult l c).toState s
  have link : u.getReg .x1 = foldPC (afterIndex l c) := rfl
  have le : cursor14 l c ≤ c := by
    unfold cursor14
    split <;> omega
  have idx : u.getReg .x13 = BitVec.ofNat 64 c := by
    by_cases plain : c < (row91 l).plain
    all_goals simp only [u,Result.toState_getReg,launchResult,plain,↓reduceIte,RegFile.set,
      RegFile.get,addC_eval,E.eval,h.loop.x14,bv_ofNat_add,Nat.add_sub_of_le le]
  have kept : RegsPreserved launchRegs s u := by
    unfold u launchResult
    split <;> exact SymState.regsPreserved rfl _ _
  have pos : u.pc = foldPC (if c < (row91 l).plain then 148 else 149) := rfl
  change Steps verifyImage s (launchN l c) (launchN l c) u at run
  unfold launchN at run
  by_cases plain : c < (row91 l).plain
  · rw [if_pos plain] at run pos
    have clear := piece_run clearPlain (by decide) u pos trivial
    have rg : RegsPreserved [.x17] u (clearPlain.res.toState u) :=
      SymState.regsPreserved rfl _ _
    exact ⟨_,run.trans clear,rfl,⟨link,idx,by rw [if_pos plain]; rfl⟩,
      kept.trans rg (by decide) (by decide),fun _ => rfl⟩
  · rw [if_neg plain] at run pos
    refine ⟨u,run,pos,⟨link,idx,?_⟩,kept,fun _ => rfl⟩
    have bound : c - (row91 l).plain ≤ 8 := by unfold S54F.Row.size at hc; omega
    simp only [u,Result.toState_getReg,launchResult,if_neg plain,RegFile.set,RegFile.get,
      E.eval,h.loop.x23,cursor23,min_eq_left bound,bv_ofNat_add]

/-- The shared load first fetches all three words of the node. Only then
does it form the digit address in x16 and branch to the common return. -/
theorem chain_load (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s : MachineState} {ds : List Nat} {v : S54F.Table}
    (ok : WotsOK l ds) (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s) :
    ∃ t k, k ≤ (if ds.getD c 0 = 0 then 13 else 12) ∧ Steps verifyImage s k k t ∧
      t.pc = (if ds.getD c 0 = 0 then foldPC (afterIndex l c) else foldPC 158) ∧
      NodeRegs t .x28 .x29 .x30 (sent p l c) ∧ t.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) ∧
      RegsPreserved loadRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ SetupRegs l c t := by
  obtain ⟨u,su,pu,q,ru,mu⟩ := launch_setup l hc h
  have cL : c < htL l := hc.trans_eq (row91 l).shape.2.1
  have len := htL_le _ l.isLt
  have cnt := validDigit l ok hc
  have ix : 1+htChainOff l+c < 133 := by omega
  have src : u.getReg .x21 + (u.getReg .x13 <<< 5) =
      BitVec.ofNat 64 (slotA (1+htChainOff l+c)) := by
    rw [ru .x21 (by decide),h.x21,q.idx,bv_shl_ofNat_eq c 5 (by decide) (by omega),bv_ofNat_add]
    congr 1; unfold slotA; omega
  have addr : u.getReg .x20 + (u.getReg .x13 <<< 3) =
      ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c) := by
    rw [ru .x20 (by decide),h.x20,q.idx,bv_shl_ofNat_eq c 3 (by decide) (by omega)]
    rw [show c*2^3 = 8*c by omega]
  have node := V.node h.fr _ _ (V.sig.chains _ ix)
    (by unfold slotA Saf; omega) (by unfold slotA Saf; omega) (by unfold slotA Saf; omega)
  have dig := h.dig c cL
  have run := piece_run indexedLoad (by decide) u pu (by
    simp only [Result.obligs,indexedLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,BitVec.reduceToNat,Nat.reduceMod,BitVec.add_zero,src,addr,
      show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl,bv_ofNat_add,slotA]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  let z := indexedLoad.res.toState u
  have rz : RegsPreserved [.x10,.x16,.x28,.x29,.x30] u z := SymState.regsPreserved rfl _ _
  have rg : RegsPreserved loadRegs s z := ru.trans rz (by decide) (by decide)
  have live : SetupRegs l c z := ⟨q.ra,q.idx,q.tab⟩
  have nd : NodeRegs z .x28 .x29 .x30 (sent p l c) := by
    refine ⟨?_,?_,?_⟩
    · change u.getMem (u.getReg .x21 + (u.getReg .x13 <<< 5)) = _
      rw [src,mu]; exact node.1
    · change u.getMem (u.getReg .x21 + (u.getReg .x13 <<< 5) + BitVec.ofNat 64 8) = _
      rw [src,bv_ofNat_add,mu]; exact node.2.1
    · change u.getMem (u.getReg .x21 + (u.getReg .x13 <<< 5) + BitVec.ofNat 64 16) = _
      rw [src,bv_ofNat_add,mu]; exact node.2.2
  have d : z.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := by
    change u.getMem (u.getReg .x20 + (u.getReg .x13 <<< 3)) = _
    rw [addr,mu]; exact dig
  have pos : z.pc = (if ds.getD c 0 = 0 then foldPC 188 else foldPC 158) := by
    have eq : BitVec.ofNat 64 (ds.getD c 0) = 0#64 ↔ ds.getD c 0 = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    change (if (z.getReg .x16 == 0#64) = true then foldPC 188 else foldPC 158) = _
    simp only [d,beq_iff_eq,eq]
  have sz : Steps verifyImage s 12 12 z := su.trans run
  by_cases zero : ds.getD c 0 = 0
  · rw [if_pos zero] at pos
    have ret := Steps.of_ret codeAt_fold 188 rfl z pos
    rw [live.ra,foldPC_mask] at ret
    rw [if_pos zero,if_pos zero]
    exact ⟨_,13,le_rfl,sz.trans ret,rfl,⟨nd.1,nd.2.1,nd.2.2⟩,d,fun r hr => rg r hr,
      fun a => mu a,⟨live.ra,live.idx,live.tab⟩⟩
  · rw [if_neg zero] at pos
    rw [if_neg zero,if_neg zero]
    exact ⟨z,12,le_rfl,sz,pos,nd,d,rg,fun a => mu a,live⟩

shrincs_block chainHeader := symRun {} (foldPiece 158 11) (foldPC 158) 11
shrincs_block chainPlain := symRun {} (foldPiece 169 1) (foldPC 169) 1
shrincs_block chainTable := symRun {} (foldPiece 189 2) (foldPC 189) 2

/- The width and cut are descriptor words 4 and 7. SLTU subtracts one
from the top precisely when the current chain is below the cut. -/
set_option maxHeartbeats 1600000 in
private theorem setup_top (l : Fin 4) (c : Nat) (hc : c < 22) :
    BitVec.ofNat 64 (htW l) + 18446744073709551615#64 -
      (if (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 (htCut l)) then (1 : Word) else 0) =
      BitVec.ofNat 64 ((row91 l).top c) := by
  fin_cases l <;> interval_cases c <;> decide

private theorem table_nonzero (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) :
    BitVec.ofNat 64 (tabBase l) +
      BitVec.ofNat 64 ((c-(row91 l).plain)*(htW l*4)) ≠ 0#64 := by
  have b := tabBounds l
  have hm : MEMORY_BYTES = 2^24 := rfl
  have low : 0 < tabBase l := lt_of_lt_of_le (by decide) b.2.1
  have i : c - (row91 l).plain < 9 := by unfold S54F.Row.size at hc; omega
  have le := Nat.mul_le_mul_right (htW l*4) i.le
  rw [Nat.mul_comm 4] at b
  rw [bv_ofNat_add,ne_eq,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
  change _ ≠ (0 : Nat)
  omega

private theorem init_tail (l : Fin 4) (c n : Nat) {v : MachineState}
    (pc : v.pc = if c < (row91 l).plain then foldPC 169 else foldPC 189)
    (tab : v.getReg .x17 = if c < (row91 l).plain then 0#64 else
      BitVec.ofNat 64 (tabBase l) + BitVec.ofNat 64 ((c-(row91 l).plain)*(htW l*4)))
    (x16 : v.getReg .x16 = BitVec.ofNat 64 n) (hn : n < 54)
    (x26 : v.getReg .x26 = 0x1000#64) :
    ∃ t j, j ≤ 2 ∧ Steps verifyImage v j j t ∧ t.pc = foldPC (bodyIndex l c) ∧
      RegsPreserved [.x10,.x17] v t ∧ (∀ q, t.getMem q = v.getMem q) ∧
      (if c < (row91 l).plain then t.getReg .x10 = 0x1000#64 else t.getReg .x17 = pointer l c n) := by
  unfold bodyIndex
  by_cases plain : c < (row91 l).plain
  · rw [if_pos plain] at pc
    simp only [if_pos plain]
    exact ⟨_,1,by decide,piece_run chainPlain (by decide) v pc trivial,rfl,
      SymState.regsPreserved rfl v _,fun _ => rfl,x26⟩
  · rw [if_neg plain] at pc tab
    simp only [if_neg plain]
    refine ⟨_,2,le_rfl,piece_run chainTable (by decide) v pc trivial,rfl,
      SymState.regsPreserved rfl v _,fun _ => rfl,?_⟩
    change v.getReg .x17 + (v.getReg .x16 <<< (2 : Nat)) = _
    rw [tab,x16,bv_shl_ofNat_eq _ 2 (by decide) (by omega),bv_ofNat_add,bv_ofNat_add,pointer,tabOffset]
    congr 1; omega

abbrev initRegs : List Reg := [.x6,.x7,.x10,.x13,.x17]

set_option maxHeartbeats 1200000 in
theorem chain_start_run (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s u : MachineState} {ds : List Nat} {v : S54F.Table}
    (hlo : lf < 1024) (ok : WotsOK l ds) (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) (nz : ds.getD c 0 ≠ 0)
    (pc : u.pc = foldPC 158)
    (node : NodeRegs u .x28 .x29 .x30 (sent p l c))
    (x16 : u.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0))
    (ru : RegsPreserved loadRegs s u) (mu : ∀ a, u.getMem a = s.getMem a)
    (a : SetupRegs l c u) :
    ∃ t j, j ≤ 13 ∧ Steps verifyImage u j j t ∧
      WalkAt l lf c ((row91 l).start (fun i => ds.getD i 0) c) (ds.getD c 0) (sent p l c) t ∧
      RegsPreserved initRegs u t ∧ ∀ q, t.getMem q = u.getMem q := by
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
  have start := piece_run chainHeader (by decide) u pc (by
    simp only [Result.obligs,chainHeader.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      addr4,addr7,and_true]
    exact ⟨ofNat_valid (by omega) (by omega),ofNat_valid (by omega) (by omega)⟩)
  let w := chainHeader.res.toState u
  have pos : w.pc = if c < (row91 l).plain then foldPC 169 else foldPC 189 := by
    change (if u.getReg .x17 != 0#64 then foldPC 189 else foldPC 169) = _
    by_cases plain : c < (row91 l).plain
    · rw [a.tab,if_pos plain,if_pos plain]; rfl
    · simp only [a.tab,if_neg plain,bne_iff_ne,if_pos (table_nonzero l c hc)]
  have header : w.getReg .x13 =
      packHdr0 0 KIND_F_HT l lf c ((row91 l).start (fun i => ds.getD i 0) c) 0 := by
    have x24 := (ru .x24 (by decide)).trans h.x24
    have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr
    change ((u.getReg .x13 <<< (28 : Nat)) ||| u.getReg .x24) |||
      ((u.getMem (u.getReg .x9 + 32#64) + 18446744073709551615#64 -
      (if (u.getReg .x13).ult (u.getMem (u.getReg .x9 + 56#64)) then (1 : Word) else 0) -
        u.getReg .x16) <<< (33 : Nat)) = _
    rw [width,cut,a.idx,x24,baseHdr,hdr,setup_top l c (by omega),x16,bv_ofNat_sub cnt.1 (by omega)]
    exact packHdr0_or_step _ _ _ _ _ (by omega)
  have rw' : RegsPreserved initRegs u w := SymState.regsPreserved rfl u _
  obtain ⟨t,k,hk,wt,pt,rt,mt,src⟩ := init_tail l c (ds.getD c 0) pos a.tab x16
    (by omega) ((ru _ (by decide)).trans h.x26)
  have keep : RegsPreserved initRegs u t :=
    rw'.trans rt (fun _ e => e) (by decide)
  have rs : RegsPreserved (.x1 :: walkRegs) s t := ru.trans keep (by decide) (by decide)
  refine ⟨t,11+k,by omega,start.trans wt,⟨by rw [loopPC,if_neg nz]; exact pt,
    nrKeep node keep (by decide),(rs _ (by decide)).trans h.x5,
    (rs _ (by decide)).trans h.x11,(rs _ (by decide)).trans h.x12,
    (rt _ (by decide)).trans header,(keep _ (by decide)).trans x16,
    (rs _ (by decide)).trans h.x25,(rs _ (by decide)).trans h.x27,
    (keep _ (by decide)).trans a.ra,src⟩,keep,fun q => mt q⟩

abbrev saveRegs : List Reg := [.x1,.x6,.x15,.x17,.x30]

structure PairWrite (u t : MachineState) (i h : Nat) (x : Node) : Prop where
  mem : ∀ a : Word, a.toNat ≠ pairA i → a.toNat ≠ pairA i+40+16*h → a.toNat ≠ pairA i+48+16*h →
    t.getMem a = u.getMem a
  low : lowAt t (pairA i+40+16*h) x
  bits : t.getMem (BitVec.ofNat 64 (pairA i)) =
    if h = 0 then BitVec.ofNat 64 (nodeHiBit x) <<< 41
    else (BitVec.ofNat 64 (nodeHiBit x) <<< 42) ||| u.getMem (BitVec.ofNat 64 (pairA i))

  x15 : t.getReg .x15 = u.getReg .x15

structure RootWrite (u t : MachineState) (i : Nat) (x : Node) : Prop where
  mem : ∀ a : Word, a.toNat ≠ 0x1010+16*i → a.toNat ≠ 0x1018+16*i → t.getMem a = u.getMem a
  low : lowAt t (0x1010+16*i) x
  bits : t.getReg .x15 = u.getReg (if i = 0 then .x24 else .x15) |||
    (BitVec.ofNat 64 (nodeHiBit x) <<< (40+i))

private theorem pair_write {u : MachineState} {x : Node} {i h : Nat} (hi : i < 10) (hh : h ≤ 1)
    (pc : Word) (x17 : u.getReg .x17 = BitVec.ofNat 64 (pairA i)) (nd : NodeRegs u .x28 .x29 .x30 x) :
    let r := pairResult h pc
    r.obligs u ∧ r.steps ≤ 6 ∧ r.cycles = r.steps ∧ RegsPreserved [.x6,.x30] u (r.toState u) ∧
      PairWrite u (r.toState u) i h x := by
  have addr (a : Nat) : (location .x17 a).eval u = BitVec.ofNat 64 (pairA i+a) := by
    change u.getReg .x17 + _ = _
    rw [x17]; exact bv_ofNat_add _ _
  have x0 := addr 0
  have x1 := addr (40+16*h)
  have x2 := addr (48+16*h)
  rw [Nat.add_zero] at x0
  rw [← Nat.add_assoc] at x1 x2
  refine ⟨?_,by change 4+2*h ≤ 6; omega,rfl,?_,?_,?_,?_,?_⟩
  · simp only [Result.obligs,pairResult,Oblig.all,Oblig.holds,addr,pairA]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega)
  · interval_cases h <;> exact SymState.regsPreserved rfl u _
  · intro a ha hb hd
    apply memEval_eq_of_ne
    simp only [pairResult,List.forall_mem_cons,x0,x1,x2,List.not_mem_nil,false_implies,implies_true,and_true]
    unfold pairA at *
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [lowAt,show pairA i+40+16*h+8=pairA i+48+16*h by omega]
    simp only [Result.toState,SymState.toState_getMem,pairResult,memEval,x0,x1,x2,E.eval,nodeLo0,
      nd.1,nd.2.1,pairA,if_true]
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl⟩
  · simp only [Result.toState,SymState.toState_getMem,pairResult,memEval,x0,pairA,if_true]
    interval_cases h <;> simp only [Nat.zero_ne_one,Nat.one_ne_zero,↓reduceIte,E.eval,BinOp.eval,
      Addr.toE_eval,x0,nd.2.2] <;> rfl

  · interval_cases h <;> rfl

private theorem pair_run {u : MachineState} {x : Node} {i h j next : Nat}
    (hi : i < 10) (hh : h ≤ 1) (lim : j+2 ≤ 214)
    (sym : symRun {} (foldPiece j 2) (foldPC j) 2 = some (pairCall h (foldPC next)))
    (pc : u.pc = foldPC j) (x15 : u.getReg .x15 = BitVec.ofNat 64 (pairA i))
    (nd : NodeRegs u .x28 .x29 .x30 x) :
    ∃ t k, k ≤ 9 ∧ Steps verifyImage u k k t ∧ t.pc = foldPC next ∧
      RegsPreserved saveRegs u t ∧ PairWrite u t i h x := by
  have enter := piece_run sym lim u pc trivial
  let v := (pairCall h (foldPC next)).toState u
  have rv : RegsPreserved [.x1,.x17] u v := SymState.regsPreserved rfl u _
  have pv : v.pc = foldPC (pairSite h) := rfl
  have link : v.getReg .x1 = foldPC next := rfl
  have ptr : v.getReg .x17 = BitVec.ofNat 64 (pairA i) := x15
  obtain ⟨bound,code,ret⟩ := pair_checked h hh
  obtain ⟨ob,_,_,rt,out⟩ := pair_write hi hh (foldPC (pairRet h)) ptr (nrKeep nd rv (by decide))
  have body := piece_run code bound v pv ob
  let w := (pairResult h (foldPC (pairRet h))).toState v
  have pw : w.pc = foldPC (pairRet h) := rfl
  have back := Steps.of_ret codeAt_fold (pairRet h) ret w pw
  have ra : w.getReg .x1 = foldPC next := (rt _ (by decide)).trans link
  rw [ra,foldPC_mask] at back
  have rg : RegsPreserved saveRegs u w := rv.trans rt (by decide) (by decide)
  refine ⟨_,2+(4+2*h)+1,by omega,(enter.trans body).trans back,rfl,fun r hr => rg r hr,?_⟩
  exact ⟨out.mem,out.low,out.bits,out.x15⟩

private theorem root_write {u : MachineState} {x : Node} {i : Nat} (hi : i < 3)
    (pc : Word) (x26 : u.getReg .x26 = 0x1000#64) (nd : NodeRegs u .x28 .x29 .x30 x) :
    let r := rootResult i pc
    r.obligs u ∧ RegsPreserved saveRegs u (r.toState u) ∧ RootWrite u (r.toState u) i x := by
  refine ⟨?_,SymState.regsPreserved rfl u _,?_,?_,?_⟩
  · interval_cases i <;> simp only [Result.obligs,rootResult,Oblig.all,Oblig.holds,location,Addr.eval,E.eval,x26] <;> decide
  · intro a ha hb
    apply memEval_eq_of_ne
    simp only [rootResult,List.forall_mem_cons,location,Addr.eval,E.eval,x26,List.not_mem_nil,false_implies,implies_true,and_true]
    interval_cases i <;> constructor <;> rintro rfl <;> revert ha hb <;> decide
  · interval_cases i <;> simp only [lowAt,Result.toState,SymState.toState_getMem,rootResult,memEval,
      location,Addr.eval,E.eval,x26,nd.1,nd.2.1] <;> exact ⟨rfl,rfl⟩
  · interval_cases i <;> rw [← nd.2.2] <;> rfl

def Saved (r : S54F.Row) (c : Nat) (u t : MachineState) (x : Node) : Prop :=
  if c < r.plain+6 then PairWrite u t (pairIndex r c) (memberIndex r c) x
  else RootWrite u t (c-(r.plain+6)) x

theorem chain_save (l : Fin 4) {c : Nat} {u : MachineState} {x : Node}
    (hc : c < (row91 l).size) (pc : u.pc = foldPC (afterIndex l c))
    (x15 : c < (row91 l).plain+6 →
      u.getReg .x15 = BitVec.ofNat 64 (pairA (pairIndex (row91 l) c)))
    (x26 : u.getReg .x26 = 0x1000#64)
    (nd : NodeRegs u .x28 .x29 .x30 x) :
    ∃ t k, k ≤ 9 ∧ Steps verifyImage u k k t ∧ t.pc = foldPC (postSaveIndex l c) ∧
      RegsPreserved saveRegs u t ∧ Saved (row91 l) c u t x := by
  obtain ⟨len,sym⟩ := checkedParts l c hc
  have shape := (row91 l).shape.1
  unfold S54F.Row.size at hc
  unfold endResult at len sym
  unfold Saved
  split_ifs at len sym ⊢
  · exact pair_run (i := pairIndex (row91 l) c) (h := memberIndex (row91 l) c)
      (j := afterIndex l c) (next := postSaveIndex l c)
      (by unfold pairIndex; split <;> omega) (by unfold memberIndex; split <;> omega)
      len sym pc (x15 (by assumption)) nd
  · obtain ⟨ob,rg,p⟩ := root_write (i := c-((row91 l).plain+6)) (by omega)
      (foldPC (postSaveIndex l c)) x26 nd
    exact ⟨_,4,by decide,piece_run sym len u pc ob,rfl,rg,p⟩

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
    (x24 : s.getReg .x24 = baseHdr l lf)
    (bits : (row91 l).plain+6 < c → s.getReg .x15 = baseHdr l lf |||
      (BitVec.ofNat 64 (hiMaskOf (((row91 l).roots v).take (c - ((row91 l).plain+6)))) <<< 40))
    (words : ∀ i < c - ((row91 l).plain+6), lowAt s (0x1010 + 16*i) (((row91 l).roots v).getD i 0))
    (frame : WalkFrame l c s u)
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
  · have prev : u.getReg (if j = 0 then .x24 else .x15) = baseHdr l lf |||
        (BitVec.ofNat 64 (hiMaskOf xs) <<< 40) := by
      split
      next h =>
        rw [frame.1 _ (by decide),x24,show xs = [] by simp [xs,h]]
        exact BitVec.or_zero.symm
      next h => exact (frame.1 _ (by decide)).trans (bits (by unfold j at h; omega))
    rw [prev,BitVec.or_assoc,← next_high _ _ (by omega),len]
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
        apply frame.2
        rw [Clean,small]
        refine ⟨by omega,fun st => ?_⟩
        simp only [sourceAt,if_neg (show ¬c < (row91 l).plain by omega),pairA]
        omega
      rw [lowAt,keep _ (Or.inl rfl),keep _ (Or.inr rfl)]
      exact words i earlier
    · rw [List.getD_append_right _ _ _ _ (by omega),show i = j by omega,len,Nat.sub_self]
      exact save.low

section
set_option Elab.async false
set_option maxHeartbeats 1600000
shrincs_block progress79 := symRun {} (foldPiece 79 4) (foldPC 79) 4
shrincs_block progress83 := symRun {} (foldPiece 83 2) (foldPC 83) 2
shrincs_block progress89 := symRun {} (foldPiece 89 4) (foldPC 89) 4
shrincs_block progress93 := symRun {} (foldPiece 93 1) (foldPC 93) 1
shrincs_block progress99 := symRun {} (foldPiece 99 1) (foldPC 99) 1
shrincs_block progress105 := symRun {} (foldPiece 105 5) (foldPC 105) 5
shrincs_block progress117 := symRun {} (foldPiece 117 1) (foldPC 117) 1
shrincs_block progress125 := symRun {} (foldPiece 125 1) (foldPC 125) 1

private abbrev TailPost (l : Fin 4) (c : Nat) (s : MachineState) : Prop :=
  ∃ t k, k ≤ 5 + (if c = 11 then 2 else 0) ∧ Steps verifyImage s k k t ∧
    t.pc = foldPC (chainIndex l (c+1)) ∧ LoopAt l (c+1) t ∧
    RegsPreserved [.x6,.x14,.x15,.x23,.x31] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
    ((row91 l).plain+6 ≤ c → t.getReg .x15 = s.getReg .x15)

private abbrev cert_skip (l : Fin 4) (c : Nat) : Prop :=
  0 ≤ 5 + (if c = 11 then 2 else 0) ∧
  postSaveIndex l c = chainIndex l (c+1) ∧
  (BitVec.ofNat 64 (cursor14 l c)) = (BitVec.ofNat 64 (cursor14 l (c+1))) ∧
  (c+1 < (row91 l).plain+6 → (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) = (BitVec.ofNat 64 (pairA (pairIndex (row91 l) (c+1))))) ∧
  (BitVec.ofNat 64 (cursor23 l c)) = (BitVec.ofNat 64 (cursor23 l (c+1))) ∧
  ((row91 l).plain ≤ c+1 → (row91 l).plain ≤ c)

private theorem follow_skip (l : Fin 4) (c : Nat) (s : MachineState)
    (hp : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) (cert : cert_skip l c) : TailPost l c s := by
  obtain ⟨bound,beginAt,newA,newB,newD,keepF⟩ := cert
  rw [beginAt] at hp
  refine ⟨s,0,bound,Steps.refl s,hp,⟨?_,?_,?_,?_⟩,RegsPreserved.refl _ s,fun _ => rfl,?_⟩
  · change s.getReg .x14 = _
    rw [h.x14,newA]
  · intro lt
    change s.getReg .x15 = _
    rw [h.x15 (by omega),newB lt]
  · change s.getReg .x23 = _
    rw [h.x23,newD]
  · intro le
    exact h.x31 (keepF le)
  · intro; rfl

private abbrev cert_again (l : Fin 4) (c : Nat) : Prop :=
  4 ≤ 5 + (if c = 11 then 2 else 0) ∧
  postSaveIndex l c = 79 ∧
  (BitVec.ofNat 64 (cursor14 l c)) + 2#64 = (BitVec.ofNat 64 (cursor14 l (c+1))) ∧
  (c+1 < (row91 l).plain+6 → (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) + 72#64 = (BitVec.ofNat 64 (pairA (pairIndex (row91 l) (c+1))))) ∧
  (BitVec.ofNat 64 (cursor23 l c)) = (BitVec.ofNat 64 (cursor23 l (c+1))) ∧
  c < (row91 l).plain+6 ∧
  ((row91 l).plain ≤ c+1 → (row91 l).plain ≤ c) ∧
  (if (BinOp.sltu.eval ((BitVec.ofNat 64 (cursor14 l c)) + 2#64) 12#64 != 0#64) = true then foldPC 71 else foldPC 83) = foldPC (chainIndex l (c+1))

private theorem follow_again (l : Fin 4) (c : Nat) (s : MachineState)
    (hp : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) (cert : cert_again l c) : TailPost l c s := by
  obtain ⟨bound,beginAt,newA,newB,newD,early,keepF,jump79⟩ := cert
  rw [beginAt] at hp
  have st79 := piece_run progress79 (by decide) s hp trivial
  let v79 := progress79.res.toState s
  have rg79 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] s v79 := SymState.regsPreserved rfl s _
  have p79 : v79.pc = (if (BinOp.sltu.eval (s.getReg .x14 + 2#64) 12#64 != 0#64) = true then foldPC 71 else foldPC 83) := by rfl
  rw [h.x14,jump79] at p79
  refine ⟨v79,4,bound,st79,p79,⟨?_,?_,?_,?_⟩,rg79,fun _ => rfl,?_⟩
  · change s.getReg .x14 + 2#64 = _
    rw [h.x14,newA]
  · intro lt
    change s.getReg .x15 + 72#64 = _
    rw [h.x15 (by omega),newB lt]
  · change s.getReg .x23 = _
    rw [h.x23,newD]
  · intro le
    exact h.x31 (keepF le)
  · omega

private abbrev cert_even (l : Fin 4) (c : Nat) : Prop :=
  7 ≤ 5 + (if c = 11 then 2 else 0) ∧
  postSaveIndex l c = 79 ∧
  (BitVec.ofNat 64 (cursor14 l c)) + 2#64 = (BitVec.ofNat 64 (cursor14 l (c+1))) ∧
  (c+1 < (row91 l).plain+6 → (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) + 72#64 = (BitVec.ofNat 64 (pairA (pairIndex (row91 l) (c+1))))) ∧
  (BitVec.ofNat 64 (cursor23 l c)) = (BitVec.ofNat 64 (cursor23 l (c+1))) ∧
  c < (row91 l).plain+6 ∧
  216#64 = (BitVec.ofNat 64 (htW l * 4)) ∧
  (if (BinOp.sltu.eval ((BitVec.ofNat 64 (cursor14 l c)) + 2#64) 12#64 != 0#64) = true then foldPC 71 else foldPC 83) = foldPC 83 ∧
  (if ((BitVec.ofNat 64 (l.val)) &&& 1#64 == 0#64) = true then foldPC 93 else foldPC 85) = foldPC 93 ∧
  foldPC 94 = foldPC (chainIndex l (c+1))

private theorem follow_even (l : Fin 4) (c : Nat) (s : MachineState)
    (hp : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) (cert : cert_even l c) : TailPost l c s := by
  obtain ⟨bound,beginAt,newA,newB,newD,early,setF,jump79,jump83,jump93⟩ := cert
  rw [beginAt] at hp
  have st79 := piece_run progress79 (by decide) s hp trivial
  let v79 := progress79.res.toState s
  have rg79 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] s v79 := SymState.regsPreserved rfl s _
  have p79 : v79.pc = (if (BinOp.sltu.eval (s.getReg .x14 + 2#64) 12#64 != 0#64) = true then foldPC 71 else foldPC 83) := by rfl
  rw [h.x14,jump79] at p79
  have st83 := piece_run progress83 (by decide) v79 p79 trivial
  let v83 := progress83.res.toState v79
  have rg83 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] v79 v83 := SymState.regsPreserved rfl v79 _
  have p83 : v83.pc = (if (s.getReg .x8 &&& 1#64 == 0#64) = true then foldPC 93 else foldPC 85) := by rfl
  rw [x8,jump83] at p83
  have st93 := piece_run progress93 (by decide) v83 p83 trivial
  let v93 := progress93.res.toState v83
  have rg93 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] v83 v93 := SymState.regsPreserved rfl v83 _
  have p93 : v93.pc = _ := (show v93.pc = foldPC 94 from rfl).trans jump93
  refine ⟨v93,7,bound,((st79.trans st83).trans st93),p93,⟨?_,?_,?_,?_⟩,((rg79.trans (c := [.x6,.x14,.x15,.x23,.x31]) rg83 (by decide) (by decide)).trans (c := [.x6,.x14,.x15,.x23,.x31]) rg93 (by decide) (by decide)),fun _ => rfl,?_⟩
  · change s.getReg .x14 + 2#64 = _
    rw [h.x14,newA]
  · intro lt
    change s.getReg .x15 + 72#64 = _
    rw [h.x15 (by omega),newB lt]
  · change s.getReg .x23 = _
    rw [h.x23,newD]
  · intro le
    exact setF
  · omega

private abbrev cert_odd (l : Fin 4) (c : Nat) : Prop :=
  6 ≤ 5 + (if c = 11 then 2 else 0) ∧
  postSaveIndex l c = 79 ∧
  (BitVec.ofNat 64 (cursor14 l c)) + 2#64 = (BitVec.ofNat 64 (cursor14 l (c+1))) ∧
  (c+1 < (row91 l).plain+6 → (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) + 72#64 = (BitVec.ofNat 64 (pairA (pairIndex (row91 l) (c+1))))) ∧
  (BitVec.ofNat 64 (cursor23 l c)) = (BitVec.ofNat 64 (cursor23 l (c+1))) ∧
  c < (row91 l).plain+6 ∧
  ((row91 l).plain ≤ c+1 → (row91 l).plain ≤ c) ∧
  (if (BinOp.sltu.eval ((BitVec.ofNat 64 (cursor14 l c)) + 2#64) 12#64 != 0#64) = true then foldPC 71 else foldPC 83) = foldPC 83 ∧
  (if ((BitVec.ofNat 64 (l.val)) &&& 1#64 == 0#64) = true then foldPC 93 else foldPC 85) = foldPC (chainIndex l (c+1))

private theorem follow_odd (l : Fin 4) (c : Nat) (s : MachineState)
    (hp : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) (cert : cert_odd l c) : TailPost l c s := by
  obtain ⟨bound,beginAt,newA,newB,newD,early,keepF,jump79,jump83⟩ := cert
  rw [beginAt] at hp
  have st79 := piece_run progress79 (by decide) s hp trivial
  let v79 := progress79.res.toState s
  have rg79 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] s v79 := SymState.regsPreserved rfl s _
  have p79 : v79.pc = (if (BinOp.sltu.eval (s.getReg .x14 + 2#64) 12#64 != 0#64) = true then foldPC 71 else foldPC 83) := by rfl
  rw [h.x14,jump79] at p79
  have st83 := piece_run progress83 (by decide) v79 p79 trivial
  let v83 := progress83.res.toState v79
  have rg83 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] v79 v83 := SymState.regsPreserved rfl v79 _
  have p83 : v83.pc = (if (s.getReg .x8 &&& 1#64 == 0#64) = true then foldPC 93 else foldPC 85) := by rfl
  rw [x8,jump83] at p83
  refine ⟨v83,6,bound,(st79.trans st83),p83,⟨?_,?_,?_,?_⟩,(rg79.trans (c := [.x6,.x14,.x15,.x23,.x31]) rg83 (by decide) (by decide)),fun _ => rfl,?_⟩
  · change s.getReg .x14 + 2#64 = _
    rw [h.x14,newA]
  · intro lt
    change s.getReg .x15 + 72#64 = _
    rw [h.x15 (by omega),newB lt]
  · change s.getReg .x23 = _
    rw [h.x23,newD]
  · intro le
    exact h.x31 (keepF le)
  · omega

private abbrev cert_extra (l : Fin 4) (c : Nat) : Prop :=
  4 ≤ 5 + (if c = 11 then 2 else 0) ∧
  postSaveIndex l c = 89 ∧
  (BitVec.ofNat 64 (cursor14 l c)) + 1#64 = (BitVec.ofNat 64 (cursor14 l (c+1))) ∧
  (c+1 < (row91 l).plain+6 → (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) + 72#64 = (BitVec.ofNat 64 (pairA (pairIndex (row91 l) (c+1))))) ∧
  (BitVec.ofNat 64 (cursor23 l c)) = (BitVec.ofNat 64 (cursor23 l (c+1))) ∧
  c < (row91 l).plain+6 ∧
  172#64 = (BitVec.ofNat 64 (htW l * 4)) ∧
  foldPC 94 = foldPC (chainIndex l (c+1))

private theorem follow_extra (l : Fin 4) (c : Nat) (s : MachineState)
    (hp : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) (cert : cert_extra l c) : TailPost l c s := by
  obtain ⟨bound,beginAt,newA,newB,newD,early,setF,jump89⟩ := cert
  rw [beginAt] at hp
  have st89 := piece_run progress89 (by decide) s hp trivial
  let v89 := progress89.res.toState s
  have rg89 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] s v89 := SymState.regsPreserved rfl s _
  have p89 : v89.pc = _ := (show v89.pc = foldPC 94 from rfl).trans jump89
  refine ⟨v89,4,bound,st89,p89,⟨?_,?_,?_,?_⟩,rg89,fun _ => rfl,?_⟩
  · change s.getReg .x14 + 1#64 = _
    rw [h.x14,newA]
  · intro lt
    change s.getReg .x15 + 72#64 = _
    rw [h.x15 (by omega),newB lt]
  · change s.getReg .x23 = _
    rw [h.x23,newD]
  · intro le
    exact setF
  · omega

private abbrev cert_fst (l : Fin 4) (c : Nat) : Prop :=
  1 ≤ 5 + (if c = 11 then 2 else 0) ∧
  postSaveIndex l c = 99 ∧
  (BitVec.ofNat 64 (cursor14 l c)) = (BitVec.ofNat 64 (cursor14 l (c+1))) ∧
  (c+1 < (row91 l).plain+6 → (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) = (BitVec.ofNat 64 (pairA (pairIndex (row91 l) (c+1))))) ∧
  (BitVec.ofNat 64 (cursor23 l c)) + (BitVec.ofNat 64 (htW l * 4)) = (BitVec.ofNat 64 (cursor23 l (c+1))) ∧
  (row91 l).plain ≤ c ∧
  ((row91 l).plain ≤ c+1 → (row91 l).plain ≤ c) ∧
  foldPC 100 = foldPC (chainIndex l (c+1))

private theorem follow_fst (l : Fin 4) (c : Nat) (s : MachineState)
    (hp : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) (cert : cert_fst l c) : TailPost l c s := by
  obtain ⟨bound,beginAt,newA,newB,newD,late,keepF,jump99⟩ := cert
  rw [beginAt] at hp
  have st99 := piece_run progress99 (by decide) s hp trivial
  let v99 := progress99.res.toState s
  have rg99 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] s v99 := SymState.regsPreserved rfl s _
  have p99 : v99.pc = _ := (show v99.pc = foldPC 100 from rfl).trans jump99
  refine ⟨v99,1,bound,st99,p99,⟨?_,?_,?_,?_⟩,rg99,fun _ => rfl,?_⟩
  · change s.getReg .x14 = _
    rw [h.x14,newA]
  · intro lt
    change s.getReg .x15 = _
    rw [h.x15 (by omega),newB lt]
  · change s.getReg .x23 + s.getReg .x31 = _
    rw [h.x23,h.x31 late,newD]
  · intro le
    exact h.x31 (keepF le)
  · intro; rfl

private abbrev cert_snd (l : Fin 4) (c : Nat) : Prop :=
  5 ≤ 5 + (if c = 11 then 2 else 0) ∧
  postSaveIndex l c = 105 ∧
  (BitVec.ofNat 64 (cursor14 l c)) + 2#64 = (BitVec.ofNat 64 (cursor14 l (c+1))) ∧
  (c+1 < (row91 l).plain+6 → (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) + 72#64 = (BitVec.ofNat 64 (pairA (pairIndex (row91 l) (c+1))))) ∧
  (BitVec.ofNat 64 (cursor23 l c)) + (BitVec.ofNat 64 (htW l * 4)) = (BitVec.ofNat 64 (cursor23 l (c+1))) ∧
  c < (row91 l).plain+6 ∧
  (row91 l).plain ≤ c ∧
  ((row91 l).plain ≤ c+1 → (row91 l).plain ≤ c) ∧
  (if (BinOp.sltu.eval ((BitVec.ofNat 64 (cursor14 l c)) + 2#64) 18#64 != 0#64) = true then foldPC 94 else foldPC 110) = foldPC (chainIndex l (c+1))

private theorem follow_snd (l : Fin 4) (c : Nat) (s : MachineState)
    (hp : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) (cert : cert_snd l c) : TailPost l c s := by
  obtain ⟨bound,beginAt,newA,newB,newD,early,late,keepF,jump105⟩ := cert
  rw [beginAt] at hp
  have st105 := piece_run progress105 (by decide) s hp trivial
  let v105 := progress105.res.toState s
  have rg105 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] s v105 := SymState.regsPreserved rfl s _
  have p105 : v105.pc = (if (BinOp.sltu.eval (s.getReg .x14 + 2#64) 18#64 != 0#64) = true then foldPC 94 else foldPC 110) := by rfl
  rw [h.x14,jump105] at p105
  refine ⟨v105,5,bound,st105,p105,⟨?_,?_,?_,?_⟩,rg105,fun _ => rfl,?_⟩
  · change s.getReg .x14 + 2#64 = _
    rw [h.x14,newA]
  · intro lt
    change s.getReg .x15 + 72#64 = _
    rw [h.x15 (by omega),newB lt]
  · change s.getReg .x23 + s.getReg .x31 = _
    rw [h.x23,h.x31 late,newD]
  · intro le
    exact h.x31 (keepF le)
  · omega

private abbrev cert_root0 (l : Fin 4) (c : Nat) : Prop :=
  1 ≤ 5 + (if c = 11 then 2 else 0) ∧
  postSaveIndex l c = 117 ∧
  (BitVec.ofNat 64 (cursor14 l c)) = (BitVec.ofNat 64 (cursor14 l (c+1))) ∧
  (c+1 < (row91 l).plain+6 → (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) = (BitVec.ofNat 64 (pairA (pairIndex (row91 l) (c+1))))) ∧
  (BitVec.ofNat 64 (cursor23 l c)) + (BitVec.ofNat 64 (htW l * 4)) = (BitVec.ofNat 64 (cursor23 l (c+1))) ∧
  (row91 l).plain ≤ c ∧
  ((row91 l).plain ≤ c+1 → (row91 l).plain ≤ c) ∧
  foldPC 118 = foldPC (chainIndex l (c+1))

private theorem follow_root0 (l : Fin 4) (c : Nat) (s : MachineState)
    (hp : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) (cert : cert_root0 l c) : TailPost l c s := by
  obtain ⟨bound,beginAt,newA,newB,newD,late,keepF,jump117⟩ := cert
  rw [beginAt] at hp
  have st117 := piece_run progress117 (by decide) s hp trivial
  let v117 := progress117.res.toState s
  have rg117 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] s v117 := SymState.regsPreserved rfl s _
  have p117 : v117.pc = _ := (show v117.pc = foldPC 118 from rfl).trans jump117
  refine ⟨v117,1,bound,st117,p117,⟨?_,?_,?_,?_⟩,rg117,fun _ => rfl,?_⟩
  · change s.getReg .x14 = _
    rw [h.x14,newA]
  · intro lt
    change s.getReg .x15 = _
    rw [h.x15 (by omega),newB lt]
  · change s.getReg .x23 + s.getReg .x31 = _
    rw [h.x23,h.x31 late,newD]
  · intro le
    exact h.x31 (keepF le)
  · intro; rfl

private abbrev cert_root1 (l : Fin 4) (c : Nat) : Prop :=
  1 ≤ 5 + (if c = 11 then 2 else 0) ∧
  postSaveIndex l c = 125 ∧
  (BitVec.ofNat 64 (cursor14 l c)) = (BitVec.ofNat 64 (cursor14 l (c+1))) ∧
  (c+1 < (row91 l).plain+6 → (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) = (BitVec.ofNat 64 (pairA (pairIndex (row91 l) (c+1))))) ∧
  (BitVec.ofNat 64 (cursor23 l c)) + (BitVec.ofNat 64 (htW l * 4)) = (BitVec.ofNat 64 (cursor23 l (c+1))) ∧
  (row91 l).plain ≤ c ∧
  ((row91 l).plain ≤ c+1 → (row91 l).plain ≤ c) ∧
  foldPC 126 = foldPC (chainIndex l (c+1))

private theorem follow_root1 (l : Fin 4) (c : Nat) (s : MachineState)
    (hp : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) (cert : cert_root1 l c) : TailPost l c s := by
  obtain ⟨bound,beginAt,newA,newB,newD,late,keepF,jump125⟩ := cert
  rw [beginAt] at hp
  have st125 := piece_run progress125 (by decide) s hp trivial
  let v125 := progress125.res.toState s
  have rg125 : RegsPreserved [.x6,.x14,.x15,.x23,.x31] s v125 := SymState.regsPreserved rfl s _
  have p125 : v125.pc = _ := (show v125.pc = foldPC 126 from rfl).trans jump125
  refine ⟨v125,1,bound,st125,p125,⟨?_,?_,?_,?_⟩,rg125,fun _ => rfl,?_⟩
  · change s.getReg .x14 = _
    rw [h.x14,newA]
  · intro lt
    change s.getReg .x15 = _
    rw [h.x15 (by omega),newB lt]
  · change s.getReg .x23 + s.getReg .x31 = _
    rw [h.x23,h.x31 late,newD]
  · intro le
    exact h.x31 (keepF le)
  · intro; rfl

private abbrev TailChoices (l : Fin 4) (c : Nat) : Prop :=
  cert_skip l c ∨ cert_again l c ∨ cert_even l c ∨ cert_odd l c ∨ cert_extra l c ∨ cert_fst l c ∨ cert_snd l c ∨ cert_root0 l c ∨ cert_root1 l c
private theorem choice0_0 (c : Nat) (lo : 0 ≤ c) (hi : c < 6) : TailChoices 0 c := by
  interval_cases c
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
private theorem choice0_6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : TailChoices 0 c := by
  interval_cases c
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
  · left; decide
  · right; right; left; decide
private theorem choice0_12 (c : Nat) (lo : 12 ≤ c) (hi : c < 18) : TailChoices 0 c := by
  interval_cases c
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
private theorem choice0_18 (c : Nat) (lo : 18 ≤ c) (hi : c < 21) : TailChoices 0 c := by
  interval_cases c
  · right; right; right; right; right; right; right; left; decide
  · right; right; right; right; right; right; right; right; decide
  · left; decide
private theorem choose0 (c : Nat) (hc : c < 21) : TailChoices 0 c := by
  by_cases h0 : c < 6
  · exact choice0_0 c (by omega) h0
  by_cases h6 : c < 12
  · exact choice0_6 c (by omega) h6
  by_cases h12 : c < 18
  · exact choice0_12 c (by omega) h12
  exact choice0_18 c (by omega) hc
private theorem choice1_0 (c : Nat) (lo : 0 ≤ c) (hi : c < 6) : TailChoices 1 c := by
  interval_cases c
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
private theorem choice1_6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : TailChoices 1 c := by
  interval_cases c
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
  · left; decide
  · right; right; right; left; decide
private theorem choice1_12 (c : Nat) (lo : 12 ≤ c) (hi : c < 18) : TailChoices 1 c := by
  interval_cases c
  · right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
private theorem choice1_18 (c : Nat) (lo : 18 ≤ c) (hi : c < 22) : TailChoices 1 c := by
  interval_cases c
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; right; right; left; decide
  · right; right; right; right; right; right; right; right; decide
  · left; decide
private theorem choose1 (c : Nat) (hc : c < 22) : TailChoices 1 c := by
  by_cases h0 : c < 6
  · exact choice1_0 c (by omega) h0
  by_cases h6 : c < 12
  · exact choice1_6 c (by omega) h6
  by_cases h12 : c < 18
  · exact choice1_12 c (by omega) h12
  exact choice1_18 c (by omega) hc
private theorem choice2_0 (c : Nat) (lo : 0 ≤ c) (hi : c < 6) : TailChoices 2 c := by
  interval_cases c
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
private theorem choice2_6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : TailChoices 2 c := by
  interval_cases c
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
  · left; decide
  · right; right; left; decide
private theorem choice2_12 (c : Nat) (lo : 12 ≤ c) (hi : c < 18) : TailChoices 2 c := by
  interval_cases c
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
private theorem choice2_18 (c : Nat) (lo : 18 ≤ c) (hi : c < 21) : TailChoices 2 c := by
  interval_cases c
  · right; right; right; right; right; right; right; left; decide
  · right; right; right; right; right; right; right; right; decide
  · left; decide
private theorem choose2 (c : Nat) (hc : c < 21) : TailChoices 2 c := by
  by_cases h0 : c < 6
  · exact choice2_0 c (by omega) h0
  by_cases h6 : c < 12
  · exact choice2_6 c (by omega) h6
  by_cases h12 : c < 18
  · exact choice2_12 c (by omega) h12
  exact choice2_18 c (by omega) hc
private theorem choice3_0 (c : Nat) (lo : 0 ≤ c) (hi : c < 6) : TailChoices 3 c := by
  interval_cases c
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
private theorem choice3_6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : TailChoices 3 c := by
  interval_cases c
  · left; decide
  · right; left; decide
  · left; decide
  · right; left; decide
  · left; decide
  · right; right; right; left; decide
private theorem choice3_12 (c : Nat) (lo : 12 ≤ c) (hi : c < 18) : TailChoices 3 c := by
  interval_cases c
  · right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
private theorem choice3_18 (c : Nat) (lo : 18 ≤ c) (hi : c < 22) : TailChoices 3 c := by
  interval_cases c
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; right; right; left; decide
  · right; right; right; right; right; right; right; right; decide
  · left; decide
private theorem choose3 (c : Nat) (hc : c < 22) : TailChoices 3 c := by
  by_cases h0 : c < 6
  · exact choice3_0 c (by omega) h0
  by_cases h6 : c < 12
  · exact choice3_6 c (by omega) h6
  by_cases h12 : c < 18
  · exact choice3_12 c (by omega) h12
  exact choice3_18 c (by omega) hc

private theorem tail_run (l : Fin 4) {c : Nat} (hc : c < (row91 l).size) {s : MachineState}
    (pc : s.pc = foldPC (postSaveIndex l c)) (x8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h : LoopAt l c s) : TailPost l c s := by
  have choices : TailChoices l c := by
    fin_cases l
    exacts [choose0 c hc, choose1 c hc, choose2 c hc, choose3 c hc]
  rcases choices with z | z | z | z | z | z | z | z | z
  · exact follow_skip l c s pc x8 h z
  · exact follow_again l c s pc x8 h z
  · exact follow_even l c s pc x8 h z
  · exact follow_odd l c s pc x8 h z
  · exact follow_extra l c s pc x8 h z
  · exact follow_fst l c s pc x8 h z
  · exact follow_snd l c s pc x8 h z
  · exact follow_root0 l c s pc x8 h z
  · exact follow_root1 l c s pc x8 h z
end

theorem advance (V : Env s0 gd p authTop) (l : Fin 4) {lf : Nat} {s : MachineState} {ds : List Nat}
    (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s) (frame : WalkFrame l c s u)
    (pc : t.pc = foldPC (postSaveIndex l c)) (rg : RegsPreserved saveRegs u t)
    (save : Saved (row91 l) c u t (w ((row91 l).top c))) :
    ∃ z n, n ≤ 5 + (if c = 11 then 2 else 0) ∧ Steps verifyImage t n n z ∧
      ChainAt s0 l tree lf ds (c+1) (Function.update v c w) z ∧
      RegsPreserved lfClob s z ∧ MemEqOutside chRng s z := by
  have pre : RegsPreserved ((.x1 :: walkRegs) ++ saveRegs) s t :=
    frame.1.trans rg (by decide) (by decide)
  have cursor : LoopAt l c t := by
    refine ⟨(pre _ (by decide)).trans h.loop.x14,?_,(pre _ (by decide)).trans h.loop.x23,
      fun lo => (pre _ (by decide)).trans (h.loop.x31 lo)⟩
    intro pair
    have written := save
    rw [Saved,if_pos pair] at written
    exact written.x15.trans ((frame.1 _ (by decide)).trans (h.loop.x15 pair))
  obtain ⟨z,n,hn,run,pz,nextLoop,rz,mz,high⟩ :=
    tail_run l hc pc ((pre _ (by decide)).trans h.lr.x8) cursor
  have regs : RegsPreserved (((.x1 :: walkRegs) ++ saveRegs) ++ [.x6,.x14,.x15,.x23,.x31]) s z :=
    pre.trans rz (by decide) (by decide)
  obtain ⟨ft,treeKeep,zeroKeep⟩ := save.frame hc
  have mem : MemEqOutside chRng s z :=
    fun a ha => (mz a).trans ((frame.mem.trans ft) a ha)
  have data := Buffers.keep (show Buffers l tree c v s from ⟨V.rodata h.fr,h.treeWord,h.zeros,h.pairs⟩) frame
  refine ⟨z,n,hn,run,⟨pz,h.fr.step mem (by simp),h.lr.keep regs (by decide),?_,
    (regs _ (by decide)).trans h.x5,(regs _ (by decide)).trans h.x11,
    (regs _ (by decide)).trans h.x12,(regs _ (by decide)).trans h.x20,
    (regs _ (by decide)).trans h.x21,(regs _ (by decide)).trans h.x22,
    nextLoop,(regs _ (by decide)).trans h.x24,
    (regs _ (by decide)).trans h.x25,(regs _ (by decide)).trans h.x26,
    (regs _ (by decide)).trans h.x27,(mz _).trans (treeKeep.trans data.treeWord),
    fun lt i hi => (mz _).trans ((zeroKeep (by omega) i hi).trans (data.zeros (by omega) i hi)),
    ?_,?_,?_⟩,regs.mono (by decide),mem⟩
  · intro i hi
    have bound := (htL_le _ l.isLt).1
    refine (mem _ ?_).trans (h.dig i hi)
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)]
    simp only [chRng, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  · intro i hi
    have q := pair_update (w := w) hc hi (data.pairs i hi) save
    refine ⟨(mz _).trans q.treeWord,fun lo => ?_,fun lo => ?_,fun lo => (mz _).trans (q.bits lo)⟩
    · simp only [lowAt,mz]
      exact q.fst lo
    · simp only [lowAt,mz]
      exact q.snd lo
  · intro lo
    exact (high (by omega)).trans (root_extend (w := w) l hc (by omega) h.x24 h.bits h.words frame save).1
  · intro i hi
    simp only [lowAt,mz]
    exact (root_extend (w := w) l hc (by omega) h.x24 h.bits h.words frame save).2 i hi

theorem chain_walk (V : Env s0 gd p authTop) (l : Fin 4) {lf : Nat} {s : MachineState} {ds : List Nat}
    (hlo : lf < 1024) (ok : WotsOK l ds) (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) :
    SimRun verifyImage s ((row91 l).walkM (address tree lf) v c (ds.getD c 0)
      ((row91 l).start (fun i => ds.getD i 0) c) (sent p l c)) (26+24*ds.getD c 0)
      (fun t w k => t.pc = foldPC (afterIndex l c) ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧
        Cost k (26+24*ds.getD c 0) (ds.getD c 0)) := by
  obtain ⟨u,i,hi,su,pu,nd,x16,ru,mu,setup⟩ := chain_load V l ok hc h
  by_cases nz : ds.getD c 0 = 0
  · rw [if_pos nz] at pu hi
    rw [nz,S54F.Row.walkM]
    refine (SimRun.of_steps_val _ su).conseq (by omega) ?_
    rintro t w k ⟨rfl,rfl,rfl⟩ _
    exact ⟨pu,nd,⟨ru.mono (by decide),fun a _ => mu a⟩,costMono (costSteps _ _) (by omega) (by decide)⟩
  rw [if_neg nz] at pu hi
  obtain ⟨z,j,hj,sz,hz,rz,mz⟩ := chain_start_run V l hlo ok hc h nz pu nd x16 ru mu setup
  have f : WalkFrame l c s z := ⟨ru.trans rz (by decide) (by decide),fun a _ => (mz a).trans (mu a)⟩
  have height : (row91 l).start (fun i => ds.getD i 0) c + ds.getD c 0 = (row91 l).top c :=
    Nat.sub_add_cancel (validDigit l ok hc).1
  have data : Buffers l tree c v s := ⟨V.rodata h.fr,h.treeWord,h.zeros,h.pairs⟩
  have run := walk_run l hlo hc _ _ height (data.keep f) hz
  refine (SimRun.steps_then (su.trans sz) run).conseq (by omega) ?_
  rintro t w k ⟨k',⟨pt,nt,ft,ct⟩,_,rfl⟩ _
  exact ⟨pt,nt,f.trans ft,costMono (costAdd (costSteps _ _) ct) (by omega) (by omega)⟩

theorem chain_spec : ChainSpec := by
  intro s0 gd p authTop V l s tree lf ds v c hlo ok hc h
  refine ((chain_walk V l hlo ok hc h).then_steps_var
    (M := 9 + (5 + (if c = 11 then 2 else 0))) (Q := _) ?_).conseq
    (by unfold walkBudget; omega) (fun _ _ _ a _ => a)
  rintro u w k ⟨pu,nd,fr,ck⟩ _
  obtain ⟨t,j,hj,run,pt,rt,save⟩ := chain_save l hc pu
    (fun pair => (fr.1 _ (by decide)).trans (h.loop.x15 pair))
    ((fr.1 _ (by decide)).trans h.x26) nd
  obtain ⟨z,n,hn,tail,at',regs,mem⟩ := advance (w := w) V l hc h fr pt rt save
  exact ⟨j+n,j+n,z,Nat.add_le_add hj hn,run.trans tail,at',regs,mem,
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
