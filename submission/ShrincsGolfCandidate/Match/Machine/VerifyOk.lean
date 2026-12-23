-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Verify the 448-step clipped row and use paired middle ranks.
-- Modified 2026-12-17. Use the 144-word verifier fold from yukonautominer PR 1012 (a058aedc, submission 775fe7aa) at 0x2cdc.
-- Modified 2026-12-16. Use counted verifier chain, pair and table cursors.
-- Modified 2026-12-16. Share verifier pair saves using the x17 pair pointer.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share verifier chain header and pointer setup across both schedules.
-- Modified 2026-12-16 by ty-perbole. Share indexed verifier-chain loads.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.FtsVer
import ShrincsGolfCandidate.Match.Machine.SmMerge
import ShrincsGolfCandidate.Match.Machine.HtVer
import ShrincsGolfCandidate.Match.Machine.PathSlots
set_option debug.skipKernelTC true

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

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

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
    ∃ t k, k ≤ 7 ∧ Steps verifyImage s k k t ∧ t.pc = foldPC 84 ∧
      RegsPreserved ptrRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
      t.getReg .x6 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)) ∧
      (if c < (row91 l).plain then t.getReg .x17 = 0#64 else t.getReg .x17 = pointer l c n) := by
  have pc : s.pc = foldPC 77 := by simpa [loopPC] using h.pc
  have run := piece_run hiStep (by decide) s pc trivial
  let u := hiStep.res.toState s
  have ru : RegsPreserved ptrRegs s u := SymState.regsPreserved rfl s _
  have u6 : u.getReg .x6 = (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| packHdr0 0 KIND_F_HT l lf c st 0 := by
    rw [← h.regs.2.2,← h.x13]; rfl
  have src := h.src
  by_cases plain : c < (row91 l).plain
  · rw [if_pos plain] at src
    have upc : u.pc = foldPC 84 := by
      simp only [u, Result.toState_pc, hiStep.res, E.eval, CmpOp.eval, src.2, beq_self_eq_true, ↓reduceIte]
      rfl
    refine ⟨u,3,by decide,run,upc,ru,fun _ => rfl,?_,?_,by rw [if_pos plain]; exact src.2⟩
    · rw [sourceAt,if_pos plain]; exact src.1
    · rw [u6,BitVec.or_comm,siblings,if_pos plain,show hiMaskOf [x] = nodeHiBit x by simp [hiMaskOf]]
      exact packHdr0_or_hiMask _ _ _ _ _ _ (by have := nodeHiBit_lt2 x; omega)
  rw [if_neg plain] at src
  have lo : (row91 l).plain ≤ c := by omega
  obtain ⟨acc,load,dec⟩ := lookup_source l b.ro hc lo height
  have pne : pointer l c (n+1) ≠ 0#64 := by
    have hb := tabBounds l
    have hmem : MEMORY_BYTES = 2^24 := rfl
    have hi : c - (row91 l).plain < 9 := by unfold S54F.Row.size at hc; omega
    have hwid : htW l ≤ 54 := by fin_cases l <;> decide
    have hmul : (c - (row91 l).plain) * (htW l * 4) ≤ 8 * 216 := Nat.mul_le_mul (by omega) (by omega)
    have hk : n + 1 < htW l := by
      have := (row91 l).shape.2.2.1
      unfold S54F.Row.top S54F.Row.width at height
      change st + (n + 1) = htW l - _ - 1 at height; omega
    have hpos : 0 < tabBase l := by fin_cases l <;> decide
    unfold pointer tabOffset
    exact ofNat_ne (b := 0) (by omega) (by decide) (by omega)
  have upc : u.pc = foldPC 80 := by
    simp only [u, Result.toState_pc, hiStep.res, E.eval, CmpOp.eval, src, beq_iff_eq, if_neg pne]
    rfl
  let a := sourceAt (row91 l) c st
  let z := (u.setReg .x10 (BitVec.ofNat 64 a)).setPC (u.pc+4)
  have su : Steps verifyImage u 1 1 z := by
    have hf : fetch verifyImage u = some (.base (.LHU .x10 .x17 0)) :=
      (CodeAt.fetch_at codeAt_fold 80 _ lhu_walk_word u upc).trans rfl
    have us : u.getReg .x17 = pointer l c (n+1) := src
    have eq : ordinaryStep u (.base (.LHU .x10 .x17 0)) = some z := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,us,show signExtend12 0 = 0#64 from rfl,
        BitVec.add_zero,acc,↓reduceIte,execInstrBr]
      exact congrArg (fun w => some ((u.setReg .x10 w).setPC (u.pc+4))) load
    exact Steps.step hf eq (Steps.refl _)
  have pz : z.pc = foldPC 81 := by rw [show z.pc = u.pc + 4#64 from rfl, upc]; exact nextPC 80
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
  refine ⟨t,7,le_rfl,(run.trans su).trans sz,rfl,(ru.trans rz sub sub).trans rt sub sub,fun _ => rfl,rfl,?_,?_⟩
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
  · rw [if_neg plain]
    have z17 : z.getReg .x17 = pointer l c (n+1) := src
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
    (CodeAt.fetch_at codeAt_fold 87 _ ecall_walk_word w pw).trans decode_ecall
  have hv := hashArgumentsValid_of w _ ADDR_HOUT 1 w10 w11 w12 le_rfl
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact bd.1)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hh := SimRun.of_hash hf ((rw .x5).trans ((ru _ (by decide)).trans h.x5)) hv hq
  refine ((SimRun.steps_then (su.trans sw) hh).then_steps_var (M := 12) ?_).conseq
    (by omega) (fun _ _ _ e _ => e)
  rintro _ ans _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  let z := writeHash w ans
  have pz : z.pc = foldPC 88 := by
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
    next hp =>
      rw [if_pos hp] at u17
      exact ⟨(rt _ (by decide)).trans ((rz _).trans (u10.trans (by rw [sourceAt,if_pos hp]))),
             (rt _ (by decide)).trans ((rz _).trans u17)⟩
    next hp =>
      rw [if_neg hp] at u17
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
      (fun t w k => t.pc = foldPC 100 ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧ Cost k (25*n) n) := by
  induction n generalizing st s x with
  | zero =>
    rw [S54F.Row.walkM,Nat.mul_zero]
    exact simPure _ (Steps.refl _) ⟨by simpa [loopPC] using h.pc,h.regs,⟨fun _ _ => rfl,fun _ _ => rfl⟩,costSteps _ _⟩
  | succ n ih =>
    rw [S54F.Row.walkM]
    refine ((walk_step l hlo hc height b h).bind (fun t a _ ht _ =>
      simMapBind (ih (st+1) (by omega) (b.keep ht.2.1) ht.1)
        (fun w i => if i = st then x else w i))).conseq (by omega) ?_
    rintro u _ k ⟨t,a,k1,k2,⟨_,f1,c1⟩,_,⟨w,⟨pu,nu,f2,c2⟩,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    exact ⟨pu,nu,f1.trans f2,costMono (costAdd c1 c2) (by omega) (by omega)⟩

/-! ### Shared chain entry, exit, and storage blocks -/

shrincs_block chainLoad := symRun {} (foldPiece 55 5) (foldPC 55) 5
shrincs_block startA := symRun {} (foldPiece 60 5) (foldPC 60) 5
shrincs_block startOdd := symRun {} (foldPiece 65 1) (foldPC 65) 1
shrincs_block gotTop := symRun {} (foldPiece 66 9) (foldPC 66) 9
shrincs_block startAbs := symRun {} (foldPiece 75 2) (foldPC 75) 2
shrincs_block afterCheck := symRun {} (foldPiece 100 1) (foldPC 100) 1
shrincs_block rowEven := symRun {} (foldPiece 101 3) (foldPC 101) 3
shrincs_block rowOdd := symRun {} (foldPiece 104 1) (foldPC 104) 1
shrincs_block rowAdd := symRun {} (foldPiece 105 1) (foldPC 105) 1
shrincs_block storeRes := symRun {} (foldPiece 106 2) (foldPC 106) 2
shrincs_block storeHalf := symRun {} (foldPiece 108 1) (foldPC 108) 1
shrincs_block storeH0 := symRun {} (foldPiece 109 7) (foldPC 109) 7
shrincs_block storeH0Pad := symRun {} (foldPiece 116 3) (foldPC 116) 3
shrincs_block storeH1 := symRun {} (foldPiece 119 9) (foldPC 119) 9
shrincs_block storeRoot := symRun {} (foldPiece 128 8) (foldPC 128) 8
shrincs_block nextC := symRun {} (foldPiece 136 5) (foldPC 136) 5

def pairIndex (r : S54F.Row) (c : Nat) :=
  if c < r.plain then c/2 else r.m+(c-r.plain)/2
def memberIndex (r : S54F.Row) (c : Nat) :=
  if c < r.plain then c%2 else (c-r.plain)%2

theorem validDigit (l : Fin 4) {ds : List Nat} (ok : PairedVerify.WotsOK l ds)
    {c : Nat} (hc : c < (row91 l).size) :
    ds.getD c 0 ≤ (row91 l).top c ∧ (row91 l).top c < 54 := by
  have d := ((paired_word l ds).mp ok).2.1 c hc
  have width := (htL_le _ l.isLt).2.2.1
  change ds.getD c 0 < (row91 l).width c at d
  unfold S54F.Row.top
  refine ⟨by omega,?_⟩
  unfold S54F.Row.width
  change htW l - _ - 1 < 54
  omega

theorem chain_load (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s : MachineState} {ds : List Nat} {v : S54F.Table}
    (ok : PairedVerify.WotsOK l ds) (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s) :
    ∃ t, Steps verifyImage s 5 5 t ∧
      t.pc = (if ds.getD c 0 = 0 then foldPC 100 else foldPC 60) ∧
      NodeRegs t .x28 .x29 .x30 (sent p l c) ∧ t.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) ∧
      RegsPreserved [.x16,.x28,.x29,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have cL : c < htL l := hc.trans_eq (row91 l).shape.2.1
  have len := htL_le _ l.isLt
  have cnt := validDigit l ok hc
  have ix : 1+htChainOff l+c < 133 := by omega
  have hpc : s.pc = foldPC 55 := by rw [h.pc, chainIndex, if_pos hc]
  have addr (k : Nat) : s.getReg .x21 + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (slotA (1+htChainOff l+c)+k) := by
    rw [h.x21,bv_ofNat_add]
  have hnode := V.node h.fr _ _ (V.sig.chains _ ix)
    (by unfold slotA Saf; omega) (by unfold slotA Saf; omega) (by unfold slotA Saf; omega)
  have dig := h.dig c cL
  have st := piece_run chainLoad (by decide) s hpc (by
    simp only [Result.obligs,chainLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero,
      h.x21,h.x20,show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl,bv_ofNat_add,slotA]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,st,?_,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · have eq : BitVec.ofNat 64 (ds.getD c 0) = 0#64 ↔ ds.getD c 0 = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    simp only [Result.toState,SymState.toState_pc,chainLoad.res,E.eval,CmpOp.eval,Addr.toE_eval,
      Addr.eval,BitVec.add_zero,h.x20,dig,beq_iff_eq,eq]
    split <;> rfl
  · have a0 := addr 0
    simp only [Nat.add_zero] at a0
    refine ⟨?_,?_,?_⟩ <;>
      simp only [Result.toState_getReg,chainLoad.res,RegFile.get,E.eval,BinOp.eval,Addr.toE_eval,
        Addr.eval,BitVec.add_zero,h.x21,bv_ofNat_add]
    · exact hnode.1
    · exact hnode.2.1
    · exact hnode.2.2
  · simp only [Result.toState_getReg,chainLoad.res,RegFile.get,E.eval,Addr.toE_eval,
      Addr.eval,BitVec.add_zero,h.x20,dig]

abbrev initRegs : List Reg := [.x6,.x7,.x10,.x13,.x17]

private theorem top_sub_cut (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) :
    BitVec.ofNat 64 (htW l - 1) - (if (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 ((PairedVerify.row l).cuts)) then (1 : Word) else 0) =
      BitVec.ofNat 64 ((row91 l).top c) := by
  have hc_lt : c < 22 := by
    have hsz : (row91 l).size ≤ 22 := by fin_cases l <;> decide
    omega
  have hcut_lt : (PairedVerify.row l).cuts < 2^64 := by fin_cases l <;> decide
  have heq : (PairedVerify.row l).cuts = (row91 l).cuts := by fin_cases l <;> rfl
  have hlayer : (row91 l).layer = l := by fin_cases l <;> rfl
  have h1 : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 ((PairedVerify.row l).cuts)) = decide (c < (row91 l).cuts) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c < 2^64), bv_ofNat_toNat_of_lt hcut_lt, heq]
  rw [h1, S54F.Row.top, S54F.Row.width, hlayer]
  have hw2 : 2 ≤ htW l := by fin_cases l <;> decide
  by_cases hlt : c < (row91 l).cuts
  · rw [decide_eq_true hlt, if_pos rfl, if_pos hlt,
        show (1 : Word) = BitVec.ofNat 64 1 from rfl,
        show htW l - 1 - 1 = (htW l - 1) - 1 by omega]
    exact bv_ofNat_sub (by omega) (by fin_cases l <;> decide)
  · rw [decide_eq_false hlt, if_neg (by decide), if_neg hlt,
        show (0 : Word) = 0#64 from rfl, BitVec.sub_zero, Nat.sub_zero]

theorem chain_start_run (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s u : MachineState} {ds : List Nat} {v : S54F.Table}
    (hlo : lf < 1024) (ok : PairedVerify.WotsOK l ds) (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) (nz : ds.getD c 0 ≠ 0)
    (pc : u.pc = foldPC 60)
    (node : NodeRegs u .x28 .x29 .x30 (sent p l c))
    (x16 : u.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0))
    (ru : RegsPreserved [.x16,.x28,.x29,.x30] s u) (mu : ∀ a, u.getMem a = s.getMem a) :
    ∃ t k, k ≤ 17 ∧ Steps verifyImage u k k t ∧
      WalkAt l lf c ((row91 l).start (fun i => ds.getD i 0) c) (ds.getD c 0) (sent p l c) t ∧
      RegsPreserved initRegs u t ∧ ∀ a, t.getMem a = u.getMem a := by
  have len := htL_le _ l.isLt
  have cl : c < htL l := hc.trans_eq (row91 l).shape.2.1
  have cnt := validDigit l ok hc
  have idr : ∀ r ∈ initRegs, r ∈ initRegs := fun _ g => g
  have u_x1 : u.getReg .x1 = BitVec.ofNat 64 (row91 l).plain := (ru .x1 (by decide)).trans h.x1
  have u9 : u.getReg .x9 = s.getReg .x9 := ru .x9 (by decide)
  have u14 : u.getReg .x14 = BitVec.ofNat 64 c := (ru .x14 (by decide)).trans h.x14
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (tabBase l + (c - (row91 l).plain) * (htW l * 4)) :=
    (ru .x23 (by decide)).trans h.x23
  have u24 : u.getReg .x24 = baseHdr l lf := (ru .x24 (by decide)).trans h.x24
  have u26 : u.getReg .x26 = 0x1000#64 := (ru .x26 (by decide)).trans h.x26
  have stA := piece_run startA (by decide) u pc trivial
  let u1 := startA.res.toState u
  have r1 : RegsPreserved initRegs u u1 := SymState.regsPreserved rfl u _
  have u1_x13 : u1.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
    simp only [u1, Result.toState_getReg, startA.res, RegFile.get, E.eval, BinOp.eval, u14, u24,
      baseHdr, BitVec.reduceToNat, Nat.reduceMod]
    have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr; exact hdr
  have u1_pc : u1.pc = if l.val % 2 = 0 then foldPC 66 else foldPC 65 := by
    simp only [u1, Result.toState_pc, startA.res, E.eval, BinOp.eval, CmpOp.eval, u_x1]
    fin_cases l <;> rfl
  have afterTop : ∃ v1 k1, k1 ≤ 6 ∧ Steps verifyImage u k1 k1 v1 ∧ v1.pc = foldPC 66 ∧
      RegsPreserved initRegs u v1 ∧ (∀ a, v1.getMem a = u.getMem a) ∧
      v1.getReg .x6 = BitVec.ofNat 64 (htW l - 1) ∧
      v1.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
    by_cases hev : l.val % 2 = 0
    · rw [if_pos hev] at u1_pc
      refine ⟨u1, 5, by decide, stA, u1_pc, r1, fun _ => rfl, ?_, u1_x13⟩
      change 53#64 = BitVec.ofNat 64 (htW l - 1); fin_cases l <;> simp at hev <;> rfl
    · rw [if_neg hev] at u1_pc
      have stO := piece_run startOdd (by decide) u1 u1_pc trivial
      let u2 := startOdd.res.toState u1
      have r2 : RegsPreserved initRegs u1 u2 := SymState.regsPreserved rfl u1 _
      refine ⟨u2, 6, le_rfl, stA.trans stO, rfl, r1.trans r2 idr idr, fun _ => rfl, ?_, u1_x13⟩
      change 42#64 = BitVec.ofNat 64 (htW l - 1); fin_cases l <;> simp at hev <;> rfl
  obtain ⟨v1, k1, hk1, sv1, pv1, rv1, mv1, v1_6, v1_13⟩ := afterTop
  have v1_9 : v1.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128*l.val) :=
    (rv1 .x9 (by decide)).trans (u9.trans h.lr.x9)
  have addr : v1.getReg .x9 + 56#64 = BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*7) := by
    rw [v1_9]; exact bv_ofNat_add _ _
  have cutMem : v1.getMem (v1.getReg .x9 + 56#64) = BitVec.ofNat 64 ((PairedVerify.row l).cuts) := by
    rw [mv1, addr, mu]
    exact (V.get h.fr _ (by unfold Saf; have := l.isLt; omega)).trans (V.cut l)
  have v1_1 : v1.getReg .x1 = BitVec.ofNat 64 (row91 l).plain := (rv1 .x1 (by decide)).trans u_x1
  have v1_14 : v1.getReg .x14 = BitVec.ofNat 64 c := (rv1 .x14 (by decide)).trans u14
  have v1_16 : v1.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := (rv1 .x16 (by decide)).trans x16
  have v1_23 : v1.getReg .x23 = BitVec.ofNat 64 (tabBase l + (c - (row91 l).plain) * (htW l * 4)) :=
    (rv1 .x23 (by decide)).trans u23
  have v1_26 : v1.getReg .x26 = 0x1000#64 := (rv1 .x26 (by decide)).trans u26
  have stG := piece_run gotTop (by decide) v1 pv1 (by
    simp only [Result.obligs, gotTop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, addr, and_true]
    exact ofNat_valid (by omega) (by omega))
  let v2 := gotTop.res.toState v1
  have rG : RegsPreserved initRegs v1 v2 := SymState.regsPreserved rfl v1 _
  have rv2 : RegsPreserved initRegs u v2 := rv1.trans rG idr idr
  have v2_13 : v2.getReg .x13 = packHdr0 0 KIND_F_HT l lf c ((row91 l).start (fun i => ds.getD i 0) c) 0 := by
    simp only [v2, Result.toState_getReg, gotTop.res, RegFile.get, E.eval, BinOp.eval,
      Addr.toE_eval, Addr.eval, v1_13, v1_6, v1_14, v1_16, cutMem, BitVec.reduceToNat, Nat.reduceMod]
    rw [top_sub_cut l c hc, bv_ofNat_sub cnt.1 (by omega)]
    exact packHdr0_or_step _ _ _ _ _ (by omega)
  have hult : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 (row91 l).plain) = decide (c < (row91 l).plain) := by
    have hp : (row91 l).plain < 2^64 := by fin_cases l <;> decide
    simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c < 2^64), bv_ofNat_toNat_of_lt hp]
  have v2_pc : v2.pc = if c < (row91 l).plain then foldPC 77 else foldPC 75 := by
    simp only [v2, Result.toState_pc, gotTop.res, E.eval, CmpOp.eval, v1_14, v1_1, hult]
    by_cases hp : c < (row91 l).plain <;> simp [hp] <;> rfl
  have v2_10 : v2.getReg .x10 = 0x1000#64 := v1_26
  have v2_17 : v2.getReg .x17 = 0#64 := rfl
  by_cases hp : c < (row91 l).plain
  · rw [if_pos hp] at v2_pc
    have rs : RegsPreserved walkRegs s v2 := ru.trans rv2 (by decide) (by decide)
    refine ⟨v2, k1 + 9, by omega, sv1.trans stG,
      ⟨by rw [loopPC, if_neg nz]; exact v2_pc, nrKeep node rv2 (by decide),
       (rs _ (by decide)).trans h.x5, (rs _ (by decide)).trans h.x11, (rs _ (by decide)).trans h.x12,
       v2_13, (rv2 _ (by decide)).trans x16, (rs _ (by decide)).trans h.x25, (rs _ (by decide)).trans h.x27,
       by rw [if_pos hp]; exact ⟨v2_10, v2_17⟩⟩, rv2, mv1⟩
  · rw [if_neg hp] at v2_pc
    have stAbs := piece_run startAbs (by decide) v2 v2_pc trivial
    let t := startAbs.res.toState v2
    have rAbs : RegsPreserved initRegs v2 t := SymState.regsPreserved rfl v2 _
    have rt : RegsPreserved initRegs u t := rv2.trans rAbs idr idr
    have rs : RegsPreserved walkRegs s t := ru.trans rt (by decide) (by decide)
    have t17 : t.getReg .x17 = pointer l c (ds.getD c 0) := by
      simp only [t, Result.toState_getReg, startAbs.res, RegFile.get, E.eval, BinOp.eval,
        (rG .x16 (by decide)).trans v1_16, (rG .x23 (by decide)).trans v1_23,
        BitVec.reduceToNat, Nat.reduceMod]
      rw [bv_shl_ofNat_eq _ 2 (by decide) (by omega), bv_ofNat_add, pointer, tabOffset]
      congr 1; omega
    refine ⟨t, k1 + 9 + 2, by omega, (sv1.trans stG).trans stAbs,
      ⟨by rw [loopPC, if_neg nz]; rfl, nrKeep node rt (by decide),
       (rs _ (by decide)).trans h.x5, (rs _ (by decide)).trans h.x11, (rs _ (by decide)).trans h.x12,
       v2_13, (rt _ (by decide)).trans x16,
       (rs _ (by decide)).trans h.x25, (rs _ (by decide)).trans h.x27,
       by rw [if_neg hp]; exact t17⟩, rt, mv1⟩

abbrev saveRegs : List Reg := [.x6,.x7,.x14,.x15,.x20,.x21,.x22,.x23,.x30,.x31]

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

private theorem pairPtr_eq (r : S54F.Row) {c : Nat} (hc : c < r.plain + 6) :
    pairPtr r c = pairIndex r c ∧ halfBit r c = memberIndex r c := by
  unfold pairPtr halfBit pairIndex memberIndex
  split_ifs <;> omega

private theorem pairPtr_step (l : Fin 4) {c : Nat} (hc : c < (row91 l).size) :
    (c < (row91 l).plain + 6 → halfBit (row91 l) c = 0 → c ≠ (row91 l).plain - 1 →
      pairPtr (row91 l) (c + 1) = pairPtr (row91 l) c ∧ halfBit (row91 l) (c + 1) = 1) ∧
    (c < (row91 l).plain + 6 → halfBit (row91 l) c = 0 → c = (row91 l).plain - 1 →
      pairPtr (row91 l) (c + 1) = pairPtr (row91 l) c + 1 ∧ halfBit (row91 l) (c + 1) = 0) ∧
    (c < (row91 l).plain + 6 → halfBit (row91 l) c ≠ 0 →
      pairPtr (row91 l) (c + 1) = pairPtr (row91 l) c + 1 ∧ halfBit (row91 l) (c + 1) = 0) ∧
    (¬ c < (row91 l).plain + 6 →
      pairPtr (row91 l) (c + 1) = pairPtr (row91 l) c ∧ halfBit (row91 l) (c + 1) = 0) := by
  have hm := (row91 l).shape.1
  have hplain : (row91 l).plain = 12 ∨ (row91 l).plain = 13 := by fin_cases l <;> decide
  have hm_eq : (row91 l).m = ((row91 l).plain + 1) / 2 := by fin_cases l <;> decide
  unfold pairPtr halfBit
  refine ⟨fun h1 h2 h3 => by split_ifs at h2 ⊢ <;> omega,
          fun h1 h2 h3 => by split_ifs at h2 ⊢ <;> omega,
          fun h1 h2 => by split_ifs at h2 ⊢ <;> omega,
          fun h1 => by split_ifs <;> omega⟩

private theorem after_walk_run (l : Fin 4) {c : Nat} {u : MachineState}
    (hc : c < (row91 l).size) (pc : u.pc = foldPC 100)
    (x1 : u.getReg .x1 = BitVec.ofNat 64 (row91 l).plain)
    (x14 : u.getReg .x14 = BitVec.ofNat 64 c)
    (x23 : u.getReg .x23 = BitVec.ofNat 64 (tabBase l + (c - (row91 l).plain) * (htW l * 4))) :
    ∃ v1 k1, k1 ≤ (if c < (row91 l).plain then 1 else 6) ∧ Steps verifyImage u k1 k1 v1 ∧
      v1.pc = foldPC 106 ∧ RegsPreserved [.x6,.x7,.x23] u v1 ∧ (∀ a, v1.getMem a = u.getMem a) ∧
      v1.getReg .x23 = BitVec.ofNat 64 (tabBase l + ((c+1) - (row91 l).plain) * (htW l * 4)) := by
  have hsz : (row91 l).size < 2^64 := by fin_cases l <;> decide
  have hplain_lt : (row91 l).plain < 2^64 := by fin_cases l <;> decide
  have hult1 : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 (row91 l).plain) = decide (c < (row91 l).plain) := by
    simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c < 2^64), bv_ofNat_toNat_of_lt hplain_lt]
  have s0 := piece_run afterCheck (by decide) u pc trivial
  let w0 := afterCheck.res.toState u
  have r0 : RegsPreserved [.x6,.x7,.x23] u w0 := SymState.regsPreserved rfl u _
  have w0_pc : w0.pc = if c < (row91 l).plain then foldPC 106 else foldPC 101 := by
    simp only [w0, Result.toState_pc, afterCheck.res, E.eval, CmpOp.eval, x14, x1, hult1]
    by_cases hp : c < (row91 l).plain <;> simp [hp] <;> rfl
  by_cases hp : c < (row91 l).plain
  · rw [if_pos hp] at w0_pc ⊢
    refine ⟨w0, 1, le_rfl, s0, w0_pc, r0, fun _ => rfl, ?_⟩
    rw [show (c + 1) - (row91 l).plain = c - (row91 l).plain by omega]
    exact x23
  · rw [if_neg hp] at w0_pc ⊢
    have s1 := piece_run rowEven (by decide) w0 w0_pc trivial
    let w1 := rowEven.res.toState w0
    have r0' : RegsPreserved [.x6,.x7] u w0 := SymState.regsPreserved rfl u _
    have r1 : RegsPreserved [.x6,.x7] w0 w1 := SymState.regsPreserved rfl w0 _
    have w1_pc : w1.pc = if l.val % 2 = 0 then foldPC 105 else foldPC 104 := by
      simp only [w1, Result.toState_pc, rowEven.res, E.eval, BinOp.eval, CmpOp.eval,
        show w0.getReg .x1 = u.getReg .x1 from rfl, x1]
      fin_cases l <;> rfl
    have gotStep : ∃ w2 k2, k2 ≤ 5 ∧ Steps verifyImage u k2 k2 w2 ∧ w2.pc = foldPC 105 ∧
        RegsPreserved [.x6,.x7] u w2 ∧ (∀ a, w2.getMem a = u.getMem a) ∧
        w2.getReg .x6 = BitVec.ofNat 64 (htW l * 4) := by
      by_cases hev : l.val % 2 = 0
      · rw [if_pos hev] at w1_pc
        refine ⟨w1, 4, by decide, s0.trans s1, w1_pc, r0'.trans r1 (by decide) (by decide), fun _ => rfl, ?_⟩
        change 216#64 = _; fin_cases l <;> simp at hev <;> rfl
      · rw [if_neg hev] at w1_pc
        have s2 := piece_run rowOdd (by decide) w1 w1_pc trivial
        let w2 := rowOdd.res.toState w1
        have r2 : RegsPreserved [.x6,.x7] w1 w2 := SymState.regsPreserved rfl w1 _
        have r01 : RegsPreserved [.x6,.x7] u w1 := r0'.trans r1 (by decide) (by decide)
        refine ⟨w2, 5, le_rfl, (s0.trans s1).trans s2, rfl,
          r01.trans r2 (by decide) (by decide), fun _ => rfl, ?_⟩
        change 172#64 = _; fin_cases l <;> simp at hev <;> rfl
    obtain ⟨w2, k2, hk2, sw2, pw2, rw2, mw2, w2_6⟩ := gotStep
    have s3 := piece_run rowAdd (by decide) w2 pw2 trivial
    let v1 := rowAdd.res.toState w2
    have r3 : RegsPreserved [.x6,.x7,.x23] w2 v1 := SymState.regsPreserved rfl w2 _
    refine ⟨v1, k2 + 1, by omega, sw2.trans s3, rfl, rw2.trans r3 (by decide) (by decide), mw2, ?_⟩
    simp only [v1, Result.toState_getReg, rowAdd.res, RegFile.get, E.eval, BinOp.eval,
      (rw2 .x23 (by decide)).trans x23, w2_6]
    rw [bv_ofNat_add]; congr 1
    rw [show c + 1 - (row91 l).plain = (c - (row91 l).plain) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega

private theorem store_h0_run (l : Fin 4) {c : Nat} {u v1b : MachineState} {x : Node}
    (hc : c < (row91 l).size) (h6 : c < (row91 l).plain + 6) (hhalf : halfBit (row91 l) c = 0)
    (v1b_pc : v1b.pc = foldPC 109) (v1b_mem : ∀ a, v1b.getMem a = u.getMem a)
    (v1b_1 : v1b.getReg .x1 = BitVec.ofNat 64 (row91 l).plain)
    (v1b_14 : v1b.getReg .x14 = BitVec.ofNat 64 c)
    (v1b_15 : v1b.getReg .x15 = u.getReg .x15)
    (v1b_22 : v1b.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)))
    (v1b_nd : NodeRegs v1b .x28 .x29 .x30 x) :
    ∃ v2 k2, k2 ≤ (if c < (row91 l).plain then 10 else 7) ∧ Steps verifyImage v1b k2 k2 v2 ∧
      v2.pc = foldPC 136 ∧ RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1b v2 ∧
      Saved (row91 l) c u v2 x ∧ v2.getReg .x15 = u.getReg .x15 ∧
      v2.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) (c+1))) ∧
      v2.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) (c+1)) := by
  have hsz : (row91 l).size < 2^64 := by fin_cases l <;> decide
  have hplain_lt : (row91 l).plain < 2^64 := by fin_cases l <;> decide
  have hm := (row91 l).shape.1
  obtain ⟨hpi, hmi⟩ := pairPtr_eq (row91 l) h6
  have hi10 : pairPtr (row91 l) c < 10 := by rw [hpi]; unfold pairIndex; split <;> omega
  obtain ⟨st0a, st0b, _, _⟩ := pairPtr_step l hc
  have sH0 := piece_run storeH0 (by decide) v1b v1b_pc (by
    simp only [Result.obligs, storeH0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, v1b_22, bv_ofNat_add]
    repeat' first | constructor | exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
  let v1c := storeH0.res.toState v1b
  have rH0 : RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1b v1c := SymState.regsPreserved rfl v1b _
  have pw0 : PairWrite u v1c (pairIndex (row91 l) c) (memberIndex (row91 l) c) x := by
    rw [← hpi, ← hmi, hhalf]
    refine ⟨fun a ha1 ha2 ha3 => ?_, ?_, ?_⟩
    · rw [← v1b_mem a]
      apply memEval_eq_of_ne
      simp only [storeH0.res, List.forall_mem_cons, Addr.eval, E.eval, BitVec.add_zero,
        v1b_22, bv_ofNat_add, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨?_, ?_, ?_⟩
      all_goals (intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; omega)
    · simp only [lowAt, Nat.mul_zero, Nat.add_zero,
        show pairA (pairPtr (row91 l) c) + 40 + 8 = pairA (pairPtr (row91 l) c) + 48 by omega,
        v1c, Result.toState_getMem, storeH0.res, memEval, Addr.eval, E.eval, BitVec.add_zero,
        v1b_22, bv_ofNat_add, v1b_nd.1, v1b_nd.2.1, if_true]
      repeat' rw [if_neg (ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by omega))]
      exact ⟨rfl, rfl⟩
    · simp only [if_pos rfl, v1c, Result.toState_getMem, storeH0.res, memEval, Addr.eval,
        E.eval, BitVec.add_zero, v1b_22, BinOp.eval, v1b_nd.2.2, if_true]; rfl
  have hp1 : 0 < (row91 l).plain := by fin_cases l <;> decide
  have hne_eq : (BitVec.ofNat 64 c != BitVec.ofNat 64 (row91 l).plain + 18446744073709551615#64) =
      decide (c ≠ (row91 l).plain - 1) := by
    have sub1 : BitVec.ofNat 64 (row91 l).plain + 18446744073709551615#64 =
        BitVec.ofNat 64 ((row91 l).plain - 1) := by
      rw [show (row91 l).plain = ((row91 l).plain - 1) + 1 by omega]
      exact bv_add_neg_one (by omega)
    rw [sub1]
    by_cases he : c = (row91 l).plain - 1
    · rw [he, decide_eq_false (by omega)]; exact bne_self_eq_false _
    · rw [decide_eq_true he, bne_iff_ne]; exact ofNat_ne (by omega) (by omega) he
  have v1c_pc : v1c.pc = if c ≠ (row91 l).plain - 1 then foldPC 136 else foldPC 116 := by
    simp only [v1c, Result.toState_pc, storeH0.res, E.eval, BinOp.eval, CmpOp.eval, v1b_14, v1b_1, hne_eq]
    by_cases he : c = (row91 l).plain - 1 <;> simp [he] <;> rfl
  have v1c_15 : v1c.getReg .x15 = u.getReg .x15 := v1b_15
  have v1c_22 : v1c.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)) := v1b_22
  by_cases hpad : c = (row91 l).plain - 1
  · rw [if_neg (by omega)] at v1c_pc
    have hlt_p : c < (row91 l).plain := by omega
    have sPad := piece_run storeH0Pad (by decide) v1c v1c_pc trivial
    let v2 := storeH0Pad.res.toState v1c
    have rPad : RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1c v2 := SymState.regsPreserved rfl v1c _
    obtain ⟨hp', hh'⟩ := st0b h6 hhalf hpad
    refine ⟨v2, 10, by rw [if_pos hlt_p], sH0.trans sPad, rfl,
      rH0.trans rPad (by decide) (by decide),
      by rw [Saved, if_pos h6]; exact ⟨pw0.mem, pw0.low, pw0.bits⟩, v1c_15, ?_, ?_⟩
    · rw [hp']; simp only [v2, Result.toState_getReg, storeH0Pad.res, RegFile.get, E.eval,
        BinOp.eval, v1c_22, bv_ofNat_add, pairA, show 0x3600 + 72 * pairPtr (row91 l) c + 72 =
        0x3600 + 72 * (pairPtr (row91 l) c + 1) by omega]
    · rw [hh']; rfl
  · rw [if_pos hpad] at v1c_pc
    obtain ⟨hp', hh'⟩ := st0a h6 hhalf hpad
    refine ⟨v1c, 7, by split_ifs <;> decide, sH0, v1c_pc,
      rH0, by rw [Saved, if_pos h6]; exact pw0, v1c_15, ?_, ?_⟩
    · rw [hp']; exact v1c_22
    · rw [hh']; rfl

private theorem store_h1_run (l : Fin 4) {c : Nat} {u v1b : MachineState} {x : Node}
    (hc : c < (row91 l).size) (h6 : c < (row91 l).plain + 6) (hhalf : halfBit (row91 l) c ≠ 0)
    (v1b_pc : v1b.pc = foldPC 119) (v1b_mem : ∀ a, v1b.getMem a = u.getMem a)
    (v1b_15 : v1b.getReg .x15 = u.getReg .x15)
    (v1b_22 : v1b.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)))
    (v1b_nd : NodeRegs v1b .x28 .x29 .x30 x) :
    ∃ v2, Steps verifyImage v1b 9 9 v2 ∧
      v2.pc = foldPC 136 ∧ RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1b v2 ∧
      Saved (row91 l) c u v2 x ∧ v2.getReg .x15 = u.getReg .x15 ∧
      v2.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) (c+1))) ∧
      v2.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) (c+1)) := by
  have hm := (row91 l).shape.1
  obtain ⟨hpi, hmi⟩ := pairPtr_eq (row91 l) h6
  have hi10 : pairPtr (row91 l) c < 10 := by rw [hpi]; unfold pairIndex; split <;> omega
  have hhalf1 : halfBit (row91 l) c = 1 := by
    unfold halfBit at hhalf ⊢; split_ifs at hhalf ⊢ <;> omega
  obtain ⟨_, _, st1, _⟩ := pairPtr_step l hc
  have sH1 := piece_run storeH1 (by decide) v1b v1b_pc (by
    simp only [Result.obligs, storeH1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, v1b_22, bv_ofNat_add]
    repeat' first | constructor | exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
  let v2 := storeH1.res.toState v1b
  have rH1 : RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1b v2 := SymState.regsPreserved rfl v1b _
  have pw1 : PairWrite u v2 (pairIndex (row91 l) c) (memberIndex (row91 l) c) x := by
    rw [← hpi, ← hmi, hhalf1]
    refine ⟨fun a ha1 ha2 ha3 => ?_, ?_, ?_⟩
    · rw [← v1b_mem a]
      apply memEval_eq_of_ne
      simp only [storeH1.res, List.forall_mem_cons, Addr.eval, E.eval, BitVec.add_zero,
        v1b_22, bv_ofNat_add, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨?_, ?_, ?_⟩
      all_goals (intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; omega)
    · simp only [lowAt, Nat.mul_one,
        show pairA (pairPtr (row91 l) c) + 40 + 16 = pairA (pairPtr (row91 l) c) + 56 by omega,
        show pairA (pairPtr (row91 l) c) + 56 + 8 = pairA (pairPtr (row91 l) c) + 64 by omega,
        v2, Result.toState_getMem, storeH1.res, memEval, Addr.eval, E.eval, BitVec.add_zero,
        v1b_22, bv_ofNat_add, v1b_nd.1, v1b_nd.2.1, if_true]
      repeat' rw [if_neg (ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by omega))]
      exact ⟨rfl, rfl⟩
    · simp only [if_neg (by decide : (1 : Nat) ≠ 0), v2, Result.toState_getMem, storeH1.res,
        memEval, Addr.eval, E.eval, Addr.toE_eval, BitVec.add_zero, v1b_22, BinOp.eval,
        v1b_nd.2.2, v1b_mem, if_true]
      rfl
  obtain ⟨hp', hh'⟩ := st1 h6 hhalf
  refine ⟨v2, sH1, rfl, rH1, by rw [Saved, if_pos h6]; exact pw1, v1b_15, ?_, ?_⟩
  · rw [hp']; simp only [v2, Result.toState_getReg, storeH1.res, RegFile.get, E.eval,
      BinOp.eval, v1b_22, bv_ofNat_add, pairA, show 0x3600 + 72 * pairPtr (row91 l) c + 72 =
      0x3600 + 72 * (pairPtr (row91 l) c + 1) by omega]
  · rw [hh']; rfl

private theorem store_root_run (l : Fin 4) {c : Nat} {u v1a : MachineState} {x : Node}
    (hc : c < (row91 l).size) (h6 : ¬ c < (row91 l).plain + 6)
    (v1a_pc : v1a.pc = foldPC 128) (v1a_mem : ∀ a, v1a.getMem a = u.getMem a)
    (v1a_7 : v1a.getReg .x7 = BitVec.ofNat 64 ((row91 l).plain + 6))
    (v1a_14 : v1a.getReg .x14 = BitVec.ofNat 64 c)
    (v1a_15 : v1a.getReg .x15 = u.getReg .x15)
    (v1a_22 : v1a.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)))
    (v1a_26 : v1a.getReg .x26 = 0x1000#64)
    (v1a_31 : v1a.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) c))
    (v1a_nd : NodeRegs v1a .x28 .x29 .x30 x) :
    ∃ v2, Steps verifyImage v1a 8 8 v2 ∧
      v2.pc = foldPC 136 ∧ RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1a v2 ∧
      Saved (row91 l) c u v2 x ∧
      v2.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) (c+1))) ∧
      v2.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) (c+1)) := by
  have hsz : (row91 l).size < 2^64 := by fin_cases l <;> decide
  have hj : c - ((row91 l).plain + 6) < 3 := by unfold S54F.Row.size at hc; omega
  obtain ⟨_, _, _, stR⟩ := pairPtr_step l hc
  have hsub : v1a.getReg .x14 - v1a.getReg .x7 = BitVec.ofNat 64 (c - ((row91 l).plain + 6)) := by
    rw [v1a_14, v1a_7]; exact bv_ofNat_sub (by omega) (by omega)
  have hbase : v1a.getReg .x26 + ((v1a.getReg .x14 - v1a.getReg .x7) <<< 4) =
      BitVec.ofNat 64 (0x1000 + 16 * (c - ((row91 l).plain + 6))) := by
    rw [v1a_26, hsub, bv_shl_ofNat_eq _ 4 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  have e16 : v1a.getReg .x26 + ((v1a.getReg .x14 - v1a.getReg .x7) <<< 4) + 16#64 =
      BitVec.ofNat 64 (0x1010 + 16 * (c - ((row91 l).plain + 6))) := by
    rw [hbase, bv_ofNat_add]; congr 1; omega
  have e24 : v1a.getReg .x26 + ((v1a.getReg .x14 - v1a.getReg .x7) <<< 4) + 24#64 =
      BitVec.ofNat 64 (0x1018 + 16 * (c - ((row91 l).plain + 6))) := by
    rw [hbase, bv_ofNat_add]; congr 1; omega
  have sR := piece_run storeRoot (by decide) v1a v1a_pc (by
    simp only [Result.obligs, storeRoot.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod]
    change accessValid (v1a.getReg .x26 + ((v1a.getReg .x14 - v1a.getReg .x7) <<< 4) + 24#64) 8 = true ∧
           accessValid (v1a.getReg .x26 + ((v1a.getReg .x14 - v1a.getReg .x7) <<< 4) + 16#64) 8 = true
    rw [e24, e16]
    exact ⟨ofNat_valid (by omega) (by omega), ofNat_valid (by omega) (by omega)⟩)
  let v2 := storeRoot.res.toState v1a
  have rR : RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1a v2 := SymState.regsPreserved rfl v1a _
  have rwR : RootWrite u v2 (c - ((row91 l).plain + 6)) x := by
    refine ⟨fun a ha1 ha2 => ?_, ?_, ?_⟩
    · rw [← v1a_mem a]
      apply memEval_eq_of_ne
      simp only [storeRoot.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceToNat, Nat.reduceMod, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨?_, ?_⟩
      · intro eq; change a = v1a.getReg .x26 + ((v1a.getReg .x14 - v1a.getReg .x7) <<< 4) + 24#64 at eq
        rw [e24] at eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
      · intro eq; change a = v1a.getReg .x26 + ((v1a.getReg .x14 - v1a.getReg .x7) <<< 4) + 16#64 at eq
        rw [e16] at eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · have e24' : v1a.getReg .x26 + ((v1a.getReg .x14 - v1a.getReg .x7) <<< 4) + 24#64 =
          BitVec.ofNat 64 (0x1010 + 16 * (c - ((row91 l).plain + 6)) + 8) := by
        rw [e24]; congr 1; omega
      have hne : BitVec.ofNat 64 (0x1010 + 16 * (c - ((row91 l).plain + 6))) ≠
          BitVec.ofNat 64 (0x1010 + 16 * (c - ((row91 l).plain + 6)) + 8) :=
        ofNat_ne (by omega) (by omega) (by omega)
      simp only [lowAt, v2, Result.toState_getMem, storeRoot.res, memEval, Addr.eval, E.eval,
        BinOp.eval, BitVec.reduceToNat, Nat.reduceMod, e24', e16, if_neg hne, if_pos rfl]
      exact ⟨v1a_nd.1, v1a_nd.2.1⟩
    · simp only [v2, Result.toState_getReg, storeRoot.res, RegFile.get, E.eval, BinOp.eval]
      change v1a.getReg .x15 ||| (v1a.getReg .x30 <<< (((v1a.getReg .x14 - v1a.getReg .x7) + 40#64).toNat % 64)) = _
      rw [v1a_15, v1a_nd.2.2, hsub, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  obtain ⟨hp', hh'⟩ := stR h6
  have h0 : halfBit (row91 l) c = 0 := by unfold halfBit; rw [if_neg (by omega), if_neg h6]
  refine ⟨v2, sR, rfl, rR, by rw [Saved, if_neg h6]; exact rwR,
    by rw [hp']; exact v1a_22, by rw [hh', ← h0]; exact v1a_31⟩

private theorem store_res_run (l : Fin 4) {c : Nat} {u v1 : MachineState} {x : Node}
    (hc : c < (row91 l).size) (pv1 : v1.pc = foldPC 106)
    (mv1 : ∀ a, v1.getMem a = u.getMem a)
    (v1_1 : v1.getReg .x1 = BitVec.ofNat 64 (row91 l).plain)
    (v1_14 : v1.getReg .x14 = BitVec.ofNat 64 c)
    (v1_15 : v1.getReg .x15 = u.getReg .x15)
    (v1_22 : v1.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)))
    (v1_26 : v1.getReg .x26 = 0x1000#64)
    (v1_31 : v1.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) c))
    (v1_nd : NodeRegs v1 .x28 .x29 .x30 x) :
    ∃ v2 k2, k2 ≤ (if c < (row91 l).plain then 13 else 12) ∧ Steps verifyImage v1 k2 k2 v2 ∧
      v2.pc = foldPC 136 ∧ RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1 v2 ∧
      Saved (row91 l) c u v2 x ∧
      (c < (row91 l).plain + 6 → v2.getReg .x15 = u.getReg .x15) ∧
      v2.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) (c+1))) ∧
      v2.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) (c+1)) := by
  have hsz : (row91 l).size < 2^64 := by fin_cases l <;> decide
  have hplain_lt : (row91 l).plain < 2^64 := by fin_cases l <;> decide
  have sr := piece_run storeRes (by decide) v1 pv1 trivial
  let v1a := storeRes.res.toState v1
  have r1a' : RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1 v1a := SymState.regsPreserved rfl v1 _
  have hgeu : (! (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 ((row91 l).plain + 6))) = decide (¬ c < (row91 l).plain + 6) := by
    have h6 : (row91 l).plain + 6 < 2^64 := by fin_cases l <;> decide
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c < 2^64), bv_ofNat_toNat_of_lt h6]
    by_cases hlt : c < (row91 l).plain + 6 <;> simp [hlt]
  have v1a_7 : v1a.getReg .x7 = BitVec.ofNat 64 ((row91 l).plain + 6) := by
    simp only [v1a, Result.toState_getReg, storeRes.res, RegFile.get, E.eval, BinOp.eval, v1_1]
    exact bv_ofNat_add _ 6
  have v1a_pc : v1a.pc = if c < (row91 l).plain + 6 then foldPC 108 else foldPC 128 := by
    simp only [v1a, Result.toState_pc, storeRes.res, E.eval, BinOp.eval, CmpOp.eval, v1_14, v1_1,
      bv_ofNat_add _ 6, hgeu]
    by_cases hp : c < (row91 l).plain + 6 <;> simp [hp] <;> rfl
  by_cases h6 : c < (row91 l).plain + 6
  · rw [if_pos h6] at v1a_pc
    have sh := piece_run storeHalf (by decide) v1a v1a_pc trivial
    let v1b := storeHalf.res.toState v1a
    have r1b' : RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1a v1b := SymState.regsPreserved rfl v1a _
    have r1ab : RegsPreserved [.x6,.x7,.x15,.x22,.x30,.x31] v1 v1b := r1a'.trans r1b' (by decide) (by decide)
    have v1a_31 : v1a.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) c) := v1_31
    by_cases hhalf : halfBit (row91 l) c = 0
    · have v1b_pc : v1b.pc = foldPC 109 := by
        simp only [v1b, Result.toState_pc, storeHalf.res, E.eval, CmpOp.eval, v1a_31, hhalf]; rfl
      obtain ⟨v2, k2, hk2, sv2, pv2, rv2, svd, v2_15, v2_22, v2_31⟩ :=
        store_h0_run l hc h6 hhalf v1b_pc mv1 v1_1 v1_14 v1_15 v1_22 v1_nd
      exact ⟨v2, 3 + k2, by split_ifs at hk2 ⊢ <;> omega, (sr.trans sh).trans sv2, pv2,
        r1ab.trans rv2 (by decide) (by decide), svd, fun _ => v2_15, v2_22, v2_31⟩
    · have hhalf1 : halfBit (row91 l) c = 1 := by
        unfold halfBit at hhalf ⊢; split_ifs at hhalf ⊢ <;> omega
      have v1b_pc : v1b.pc = foldPC 119 := by
        simp only [v1b, Result.toState_pc, storeHalf.res, E.eval, CmpOp.eval, v1a_31, hhalf1]; rfl
      obtain ⟨v2, sv2, pv2, rv2, svd, v2_15, v2_22, v2_31⟩ :=
        store_h1_run l hc h6 hhalf v1b_pc mv1 v1_15 v1_22 v1_nd
      exact ⟨v2, 12, by split_ifs <;> decide, (sr.trans sh).trans sv2, pv2,
        r1ab.trans rv2 (by decide) (by decide), svd, fun _ => v2_15, v2_22, v2_31⟩
  · rw [if_neg h6] at v1a_pc
    obtain ⟨v2, sv2, pv2, rv2, svd, v2_22, v2_31⟩ :=
      store_root_run l hc h6 v1a_pc mv1 v1a_7 v1_14 v1_15 v1_22 v1_26 v1_31 v1_nd
    exact ⟨v2, 10, by split_ifs <;> decide, sr.trans sv2, pv2,
      r1a'.trans rv2 (by decide) (by decide), svd, fun h => absurd h h6, v2_22, v2_31⟩

theorem chain_save (l : Fin 4) {c : Nat} {u : MachineState} {x : Node}
    (hc : c < (row91 l).size) (pc : u.pc = foldPC 100)
    (x1 : u.getReg .x1 = BitVec.ofNat 64 (row91 l).plain)
    (x14 : u.getReg .x14 = BitVec.ofNat 64 c)
    (x20 : u.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c))
    (x21 : u.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c)))
    (x22 : u.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)))
    (x23 : u.getReg .x23 = BitVec.ofNat 64 (tabBase l + (c - (row91 l).plain) * (htW l * 4)))
    (x26 : u.getReg .x26 = 0x1000#64)
    (x31 : u.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) c))
    (nd : NodeRegs u .x28 .x29 .x30 x) :
    ∃ t k, k ≤ 23 ∧ Steps verifyImage u k k t ∧ t.pc = foldPC (chainIndex l (c+1)) ∧
      RegsPreserved saveRegs u t ∧ Saved (row91 l) c u t x ∧
      t.getReg .x14 = BitVec.ofNat 64 (c+1) ∧
      (c < (row91 l).plain + 6 → t.getReg .x15 = u.getReg .x15) ∧
      t.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*(c+1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l + (c+1))) ∧
      t.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) (c+1))) ∧
      t.getReg .x23 = BitVec.ofNat 64 (tabBase l + ((c+1) - (row91 l).plain) * (htW l * 4)) ∧
      t.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) (c+1)) := by
  have hsz : (row91 l).size < 2^64 := by fin_cases l <;> decide
  obtain ⟨v1, k1, hk1, sv1, pv1, rv1, mv1, v1_23⟩ := after_walk_run l hc pc x1 x14 x23
  have v1_1 : v1.getReg .x1 = BitVec.ofNat 64 (row91 l).plain := (rv1 .x1 (by decide)).trans x1
  have v1_14 : v1.getReg .x14 = BitVec.ofNat 64 c := (rv1 .x14 (by decide)).trans x14
  have v1_15 : v1.getReg .x15 = u.getReg .x15 := rv1 .x15 (by decide)
  have v1_20 : v1.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c) := (rv1 .x20 (by decide)).trans x20
  have v1_21 : v1.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) := (rv1 .x21 (by decide)).trans x21
  have v1_22 : v1.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) c)) := (rv1 .x22 (by decide)).trans x22
  have v1_26 : v1.getReg .x26 = 0x1000#64 := (rv1 .x26 (by decide)).trans x26
  have v1_31 : v1.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) c) := (rv1 .x31 (by decide)).trans x31
  have v1_nd : NodeRegs v1 .x28 .x29 .x30 x := nrKeep nd rv1 (by decide)
  obtain ⟨v2, k2, hk2, sv2, pv2, rv2, svd, v2_15, v2_22, v2_31⟩ :=
    store_res_run l hc pv1 mv1 v1_1 v1_14 v1_15 v1_22 v1_26 v1_31 v1_nd
  have hk12 : k1 + k2 ≤ 18 := by split_ifs at hk1 hk2 <;> omega
  have sN := piece_run nextC (by decide) v2 pv2 trivial
  let t := nextC.res.toState v2
  have rN : RegsPreserved [.x7,.x14,.x20,.x21] v2 t := SymState.regsPreserved rfl v2 _
  have r12 : RegsPreserved saveRegs u v2 := rv1.trans rv2 (by decide) (by decide)
  have rAll : RegsPreserved saveRegs u t := r12.trans rN (by decide) (by decide)
  have hsz_eq : (row91 l).plain + 9 = (row91 l).size := rfl
  have hultN : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (row91 l).size) = decide (c + 1 < (row91 l).size) := by
    simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2^64), bv_ofNat_toNat_of_lt hsz]
  have v2_1 : v2.getReg .x1 = BitVec.ofNat 64 (row91 l).plain := (rv2 .x1 (by decide)).trans v1_1
  have v2_14 : v2.getReg .x14 = BitVec.ofNat 64 c := (rv2 .x14 (by decide)).trans v1_14
  have v2_20 : v2.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c) := (rv2 .x20 (by decide)).trans v1_20
  have v2_21 : v2.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) := (rv2 .x21 (by decide)).trans v1_21
  have v2_23 : v2.getReg .x23 = BitVec.ofNat 64 (tabBase l + ((c+1) - (row91 l).plain) * (htW l * 4)) :=
    (rv2 .x23 (by decide)).trans v1_23
  refine ⟨t, k1 + k2 + 5, by omega, (sv1.trans sv2).trans sN, ?_, rAll, ?_, ?_, ?_, ?_, ?_,
    (rN .x22 (by decide)).trans v2_22, (rN .x23 (by decide)).trans v2_23, (rN .x31 (by decide)).trans v2_31⟩
  · simp only [t, Result.toState_pc, nextC.res, E.eval, BinOp.eval, CmpOp.eval, v2_14, v2_1,
      bv_ofNat_add, hsz_eq, hultN, chainIndex]
    by_cases hlt : c + 1 < (row91 l).size <;> simp [hlt] <;> rfl
  · unfold Saved at svd ⊢
    split_ifs at svd ⊢
    · exact ⟨svd.mem, svd.low, svd.bits⟩
    · exact ⟨svd.mem, svd.low, (rN .x15 (by decide)).trans svd.bits⟩
  · simp only [t, Result.toState_getReg, nextC.res, RegFile.get, E.eval, BinOp.eval, v2_14, bv_ofNat_add]
  · intro h6; exact (rN .x15 (by decide)).trans (v2_15 h6)
  · simp only [t, Result.toState_getReg, nextC.res, RegFile.get, E.eval, BinOp.eval, v2_20]
    rw [BitVec.add_assoc, bv_ofNat_add, show 8 * c + 8 = 8 * (c + 1) by omega]
  · simp only [t, Result.toState_getReg, nextC.res, RegFile.get, E.eval, BinOp.eval, v2_21]
    rw [bv_ofNat_add, show slotA (1 + htChainOff l + c) + 32 = slotA (1 + htChainOff l + (c + 1)) by unfold slotA; omega]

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
    (bits : s.getReg .x15 = baseHdr l lf |||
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
  · have prev : u.getReg .x15 = baseHdr l lf ||| (BitVec.ofNat 64 (hiMaskOf xs) <<< 40) :=
      (frame.1 .x15 (by decide)).trans bits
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

theorem advance (V : Env s0 gd p authTop) (l : Fin 4) {lf : Nat} {s : MachineState} {ds : List Nat}
    (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s) (frame : WalkFrame l c s u)
    (pc : t.pc = foldPC (chainIndex l (c+1))) (rg : RegsPreserved saveRegs u t)
    (save : Saved (row91 l) c u t (w ((row91 l).top c)))
    (t14 : t.getReg .x14 = BitVec.ofNat 64 (c+1))
    (t15_keep : c < (row91 l).plain + 6 → t.getReg .x15 = u.getReg .x15)
    (t20 : t.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*(c+1)))
    (t21 : t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l + (c+1))))
    (t22 : t.getReg .x22 = BitVec.ofNat 64 (pairA (pairPtr (row91 l) (c+1))))
    (t23 : t.getReg .x23 = BitVec.ofNat 64 (tabBase l + ((c+1) - (row91 l).plain) * (htW l * 4)))
    (t31 : t.getReg .x31 = BitVec.ofNat 64 (halfBit (row91 l) (c+1))) :
    ChainAt s0 l tree lf ds (c+1) (Function.update v c w) t ∧
    RegsPreserved lfClob s t ∧ MemEqOutside chRng s t := by
  have regs : RegsPreserved (walkRegs ++ saveRegs) s t := frame.1.trans rg (by decide) (by decide)
  obtain ⟨ft,treeKeep,zeroKeep⟩ := save.frame hc
  have mem := frame.mem.trans ft
  have data := Buffers.keep (show Buffers l tree c v s from ⟨V.rodata h.fr,h.treeWord,h.zeros,h.pairs⟩) frame
  refine ⟨⟨pc,h.fr.step mem (by simp),h.lr.keep regs (by decide),?_,
    (regs _ (by decide)).trans h.x1,(regs _ (by decide)).trans h.x5,
    (regs _ (by decide)).trans h.x11,(regs _ (by decide)).trans h.x12,
    t14,?_,t20,t21,t22,t23,
    (regs _ (by decide)).trans h.x24,(regs _ (by decide)).trans h.x25,
    (regs _ (by decide)).trans h.x26,(regs _ (by decide)).trans h.x27,
    t31,treeKeep.trans data.treeWord,
    fun lt i hi => (zeroKeep (by omega) i hi).trans (data.zeros (by omega) i hi),
    fun i hi => pair_update hc hi (data.pairs i hi) save,?_⟩,regs.mono (by decide),mem⟩
  · intro i hi
    have bound := (htL_le _ l.isLt).1
    refine (mem _ ?_).trans (h.dig i hi)
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)]
    simp only [chRng, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  · by_cases h6 : c < (row91 l).plain + 6
    · rw [t15_keep h6, frame.1 .x15 (by decide), h.x15]
      rw [show c + 1 - ((row91 l).plain + 6) = 0 by omega, show c - ((row91 l).plain + 6) = 0 by omega]
      simp
    · exact (root_extend l hc (by omega) h.x15 h.words frame save).1
  · intro i hi
    exact (root_extend l hc (by omega) h.x15 h.words frame save).2 i hi

theorem chain_walk (V : Env s0 gd p authTop) (l : Fin 4) {lf : Nat} {s : MachineState} {ds : List Nat}
    (hlo : lf < 1024) (ok : PairedVerify.WotsOK l ds) (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) :
    SimRun verifyImage s ((row91 l).walkM (address tree lf) v c (ds.getD c 0)
      ((row91 l).start (fun i => ds.getD i 0) c) (sent p l c)) (22+25*ds.getD c 0)
      (fun t w k => t.pc = foldPC 100 ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧
        Cost k (22+25*ds.getD c 0) (ds.getD c 0)) := by
  obtain ⟨u,su,pu,nd,x16,ru,mu⟩ := chain_load V l ok hc h
  by_cases nz : ds.getD c 0 = 0
  · rw [if_pos nz] at pu
    rw [nz,S54F.Row.walkM]
    refine (SimRun.of_steps_val _ su).conseq (by decide) ?_
    rintro t w k ⟨rfl,rfl,rfl⟩ _
    exact ⟨pu,nd,⟨ru.mono (by decide),fun a _ => mu a⟩,costMono (costSteps _ _) (by decide) (by decide)⟩
  rw [if_neg nz] at pu
  obtain ⟨z,k1,hk1,sz,hz,rz,mz⟩ := chain_start_run V l hlo ok hc h nz pu nd x16 ru mu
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
  refine ((chain_walk V l hlo ok hc h).then_steps_var (M := 23) (Q := _) ?_).conseq
    (by unfold walkBudget; omega) (fun _ _ _ a _ => a)
  rintro u w k ⟨pu,nd,fr,ck⟩ _
  obtain ⟨t,j,hj,run,pt,rt,save,t14,t15,t20,t21,t22,t23,t31⟩ := chain_save l hc pu
    ((fr.1 _ (by decide)).trans h.x1) ((fr.1 _ (by decide)).trans h.x14)
    ((fr.1 _ (by decide)).trans h.x20) ((fr.1 _ (by decide)).trans h.x21)
    ((fr.1 _ (by decide)).trans h.x22) ((fr.1 _ (by decide)).trans h.x23)
    ((fr.1 _ (by decide)).trans h.x26) ((fr.1 _ (by decide)).trans h.x31) nd
  obtain ⟨at',regs,mem⟩ := advance V l hc h fr pt rt save t14 t15 t20 t21 t22 t23 t31
  exact ⟨_,_,_,hj,run,at',regs,mem,costMono (costAdd ck (costSteps _ _)) (by unfold walkBudget; omega) (by omega)⟩

theorem covered_spec : CoveredSpec := covered_of_chain chain_spec

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

/-! The installed verifier, with the shared round merge linked. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv OracleComp

theorem bgsVerify_spec : Survive.VerifyTopP.BgsVerifySpec :=
  bgsVerify_of FtsVerP.mergeRun_survive

section
variable (HT : Survive.VerifyTopP.HtSpec) (PS : Survive.VerifyTopP.PairedPathSpec) {image : Program → Image}
include HT PS

theorem verify_ok_of_ht (hv : image .verify = Survive.verifyImage) :
    Survive.PairedVerifierOk image :=
  Survive.progOkP_of bgsVerify_spec HT PS hv

theorem verify_cycles_shared_of_ht (hv : image .verify = Survive.verifyImage) :
    (Top.sub69 layout69 image).VerificationCycles 550600 :=
  Survive.verify_cycles_of bgsVerify_spec HT PS hv

theorem verify_compressions_of_ht (hv : image .verify = Survive.verifyImage)
    (h : Hash) (input : Input Red.Sizes69 .verify) :
    (evalWithAnswerFn h ((Top.sub69 layout69 image).run .verify input)).compressions ≤ 2258 :=
  Survive.verify_compressions_of bgsVerify_spec HT PS hv h input

end

theorem verify_of_covered_packed (C : Survive.CutDescriptor) (PS : Survive.VerifyTopP.PairedPathSpec) (X : Survive.HtVer.CoveredSpec) (PK : Survive.HtVer.PackedSpec)
    {image : Program → Image} (hv : image .verify = Survive.verifyImage) :
    Survive.PairedVerifierOk image ∧
    (Top.sub69 layout69 image).VerificationCycles 550600 ∧
    ∀ (h : Hash) (input : Input Red.Sizes69 .verify),
      (evalWithAnswerFn h ((Top.sub69 layout69 image).run .verify input)).compressions ≤ 2258 := by
  have ht := Survive.htVerify_iface_of C X PK
  exact ⟨verify_ok_of_ht ht PS hv, verify_cycles_shared_of_ht ht PS hv, verify_compressions_of_ht ht PS hv⟩

theorem cut_valid : Survive.CutDescriptor := fun _ h l => Survive.HtVer.loadedCut h l

theorem paths_valid : Survive.VerifyTopP.PairedPathSpec := Survive.pathSlots_spec

theorem htVerify_spec : Survive.VerifyTopP.HtSpec :=
  Survive.htVerify_of_chain cut_valid Survive.HtVer.chain_spec

variable {image : Program → Image}

theorem verify_ok (hv : image .verify = Survive.verifyImage) :
    Survive.PairedVerifierOk image :=
  verify_ok_of_ht htVerify_spec paths_valid hv

theorem verify_cycles_shared (hv : image .verify = Survive.verifyImage) :
    (Top.sub69 layout69 image).VerificationCycles 550600 :=
  verify_cycles_shared_of_ht htVerify_spec paths_valid hv

theorem verify_compressions (hv : image .verify = Survive.verifyImage)
    (h : Hash) (input : Input Red.Sizes69 .verify) :
    (evalWithAnswerFn h ((Top.sub69 layout69 image).run .verify input)).compressions ≤ 2258 :=
  verify_compressions_of_ht htVerify_spec paths_valid hv h input

end ShrincsGolfCandidate.S2769.Machine
