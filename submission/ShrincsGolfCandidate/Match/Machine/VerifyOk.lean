-- Modified 2026-12-19 (Yukon, CL-c: exact per-role chain budgets in the merged chain loop, proof only; ours): save_run/advance/chain_spec bounded by the role's save cost
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL: one merged chain loop for the verifier fold; idea: RKursatV, submission 0ba8e4cd): chain head, inline walk exit, save/close paths certified per chain
-- Modified 2026-12-19 (Yukon, F10c: one pair loop for plain and table chains and a short root loop; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10b: one walk loop for plain and table chains; idea: RKursatV, submission 0ba8e4cd)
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
  RegsPreserved (.x23 :: walkRegs) s t ∧ ∀ a, Clean l c a → t.getMem a = s.getMem a

/-- Yukon CL: a chain's head also advances the digit and node cursors x20/x21. -/
def ChainFrame (l : Fin 4) (c : Nat) (s t : MachineState) : Prop :=
  RegsPreserved (.x20 :: .x21 :: .x23 :: walkRegs) s t ∧ ∀ a, Clean l c a → t.getMem a = s.getMem a

theorem WalkFrame.trans {l : Fin 4} {c : Nat} {s t u : MachineState}
    (h : WalkFrame l c s t) (k : WalkFrame l c t u) : WalkFrame l c s u :=
  ⟨h.1.trans k.1 (fun _ z => z) (fun _ z => z), fun a ha => (k.2 a ha).trans (h.2 a ha)⟩

theorem WalkFrame.mem {l : Fin 4} {c : Nat} {s t : MachineState}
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

theorem WalkFrame.pair {l : Fin 4} {c : Nat} {s t : MachineState} (h : ∀ a, Clean l c a → t.getMem a = s.getMem a)
    {i d : Nat} (hi : i < 10) (hd : d = 0 ∨ d = 16 ∨ 40 ≤ d ∧ d ≤ 64) :
    t.getMem (BitVec.ofNat 64 (pairA i + d)) = s.getMem (BitVec.ofNat 64 (pairA i + d)) := by
  apply h
  unfold Clean
  rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]
  refine ⟨by unfold pairA; omega, fun st => ?_⟩
  simp only [sourceAt,pairA]
  split <;> omega

theorem WalkFrame.data {l : Fin 4} {c : Nat} {s t : MachineState} (h : ∀ a, Clean l c a → t.getMem a = s.getMem a)
    {tree : Nat} {v : S54F.Table} {i : Nat} (hi : i < 10)
    (p : PairAt (row91 l) tree c v i s) : PairAt (row91 l) tree c v i t := by
  refine ⟨(WalkFrame.pair h hi (Or.inr (Or.inl rfl))).trans p.treeWord,?_,?_,?_⟩
  · intro hc
    obtain ⟨e,f⟩ := p.fst hc
    rw [lowAt,show pairA i+40+8=pairA i+48 by omega]
    exact ⟨(WalkFrame.pair h hi (by omega)).trans e,(WalkFrame.pair h hi (by omega)).trans f⟩
  · intro hc
    obtain ⟨e,f⟩ := p.snd hc
    rw [lowAt,show pairA i+56+8=pairA i+64 by omega]
    exact ⟨(WalkFrame.pair h hi (by omega)).trans e,(WalkFrame.pair h hi (by omega)).trans f⟩
  · intro hc
    exact (WalkFrame.pair h hi (Or.inl rfl)).trans (p.bits hc)

structure Buffers (l : Fin 4) (tree c : Nat) (v : S54F.Table) (s : MachineState) : Prop where
  ro : RodataAt s
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : c < (row91 l).plain → ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairs : ∀ i < (row91 l).m + 3, PairAt (row91 l) tree c v i s

theorem Buffers.keep {l : Fin 4} {tree c : Nat} {v : S54F.Table} {s t : MachineState}
    (b : Buffers l tree c v s) (h : ∀ a, Clean l c a → t.getMem a = s.getMem a) : Buffers l tree c v t := by
  refine ⟨?_,?_,?_,fun i hi => WalkFrame.data h (by have := (row91 l).shape.1; omega) (b.pairs i hi)⟩
  · apply VerifyTopP.ro_keep b.ro
    rintro a ⟨r, hr, ha, _⟩
    rw [List.mem_singleton.mp hr] at ha
    apply WalkFrame.mem h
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
    ∃ t k, k ≤ 7 ∧ Steps verifyImage s k k t ∧ t.pc = foldPC (storeIndex l c) ∧
      RegsPreserved ptrRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 l) c st) ∧
      t.getReg .x6 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)) ∧
      ((row91 l).plain ≤ c → t.getReg .x17 = pointer l c n) ∧
      (c < (row91 l).plain → t.getReg .x17 = s.getReg .x17) := by
  obtain ⟨_,sym,more,_⟩ := checkedStep l c hc
  have pc : s.pc = foldPC (bodyIndex l c) := by simpa [loopPC] using h.pc
  have run := piece_run sym (by unfold bodyIndex; decide) s pc trivial
  let u := (seqResult hiStep.res (bodyIndex l c+2)).toState s
  have ru : RegsPreserved ptrRegs s u := SymState.regsPreserved rfl s _
  have u6 : u.getReg .x6 = (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| packHdr0 0 KIND_F_HT l lf c st 0 := by
    rw [← h.regs.2.2,← h.x13]; rfl
  have pu : u.pc = foldPC 87 := rfl
  have sel : Steps verifyImage u 1 1 (selStep.res.toState u) := piece_run selStep (by decide) u pu trivial
  let w := selStep.res.toState u
  have rw0 : RegsPreserved ptrRegs u w := SymState.regsPreserved rfl u _
  have sub : ∀ r ∈ ptrRegs, r ∈ ptrRegs := fun _ g => g
  have tb : tabBase l < 2^64 := by have := tabBounds l; have : MEMORY_BYTES = 2^24 := rfl; omega
  have wpc : w.pc = if (s.getReg .x17).ult (BitVec.ofNat 64 (tabBase l)) then foldPC 92 else foldPC 88 := by
    change (if (u.getReg .x17).ult (u.getReg .x22) then foldPC 92 else foldPC 88) = _
    rw [show u.getReg .x22 = BitVec.ofNat 64 (tabBase l) from h.x22]; rfl
  have src := h.src
  by_cases plain : c < (row91 l).plain
  · rw [if_pos plain] at src
    have pw : w.pc = foldPC (storeIndex l c) := by rw [wpc,if_pos (walk_ult_low src.2 tb)]; rfl
    refine ⟨w,3,by decide,run.trans sel,pw,ru.trans rw0 sub sub,fun _ => rfl,?_,?_,by omega,fun _ => rfl⟩
    · rw [sourceAt,if_pos plain]; exact src.1
    · change u.getReg .x6 = _
      rw [u6,BitVec.or_comm,siblings,if_pos plain,show hiMaskOf [x] = nodeHiBit x by simp [hiMaskOf]]
      exact packHdr0_or_hiMask _ _ _ _ _ _ (by have := nodeHiBit_lt2 x; omega)
  rw [if_neg plain] at src
  have lo : (row91 l).plain ≤ c := by omega
  obtain ⟨acc,load,dec⟩ := lookup_source l b.ro hc lo height
  have high : (s.getReg .x17).ult (BitVec.ofNat 64 (tabBase l)) = false := by
    have bt := tabBounds l
    have mem : MEMORY_BYTES = 2^24 := rfl
    have ro : RO_FOLD_ODD = 0xff3c90 := rfl
    have i : c - (row91 l).plain < 9 := by unfold S54F.Row.size at hc; omega
    have k : n+1 < htW l := by
      have := (row91 l).shape.2.2.1
      unfold S54F.Row.top S54F.Row.width at height
      change st + (n+1) = htW l - _ - 1 at height
      omega
    have := Nat.mul_le_mul_right (htW l*4) i
    rw [Nat.succ_mul,← Nat.mul_assoc] at this
    rw [Nat.mul_comm 4] at bt
    rw [src]
    unfold pointer tabOffset
    rw [← Nat.mul_assoc]
    exact walk_ult_high (by omega) (by omega) tb
  have pw : w.pc = foldPC (bodyIndex l c+3) := by
    rw [wpc,if_neg (by rw [high]; decide)]; rfl
  let a := sourceAt (row91 l) c st
  let z := (w.setReg .x10 (BitVec.ofNat 64 a)).setPC (w.pc+4)
  have su : Steps verifyImage w 1 1 z := by
    have hf : fetch verifyImage w = some (.base (.LHU .x10 .x17 0)) :=
      (CodeAt.fetch_at codeAt_fold _ _ more.1 w pw).trans rfl
    have us : w.getReg .x17 = pointer l c (n+1) := src
    have eq : ordinaryStep w (.base (.LHU .x10 .x17 0)) = some z := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,us,show signExtend12 0 = 0#64 from rfl,
        BitVec.add_zero,acc,↓reduceIte,execInstrBr]
      exact congrArg (fun q => some ((w.setReg .x10 q).setPC (w.pc+4))) load
    exact Steps.step hf eq (Steps.refl _)
  have pz : z.pc = foldPC (bodyIndex l c+4) := by
    show w.pc + 4 = _
    rw [pw]; exact nextPC _
  have rz : RegsPreserved ptrRegs w z :=
    setReg_regsPreserved (clob := ptrRegs) (rd := .x10) (by decide) w (BitVec.ofNat 64 a)
  let i := (row91 l).ix c st
  have early := (row91 l).earlier lo ((row91 l).top c-1-st)
  change i < (row91 l).m+3 ∧ (row91 l).left i < c ∧ (¬ (row91 l).pad i → (row91 l).left i+1 < c) at early
  have shape := (row91 l).shape.1
  have addr : z.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA i) := by
    change BitVec.ofNat 64 (sourceAt (row91 l) c st) + _ = _
    rw [sourceAt,if_neg plain,BitVec.ofNat_add,BitVec.add_assoc]; exact BitVec.add_zero _
  have sz := piece_run more.2 (by unfold bodyIndex; decide) z pz (by
    simp only [Result.obligs,seqResult,ptrStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,and_true]
    exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
  let t := (seqResult ptrStep.res (storeIndex l c)).toState z
  have rt : RegsPreserved ptrRegs z t := SymState.regsPreserved rfl z _
  refine ⟨t,7,le_rfl,((run.trans sel).trans su).trans sz,rfl,
    ((ru.trans rw0 sub sub).trans rz sub sub).trans rt sub sub,fun _ => rfl,rfl,?_,fun _ => ?_,
    fun hp => absurd hp plain⟩
  · have bits := (b.pairs i early.1).bits (by
      unfold Closed; split
      · exact early.2.1
      next hp => exact early.2.2 hp)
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
    SimRun verifyImage s (hQuery ((row91 l).query (address tree lf) v c st x)) 23
      (fun t ans k => WalkAt l lf c (st+1) n (chainNodeOf ans) t ∧ WalkFrame l c s t ∧ Cost k 25 1) := by
  obtain ⟨u,j,hj,su,pu,ru,mu,u10,u6,u17,u17p⟩ := walk_prepare l hc height b h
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
    (regs _ (by decide)).trans h.x27,?_,(regs _ (by decide)).trans h.x22,
    (regs _ (by decide)).trans h.x23⟩,
    ⟨regs.mono (by decide),?_⟩,?_⟩
  · split
    · next hp =>
      have hs := h.src
      rw [if_pos hp] at hs
      refine ⟨(rt _ (by decide)).trans ((rz _).trans (u10.trans (by rw [sourceAt,if_pos hp]))),?_⟩
      rw [(rt _ (by decide)).trans ((rz _).trans (u17p hp))]
      exact hs.2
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

theorem walk_run (l : Fin 4) {c tree lf : Nat} {v : S54F.Table} (hlo : lf < 1024)
    (hc : c < (row91 l).size) (n st : Nat) (height : st + n = (row91 l).top c)
    {s : MachineState} {x : Node} (b : Buffers l tree c v s)
    (h : WalkAt l lf c st n x s) :
    SimRun verifyImage s ((row91 l).walkM (address tree lf) v c n st x) (23*n)
      (fun t w k => t.pc = foldPC (endIndex l c) ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧
        t.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1)) ∧ Cost k (25*n) n) := by
  induction n generalizing st s x with
  | zero =>
    simp only [S54F.Row.walkM,Nat.mul_zero]
    exact simPure _ (Steps.refl _) ⟨by simpa [loopPC] using h.pc,h.regs,⟨fun _ _ => rfl,fun _ _ => rfl⟩,h.x23,
      costSteps _ _⟩
  | succ n ih =>
    rw [S54F.Row.walkM]
    refine ((walk_step l hlo hc height b h).bind (fun t a _ ht _ =>
      simMapBind (ih (st+1) (by omega) (b.keep ht.2.1.2) ht.1)
        (fun w i => if i = st then x else w i))).conseq (by omega) ?_
    rintro u _ k ⟨t,a,k1,k2,⟨_,f1,c1⟩,_,⟨w,⟨pu,nu,f2,u23,c2⟩,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    exact ⟨pu,nu,f1.trans f2,u23,costMono (costAdd c1 c2) (by omega) (by omega)⟩

def location (r : Reg) (a : Nat) : Addr := ⟨some (.reg r),BitVec.ofNat 64 a⟩

variable {r : S54F.Row} {u t : MachineState} {c tree i : Nat} {w : Nat → Node} {v : S54F.Table}

/-! ### Yukon CL (idea: RKursatV, submission 0ba8e4cd): one merged chain loop.
Fold words (F10H/B7 indices): 76 `addi x1,x0,2`, 77 `addi x15,x15,40`; loop head 78: `x17 = x23; x23 += x31`,
three node loads at x21, `x21 += 32`, the digit at x20, `x20 += 8`, `beq x16,x0,S`; header 87..96, entry 97..99,
walk 100..122 (falls into S); save S = 123..131 (slot stores, `x15 += 16`, `x1 = x1>>1 | x30<<42`, `x14 += 1`,
`x6 = x1 & 7`, `beq x6,x0,C`), 132 `bne x23,x22,L`, 133..134 lone chain (`x15 += 16; x1 >>= 1`); close C = 135
`beq x15,x12,F`, 136 `sd x1,-72(x15)`, 137 `addi x6,x0,18`, 138 `bltu x14,x6,76`; 139..141 roots (`x15 = x26-24`,
`x1 = 4`, `j 77`); F = 142 `or x15,x1,x24`, then the leaf words at 143. -/

abbrev loadRegs : List Reg := [.x10,.x16,.x17,.x20,.x21,.x23,.x28,.x29,.x30]

structure SetupRegs (l : Fin 4) (c : Nat) (s : MachineState) : Prop where
  idx : s.getReg .x14 = BitVec.ofNat 64 c
  tab : s.getReg .x17 = BitVec.ofNat 64 (cursor23 l c)
  next : s.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1))
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x1260 + 8*(c+1))
  x21 : s.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l) + 32*(c+1))

shrincs_block chainE := symRun {} (foldPiece 63 2) (foldPC 63) 2
shrincs_block nodeLoad := symRun {} (foldPiece 65 7) (foldPC 65) 7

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
    ∃ t, Steps verifyImage s 9 9 t ∧
      t.pc = (if ds.getD c 0 = 0 then foldPC 108 else foldPC 72) ∧
      NodeRegs t .x28 .x29 .x30 (sent p l c) ∧ t.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) ∧
      RegsPreserved loadRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ SetupRegs l c t := by
  have pc : s.pc = foldPC 63 := by rw [h.pc, chainIndex, if_pos hc]
  have st := piece_run chainE (by decide) s pc trivial
  let u := chainE.res.toState s
  have ru : RegsPreserved [.x17,.x23] s u := SymState.regsPreserved rfl _ _
  have u17 : u.getReg .x17 = BitVec.ofNat 64 (cursor23 l c) := h.loop.x23
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1)) := by
    change s.getReg .x23 + s.getReg .x31 = _
    rw [h.loop.x23,h.loop.x31,bv_ofNat_add,cursor23_succ]
  have pu : u.pc = foldPC 65 := rfl
  have cL : c < htL l := hc.trans_eq (row91 l).shape.2.1
  have len := htL_le _ l.isLt
  have cnt := validDigit l ok hc
  have ix : 1+htChainOff l+c < 133 := by omega
  have src : u.getReg .x21 = BitVec.ofNat 64 (slotA (1+htChainOff l+c)) := by
    rw [ru .x21 (by decide),h.loop.x21]
    congr 1; unfold slotA; omega
  have addr : u.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c) := by
    rw [ru .x20 (by decide),h.loop.x20,show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl,bv_ofNat_add]
  have node := V.node h.fr _ _ (V.sig.chains _ ix)
    (by unfold slotA Saf; omega) (by unfold slotA Saf; omega) (by unfold slotA Saf; omega)
  have dig := h.dig c cL
  have run := piece_run nodeLoad (by decide) u pu (by
    simp only [Result.obligs,nodeLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,BitVec.reduceToNat,Nat.reduceMod,BitVec.add_zero,src,addr,
      show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl,bv_ofNat_add,slotA]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  let z := nodeLoad.res.toState u
  have rz : RegsPreserved [.x16,.x20,.x21,.x28,.x29,.x30] u z := SymState.regsPreserved rfl _ _
  have mu : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have nd : NodeRegs z .x28 .x29 .x30 (sent p l c) := by
    refine ⟨?_,?_,?_⟩
    · change u.getMem (u.getReg .x21) = _
      rw [src,mu]; exact node.1
    · change u.getMem (u.getReg .x21 + BitVec.ofNat 64 8) = _
      rw [src,bv_ofNat_add,mu]; exact node.2.1
    · change u.getMem (u.getReg .x21 + BitVec.ofNat 64 16) = _
      rw [src,bv_ofNat_add,mu]; exact node.2.2
  have d : z.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := by
    change u.getMem (u.getReg .x20) = _
    rw [addr,mu]; exact dig
  have pos : z.pc = (if ds.getD c 0 = 0 then foldPC 108 else foldPC 72) := by
    have eq : BitVec.ofNat 64 (ds.getD c 0) = 0#64 ↔ ds.getD c 0 = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    change (if (z.getReg .x16 == 0#64) = true then foldPC 108 else foldPC 72) = _
    simp only [d,beq_iff_eq,eq]
  have sz : Steps verifyImage s 9 9 z := st.trans run
  refine ⟨z,sz,pos,nd,d,ru.trans rz (by decide) (by decide),fun a => mu a,
    ⟨?_,(rz _ (by decide)).trans u17,(rz _ (by decide)).trans u23,?_,?_⟩⟩
  · rw [rz _ (by decide),ru _ (by decide)]; exact h.loop.x14
  · change u.getReg .x20 + 8#64 = _
    rw [ru .x20 (by decide),h.loop.x20,bv_ofNat_add] <;> exact congrArg _ (by omega)
  · change u.getReg .x21 + 32#64 = _
    rw [ru .x21 (by decide),h.loop.x21,bv_ofNat_add] <;> exact congrArg _ (by omega)

shrincs_block chainHeader := symRun {} (foldPiece 72 10) (foldPC 72) 10
shrincs_block chainEntry := symRun {} (foldPiece 82 3) (foldPC 82) 3

set_option maxHeartbeats 1600000 in
private theorem setup_top (l : Fin 4) (c : Nat) (hc : c < 22) :
    BitVec.ofNat 64 (htW l) + 18446744073709551615#64 -
      (if (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 ((row91 l).cuts)) then (1 : Word) else 0) =
      BitVec.ofNat 64 ((row91 l).top c) := by
  fin_cases l <;> interval_cases c <;> decide

private theorem init_tail (l : Fin 4) (c n : Nat) {v : MachineState}
    (pc : v.pc = foldPC 82) (hc : c < (row91 l).size)
    (tab : v.getReg .x17 = BitVec.ofNat 64 (cursor23 l c))
    (x16 : v.getReg .x16 = BitVec.ofNat 64 n) (hn : n < htW l)
    (x26 : v.getReg .x26 = 0x1000#64) :
    ∃ t j, j ≤ 3 ∧ Steps verifyImage v j j t ∧ t.pc = foldPC (bodyIndex l c) ∧
      RegsPreserved [.x10,.x17] v t ∧ (∀ q, t.getMem q = v.getMem q) ∧
      (if c < (row91 l).plain then t.getReg .x10 = 0x1000#64 ∧ (t.getReg .x17).toNat < tabBase l
        else t.getReg .x17 = pointer l c n) := by
  refine ⟨_,3,le_rfl,piece_run chainEntry (by decide) v pc trivial,rfl,
    SymState.regsPreserved rfl v _,fun _ => rfl,?_⟩
  have e17 : (chainEntry.res.toState v).getReg .x17 = v.getReg .x17 + (v.getReg .x16 <<< (2 : Nat)) := rfl
  have w : htW l ≤ 54 := by fin_cases l <;> decide
  have sz : (row91 l).size ≤ 22 := by fin_cases l <;> decide
  have lt := cursor23_lt l (c := c) (by omega)
  have sum : v.getReg .x17 + (v.getReg .x16 <<< (2 : Nat)) = BitVec.ofNat 64 (cursor23 l c + n*2^2) := by
    rw [tab,x16,bv_shl_ofNat_eq _ 2 (by decide) (by omega),bv_ofNat_add]
  by_cases plain : c < (row91 l).plain
  · rw [if_pos plain]
    refine ⟨x26,?_⟩
    have room := cursor23_plain l plain
    rw [e17,sum,bv_ofNat_toNat_of_lt (by omega)]
    omega
  · rw [if_neg plain]
    rw [e17,sum,cursor23_table l (by omega),pointer,tabOffset]
    congr 1; omega

abbrev initRegs : List Reg := [.x6,.x7,.x10,.x13,.x17]

set_option maxHeartbeats 1200000 in
theorem chain_start_run (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s u : MachineState} {ds : List Nat} {v : S54F.Table}
    (hlo : lf < 1024) (ok : PairedVerify.WotsOK l ds) (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) (nz : ds.getD c 0 ≠ 0)
    (pc : u.pc = foldPC 72)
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
  have cut : u.getMem (u.getReg .x9 + 56#64) = BitVec.ofNat 64 ((row91 l).cuts) := by
    rw [addr7, mu, ← row_fin]; exact V.row h.fr l.isLt 7 (by decide)
  have start := piece_run chainHeader (by decide) u pc (by
    simp only [Result.obligs,chainHeader.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      addr4,addr7,and_true]
    exact ⟨ofNat_valid (by omega) (by omega),ofNat_valid (by omega) (by omega)⟩)
  let w := chainHeader.res.toState u
  have pos : w.pc = foldPC 82 := rfl
  have header : w.getReg .x13 =
      packHdr0 0 KIND_F_HT l lf c ((row91 l).start (fun i => ds.getD i 0) c) 0 := by
    have x24 := (ru .x24 (by decide)).trans h.x24
    have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr
    change ((u.getReg .x14 <<< (28 : Nat)) ||| u.getReg .x24) |||
      ((u.getMem (u.getReg .x9 + 32#64) + 18446744073709551615#64 -
      (if (u.getReg .x14).ult (u.getMem (u.getReg .x9 + 56#64)) then (1 : Word) else 0) -
        u.getReg .x16) <<< (33 : Nat)) = _
    rw [width,cut,a.idx,x24,baseHdr,hdr,setup_top l c (by omega),x16,bv_ofNat_sub cnt.1 (by omega)]
    exact packHdr0_or_step _ _ _ _ _ (by omega)
  have rw' : RegsPreserved initRegs u w := SymState.regsPreserved rfl u _
  have topW : (row91 l).top c < htW l := by
    have := (row91 l).shape.2.2.1
    have hw : 0 < htW l := by fin_cases l <;> decide
    unfold S54F.Row.top S54F.Row.width
    change htW l - _ - 1 < htW l
    omega
  obtain ⟨t,k,hk,wt,pt,rt,mt,src⟩ := init_tail l c (ds.getD c 0) pos hc a.tab x16
    (by omega) ((ru _ (by decide)).trans h.x26)
  have keep : RegsPreserved initRegs u t :=
    rw'.trans rt (fun _ e => e) (by decide)
  have rs : RegsPreserved (loadRegs ++ initRegs) s t := ru.trans keep (by decide) (by decide)
  refine ⟨t,10+k,by omega,start.trans wt,⟨by rw [loopPC,if_neg nz]; exact pt,
    nrKeep node keep (by decide),(rs _ (by decide)).trans h.x5,
    (rs _ (by decide)).trans h.x11,(rs _ (by decide)).trans h.x12,
    (rt _ (by decide)).trans header,(keep _ (by decide)).trans x16,
    (rs _ (by decide)).trans h.x25,(rs _ (by decide)).trans h.x27,
    src,(rs _ (by decide)).trans h.x22,(keep _ (by decide)).trans a.next⟩,
    keep,fun q => mt q⟩

theorem chain_walk (V : Env s0 gd p authTop) (l : Fin 4) {lf : Nat} {s : MachineState} {ds : List Nat}
    (hlo : lf < 1024) (ok : PairedVerify.WotsOK l ds) (hc : c < (row91 l).size)
    (h : ChainAt s0 l tree lf ds c v s) :
    SimRun verifyImage s ((row91 l).walkM (address tree lf) v c (ds.getD c 0)
      ((row91 l).start (fun i => ds.getD i 0) c) (sent p l c)) (22+25*ds.getD c 0)
      (fun t w k => t.pc = foldPC 108 ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ ChainFrame l c s t ∧
        t.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1)) ∧
        t.getReg .x20 = BitVec.ofNat 64 (0x1260 + 8*(c+1)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l) + 32*(c+1)) ∧
        Cost k (22+25*ds.getD c 0) (ds.getD c 0)) := by
  obtain ⟨u,su,pu,nd,x16,ru,mu,setup⟩ := chain_load V l ok hc h
  by_cases nz : ds.getD c 0 = 0
  · rw [if_pos nz] at pu
    rw [nz,S54F.Row.walkM]
    refine (SimRun.of_steps_val _ su).conseq (by omega) ?_
    rintro t w k ⟨rfl,rfl,rfl⟩ _
    exact ⟨pu,nd,⟨ru.mono (by decide),fun a _ => mu a⟩,setup.next,setup.x20,setup.x21,
      costMono (costSteps _ _) (by omega) (by decide)⟩
  rw [if_neg nz] at pu
  obtain ⟨z,j,hj,sz,hz,rz,mz⟩ := chain_start_run V l hlo ok hc h nz pu nd x16 ru mu setup
  have f : ChainFrame l c s z := ⟨ru.trans rz (by decide) (by decide),fun a _ => (mz a).trans (mu a)⟩
  have z20 : z.getReg .x20 = BitVec.ofNat 64 (0x1260 + 8*(c+1)) := (rz _ (by decide)).trans setup.x20
  have z21 : z.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l) + 32*(c+1)) :=
    (rz _ (by decide)).trans setup.x21
  have height : (row91 l).start (fun i => ds.getD i 0) c + ds.getD c 0 = (row91 l).top c :=
    Nat.sub_add_cancel (validDigit l ok hc).1
  have data : Buffers l tree c v s := ⟨V.rodata h.fr,h.treeWord,h.zeros,h.pairs⟩
  have run := walk_run l hlo hc _ _ height (data.keep f.2) hz
  refine (SimRun.steps_then (su.trans sz) run).conseq (by omega) ?_
  rintro t w k ⟨k',⟨pt,nt,ft,t23,ct⟩,_,rfl⟩ _
  exact ⟨pt,nt,⟨f.1.trans ft.1 (fun _ z => z) (fun _ hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)),
    fun a ha => (ft.2 a ha).trans (f.2 a ha)⟩,t23,(ft.1 _ (by decide)).trans z20,(ft.1 _ (by decide)).trans z21,
    costMono (costAdd (costSteps _ _) ct) (by omega) (by omega)⟩

theorem openNodes_length (l : Fin 4) (v : S54F.Table) {c : Nat} (hc : c < (row91 l).size) :
    (openNodes (row91 l) v c).length = openLen (row91 l) c := by
  have := (row91 l).shape.1
  unfold S54F.Row.size at hc
  unfold openNodes openLen
  split_ifs with h1 h2
  · simp only [List.length_singleton]; exact h2.symm
  · simp only [List.length_nil]; unfold memberIndex at h2 ⊢; split_ifs at h2 ⊢ <;> omega
  · simp only [List.length_take, S54F.Row.roots, List.length_cons, List.length_nil]; omega

theorem acc_step (s k m b : Nat) (hs : s = 2 ∧ k ≤ 1 ∨ s = 4 ∧ k ≤ 2) (hm : m < 2^k) (hb : b < 2) :
    (BitVec.ofNat 64 (accN s k m) >>> (1 : Nat)) ||| (BitVec.ofNat 64 b <<< (42 : Nat)) =
      BitVec.ofNat 64 (accN s (k+1) (m + 2^k * b)) := by
  rcases hs with ⟨rfl,hk⟩|⟨rfl,hk⟩ <;> interval_cases k <;> interval_cases m <;> interval_cases b <;> decide

theorem acc_lone (m : Nat) (hm : m < 2) :
    BitVec.ofNat 64 (accN 2 1 m) >>> (1 : Nat) = BitVec.ofNat 64 (accN 2 2 m) := by
  interval_cases m <;> decide

theorem acc_low (s k m : Nat) (hs : s = 2 ∧ k ≤ 2 ∨ s = 4 ∧ k ≤ 3) (hm : m < 2^k) :
    BitVec.ofNat 64 (accN s k m) &&& 7#64 = BitVec.ofNat 64 (s / 2^k) := by
  rcases hs with ⟨rfl,hk⟩|⟨rfl,hk⟩ <;> interval_cases k <;> interval_cases m <;> decide

theorem acc_pair (a b : Node) :
    BitVec.ofNat 64 (accN 2 2 (nodeHiBit a + 2 * nodeHiBit b)) = upperPair a b := by
  have ha := nodeHiBit_lt2 a
  have hb := nodeHiBit_lt2 b
  unfold upperPair
  generalize nodeHiBit a = x at *
  generalize nodeHiBit b = y at *
  interval_cases x <;> interval_cases y <;> decide

theorem acc_roots (m : Nat) (hm : m < 8) (h : Word) :
    BitVec.ofNat 64 (accN 4 3 m) ||| h = h ||| (BitVec.ofNat 64 m <<< 40) := by
  have e : BitVec.ofNat 64 (accN 4 3 m) = BitVec.ofNat 64 m <<< 40 := by interval_cases m <;> decide
  rw [e,BitVec.or_comm]

theorem hiMask_snoc (xs : List Node) (x : Node) :
    hiMaskOf (xs ++ [x]) = hiMaskOf xs + 2^xs.length * nodeHiBit x := by
  simp [hiMaskOf,List.zipIdx_append]; ring

theorem pairIndex_lt (r : S54F.Row) {c : Nat} (hc : c < r.plain+6) : pairIndex r c < 10 := by
  have := r.shape.1; unfold pairIndex; split <;> omega

theorem role_le (l : Fin 4) (c : Nat) : roleOf l c ≤ 4 := by
  unfold roleOf; split_ifs <;> omega

theorem cost0 {l : Fin 4} {c : Nat} (h : roleOf l c = 0) : saveCost l c = 10 := by unfold saveCost; rw [h] <;> rfl
theorem cost1 {l : Fin 4} {c : Nat} (h : roleOf l c = 1) : saveCost l c = 15 := by unfold saveCost; rw [h] <;> rfl
theorem cost2 {l : Fin 4} {c : Nat} (h : roleOf l c = 2) : saveCost l c = 18 := by unfold saveCost; rw [h] <;> rfl
theorem cost3 {l : Fin 4} {c : Nat} (h : roleOf l c = 3) : saveCost l c = 17 := by unfold saveCost; rw [h] <;> rfl
theorem cost4 {l : Fin 4} {c : Nat} (h : roleOf l c = 4) : saveCost l c = 11 := by unfold saveCost; rw [h] <;> rfl

def closeEnd (l : Fin 4) (c : Nat) : Nat :=
  slotAddr (row91 l) c + (if roleOf l c = 2 then 32 else 16)

def CertOK (l : Fin 4) (c : Nat) : Prop :=
  (sent0 (row91 l) c = 2 ∧ openLen (row91 l) c ≤ 1 ∨ sent0 (row91 l) c = 4 ∧ openLen (row91 l) c ≤ 2) ∧
  (roleOf l c = 0 → c+1 < (row91 l).size ∧ slotAddr (row91 l) (c+1) = slotAddr (row91 l) c + 16 ∧
    sent0 (row91 l) (c+1) = sent0 (row91 l) c ∧ openLen (row91 l) (c+1) = openLen (row91 l) c + 1 ∧
    (c < (row91 l).plain+6 → memberIndex (row91 l) c = 0 ∧ memberIndex (row91 l) (c+1) = 1 ∧
      pairIndex (row91 l) (c+1) = pairIndex (row91 l) c ∧ (row91 l).left (pairIndex (row91 l) c) = c ∧
      c+1 < (row91 l).plain+6)) ∧
  (roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 →
    c < (row91 l).plain+6 ∧ pairA (pairIndex (row91 l) c) + 72 = closeEnd l c ∧ closeEnd l c ≠ 0x1040 ∧
    sent0 (row91 l) c = 2 ∧
    (roleOf l c = 2 → memberIndex (row91 l) c = 0 ∧ (row91 l).pad (pairIndex (row91 l) c) ∧
      (row91 l).left (pairIndex (row91 l) c) = c ∧ openLen (row91 l) c = 0) ∧
    (roleOf l c ≠ 2 → memberIndex (row91 l) c = 1 ∧ ¬(row91 l).pad (pairIndex (row91 l) c) ∧
      (row91 l).left (pairIndex (row91 l) c) + 1 = c ∧ openLen (row91 l) c = 1) ∧
    (roleOf l c ≠ 3 → c+1 < 18 ∧ c+1 < (row91 l).plain+6 ∧ slotAddr (row91 l) (c+1) = closeEnd l c + 40 ∧
      openLen (row91 l) (c+1) = 0 ∧ sent0 (row91 l) (c+1) = 2) ∧
    (roleOf l c = 3 → ¬ c+1 < 18 ∧ c+1 = (row91 l).plain+6 ∧ c+1 < (row91 l).size ∧
      slotAddr (row91 l) (c+1) = 0x1010 ∧ openLen (row91 l) (c+1) = 0 ∧ sent0 (row91 l) (c+1) = 4)) ∧
  (roleOf l c = 4 → c+1 = (row91 l).size ∧ (row91 l).plain+6 ≤ c ∧ openLen (row91 l) c = 2 ∧
    sent0 (row91 l) c = 4) ∧
  slotAddr (row91 l) c % 8 = 0 ∧ slotAddr (row91 l) c + 16 ≤ 0x38d0 ∧ 0x1010 ≤ slotAddr (row91 l) c ∧
  (slotAddr (row91 l) c + 16 ≤ 0x1040 ∨ 0x3600 ≤ slotAddr (row91 l) c) ∧
  (BitVec.ofNat 64 (sent0 (row91 l) c / 2^(openLen (row91 l) c + 1)) == 0#64) =
    decide (sent0 (row91 l) c / 2^(openLen (row91 l) c + 1) = 0) ∧
  (BitVec.ofNat 64 (cursor23 l (c+1)) != BitVec.ofNat 64 (tabBase l)) = !decide (cursor23 l (c+1) = tabBase l) ∧
  (BitVec.ofNat 64 (closeEnd l c) == ADDR_HOUT) = decide (closeEnd l c = 0x1040) ∧
  (BitVec.ofNat 64 (slotAddr (row91 l) c + 16) == ADDR_HOUT) = decide (slotAddr (row91 l) c + 16 = 0x1040) ∧
  CmpOp.ltu.eval (BitVec.ofNat 64 (c+1)) 18#64 = decide (c+1 < 18) ∧
  (roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 →
    BitVec.ofNat 64 (closeEnd l c) + 18446744073709551544#64 = BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) ∧
  cursor23 l (c+1) < 2^64 ∧ tabBase l < 2^64

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
instance (l : Fin 4) (c : Nat) : Decidable (CertOK l c) := by
  unfold CertOK; infer_instance

section
set_option Elab.async false
set_option maxHeartbeats 1600000
private theorem certE0 (c : Nat) (hi : c < 6) : CertOK 0 c := by interval_cases c <;> decide
private theorem certE6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : CertOK 0 c := by interval_cases c <;> decide
private theorem certE12 (c : Nat) (lo : 12 ≤ c) (hi : c < 17) : CertOK 0 c := by interval_cases c <;> decide
private theorem certE17 (c : Nat) (lo : 17 ≤ c) (hi : c < 21) : CertOK 0 c := by interval_cases c <;> decide
private theorem certO0 (c : Nat) (hi : c < 6) : CertOK 1 c := by interval_cases c <;> decide
private theorem certO6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : CertOK 1 c := by interval_cases c <;> decide
private theorem certO12 (c : Nat) (lo : 12 ≤ c) (hi : c < 17) : CertOK 1 c := by interval_cases c <;> decide
private theorem certO17 (c : Nat) (lo : 17 ≤ c) (hi : c < 22) : CertOK 1 c := by interval_cases c <;> decide
private theorem certT0 (c : Nat) (hi : c < 6) : CertOK 2 c := by interval_cases c <;> decide
private theorem certT6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : CertOK 2 c := by interval_cases c <;> decide
private theorem certT12 (c : Nat) (lo : 12 ≤ c) (hi : c < 17) : CertOK 2 c := by interval_cases c <;> decide
private theorem certT17 (c : Nat) (lo : 17 ≤ c) (hi : c < 21) : CertOK 2 c := by interval_cases c <;> decide
private theorem certH0 (c : Nat) (hi : c < 6) : CertOK 3 c := by interval_cases c <;> decide
private theorem certH6 (c : Nat) (lo : 6 ≤ c) (hi : c < 12) : CertOK 3 c := by interval_cases c <;> decide
private theorem certH12 (c : Nat) (lo : 12 ≤ c) (hi : c < 17) : CertOK 3 c := by interval_cases c <;> decide
private theorem certH17 (c : Nat) (lo : 17 ≤ c) (hi : c < 22) : CertOK 3 c := by interval_cases c <;> decide
end

theorem certOK (l : Fin 4) {c : Nat} (hc : c < (row91 l).size) : CertOK l c := by
  fin_cases l
  · exact if x : c < 6 then certE0 c x else if y : c < 12 then certE6 c (by omega) y
      else if z : c < 17 then certE12 c (by omega) z else certE17 c (by omega) hc
  · exact if x : c < 6 then certO0 c x else if y : c < 12 then certO6 c (by omega) y
      else if z : c < 17 then certO12 c (by omega) z else certO17 c (by omega) hc
  · exact if x : c < 6 then certT0 c x else if y : c < 12 then certT6 c (by omega) y
      else if z : c < 17 then certT12 c (by omega) z else certT17 c (by omega) hc
  · exact if x : c < 6 then certH0 c x else if y : c < 12 then certH6 c (by omega) y
      else if z : c < 17 then certH12 c (by omega) z else certH17 c (by omega) hc

shrincs_block saveHead := symRun {} (foldPiece 108 9) (foldPC 108) 9
shrincs_block saveOpen := symRun {} (foldPiece 117 1) (foldPC 117) 1
shrincs_block saveLone := symRun {} (foldPiece 118 2) (foldPC 118) 2
shrincs_block closeTest := symRun {} (foldPiece 120 1) (foldPC 120) 1
shrincs_block closeStore := symRun {} (foldPiece 121 3) (foldPC 121) 3
shrincs_block blockOpen := symRun {} (foldPiece 61 2) (foldPC 61) 2
shrincs_block rootsOpen := symRun {} (foldPiece 124 3) (foldPC 124) 3
shrincs_block rootsSlot := symRun {} (foldPiece 62 1) (foldPC 62) 1
shrincs_block finOr := symRun {} (foldPiece 127 1) (foldPC 127) 1

abbrev saveRegs : List Reg := [.x1,.x6,.x14,.x15,.x30]

structure SaveOut (l : Fin 4) (lf c m b : Nat) (x : Node) (u z : MachineState) : Prop where
  mem : ∀ a : Word, a.toNat ≠ slotAddr (row91 l) c → a.toNat ≠ slotAddr (row91 l) c + 8 →
    (roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 → a.toNat ≠ pairA (pairIndex (row91 l) c)) →
    z.getMem a = u.getMem a
  low : lowAt z (slotAddr (row91 l) c) x
  bits : roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 →
    z.getMem (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) =
      BitVec.ofNat 64 (accN 2 2 (m + 2^(openLen (row91 l) c) * b))
  x14 : z.getReg .x14 = BitVec.ofNat 64 (c+1)
  x15 : c+1 < (row91 l).size → z.getReg .x15 = BitVec.ofNat 64 (slotAddr (row91 l) (c+1))
  x1 : c+1 < (row91 l).size → z.getReg .x1 = BitVec.ofNat 64 (accN (sent0 (row91 l) (c+1))
    (openLen (row91 l) (c+1)) (if roleOf l c = 0 then m + 2^(openLen (row91 l) c) * b else 0))
  fin : (row91 l).size ≤ c+1 → z.getReg .x15 =
    BitVec.ofNat 64 (accN 4 3 (m + 2^(openLen (row91 l) c) * b)) ||| baseHdr l lf
  pc : z.pc = foldPC (chainIndex l (c+1))

set_option maxHeartbeats 1600000 in
theorem save_run (l : Fin 4) {lf c m : Nat} (hc : c < (row91 l).size) {u : MachineState} {x : Node}
    (pc : u.pc = foldPC 108) (nd : NodeRegs u .x28 .x29 .x30 x)
    (hm : m < 2^(openLen (row91 l) c))
    (x1 : u.getReg .x1 = BitVec.ofNat 64 (accN (sent0 (row91 l) c) (openLen (row91 l) c) m))
    (x14 : u.getReg .x14 = BitVec.ofNat 64 c)
    (x15 : u.getReg .x15 = BitVec.ofNat 64 (slotAddr (row91 l) c))
    (x12 : u.getReg .x12 = ADDR_HOUT) (x22 : u.getReg .x22 = BitVec.ofNat 64 (tabBase l))
    (x23 : u.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1))) (x24 : u.getReg .x24 = baseHdr l lf)
    (x26 : u.getReg .x26 = 0x1000#64) :
    ∃ z k, k ≤ saveCost l c ∧ Steps verifyImage u k k z ∧ RegsPreserved saveRegs u z ∧
      SaveOut l lf c m (nodeHiBit x) x u z := by
  have cert := certOK l hc
  obtain ⟨cs,c0,c13,c4,s8,sTop,sLow,sGap,b1,b2,b3,b3',b4,b5,lt1,lt2⟩ := cert
  have hb : (nodeHiBit x) < 2 := nodeHiBit_lt2 x
  have hsz : (row91 l).size = (row91 l).plain + 9 := rfl
  have shape := (row91 l).shape.1
  have big : (BitVec.ofNat 64 c).toNat = c := bv_ofNat_toNat_of_lt (by omega)
  have a8 : BitVec.ofNat 64 (slotAddr (row91 l) c) + 8#64 = BitVec.ofNat 64 ((slotAddr (row91 l) c)+8) := bv_ofNat_add _ _
  have v0 : accessValid (BitVec.ofNat 64 (slotAddr (row91 l) c)) 8 = true := ofNat_valid s8 (by omega)
  have v8 : accessValid (BitVec.ofNat 64 ((slotAddr (row91 l) c)+8)) 8 = true := ofNat_valid (by omega) (by omega)
  have h0 := piece_run saveHead (by decide) u pc (by
    simp only [Result.obligs,saveHead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero,x15,a8,v0,v8,
      and_self])
  let t1 := saveHead.res.toState u
  have r1 : RegsPreserved saveRegs u t1 := SymState.regsPreserved rfl u _
  have m1 : ∀ a : Word, a ≠ BitVec.ofNat 64 (slotAddr (row91 l) c) → a ≠ BitVec.ofNat 64 ((slotAddr (row91 l) c)+8) → t1.getMem a = u.getMem a := by
    intro a ha hb'
    simp [t1,Result.toState,SymState.toState_getMem,saveHead.res,memEval,Addr.eval,E.eval,x15,a8,ha,hb']
  have l1 : lowAt t1 (slotAddr (row91 l) c) x := by
    have ne8 : BitVec.ofNat 64 (slotAddr (row91 l) c) ≠ BitVec.ofNat 64 ((slotAddr (row91 l) c)+8) := ofNat_ne (by omega) (by omega) (by omega)
    rw [lowAt]
    simp [t1,Result.toState,SymState.toState_getMem,saveHead.res,memEval,Addr.eval,E.eval,x15,a8,nd.1,nd.2.1,ne8]
  have t15 : t1.getReg .x15 = BitVec.ofNat 64 ((slotAddr (row91 l) c)+16) := by
    change u.getReg .x15 + 16#64 = _
    rw [x15]; exact bv_ofNat_add _ _
  have t14 : t1.getReg .x14 = BitVec.ofNat 64 (c+1) := by
    change u.getReg .x14 + 1#64 = _
    rw [x14]; exact bv_ofNat_add _ _
  have t1x : t1.getReg .x1 = BitVec.ofNat 64 (accN (sent0 (row91 l) c) ((openLen (row91 l) c)+1) (m + 2^(openLen (row91 l) c) * (nodeHiBit x))) := by
    change (u.getReg .x1 >>> (1 : Nat)) ||| (u.getReg .x30 <<< (42 : Nat)) = _
    rw [x1,nd.2.2]
    exact acc_step _ _ _ _ cs hm hb
  have hm' : m + 2^(openLen (row91 l) c) * (nodeHiBit x) < 2^((openLen (row91 l) c)+1) := by
    have : 2^((openLen (row91 l) c)+1) = 2^(openLen (row91 l) c) + 2^(openLen (row91 l) c) := by rw [Nat.pow_succ]; omega
    have : 2^(openLen (row91 l) c) * (nodeHiBit x) ≤ 2^(openLen (row91 l) c) * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have t16 : t1.getReg .x6 = BitVec.ofNat 64 ((sent0 (row91 l) c) / 2^((openLen (row91 l) c)+1)) := by
    change t1.getReg .x1 &&& 7#64 = _
    rw [t1x]
    exact acc_low _ _ _ (by rcases cs with ⟨h1,h2⟩|⟨h1,h2⟩ <;> [left; right] <;> exact ⟨h1,by omega⟩) hm'
  have p1 : t1.pc = if (BitVec.ofNat 64 ((sent0 (row91 l) c) / 2^((openLen (row91 l) c)+1)) == 0#64) = true then foldPC 120 else foldPC 117 := by
    change (if (t1.getReg .x6 == 0#64) = true then foldPC 120 else foldPC 117) = _
    rw [t16]
  have closePath : ∀ (t : MachineState) (E : Nat), t.pc = foldPC 120 →
      (roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3) → E = closeEnd l c →
      t.getReg .x15 = BitVec.ofNat 64 E → t.getReg .x1 = BitVec.ofNat 64 (accN 2 2 (m + 2^(openLen (row91 l) c) * (nodeHiBit x))) →
      t.getReg .x14 = BitVec.ofNat 64 (c+1) → t.getReg .x12 = ADDR_HOUT → t.getReg .x26 = 0x1000#64 →
      ∃ z j, j ≤ 8 ∧ (c + 1 < 18 → j ≤ 6) ∧ Steps verifyImage t j j z ∧ RegsPreserved saveRegs t z ∧
        (∀ a : Word, a.toNat ≠ pairA (pairIndex (row91 l) c) → z.getMem a = t.getMem a) ∧
        z.getMem (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) = BitVec.ofNat 64 (accN 2 2 (m + 2^(openLen (row91 l) c) * (nodeHiBit x))) ∧
        z.getReg .x14 = BitVec.ofNat 64 (c+1) ∧
        z.getReg .x15 = BitVec.ofNat 64 (slotAddr (row91 l) (c+1)) ∧
        z.getReg .x1 = BitVec.ofNat 64 (accN (sent0 (row91 l) (c+1)) (openLen (row91 l) (c+1)) 0) ∧
        z.pc = foldPC 63 := by
    intro t E pt role hE t15' t1' t14' t12 t26
    subst hE
    obtain ⟨lo,hEnd,hne,_,_,_,nx,last⟩ := c13 role
    have pi10 := pairIndex_lt (row91 l) lo
    have pe : pairA (pairIndex (row91 l) c) < 2^60 := by unfold pairA; omega
    have q0 := piece_run closeTest (by decide) t pt trivial
    let t2 := closeTest.res.toState t
    have p2 : t2.pc = foldPC 121 := by
      change (if (t.getReg .x15 == t.getReg .x12) = true then foldPC 127 else foldPC 121) = _
      rw [t15',t12,b3,decide_eq_false hne]; rfl
    have ad : t2.getReg .x15 + 18446744073709551544#64 = BitVec.ofNat 64 (pairA (pairIndex (row91 l) c)) := by
      change t.getReg .x15 + _ = _
      rw [t15']; exact b5 role
    have q1 := piece_run closeStore (by decide) t2 p2 (by
      simp only [Result.obligs,closeStore.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ad,and_true]
      exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
    let t3 := closeStore.res.toState t2
    have mem3 : ∀ a : Word, a.toNat ≠ pairA (pairIndex (row91 l) c) → t3.getMem a = t.getMem a := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (pairA (pairIndex (row91 l) c)) := by
        rintro rfl; apply ha; rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [t3,Result.toState,SymState.toState_getMem,closeStore.res,memEval,Addr.eval,E.eval,ad,hne]
      exact SymState.memEq_of_nil rfl t _ a
    have bit3 : t3.getMem (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) = BitVec.ofNat 64 (accN 2 2 (m + 2^(openLen (row91 l) c) * (nodeHiBit x))) := by
      simp only [t3,Result.toState,SymState.toState_getMem,closeStore.res,memEval,Addr.eval,E.eval,ad,if_true]
      exact t1'
    have r23 : RegsPreserved saveRegs t t3 := (SymState.regsPreserved (clob := saveRegs) rfl t _).trans
      (SymState.regsPreserved (clob := saveRegs) rfl t2 _) (fun _ h => h) (fun _ h => h)
    have p3 : t3.pc = if decide (c+1 < 18) = true then foldPC 61 else foldPC 124 := by
      change (if CmpOp.ltu.eval (t.getReg .x14) 18#64 = true then foldPC 61 else foldPC 124) = _
      rw [t14',b4]
    by_cases early : c + 1 < 18
    · obtain ⟨_,lt6,slot',ol,so⟩ := nx (by intro h3; exact (last h3).1 early)
      have p3' : t3.pc = foldPC 61 := by rw [p3,decide_eq_true early]; rfl
      have q2 := piece_run blockOpen (by decide) t3 p3' trivial
      let t4 := blockOpen.res.toState t3
      refine ⟨t4,1+3+2,by omega,fun _ => by omega,(q0.trans q1).trans q2,
        r23.trans (SymState.regsPreserved (clob := saveRegs) rfl t3 _) (fun _ h => h) (fun _ h => h),
        fun a ha => (mem3 a ha),bit3,?_,?_,?_,rfl⟩
      · change t.getReg .x14 = _; exact t14'
      · change t3.getReg .x15 + 40#64 = _
        rw [show t3.getReg .x15 = t.getReg .x15 from rfl,t15',slot']; exact bv_ofNat_add _ _
      · change (2#64 : Word) = _
        rw [ol,so]; rfl
    · obtain ⟨_,_,_,slot',ol,so⟩ := last (by
        rcases role with h|h|h
        · exact absurd ((nx (by omega)).1) early
        · exact absurd ((nx (by omega)).1) early
        · exact h)
      have p3' : t3.pc = foldPC 124 := by rw [p3,decide_eq_false early]; rfl
      have q2 := piece_run rootsOpen (by decide) t3 p3' trivial
      let t4 := rootsOpen.res.toState t3
      have q3 := piece_run rootsSlot (by decide) t4 rfl trivial
      let t5 := rootsSlot.res.toState t4
      refine ⟨t5,1+3+3+1,by omega,fun h => absurd h early,((q0.trans q1).trans q2).trans q3,
        (r23.trans (SymState.regsPreserved (clob := saveRegs) rfl t3 _) (fun _ h => h) (fun _ h => h)).trans
          (SymState.regsPreserved (clob := saveRegs) rfl t4 _) (fun _ h => h) (fun _ h => h),
        fun a ha => (mem3 a ha),bit3,?_,?_,?_,rfl⟩
      · change t.getReg .x14 = _; exact t14'
      · change t.getReg .x26 + 18446744073709551592#64 + 40#64 = _
        rw [t26,slot']; decide
      · change (4#64 : Word) = _
        rw [ol,so]; rfl
  by_cases opn : (sent0 (row91 l) c) / 2^((openLen (row91 l) c)+1) ≠ 0
  · have p1' : t1.pc = foldPC 117 := by rw [p1,b1,decide_eq_false opn]; rfl
    have q1 := piece_run saveOpen (by decide) t1 p1' trivial
    let t2 := saveOpen.res.toState t1
    have p2 : t2.pc = if (!decide (cursor23 l (c+1) = tabBase l)) = true then foldPC 63 else foldPC 118 := by
      change (if (t1.getReg .x23 != t1.getReg .x22) = true then foldPC 63 else foldPC 118) = _
      rw [show t1.getReg .x23 = u.getReg .x23 from rfl,show t1.getReg .x22 = u.getReg .x22 from rfl,x23,x22,b2]
    by_cases same : cursor23 l (c+1) = tabBase l
    ·
      have rl : roleOf l c = 2 := by unfold roleOf; rw [if_pos opn,if_pos same]
      have p2' : t2.pc = foldPC 118 := by rw [p2,decide_eq_true same]; rfl
      have q2 := piece_run saveLone (by decide) t2 p2' trivial
      let t3 := saveLone.res.toState t2
      obtain ⟨_,_,_,s2l,lone,_,_,_⟩ := c13 (Or.inr (Or.inl rl))
      obtain ⟨_,_,_,k0⟩ := lone rl
      have t3x : t3.getReg .x1 = BitVec.ofNat 64 (accN 2 2 (m + 2^(openLen (row91 l) c) * (nodeHiBit x))) := by
        change t1.getReg .x1 >>> (1 : Nat) = _
        rw [t1x]
        rw [s2l,k0]
        exact acc_lone _ (by rw [k0] at hm'; simpa using hm')
      have t35 : t3.getReg .x15 = BitVec.ofNat 64 (closeEnd l c) := by
        change t1.getReg .x15 + 16#64 = _
        rw [t15,bv_ofNat_add,closeEnd,if_pos rl]
      have e18 := ((c13 (Or.inr (Or.inl rl))).2.2.2.2.2.2.1 (by omega)).1
      obtain ⟨z,j,_,hj,sz,rz,mz,bz,z14,z15,z1x,pz⟩ := closePath t3 _ rfl (Or.inr (Or.inl rl)) rfl t35 t3x
        (by change t1.getReg .x14 = _; exact t14) (by change u.getReg .x12 = _; exact x12)
        (by change u.getReg .x26 = _; exact x26)
      have r3 : RegsPreserved saveRegs u t3 := (r1.trans (SymState.regsPreserved (clob := saveRegs) rfl t1 _) (fun _ h => h) (fun _ h => h)).trans
        (SymState.regsPreserved (clob := saveRegs) rfl t2 _) (fun _ h => h) (fun _ h => h)
      refine ⟨z,9+1+2+j,by have := hj e18; have := cost2 rl; omega,((h0.trans q1).trans q2).trans sz,r3.trans rz (fun _ h => h) (fun _ h => h),?_⟩
      have nxt := (c13 (Or.inr (Or.inl rl))).2.2.2.2.2.2.1 (by omega)
      refine ⟨fun a ha hb' hp => (mz a (hp (Or.inr (Or.inl rl)))).trans (m1 a ?_ ?_),?_,fun _ => bz,z14,
        fun _ => z15,fun _ => by rw [z1x,if_neg (by omega)],fun hs => absurd hs (by omega),?_⟩
      · rintro rfl; apply ha; rw [bv_ofNat_toNat_of_lt (by omega)]
      · rintro rfl; apply hb'; rw [bv_ofNat_toNat_of_lt (by omega)]
      · obtain ⟨_,hEnd,_⟩ := c13 (Or.inr (Or.inl rl))
        have pi10 := pairIndex_lt (row91 l) (c13 (Or.inr (Or.inl rl))).1
        have pe : pairA (pairIndex (row91 l) c) < 2^60 := by unfold pairA; omega
        have ee : (slotAddr (row91 l) c) = pairA (pairIndex (row91 l) c) + 40 := by
          have := hEnd; unfold closeEnd at this; rw [if_pos rl] at this; omega
        rw [lowAt] at l1 ⊢
        rw [mz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          mz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact l1
      · have n1 := nxt.2.1
        have := (row91 l).shape.1
        rw [pz,chainIndex,if_pos (by unfold S54F.Row.size; omega)]
    ·
      have rl : roleOf l c = 0 := by unfold roleOf; rw [if_pos opn,if_neg same]
      have p2' : t2.pc = foldPC 63 := by
        rw [p2,decide_eq_false same]; rfl
      obtain ⟨nlt,slot',so,ol,_⟩ := c0 rl
      have r2 : RegsPreserved saveRegs u t2 := r1.trans (SymState.regsPreserved (clob := saveRegs) rfl t1 _) (fun _ h => h) (fun _ h => h)
      refine ⟨t2,9+1,by have := cost0 rl; omega,h0.trans q1,r2,?_⟩
      refine ⟨fun a ha hb' hp => (show t2.getMem a = t1.getMem a from rfl).trans (m1 a ?_ ?_),
        l1,fun h => absurd h (by omega),t14,fun _ => ?_,fun _ => ?_,fun hs => absurd hs (by omega),?_⟩
      · rintro rfl; apply ha; rw [bv_ofNat_toNat_of_lt (by omega)]
      · rintro rfl; apply hb'; rw [bv_ofNat_toNat_of_lt (by omega)]
      · exact t15.trans (by rw [slot'])
      · rw [show t2.getReg .x1 = t1.getReg .x1 from rfl,t1x,if_pos rl,so,ol]
      · rw [p2',chainIndex,if_pos nlt]
  ·
    have p1' : t1.pc = foldPC 120 := by rw [p1,b1,decide_eq_true (not_not.mp opn)]; rfl
    by_cases fin : (slotAddr (row91 l) c) + 16 = 0x1040
    · have rl : roleOf l c = 4 := by unfold roleOf; rw [if_neg opn,if_pos fin]
      obtain ⟨last,lo,k2,s4⟩ := c4 rl
      have q1 := piece_run closeTest (by decide) t1 p1' trivial
      let t2 := closeTest.res.toState t1
      have p2 : t2.pc = foldPC 127 := by
        change (if (t1.getReg .x15 == t1.getReg .x12) = true then foldPC 127 else foldPC 121) = _
        rw [t15,show t1.getReg .x12 = u.getReg .x12 from rfl,x12,b3',decide_eq_true fin]; rfl
      have q2 := piece_run finOr (by decide) t2 p2 trivial
      let t3 := finOr.res.toState t2
      refine ⟨t3,9+1+1,by have := cost4 rl; omega,(h0.trans q1).trans q2,
        (r1.trans (SymState.regsPreserved (clob := saveRegs) rfl t1 _) (fun _ h => h) (fun _ h => h)).trans
          (SymState.regsPreserved (clob := saveRegs) rfl t2 _) (fun _ h => h) (fun _ h => h),?_⟩
      refine ⟨fun a ha hb' _ => m1 a ?_ ?_,l1,fun h => absurd h (by omega),t14,
        fun h => absurd h (by omega),fun h => absurd h (by omega),fun _ => ?_,?_⟩
      · rintro rfl; apply ha; rw [bv_ofNat_toNat_of_lt (by omega)]
      · rintro rfl; apply hb'; rw [bv_ofNat_toNat_of_lt (by omega)]
      · change t1.getReg .x1 ||| u.getReg .x24 = _
        rw [t1x,x24,s4,k2]
      · rw [show t3.pc = foldPC 128 from rfl,chainIndex,if_neg (by omega)]; rfl
    · have rl : roleOf l c = 1 ∨ roleOf l c = 3 := by
        unfold roleOf; rw [if_neg opn,if_neg fin]; split <;> simp
      have role' : roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 := by rcases rl with h|h <;> simp [h]
      have n2 : roleOf l c ≠ 2 := by rcases rl with h|h <;> omega
      obtain ⟨_,hEnd,_,s2,_,pair1,_,_⟩ := c13 role'
      obtain ⟨_,_,_,k1⟩ := pair1 n2
      have t1x' : t1.getReg .x1 = BitVec.ofNat 64 (accN 2 2 (m + 2^(openLen (row91 l) c) * (nodeHiBit x))) := by
        rw [t1x,show (sent0 (row91 l) c) = 2 from s2,show (openLen (row91 l) c) = 1 from k1]
      have ce : closeEnd l c = (slotAddr (row91 l) c) + 16 := by unfold closeEnd; rw [if_neg n2]
      obtain ⟨z,j,hj,hj6,sz,rz,mz,bz,z14,z15,z1x,pz⟩ := closePath t1 _ p1' role' ce.symm t15 t1x' t14
        (by change u.getReg .x12 = _; exact x12) (by change u.getReg .x26 = _; exact x26)
      have hk : 9 + j ≤ saveCost l c := by
        rcases rl with h|h
        · have := cost1 h; have := hj6 ((c13 role').2.2.2.2.2.2.1 (by omega)).1; omega
        · have := cost3 h; omega
      refine ⟨z,9+j,hk,h0.trans sz,r1.trans rz (fun _ h => h) (fun _ h => h),?_⟩
      have nlt : c+1 < (row91 l).size := by
        rcases rl with h|h
        · have := ((c13 role').2.2.2.2.2.2.1 (by omega)).2.1
          have := (row91 l).shape.1; unfold S54F.Row.size; omega
        · exact ((c13 role').2.2.2.2.2.2.2 h).2.2.1
      refine ⟨fun a ha hb' hp => (mz a (hp role')).trans (m1 a ?_ ?_),?_,fun _ => bz,z14,
        fun _ => z15,fun _ => by rw [z1x,if_neg (by omega)],fun hs => absurd hs (by omega),?_⟩
      · rintro rfl; apply ha; rw [bv_ofNat_toNat_of_lt (by omega)]
      · rintro rfl; apply hb'; rw [bv_ofNat_toNat_of_lt (by omega)]
      · have pi10 := pairIndex_lt (row91 l) (c13 role').1
        have pe : pairA (pairIndex (row91 l) c) < 2^60 := by unfold pairA; omega
        have ee : (slotAddr (row91 l) c) + 16 = pairA (pairIndex (row91 l) c) + 72 := by rw [← ce]; exact hEnd.symm
        rw [lowAt] at l1 ⊢
        rw [mz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          mz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact l1
      · rw [pz,chainIndex,if_pos nlt]

theorem pair_slots (r : S54F.Row) {c i : Nat} (hi : i < r.m+3) :
    (r.left i = c ↔ c < r.plain+6 ∧ pairIndex r c = i ∧ memberIndex r c = 0) ∧
    (¬r.pad i → (r.left i+1 = c ↔ c < r.plain+6 ∧ pairIndex r c = i ∧ memberIndex r c = 1)) ∧
    (c < r.plain+6 → pairIndex r c = i → memberIndex r c = 1 → ¬r.pad i) := by
  have := r.shape.1
  unfold S54F.Row.left S54F.Row.pad pairIndex memberIndex
  split_ifs <;> omega

theorem slot_of_pair (r : S54F.Row) {c : Nat} (hc : c < r.plain+6) :
    slotAddr r c = pairA (pairIndex r c) + 40 + 16 * memberIndex r c ∧ memberIndex r c ≤ 1 ∧
      pairIndex r c < r.m + 3 := by
  have := r.shape.1
  refine ⟨by unfold slotAddr; rw [if_pos hc],?_,?_⟩
  · unfold memberIndex; split <;> omega
  · unfold pairIndex; split <;> omega

theorem closed_step (l : Fin 4) {c i : Nat} (hc : c < (row91 l).size) (hi : i < (row91 l).m+3) :
    Closed (row91 l) i (c+1) ↔ Closed (row91 l) i c ∨
      ((roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3) ∧ pairIndex (row91 l) c = i) := by
  obtain ⟨_,c0,c13,c4,_⟩ := certOK l hc
  obtain ⟨le,re,pad⟩ := pair_slots (c := c) (row91 l) hi
  have shape := (row91 l).shape.1
  unfold Closed
  constructor
  · intro h
    by_cases old : (if (row91 l).pad i then (row91 l).left i < c else (row91 l).left i + 1 < c)
    · exact Or.inl old
    right
    by_cases hp : (row91 l).pad i
    · rw [if_pos hp] at h old
      have eq : (row91 l).left i = c := by omega
      obtain ⟨lt,pi,mi⟩ := le.mp eq
      refine ⟨?_,pi⟩
      have r0 : roleOf l c ≠ 0 := fun h0 => by
        obtain ⟨_,m1,pi1,_,lt1⟩ := (c0 h0).2.2.2.2 lt
        exact (pair_slots (c := c+1) (row91 l) hi).2.2 lt1 (pi1.trans pi) m1 hp
      have r4 : roleOf l c ≠ 4 := fun h4 => by have := (c4 h4).2.1; omega
      have := role_le l c; omega
    · rw [if_neg hp] at h old
      have eq : (row91 l).left i + 1 = c := by omega
      obtain ⟨lt,pi,mi⟩ := (re hp).mp eq
      refine ⟨?_,pi⟩
      have r0 : roleOf l c ≠ 0 := fun h0 => by
        have := ((c0 h0).2.2.2.2 lt).1; omega
      have r4 : roleOf l c ≠ 4 := fun h4 => by have := (c4 h4).2.1; omega
      have := role_le l c; omega
  · rintro (h|⟨role,pi⟩)
    · split_ifs at h ⊢ <;> omega
    · obtain ⟨_,_,_,_,lone,pair,_,_⟩ := c13 role
      by_cases r2 : roleOf l c = 2
      · obtain ⟨_,hp,lc,_⟩ := lone r2
        rw [pi] at hp lc
        rw [if_pos hp]; omega
      · obtain ⟨_,hp,lc,_⟩ := pair r2
        rw [pi] at hp lc
        rw [if_neg hp]; omega

theorem root_prefix (r : S54F.Row) (v : S54F.Table) (w : Nat → Node)
    (lo : r.plain+6 ≤ c) (hc : c < r.size) :
    let j := c - (r.plain+6)
    (r.roots (Function.update v c w)).take (j+1) = (r.roots v).take j ++ [w (r.top c)] := by
  unfold S54F.Row.size at hc
  rcases (show c = r.plain+6 ∨ c = r.plain+7 ∨ c = r.plain+8 by omega) with rfl|rfl|rfl <;>
    simp [S54F.Row.roots,S54F.Row.endAt,Function.update_apply]

theorem openNodes_next (l : Fin 4) {c : Nat} (hc : c < (row91 l).size) (h0 : roleOf l c = 0)
    (v : S54F.Table) (w : Nat → Node) :
    openNodes (row91 l) (Function.update v c w) (c+1) = openNodes (row91 l) v c ++ [w ((row91 l).top c)] := by
  obtain ⟨_,c0,_⟩ := certOK l hc
  obtain ⟨nlt,_,_,_,pr⟩ := c0 h0
  have shape := (row91 l).shape.1
  unfold openNodes
  by_cases lt : c < (row91 l).plain+6
  · obtain ⟨m0,m1,pi,lc,lt1⟩ := pr lt
    rw [if_pos lt1,if_pos m1,if_pos lt,if_neg (by omega),pi]
    simp [S54F.Row.pair,S54F.Row.endAt,lc]
  · rw [if_neg (by omega),if_neg lt]
    have := root_prefix (row91 l) v w (by omega) hc
    rw [show c+1-((row91 l).plain+6) = c-((row91 l).plain+6)+1 by omega]
    exact this

theorem pairs_next (l : Fin 4) {lf m : Nat} (hc : c < (row91 l).size) (hi : i < (row91 l).m+3)
    (old : PairAt (row91 l) tree c v i u)
    (hm : m = hiMaskOf (openNodes (row91 l) v c))
    (save : SaveOut l lf c m (nodeHiBit (w ((row91 l).top c))) (w ((row91 l).top c)) u t) :
    PairAt (row91 l) tree (c+1) (Function.update v c w) i t := by
  obtain ⟨cs,c0,c13,c4,s8,sTop,sLow,sGap,_⟩ := certOK l hc
  obtain ⟨le,re,pad⟩ := pair_slots (c := c) (row91 l) hi
  have shape := (row91 l).shape.1
  have hsz : (row91 l).size = (row91 l).plain + 9 := rfl
  have pA : pairA i + 72 ≤ 0x38d0 := by unfold pairA; omega
  have away (d : Nat) (hd : d ≤ 64) (hs : c < (row91 l).plain+6 → pairIndex (row91 l) c ≠ i) :
      t.getMem (BitVec.ofNat 64 (pairA i + d)) = u.getMem (BitVec.ofNat 64 (pairA i + d)) := by
    have ib : pairA i + d < 2^64 := by unfold pairA; omega
    apply save.mem <;> rw [bv_ofNat_toNat_of_lt ib]
    · unfold slotAddr; split
      next h => have := hs h; have := (slot_of_pair (row91 l) h).2; unfold pairA; omega
      next h => unfold pairA; omega
    · unfold slotAddr; split
      next h => have := hs h; have := (slot_of_pair (row91 l) h).2; unfold pairA; omega
      next h => unfold pairA; omega
    · intro role
      have := (c13 role).1
      have := hs (c13 role).1
      unfold pairA; omega
  have pairEq : (row91 l).left i ≠ c → ((row91 l).pad i ∨ (row91 l).left i + 1 ≠ c) →
      (row91 l).pair (Function.update v c w) i = (row91 l).pair v i := by
    intro n1 n2
    unfold S54F.Row.pair S54F.Row.endAt
    rw [Function.update_of_ne n1]
    split
    · rfl
    next hp => rw [Function.update_of_ne (n2.resolve_left hp)]
  by_cases same : c < (row91 l).plain+6 ∧ pairIndex (row91 l) c = i
  · obtain ⟨sl,mi,pi⟩ := slot_of_pair (row91 l) same.1
    rw [same.2] at sl pi
    have tw : t.getMem (BitVec.ofNat 64 (pairA i + 16)) = u.getMem (BitVec.ofNat 64 (pairA i + 16)) := by
      apply save.mem <;> rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] <;> try omega
      intro _; rw [same.2]; omega
    have keep (d : Nat) (hd : d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64) (hs : pairA i + d ≠ slotAddr (row91 l) c)
        (hs8 : pairA i + d ≠ slotAddr (row91 l) c + 8) :
        t.getMem (BitVec.ofNat 64 (pairA i + d)) = u.getMem (BitVec.ofNat 64 (pairA i + d)) := by
      apply save.mem <;> rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]
      · exact hs
      · exact hs8
      · intro _; rw [same.2]; omega
    by_cases h : memberIndex (row91 l) c = 0
    · have eq := le.mpr ⟨same.1,same.2,h⟩
      have fst : ((row91 l).pair (Function.update v c w) i).1 = w ((row91 l).top c) := by
        simp [S54F.Row.pair,S54F.Row.endAt,eq]
      rw [h] at sl
      refine ⟨tw.trans old.treeWord,fun _ => ?_,?_,?_⟩
      · rw [fst,show pairA i + 40 = slotAddr (row91 l) c by omega]; exact save.low
      · intro second
        have hp : (row91 l).pad i := second.resolve_right (by omega)
        have before := old.snd (Or.inl hp)
        simp only [S54F.Row.pair,if_pos hp,lowAt] at before ⊢
        rw [keep 56 (by omega) (by omega) (by omega),keep 64 (by omega) (by omega) (by omega)]
        exact before
      · intro hcl
        have hp : (row91 l).pad i := by
          unfold Closed at hcl; split at hcl
          · assumption
          · omega
        have role : roleOf l c = 2 := by
          have r0 : roleOf l c ≠ 0 := fun h0 => by
            obtain ⟨_,m1,pi1,_,lt1⟩ := (c0 h0).2.2.2.2 same.1
            exact (pair_slots (c := c+1) (row91 l) hi).2.2 lt1 (pi1.trans same.2) m1 hp
          have r4 : roleOf l c ≠ 4 := fun h4 => by have := (c4 h4).2.1; omega
          have rn : roleOf l c ≠ 1 ∧ roleOf l c ≠ 3 := by
            constructor <;> intro hr <;> have := ((c13 (by omega)).2.2.2.2.2.1 (by omega)).1 <;> omega
          have := role_le l c; omega
        have bz := save.bits (Or.inr (Or.inl role))
        rw [same.2] at bz
        obtain ⟨_,_,_,_,lone,_⟩ := c13 (Or.inr (Or.inl role))
        obtain ⟨_,_,_,k0⟩ := lone role
        have on : openNodes (row91 l) v c = [] := List.eq_nil_of_length_eq_zero ((openNodes_length l v hc).trans k0)
        have snd0 : ((row91 l).pair (Function.update v c w) i).2 = 0 := by simp [S54F.Row.pair,if_pos hp]
        rw [bz,hm,on,k0,fst,snd0]
        have e : hiMaskOf ([] : List Node) + 2^0 * nodeHiBit (w ((row91 l).top c)) =
            nodeHiBit (w ((row91 l).top c)) + 2 * nodeHiBit (0 : Node) := by
          rw [show nodeHiBit (0 : Node) = 0 by decide]; simp [hiMaskOf]
        rw [e]; exact acc_pair _ _
    · have one : memberIndex (row91 l) c = 1 := by omega
      have hp := pad same.1 same.2 one
      have eq := (re hp).mpr ⟨same.1,same.2,one⟩
      rw [one] at sl
      have fst : ((row91 l).pair (Function.update v c w) i).1 = ((row91 l).pair v i).1 := by
        simp [S54F.Row.pair,S54F.Row.endAt,Function.update_of_ne (show (row91 l).left i ≠ c by omega)]
      have snd : ((row91 l).pair (Function.update v c w) i).2 = w ((row91 l).top c) := by
        simp [S54F.Row.pair,S54F.Row.endAt,if_neg hp,eq]
      refine ⟨tw.trans old.treeWord,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
      · rw [fst,lowAt,keep 40 (by omega) (by omega) (by omega),
          show pairA i + 40 + 8 = pairA i + 48 by omega,keep 48 (by omega) (by omega) (by omega)]
        exact old.fst (by omega)
      · rw [snd,show pairA i + 56 = slotAddr (row91 l) c by omega]; exact save.low
      ·
        have role : roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 := by
          have r0 : roleOf l c ≠ 0 := fun h0 => by have := ((c0 h0).2.2.2.2 same.1).1; omega
          have r4 : roleOf l c ≠ 4 := fun h4 => by have := (c4 h4).2.1; omega
          have := role_le l c; omega
        have bz := save.bits role
        rw [same.2] at bz
        obtain ⟨_,_,_,_,_,pair,_,_⟩ := c13 role
        have n2 : roleOf l c ≠ 2 := fun h2 => by
          obtain ⟨_,_,_,_,lone,_⟩ := c13 role; have := (lone h2).1; omega
        obtain ⟨_,_,_,k1⟩ := pair n2
        have on : openNodes (row91 l) v c = [((row91 l).pair v i).1] := by
          unfold openNodes; rw [if_pos same.1,if_pos one,same.2]
        rw [bz,hm,on,k1,fst,snd,show hiMaskOf [((row91 l).pair v i).1] = nodeHiBit ((row91 l).pair v i).1 by simp [hiMaskOf],
          Nat.pow_one]
        exact acc_pair _ _
  · have other : c < (row91 l).plain+6 → pairIndex (row91 l) c ≠ i := fun h e => same ⟨h,e⟩
    have ne : (row91 l).left i ≠ c := fun eq => same ⟨(le.mp eq).1,(le.mp eq).2.1⟩
    have ne2 : ¬(row91 l).pad i → (row91 l).left i+1 ≠ c := by
      intro hp eq
      obtain ⟨a,b,_⟩ := (re hp).mp eq
      exact same ⟨a,b⟩
    have pair := pairEq ne (by by_cases hp : (row91 l).pad i; exact Or.inl hp; exact Or.inr (ne2 hp))
    refine ⟨(away 16 (by decide) other).trans old.treeWord,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [pair,lowAt,show pairA i+40+8=pairA i+48 by omega,away 40 (by decide) other,away 48 (by decide) other]
      exact old.fst (by omega)
    · rw [pair,lowAt,show pairA i+56+8=pairA i+64 by omega,away 56 (by decide) other,away 64 (by decide) other]
      exact old.snd (by by_cases hp : (row91 l).pad i; exact Or.inl hp; have h2 := h.resolve_left hp; have := ne2 hp; exact Or.inr (by omega))
    · rw [pair,show pairA i=pairA i+0 by rfl,away 0 (by decide) other,Nat.add_zero]
      apply old.bits
      rcases (closed_step l hc hi).mp h with h|⟨role,pi⟩
      · exact h
      · exact absurd pi (other (c13 role).1)

theorem advance (V : Env s0 gd p authTop) (l : Fin 4) {lf : Nat} {s : MachineState} {ds : List Nat}
    (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s) (frame : ChainFrame l c s u)
    (pc : u.pc = foldPC 108) (nd : NodeRegs u .x28 .x29 .x30 (w ((row91 l).top c)))
    (u23 : u.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1)))
    (u20 : u.getReg .x20 = BitVec.ofNat 64 (0x1260 + 8*(c+1)))
    (u21 : u.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l) + 32*(c+1))) :
    ∃ z n, n ≤ saveCost l c ∧ Steps verifyImage u n n z ∧
      ChainAt s0 l tree lf ds (c+1) (Function.update v c w) z ∧
      RegsPreserved lfClob s z ∧ MemEqOutside chRng s z := by
  have pre : RegsPreserved (.x20 :: .x21 :: .x23 :: walkRegs) s u := frame.1
  have hm : (hiMaskOf (openNodes (row91 l) v c)) < 2^(openLen (row91 l) c) := by
    have := hiMaskOf_lt_pow (openNodes (row91 l) v c); rwa [openNodes_length l v hc] at this
  have ux1 : u.getReg .x1 = BitVec.ofNat 64 (accN (sent0 (row91 l) c) (openLen (row91 l) c) (hiMaskOf (openNodes (row91 l) v c))) := by
    rw [pre _ (by decide),h.acc hc,accOf,openNodes_length l v hc]
  obtain ⟨z,n,hn,run,rz,sv⟩ := save_run l hc pc nd hm ux1
    ((pre _ (by decide)).trans h.loop.x14) ((pre _ (by decide)).trans (h.loop.x15 hc))
    ((pre _ (by decide)).trans h.x12) ((pre _ (by decide)).trans h.x22) u23
    ((pre _ (by decide)).trans h.x24) ((pre _ (by decide)).trans h.x26)
  have regs : RegsPreserved ((.x20 :: .x21 :: .x23 :: walkRegs) ++ saveRegs) s z :=
    pre.trans rz (by decide) (by decide)
  obtain ⟨cs,c0,c13,c4,s8,sTop,sLow,sGap,_⟩ := certOK l hc
  have shape := (row91 l).shape.1
  have mz : MemEqOutside chRng u z := by
    intro a ha
    have h1 := ha (0x1000,0x1060) (by simp)
    have h3 := ha (0x3600,0x38d0) (by simp)
    simp only at h1 h3
    apply sv.mem
    · omega
    · omega
    · intro role
      have := (slot_of_pair (row91 l) (c13 role).1).2.2
      unfold pairA; omega
  have mem : MemEqOutside chRng s z := fun a ha => (mz a ha).trans (WalkFrame.mem frame.2 a ha)
  have data := Buffers.keep (show Buffers l tree c v s from ⟨V.rodata h.fr,h.treeWord,h.zeros,h.pairs⟩) frame.2
  have m_low (a : Nat) (ha : a < 0x1010 ∨ (0x1040 ≤ a ∧ a < 0x3600)) :
      z.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := by
    have ab : a < 2^64 := by omega
    apply sv.mem <;> rw [bv_ofNat_toNat_of_lt ab]
    · omega
    · omega
    · intro _; unfold pairA; omega
  refine ⟨z,n,hn,run,⟨?_,h.fr.step mem (by simp),h.lr.keep regs (by decide),?_,
    (regs _ (by decide)).trans h.x5,(regs _ (by decide)).trans h.x11,
    (regs _ (by decide)).trans h.x12,(regs _ (by decide)).trans h.x22,
    ⟨sv.x14,sv.x15,(rz _ (by decide)).trans u20,(rz _ (by decide)).trans u21,
      (rz _ (by decide)).trans u23,(regs _ (by decide)).trans h.loop.x31⟩,
    (regs _ (by decide)).trans h.x24,
    (regs _ (by decide)).trans h.x25,(regs _ (by decide)).trans h.x26,
    (regs _ (by decide)).trans h.x27,(m_low 0x1008 (by omega)).trans data.treeWord,
    fun lt i hi => ?_,fun i hi => ?_,fun lt => ?_,fun le => ?_,fun i hi => ?_⟩,regs.mono (by decide),mem⟩
  · exact sv.pc
  · intro i hi
    have bound := (htL_le _ l.isLt).1
    refine (mem _ ?_).trans (h.dig i hi)
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)]
    simp only [chRng, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  ·
    have lt' : c < (row91 l).plain := by omega
    have sl := slot_of_pair (row91 l) (by omega : c < (row91 l).plain+6)
    have ab : 0x1020 + 8*i < 2^64 := by omega
    refine (sv.mem _ ?_ ?_ ?_).trans (data.zeros (by omega) i hi)
    · rw [bv_ofNat_toNat_of_lt ab, sl.1]; unfold pairA; omega
    · rw [bv_ofNat_toNat_of_lt ab, sl.1]; unfold pairA; omega
    · intro _; rw [bv_ofNat_toNat_of_lt ab]; unfold pairA; omega
  · exact pairs_next l hc hi (data.pairs i hi) rfl sv
  ·
    rw [sv.x1 lt,accOf,openNodes_length l _ lt]
    congr 2
    by_cases r0 : roleOf l c = 0
    · rw [if_pos r0,openNodes_next l hc r0,hiMask_snoc,openNodes_length l v hc]
    · rw [if_neg r0]
      have ol : openLen (row91 l) (c+1) = 0 := by
        rcases (show roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 ∨ roleOf l c = 4 by
          have := role_le l c; omega) with h1|h1|h1|h4
        · exact ((c13 (Or.inl h1)).2.2.2.2.2.2.1 (by omega)).2.2.2.1
        · exact ((c13 (Or.inr (Or.inl h1))).2.2.2.2.2.2.1 (by omega)).2.2.2.1
        · exact ((c13 (Or.inr (Or.inr h1))).2.2.2.2.2.2.2 h1).2.2.2.2.1
        · exact absurd lt (by have := (c4 h4).1; omega)
      have on := List.eq_nil_of_length_eq_zero ((openNodes_length l (Function.update v c w) lt).trans ol)
      rw [on]; rfl
  ·
    have r4 : roleOf l c = 4 := by
      by_contra r4
      have : c+1 < (row91 l).size := by
        rcases (show roleOf l c = 0 ∨ roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 by
          have := role_le l c; omega) with h0|h1|h1|h1
        · exact (c0 h0).1
        · have := ((c13 (Or.inl h1)).2.2.2.2.2.2.1 (by omega)).2.1; unfold S54F.Row.size; omega
        · have := ((c13 (Or.inr (Or.inl h1))).2.2.2.2.2.2.1 (by omega)).2.1; unfold S54F.Row.size; omega
        · exact ((c13 (Or.inr (Or.inr h1))).2.2.2.2.2.2.2 h1).2.2.1
      omega
    obtain ⟨last,lo,k2,s4⟩ := c4 r4
    rw [sv.fin le]
    have j2 : c - ((row91 l).plain+6) = 2 := by unfold S54F.Row.size at last; omega
    have on : openNodes (row91 l) v c = ((row91 l).roots v).take 2 := by unfold openNodes; rw [if_neg (by omega),j2]
    have full : ((row91 l).roots (Function.update v c w)) = ((row91 l).roots v).take 2 ++ [w ((row91 l).top c)] := by
      have pf : ((row91 l).roots (Function.update v c w)).take (c - ((row91 l).plain+6) + 1) =
          ((row91 l).roots v).take (c - ((row91 l).plain+6)) ++ [w ((row91 l).top c)] := root_prefix (row91 l) v w lo hc
      rw [j2] at pf
      rw [← pf]; simp [S54F.Row.roots]
    have len2 : (((row91 l).roots v).take 2).length = 2 := by simp [S54F.Row.roots]
    rw [full,hiMask_snoc,len2,show (hiMaskOf (openNodes (row91 l) v c)) = hiMaskOf (((row91 l).roots v).take 2) by rw [← on],k2]
    have b8 := hiMaskOf_lt_pow (((row91 l).roots v).take 2)
    rw [len2] at b8
    have hb2 := nodeHiBit_lt2 (w ((row91 l).top c))
    exact acc_roots _ (by omega) _
  ·
    by_cases lo : (row91 l).plain+6 ≤ c
    · have j3 : c - ((row91 l).plain+6) < 3 := by unfold S54F.Row.size at hc; omega
      have pref : ((row91 l).roots (Function.update v c w)).take (c - ((row91 l).plain+6) + 1) =
          ((row91 l).roots v).take (c - ((row91 l).plain+6)) ++ [w ((row91 l).top c)] := root_prefix (row91 l) v w lo hc
      have read (ys : List Node) (k : Nat) (lt : i < k) : (ys.take k).getD i 0 = ys.getD i 0 := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_take,lt]
      rw [← read _ (c+1-((row91 l).plain+6)) hi,show c+1-((row91 l).plain+6) = c-((row91 l).plain+6)+1 by omega,pref]
      by_cases earlier : i < c - ((row91 l).plain+6)
      · rw [List.getD_append _ _ _ _ (by simp [S54F.Row.roots]; omega),read _ _ earlier]
        have keep (d : Nat) (hd : d = 0x1010+16*i ∨ d = 0x1010+16*i+8) :
            z.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
          have small : (BitVec.ofNat 64 d).toNat = d := bv_ofNat_toNat_of_lt (by omega)
          rw [sv.mem _ (by rw [small]; unfold slotAddr; rw [if_neg (by omega)]; omega)
            (by rw [small]; unfold slotAddr; rw [if_neg (by omega)]; omega)
            (fun role => by have := (c13 role).1; omega)]
          apply frame.2
          rw [Clean,small]
          refine ⟨by omega,fun st => ?_⟩
          simp only [sourceAt,if_neg (show ¬c < (row91 l).plain by omega),pairA]
          omega
        rw [lowAt,keep _ (Or.inl rfl),keep _ (Or.inr rfl)]
        exact h.words i earlier
      · have ie : i = c - ((row91 l).plain+6) := by omega
        rw [List.getD_append_right _ _ _ _ (by simp [S54F.Row.roots]; omega),
          show i - (((row91 l).roots v).take (c-((row91 l).plain+6))).length = 0 by simp [S54F.Row.roots]; omega]
        have := sv.low
        unfold slotAddr at this; rw [if_neg (by omega),← ie] at this
        exact this
    · exact absurd hi (by omega)

theorem chain_spec : ChainSpec := by
  intro s0 gd p authTop V l s tree lf ds v c hlo ok hc h
  refine ((chain_walk V l hlo ok hc h).then_steps_var
    (M := saveCost l c) (Q := _) ?_).conseq
    (by unfold walkBudget; omega) (fun _ _ _ a _ => a)
  rintro u w k ⟨pu,nd,fr,u23,u20,u21,ck⟩ _
  obtain ⟨z,n,hn,tail,at',regs,mem⟩ := advance (w := w) V l hc h fr pu nd u23 u20 u21
  exact ⟨n,n,z,hn,tail,at',regs,mem,
    costMono (costAdd ck (costSteps _ _)) (by unfold walkBudget; omega) (by omega)⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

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
