-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.HtVerHead
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf
import ShrincsGolfCandidate.Match.Machine.HtVerTail

/-! # `ht_verify`: one layer, four layers, the whole routine -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b0 := symRun { noAlias := true } (sl 0 16) (pcv 0) 60
shrincs_block b238 := symRun { noAlias := true } (sl 238 2) (pcv 238) 60
shrincs_block b240 := symRun { noAlias := true } (sl 240 1) (pcv 240) 60
shrincs_block b241 := symRun { noAlias := true } (sl 241 3) (pcv 241) 60

abbrev lfClob : List Reg := callerClob ++ [.x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
abbrev chRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0)]

/-! ### Initialize the hash buffer and the pair blocks -/

def setupLen (l : Fin 4) := if l.val % 2 = 0 then 65 else 66
def firstChain (_l : Fin 4) := foldPC 59

structure Prepared (l : Fin 4) (tree lf : Nat) (s : MachineState) : Prop where
  pc : s.pc = firstChain l
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x14 : s.getReg .x14 = 0#64
  x15 : s.getReg .x15 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
  x22 : s.getReg .x22 = 0x3600#64
  x24 : s.getReg .x24 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
  x25 : s.getReg .x25 = 1#64 <<< 33
  x26 : s.getReg .x26 = 0x1000#64
  x27 : s.getReg .x27 = 135#64
  x31 : s.getReg .x31 = BitVec.ofNat 64 (htW l - 1)
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairTree : ∀ i < (row91 l).m + 3, s.getMem (BitVec.ofNat 64 (pairA i + 16)) = BitVec.ofNat 64 tree
  pad : ∀ i, (row91 l).pad i → s.getMem (BitVec.ofNat 64 (pairA i + 56)) = 0#64 ∧
    s.getMem (BitVec.ofNat 64 (pairA i + 64)) = 0#64

private def prepSlice (i n : Nat) := (foldWords.drop i).take n

private def prepHeadCode : List (BitVec 32) :=
  [0x00003b37#32, 0x600b0b13#32, 0x00c41c13#32, 0x01099313#32, 0x006c6c33#32,
   0x04000593#32, 0x01b59c93#32, 0x00001d37#32, 0x040d0613#32, 0x08700d93#32,
   0x00000293#32, 0x012d3423#32, 0x020d3023#32, 0x020d3423#32, 0x020d3823#32,
   0x020d3c23#32, 0x1e0b3423#32, 0x1e0b3823#32, 0x010b0313#32, 0x00a00393#32]
private def prepLoopCode : List (BitVec 32) :=
  [0x01233023#32, 0x04830313#32, 0xfff38393#32, 0xfe039ae3#32]
private def initHeadCode : List (BitVec 32) := [0x03500f93#32, 0x00147313#32, 0x00030463#32]
private def initOddCode : List (BitVec 32) := [0x02a00f93#32]
private def initTailCode : List (BitVec 32) := [0x00000713#32, 0x000c0793#32]

shrincs_block prepHead := symRun {} prepHeadCode (foldPC 29) 20
shrincs_block prepLoop := symRun {} prepLoopCode (foldPC 49) 4
shrincs_block initHead := symRun {} initHeadCode (foldPC 53) 3
shrincs_block initOdd := symRun {} initOddCode (foldPC 56) 1
shrincs_block initTail := symRun {} initTailCode (foldPC 57) 2

private theorem eq_prepHead : prepSlice 29 20 = prepHeadCode := rfl
private theorem eq_prepLoop : prepSlice 49 4 = prepLoopCode := rfl
private theorem eq_initHead : prepSlice 53 3 = initHeadCode := rfl
private theorem eq_initOdd : prepSlice 56 1 = initOddCode := rfl
private theorem eq_initTail : prepSlice 57 2 = initTailCode := rfl

private theorem run_prep {i n : Nat} {code : List (BitVec 32)} {r : Result}
    (sym : symRun {} code (foldPC i) n = some r)
    (eq : prepSlice i n = code) (bound : i+n ≤ 176)
    (s : MachineState) (pc : s.pc = foldPC i) (ob : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) := by
  have hc := CodeAt.sub codeAt_fold i n (by rw [foldWords_length]; exact bound)
  rw [show (foldWords.drop i).take n = code from eq] at hc
  exact symRun_sound sym hc s pc ob

abbrev prepRegs : List Reg := [.x5,.x6,.x7,.x11,.x12,.x14,.x15,.x22,.x24,.x25,.x26,.x27,.x31]

private theorem prepHead_frame (s : MachineState) :
    MemEqOutside chRng s (prepHead.res.toState s) := by
  intro a ha
  have narrow (x : Word) (hx : (0x1000 ≤ x.toNat ∧ x.toNat < 0x1060) ∨ (0x3600 ≤ x.toNat ∧ x.toNat < 0x38d0)) : a ≠ x := by
    rintro rfl
    have := ha (0x1000,0x1060) (by simp)
    have := ha (0x3600,0x38d0) (by simp)
    omega
  apply memEval_eq_of_ne
  simp only [prepHead.res, List.forall_mem_cons, Addr.eval, E.eval, List.forall_mem_nil, and_true]
  repeat' first | constructor | exact narrow _ (by decide)
  all_goals simp

private theorem prep_loop_step (i : Nat) (hi : i < 10) (tree : Nat) (s : MachineState)
    (pc : s.pc = foldPC 49)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (pairA i + 16))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (10 - i))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 tree) :
    ∃ t, Steps verifyImage s 4 4 t ∧
      t.pc = (if i + 1 = 10 then foldPC 53 else foldPC 49) ∧
      RegsPreserved [.x6, .x7] s t ∧
      (∀ a, a ≠ BitVec.ofNat 64 (pairA i + 16) → t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 (pairA i + 16)) = BitVec.ofNat 64 tree ∧
      t.getReg .x6 = BitVec.ofNat 64 (pairA (i + 1) + 16) ∧
      t.getReg .x7 = BitVec.ofNat 64 (10 - (i + 1)) := by
  have hval : accessValid (BitVec.ofNat 64 (pairA i + 16)) 8 = true := by
    interval_cases i <;> decide
  have st := run_prep prepLoop eq_prepLoop (by decide) s pc (by
    simp only [Result.obligs, prepLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6, BitVec.add_zero, and_true]
    exact hval)
  let t := prepLoop.res.toState s
  have sub7 : s.getReg .x7 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (10 - (i + 1)) := by
    rw [h7]; interval_cases i <;> rfl
  refine ⟨t, st, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_⟩
  · simp only [t, Result.toState_pc, prepLoop.res, E.eval, CmpOp.eval, BinOp.eval, sub7]
    interval_cases i <;> rfl
  · intro a ha
    simp only [t, Result.toState, SymState.toState_getMem, prepLoop.res, memEval, Addr.eval, E.eval,
      h6, BitVec.add_zero, if_neg ha]
  · simp only [t, Result.toState, SymState.toState_getMem, prepLoop.res, memEval, Addr.eval, E.eval,
      h6, h18, BitVec.add_zero, if_true]
  · simp only [t, Result.toState_getReg, prepLoop.res, RegFile.get, E.eval, BinOp.eval, h6]
    interval_cases i <;> rfl
  · simp only [t, Result.toState_getReg, prepLoop.res, RegFile.get, E.eval, BinOp.eval, sub7]

private theorem prep_loop_run (tree : Nat) (s : MachineState) (pc : s.pc = foldPC 49)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (pairA 0 + 16))
    (h7 : s.getReg .x7 = 10#64)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 tree) :
    ∀ k ≤ 10, ∃ t, Steps verifyImage s (4 * k) (4 * k) t ∧
      t.pc = (if k = 10 then foldPC 53 else foldPC 49) ∧
      RegsPreserved [.x6, .x7] s t ∧
      MemEqOutside chRng s t ∧
      (∀ a, (∀ j < k, a ≠ BitVec.ofNat 64 (pairA j + 16)) → t.getMem a = s.getMem a) ∧
      (∀ j < k, t.getMem (BitVec.ofNat 64 (pairA j + 16)) = BitVec.ofNat 64 tree) ∧
      t.getReg .x6 = BitVec.ofNat 64 (pairA k + 16) ∧
      t.getReg .x7 = BitVec.ofNat 64 (10 - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s, Steps.refl _, pc, RegsPreserved.refl _ _, fun _ _ => rfl, fun _ _ => rfl,
      fun _ hj => absurd hj (Nat.not_lt_zero _), h6, h7⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, su, pu, ru, fu, ku, wu, u6, u7⟩ := ih (by omega)
    rw [if_neg (by omega)] at pu
    obtain ⟨t, st, pt, rt, kt, wt, t6, t7⟩ := prep_loop_step k (by omega) tree u pu u6 u7
      ((ru .x18 (by decide)).trans h18)
    have fst : MemEqOutside chRng u t := by
      intro a ha
      apply kt
      rintro rfl
      have hch := ha (0x3600, 0x38d0) (by simp)
      have hk' : k < 10 := by omega
      have hbd : 0x3600 ≤ (BitVec.ofNat 64 (pairA k + 16)).toNat ∧
          (BitVec.ofNat 64 (pairA k + 16)).toNat < 0x38d0 := by
        interval_cases k <;> decide
      omega
    refine ⟨t, by simpa [Nat.mul_succ] using su.trans st, pt,
      ru.trans rt (by decide) (by decide), fu.trans fst, ?_, ?_, t6, t7⟩
    · intro a ha
      exact (kt a (ha k (by omega))).trans (ku a fun j hj => ha j (by omega))
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · have hne : BitVec.ofNat 64 (pairA j + 16) ≠ BitVec.ofNat 64 (pairA k + 16) := by
          intro eq
          have := congrArg BitVec.toNat eq
          rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega),
              bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this
          unfold pairA at this; omega
        exact (kt _ hne).trans (wu j hlt)
      · exact wt

theorem prepare_run (l : Fin 4) {s0 s : MachineState} {tree lf : Nat} (hr : LR s0 l tree lf s)
    (hp : s.pc = coveredPC l) :
    ∃ t, Steps verifyImage s (setupLen l) (setupLen l) t ∧ Prepared l tree lf t ∧
      RegsPreserved prepRegs s t ∧ MemEqOutside chRng s t := by
  have st1 := run_prep prepHead eq_prepHead (by decide) s hp (by
    simp only [Result.obligs, prepHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  let s1 := prepHead.res.toState s
  have r1 : RegsPreserved prepRegs s s1 := SymState.regsPreserved rfl s _
  have f1 : MemEqOutside chRng s s1 := prepHead_frame s
  have s1_18 : s1.getReg .x18 = BitVec.ofNat 64 tree := (r1 .x18 (by decide)).trans hr.x18
  obtain ⟨s2, st2, p2, r2, f2, k2, w2, _, _⟩ := prep_loop_run tree s1 rfl rfl rfl s1_18 10 le_rfl
  rw [if_pos rfl] at p2
  have st3 := run_prep initHead eq_initHead (by decide) s2 p2 trivial
  let s3 := initHead.res.toState s2
  have r3 : RegsPreserved [.x6, .x31] s2 s3 := SymState.regsPreserved rfl s2 _
  have r12 : RegsPreserved prepRegs s s2 := r1.trans r2 (by decide) (by decide)
  have r13 : RegsPreserved prepRegs s s3 := r12.trans r3 (by decide) (by decide)
  have s2_8 : s2.getReg .x8 = BitVec.ofNat 64 l.val := (r12 .x8 (by decide)).trans hr.x8
  have s3_pc : s3.pc = if l.val % 2 = 0 then foldPC 57 else foldPC 56 := by
    simp only [s3, Result.toState_pc, initHead.res, E.eval, CmpOp.eval, BinOp.eval, s2_8]
    fin_cases l <;> rfl
  have hmid : ∃ s4, Steps verifyImage s3 (if l.val % 2 = 0 then 0 else 1) (if l.val % 2 = 0 then 0 else 1) s4 ∧
      s4.pc = foldPC 57 ∧ RegsPreserved [.x31] s3 s4 ∧ (∀ a, s4.getMem a = s3.getMem a) ∧
      s4.getReg .x31 = BitVec.ofNat 64 (htW l - 1) := by
    by_cases he : l.val % 2 = 0
    · rw [if_pos he] at s3_pc ⊢
      refine ⟨s3, Steps.refl _, s3_pc, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      change 53#64 = _; fin_cases l <;> first | rfl | exact absurd he (by decide)
    · rw [if_neg he] at s3_pc ⊢
      refine ⟨initOdd.res.toState s3, run_prep initOdd eq_initOdd (by decide) s3 s3_pc trivial, rfl,
        SymState.regsPreserved rfl s3 _, fun _ => rfl, ?_⟩
      change 42#64 = _; fin_cases l <;> first | rfl | exact absurd (by decide) he
  obtain ⟨s4, st4, p4, r4, m4, s4_31⟩ := hmid
  have st5 := run_prep initTail eq_initTail (by decide) s4 p4 trivial
  let t := initTail.res.toState s4
  have r5 : RegsPreserved [.x14, .x15] s4 t := SymState.regsPreserved rfl s4 _
  have r14 : RegsPreserved prepRegs s s4 := r13.trans r4 (by decide) (by decide)
  have r15 : RegsPreserved prepRegs s t := r14.trans r5 (by decide) (by decide)
  have r2t : RegsPreserved [.x6, .x14, .x15, .x31] s2 t :=
    (r3.trans r4 (c := [.x6, .x31]) (by decide) (by decide)).trans r5 (by decide) (by decide)
  have r1t : RegsPreserved [.x6, .x7, .x14, .x15, .x31] s1 t := r2.trans r2t (by decide) (by decide)
  have mt2 : ∀ a, t.getMem a = s2.getMem a := fun a => m4 a
  have s1_24 : s1.getReg .x24 = (BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := by
    change (s.getReg .x8 <<< 12) ||| (s.getReg .x19 <<< 16) = _
    rw [hr.x8, hr.x19]
  have s4_24 : s4.getReg .x24 = (BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) :=
    ((r3.trans r4 (c := [.x6, .x31]) (by decide) (by decide)) .x24 (by decide)).trans ((r2 .x24 (by decide)).trans s1_24)
  have st_all : Steps verifyImage s (20 + 4 * 10 + 3 + (if l.val % 2 = 0 then 0 else 1) + 2)
      (20 + 4 * 10 + 3 + (if l.val % 2 = 0 then 0 else 1) + 2) t :=
    (((st1.trans st2).trans st3).trans st4).trans st5
  have hlen : 20 + 4 * 10 + 3 + (if l.val % 2 = 0 then 0 else 1) + 2 = setupLen l := by
    unfold setupLen; split_ifs <;> rfl
  rw [hlen] at st_all
  have keep_ne (a : Word) (hne : ∀ j < 10, a ≠ BitVec.ofNat 64 (pairA j + 16)) :
      t.getMem a = s1.getMem a := (mt2 a).trans (k2 a hne)
  refine ⟨t, st_all, ⟨rfl,
    (r1t .x5 (by decide)).trans rfl, (r1t .x11 (by decide)).trans rfl,
    (r1t .x12 (by decide)).trans rfl, rfl, ?_,
    (r1t .x22 (by decide)).trans rfl, (r1t .x24 (by decide)).trans s1_24,
    (r1t .x25 (by decide)).trans rfl, (r1t .x26 (by decide)).trans rfl,
    (r1t .x27 (by decide)).trans rfl, (r5 .x31 (by decide)).trans s4_31,
    ?_, ?_, ?_, ?_⟩, r15, fun a ha => (mt2 a).trans ((f1.trans f2) a ha)⟩
  · exact s4_24
  · rw [keep_ne _ (fun j hj => by interval_cases j <;> decide)]
    change s.getReg .x18 = _; exact hr.x18
  · intro i hi
    rw [keep_ne _ (fun j hj => by interval_cases i <;> interval_cases j <;> decide)]
    interval_cases i <;> rfl
  · intro i hi
    have hm : (row91 l).m + 3 ≤ 10 := by fin_cases l <;> decide
    exact (mt2 _).trans (w2 i (by omega))
  · intro i hi
    have pad : l.val % 2 ≠ 0 ∧ i = 6 := by
      fin_cases l <;> simp only [S54F.Row.pad] at hi
      · change i < 6 ∧ 12 ≤ 2*i+1 at hi; omega
      · change i < 7 ∧ 13 ≤ 2*i+1 at hi; exact ⟨by decide, by omega⟩
      · change i < 6 ∧ 12 ≤ 2*i+1 at hi; omega
      · change i < 7 ∧ 13 ≤ 2*i+1 at hi; exact ⟨by decide, by omega⟩
    rw [pad.2]
    refine ⟨?_, ?_⟩
    · rw [keep_ne _ (fun j hj => by interval_cases j <;> decide)]; rfl
    · rw [keep_ne _ (fun j hj => by interval_cases j <;> decide)]; rfl

/-- The remaining fold body starts with the first chain and ends after the leaf hash. -/
def covCyc (l : Nat) : Nat := if l % 2 = 0 then 11610 else 10575
def leafCyc (l : Nat) : Nat := covCyc l + 162

def CoveredSpec : Prop :=
  ∀ {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}, Env s0 gd p authTop →
  ∀ (l : Fin 4) {s : MachineState} {tree lf : Nat} {ds : List Nat},
    lf < 1024 → WotsOK l ds → FoldOK l ds → Fr s0 s → LR s0 l tree lf s → WDigs s ds (htL l) →
    Prepared l tree lf s → s.getReg .x20 = ADDR_WOTS_DIGS →
    s.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) → s.getReg .x23 = BitVec.ofNat 64 (tabBase l) →
    SimRun verifyImage s (some <$> foldLeafM l tree lf (p.non l) ds (fun c => p.chainLike (1 + htChainOff l + c)))
      (covCyc l.val) (fun t o c => RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c (covCyc l.val) (htV l + 1) ∧
        ∃ nd, o = some nd ∧ t.pc = pcv 154 ∧ InLeaf l nd ∧ NodeRegs t .x10 .x11 .x12 nd)

theorem leaf_spec (V : Env s0 gd p authTop) (X : CoveredSpec) {s : MachineState} {l tree lf : Nat} {ds : List Nat}
    (hl : l < 4) (hlf : lf < 1024) (hds : WotsOK l ds) (hF : Fr s0 s)
    (hR : LR s0 l tree lf s) (hD : WDigs s ds (htL l)) (hpc : s.pc = pcv 96) :
    SimRun verifyImage s (leafO l tree lf (p.non l) ds fun c => p.chainLike (1 + htChainOff l + c)) (leafCyc l) (fun t o c =>
      RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c (leafCyc l) (htV l + 1) ∧
      match o with
      | none => t.pc = pcv 240
      | some nd => t.pc = pcv 154 ∧ InLeaf l nd ∧ NodeRegs t .x10 .x11 .x12 nd) := by
  obtain ⟨u,st,pc,ru,mu,x20,x21,x23⟩ := coverage_run V ⟨l,hl⟩ hF hR hpc hds hD
  simp only at st pc
  unfold leafO
  by_cases ok : FoldOK l ds
  · rw [decide_eq_true ok] at st
    rw [if_pos ok] at pc ⊢
    have fu : Fr s0 u := fun a ha => (mu a).trans (hF a ha)
    let layer : Fin 4 := ⟨l,hl⟩
    have lu := hR.keep ru (by decide)
    obtain ⟨v,sv,pv,rv,mv⟩ := prepare_run layer lu pc
    have fv := fu.step mv (by simp)
    have dv : WDigs v ds (htL l) := by
      intro i hi
      have bound := (htL_le l hl).1
      refine (mv _ ?_).trans ((mu _).trans (hD i hi))
      rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
      simp only [chRng, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      omega
    have run := X V layer hlf hds ok fv (lu.keep rv (by decide)) dv pv
      ((rv .x20 (by decide)).trans x20) ((rv .x21 (by decide)).trans x21) ((rv .x23 (by decide)).trans x23)
    have hcov : covCyc ↑layer = covCyc l := rfl
    rw [hcov] at run
    have len : covSteps layer true + setupLen layer = 162 := by
      unfold covSteps setupLen; split <;> rfl
    have rs : RegsPreserved lfClob s v := ru.trans rv (by decide) (by decide)
    have hleaf : covSteps layer true + setupLen layer + covCyc l ≤ leafCyc l := by unfold leafCyc; omega
    refine (simPre (st.trans sv) run (Q := _) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t o c ⟨rt,mt,ct,nd,rfl,post⟩
    exact ⟨rs.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ((mv.trans mt) a ha).trans (mu a),
      costMono (costAdd (costSteps _ _) ct) (by omega) (by simp [layer]), post⟩
  · have hfail : covSteps ⟨l, hl⟩ false ≤ leafCyc l := by
      interval_cases l <;> simp [covSteps, leafCyc, covCyc]
    rw [decide_eq_false ok] at st
    rw [if_neg ok] at pc ⊢
    exact (simPure _ st ⟨ru.mono (by decide), fun a _ => mu a,
      costMono (costSteps _ _) (by omega) (by omega), pc⟩).conseq (by omega) (fun _ _ _ h _ => h)

/-! ### One layer -/

theorem verifyLayerM_eq (q : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (msg : Node × Node) :
    verifyLayerM q sg pkSum authTop l msg = (hQuery (wireHWots l (htTree l q.nat) (q.leafAt l) (ctrAt sg l) msg.1 msg.2) >>= fun a => match headO sg l a with
      | none => pure none
      | some (ds, auth0) => leafO l (htTree l q.nat) (q.leafAt l) (sg.non l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun o => match o with
          | none => pure none
          | some la => tailM q sg pkSum authTop auth0 l la) := by
  unfold verifyLayerM
  refine bind_congr fun a => ?_
  unfold headO leafO
  rcases decodeHWots l a with _ | ⟨ds, c⟩
  · rfl
  simp only
  by_cases h : FoldOK l ds
  · rw [if_neg (not_not.2 h)]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_pos h, bind_map_left]; rfl
  · rw [if_pos h]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_neg h, pure_bind]

/-- Memory that a layer changes: neither the saved return address nor anything that the next layer reads. -/
abbrev lyRng (s0 : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), (spn s0 - 48, spn s0), (spn s0 + 104, spn s0 + 160)]

/-- The same before the climb: the slot address stays. -/
abbrev hlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), (spn s0 - 48, spn s0)]

def lySteps (l : Nat) : Nat := if l % 2 = 0 then 23732 else 22697
def lyCycs (l : Nat) : Nat := if l % 2 = 0 then 26456 else 24243
def sumStps : Nat → Nat → Nat
  | 0, l => lySteps l
  | n + 1, l => lySteps l + sumStps n (l + 1)
def sumCycs : Nat → Nat → Nat
  | 0, l => lyCycs l
  | n + 1, l => lyCycs l + sumCycs n (l + 1)

theorem layer_spec (V : Env s0 gd p authTop) (X : CoveredSpec) (PK : PackedSpec) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 16)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (hm : MsgAt s0 s msg) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (verifyLayerM gd.pos p (keyResidue s0) authTop l msg) (lySteps l) (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧ Cost c (lyCycs l) (htV l + 11 + (if l = 3 then 2 else 0)) ∧
      match o with
      | none => t.pc = pcv 240
      | some r => Done gd.pos s0 t l r) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (leafAt_lt gd.pos l hl) (by have := (htL_le l hl).2.2.2.2.2.1; omega)
  have sub : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ lyRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (lyRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have sub' : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ hlRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (hlRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have big : ∀ {t : MachineState}, MemEqOutside (lyRng s0) s t → Fr s0 t := fun h => hF.step h (by
    simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)
  rw [verifyLayerM_eq]
  have h_st : 49 + 10861 + (leafCyc l + 1050) = lySteps l := by
    interval_cases l <;> rfl
  have h_cy : 48 + (798 + 37 * htL l + 27 * htV l) + leafCyc l + 1100 = lyCycs l := by
    interval_cases l <;> rfl
  have h1 := SimRun.then_steps_var (M := 10861) (head_hash V hl hF hpc hx2 hx8 hm.1 hm.2)
    (Q := fun t a c => LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ RegsPreserved allClob s t ∧ MemEqOutside (hlRng s0) s t ∧ Cost c (48 + (798 + 37 * htL l + 27 * htV l)) 1 ∧
      match headO p l a with
      | none => t.pc = pcv 240
      | some (ds, nd) => t.pc = pcv 96 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd) (by
    rintro u a c ⟨u1, u2, u3, u4, u5, u6, u7⟩ _
    obtain ⟨t, n, cyc, hn, hcyc, st, tr, tm, hT⟩ := head_ans V hl (hF.step u6 (by simp)) u1 u2 u3 u4
    exact ⟨n, cyc, t, hn, st, u3.keep tr (by decide), (u5.mono (by decide)).trans tr hid (by decide), (sub' _ (by simp) u6).trans (sub' _ (by simp) tm),
      costMono (costAdd u7 (costSteps _ _)) (by omega) (by decide), hT⟩)
  refine (SimRun.bind_flat h1 (m₂ := leafCyc l + 1050) (fun t a c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3h, t4, t5⟩ := ht
  have t3 : MemEqOutside (lyRng s0) s t := sub _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) t3h
  cases hO : headO p l a with
  | none =>
    rw [hO] at t5
    exact (simPure _ (Steps.refl t) ⟨t2, t3, costMono (costAdd t4 (costSteps 0 0)) (by omega) (by omega), t5⟩).conseq (by omega) (fun _ _ _ h _ => h)
  | some x =>
    obtain ⟨ds, nd⟩ := x
    rw [hO] at t5
    obtain ⟨q1, q2, q3, q4⟩ := t5
    refine SimRun.bind_flat (leaf_spec V X hl hlf q2 (big t3) t1 q3 q1) (fun u o c' hu _ => ?_)
    obtain ⟨u3, u4, u5, u1⟩ := hu
    have mu := t3.trans (sub _ (by simp) u4)
    rcases o with _ | la
    · exact (simPure _ (Steps.refl u) ⟨t2.trans u3 hid (by decide), mu, costMono (costAdd t4 (costAdd u5 (costSteps 0 0))) (by omega) (by omega), u1⟩).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨u1, hin, u2⟩ := u1
    have n0 : A0 u nd := by
      have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → u.getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        u4 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl <;> simp only <;> omega)
      exact ⟨(mq _ (by omega) (by omega)).trans q4.1, (mq _ (by omega) (by omega)).trans q4.2.1, (mq 0x1370 (by omega) (by omega)).trans q4.2.2.1,
        (mq 0x1378 (by omega) (by omega)).trans q4.2.2.2.1, q4.2.2.2.2⟩
    have hPu : PtrAt s0 u (laySlot gd.pos l) := ((t3h.trans (sub' _ (by simp) u4)) _ (by
      intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)).trans hP
    refine (tail_spec PK V (big mu) hl (t1.keep u3 (by decide)) u1 hin.inMerkle u2 n0 hPu).conseq le_rfl ?_
    rintro v o k ⟨r, rfl, v1, v2, v3, v4⟩ _
    exact ⟨(t2.trans u3 hid (by decide)).trans v2 hid hid, mu.trans (sub _ (by simp) v3), costMono (costAdd t4 (costAdd u5 v4)) (by omega) (by omega), v1⟩

/-! ### All layers -/

/-- Compressions of layers `l` to `l + n`. -/
def blks : Nat → Nat → Nat
  | 0, l => htV l + 11 + (if l = 3 then 2 else 0)
  | n + 1, l => htV l + 11 + (if l = 3 then 2 else 0) + blks n (l + 1)

theorem layers_spec (V : Env s0 gd p authTop) (X : CoveredSpec) (PK : PackedSpec) : ∀ (n l : Nat) (msg : Node × Node) (s : MachineState), l + n = 3 → Fr s0 s → s.pc = pcv 16 →
    s.getReg .x2 = BitVec.ofNat 64 (spn s0) → s.getReg .x8 = BitVec.ofNat 64 l → MsgAt s0 s msg → PtrAt s0 s (laySlot gd.pos l) →
    SimRun verifyImage s (layersM gd.pos p (keyResidue s0) authTop n l msg) (sumStps n l) (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧
      Cost c (sumCycs n l) (blks n l) ∧ match o with
      | none => t.pc = pcv 240
      | some pk => t.pc = pcv 238 ∧ PackedAt t pk) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  intro n
  induction n with
  | zero =>
    intro l msg s hn hF hpc hx2 hx8 hm hP
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V X PK (by omega) hF hpc hx2 hx8 hm hP) (m₂ := 0) (fun t o c ht _ => ?_)).conseq (by simp [sumStps]) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by simp [sumCycs]) le_rfl, t4⟩
    · rcases t4 with ⟨h, _⟩ | ⟨_, q1, q2⟩
      · omega
      · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by simp [sumCycs]) le_rfl, q1, q2⟩
  | succ n ih =>
    intro l msg s hn hF hpc hx2 hx8 hm hP
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V X PK (by omega) hF hpc hx2 hx8 hm hP) (m₂ := sumStps n (l + 1)) (fun t o c ht _ => ?_)).conseq (by simp [sumStps]) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact (simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by simp [sumCycs]) (by unfold blks; omega), t4⟩).conseq (by simp [sumStps]) (fun _ _ _ h _ => h)
    · rcases t4 with ⟨_, q1, q2, q3, q5⟩ | ⟨h, _⟩
      swap
      · omega
      have hFt : Fr s0 t := hF.step t2 (by
        simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        omega)
      refine (ih (l + 1) m t (by omega) hFt q1 ((t1 .x2 (by decide)).trans hx2) q2 q3 q5).conseq le_rfl ?_
      rintro u o c' ⟨u1, u2, u3, u4⟩ _
      exact ⟨t1.trans u1 hid hid, t2.trans u2, costMono (costAdd t3 u3) (by simp [sumCycs]) le_rfl, u4⟩

/-! ### Entry and exit -/

theorem entry (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    ∃ t, Steps verifyImage s0 16 16 t ∧ t.pc = pcv 16 ∧ t.getReg .x2 = BitVec.ofNat 64 (spn s0) ∧ t.getReg .x8 = BitVec.ofNat 64 0 ∧ MsgAt s0 t msg ∧ PtrAt s0 t (laySlot gd.pos 0) ∧
      t.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 ∧ RegsPreserved [.x2, .x5, .x6, .x8] s0 t ∧ Fr s0 t := by
  have hsp := V.spn_spec
  have e2 : s0.getReg .x2 = BitVec.ofNat 64 (spn s0 + 160) := by rw [← hsp.2.2.2]; simp
  have hk : ∀ k ≤ 160, s0.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - 160 + k) = BitVec.ofNat 64 (spn s0 + k) := fun k hk => by
    rw [e2, bv_ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have o0 : s0.getReg .x2 + 18446744073709551456#64 = BitVec.ofNat 64 (spn s0 + 0) := hk 0 (by decide)
  have o104 : s0.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (spn s0 + 104) := hk 104 (by decide)
  have o112 : s0.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (spn s0 + 112) := hk 112 (by decide)
  have o120 : s0.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (spn s0 + 120) := hk 120 (by decide)
  have o128 : s0.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (spn s0 + 128) := hk 128 (by decide)
  have o136 : s0.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (spn s0 + 136) := hk 136 (by decide)
  have o144 : s0.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (spn s0 + 144) := hk 144 (by decide)
  have o152 : s0.getReg .x2 + 18446744073709551608#64 = BitVec.ofNat 64 (spn s0 + 152) := hk 152 (by decide)
  have gU : s0.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := V.dig.uLog
  have hU : gd.pos.uLog < 32 := by
    have h1 := shallow_le 1 _ (by decide) gd.pos.lf1.isLt
    have h3 := shallow_le 3 _ (by decide) gd.pos.lf3.isLt
    unfold HTPos.uLog HTPos.sh; omega
  have ne : ∀ k < 160, BitVec.ofNat 64 (spn s0 + k) ≠ 4376#64 := fun k hk => ofNat_ne (b := 4376) (by omega) (by decide) (by omega)
  have s1 := stp b0 (by decide) s0 hpc (by
    simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    simp [sp_valid V, ne, show accessValid 4376#64 8 = true by decide, Ne.symm (ne _ _)]
    exact ⟨(ne 0 (by decide)).symm, sp_valid V 0 (by decide) (by decide)⟩)
  have wU : BitVec.ofNat 64 gd.pos.uLog <<< 5 + 12448#64 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) := by
    rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega)]; exact (bv_ofNat_add _ 12448).trans (congrArg _ (by simp only [laySlot, mnodeA]; omega))
  have g : ∀ k < 160, (b0.res.toState s0).getMem (BitVec.ofNat 64 (spn s0 + k)) = if k = 152 then BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) else if k = 144 then s0.getReg .x15 else if k = 136 then s0.getReg .x14 else if k = 128 then s0.getReg .x13 else if k = 120 then s0.getReg .x12 else if k = 112 then s0.getReg .x11 else if k = 104 then s0.getReg .x10 else if k = 0 then s0.getReg .x1 else
      s0.getMem (BitVec.ofNat 64 (spn s0 + k)) := fun k hk => by
    rw [← wU, ← gU]
    simp only [Result.toState, SymState.toState_getMem, b0.res, memEval, Addr.eval, E.eval, BinOp.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    simp only [sp_eq V k _ hk, Nat.reduceLT]
    rfl
  refine ⟨_, s1, rfl, o0, rfl, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, g 152 (by decide), ?_, SymState.regsPreserved rfl s0 _, fun a ha => ?_⟩
  · exact (g 104 (by decide)).trans hL.1
  · exact (g 112 (by decide)).trans hL.2.1
  · exact (g 120 (by decide)).trans hL.2.2
  · exact (g 128 (by decide)).trans hR.1
  · exact (g 136 (by decide)).trans hR.2.1
  · exact (g 144 (by decide)).trans hR.2.2
  · exact g 0 (by decide)
  · have h := ha (stk s0 208) (by simp)
    simp only [stk, hsp.2.2.2] at h
    apply memEval_eq_of_ne
    simp only [b0.res, List.forall_mem_cons, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega)

/-- `hv_ret`. -/
theorem leave (V : Env s0 gd p authTop) {s : MachineState} (hpc : s.pc = pcv 241) (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0))
    (hra : s.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsp := V.spn_spec
  have s1 := stp b241 (by decide) s hpc (by
    simp only [Result.obligs, b241.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2, and_true]
    exact (sp_off (s0 := s0) 0).symm ▸ sp_valid V 0 (by decide) (by decide))
  refine ⟨_, s1, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState, SymState.toState_pc, b241.res, E.eval, BinOp.eval, hx2, hra]; rfl
  · simp only [Result.toState, SymState.toState_getReg, b241.res, RegFile.get, E.eval, BinOp.eval, hx2]
    refine (sp_off 160).trans ?_
    rw [← hsp.2.2.2]; simp

theorem run_spec (X : CoveredSpec) (PK : PackedSpec) (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s0 (layersM gd.pos p (keyResidue s0) authTop 3 0 msg) 101419 (fun t r c =>
      Ret s0 t allClob (rng s0) ∧ Cost c 101419 (blks 3 0) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some pk => t.getReg .x10 = 1#64 ∧ PackedAt t pk) := by
  have hsp := V.spn_spec
  have hss : sumStps 3 0 = 92858 ∧ sumCycs 3 0 = 101398 := by decide
  obtain ⟨u, s1, u1, u2, u3, u4, uP, u5, u6, u7⟩ := entry V hpc hL hR
  have h := simPre s1 ((layers_spec V X PK 3 0 msg u rfl u7 u1 u2 u3 u4 uP).conseq le_rfl fun _ _ _ a _ => a) (Q := fun t o c => RegsPreserved allClob u t ∧ MemEqOutside (lyRng s0) u t ∧ Cost c 101414 (blks 3 0) ∧
      match o with
      | none => t.pc = pcv 240
      | some pk => t.pc = pcv 238 ∧ PackedAt t pk) (fun t o c ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, costMono (costAdd (costSteps _ _) h3) (by omega) (by decide), h4⟩)
  refine (SimRun.then_steps_var (M := 5) h (Q := _) (fun t o c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4⟩ := ht
  -- the return, after `a0` is set
  have fin : ∀ (v : MachineState) (n : Nat) (x : Word), n ≤ 2 → Steps verifyImage t n n v → v.pc = pcv 241 → v.getReg .x10 = x → RegsPreserved [.x10] t v →
      (∀ a, v.getMem a = t.getMem a) → ∃ w, Steps verifyImage t (n + 3) (n + 3) w ∧ Ret s0 w allClob (rng s0) ∧ w.getReg .x10 = x ∧ ∀ a, w.getMem a = t.getMem a := by
    intro v n x _ sv vp v10 vr vm
    have hra : v.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 := by
      rw [vm, t2 _ (by
        intro r hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega), u5]
    obtain ⟨w, sw, w1, w2, w3, w4⟩ := leave V vp (((vr .x2 (by decide)).trans (t1 .x2 (by decide))).trans u2) hra
    refine ⟨w, sv.trans sw, ⟨w1, fun r hr => ?_, ?_⟩, (w3 .x10 (by decide)).trans v10, fun a => (w4 a).trans (vm a)⟩
    · by_cases h2 : r = .x2
      · rw [h2, w2]
      · have e1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
        have e8 : r ≠ .x8 := fun h => hr (h ▸ by decide)
        have e5 : r ≠ .x5 := fun h => hr (h ▸ by decide)
        have e6 : r ≠ .x6 := fun h => hr (h ▸ by decide)
        have e10 : r ≠ .x10 := fun h => hr (h ▸ by decide)
        rw [w3 r (by simp [h2, e1]), vr r (by simp [e10]), t1 r hr, u6 r (by simp [h2, e5, e6, e8])]
    · refine Fr.step u7 (rs := lyRng s0) (fun a ha => ((w4 a).trans (vm a)).trans (t2 a ha)) ?_
      simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
      omega
  rcases o with _ | pk
  · obtain ⟨w, sw, w1, w2, _⟩ := fin _ _ 0#64 (by decide) (stp b240 (by decide) t t4 (by simp [Result.obligs, b240.res, Oblig.all])) rfl rfl (SymState.regsPreserved rfl t _)
      (SymState.memEq_of_nil rfl t _)
    exact ⟨_, _, w, by decide, sw, w1, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), w2⟩
  · obtain ⟨hp4, hraw⟩ := t4
    obtain ⟨w, sw, w1, w2, w3⟩ := fin _ _ 1#64 (by decide) (stp b238 (by decide) t hp4 (by simp [Result.obligs, b238.res, Oblig.all])) rfl rfl (SymState.regsPreserved rfl t _)
      (SymState.memEq_of_nil rfl t _)
    exact ⟨_, _, w, by decide, sw, w1, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), w2, (w3 _).trans hraw.1, (w3 _).trans hraw.2⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
