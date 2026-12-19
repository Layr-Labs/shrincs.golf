-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version, for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
-- Modified 2026-12-19 (Yukon, verify L): `Prepared` for the layer loop (tree words of the ten pair blocks in a loop, 52 steps); `covCyc` 12,116 / 11,039; the layers take 26,649 / 24,486 / 26,649 / 24,592 cycles; `ht_verify` 102,397.
-- Modified 2026-12-19 (Yukon, verify V2): layer 3 costs 7 more (99,923).
-- Modified 2026-12-18 (Yukon, P4 = W2a on PR 1016: tighter proved verify cycle bounds (FTS level/whole, HT tail, chain cover), proof only, programs unchanged; Yukon W2a port, from Yukon link W2a, after ty-perbole PR 1006, Sikloon-btc PR 1002, PiHiker PR 993 and matejbester PR 974).
-- Modified 2026-12-16. Share verifier preparation and initialize the chain and pair cursors.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share verifier chain setup across both schedules and relink both loops.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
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

def setupLen (_l : Fin 4) := 52
def firstChain (_l : Fin 4) := foldPC 52

structure Prepared (l : Fin 4) (tree lf : Nat) (s : MachineState) : Prop where
  pc : s.pc = firstChain l
  x1 : s.getReg .x1 = 0#64
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x14 : s.getReg .x14 = 0#64
  x15 : s.getReg .x15 = 0x3600#64
  x22 : s.getReg .x22 = 1#64
  x24 : s.getReg .x24 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
  x25 : s.getReg .x25 = 1#64 <<< 33
  x27 : s.getReg .x27 = 135#64
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairTree : ∀ i < (row91 l).m + 3, s.getMem (BitVec.ofNat 64 (pairA i + 16)) = BitVec.ofNat 64 tree
  pad : ∀ i, (row91 l).pad i → s.getMem (BitVec.ofNat 64 (pairA i + 56)) = 0#64 ∧
    s.getMem (BitVec.ofNat 64 (pairA i + 64)) = 0#64

shrincs_block prepA := symRun {} (slice 27 17) (foldPC 27) 17
shrincs_block treeStep := symRun {} (slice 44 3) (foldPC 44) 3
shrincs_block prepB := symRun {} (slice 47 5) (foldPC 47) 5

abbrev prepRegs : List Reg := [.x1,.x5,.x6,.x10,.x11,.x12,.x14,.x15,.x22,.x24,.x25,.x27]

/-- The tree word of pair blocks `0 .. j-1`, written from the top. -/
private theorem tree_loop (j : Nat) (hj : 1 ≤ j) (hj' : j ≤ 10) (s : MachineState) (pc : s.pc = foldPC 44)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 (0x3600 + 72*j)) (x15 : s.getReg .x15 = 0x3600#64) :
    ∃ t, Steps verifyImage s (3*j) (3*j) t ∧ t.pc = foldPC 47 ∧ RegsPreserved [.x6] s t ∧
      (∀ i < j, t.getMem (BitVec.ofNat 64 (pairA i + 16)) = s.getReg .x18) ∧
      (∀ a : Word, (∀ i < j, a ≠ BitVec.ofNat 64 (pairA i + 16)) → t.getMem a = s.getMem a) := by
  induction j generalizing s with
  | zero => omega
  | succ j ih =>
    have a0 : s.getReg .x6 + 18446744073709551560#64 = BitVec.ofNat 64 (pairA j + 16) := by
      have e1 : BitVec.ofNat 64 (0x3600 + 72*(j+1)) = BitVec.ofNat 64 (pairA j + 16) + 56#64 := by
        rw [show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, bv_ofNat_add]; unfold pairA; congr 1
      rw [x6, e1, BitVec.add_assoc, show (56#64 : Word) + 18446744073709551560#64 = 0#64 from rfl, BitVec.add_zero]
    have st := run_piece treeStep (by decide) s pc (by
      simp only [Result.obligs, treeStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a0]
      exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
    let u := treeStep.res.toState s
    have ru : RegsPreserved [.x6] s u := SymState.regsPreserved rfl _ _
    have d6 : s.getReg .x6 + 18446744073709551544#64 = BitVec.ofNat 64 (0x3600 + 72*j) := by
      have e1 : BitVec.ofNat 64 (0x3600 + 72*(j+1)) = BitVec.ofNat 64 (0x3600 + 72*j) + 72#64 := by
        rw [show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, bv_ofNat_add]; congr 1
      rw [x6, e1, BitVec.add_assoc, show (72#64 : Word) + 18446744073709551544#64 = 0#64 from rfl, BitVec.add_zero]
    have u6 : u.getReg .x6 = BitVec.ofNat 64 (0x3600 + 72*j) := by
      simp only [u, Result.toState_getReg, treeStep.res, RegFile.get, RegFile.set, E.eval, BinOp.eval, d6]
    have um (a : Word) : u.getMem a = if a = BitVec.ofNat 64 (pairA j + 16) then s.getReg .x18 else s.getMem a := by
      simp only [u, Result.toState_getMem, treeStep.res, memEval, Addr.eval, E.eval, a0]
    have pu : u.pc = if j = 0 then foldPC 47 else foldPC 44 := by
      simp only [u, Result.toState_pc, treeStep.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, d6, x15]
      by_cases h : j = 0
      · subst h; simp; rfl
      · rw [if_neg h]
        have : BitVec.ofNat 64 (0x3600 + 72*j) ≠ 13824#64 := by
          rw [show (13824#64 : Word) = BitVec.ofNat 64 0x3600 from rfl]
          exact ofNat_ne (by omega) (by omega) (by omega)
        simp [this]; rfl
    by_cases h : j = 0
    · subst h
      rw [if_pos rfl] at pu
      refine ⟨u, st, pu, ru, fun i hi => ?_, fun a ha => ?_⟩
      · rw [show i = 0 by omega, um, if_pos rfl]
      · rw [um, if_neg (ha 0 (by omega))]
    · rw [if_neg h] at pu
      obtain ⟨t, sv, pt, rt, mt, ot⟩ := ih (by omega) (by omega) u pu u6 ((ru .x15 (by decide)).trans x15)
      have r18 : u.getReg .x18 = s.getReg .x18 := ru .x18 (by decide)
      refine ⟨t, by rw [show 3*(j+1) = 3 + 3*j by ring]; exact st.trans sv, pt, ru.trans rt (by decide) (by decide), fun i hi => ?_, fun a ha => ?_⟩
      · by_cases e : i = j
        · subst e
          rw [ot _ (fun k hk => ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)), um, if_pos rfl]
        · rw [mt i (by omega), r18]
      · rw [ot a (fun k hk => ha k (by omega)), um, if_neg (ha j (by omega))]

private theorem prepare_shared (l : Fin 4) {s0 s : MachineState} {tree lf : Nat} (hr : LR s0 l tree lf s)
    (hp : s.pc = foldPC 27) :
    ∃ t, Steps verifyImage s 52 52 t ∧ Prepared l tree lf t ∧
      RegsPreserved prepRegs s t ∧ MemEqOutside chRng s t := by
  have sa := run_piece prepA (by decide) s hp (by
    simp only [Result.obligs, prepA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] <;> decide)
  let u := prepA.res.toState s
  have ru : RegsPreserved prepRegs s u := SymState.regsPreserved rfl _ _
  have u15 : u.getReg .x15 = 0x3600#64 := rfl
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (0x3600 + 72*10) := rfl
  obtain ⟨v, sv, pv, rv, mv, ov⟩ := tree_loop 10 (by decide) le_rfl u rfl u6 u15
  have sb := run_piece prepB (by decide) v pv (by
    simp only [Result.obligs, prepB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, (rv .x15 (by decide)).trans u15] <;> decide)
  let t := prepB.res.toState v
  have rt : RegsPreserved [.x1,.x14,.x22] v t := SymState.regsPreserved rfl _ _
  have u18 : u.getReg .x18 = BitVec.ofNat 64 tree := (ru .x18 (by decide)).trans hr.x18
  have v15 : v.getReg .x15 = 0x3600#64 := (rv .x15 (by decide)).trans u15
  -- t's memory: two pad stores over v
  have tm (a : Word) : t.getMem a = if a = 0x37f0#64 then 0#64 else if a = 0x37e8#64 then 0#64 else v.getMem a := by
    simp only [t, Result.toState_getMem, prepB.res, memEval, Addr.eval, E.eval, v15]
    rfl
  -- u's memory: tree word and four zero words over s
  have umem (a : Word) (ha : a ≠ 0x1008#64) (hb : ∀ i < 4, a ≠ BitVec.ofNat 64 (0x1020 + 8*i)) : u.getMem a = s.getMem a := by
    simp only [u, Result.toState_getMem, prepA.res, memEval, Addr.eval, E.eval]
    have h0 := hb 0 (by decide); have h1 := hb 1 (by decide); have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
    simp only [BitVec.ofNat] at h0 h1 h2 h3
    simp_all
  have pairNe (i : Nat) (hi : i < 10) (a : Nat) (ha : a < 0x3600) : BitVec.ofNat 64 (pairA i + 16) ≠ BitVec.ofNat 64 a :=
    ofNat_ne (by unfold pairA; omega) (by omega) (by unfold pairA; omega)
  have shape : (row91 l).m + 3 ≤ 10 := by fin_cases l <;> decide
  have keep (r : Reg) (h1 : r ∉ [.x6]) (h2 : r ∉ [.x1,.x14,.x22]) : t.getReg r = u.getReg r :=
    (rt r h2).trans (rv r h1)
  refine ⟨t, ((sa.trans sv).trans sb : Steps verifyImage s (17 + 3*10 + 5) (17 + 3*10 + 5) t), ⟨rfl, rfl,
    (keep .x5 (by decide) (by decide)).trans rfl, (keep .x11 (by decide) (by decide)).trans rfl,
    (keep .x12 (by decide) (by decide)).trans rfl, rfl, (keep .x15 (by decide) (by decide)).trans rfl, rfl, ?_,
    (keep .x25 (by decide) (by decide)).trans rfl, (keep .x27 (by decide) (by decide)).trans rfl, ?_, ?_, ?_, ?_⟩,
    (ru.trans rv (c := prepRegs) (by decide) (by decide)).trans rt (by decide) (by decide), ?_⟩
  · rw [keep .x24 (by decide) (by decide)]
    simp only [u, Result.toState_getReg, prepA.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr.x8, hr.x19]
    rfl
  · rw [tm, if_neg (by decide), if_neg (by decide), ov _ (fun i hi => (pairNe i hi 0x1008 (by decide)).symm)]
    simp only [u, Result.toState_getMem, prepA.res, memEval, Addr.eval, E.eval]
    rw [← hr.x18]; rfl
  · intro i hi
    rw [tm, if_neg (by interval_cases i <;> decide), if_neg (by interval_cases i <;> decide),
      ov _ (fun k hk => (pairNe k hk _ (by omega)).symm)]
    simp only [u, Result.toState_getMem, prepA.res, memEval, Addr.eval, E.eval]
    interval_cases i <;> rfl
  · intro i hi
    have hi' : i < 10 := by omega
    rw [tm, if_neg (by unfold pairA; interval_cases i <;> decide), if_neg (by unfold pairA; interval_cases i <;> decide),
      mv i hi', u18]
  · intro i hi
    have pad : i = 6 := by
      fin_cases l <;> simp only [S54F.Row.pad] at hi
      · change i < 6 ∧ 12 ≤ 2*i+1 at hi; omega
      · change i < 7 ∧ 13 ≤ 2*i+1 at hi; omega
      · change i < 6 ∧ 12 ≤ 2*i+1 at hi; omega
      · change i < 7 ∧ 13 ≤ 2*i+1 at hi; omega
    subst pad
    exact ⟨by rw [tm, if_neg (by decide), if_pos (by decide)], by rw [tm, if_pos (by decide)]⟩
  · intro a ha
    have h1 := ha (0x1000,0x1060) (by simp)
    have h2 := ha (0x3600,0x38d0) (by simp)
    rw [tm, if_neg (by rintro rfl; revert h2; decide), if_neg (by rintro rfl; revert h2; decide),
      ov a (fun i hi => by rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at h2; unfold pairA at h2; omega)]
    refine umem a ?_ ?_
    · rintro rfl; revert h1; decide
    · intro i hi; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega

theorem prepare_run (l : Fin 4) {s0 s : MachineState} {tree lf : Nat} (hr : LR s0 l tree lf s)
    (hp : s.pc = coveredPC) :
    ∃ t, Steps verifyImage s (setupLen l) (setupLen l) t ∧ Prepared l tree lf t ∧
      RegsPreserved prepRegs s t ∧ MemEqOutside chRng s t :=
  prepare_shared l hr hp

/-- The remaining fold body starts with the first chain and ends after the leaf hash. -/
def covCyc (l : Nat) : Nat := if l % 2 = 0 then 12116 else 11039
def leafCyc (l : Nat) : Nat := covCyc l + 144

def CoveredSpec : Prop :=
  ∀ {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}, Env s0 gd p authTop →
  ∀ (l : Fin 4) {s : MachineState} {tree lf : Nat} {ds : List Nat},
    lf < 1024 → WotsOK l ds → FoldOK l ds → Fr s0 s → LR s0 l tree lf s → WDigs s ds (htL l) →
    Prepared l tree lf s → s.getReg .x20 = ADDR_WOTS_DIGS →
    s.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) → s.getReg .x23 = BitVec.ofNat 64 (tabBase l) →
    s.getReg .x26 = BitVec.ofNat 64 (row91 l).plain → s.getReg .x31 = BitVec.ofNat 64 (htW l*4) →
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
  obtain ⟨u,st,pc,ru,mu,x20,x21,x23,x26,x31⟩ := coverage_run V ⟨l,hl⟩ hF hR hpc hds hD
  unfold leafO
  by_cases ok : FoldOK l ds
  · rw [if_pos ok] at pc ⊢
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
      ((rv .x26 (by decide)).trans x26) ((rv .x31 (by decide)).trans x31)
    have hcov : covCyc ↑layer = covCyc l := rfl
    rw [hcov] at run
    have rs : RegsPreserved lfClob s v := ru.trans rv (by decide) (by decide)
    have cs : coverSteps layer ≤ 92 := by unfold coverSteps initSteps; split <;> decide
    have hleaf : coverSteps layer + setupLen layer + covCyc l ≤ leafCyc l := by unfold leafCyc setupLen; omega
    refine (simPre (st.trans sv) run (Q := _) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t o c ⟨rt,mt,ct,nd,rfl,post⟩
    exact ⟨rs.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ((mv.trans mt) a ha).trans (mu a),
      costMono (costAdd (costSteps _ _) ct) (by omega) (by simp [layer]), post⟩
  · have cs : coverSteps ⟨l,hl⟩ ≤ 92 := by unfold coverSteps initSteps; split <;> decide
    have hfail : coverSteps ⟨l,hl⟩ ≤ leafCyc l := by unfold leafCyc covCyc; split <;> omega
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

def lySteps (l : Nat) : Nat := if l % 2 = 0 then 24220 else 23143
def lyCycs (l : Nat) : Nat := if l = 3 then 24592 else if l = 1 then 24486 else 26649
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
  have h_cy : 48 + (798 + 37 * htL l + 27 * htV l) + leafCyc l + tailK l = lyCycs l := by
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
    SimRun verifyImage s0 (layersM gd.pos p (keyResidue s0) authTop 3 0 msg) 102397 (fun t r c =>
      Ret s0 t allClob (rng s0) ∧ Cost c 102397 (blks 3 0) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some pk => t.getReg .x10 = 1#64 ∧ PackedAt t pk) := by
  have hsp := V.spn_spec
  have hss : sumStps 3 0 = 94726 ∧ sumCycs 3 0 = 102376 := by decide
  obtain ⟨u, s1, u1, u2, u3, u4, uP, u5, u6, u7⟩ := entry V hpc hL hR
  have h := simPre s1 ((layers_spec V X PK 3 0 msg u rfl u7 u1 u2 u3 u4 uP).conseq le_rfl fun _ _ _ a _ => a) (Q := fun t o c => RegsPreserved allClob u t ∧ MemEqOutside (lyRng s0) u t ∧ Cost c 102392 (blks 3 0) ∧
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
