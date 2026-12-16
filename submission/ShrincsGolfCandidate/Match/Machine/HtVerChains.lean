import ShrincsGolfCandidate.Match.Machine.HtVerBase
import ShrincsGolfCandidate.Match.Machine.VfFold

/-!
# `ht_verify`: the chains of one layer

Every chain is a call of `run_fold`: an ordinary chain below `foldA l`, an absorbing one from there on (`chI`). `runF` joins `RunFoldLowV` and `RunFoldHighV`. The buffer keeps the ends so far; the
place of end 19 is zero until chain 19 has ended, as `EndsIn` needs it for layers 1 and 3.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

/-! ### Chain ends in the buffer -/

/-- Chain ends so far. The place of end 19 is zero until it is written. -/
structure EndsAt (s : MachineState) (es : List Node) : Prop where
  mem : ∀ i < es.length, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)
  z : es.length ≤ 19 → s.getMem (BitVec.ofNat 64 0x1740) = 0#64 ∧ s.getMem (BitVec.ofNat 64 0x1748) = 0#64

theorem foldA_eq : ∀ l < 4, foldA l + 3 = htL l ∧ (foldA l = 18 ∧ foldM l = 9 ∨ foldA l = 19 ∧ foldM l = 10) := by decide

theorem EndsAt.input {s : MachineState} {l : Nat} {es : List Node} (h : EndsAt s es) (hl : l < 4) (he : es.length = foldA l) (h24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)) : EndsIn s l es where
  mem i hi := by
    by_cases hi' : i < es.length
    · exact h.mem i hi'
    · obtain ⟨-, h1 | h1⟩ := foldA_eq l hl
      · omega
      · obtain rfl : i = 19 := by omega
        rw [List.getD_eq_default _ _ (by omega)]
        exact h.z (by omega)
  hi := h24

/-! ### One chain -/

shrincs_block b109a := symRun { noAlias := true } (sl 116 2) (pcv 116) 60
shrincs_block b109b := symRun { noAlias := true } (sl 118 10) (pcv 118) 60
shrincs_block b127  := symRun { noAlias := true } (sl 128 8) (pcv 128) 60

abbrev chClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x25, .x28, .x29, .x30, .x31]
abbrev chRng : List (Nat × Nat) := [(0x1000, 0x1030), (0x1040, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0)]

/-- Loop state before chain `c`. -/
structure ChI (s0 : MachineState) (l tree lf : Nat) (ds : List Nat) (c : Nat) (es : List Node) (s : MachineState) : Prop where
  fr : Fr s0 s
  lr : LR l tree lf s
  digs : WDigs s ds (htL l)
  ends : EndsAt s es
  x6 : c > 0 → s.getReg .x6 = BitVec.ofNat 64 (0x1000 + 16 * (c - 1))
  x20 : s.getReg .x20 = BitVec.ofNat 64 (htL l)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  x22 : s.getReg .x22 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c))
  x24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)
  x25 : s.getReg .x25 = BitVec.ofNat 64 c
  pair : foldA l < c → PairBlk s l tree (es.take (foldA l))

/-- Chain `c` after the ends `es`. -/
def chI (l tree lf : Nat) (es : List Node) (c st n : Nat) (x : Node) : OracleComp HashSpec Node :=
  if c < foldA l then htChainM l tree lf c st n x else foldChainM l tree lf c (es.take (foldA l)) st n x

/-- Own cycles of `run_fold` besides 28 for each step. -/
def fC (l c : Nat) : Nat := if c < foldA l then 31 else foldCV l c

/-- The four routines of `ht_verify` that FoldSpec states. -/
structure FoldV : Prop where
  low : RunFoldLowV verifyImage VF_PC_run_fold
  high : RunFoldHighV verifyImage VF_PC_run_fold
  buf : FoldBufI verifyImage VF_PC_fold_buf
  ok : FoldOkV verifyImage VF_PC_fold_ok

/-- **`run_fold`** at any chain. -/
theorem runF (X : FoldV) {s : MachineState} {l tree lf c st n : Nat} {x : Node} {es : List Node} (hpc : s.pc = VF_PC_run_fold) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64) (hl : l < 4) (hc : c < htL l) (hes : es.length = c) (hn : st + n = htW l - 1)
    (A : ChainArgs s l tree lf c st n x) (hE : EndsAt s es) (h24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)) (hP : foldA l < c → PairBlk s l tree (es.take (foldA l))) :
    SimRun verifyImage s (chI l tree lf es c st n x) (fC l c + 26 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ (foldA l ≤ c → PairBlk t l tree (es.take (foldA l))) ∧ Ret s t leafClob [(0x1000, 0x1030), (0x1040, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (fC l c + 28 * n) n := by
  have hW : htW l ≤ 54 := (by decide : ∀ l < 4, htW l ≤ 54) l hl
  unfold chI fC
  by_cases h : c < foldA l
  · rw [if_pos h, if_pos h]
    refine (X.low s l tree lf c st n x hpc hgp hz48 hz56 hl h (by omega) A).conseq (by omega) ?_
    rintro t y k ⟨h1, ⟨h2, h3, h4⟩, h5⟩ _
    exact ⟨h1, fun h' => absurd h' (by omega), ⟨h2, h3, fun a ha => h4 a fun r hr => ha r (by simp only [vfHashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp)⟩, costMono h5 (by omega) le_rfl⟩
  · rw [if_neg h, if_neg h]
    refine (X.high s l tree lf c st n x (es.take (foldA l)) hpc hgp hl (by omega) hc (by omega) (by rw [List.length_take]; omega) A ?_).conseq le_rfl ?_
    · split_ifs with e
      · rw [List.take_of_length_le (by omega)]; exact hE.input hl (by omega) h24
      · exact hP (by omega)
    · rintro t y k ⟨h1, h2, h3, h4⟩ _
      exact ⟨h1, fun _ => h2, h3, h4⟩

theorem htL_le : ∀ l < 4, htL l ≤ 22 ∧ 1 ≤ htL l ∧ htW l ≤ 54 ∧ 1 ≤ htW l ∧ 1 + htChainOff l + htL l ≤ 133 ∧ htN l ≤ 992 ∧ htV l ≤ 445 := by decide

theorem chain_one (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf c : Nat} {ds : List Nat} {es : List Node} (hl : l < 4) (hlf : lf < 1024) (hc : c < htL l)
    (hes : es.length = c) (hd : ds.getD c 0 < htW l) (hI : ChI s0 l tree lf ds c es s) (hpc : s.pc = pcv 116) :
    SimRun verifyImage s (chI l tree lf es c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) (24 + fC l c + 28 * ds.getD c 0)
      (fun t e k => t.pc = (if c + 1 < htL l then pcv 116 else pcv 136) ∧ ChI s0 l tree lf ds (c + 1) (es ++ [e]) t ∧ RegsPreserved chClob s t ∧
        MemEqOutside chRng s t ∧ Cost k (24 + fC l c + 28 * ds.getD c 0) (ds.getD c 0)) := by
  obtain ⟨hL, _, hW, _, hO, _, _⟩ := htL_le l hl
  -- arguments via vf_ld3 + b109b
  have e8 : BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) + 8#64 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c) + 8) := bv_ofNat_add _ _
  have e16 : BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) + 16#64 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c) + 16) := bv_ofNat_add _ _
  have e32 : BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) + 32#64 = BitVec.ofNat 64 (slotA (1 + htChainOff l + (c + 1))) :=
    (bv_ofNat_add _ _).trans (congrArg _ (by unfold slotA; omega))
  have v0 := ofNat_valid (a := slotA (1 + htChainOff l + c)) (by unfold slotA; omega) (by unfold slotA; omega)
  have v8 := ofNat_valid (a := slotA (1 + htChainOff l + c) + 8) (by unfold slotA; omega) (by unfold slotA; omega)
  have v16 := ofNat_valid (a := slotA (1 + htChainOff l + c) + 16) (by unfold slotA; omega) (by unfold slotA; omega)
  obtain ⟨g0, g8, g16⟩ := V.node hI.fr (slotA (1 + htChainOff l + c)) _ (V.sig.chains (1 + htChainOff l + c) (by omega)) (by unfold Saf slotA; omega)
    (by unfold Saf slotA; omega) (by unfold Saf slotA; omega)
  have ed : (0x1000#64 + BitVec.ofNat 64 c <<< 3) + 608#64 = BitVec.ofNat 64 (0x1260 + 8 * c) := by
    rw [bv_shl_ofNat_eq c 3 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, show (608#64 : Word) = BitVec.ofNat 64 608 from rfl, bv_ofNat_add]; congr 1; omega
  have vd := ofNat_valid (a := 0x1260 + 8 * c) (by omega) (by omega)
  have gd' : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 (ds.getD c 0) := by
    rw [← bv_ofNat_add]; exact hI.digs c hc
  have s3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have s1a := stp b109a (by decide) s hpc (by simp [Result.obligs, b109a.res, Oblig.all])
  have r1a : RegsPreserved [.x5, .x29] s (b109a.res.toState s) := SymState.regsPreserved rfl s _
  have m1a : ∀ a, (b109a.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1a : (b109a.res.toState s).pc = VF_PC_vf_ld3 := rfl
  have ra1a : (b109a.res.toState s).getReg .x29 = pcv 118 := rfl
  have x5_1a : (b109a.res.toState s).getReg .x5 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) := by
    simp only [Result.toState, SymState.toState_getReg, b109a.res, RegFile.get, E.eval, BinOp.eval, hI.x23, BitVec.add_zero]
  obtain ⟨u0, s1b, p1b, u0_10, u0_11, u0_12, r1b, m1b⟩ :=
    FtsVerP.vf_ld3_spec (b109a.res.toState s) p1a (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) x5_1a v0 (e8.symm ▸ v8) (e16.symm ▸ v16)
  have p1b' : u0.pc = pcv 118 := p1b.trans (by rw [ra1a]; decide)
  have r1ab : RegsPreserved [.x5, .x10, .x11, .x12, .x29] s u0 := r1a.trans r1b (by decide) (by decide)
  have m1ab : ∀ a, u0.getMem a = s.getMem a := fun a => (m1b a).trans (m1a a)
  have u0_3 : u0.getReg .x3 = 0x1000#64 := (r1ab .x3 (by decide)).trans hI.lr.x3
  have u0_18 : u0.getReg .x18 = BitVec.ofNat 64 tree := (r1ab .x18 (by decide)).trans hI.lr.x18
  have u0_21 : u0.getReg .x21 = BitVec.ofNat 64 (htW l - 1) := (r1ab .x21 (by decide)).trans hI.x21
  have u0_22 : u0.getReg .x22 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (r1ab .x22 (by decide)).trans hI.x22
  have u0_23 : u0.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) := (r1ab .x23 (by decide)).trans hI.x23
  have u0_24 : u0.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es) := (r1ab .x24 (by decide)).trans hI.x24
  have u0_25 : u0.getReg .x25 = BitVec.ofNat 64 c := (r1ab .x25 (by decide)).trans hI.x25
  have s1c := stp b109b (by decide) u0 p1b' (by
    simp [Result.obligs, b109b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u0_3, u0_25, s3, ed, vd])
  have r1c : RegsPreserved [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17, .x23] u0 (b109b.res.toState u0) := SymState.regsPreserved rfl u0 _
  have m1c : ∀ a, (b109b.res.toState u0).getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  have s1 := (s1a.trans s1b).trans s1c
  have r1 : RegsPreserved chClob s (b109b.res.toState u0) := (r1ab.mono (by decide)).trans (r1c.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have m1 : ∀ a, (b109b.res.toState u0).getMem a = s.getMem a := fun a => (m1c a).trans (m1ab a)
  have u10 : NodeRegs (b109b.res.toState u0) .x10 .x11 .x12 (p.chainLike (1 + htChainOff l + c)) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (r1c .x10 (by decide)).trans (u0_10.trans ((m1a _).trans g0))
    · exact (r1c .x11 (by decide)).trans (u0_11.trans (by rw [e8, m1a]; exact g8))
    · exact (r1c .x12 (by decide)).trans (u0_12.trans (by rw [e16, m1a]; exact g16))
  have u13 : (b109b.res.toState u0).getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
    rw [← packHdr0_fHt l lf c (by omega) (by omega) (by omega)]
    simp only [Result.toState, SymState.toState_getReg, b109b.res, RegFile.get, E.eval, BinOp.eval, u0_22, u0_25]
    rw [BitVec.or_comm]; rfl
  have u14 : (b109b.res.toState u0).getReg .x14 = BitVec.ofNat 64 tree := by
    simp only [Result.toState, SymState.toState_getReg, b109b.res, RegFile.get, E.eval, BinOp.eval, u0_18, BitVec.add_zero]
  have u16 : (b109b.res.toState u0).getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := by
    simp only [Result.toState, SymState.toState_getReg, b109b.res, RegFile.get, E.eval, BinOp.eval, u0_3, u0_25, s3, ed, m1ab, gd']
  have u15 : (b109b.res.toState u0).getReg .x15 = BitVec.ofNat 64 (htW l - 1 - ds.getD c 0) := by
    simp only [Result.toState, SymState.toState_getReg, b109b.res, RegFile.get, E.eval, BinOp.eval, u0_3, u0_25, s3, ed, m1ab, gd', u0_21]
    exact bv_ofNat_sub (by omega) (by omega)
  have u23 : (b109b.res.toState u0).getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + (c + 1))) := by
    simp only [Result.toState, SymState.toState_getReg, b109b.res, RegFile.get, E.eval, BinOp.eval, u0_23, e32]
  have u17 : (b109b.res.toState u0).getReg .x17 = 0#64 := rfl
  have u24 : (b109b.res.toState u0).getReg .x24 = BitVec.ofNat 64 (hiMaskOf es) := (r1c .x24 (by decide)).trans u0_24
  have u25 : (b109b.res.toState u0).getReg .x25 = BitVec.ofNat 64 c := (r1c .x25 (by decide)).trans u0_25
  have u1 : (b109b.res.toState u0).getReg .x1 = pcv 128 := rfl
  have up : (b109b.res.toState u0).pc = VF_PC_run_fold := rfl
  generalize b109b.res.toState u0 = u at *
  have uE : EndsAt u es := ⟨fun i hi => by rw [m1, m1]; exact hI.ends.mem i hi, fun h => by rw [m1, m1]; exact hI.ends.z h⟩
  have uP : foldA l < c → PairBlk u l tree (es.take (foldA l)) := fun h q hq => by simpa only [m1] using hI.pair h q hq
  have hr := runF X up ((r1 .x3 (by decide)).trans hI.lr.x3) ((m1 _).trans (V.hz48 hI.fr)) ((m1 _).trans (V.hz56 hI.fr)) hl hc hes (by omega) ⟨u10, u13, u14, u15, u16, u17⟩ uE u24 uP
  refine (SimRun.then_exists_steps (k := 8) (simPre s1 hr (Q := fun t e k => t.pc = u.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 e ∧
      RegsPreserved leafClob u t ∧ (MemEqOutside [(0x1000, 0x1030), (0x1040, 0x1060), (0x3600, 0x38d0)] u t ∧ (foldA l ≤ c → PairBlk t l tree (es.take (foldA l)))) ∧ Cost k (16 + (fC l c + 28 * ds.getD c 0)) (ds.getD c 0)) ?_) (Q := _) ?_).conseq
    (by simp only [b109a.res, b109b.res]; omega) (fun _ _ _ h _ => h)
  · rintro t e k ⟨h1, h2, ⟨h3, h4, h5⟩, h6⟩
    exact ⟨h3, h1, h4, ⟨h5, h2⟩, costMono (costAdd (costSteps _ _) h6) (by simp only [b109a.res, b109b.res]; omega) (by omega)⟩
  · rintro t e k ⟨tp, tn, tr, ⟨tm, tP⟩, tc⟩ _
    have t25 := (tr .x25 (by decide)).trans u25
    have t24 := (tr .x24 (by decide)).trans u24
    have t20 := ((tr .x20 (by decide)).trans (r1 .x20 (by decide))).trans hI.x20
    have s4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have t3 : t.getReg .x3 = 0x1000#64 := (tr .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hI.lr.x3)
    have ew : (0x1000#64 + BitVec.ofNat 64 c <<< 4) + 1552#64 = BitVec.ofNat 64 (0x1610 + 16 * c) := by
      rw [bv_shl_ofNat_eq c 4 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, show (1552#64 : Word) = BitVec.ofNat 64 1552 from rfl, bv_ofNat_add]; congr 1; omega
    have ew8 : (0x1000#64 + BitVec.ofNat 64 c <<< 4) + 1560#64 = BitVec.ofNat 64 (0x1618 + 16 * c) := by
      rw [bv_shl_ofNat_eq c 4 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, show (1560#64 : Word) = BitVec.ofNat 64 1560 from rfl, bv_ofNat_add]; congr 1; omega
    have w0 := ofNat_valid (a := 0x1610 + 16 * c) (by omega) (by omega)
    have w8 := ofNat_valid (a := 0x1618 + 16 * c) (by omega) (by omega)
    have s2 := stp b127 (by decide) t (by rw [tp, u1]; decide) (by
      simp [Result.obligs, b127.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, t3, t25, s4, ew, ew8, w0, w8])
    have r2 : RegsPreserved chClob t (b127.res.toState t) := SymState.regsPreserved rfl t _
    have m2 : ∀ a, (b127.res.toState t).getMem a = if a = BitVec.ofNat 64 (0x1618 + 16 * c) then nodeLo1 e else
        if a = BitVec.ofNat 64 (0x1610 + 16 * c) then nodeLo0 e else t.getMem a := fun a => by
      simp only [Result.toState, SymState.toState_getMem, b127.res, memEval, Addr.eval, E.eval, BinOp.eval, t3, t25, s4, ew, ew8, tn.1, tn.2.1]
    have rAll : RegsPreserved chClob s (b127.res.toState t) := (r1.trans tr (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (fun _ h => h)
    have mAll : MemEqOutside chRng s (b127.res.toState t) := fun a ha => by
      have h1 := ha (0x1600, 0x1780) (by simp)
      have h2 := ha (0x3600, 0x38d0) (by simp)
      rw [m2, if_neg, if_neg, tm a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; exacts [ha _ (by simp), ha _ (by simp), h2]), m1]
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    refine ⟨_, _, _, by decide, s2, ?_, ⟨hI.fr.step mAll (by simp), hI.lr.keep rAll (by decide), ?_, ?_, ?_, (rAll .x20 (by decide)).trans hI.x20,
      (rAll .x21 (by decide)).trans hI.x21, (rAll .x22 (by decide)).trans hI.x22, ?_, ?_, ?_, ?_⟩, rAll, mAll, costMono (costAdd tc (costSteps _ _)) (by simp only [b127.res]; omega) (by omega)⟩
    · simp only [Result.toState, SymState.toState_pc, b127.res, E.eval, BinOp.eval, CmpOp.eval, t25, t20]
      rw [show BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) from bv_ofNat_add _ _, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [decide_eq_true_eq] <;> rfl
    · intro i hi
      have := hI.digs i hi
      rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add] at this ⊢
      rw [mAll _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> omega), this]
    · have mn : ∀ n, 0x1600 ≤ n → n < 0x1780 → (b127.res.toState t).getMem (BitVec.ofNat 64 n) =
          if n = 0x1618 + 16 * c then nodeLo1 e else if n = 0x1610 + 16 * c then nodeLo0 e else s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => by
        rw [m2, tm _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl <;> simp only <;> omega), m1]
        by_cases q1 : n = 0x1618 + 16 * c
        · rw [if_pos q1, if_pos (congrArg _ q1)]
        by_cases q2 : n = 0x1610 + 16 * c
        · rw [if_neg q1, if_pos q2, if_neg (ofNat_ne (by omega) (by omega) q1), if_pos (congrArg _ q2)]
        · rw [if_neg q1, if_neg q2, if_neg (ofNat_ne (by omega) (by omega) q1), if_neg (ofNat_ne (by omega) (by omega) q2)]
      refine ⟨fun i hi => ?_, fun hi => ?_⟩ <;> rw [List.length_append, List.length_singleton, hes] at hi
      · rw [mn _ (by omega) (by omega), mn _ (by omega) (by omega)]
        rcases Nat.lt_or_ge i c with h | h
        · rw [List.getD_append _ _ _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hI.ends.mem i (by omega)
        · obtain rfl : i = c := by omega
          have : (es ++ [e]).getD i 0 = e := by subst hes; simp
          rw [this, if_neg (by omega), if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl⟩
      · rw [mn _ (by omega) (by omega), mn _ (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hI.ends.z (by omega)
    · intro _
      simp only [Result.toState, SymState.toState_getReg, b127.res, RegFile.get, E.eval, BinOp.eval, t3, t25, s4]
      rw [bv_shl_ofNat_eq c 4 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add]
      congr 1; omega
    · exact (tr .x23 (by decide)).trans u23
    · simp only [Result.toState, SymState.toState_getReg, b127.res, RegFile.get, E.eval, BinOp.eval, t25, t24, tn.2.2]
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← hes]
      exact hiMaskOf_or_append es e (by omega)
    · simp only [Result.toState, SymState.toState_getReg, b127.res, RegFile.get, E.eval, BinOp.eval, t25]
      exact bv_ofNat_add _ _
    · intro h q hq
      have hM : foldM l ≤ 10 := by obtain ⟨-, h | h⟩ := foldA_eq l hl <;> omega
      rw [List.take_append_of_le_length (by omega)]
      have k : ∀ n, 0x3600 ≤ n → n < 0x38d0 → (b127.res.toState t).getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => by
        rw [m2, if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]
      have := tP (by omega) q hq
      unfold pairA at this ⊢
      rw [k _ (by omega) (by omega), k _ (by omega) (by omega), k _ (by omega) (by omega), k _ (by omega) (by omega), k _ (by omega) (by omega), k _ (by omega) (by omega)]
      exact this

theorem sum_drop (ds : List Nat) (c : Nat) (h : c < ds.length) : (ds.drop c).sum = ds.getD c 0 + (ds.drop (c + 1)).sum := by
  rw [List.drop_eq_getElem_cons h, List.sum_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Own cycles of the chains `c` to `c + n - 1` besides the steps, and their steps. -/
def fixC (l : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => 24 + fC l c + fixC l n (c + 1)
def stC (ds : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => ds.getD c 0 + stC ds n (c + 1)

theorem fixC_le : ∀ l < 4, fixC l (foldA l) 0 + fixC l 3 (foldA l) ≤ 1610 := by decide
theorem stC_drop (ds : List Nat) : ∀ n c, c + n ≤ ds.length → stC ds n c + (ds.drop (c + n)).sum = (ds.drop c).sum
  | 0, c, _ => by simp [stC]
  | n + 1, c, h => by
    have := stC_drop ds n (c + 1) (by omega)
    rw [stC, sum_drop ds c (by omega), ← this, show c + 1 + n = c + (n + 1) by omega]; omega

/-- `n` chains from `c` on. `F c'` is chain `c'` after the ends so far. -/
theorem chain_loop (V : Env s0 gd p authTop) (X : FoldV) {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hlf : lf < 1024) (hd : ∀ c < htL l, ds.getD c 0 < htW l) (F : Nat → OracleComp HashSpec Node) :
    ∀ (n c : Nat) (es : List Node) (s : MachineState), c + n ≤ htL l → es.length = c → ChI s0 l tree lf ds c es s → s.pc = (if c < htL l then pcv 116 else pcv 136) →
    (∀ c' r, c ≤ c' → c' < c + n → r.length = c' - c → F c' = chI l tree lf (es ++ r) c' (htW l - 1 - ds.getD c' 0) (ds.getD c' 0) (p.chainLike (1 + htChainOff l + c'))) →
    SimRun verifyImage s (seqM F n c) (fixC l n c + 28 * stC ds n c) (fun t r k => t.pc = (if c + n < htL l then pcv 116 else pcv 136) ∧ r.length = n ∧ ChI s0 l tree lf ds (c + n) (es ++ r) t ∧
      RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost k (fixC l n c + 28 * stC ds n c) (stC ds n c)) := by
  intro n
  induction n with
  | zero =>
    intro c es s _ _ hI hpc _
    exact (simPure _ (Steps.refl s) ⟨hpc, rfl, by rw [List.append_nil]; exact hI, fun _ _ => rfl, fun _ _ => rfl, costMono (costSteps 0 0) (Nat.zero_le _) le_rfl⟩).conseq (Nat.zero_le _) (fun _ _ _ h _ => h)
  | succ n ih =>
    intro c es s hn hes hI hpc hF
    rw [if_pos (by omega)] at hpc
    rw [seqM, hF c [] le_rfl (by omega) (by simp), List.append_nil]
    refine (SimRun.bind_flat (chain_one V X hl hlf (by omega) hes (hd c (by omega)) hI hpc) (m₂ := fixC l n (c + 1) + 28 * stC ds n (c + 1)) (fun t e k ht _ => ?_)).conseq
      (by rw [fixC, stC]; omega) (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, q3, q4, q5⟩ := ht
    refine (SimRun.bind_flat (ih (c + 1) (es ++ [e]) t (by omega) (by simp [hes]) q2 q1 fun c' r h1 h2 h3 => ?_) (m₂ := 0) (fun u r k' hu _ => simPure _ (Steps.refl u) ?_)).conseq (by omega)
      (fun _ _ _ h _ => h)
    · rw [List.append_assoc]; exact hF c' ([e] ++ r) (by omega) (by omega) (by simp; omega)
    · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hu
      rw [List.append_assoc] at w3
      rw [show c + 1 + n = c + (n + 1) by omega] at w1 w3
      exact ⟨w1, by simp [w2], w3, q3.trans w4 (fun _ h => h) (fun _ h => h), q4.trans w5, costMono (costAdd q5 (costAdd w6 (costSteps 0 0))) (by rw [fixC, stC]; omega) (by rw [stC]; omega)⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
