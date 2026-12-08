import ShrincsGolfCandidate.S2795.Machine.HtVerChains

/-! # `ht_verify`: from the digits to the leaf node -/

namespace ShrincsGolfCandidate.S2795.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Node}

shrincs_block b89 := symRun { noAlias := true } (sl 88 4) (pcv 88) 60
shrincs_block b96 := symRun { noAlias := true } (sl 95 6) (pcv 95) 60
shrincs_block b130 := symRun { noAlias := true } (sl 129 14) (pcv 129) 60
shrincs_block b146 := symRun { noAlias := true } (sl 144 1) (pcv 144) 60

abbrev lfClob : List Reg := .x20 :: .x21 :: chClob

/-- Clear the leaf buffer and set up the loop. -/
theorem chains_init (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hF : Fr s0 s) (hR : LR s0 l tree lf s)
    (hD : WDigs s ds (htL l)) (hpc : s.pc = pcv 88) :
    ∃ t, Steps verifyImage s 154 154 t ∧ t.pc = pcv 101 ∧ ChI s0 l tree lf ds 0 [] t ∧ RegsPreserved lfClob s t ∧ MemEqOutside chRng s t := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, _, hW, hW1, hO, _, _⟩ := htL_le l hl
  have s1 := stp b89 (by decide) s hpc (by simp [Result.obligs, b89.res, Oblig.all])
  have r1 : RegsPreserved lfClob s (b89.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b89.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : (b89.res.toState s).pc = pcv 92 := rfl
  have x5 : (b89.res.toState s).getReg .x5 = BitVec.ofNat 64 0x1600 := rfl
  have x6 : (b89.res.toState s).getReg .x6 = BitVec.ofNat 64 0x1780 := rfl
  generalize b89.res.toState s = u at *
  have hz : CodeAt verifyImage (pcv 92) CODE_zeroLoop := (show sl 92 3 = CODE_zeroLoop by decide) ▸ code_sl 92 3 (by decide)
  obtain ⟨v, s2, p2, r2, z2, m2⟩ := zeroLoop_spec hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide) 47 0x1600 (by decide) (by decide) (by decide) u p1 x5 x6
  have rv : RegsPreserved lfClob s v := r1.trans r2 hid (by decide)
  have mv : MemEqOutside chRng s v := fun a ha => (m2 a fun r hr => ha r (by simp at hr; simp [hr])).trans (m1 a)
  have hFv : Fr s0 v := hF.step mv (by simp)
  have hrow : ∀ i < 16, v.getMem (BitVec.ofNat 64 (0xfffb20 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hFv hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffb20 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have v9 := (rv .x9 (by decide)).trans hR.x9
  have s3 := stp b96 (by decide) v (by rw [p2]; decide) (by
    simp only [Result.obligs, b96.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]
    exact ⟨hval 14 (by decide), hval 4 (by decide), hval 3 (by decide)⟩)
  have m3 : ∀ a, (b96.res.toState v).getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have rt : RegsPreserved lfClob s (b96.res.toState v) := rv.trans (SymState.regsPreserved (clob := lfClob) rfl v _) hid hid
  have mt : MemEqOutside chRng s (b96.res.toState v) := fun a ha => (m3 a).trans (mv a ha)
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, rfl, ⟨hF.step mt (by simp), hR.keep rt (by decide), fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, rfl, rfl⟩, rt, mt⟩
  · have := hD i hi
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add] at this ⊢
    rw [mt _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega), this]
  · simp only [m3, List.length_nil, Nat.not_lt_zero, if_false]
    exact ⟨z2 _ (by omega) (by omega) (by omega), z2 _ (by omega) (by omega) (by omega)⟩
  · refine Eq.trans ?_ (hrow 3 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b96.res, RegFile.get, E.eval, BinOp.eval, v9]
  · have h4 := hrow 4 (by decide)
    simp only [Result.toState, SymState.toState_getReg, b96.res, RegFile.get, E.eval, BinOp.eval, v9]
    refine (congrArg (· + 18446744073709551615#64) h4).trans ?_
    interval_cases l <;> rfl
  · refine Eq.trans ?_ (hrow 14 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b96.res, RegFile.get, E.eval, BinOp.eval, v9]

/-- Leaf hash and its node. -/
theorem leaf_hash {s : MachineState} {l tree lf : Nat} {ds : List Nat} {es : List Node} (hl : l < 4) (hlf : lf < 1024) (hes : es.length = htL l)
    (hI : ChI s0 l tree lf ds (htL l) es s) (hpc : s.pc = pcv 129) :
    SimRun verifyImage s (hQuery (wireWotsLeaf l tree lf es)) 30 (fun t a c => t.pc = pcv 145 ∧ NodeRegs t .x10 .x11 .x12 (merkleNodeOf 0 a) ∧
      RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 32 6) := by
  have hid : ∀ r ∈ chClob, r ∈ chClob := fun _ h => h
  obtain ⟨hL, _⟩ := htL_le l hl
  have hm := hiMaskOf_lt_pow es
  have s1 := stp b130 (by decide) s hpc (by simp only [Result.obligs, b130.res, Oblig.all])
  have r1 : RegsPreserved chClob s (b130.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1600, 0x1610)] s (b130.res.toState s) := fun a ha => by
    have h := ha (0x1600, 0x1610) (by simp)
    apply memEval_eq_of_ne
    simp only [b130.res, List.forall_mem_cons, Addr.eval]
    exact ⟨by rintro rfl; revert h; decide, by rintro rfl; revert h; decide, by simp⟩
  have w0 : (b130.res.toState s).getMem (BitVec.ofNat 64 0x1600) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 (hiMaskOf es) := by
    rw [← packHdr0_wotsLeaf' l lf (hiMaskOf es) (by omega) (by omega) (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp only [Result.toState, SymState.toState_getMem, b130.res, memEval, Addr.eval, E.eval, BinOp.eval, hI.lr.x8, hI.lr.x19, hI.x24]
    rfl
  have w1 : (b130.res.toState s).getMem (BitVec.ofNat 64 0x1608) = BitVec.ofNat 64 tree := by
    simp only [Result.toState, SymState.toState_getMem, b130.res, memEval, Addr.eval, E.eval, hI.lr.x18]
    rfl
  have hE : EndsAt (b130.res.toState s) es := fun i hi => by
    rw [m1 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega), hr]; simp only; omega),
      m1 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega), hr]; simp only; omega)]
    exact hI.ends i hi
  have u5 : (b130.res.toState s).getReg .x5 = 0#64 := rfl
  have u10 : (b130.res.toState s).getReg .x10 = BitVec.ofNat 64 0x1600 := rfl
  have u11 : (b130.res.toState s).getReg .x11 = BitVec.ofNat 64 (64 * 6) := rfl
  have u12 : (b130.res.toState s).getReg .x12 = ADDR_HOUT := rfl
  have p1 : (b130.res.toState s).pc = pcv 143 := rfl
  generalize b130.res.toState s = u at *
  have hh := hash_step 143 0x1600 6 _ (by decide) (by decide) p1 u5 u10 u11 u12 (by decide) (by decide) (by decide) (endsAt_input (by omega) u10 u11 w0 w1 hE)
    (blocks_wireWotsLeaf _ _ _ _)
  refine (SimRun.then_exists_steps (k := 14) (simPre s1 hh (Q := fun t a c => t.pc = pcv 144 ∧ HoutAt t a ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 15 6)
    ?_) (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  · rintro t a c ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun r hr => (h3 r).trans (r1 r hr), fun x hx => by
      have h6 := hx (0x1600, 0x1780) (by simp)
      rw [h4 x fun r hr => hx r (by simp at hr; simp [hr]), m1 x fun r hr => by simp at hr; subst hr; simp only at h6 ⊢; omega],
      costMono (costAdd (costSteps _ _) h5) (by decide) (by decide)⟩
  · rintro t a c ⟨h1, h2, h3, h4, h5⟩ _
    have s2 := stp b146 (by decide) t h1 (by simp [Result.obligs, b146.res, Oblig.all])
    have m2 : ∀ a, (b146.res.toState t).getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have r2 : RegsPreserved chClob t (b146.res.toState t) := SymState.regsPreserved rfl t _
    obtain ⟨y, s3, yp, y10, y11, y12, yr, ym⟩ := houtNodeM_spec codeAt_VF_hout_nodem (b146.res.toState t) rfl a ((m2 _).trans (by simpa using h2 0 (by decide)))
      ((m2 _).trans (h2 1 (by decide))) ((m2 _).trans (h2 2 (by decide)))
    exact ⟨y, _, _, by decide, s2.trans s3, yp.trans (show pcv 145 &&& ~~~1#64 = pcv 145 by decide), ⟨y10, y11, y12⟩, (h3.trans r2 hid hid).trans yr hid (by decide),
      fun x hx => ((ym x).trans (m2 x)).trans (h4 x hx), costMono (costAdd h5 (costSteps _ _)) (by decide) (by decide)⟩

/-- Chains and leaf hash. -/
theorem leaf_spec (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hlf : lf < 1024) (hds : WotsOK l ds) (hF : Fr s0 s)
    (hR : LR s0 l tree lf s) (hD : WDigs s ds (htL l)) (hpc : s.pc = pcv 88) :
    SimRun verifyImage s (do
      let ends ← seqM (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) (htL l) 0
      hQuery (wireWotsLeaf l tree lf ends)) 10410 (fun t a c => t.pc = pcv 145 ∧ NodeRegs t .x10 .x11 .x12 (merkleNodeOf 0 a) ∧
      RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c 10410 (htV l + 6)) := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, hL1, hW, hW1, hO, _, hV⟩ := htL_le l hl
  obtain ⟨d1, d2, d3⟩ := hds
  obtain ⟨u, s1, up, hI, ur, um⟩ := chains_init V hl hF hR hD hpc
  have hc := chain_loop V (ds := ds) hl hlf (fun c hc => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact d2 _ (List.getElem_mem _)) d1 (htL l - 1) 0 [] u (by omega) rfl hI up
  rw [show htL l - 1 + 1 = htL l by omega, List.drop_zero, d3] at hc
  refine (simPre s1 (SimRun.bind_flat hc (m₂ := 30) (Q := fun t a c => t.pc = pcv 145 ∧ NodeRegs t .x10 .x11 .x12 (merkleNodeOf 0 a) ∧ RegsPreserved lfClob s t ∧
    MemEqOutside chRng s t ∧ Cost c 10256 (htV l + 6)) (fun t r c ht _ => ?_)) (Q := _) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ht
    rw [List.nil_append] at q2 q3
    refine (leaf_hash hl hlf q2 q3 q1).conseq le_rfl ?_
    rintro v a k ⟨w1, w2, w3, w4, w5⟩ _
    exact ⟨w1, w2, (ur.trans q4 hid (by decide)).trans w3 hid (by decide), (um.trans q5).trans w4, costMono (costAdd q6 w5) (by omega) (by omega)⟩
  · rintro t a c ⟨q1, q2, q3, q4, q5⟩
    exact ⟨q1, q2, q3, q4, costMono (costAdd (costSteps _ _) q5) (by decide) (by omega)⟩

end ShrincsGolfCandidate.S2795.Machine.HtVer
