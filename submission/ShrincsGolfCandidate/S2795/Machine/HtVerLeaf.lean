import ShrincsGolfCandidate.S2795.Machine.HtVerChains

/-! # `ht_verify`: from the digits to the leaf node -/

namespace ShrincsGolfCandidate.S2795.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Node}

shrincs_block b89 := symRun { noAlias := true } (sl 87 3) (pcv 87) 60
shrincs_block b96 := symRun { noAlias := true } (sl 93 6) (pcv 93) 60
shrincs_block b130 := symRun { noAlias := true } (sl 127 13) (pcv 127) 60
shrincs_block b146 := symRun { noAlias := true } (sl 141 1) (pcv 141) 60

abbrev pcLeafTail (i : Nat) : Word := BitVec.ofNat 64 (0x2344 + 4 * i)

theorem code_leaf_tail (i n : Nat) (h : i + n ≤ 4) : CodeAt verifyImage (pcLeafTail i) ((CODE_vf_leaf_tail.drop i).take n) := by
  have h1 := CodeAt.sub codeAt_VF_vf_leaf_tail i n (by have : CODE_vf_leaf_tail.length = 4 := rfl; omega)
  rwa [show VF_PC_vf_leaf_tail = BitVec.ofNat 64 0x2344 from rfl, bv_ofNat_add] at h1

shrincs_block lt0 := symRun { noAlias := true } ((CODE_vf_leaf_tail.drop 0).take 2) (pcLeafTail 0) 10
shrincs_block ltN := symRun { noAlias := true } ((CODE_vf_leaf_tail.drop 2).take 1) (pcLeafTail 2) 10
shrincs_block lt3 := symRun { noAlias := true } ((CODE_vf_leaf_tail.drop 3).take 1) (pcLeafTail 3) 10

theorem htLeafExtra_cases (l : Nat) : htLeafExtra l = 0 ∨ htLeafExtra l = 1 := by
  match l with
  | 3 => exact Or.inr rfl
  | 0 | 1 | 2 | _ + 4 => exact Or.inl rfl

theorem repHashM_leaf_second (l tree lf : Nat) (es : List Node) :
    repHashM (htLeafExtra l) (wireWotsLeaf l tree lf es) (wireWotsLeafRep l tree lf) =
      (hQuery (wireWotsLeaf l tree lf es) >>= secondM (htLeafExtra l) (wireWotsLeafRep l tree lf 0)) := by
  rcases htLeafExtra_cases l with h | h
  · rw [h, repHashM_zero]
    have : secondM 0 (wireWotsLeafRep l tree lf 0) = pure := by funext x; rfl
    rw [this, bind_pure]
  · rw [h, repHashM_one]; rfl

theorem leaf_tail_sel {s : MachineState} {l : Nat} (hl : l < 4) (hpc : s.pc = pcv 141)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) :
    ∃ u, Steps verifyImage s 4 4 u ∧
      u.pc = (if htLeafExtra l = 1 then VF_PC_hout_node_c1 + CORE_rep_nodem else VF_PC_hout_nodem) ∧
      u.getReg .x1 = pcv 142 ∧ RegsPreserved [.x1, .x5, .x6, .x13] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hid : ∀ r ∈ ([.x1, .x5, .x6, .x13] : List Reg), r ∈ ([.x1, .x5, .x6, .x13] : List Reg) := fun _ h => h
  have s1 := stp b146 (by decide) s hpc (by simp [Result.obligs, b146.res, Oblig.all])
  have r1 : RegsPreserved [.x1, .x5, .x6, .x13] s (b146.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b146.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : (b146.res.toState s).pc = VF_PC_vf_leaf_tail := rfl
  have x1a : (b146.res.toState s).getReg .x1 = pcv 142 := rfl
  have x8a : (b146.res.toState s).getReg .x8 = BitVec.ofNat 64 l := (r1 .x8 (by decide)).trans hx8
  generalize b146.res.toState s = u1 at *
  have s2 := symRun_sound lt0 (code_leaf_tail 0 2 (by decide)) u1 p1 (by simp [Result.obligs, lt0.res, Oblig.all])
  have r2 : RegsPreserved [.x1, .x5, .x6, .x13] s (lt0.res.toState u1) :=
    r1.trans (SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13]) rfl u1 _) hid hid
  have m2 : ∀ a, (lt0.res.toState u1).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (m1 a)
  have p2 : (lt0.res.toState u1).pc = if l = 3 then pcLeafTail 3 else pcLeafTail 2 := by
    simp only [Result.toState, SymState.toState_pc, lt0.res, E.eval, CmpOp.eval, x8a, eq3 l hl, decide_eq_true_eq]
  have x1b : (lt0.res.toState u1).getReg .x1 = pcv 142 := x1a
  generalize lt0.res.toState u1 = u2 at *
  by_cases h3 : l = 3
  · rw [if_pos h3] at p2
    have s3 := symRun_sound lt3 (code_leaf_tail 3 1 (by decide)) u2 p2 (by simp [Result.obligs, lt3.res, Oblig.all])
    refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, x1b,
      r2.trans (SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13]) rfl u2 _) hid hid,
      fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m2 a)⟩
    subst h3; rfl
  · rw [if_neg h3] at p2
    have s3 := symRun_sound ltN (code_leaf_tail 2 1 (by decide)) u2 p2 (by simp [Result.obligs, ltN.res, Oblig.all])
    refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, x1b,
      r2.trans (SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13]) rfl u2 _) hid hid,
      fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m2 a)⟩
    have : htLeafExtra l = 0 := by interval_cases l <;> first | rfl | omega
    rw [this]; rfl

abbrev lfClob : List Reg := .x20 :: .x21 :: chClob

/-- Clear the leaf buffer and set up the loop. -/
theorem chains_init (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hF : Fr s0 s) (hR : LR s0 l tree lf s)
    (hD : WDigs s ds (htL l)) (hpc : s.pc = pcv 87) :
    ∃ t, Steps verifyImage s 153 153 t ∧ t.pc = pcv 99 ∧ ChI s0 l tree lf ds 0 [] t ∧ RegsPreserved lfClob s t ∧ MemEqOutside chRng s t := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, _, hW, hW1, hO, _, _⟩ := htL_le l hl
  have s1 := stp b89 (by decide) s hpc (by simp [Result.obligs, b89.res, Oblig.all])
  have r1 : RegsPreserved lfClob s (b89.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b89.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : (b89.res.toState s).pc = pcv 90 := rfl
  have x5 : (b89.res.toState s).getReg .x5 = BitVec.ofNat 64 0x1600 := rfl
  have x6 : (b89.res.toState s).getReg .x6 = BitVec.ofNat 64 0x1780 := rfl
  generalize b89.res.toState s = u at *
  have hz : CodeAt verifyImage (pcv 90) CODE_zeroLoop := (show sl 90 3 = CODE_zeroLoop by decide) ▸ code_sl 90 3 (by decide)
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
    (hI : ChI s0 l tree lf ds (htL l) es s) (hpc : s.pc = pcv 127) :
    SimRun verifyImage s (repHashM (htLeafExtra l) (wireWotsLeaf l tree lf es) (wireWotsLeafRep l tree lf)) 53 (fun t a c => t.pc = pcv 142 ∧
      NodeRegs t .x10 .x11 .x12 (merkleNodeOf (htLeafExtra l) a) ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 54 (6 + htLeafExtra l)) := by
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
  have u8 : (b130.res.toState s).getReg .x8 = BitVec.ofNat 64 l := (r1 .x8 (by decide)).trans hI.lr.x8
  have u10 : (b130.res.toState s).getReg .x10 = BitVec.ofNat 64 0x1600 := rfl
  have u11 : (b130.res.toState s).getReg .x11 = BitVec.ofNat 64 (64 * 6) := rfl
  have u12 : (b130.res.toState s).getReg .x12 = ADDR_HOUT := rfl
  have p1 : (b130.res.toState s).pc = pcv 140 := rfl
  generalize b130.res.toState s = u at *
  have hh := hash_step 140 0x1600 6 _ (by decide) (by decide) p1 u5 u10 u11 u12 (by decide) (by decide) (by decide) (endsAt_input (by omega) u10 u11 w0 w1 hE)
    (blocks_wireWotsLeaf _ _ _ _)
  have hpre := simPre s1 hh (Q := fun t a c => t.pc = pcv 141 ∧ HoutAt t a ∧ t.getReg .x8 = BitVec.ofNat 64 l ∧
    t.getReg .x10 = ADDR_WBUF ∧ t.getReg .x12 = ADDR_HOUT ∧ t.getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 (hiMaskOf es) ∧
    t.getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 tree ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 15 6) (by
      rintro t a c ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, (h3 _).trans u8, (h3 _).trans u10, (h3 _).trans u12, ?_, ?_, fun r hr => (h3 r).trans (r1 r hr), fun x hx => ?_,
        costMono (costAdd (costSteps _ _) h5) (by decide) (by decide)⟩
      · exact (h4 ADDR_WBUF (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; decide)).trans w0
      · exact (h4 (ADDR_WBUF + 8#64) (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; decide)).trans w1
      · have h6 := hx (0x1600, 0x1780) (by simp)
        rw [h4 x fun r hr => hx r (by simp at hr; simp [hr]), m1 x fun r hr => by simp at hr; subst hr; simp only at h6 ⊢; omega])
  rw [repHashM_leaf_second]
  refine (SimRun.bind_flat hpre (m₂ := 37) (fun t a c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨h1, h2, h8, h10, h12, hb0, hb8, h3, h4, h5⟩ := ht
  obtain ⟨u', s2, up, u1', r2, m2⟩ := leaf_tail_sel hl h1 h8
  have ht' := bufTail_spec (repAt_of_core coreAt_VF) codeAt_VF_hout_nodem (htLeafExtra l) (htLeafExtra_cases l) t u' 4 s2 up ADDR_WBUF (Or.inr rfl) r2 m2
    KIND_WOTS_LEAF l tree lf 0 (hiMaskOf es) (by decide) a h10 h12 hb0 hb8
    (by simpa using h2 0 (by decide)) (h2 1 (by decide)) (h2 2 (by decide)) (h2 3 (by decide))
  have hrepW : ∀ {x : Word}, (∀ r ∈ chRng, x.toNat < r.1 ∨ r.2 ≤ x.toNat) →
      ∀ r ∈ repRange ADDR_WBUF, x.toNat < r.1 ∨ r.2 ≤ x.toNat := by
    intro x hx r hr
    have hA := hx (0x1000, 0x1060) (by simp [chRng])
    have hB := hx (0x1600, 0x1780) (by simp [chRng])
    simp only [repRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · change x.toNat < 0x1600 ∨ 0x1600 + 64 ≤ x.toNat; omega
    · change x.toNat < 0x1040 ∨ 0x1060 ≤ x.toNat; omega
  refine ht'.conseq (by rcases htLeafExtra_cases l with h | h <;> rw [h] <;> decide) ?_
  rintro y ans c2 ⟨yp, y10, y11, y12, _, yr, ym, rfl⟩ _
  refine ⟨by rw [yp, u1']; decide, ⟨y10, y11, y12⟩, h3.trans yr hid (by decide), fun x hx => (ym x (hrepW hx)).trans (h4 x hx), ?_⟩
  obtain ⟨hc1, hc2⟩ := h5
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hc1 ⊢
  rcases htLeafExtra_cases l with h | h <;> rw [h] <;> omega

/-- Chains and leaf hash. -/
theorem leaf_spec (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hlf : lf < 1024) (hds : WotsOK l ds) (hF : Fr s0 s)
    (hR : LR s0 l tree lf s) (hD : WDigs s ds (htL l)) (hpc : s.pc = pcv 87) :
    SimRun verifyImage s (do
      let ends ← seqM (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) (htL l) 0
      repHashM (htLeafExtra l) (wireWotsLeaf l tree lf ends) (wireWotsLeafRep l tree lf)) 10426 (fun t a c => t.pc = pcv 142 ∧
      NodeRegs t .x10 .x11 .x12 (merkleNodeOf (htLeafExtra l) a) ∧ RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧
      Cost c 10426 (htV l + 6 + htLeafExtra l)) := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, hL1, hW, hW1, hO, _, hV⟩ := htL_le l hl
  obtain ⟨d1, d2, d3⟩ := hds
  obtain ⟨u, s1, up, hI, ur, um⟩ := chains_init V hl hF hR hD hpc
  have hc := chain_loop V (ds := ds) hl hlf (fun c hc => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact d2 _ (List.getElem_mem _)) d1 (htL l - 1) 0 [] u (by omega) rfl hI up
  rw [show htL l - 1 + 1 = htL l by omega, List.drop_zero, d3] at hc
  refine (simPre s1 (SimRun.bind_flat hc (m₂ := 53) (Q := fun t a c => t.pc = pcv 142 ∧ NodeRegs t .x10 .x11 .x12 (merkleNodeOf (htLeafExtra l) a) ∧ RegsPreserved lfClob s t ∧
    MemEqOutside chRng s t ∧ Cost c 10272 (htV l + 6 + htLeafExtra l)) (fun t r c ht _ => ?_)) (Q := _) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ht
    rw [List.nil_append] at q2 q3
    refine (leaf_hash hl hlf q2 q3 q1).conseq le_rfl ?_
    rintro v a k ⟨w1, w2, w3, w4, w5⟩ _
    exact ⟨w1, w2, (ur.trans q4 hid (by decide)).trans w3 hid (by decide), (um.trans q5).trans w4, costMono (costAdd q6 w5) (by omega) (by omega)⟩
  · rintro t a c ⟨q1, q2, q3, q4, q5⟩
    exact ⟨q1, q2, q3, q4, costMono (costAdd (costSteps _ _) q5) (by decide) (by omega)⟩

end ShrincsGolfCandidate.S2795.Machine.HtVer
