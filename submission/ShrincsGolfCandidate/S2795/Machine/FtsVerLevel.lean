import ShrincsGolfCandidate.S2795.Machine.FtsVerClimb

/-! # `bgs_verify`: end of a level, and the climb through one owner tree -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

/-- Put the two chain ends in order. -/
theorem lvlC {e : Env gd p} {r d idx : Nat} {a b : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1d14#64)
    (hb : NodeRegs s .x10 .x11 .x12 b) (ha : NodeAt s (e.sp + 112#64) a) (hi : idx < 4096) :
    ∃ t k, k ≤ 9 ∧ Steps verifyImage s k k t ∧ Mid e r d idx t ∧ t.pc = 0x1d50#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx a b).2 := by
  have a1 := ha.1
  have a2 : s.getMem (e.sp + 120#64) = nodeLo1 a := by have := ha.2.1; rwa [BitVec.add_assoc] at this
  have a3 : s.getMem (e.sp + 128#64) = BitVec.ofNat 64 (nodeHiBit a) := by have := ha.2.2; rwa [BitVec.add_assoc] at this
  have st1 := blk 113 2 c5 rfl (by decide) s hpc (by simp [Result.obligs, c5.res, Oblig.all])
  set u := c5.res.toState s with hu
  have ur : RegsPreserved [.x5] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = if idx % 2 = 0 then 0x1d1c#64 else 0x1d38#64 := by
    simp only [hu, Result.toState_pc, c5.res, E.eval, BinOp.eval, CmpOp.eval, h.x23]
    rw [and1 idx (by omega)]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h0 <;> rw [h0] <;> rfl
  have hob : ∀ k, k + 8 ≤ 144 → k % 8 = 0 → accessValid (e.sp + BitVec.ofNat 64 k) 8 = true := fun k => e.slotOk
  have b1 := (ur .x10 (by decide)).trans hb.1
  have b2 := (ur .x11 (by decide)).trans hb.2.1
  have b3 := (ur .x12 (by decide)).trans hb.2.2
  rw [← um] at a1 a2 a3
  clear_value u
  by_cases h0 : idx % 2 = 0
  · rw [if_pos h0] at upc
    have st2 := blk 115 7 c6e rfl (by decide) u upc (by
      simp only [Result.obligs, c6e.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hMu.lv.x2, and_true]
      exact ⟨hob 128 (by omega) (by omega), hob 120 (by omega) (by omega), hob 112 (by omega) (by omega)⟩)
    set w := c6e.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, 9, le_rfl, Steps.of_eq (st1.trans st2) rfl rfl, hMu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_pos h0, NodeRegs, hw, Result.toState_getReg, c6e.res, RegFile.get, E.eval, BinOp.eval, hMu.lv.x2, a1, a2, a3, b1, b2, b3,
        and_true]
  · rw [if_neg h0] at upc
    have st2 := blk 122 6 c6o rfl (by decide) u upc (by
      simp only [Result.obligs, c6o.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hMu.lv.x2, and_true]
      exact ⟨hob 128 (by omega) (by omega), hob 120 (by omega) (by omega), hob 112 (by omega) (by omega)⟩)
    set w := c6o.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, 8, by decide, Steps.of_eq (st1.trans st2) rfl rfl, hMu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_neg h0, NodeRegs, hw, Result.toState_getReg, c6o.res, RegFile.get, E.eval, BinOp.eval, hMu.lv.x2, a1, a2, a3, b1, b2, b3,
        and_true]

/-- End of a round: the top pair (only the first node in round 0). -/
structure Top (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x1dc4#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : NodeRegs s .x18 .x19 .x20 q.1
  snd : r ≠ 0 → NodeRegs s .x25 .x26 .x27 q.2

/-- At `bv_do_merge`: halve the index; either the round ends or the parent is hashed. -/
theorem lvlD {e : Env gd p} {r d idx : Nat} {q : Node × Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1d50#64)
    (h1 : NodeRegs s .x12 .x13 .x14 q.1) (h2 : NodeRegs s .x15 .x16 .x17 q.2) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t k, k ≤ 10 ∧ Steps verifyImage s k k t ∧
      if r ≠ 0 ∧ d = 0 then Top e r q t
      else Mid e r d (idx / 2) t ∧ t.pc = 0x1d78#64 ∧ NodeRegs t .x12 .x13 .x14 q.1 ∧ NodeRegs t .x15 .x16 .x17 q.2 := by
  have st1 := blk 128 2 c7 rfl (by decide) s hpc (by simp [Result.obligs, c7.res, Oblig.all])
  set u := c7.res.toState s with hu
  have ur : RegsPreserved [.x23] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, c7.res, RegFile.get, E.eval, BinOp.eval, h.x23, BitVec.reduceToNat, Nat.reduceMod]
    exact shr1 idx (by omega)
  have hMu : Mid e r d (idx / 2) u :=
    ⟨h.lv.step ur (memAll um) (by decide), (ur _ (by decide)).trans h.x25, u23, (ur _ (by decide)).trans h.x26, (ur _ (by decide)).trans h.x27⟩
  have upc : u.pc = if d = 0 then 0x1d58#64 else 0x1d78#64 := by
    simp only [hu, Result.toState_pc, c7.res, E.eval, CmpOp.eval, h.x26]
    clear * - hd; revert d; decide
  have u1 : NodeRegs u .x12 .x13 .x14 q.1 := ⟨(ur _ (by decide)).trans h1.1, (ur _ (by decide)).trans h1.2.1, (ur _ (by decide)).trans h1.2.2⟩
  have u2 : NodeRegs u .x15 .x16 .x17 q.2 := ⟨(ur _ (by decide)).trans h2.1, (ur _ (by decide)).trans h2.2.1, (ur _ (by decide)).trans h2.2.2⟩
  clear_value u
  by_cases hd0 : d = 0
  swap
  · rw [if_neg hd0] at upc
    exact ⟨u, 2, by decide, st1, by rw [if_neg (by tauto)]; exact ⟨hMu, upc, u1, u2⟩⟩
  rw [if_pos hd0] at upc
  have st2 := blk 130 1 c8 rfl (by decide) u upc (by simp [Result.obligs, c8.res, Oblig.all])
  set v := c8.res.toState u with hv
  have vr : RegsPreserved [] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vpc : v.pc = if r = 0 then 0x1d78#64 else 0x1d5c#64 := by
    simp only [hv, Result.toState_pc, c8.res, E.eval, CmpOp.eval, hMu.lv.x9]
    clear * - hr; revert r; decide
  have hMv : Mid e r d (idx / 2) v := hMu.step vr (memAll vm) (by decide)
  have v1 : NodeRegs v .x12 .x13 .x14 q.1 := ⟨(vr _ (by decide)).trans u1.1, (vr _ (by decide)).trans u1.2.1, (vr _ (by decide)).trans u1.2.2⟩
  have v2 : NodeRegs v .x15 .x16 .x17 q.2 := ⟨(vr _ (by decide)).trans u2.1, (vr _ (by decide)).trans u2.2.1, (vr _ (by decide)).trans u2.2.2⟩
  clear_value v
  by_cases hr0 : r = 0
  · rw [if_pos hr0] at vpc
    exact ⟨v, 3, by decide, Steps.of_eq (st1.trans st2) rfl rfl, by rw [if_neg (by tauto)]; exact ⟨hMv, vpc, v1, v2⟩⟩
  rw [if_neg hr0] at vpc
  have st3 := blk 131 7 c9 rfl (by decide) v vpc (by simp [Result.obligs, c9.res, Oblig.all])
  set w := c9.res.toState v with hw
  have wr : RegsPreserved [.x18, .x19, .x20, .x25, .x26, .x27] v w := resRegs rfl v
  refine ⟨w, 10, le_rfl, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, ?_⟩
  rw [if_pos ⟨hr0, hd0⟩]
  refine ⟨hMv.lv.toFr.step wr (memAll (resMem rfl v)) (by decide), rfl, (wr _ (by decide)).trans hMv.lv.x9, ?_, fun _ => ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v1.1, v1.2.1, v1.2.2]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v2.1, v2.2.1, v2.2.2]

shrincs_block r0Br := symRun {} (CODE_vf_bgs_r0_root.take 3) VF_PC_bgs_r0_root 10
shrincs_block r0Rep := symRun {} ((CODE_vf_bgs_r0_root.drop 3).take 1) (VF_PC_bgs_r0_root + 12#64) 10
shrincs_block r0Red := symRun {} ((CODE_vf_bgs_r0_root.drop 4).take 1) (VF_PC_bgs_r0_root + 16#64) 10

theorem bgsNodeExtra_cases (pos r d : Nat) : bgsNodeExtra pos r d = 0 ∨ bgsNodeExtra pos r d = 1 := by
  unfold bgsNodeExtra; split_ifs <;> simp

theorem repHashM_bgsNode_second (pos r ow d idx : Nat) (l r' : Node) :
    repHashM (bgsNodeExtra pos r d) (wireBgsNode pos r ow d idx l r') (wireBgsNodeRep pos r ow d idx) =
      (hQuery (wireBgsNode pos r ow d idx l r') >>= secondM (bgsNodeExtra pos r d) (wireBgsNodeRep pos r ow d idx 0)) := by
  rcases bgsNodeExtra_cases pos r d with h | h
  · rw [h, repHashM_zero]
    have : secondM 0 (wireBgsNodeRep pos r ow d idx 0) = pure := by funext x; rfl
    rw [this, bind_pure]
  · rw [h, repHashM_one]; rfl

/-- Reduction (and optional repeat call when `r = 0 ∧ d = 0 ∧ sh = 0`) of the hash of a node at level `d`. -/
theorem nodeRed {e : Env gd p} {r d idx m : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1d98#64) (hr : r < 15) (hd : d < 4)
    (ans : BitVec 256)
    (hm : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧ s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64)
    (h10 : s.getReg .x10 = ADDR_HBUF) (h12 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem ADDR_HBUF = packHdr0 0 KIND_BGS_NODE r idx d 0 m)
    (hb8 : s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))) :
    Sim s (secondM (bgsNodeExtra gd.pos.nat r d) (wireBgsNodeRep gd.pos.nat r (gd.owner r) d idx 0) ans)
      45 (bgsNodeExtra gd.pos.nat r d) (fun t ans' =>
      Mid e r d idx t ∧ t.pc = 0x1db0#64 ∧
      NodeRegs t .x10 .x11 .x12 (if r = 0 ∧ d = 0 then merkleNodeOf (bgsNodeExtra gd.pos.nat r d) ans' else chainNodeOf ans')) := by
  have st1 := blk 146 2 c11 rfl (by decide) s hpc (by simp [Result.obligs, c11.res, Oblig.all])
  set u := c11.res.toState s with hu
  have ur : RegsPreserved [.x5] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = if r = 0 ∧ d = 0 then 0x1da0#64 else 0x1da8#64 := by
    simp only [hu, Result.toState_pc, c11.res, E.eval, BinOp.eval, CmpOp.eval, h.lv.x9, h.x26]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if (BitVec.ofNat 64 r ||| BitVec.ofNat 64 d != 0#64) = true then 7592#64 else 7584#64) =
      if r = 0 ∧ d = 0 then 7584#64 else 7592#64) r hr d hd
  have u10 : u.getReg .x10 = ADDR_HBUF := (ur .x10 (by decide)).trans h10
  have u12 : u.getReg .x12 = ADDR_HOUT := (ur .x12 (by decide)).trans h12
  simp only [← um] at hm hb0 hb8
  clear_value u
  by_cases h0 : r = 0 ∧ d = 0
  · rw [if_pos h0] at upc
    have st2 := blk 148 1 c12 rfl (by decide) u upc (by simp [Result.obligs, c12.res, Oblig.all])
    set v := c12.res.toState u with hv
    have vr : RegsPreserved [.x1] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x1da4#64 := by simp only [hv, Result.toState_getReg, c12.res, RegFile.get, E.eval]
    have vpc : v.pc = VF_PC_bgs_r0_root := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    have v10 : v.getReg .x10 = ADDR_HBUF := (vr .x10 (by decide)).trans u10
    have v12 : v.getReg .x12 = ADDR_HOUT := (vr .x12 (by decide)).trans u12
    have huLog : v.getMem (ADDR_HBUF + 280#64) = BitVec.ofNat 64 gd.pos.uLog := by
      have ha : ADDR_HBUF + 280#64 = BitVec.ofNat 64 0x1118 := by decide
      rw [ha, hMv.lv.toFr.get 0x1118 (by omega)]; exact e.dg.uLog
    have hsh : gd.pos.sh = 0 ∨ gd.pos.sh = 1 ∨ gd.pos.sh = 2 := by
      unfold HTPos.sh shallow; split_ifs <;> omega
    have hbe : bgsNodeExtra gd.pos.nat r d = if gd.pos.sh = 0 then 1 else 0 := by
      unfold bgsNodeExtra; rw [posSh_nat]; simp [h0]
    have st3 := symRun_sound r0Br (CodeAt.sub codeAt_VF_bgs_r0_root 0 3 (by decide)) v vpc (by
      simp only [Result.obligs, r0Br.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v10]; decide)
    set w := r0Br.res.toState v with hw
    have wr : RegsPreserved [.x5, .x6] v w := resRegs rfl v
    have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
    have wbr : w.pc = if bgsNodeExtra gd.pos.nat r d = 1 then VF_PC_bgs_r0_root + 12#64 else VF_PC_bgs_r0_root + 16#64 := by
      rw [hbe]
      simp only [hw, Result.toState_pc, r0Br.res, E.eval, BinOp.eval, CmpOp.eval, v10, huLog, HTPos.uLog]
      rcases hsh with hsh | hsh | hsh <;> rw [hsh] <;> decide
    have hdisp : ∃ y, Steps verifyImage u 5 5 y ∧
        y.pc = (if bgsNodeExtra gd.pos.nat r d = 1 then VF_PC_hout_node_c1 + CORE_rep_nodem else VF_PC_hout_nodem) ∧
        y.getReg .x1 = 0x1da4#64 ∧ RegsPreserved [.x1, .x5, .x6, .x13] u y ∧ ∀ a, y.getMem a = u.getMem a := by
      rcases bgsNodeExtra_cases gd.pos.nat r d with hne | hne
      · rw [hne] at wbr ⊢
        have st4 := symRun_sound r0Red (by simpa using CodeAt.sub codeAt_VF_bgs_r0_root 4 1 (by decide)) w wbr (by simp [Result.obligs, r0Red.res, Oblig.all])
        have yr : RegsPreserved [] w (r0Red.res.toState w) := resRegs rfl w
        refine ⟨r0Red.res.toState w, Steps.of_eq ((st2.trans st3).trans st4) rfl rfl, by simp only [Result.toState_pc, r0Red.res, E.eval]; decide, (yr .x1 (by decide)).trans ((wr .x1 (by decide)).trans v1),
          ((vr.mono (by decide)).trans wr (fun _ h => h) (by decide)).trans yr (fun _ h => h) (by decide),
          fun a => (resMem rfl w a).trans ((wm a).trans (vm a))⟩
      · rw [hne] at wbr ⊢
        have st4 := symRun_sound r0Rep (by simpa using CodeAt.sub codeAt_VF_bgs_r0_root 3 1 (by decide)) w wbr (by simp [Result.obligs, r0Rep.res, Oblig.all])
        have yr : RegsPreserved [] w (r0Rep.res.toState w) := resRegs rfl w
        refine ⟨r0Rep.res.toState w, Steps.of_eq ((st2.trans st3).trans st4) rfl rfl, by simp only [Result.toState_pc, r0Rep.res, E.eval]; decide, (yr .x1 (by decide)).trans ((wr .x1 (by decide)).trans v1),
          ((vr.mono (by decide)).trans wr (fun _ h => h) (by decide)).trans yr (fun _ h => h) (by decide),
          fun a => (resMem rfl w a).trans ((wm a).trans (vm a))⟩
    obtain ⟨y, sty, ypc, y1, yr, ym⟩ := hdisp
    have htail := bufTail_spec (repAt_of_core coreAt_VF) codeAt_VF_hout_nodem (bgsNodeExtra gd.pos.nat r d)
      (bgsNodeExtra_cases gd.pos.nat r d) u y 5 sty ypc ADDR_HBUF (Or.inl rfl) yr ym KIND_BGS_NODE r _ idx d m (by decide) ans
      u10 u12 hb0 hb8 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    have htail' : Sim u (secondM (bgsNodeExtra gd.pos.nat r d) (wireBgsNodeRep gd.pos.nat r (gd.owner r) d idx 0) ans)
        42 (bgsNodeExtra gd.pos.nat r d) (fun t ans' =>
        Mid e r d idx t ∧ t.pc = 0x1da4#64 ∧ NodeRegs t .x10 .x11 .x12 (merkleNodeOf (bgsNodeExtra gd.pos.nat r d) ans')) := by
      have hle : bgsNodeExtra gd.pos.nat r d ≤ 1 := by rcases bgsNodeExtra_cases gd.pos.nat r d with h | h <;> omega
      refine htail.conseq (by omega) ?_
      rintro t ans' c ⟨tpc, t10, t11, t12, _, tr, tm, rfl⟩ _
      have tme : MemEqOutside hashBufRange u t := fun a ha => tm a (repRange_hbuf ha)
      refine ⟨⟨hMu.step tr tme (by decide), by rw [tpc, y1]; rfl, ⟨t10, t11, t12⟩⟩, ?_, le_rfl⟩
      simp only [ORACLE_QUERY_RISCV_CYCLES]; omega
    have hcomp : Sim u (secondM (bgsNodeExtra gd.pos.nat r d) (wireBgsNodeRep gd.pos.nat r (gd.owner r) d idx 0) ans >>= pure)
        (42 + (1 + 0)) (bgsNodeExtra gd.pos.nat r d + 0)
        (fun t ans' => Mid e r d idx t ∧ t.pc = 0x1db0#64 ∧ NodeRegs t .x10 .x11 .x12 (if r = 0 ∧ d = 0 then merkleNodeOf (bgsNodeExtra gd.pos.nat r d) ans' else chainNodeOf ans')) := by
      refine Sim.bind htail' fun t ans' ⟨hMt, tpc, tn⟩ => ?_
      have st5 := blk 149 1 c13 rfl (by decide) t tpc (by simp [Result.obligs, c13.res, Oblig.all])
      have zr : RegsPreserved [] t (c13.res.toState t) := resRegs rfl t
      refine Sim.steps st5 1 le_rfl le_rfl (Sim.pure ?_)
      rw [if_pos h0]
      exact ⟨hMt.step zr (memAll (resMem rfl t)) (by decide), rfl, (zr _ (by decide)).trans tn.1, (zr _ (by decide)).trans tn.2.1, (zr _ (by decide)).trans tn.2.2⟩
    rw [bind_pure] at hcomp
    exact Sim.steps st1 2 le_rfl le_rfl hcomp
  · rw [if_neg h0] at upc
    have hbe0 : bgsNodeExtra gd.pos.nat r d = 0 := by unfold bgsNodeExtra; rw [if_neg (fun ⟨a, b, _⟩ => h0 ⟨a, b⟩)]
    rw [hbe0]
    have st2 := blk 150 2 c14 rfl (by decide) u upc (by simp [Result.obligs, c14.res, Oblig.all])
    set v := c14.res.toState u with hv
    have vr : RegsPreserved [.x1, .x13] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x1db0#64 := by simp only [hv, Result.toState_getReg, c14.res, RegFile.get, E.eval]
    have v13 : v.getReg .x13 = 140#64 := by simp only [hv, Result.toState_getReg, c14.res, RegFile.get, E.eval]
    have vpc : v.pc = VF_PC_hout_node_c1 := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    simp only [← vm] at hm
    clear_value v
    obtain ⟨t, st3, tpc, t1, t2, t3, tr, tm⟩ := houtNodeChain_spec codeAt_VF_hout_node_c1 v vpc ans v13 hm.1 hm.2.1 hm.2.2.1
    refine Sim.mono (Sim.steps ((st1.trans st2).trans st3) 20 (by decide) (by decide) (Sim.pure ?_)) (by omega) le_rfl (fun _ _ h => h)
    rw [if_neg h0]
    exact ⟨hMv.step tr (memAll tm) (by decide), by rw [tpc, v1]; rfl, t1, t2, t3⟩

/-- Parent node, and the end of the level. -/
theorem lvlN {e : Env gd p} {r d idx : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1d78#64)
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) :
    Sim s (ftsNodeM gd.pos.nat r (gd.owner r) d idx l r') (9 + (20 + (45 + (5 + 0)))) (1 + (bgsNodeExtra gd.pos.nat r d + 0)) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) ∧ NodeRegs t .x18 .x19 .x20 nd ∧
        t.pc = if d = 0 then 0x1dc4#64 else 0x1c58#64) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have st1 := blk 138 8 c10 rfl (by decide) s hpc (by simp [Result.obligs, c10.res, Oblig.all])
  set u := c10.res.toState s with hu
  have ur : RegsPreserved [.x1, .x5, .x10, .x11] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = VF_PC_hash_merge_m := rfl
  have u1 : u.getReg .x1 = 0x1d98#64 := by simp only [hu, Result.toState_getReg, c10.res, RegFile.get, E.eval]
  have u10 : u.getReg .x10 = packHdr0 0 KIND_BGS_NODE r idx d 0 0 := by
    simp only [hu, Result.toState_getReg, c10.res, RegFile.get, E.eval, BinOp.eval, h.lv.x9, h.x23, h.x26, BitVec.reduceToNat, Nat.reduceMod]
    exact hdrNode r idx d (by omega) hi (by omega)
  have u11 := (show u.getReg .x11 = s.getReg .x24 by simp only [hu, Result.toState_getReg, c10.res, RegFile.get, E.eval]).trans h.lv.x24
  have ul : NodeRegs u .x12 .x13 .x14 l := ⟨(ur _ (by decide)).trans h1.1, (ur _ (by decide)).trans h1.2.1, (ur _ (by decide)).trans h1.2.2⟩
  have u2 : NodeRegs u .x15 .x16 .x17 r' := ⟨(ur _ (by decide)).trans h2.1, (ur _ (by decide)).trans h2.2.1, (ur _ (by decide)).trans h2.2.2⟩
  clear_value u
  have heq : ftsNodeM gd.pos.nat r (gd.owner r) d idx l r' =
      (hQuery (wireBgsNode gd.pos.nat r (gd.owner r) d idx l r') >>= fun ans =>
        secondM (bgsNodeExtra gd.pos.nat r d) (wireBgsNodeRep gd.pos.nat r (gd.owner r) d idx 0) ans >>= fun ans' =>
          pure (if r = 0 ∧ d = 0 then merkleNodeOf (bgsNodeExtra gd.pos.nat r d) ans' else chainNodeOf ans')) := by
    unfold ftsNodeM; dsimp only; rw [repHashM_bgsNode_second, bind_assoc]
  rw [heq]
  refine Sim.steps st1 9 (by decide) (by decide) (Sim.bind (mergeCallBuf u upc KIND_BGS_NODE r _ idx d l r' u10 u11 ul u2) ?_)
  rintro v ans ⟨vpc, vm, v10, v12, vb0, vb8, vr, vme⟩
  rw [u1] at vpc
  refine Sim.bind (nodeRed (hMu.step vr vme (by decide)) (vpc.trans rfl) hr (by omega) ans vm v10 v12 vb0 vb8) ?_
  rintro w ans' ⟨hMw, wpc, wn⟩
  have st3 := blk 152 5 c15 rfl (by decide) w wpc (by simp [Result.obligs, c15.res, Oblig.all])
  refine Sim.steps st3 5 (by decide) (by decide) (Sim.pure ?_)
  have tr : RegsPreserved [.x18, .x19, .x20, .x25] w (c15.res.toState w) := resRegs rfl w
  have h25 : BitVec.ofNat 64 (roundL r - 1 - d) + 1#64 = BitVec.ofNat 64 (roundL r - d) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨hMw.lv.step tr (memAll (resMem rfl w)) (by decide), (tr _ (by decide)).trans hMw.x23, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, c15.res, RegFile.get, E.eval, BinOp.eval, hMw.x25]; exact h25
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState_getReg, c15.res, RegFile.get, E.eval, wn.1, wn.2.1, wn.2.2]
  · simp only [Result.toState_pc, c15.res, E.eval, BinOp.eval, CmpOp.eval, hMw.x25, hMw.lv.x21, h25, bv_ult_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hd0 : d = 0
    · rw [if_pos hd0, decide_eq_false (by omega)]; rfl
    · rw [if_neg hd0, decide_eq_true (by omega)]; rfl

/-- Chain steps of the levels below `n`. -/
def wk (r : Nat) (ds : List Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => wk r ds d + (cap r d + ds.getD d 0)

/-- One level, then the rest of the climb. -/
theorem level {e : Env gd p} {r d idx K B : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 4096)
    (hrec : ∀ nd t, ¬ (r ≠ 0 ∧ d = 0) → Lv e r t → t.getReg .x23 = BitVec.ofNat 64 (idx / 2) → t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) →
      NodeRegs t .x18 .x19 .x20 nd → (t.pc = if d = 0 then 0x1dc4#64 else 0x1c58#64) →
      Sim t (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) d (idx / 2) nd) K B
        (fun t q => Top e r q t)) :
    Sim s (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (205 + 21 * (cap r d + (gd.ch.digits r).getD d 0) + K)
      (1 + (if r = 0 ∧ d = 0 then 1 else 0) + (cap r d + (gd.ch.digits r).getD d 0) + B) (fun t q => Top e r q t) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hbe_le : bgsNodeExtra gd.pos.nat r d ≤ if r = 0 ∧ d = 0 then 1 else 0 := by
    unfold bgsNodeExtra; split_ifs <;> omega
  rw [ftsVerifyClimbM]
  refine (Sim.bind (lvlA h hr hd hi) (K' := (3 + (26 + (26 + 21 * (gd.ch.digits r).getD d 0))) + (9 + (10 + (79 + K))))
    (B' := (gd.ch.digits r).getD d 0 + (1 + bgsNodeExtra gd.pos.nat r d + B)) ?_).mono (by omega) (by omega) (fun _ _ h => h)
  rintro t1 a ⟨hM1, hpc1, hn1⟩
  refine Sim.bind (lvlB hM1 hpc1 hn1 hr hd hi) ?_
  rintro t2 b ⟨hM2, hpc2, hn2, hs2⟩
  obtain ⟨t3, k3, hk3, st3, hM3, hpc3, hl3, hr3⟩ := lvlC hM2 hpc2 hn2 hs2 hi
  refine Sim.steps st3 9 hk3 hk3 ?_
  obtain ⟨t4, k4, hk4, st4, h4⟩ := lvlD hM3 hpc3 hl3 hr3 hr (by omega) hi
  refine Sim.steps st4 10 hk4 hk4 ?_
  by_cases hc : r ≠ 0 ∧ d = 0
  · rw [if_pos hc] at h4
    simp only [if_pos hc]
    exact (Sim.pure h4).mono (Nat.zero_le _) (Nat.zero_le _) (fun _ _ h => h)
  · rw [if_neg hc] at h4
    simp only [if_neg hc]
    obtain ⟨hM4, hpc4, hl4, hr4⟩ := h4
    refine Sim.bind (lvlN hM4 hpc4 hl4 hr4 hr hd (by omega)) ?_
    rintro t5 nd ⟨h1, h2, h3, h5, h6⟩
    exact hrec nd t5 hc h1 h2 h3 h5 h6

/-- The climb from level `d` to the top of the owner tree. -/
theorem climb {e : Env gd p} {r : Nat} (hr : r < 15) : ∀ (d idx : Nat) (cur : Node) (s : MachineState), d < roundL r → idx < 4096 → Hd e r d idx cur s →
    Sim s (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (205 * (d + 1) + 21 * wk r (gd.ch.digits r) (d + 1))
      (d + 1 + (if r = 0 then 1 else 0) + wk r (gd.ch.digits r) (d + 1)) (fun t q => Top e r q t)
  | 0, idx, cur, s, hd, hi, h => by
    refine (level (K := 0) (B := 0) h hr hd hi fun nd t hc h1 _ _ h4 h5 => ?_).mono (by simp only [wk]; omega) (by simp only [wk]; split_ifs <;> omega) (fun _ _ h => h)
    rw [ftsVerifyClimbM]
    exact Sim.pure ⟨h1.toFr, h5, h1.x9, h4, fun hr0 => absurd ⟨hr0, rfl⟩ hc⟩
  | d + 1, idx, cur, s, hd, hi, h => by
    refine (level h hr hd hi fun nd t hc h1 h2 h3 h4 h5 => climb hr d (idx / 2) nd t (by omega) (by omega)
      ⟨h1, h5, h3.trans (by congr 1; omega), h2, h4⟩).mono ?_ ?_ (fun _ _ h => h)
    · simp only [wk]; omega
    · simp only [wk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega

end ShrincsGolfCandidate.S2795.Machine.FtsVerP
