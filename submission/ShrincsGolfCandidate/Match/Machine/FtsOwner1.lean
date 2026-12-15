import ShrincsGolfCandidate.Match.Machine.FtsOwnBase

/-! # `bgs_build_owner`, first part: chains, parents, leaves of rounds 0 to 13 (`FtsOwner1.lean`)

Port of `S2795/Machine/FtsOwner*.lean`. -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.SgVm

set_option maxRecDepth 8000

variable {s t : MachineState}

/-! ### One chain -/

bbo_block jA 104 15
bbo_block jB 119 7
bbo_block jGate 126 1
bbo_block jC 128 11
shrincs_block jTail := symRun {} NAT_CODE_F186c 0x344c#64 40
bbo_block jE 138 1
shrincs_block ownerLoad := symRun { noAlias := true } NAT_CODE_F18a4 0x3458#64 40
bbo_block ownerStore 168 7
bbo_block jNext 143 1
bbo_block pGate 164 1
bbo_block pNext 165 1
bbo_block pHeader 152 8
bbo_block jOut 139 1
bbo_block jF 140 3

/-- Load node `j` and compare `j` with the opened sibling. -/
theorem jA_run {o : Own} (ok : o.Ok) {d j : Nat} {nd : Node} (hpc : s.pc = pcO 104) (c : Ctx o s) (hd : d < roundL o.r) (hj : j < 16)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (hn : Nd s (0x5c200 + 32 * j) nd) :
    ∃ t, Steps emuSignImage s 15 15 t ∧ t.pc = (if BitVec.ofNat 64 j = s.getReg .x26 then pcO 119 else pcO 138) ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD o.r j d 0 0 ∧
      t.getReg .x15 = 0#64 ∧ t.getReg .x16 = s.getReg .x25 ∧ Fr callerClob [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1
  refine ⟨jA.res.toState s, blk jA (by decide) hpc ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, rfl, rfl, frR rfl rfl _⟩
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [jA.res, h27]
    by_cases h : BitVec.ofNat 64 j = s.getReg .x26 <;> simp [h] <;> rfl
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w0 (by omega)
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w1 (by omega)
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w2 (by omega)
  · have tagged : ∀ r < 16, BitVec.ofNat 64 r <<< 12 + 768#64 = BitVec.ofNat 64 (3*256) ||| BitVec.ofNat 64 r <<< 12 := by decide +kernel
    ev [jA.res, h27, h24, c.x8, tagged o.r (by omega)]; exact hdr (k := 3) (j := j) (by decide) (by omega) (by omega) (by omega)

/-- First part of the opened chain. -/
theorem jOff {s : MachineState} (hz : s.getReg .x22 ≠ 0#64) : (jTail.res.toState s).getReg .x17 = 0#64 := by
  have hn : (s.getReg .x22).ult (1#64) = false := by
    have hpos : (s.getReg .x22).toNat ≠ 0 := by
      intro eq; apply hz; exact BitVec.eq_of_toNat_eq eq
    simp [BitVec.ult]; omega
  ev [jTail.res,hn] <;> rfl

theorem jB_run {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 119) (c : Ctx o s) {flag : Word} (hz : (jTail.res.toState s).getReg .x17 = flag) (z15 : s.getReg .x15 = 0#64) (hd : d < (caps o.r).length) (hdn : d < 16) (hc : cap o.r d < 128)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d)) :
    ∃ t, Steps emuSignImage s 10 10 t ∧ t.pc = NAT_PC_run_chain ∧ t.getReg .x1 = pcO 126 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) ∧ t.getReg .x17 = flag ∧
      t.getMem (BitVec.ofNat 64 (o.F + 128)) = BitVec.ofNat 64 (o.ds.getD d 0) ∧
      Fr [.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x17] [(o.F + 120, o.F + 144)] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8
  have hcl : roundL o.r ≤ (caps o.r).length := by unfold roundL caps; split_ifs <;> first | decide | omega
  have hD : s.getMem (BitVec.ofNat 64 (d * 8 + 4096 + 576)) = BitVec.ofNat 64 (o.ds.getD d 0) := by
    rw [← c.dig d (by omega)]; congr 2; omega
  have hsub : BitVec.ofNat 64 (cap o.r d) - BitVec.ofNat 64 (o.ds.getD d 0) = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) := bv_ofNat_sub (ok.ds d) (by omega)
  have hm : ∀ x, (jB.res.toState s).getMem x = if x = BitVec.ofNat 64 (o.F + 128) then BitVec.ofNat 64 (o.ds.getD d 0) else s.getMem x := fun x => by
    rw [Result.toState_getMem]
    ev [jB.res, memEval, c.x2, h24, h25, shl_nat, bv_ofNat_add, hD, hsub]
  let u := jB.res.toState s
  have tail := fragStep jTail codeAt_NAT_F186c (s := u) rfl trivial
  have fa : Fr [.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x17] [(o.F + 120, o.F + 144)] s u := by
    refine ⟨SymState.regsPreserved rfl s _, fun x hx => ?_⟩
    have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, 120 ≤ k → k < 144 → x ≠ BitVec.ofNat 64 (o.F + k) := by
      rintro k hk hk' rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    unfold u; rw [hm, if_neg (hn 128 (by omega) (by omega))]
  refine ⟨_, (blk jB (by decide) hpc ?_).trans tail, rfl, rfl, c.x20, z15, ?_, hz, ?_, (fa.trans (frR (r := jTail.res) rfl rfl _))⟩
  · ev [jB.res, c.x2, h24, shl_nat, bv_ofNat_add]
    exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega)⟩
  · change (jB.res.toState s).getReg .x16 = _; ev [jB.res, h24, h25, shl_nat, bv_ofNat_add, hD, hsub]
  · change (jB.res.toState s).getMem (BitVec.ofNat 64 (o.F + 128)) = _; rw [hm, if_pos rfl]

/-- Save the edge, then the second part. -/
theorem jC_run {o : Own} (ok : o.Ok) {d e : Nat} {hd0 : BitVec 64} {nd : Node} (hpc : s.pc = pcO 126) (c : Ctx o s) (hz : s.getReg .x22 ≠ 0#64) (hd : d < roundL o.r)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h : NodeRegs s .x10 .x11 .x12 nd) (m0 : s.getReg .x13 = hd0)
    (m1 : s.getMem (BitVec.ofNat 64 (o.F + 128)) = BitVec.ofNat 64 e) (m2 : s.getReg .x15 = 0#64) :
    ∃ t, Steps emuSignImage s 15 15 t ∧ t.pc = NAT_PC_run_chain ∧ t.getReg .x1 = pcO 139 ∧ t.getReg .x13 = hd0 ∧
      t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = BitVec.ofNat 64 e ∧ t.getReg .x17 = 0#64 ∧
      Nd t (o.slot d) nd ∧ Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [(o.slot d, o.slot d + 24)] s t := by
  have gate := blk jGate (by decide) hpc trivial
  let y := jGate.res.toState s
  have py : y.pc = pcO 128 := by ev [y, jGate.res, bne_iff_ne]; rw [if_pos hz]; rfl
  have fy : Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [(o.slot d, o.slot d + 24)] s y := frR rfl rfl _
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8; have h6 := ok.slot_le hd
  have hb : UnOp.eval (.ld .bu 7) (rowW o.r) = BitVec.ofNat 64 (1 + ftsEdgeOff o.r) := (row_facts o.r ok.r).2.2
  have hS : (1 + ftsEdgeOff o.r + d) * 32 + 0x2000 = o.slot d := by unfold Own.slot slotA; omega
  have hm := store3 (s := y) (t := jC.res.toState y) (a := o.slot d) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [y,jGate.res,Result.toState_getMem,memEval,c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1) (by ev [y,jGate.res,Result.toState_getMem,memEval,c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [y,jGate.res,Result.toState_getMem,memEval,c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  let u := jC.res.toState y
  have tail := fragStep jTail codeAt_NAT_F186c (s := u) rfl trivial
  have fa : Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [(o.slot d, o.slot d + 24)] y u := ⟨SymState.regsPreserved rfl y _, hm.2⟩
  refine ⟨_, (gate.trans (blk jC (by decide) py ?_)).trans tail, rfl, rfl, ?_, c.x20, ?_, ?_, jOff (s := u) hz, hm.1, ((fy.trans fa).trans (frR (r := jTail.res) rfl rfl _))⟩
  · ev [jC.res, y, jGate.res, Result.toState_getMem,memEval,c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | exact av8 (by omega) (by omega) | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega) | exact av1 (by omega) | omega
  · ev [jTail.res, u, jC.res, y, jGate.res, Result.toState_getMem,memEval,c.x2, bv_ofNat_add, m0]
  · ev [jTail.res, u, jC.res, y, jGate.res, Result.toState_getMem,memEval,c.x2, bv_ofNat_add, m2]
  · ev [jTail.res, u, jC.res, y, jGate.res, Result.toState_getMem,memEval,c.x2, bv_ofNat_add, m1]

/-- Whole chain. -/
theorem jE_run {o : Own} {cp : Nat} (hpc : s.pc = pcO 138) (c : Ctx o s) {flag : Word} (hz : (jTail.res.toState s).getReg .x17 = flag) (z15 : s.getReg .x15 = 0#64) (z16 : s.getReg .x16 = BitVec.ofNat 64 cp) :
    ∃ t, Steps emuSignImage s 4 4 t ∧ t.pc = NAT_PC_run_chain ∧ t.getReg .x1 = pcO 139 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 cp ∧ t.getReg .x17 = flag ∧ Fr [.x1, .x14, .x15, .x16, .x17] [] s t := by
  let u := jE.res.toState s
  have tail := fragStep jTail codeAt_NAT_F186c (s := u) rfl trivial
  exact ⟨_, (blk jE (by decide) hpc trivial).trans tail, rfl, rfl, c.x20, z15, z16, hz, ((frR (r := jE.res) rfl rfl _).trans (frR (r := jTail.res) rfl rfl _))⟩

/-- Store the end of chain `j` and close the loop. -/
theorem jF_run {j n : Nat} {nd : Node} (hpc : s.pc = pcO 139) (hj : j < 16) (hn : n ≤ 16) (hz : 0 < n) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (h22 : s.getReg .x22 = BitVec.ofNat 64 n) :
    ∃ t, Steps emuSignImage s 12 12 t ∧ t.pc = (if j + 1 < n then pcO 104 else pcO 144) ∧ t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c400 + 32 * j) nd ∧ Fr (.x27 :: callerClob) [(0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s t := by
  have gate := blk jOut (by decide) hpc trivial
  let y := jOut.res.toState s
  have nz : s.getReg .x22 ≠ 0#64 := by
    rw [h22]; exact fun e => hz.ne' ((ofNat_inj (a := n) (b := 0) (by omega) (by omega)).mp e)
  have py : y.pc = pcO 140 := by ev [y,jOut.res,beq_iff_eq,nz,if_false] <;> rfl
  have fy : Fr (.x27 :: callerClob) [(0x5c400+32*j,0x5c400+32*j+24)] s y := frR rfl rfl _
  have a := blk jF (by decide) py trivial
  let u := jF.res.toState y
  have b := blk ownerStore (by decide) (s := u) rfl (by
    ev [ownerStore.res, u, jF.res, y, jOut.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let v := ownerStore.res.toState u
  have step := blk jNext (by decide) (s := v) (by ev [v,u,ownerStore.res,jF.res]; decide) trivial
  have hm := store3 (s := u) (t := v) (a := 0x5c400 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [u, jF.res, y, jOut.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [u, jF.res, y, jOut.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [u, jF.res, y, jOut.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  have fa : Fr (.x27 :: callerClob) [(0x5c400+32*j,0x5c400+32*j+24)] y u := frR rfl rfl _
  have fb : Fr (.x27 :: callerClob) [(0x5c400+32*j,0x5c400+32*j+24)] u v := ⟨SymState.regsPreserved rfl u _, hm.2⟩
  refine ⟨_, ((gate.trans a).trans b).trans step, ?_, ?_, hm.1, ((fy.trans fa).trans fb).trans (frR rfl rfl _)⟩
  · ev [jNext.res, v, ownerStore.res, u, jF.res, y, jOut.res, h27, h22, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [jNext.res, v, ownerStore.res, u, jF.res, y, jOut.res, h27, bv_ofNat_add]

/-- What one chain may write besides its end. -/
def edR (o : Own) (d : Nat) : List (Nat × Nat) := [hbR, (o.F + 120, o.F + 144), if o.act then (o.slot d, o.slot d + 24) else hbR]

/-- Chain `j` of level `d`, up to the store of its end. -/
theorem chain_one {o : Own} (ok : o.Ok) {d j : Nat} {nd : Node} (hpc : s.pc = pcO 104) (c : Ctx o s) (hz : s.getReg .x22 ≠ 0#64) (hd : d < roundL o.r) (hj : j < 16)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d))
    (h26 : s.getReg .x26 = if o.act then BitVec.ofNat 64 (o.sib d) else -1) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (hn : Nd s (0x5c200 + 32 * j) nd) :
    Run s (ftsChainSaveM o.pos o.r o.ow d j (o.ds.getD d 0) nd) (99 + 23 * cap o.r d) (cap o.r d) fun t b =>
      t.pc = pcO 139 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧ Fr callerClob (if o.act ∧ j = o.sib d then edR o d else [hbR]) s t ∧
        (o.act → j = o.sib d → Nd t (o.slot d) b.2) := by
  obtain ⟨t1, s1, p1, n1, a1, z15, z16, f1⟩ := jA_run ok hpc c hd hj h24 h27 hn
  have hcap := ok.cap_le hd
  have hsl := ok.sib_lt hd
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by have := (shape o.r ok.r).1; omega)
  have hiff : BitVec.ofNat 64 j = s.getReg .x26 ↔ o.act = true ∧ j = o.sib d := by
    rw [h26]
    cases o.act
    · simp only [Bool.false_eq_true, if_false, false_and, iff_false]
      rw [show (-1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ofNat_inj (by omega) (by omega)]; omega
    · simp only [if_true, true_and]; exact ofNat_inj (by omega) (by omega)
  have c1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  have sbh : Sub [hbR] (cWr o) := by simp [Sub, cWr]
  by_cases hopen : o.act = true ∧ j = o.sib d
  · rw [if_pos (hiff.mpr hopen)] at p1
    have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1
    have hcl : roundL o.r ≤ (caps o.r).length := by unfold roundL caps; split_ifs <;> first | decide | omega
    have hL := (shape o.r ok.r).1
    obtain ⟨t2, s2, p2, ra2, a2, b2, d2, e2, m1, f2⟩ := jB_run ok p1 c1 (jOff (by rw [f1.1 _ (by decide)]; exact hz)) z15 (d := d) (by omega) (by omega) (by omega) ((f1.1 _ (by decide)).trans h24) ((f1.1 _ (by decide)).trans h25)
    have f2' : Fr callerClob (edR o d) t1 t2 := f2.weaken (by decide) (by simp [Sub, edR])
    have c2 : Ctx o t2 := c1.frame ok f2 (by decide) (by simp [Sub, cWr])
    have n2 : NodeRegs t2 .x10 .x11 .x12 nd := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_pos hopen]
    unfold ftsChainSaveM
    have hds := ok.ds d
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind (chainResume p2 (R := pcO 126) (by rw [ra2]; decide) o.pos o.r o.ow d j 0 _ nd (by omega) n2
      ((f2.1 _ (by decide)).trans a1) a2 b2 d2 e2 hcap.2) (K' := 15 + (28 + 23 * o.ds.getD d 0 + 0)) (B' := o.ds.getD d 0 + 0) fun t3 mid h3 => ?_))).mono
      (by omega) (by omega) fun _ _ h => h
    obtain ⟨p3, n3, a3, z3, f3⟩ := h3
    have c3 : Ctx o t3 := c2.frame ok f3 (by decide) sbh
    have hk : ∀ k, 120 ≤ k → k < 144 → t3.getMem (BitVec.ofNat 64 (o.F + k)) = t2.getMem (BitVec.ofNat 64 (o.F + k)) := fun k _ _ => mem_nat f3.2 (by omega) (by
      simp only [List.mem_singleton, forall_eq]; omega)
    obtain ⟨t4, s4, p4, ra4, a4, b4, d4, e4, g4, N4, f4⟩ := jC_run ok p3 c3 (by rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact hz) hd (by rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h24) n3
      (a3 rfl) ((hk 128 (by omega) (by omega)).trans m1) z3
    have n4 : NodeRegs t4 .x10 .x11 .x12 mid := ⟨(f4.1 _ (by decide)).trans n3.1, (f4.1 _ (by decide)).trans n3.2.1, (f4.1 _ (by decide)).trans n3.2.2⟩
    refine Run.steps s4 le_rfl (Run.bind (chainResume p4 (R := pcO 139) (by rw [ra4]; decide) o.pos o.r o.ow d j (cap o.r d - o.ds.getD d 0) _ mid (by omega) n4 a4 b4 d4 e4
      g4 hcap.2) fun t5 fin h5 => ?_)
    obtain ⟨p5, n5, _, _, f5⟩ := h5
    have hb : Sub [hbR] (edR o d) := by simp [Sub, edR]
    have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
    refine Run.ret ⟨p5, n5, ((((f1.weaken hid (by simp [Sub])).trans f2').trans (f3.weaken hid hb)).trans
      (f4.weaken (by decide) (by simp [Sub, edR, hopen.1]))).trans (f5.weaken hid hb), fun _ _ => ?_⟩
    exact N4.frame f5.2 (by omega) (by simp only [List.mem_singleton, forall_eq]; omega)
  · rw [if_neg (fun h => hopen (hiff.mp h))] at p1
    obtain ⟨t2, s2, p2, ra2, a2, b2, d2, e2, f2⟩ := jE_run p1 c1 (jOff (by rw [f1.1 _ (by decide)]; exact hz)) z15 (z16.trans h25)
    have n2 : NodeRegs t2 .x10 .x11 .x12 nd := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_neg hopen]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (chain_full (ok.ds d) (chainCall p2 (R := pcO 139) (by rw [ra2]; decide) o.pos o.r o.ow d j 0 _ nd (by omega) n2
      ((f2.1 _ (by decide)).trans a1) a2 b2 d2 (by rw [if_neg hcap.2]; exact e2))))).mono (by omega) le_rfl ?_
    rintro t ⟨b, m⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, ((f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans h3, fun h h' => absurd ⟨h, h'⟩ hopen⟩

abbrev endR : Nat × Nat := (0x5c400, 0x5c600)

/-! ### All chains of a level -/

theorem chains_run {o : Own} (ok : o.Ok) {d : Nat} {cur : List Node} (hpc : s.pc = pcO 104) (c : Ctx o s) (hd : d < roundL o.r)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d))
    (h26 : s.getReg .x26 = if o.act then BitVec.ofNat 64 (o.sib d) else -1) (h27 : s.getReg .x27 = BitVec.ofNat 64 0)
    (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    Run s (seqM (fun j => ftsChainSaveM o.pos o.r o.ow d j (o.ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0) (2 ^ (d + 1) * (111 + 23 * cap o.r d))
      (2 ^ (d + 1) * cap o.r d) fun t as => as.length = 2 ^ (d + 1) ∧ t.pc = pcO 144 ∧ Fr (.x27 :: callerClob) (endR :: edR o d) s t ∧
        (Arr t 0x5c400 (2 ^ (d + 1)) fun j => (as.getD j 0).1) ∧ (o.act → Nd t (o.slot d) (as.getD (o.sib d) 0).2) := by
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by have := (shape o.r ok.r).1; omega)
  have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hsl := ok.sib_lt hd; have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1
  have hsub : Sub (endR :: edR o d) (cWr o) := by
    intro r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], by simp, by simp⟩
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, le_rfl⟩
    · split
      · exact ⟨(0x2000, 0x2600), by simp [cWr], by simp only; omega, by simp only; omega⟩
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
  have hout : ∀ a, 0x5c200 ≤ a → a + 24 ≤ 0x5c400 → ∀ r ∈ endR :: edR o d, a + 24 ≤ r.1 ∨ r.2 ≤ a := by
    intro a _ _ r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · left; exact ‹_›
    · right; simp only; omega
    · left; simp only; omega
    · right; split <;> simp only <;> omega
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ (d + 1) then pcO 104 else pcO 144) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) (endR :: edR o d) s u ∧ (Arr u 0x5c400 i fun j => (as.getD j 0).1) ∧
    (o.act → o.sib d < i → Nd u (o.slot d) (as.getD (o.sib d) 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu27, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    have hz : u.getReg .x22 ≠ 0#64 := by
      rw [hf.1 _ (by decide), h22]
      exact fun e => (show 0 < 2^(d+1) by positivity).ne' ((ofNat_inj (a := 2^(d+1)) (b := 0) (by omega) (by omega)).mp e)
    refine (Run.andThen (c := 12) (chain_one ok hupc (c.frame ok hf (by decide) hsub) hz hd (by omega) ((hf.1 _ (by decide)).trans h24) ((hf.1 _ (by decide)).trans h25)
      ((hf.1 _ (by decide)).trans h26) hu27 ((hcur i hi).frame hf.2 (by omega) (hout _ (by omega) (by omega)))) ?_).mono (by omega) le_rfl fun _ _ h => h
    rintro t1 b ⟨p1, n1, f1, e1⟩
    obtain ⟨t2, s2, p2, q2, N2, f2⟩ := jF_run p1 (n := 2 ^ (d + 1)) (by omega) hs16 (by positivity) n1 ((f1.1 _ (by decide)).trans hu27)
      (by rw [f1.1 _ (by decide), hf.1 _ (by decide)]; exact h22)
    have f1' : Fr (.x27 :: callerClob) (endR :: edR o d) u t1 := f1.weaken (by decide) (by split <;> simp [Sub, edR])
    have f2' : Fr (.x27 :: callerClob) (endR :: edR o d) t1 t2 := f2.weaken (fun _ h => h) (by
      simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨endR, by simp, by simp, by simp only; omega⟩)
    refine ⟨t2, 12, le_rfl, s2, p2, q2, hf.trans (f1'.trans f2'), ?_, fun ha hs => ?_⟩
    · have harr1 : Arr t1 0x5c400 i fun j => (as.getD j 0).1 := harr.frame f1.2 (by omega) (by
        intro r hr
        split at hr
        · simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · right; simp
          · left; simp only; omega
          · right; split <;> simp only <;> omega
        · simp only [List.mem_singleton] at hr; subst hr; right; simp)
      exact harr1.push hl (by omega) N2 f2.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c400 + 32 * i, 0x5c400 + 32 * i + 24)], o.slot d + 24 ≤ r.1 ∨ r.2 ≤ o.slot d := by simp; omega
      rw [getD_push]
      rcases (show o.sib d < i ∨ i = o.sib d by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f1.2 (by omega) ?_).frame f2.2 (by omega) hend
        rw [if_neg (by omega)]; simp; omega
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e1 ha h).frame f2.2 (by omega) hend
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h27, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, h3, h4, fun h => h5 h hsl⟩

/-! ### The parents -/

bbo_block pA 146 5
bbo_block pTest 151 1
bbo_block pE 160 2
bbo_block pF 162 2

/-! Word 151 is unit A's `j stubOUT0`: the owner output test. Level 0, and level 2 of round 0, copy the chain
ends out (`OUT`); every other level comes back to word 152 (`OUTb`). -/
shrincs_block o0 := symRun {} ((NAT_CODE_stubOUT0.drop 0).take 1) 0x33e8#64 40
shrincs_block o1 := symRun {} ((NAT_CODE_stubOUT0.drop 1).take 1) 0x33ec#64 40
shrincs_block o2 := symRun {} ((NAT_CODE_stubOUT0.drop 2).take 2) 0x33f0#64 40
shrincs_block oB := symRun {} ((NAT_CODE_stubOUT0.drop 19).take 1) 0x3434#64 40

/-- The output test of a level that does not stop. -/
theorem outSkip {r d : Nat} (hpc : s.pc = 0x33e8#64) (hr : r < 16) (hdd : d < 16) (h24 : s.getReg .x24 = BitVec.ofNat 64 d)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (hd : d ≠ 0) (hs : ¬ (r = 0 ∧ d = 2)) :
    ∃ t k, k ≤ 5 ∧ Steps emuSignImage s k k t ∧ t.pc = pcO 152 ∧ Fr [.x5] [] s t := by
  have s0 := symRun_sound o0 (CodeAt.sub codeAt_NAT_stubOUT0 0 1 (by decide)) s hpc trivial
  let a := o0.res.toState s
  have pa : a.pc = if d = 0 then 0x33f8#64 else 0x33ec#64 := by
    ev [a, o0.res, h24]; clear * - hdd; revert d; decide +kernel
  rw [if_neg hd] at pa
  have s1 := symRun_sound o1 (CodeAt.sub codeAt_NAT_stubOUT0 1 1 (by decide)) a pa trivial
  let b := o1.res.toState a
  have pb : b.pc = if r = 0 then 0x33f0#64 else 0x3434#64 := by
    ev [b, a, o1.res, o0.res, h8]; clear * - hr; revert r; decide +kernel
  have fb : Fr [.x5] [] s b := (frR (r := o0.res) rfl rfl _).trans (frR rfl rfl _)
  by_cases r0 : r = 0
  · rw [if_pos r0] at pb
    have s2 := symRun_sound o2 (CodeAt.sub codeAt_NAT_stubOUT0 2 2 (by decide)) b pb trivial
    let c := o2.res.toState b
    have pc' : c.pc = if d = 2 then 0x33f8#64 else 0x3434#64 := by
      ev [c, b, a, o2.res, o1.res, o0.res, h24]; clear * - hdd; revert d; decide +kernel
    rw [if_neg (fun h => hs ⟨r0, h⟩)] at pc'
    have s3 := symRun_sound oB (CodeAt.sub codeAt_NAT_stubOUT0 19 1 (by decide)) c pc' trivial
    exact ⟨_, 1+1+2+1, by decide, ((s0.trans s1).trans s2).trans s3, rfl,
      (fb.trans (frR (r := o2.res) rfl rfl _)).trans (frR rfl rfl _)⟩
  · rw [if_neg r0] at pb
    have s3 := symRun_sound oB (CodeAt.sub codeAt_NAT_stubOUT0 19 1 (by decide)) b pb trivial
    exact ⟨_, 1+1+1, by decide, (s0.trans s1).trans s3, rfl, fb.trans (frR rfl rfl _)⟩

theorem pA_run {o : Own} (ok : o.Ok) {d j : Nat} {a b : Node} (hpc : s.pc = pcO 146) (c : Ctx o s) (hd : d < roundL o.r) (hp : 0 < d)
    (hs : ¬ (o.r = 0 ∧ d = 2)) (hj : j < 8)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (ha : Nd s (0x5c400 + 32 * (2 * j)) a) (hb : Nd s (0x5c400 + 32 * (2 * j + 1)) b) :
    ∃ t k, k ≤ 26 ∧ Steps emuSignImage s k k t ∧ t.pc = NAT_PC_hash_merge_m ∧ t.getReg .x1 = pcO 160 ∧ t.getReg .x10 = packHdr0 0 KIND_BGS_NODE o.r j d 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧ NodeRegs t .x12 .x13 .x14 a ∧ NodeRegs t .x15 .x16 .x17 b ∧ Fr callerClob [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1
  have run := blk pA (by decide) hpc trivial
  let u := pA.res.toState s
  have loads := fragStep ownerLoad codeAt_NAT_F18a4 (s := u) rfl (by
    ev [u, ownerLoad.res, pA.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let v := ownerLoad.res.toState u
  have test := blk pTest (by decide) (s := v) (by ev [v,u,ownerLoad.res,pA.res]; decide) trivial
  let z := pTest.res.toState v
  have fa : Fr callerClob [] s u := frR rfl rfl _
  have fb : Fr callerClob [] u v := frR rfl rfl _
  have ft : Fr callerClob [] v z := frR rfl rfl _
  have fz : Fr callerClob [] s z := (fa.trans fb).trans ft
  have z24 : z.getReg .x24 = BitVec.ofNat 64 d := (fz.1 _ (by decide)).trans h24
  have z8 : z.getReg .x8 = BitVec.ofNat 64 o.r := (fz.1 _ (by decide)).trans c.x8
  obtain ⟨w, k, hk, sw, pw, fw⟩ := outSkip (s := z) rfl (by omega) (by omega) z24 z8 (by omega) hs
  have call := blk pHeader (by decide) (s := w) pw trivial
  have e : ∀ x : Reg, x ≠ .x5 → w.getReg x = z.getReg x := fun x hx => fw.1 x (by simpa using hx)
  have z12 : NodeRegs z .x12 .x13 .x14 a := by
    refine ⟨?_,?_,?_⟩ <;> ev [z, pTest.res, v, ownerLoad.res, u, pA.res, Result.toState_getMem, memEval, h27, shl_nat, bv_ofNat_add]
    · exact ha.w0 (by omega)
    · exact ha.w1 (by omega)
    · exact ha.w2 (by omega)
  have z15 : NodeRegs z .x15 .x16 .x17 b := by
    refine ⟨?_,?_,?_⟩ <;> ev [z, pTest.res, v, ownerLoad.res, u, pA.res, Result.toState_getMem, memEval, h27, shl_nat, bv_ofNat_add]
    · exact hb.w0 (by omega)
    · exact hb.w1 (by omega)
    · exact hb.w2 (by omega)
  have w27 : w.getReg .x27 = BitVec.ofNat 64 j := (e _ (by decide)).trans ((fz.1 _ (by decide)).trans h27)
  have w24 : w.getReg .x24 = BitVec.ofNat 64 d := (e _ (by decide)).trans z24
  have w8 : w.getReg .x8 = BitVec.ofNat 64 o.r := (e _ (by decide)).trans z8
  have w20 : w.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) := (e _ (by decide)).trans ((fz.1 _ (by decide)).trans c.x20)
  refine ⟨_, 5 + 7 + 1 + k + 8, by omega, (((run.trans loads).trans test).trans sw).trans call, rfl, rfl, ?_, ?_,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, (fz.trans (fw.weaken (by decide) (by simp [Sub]))).trans (frR rfl rfl _)⟩
  · have tagged : ∀ r < 16, BitVec.ofNat 64 r <<< 12 + 1280#64 = BitVec.ofNat 64 (5*256) ||| BitVec.ofNat 64 r <<< 12 := by decide +kernel
    ev [pHeader.res, w27, w24, w8, tagged o.r (by omega)]; exact hdr (k := 5) (j := j) (by decide) (by omega) (by omega) (by omega)
  · ev [pHeader.res, w20]
  · ev [pHeader.res]; rw [e _ (by decide)]; exact z12.1
  · ev [pHeader.res]; rw [e _ (by decide)]; exact z12.2.1
  · ev [pHeader.res]; rw [e _ (by decide)]; exact z12.2.2
  · ev [pHeader.res]; rw [e _ (by decide)]; exact z15.1
  · ev [pHeader.res]; rw [e _ (by decide)]; exact z15.2.1
  · ev [pHeader.res]; rw [e _ (by decide)]; exact z15.2.2

/-- Reduce the answer. -/
theorem pRed_run {x : BitVec 256} (hpc : s.pc = pcO 160) (hx : HoutAt s x) (xp : s.getReg .x12 = ADDR_HOUT) :
    ∃ t, Steps emuSignImage s 14 17 t ∧ t.pc = pcO 162 ∧ NodeRegs t .x10 .x11 .x12 (chainNodeOf x) ∧ Fr callerClob [] s t := by
  have s2 := blk pE (by decide) hpc trivial
  have f2 : Fr callerClob [] s (pE.res.toState s) := frR rfl rfl _
  obtain ⟨t3, s3, p3, n3, f3⟩ := c1Call (s := pE.res.toState s) (R := pcO 162) rfl (by ev [pE.res]; decide) rfl xp fun i hi => (f2.2 _ (by simp)).trans (hx i hi)
  exact ⟨_, (s2.trans s3).of_eq rfl rfl, p3, n3, f2.trans f3⟩

theorem pF_run {j n : Nat} {nd : Node} (hpc : s.pc = pcO 162) (hj : j < 16) (hn : n ≤ 16) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (h22 : s.getReg .x22 = BitVec.ofNat 64 n) (hnz : s.getReg .x24 ≠ 0#64) :
    ∃ t, Steps emuSignImage s 11 11 t ∧ t.pc = (if j + 1 < n then pcO 146 else pcO 166) ∧ t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c200 + 32 * j) nd ∧ Fr (.x27 :: callerClob) [(0x5c200 + 32 * j, 0x5c200 + 32 * j + 24)] s t := by
  have a := blk pF (by decide) hpc trivial
  let u := pF.res.toState s
  have b := blk ownerStore (by decide) (s := u) rfl (by
    ev [ownerStore.res, u, pF.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let v := ownerStore.res.toState u
  have gate := blk pGate (by decide) (s := v) (by ev [v,u,ownerStore.res,pF.res]; decide) trivial
  let z := pGate.res.toState v
  have step := blk pNext (by decide) (s := z) (by ev [z,pGate.res,v,u,ownerStore.res,pF.res,beq_iff_eq,hnz,if_false] <;> rfl) trivial
  have fg : Fr (.x27 :: callerClob) [(0x5c200+32*j,0x5c200+32*j+24)] v z := frR rfl rfl _
  have hm := store3 (s := u) (t := v) (a := 0x5c200 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [u, pF.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [u, pF.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [u, pF.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  have fa : Fr (.x27 :: callerClob) [(0x5c200+32*j,0x5c200+32*j+24)] s u := frR rfl rfl _
  have fb : Fr (.x27 :: callerClob) [(0x5c200+32*j,0x5c200+32*j+24)] u v := ⟨SymState.regsPreserved rfl u _, hm.2⟩
  refine ⟨_, ((a.trans b).trans gate).trans step, ?_, ?_, hm.1, ((fa.trans fb).trans fg).trans (frR rfl rfl _)⟩
  · ev [pNext.res, z,pGate.res,v, ownerStore.res, u, pF.res, h27, h22, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [pNext.res, z,pGate.res,v, ownerStore.res, u, pF.res, h27, bv_ofNat_add]

theorem nodes_run {o : Own} (ok : o.Ok) {d : Nat} {ends : List Node} (hpc : s.pc = pcO 146) (c : Ctx o s) (hd : d < roundL o.r) (hp : 0 < d)
    (hs : ¬ (o.r = 0 ∧ d = 2))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ d)) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 0)
    (hends : Arr s 0x5c400 (2 ^ (d + 1)) fun j => ends.getD j 0) :
    Run s (seqM (fun p => ftsNodeM o.pos o.r o.ow d p 0 (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0) (2 ^ d * 77) (2 ^ d * 1) fun t as =>
      as.length = 2 ^ d ∧ t.pc = pcO 166 ∧ Fr (.x27 :: callerClob) [hbR, (0x5c200, 0x5c400)] s t ∧ Arr t 0x5c200 (2 ^ d) fun j => as.getD j 0 := by
  have hL := (shape o.r ok.r).1
  have hs8 : 2 ^ d ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ d then pcO 146 else pcO 166) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) [hbR, (0x5c200, 0x5c400)] s u ∧ Arr u 0x5c200 i fun j => as.getD j 0) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu27, hf, harr⟩
    rw [if_pos hi] at hupc
    have hE : Arr u 0x5c400 (2 ^ (d + 1)) fun j => ends.getD j 0 := hends.frame hf.2 (by omega) (by simp)
    have c0 : Ctx o u := c.frame ok hf (by decide) (by simp [Sub, cWr])
    obtain ⟨t1, k1, hk1, s1, p1, ra1, a1, b1, c1, d1, f1⟩ := pA_run ok hupc c0 hd hp hs (by omega) ((hf.1 _ (by decide)).trans h24) hu27 (hE (2 * i) (by omega)) (hE (2 * i + 1) (by omega))
    simp only [ftsNodeM, if_neg hs]
    refine (Run.steps s1 le_rfl (Run.bind (mergeCall p1 (R := pcO 160) (by rw [ra1]; decide) _ _ _ _ _ _ _ a1 b1 c1 d1) (K' := 20 + 11) (B' := 0)
      fun t2 x h2 => ?_)).mono (by omega) le_rfl fun _ _ h => h
    obtain ⟨p2, o2, xp, f2⟩ := h2
    have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
    have f12 : Fr callerClob [hbR] u t2 := (f1.weaken hid (by simp [Sub])).trans f2
    obtain ⟨t3, s3, p3, n3, f3⟩ := pRed_run p2 o2 xp
    have f13 : Fr callerClob [hbR] u t3 := f12.trans (f3.weaken hid (by simp [Sub]))
    obtain ⟨t5, s5, p5, q5, n5, f5⟩ := pF_run p3 (n := 2 ^ d) (by omega) (by omega) n3 ((f13.1 _ (by decide)).trans hu27)
      (by rw [f13.1 _ (by decide), hf.1 _ (by decide)]; exact h22) (by
        rw [f13.1 _ (by decide), hf.1 _ (by decide), h24]
        exact fun e => hp.ne' ((ofNat_inj (a := d) (b := 0) (by omega) (by omega)).mp e))
    have f15 : Fr (.x27 :: callerClob) [hbR, (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u t5 :=
      (f13.weaken (by decide) (by simp [Sub])).trans (f5.weaken (fun _ h => h) (by simp [Sub]))
    refine (Run.steps s3 (by decide) (Run.steps s5 le_rfl (Run.ret ⟨p5, q5, hf.trans (f15.weaken (fun _ h => h) ?_), ?_⟩))).mono (by omega) le_rfl fun _ _ h => h
    · simp [Sub]; omega
    · exact harr.push (f := id) hl (by omega) n5 f15.2 (by simp)
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h27, Fr.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4⟩
    exact ⟨hl, by simpa using h1, h3, h4⟩

/-! Leaf dispatch (unit A's edit): `80: add x5,x23,x27; beq x8,x0,85; j stubOWN1`. Round 0 hashes the tops (85..);
rounds 1..13 read the shared-merge row through `stubOWN1` and the tail of `glLoads` (`0x1e8c`). Round 1 uses group
`child + 512 (ow / 256)` and lane `ow / 32 % 8` (`smGroup`, `smLaneAt`). -/
shrincs_block glTest := symRun {} ((NAT_CODE_glDispatch.drop 0).take 2) 0x28c0#64 40
shrincs_block glJ := symRun {} ((NAT_CODE_glDispatch.drop 2).take 1) 0x28c8#64 40
shrincs_block oTest := symRun {} ((NAT_CODE_stubOWN1.drop 0).take 2) 0x33bc#64 40
shrincs_block oOne := symRun {} ((NAT_CODE_stubOWN1.drop 2).take 5) 0x33c4#64 40
shrincs_block oMid := symRun {} ((NAT_CODE_stubOWN1.drop 7).take 1) 0x33d8#64 40
shrincs_block oTail := symRun {} ((NAT_CODE_stubOWN1.drop 8).take 3) 0x33dc#64 40
shrincs_block glLoads := symRun {} (NAT_CODE_glLoads.drop 1) 0x1e8c#64 40

theorem gl_dispatch {r bc x : Nat} (hpc : s.pc = pcO 80) (hr : r < 14)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h23 : s.getReg .x23 = BitVec.ofNat 64 bc)
    (h24 : s.getReg .x27 = BitVec.ofNat 64 x) :
    ∃ t, Steps emuSignImage s 2 2 t ∧ t.pc = (if r = 0 then pcO 85 else pcO 82) ∧
      t.getReg .x5 = BitVec.ofNat 64 (bc + x) ∧ Fr callerClob [] s t := by
  have st := symRun_sound glTest (CodeAt.sub codeAt_NAT_glDispatch 0 2 (by decide)) s hpc trivial
  refine ⟨_, st, ?_, ?_, frR rfl rfl _⟩
  · ev [glTest.res, h8]
    clear * - hr; revert r; decide +kernel
  · ev [glTest.res, h23, h24, bv_ofNat_add]

/-- From word 82 to the row loads: `x5 = 256 * smGroup + 32 * smLaneAt` before `0xb0000` is added. -/
theorem row_addr {r ow g : Nat} (hm : 1 ≤ r) (hr : r < 14) (how : ow < 512) (hpc : s.pc = pcO 82)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h9 : s.getReg .x9 = BitVec.ofNat 64 ow) (h5 : s.getReg .x5 = BitVec.ofNat 64 g)
    (hg : g < 512) :
    ∃ t k, k ≤ 11 ∧ Steps emuSignImage s k k t ∧ t.pc = 0x1e8c#64 ∧
      t.getReg .x5 = BitVec.ofNat 64 ((g + (if r = 1 then 512 * (ow / 256) else 0)) * 256) ∧
      t.getReg .x6 = BitVec.ofNat 64 (smLaneAt r ow) ∧ Fr callerClob [] s t := by
  have sj := symRun_sound glJ (CodeAt.sub codeAt_NAT_glDispatch 2 1 (by decide)) s hpc trivial
  let a := glJ.res.toState s
  have st := symRun_sound oTest (CodeAt.sub codeAt_NAT_stubOWN1 0 2 (by decide)) a rfl trivial
  let b := oTest.res.toState a
  have fb : Fr callerClob [] s b := (frR (r := glJ.res) rfl rfl _).trans (frR rfl rfl _)
  have pb : b.pc = if r = 1 then 0x33c4#64 else 0x33d8#64 := by
    ev [b, a, oTest.res, glJ.res, h8]; clear * - hr; revert r; decide +kernel
  have hl7 : ∀ n : Nat, BitVec.ofNat 64 n &&& 7#64 = BitVec.ofNat 64 (n % 8) := fun n => by
    have hh := VfCommonHelpers.bv_and_mask_eq (BitVec.ofNat 64 n) 3 (by decide)
    exact hh.trans (congrArg (BitVec.ofNat 64) (by rw [BitVec.toNat_ofNat]; omega))
  by_cases one : r = 1
  · subst r
    rw [if_pos rfl] at pb
    have s1 := symRun_sound oOne (CodeAt.sub codeAt_NAT_stubOWN1 2 5 (by decide)) b pb trivial
    let c := oOne.res.toState b
    have s2 := symRun_sound oTail (CodeAt.sub codeAt_NAT_stubOWN1 8 3 (by decide)) c rfl trivial
    refine ⟨_, 1+2+5+3, by decide, ((sj.trans st).trans s1).trans s2, rfl, ?_, ?_,
      (fb.trans (frR (r := oOne.res) rfl rfl _)).trans (frR rfl rfl _)⟩
    · ev [oTail.res, c, oOne.res, b, a, oTest.res, glJ.res, h5, h9, shr_nat 8 (show ow < 2^64 by omega), shl_nat, bv_ofNat_add]
      first | (congr 1; omega) | (rw [if_pos rfl]; congr 1; omega) | (simp only [if_true]; congr 1; omega)
    · ev [oTail.res, c, oOne.res, b, a, oTest.res, glJ.res, h9, shr_nat 5 (show ow < 2^64 by omega), hl7]
      simp [smLaneAt]
  · rw [if_neg one] at pb
    have s1 := symRun_sound oMid (CodeAt.sub codeAt_NAT_stubOWN1 7 1 (by decide)) b pb trivial
    let c := oMid.res.toState b
    have s2 := symRun_sound oTail (CodeAt.sub codeAt_NAT_stubOWN1 8 3 (by decide)) c rfl trivial
    refine ⟨_, 1+2+1+3, by decide, ((sj.trans st).trans s1).trans s2, rfl, ?_, ?_,
      (fb.trans (frR (r := oMid.res) rfl rfl _)).trans (frR rfl rfl _)⟩
    · ev [oTail.res, c, oMid.res, b, a, oTest.res, glJ.res, h5, shl_nat]
      simp only [if_neg one, Nat.add_zero]
    · ev [oTail.res, c, oMid.res, b, a, oTest.res, glJ.res, h9, shr_nat 6 (show ow < 2^64 by omega), hl7]
      simp only [smLaneAt, if_neg one, smLane]; congr 1; omega

bbo_block glA 85 3
bbo_block glH 88 3
bbo_block glTail 154 6
bbo_block glB 160 2
bbo_block glEnter 162 2
bbo_block glExit 91 1

/-- Load a pair of tops and call `hash_merge_m`. -/
theorem glA_run {r w bc x src : Nat} {a b : Node} (hpc : s.pc = pcO 85) (hr : r < 2) (hx : x < 16) (h8 : s.getReg .x8 = BitVec.ofNat 64 r)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (h20 : s.getReg .x20 = BitVec.ofNat 64 w) (h5 : s.getReg .x5 = BitVec.ofNat 64 (bc + x))
    (h24 : s.getReg .x27 = BitVec.ofNat 64 x) (hz : s.getReg .x24 = 0#64) (hs8 : src % 8 = 0) (hs : src + 64 * (bc + x) + 64 ≤ 0x1000000)
    (ha : Nd s (src + 64 * (bc + x)) a) (hb : Nd s (src + 64 * (bc + x) + 32) b) :
    ∃ t, Steps emuSignImage s 19 19 t ∧ t.pc = NAT_PC_hash_merge_m ∧ t.getReg .x1 = pcO 160 ∧ t.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r x 0 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 w ∧ NodeRegs t .x12 .x13 .x14 a ∧ NodeRegs t .x15 .x16 .x17 b ∧ Fr callerClob [] s t := by
  have sa := blk glA (by decide) hpc trivial
  let u := glA.res.toState s
  have loads := fragStep ownerLoad codeAt_NAT_F18a4 (s := u) rfl (by
    ev [u, ownerLoad.res, glA.res, h18, h5, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let v := ownerLoad.res.toState u
  have sh := blk glH (by decide) (s := v) (by ev [v,u,ownerLoad.res,glA.res]; decide) trivial
  let z := glH.res.toState v
  have tail := blk glTail (by decide) (s := z) rfl trivial
  have fz : Fr callerClob [] v z := frR rfl rfl _
  have fa : Fr callerClob [] s u := frR rfl rfl _
  have fb : Fr callerClob [] u v := frR rfl rfl _
  refine ⟨_, ((sa.trans loads).trans sh).trans tail, rfl, rfl, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ((fa.trans fb).trans fz).trans (frR rfl rfl _)⟩
  · have d : BitVec.ofNat 64 r <<< 12 + 1024#64 = BitVec.ofNat 64 (4*256) ||| BitVec.ofNat 64 r <<< 12 := by
      clear * - hr; revert r; decide +kernel
    ev [glTail.res,z,glH.res,v,ownerLoad.res,u,glA.res,h8,h24,hz,d]; exact hdr (d := 0) (k := 4) (j := x) (by decide) (by omega) (by omega) (by decide)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u,glA.res,h20]
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact ha.w0 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact ha.w1 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact ha.w2 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact hb.w0 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact hb.w1 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact hb.w2 (by omega)

/-- Write one leaf and increment the index. Both guard and ordinary leaves use this block. -/
theorem leafStore_run {x : Nat} {nd : Node} {R : Word} (hpc : s.pc = pcO 168) (hx : x < 16)
    (h : NodeRegs s .x10 .x11 .x12 nd) (h24 : s.getReg .x27 = BitVec.ofNat 64 x)
    (h5 : s.getReg .x5 = 0x5c000#64) (hR : s.getReg .x1 &&& ~~~1#64 = R) :
    ∃ t, Steps emuSignImage s 7 7 t ∧ t.pc = R ∧ t.getReg .x27 = BitVec.ofNat 64 (x + 1) ∧
      Nd t (0x5c200 + 32 * x) nd ∧ Fr (.x27 :: callerClob) [(0x5c200 + 32*x, 0x5c200 + 32*x+24)] s t := by
  have hm := store3 (s := s) (t := ownerStore.res.toState s) (a := 0x5c200 + 32 * x) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h5, h24, shl_nat, bv_ofNat_add]; congr 1; omega) (by ev [h5, h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h5, h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨ownerStore.res.toState s, blk ownerStore (by decide) hpc ?_, hR, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [ownerStore.res, h5, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [ownerStore.res,h24,bv_ofNat_add]

/-- Store the leaf and close the loop. -/
theorem glC_run {x n : Nat} {nd : Node} (hpc : s.pc = pcO 162) (hx : x < 16) (hn : n ≤ 16) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h24 : s.getReg .x27 = BitVec.ofNat 64 x) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) (hz : s.getReg .x24 = 0#64) :
    ∃ t, Steps emuSignImage s 11 11 t ∧ t.pc = (if x + 1 < n then pcO 80 else pcO 92) ∧ t.getReg .x27 = BitVec.ofNat 64 (x + 1) ∧
      Nd t (0x5c200 + 32 * x) nd ∧ Fr (.x27 :: callerClob) [(0x5c200 + 32 * x, 0x5c200 + 32 * x + 24)] s t := by
  have sa := blk glEnter (by decide) hpc trivial
  have fa : Fr (.x27 :: callerClob) [(0x5c200 + 32*x, 0x5c200 + 32*x+24)] s (glEnter.res.toState s) := frR rfl rfl _
  obtain ⟨u,su,pu,u24,nu,fu⟩ := leafStore_run (s := glEnter.res.toState s) (nd := nd) (R := pcO 164)
    rfl hx ⟨h.1,h.2.1,h.2.2⟩ h24 rfl (by ev [glEnter.res]; decide)
  have gate := blk pGate (by decide) pu trivial
  let z := pGate.res.toState u
  have uz := (fu.1 .x24 (by decide)).trans ((fa.1 .x24 (by decide)).trans hz)
  have s2 := blk glExit (by decide) (s := z) (by ev [z,pGate.res,uz,beq_iff_eq,if_true] <;> rfl) trivial
  have fg : Fr (.x27 :: callerClob) [(0x5c200 + 32*x,0x5c200 + 32*x+24)] u z := frR rfl rfl _
  have u25 := (fu.1 .x25 (by decide)).trans h25
  refine ⟨_, ((sa.trans su).trans gate).trans s2, ?_, u24, ⟨nu.1,nu.2.1,nu.2.2⟩,
    ((fa.trans fu).trans fg).trans (frR rfl rfl _)⟩
  ev [glExit.res, z,pGate.res,u24, u25, ult_nat (show x+1 < 2^64 by omega) (show n < 2^64 by omega), decide_eq_true_eq]
  rfl

abbrev curR : Nat × Nat := (0x5c200, 0x5c400)

theorem gl_loop {r ow L pos src bc : Nat} {tops : List (Node × Node)} (hpc : s.pc = pcO 80) (hr : r = 0) (hL : L ≤ 4)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 bc) (h24 : s.getReg .x27 = BitVec.ofNat 64 0) (h25 : s.getReg .x25 = BitVec.ofNat 64 (2 ^ L)) (hz : s.getReg .x24 = 0#64)
    (hs8 : src % 8 = 0) (hs : src + 64 * (bc + 16) ≤ 0x1000000) (hlo : 0x5c400 ≤ src) (hch : ∀ x < 2 ^ L, child r ow x = bc + x)
    (ht : ∀ x < 2 ^ L, Nd s (src + 64 * (bc + x)) (tops.getD (bc + x) 0).1 ∧ Nd s (src + 64 * (bc + x) + 32) (tops.getD (bc + x) 0).2) :
    Run s (seqM (fun x => do
        let t := tops.getD (child r ow x) 0
        let ans ← hQuery (wireBgsMerge pos r ow x t.1 t.2)
        pure (chainNodeOf ans, (0 : Node))) (2 ^ L) 0) (2 ^ L * 70) (2 ^ L * 1)
      fun t as => as.length = 2 ^ L ∧ t.pc = pcO 92 ∧ Fr (.x27 :: callerClob) [hbR, curR] s t ∧ Arr t 0x5c200 (2 ^ L) fun j => (as.getD j 0).1 := by
  have hL16 : 2 ^ L ≤ 16 := Nat.pow_le_pow_right (by decide) hL
  have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ L then pcO 80 else pcO 92) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) [hbR, curR] s u ∧ Arr u 0x5c200 i fun j => (as.getD j 0).1) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, hf, harr⟩
    rw [if_pos hi] at hupc
    have hm : MemEqOutside [hbR, curR] s u := hf.2
    have hfr : ∀ a, 0x5c400 ≤ a → ∀ r ∈ [hbR, curR], a + 24 ≤ r.1 ∨ r.2 ≤ a := by
      intro a ha r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> right <;> simp only <;> omega
    obtain ⟨v, sv, pv, v5, fv⟩ := gl_dispatch hupc (by omega) ((hf.1 _ (by decide)).trans h8) ((hf.1 _ (by decide)).trans h23) hu24
    rw [if_pos (by omega)] at pv
    have fw := fv
    have hm' := hm.trans (fw.weaken (cl' := callerClob) (fun _ h => h) (by simp [Sub])).2
    obtain ⟨t1, sa, p1, ra1, a1, b1, c1, d1, fa⟩ := glA_run (s := v) pv (by omega) (by omega)
      ((fw.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h8)) ((fw.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h18))
      ((fw.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h20)) v5 ((fw.1 _ (by decide)).trans hu24) ((fw.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans hz)) hs8 (by omega)
      ((ht i hi).1.frame hm' (by omega) (hfr _ (by omega))) ((ht i hi).2.frame hm' (by omega) (hfr _ (by omega)))
    have s1 : Steps emuSignImage u 21 21 t1 := sv.trans sa
    have f1 := fw.trans fa
    simp only [hch i hi]
    refine (Run.steps s1 le_rfl (Run.bind (mergeCall p1 (R := pcO 160) (by rw [ra1]; decide) _ _ _ _ _ _ _ a1 b1 c1 d1) (K' := 1 + 1 + 15 + 11) (B' := 0)
      fun t2 x h2 => ?_)).mono (by omega) le_rfl fun _ _ h => h
    obtain ⟨p2, o2, xp, f2⟩ := h2
    have s3 := blk glB (by decide) p2 trivial
    have f3 : Fr callerClob [] t2 (glB.res.toState t2) := frR rfl rfl _
    obtain ⟨t4, s4, p4, n4, f4⟩ := c1Call (s := glB.res.toState t2) (R := pcO 162) (x := x) rfl (by ev [glB.res]; decide) rfl xp (fun i hi => (f3.2 _ (by simp)).trans (o2 i hi))
    have f14 : Fr callerClob [hbR] u t4 := by
      refine (((f1.weaken (fun _ h => h) ?_).trans f2).trans (f3.weaken (fun _ h => h) ?_)).trans (f4.weaken (fun _ h => h) ?_) <;> simp [Sub]
    obtain ⟨t5, s5, p5, q5, n5, f5⟩ := glC_run p4 (n := 2 ^ L) (by omega) hL16 n4 ((f14.1 _ (by decide)).trans hu24)
      ((f14.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h25)) ((f14.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans hz))
    have f15 : Fr (.x27 :: callerClob) [hbR, (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u t5 :=
      (f14.weaken (by decide) (by simp [Sub])).trans (f5.weaken (fun _ h => h) (by simp [Sub]))
    refine (Run.steps s3 (by decide) (Run.steps s4 (by decide) (Run.steps s5 le_rfl (Run.ret ⟨p5, q5, hf.trans (f15.weaken (fun _ h => h) ?_), ?_⟩)))).mono (by decide) le_rfl fun _ _ h => h
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨hbR, by simp, le_rfl, le_rfl⟩
      · exact ⟨curR, by simp, by simp, by simp only; omega⟩
    · exact harr.push hl (by omega) n5 f15.2 fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4⟩
    exact ⟨hl, by simpa using h1, h3, h4⟩


/-- Read one leaf of rounds 1..13 from the row, before the common store. -/
theorem lookup_run {r ow bc x : Nat} {n : Node} (hr : r < 14) (hm : 1 ≤ r) (how : ow < 512)
    (ht : bc + x < 512) (hpc : s.pc = pcO 80) (h8 : s.getReg .x8 = BitVec.ofNat 64 r)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 ow) (h23 : s.getReg .x23 = BitVec.ofNat 64 bc)
    (h24 : s.getReg .x27 = BitVec.ofNat 64 x)
    (mem : Nd s (0xb0000 + 256 * (bc + x + (if r = 1 then 512 * (ow / 256) else 0)) + 32 * smLaneAt r ow) n) :
    ∃ t k, k ≤ 21 ∧ Steps emuSignImage s k k t ∧ t.pc = pcO 162 ∧ NodeRegs t .x10 .x11 .x12 n ∧ Fr callerClob [] s t := by
  obtain ⟨u, su, pu, u5, fu⟩ := gl_dispatch hpc hr h8 h23 h24
  rw [if_neg (by omega)] at pu
  obtain ⟨v, k, hk, sv, pv, v5, v6, fv⟩ := row_addr hm hr how pu ((fu.1 _ (by decide)).trans h8)
    ((fu.1 _ (by decide)).trans h9) u5 ht
  have hl : smLaneAt r ow < 8 := by unfold smLaneAt smLane; split <;> omega
  have hg : bc + x + (if r = 1 then 512 * (ow / 256) else 0) < 1024 := by split <;> omega
  have fv' : Fr callerClob [] s v := fu.trans fv
  have a := mem.frame fv'.2 (by omega) (by simp)
  have st := symRun_sound glLoads (CodeAt.sub codeAt_NAT_glLoads 1 8 (by decide)) v pv (by
    ev [glLoads.res, v5, v6, shl_nat, bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega))
  refine ⟨_, 2 + k + 8, by omega, (su.trans sv).trans st, rfl, ⟨?_,?_,?_⟩, fv'.trans (frR rfl rfl _)⟩
  all_goals ev [glLoads.res, v5, v6, shl_nat, bv_ofNat_add]
  exact a.w0 (by omega)
  exact a.w1 (by omega)
  exact a.w2 (by omega)

theorem lookup_loop {r ow bc U : Nat} {mg : List (List Node)} (hr : r < 14) (hm : 1 ≤ r) (how : ow < 512)
    (hlen : mg.length = smGroups U r) (hown : ow < nOwners U r) (hu : U = 16 ∨ U = 32 ∨ U = 64)
    (hch : ∀ x < 2 ^ roundL r, child r ow x = bc + x) (row : RowAt s r mg)
    (hpc : s.pc = pcO 80) (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h9 : s.getReg .x9 = BitVec.ofNat 64 ow)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 bc) (h24 : s.getReg .x27 = 0#64)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (2 ^ roundL r)) (hz : s.getReg .x24 = 0#64) :
    Run s (pure ((List.range (2 ^ roundL r)).map fun x => ((mg.getD (smGroup r ow x) []).getD (smLaneAt r ow) 0, (0 : Node))))
      (2 ^ roundL r * 70) 0 fun t as => as.length = 2 ^ roundL r ∧ t.pc = pcO 92 ∧
        Fr (.x27 :: callerClob) [hbR, curR] s t ∧ Arr t 0x5c200 (2 ^ roundL r) fun j => (as.getD j 0).1 := by
  let N := 2 ^ roundL r
  let f := fun x => (mg.getD (smGroup r ow x) []).getD (smLaneAt r ow) 0
  have hn : N = 8 ∨ N = 16 := by unfold N roundL; split_ifs <;> decide
  have loop : ∀ i ≤ N, ∃ t k, k ≤ i * 32 ∧ Steps emuSignImage s k k t ∧ t.pc = (if i < N then pcO 80 else pcO 92) ∧
      t.getReg .x27 = BitVec.ofNat 64 i ∧ Fr (.x27 :: callerClob) [hbR, curR] s t ∧ Arr t 0x5c200 i f := by
    intro i
    induction i with
    | zero => intro _; exact ⟨s, 0, Nat.zero_le _, Steps.refl s, by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, k, hk, su, pu, u24, fu, au⟩ := ih (by omega)
      rw [if_pos (by omega)] at pu
      have hi' : i < N := hi
      have hc : child r ow i < 512 := Nat.mod_lt _ (by decide)
      have ht : bc + i < 512 := by rw [← hch i hi']; exact hc
      have hg : smGroup r ow i = bc + i + (if r = 1 then 512 * (ow / 256) else 0) := by
        unfold smGroup; rw [hch i hi']
      have hgl : smGroup r ow i < mg.length := by
        rw [hlen]
        by_cases he : r = 1
        · subst r
          exact (round1_lookup hu hown (show i < 16 by have h := hi'; simp [N, roundL] at h; omega)).1
        · have : smGroups U r = 512 := by unfold smGroups; rw [if_neg he, if_pos ⟨by omega, hr⟩]
          rw [this, hg, if_neg he]; omega
      have hl : smLaneAt r ow < 8 := by unfold smLaneAt smLane; split <;> omega
      have hG : smGroup r ow i < 1024 := by rw [hg]; split <;> omega
      have a := (nd_iff.mp (row hm hr _ hgl _ hl)).frame fu.2 (by omega) (by simp [hbR, curR]; omega)
      have mem : Nd u (0xb0000 + 256 * (bc + i + (if r = 1 then 512 * (ow / 256) else 0)) + 32 * smLaneAt r ow) (f i) := by
        rw [← hg]; exact a
      obtain ⟨v, kv, hkv, sv, pv, nv, fv⟩ := lookup_run hr hm how ht pu ((fu.1 _ (by decide)).trans h8)
        ((fu.1 _ (by decide)).trans h9) ((fu.1 _ (by decide)).trans h23) u24 mem
      obtain ⟨w, sw, pw, w24, nw, fw⟩ := glC_run (x := i) (n := N) pv (by omega) (by omega) nv
        ((fv.1 _ (by decide)).trans u24) ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans h25)) ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans hz))
      have fuw := (fv.weaken (by decide) (by simp [Sub])).trans fw
      refine ⟨w, k + kv + 11, by omega, (su.trans sv).trans sw, pw, w24, fu.trans (fuw.weaken (fun _ h => h) ?_), ?_⟩
      · intro a ha; rw [List.mem_singleton] at ha; subst a
        exact ⟨curR, by simp, by simp, by simp only; omega⟩
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
        · exact (au j h).frame fuw.2 (by omega) (by simp; omega)
        · exact nw
  obtain ⟨u, k, hk, su, pu, _, fu, arr⟩ := loop N le_rfl
  rw [if_neg (lt_irrefl _)] at pu
  refine (Run.steps su le_rfl (Run.ret (P := fun t (as : List (Node × Node)) => as.length = N ∧ t.pc = pcO 92 ∧
    Fr (.x27 :: callerClob) [hbR, curR] s t ∧ Arr t 0x5c200 N fun j => (as.getD j 0).1)
    (a := (List.range N).map fun x => (f x, 0)) ⟨by simp, pu, fu, ?_⟩)).mono (by change k + 0 ≤ N * 70; omega) le_rfl fun _ _ h => h
  intro j hj
  dsimp only
  rw [← List.getElem_eq_getD (h := by simp [hj]), List.getElem_map, List.getElem_range]
  exact arr j hj

end ShrincsGolfCandidate.S2769.Machine.FtsOwn
