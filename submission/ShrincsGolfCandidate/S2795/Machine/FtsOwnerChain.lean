import ShrincsGolfCandidate.S2795.Machine.FtsOwnerCalls

/-! # `bgs_build_owner`: the chains of one level, with the saved edge of the opened owner -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

/-! ### What stays fixed -/

/-- One call: round, owner, position, free stack bytes, output address, opened leaf and digits, and whether the owner is the opened one. -/
structure Own where
  (r ow pos F dst lf : Nat) (act : Bool) (ds : List Nat)

structure Own.Ok (o : Own) : Prop where
  r : o.r < 15
  F8 : o.F % 8 = 0
  F0 : 0x200000 ≤ o.F
  F1 : o.F + 144 ≤ 0xfffb20
  d8 : o.dst % 8 = 0
  d0 : 0xa0000 ≤ o.dst
  d1 : o.dst + (if o.r = 0 then 32 else 64) ≤ 0xb0000
  lf : o.lf < 2 ^ roundL o.r
  ds : ∀ d, o.ds.getD d 0 ≤ cap o.r d

/-- Row of the round table. -/
def rowW (r : Nat) : BitVec 64 := roWords.getD (84 + r) 0

theorem row_facts : ∀ r < 15, (∀ d < roundL r, (extractByte (rowW r) d).zeroExtend 64 = BitVec.ofNat 64 (cap r d)) ∧
    (r ≠ 14 → (extractByte (rowW r) 4).zeroExtend 64 = BitVec.ofNat 64 (roundL r)) ∧
    (extractByte (rowW r) 7).zeroExtend 64 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := by decide +kernel

theorem shape : ∀ r < 15, roundL r ≤ 4 ∧ 2 ≤ roundL r ∧ (r = 14 → roundL r = 2) ∧ 1 + ftsEdgeOff r + roundL r ≤ 47 ∧ ∀ d < 4, cap r d ≤ 14 ∨ r = 14 ∧ d = 2 := by
  decide +kernel

structure Ctx (o : Own) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 o.F
  x8 : s.getReg .x8 = BitVec.ofNat 64 o.r
  x19 : s.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1
  x20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (roundL o.r)
  out : s.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst
  rowP : s.getMem (BitVec.ofNat 64 (o.F + 112)) = BitVec.ofNat 64 (0xfffdc0 + 8 * o.r)
  row : s.getMem (BitVec.ofNat 64 (0xfffdc0 + 8 * o.r)) = rowW o.r
  dig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)
  uLog : s.getMem 0x1118#64 = BitVec.ofNat 64 (4 + posSh o.pos)

/-- Registers that the climb changes. -/
def cClob : List Reg := callerClob ++ [.x22, .x23, .x24, .x25, .x26, .x27]
/-- Everything that the climb may write. -/
def cWr (o : Own) : List (Nat × Nat) := [(0x1000, 0x1060), (0x2000, 0x2600), (0x4500, 0x4540), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (o.F + 120, o.F + 144)]

theorem Ctx.frame {o : Own} (ok : o.Ok) (h : Ctx o s) {cl : List Reg} {rs : List (Nat × Nat)} (hf : Fr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cClob) (hr : Sub rs (cWr o)) : Ctx o t := by
  have hf := hf.weaken hc hr
  have h1 := ok.r; have h2 := ok.F0; have h3 := ok.F1
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have key : ∀ a, a + 8 ≤ 0x1000000 → (0x1060 ≤ a ∧ a < 0x2000 ∨ 0x200000 ≤ a ∧ (a < o.F + 120 ∨ o.F + 144 ≤ a)) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat hf.2 (by omega) fun r hr => by
    simp only [cWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  exact ⟨(hf.1 _ (by decide)).trans h.x2, (hf.1 _ (by decide)).trans h.x8, (hf.1 _ (by decide)).trans h.x19, (hf.1 _ (by decide)).trans h.x20,
    (hf.1 _ (by decide)).trans h.x21, (key _ (by omega) (by omega)).trans h.out, (key _ (by omega) (by omega)).trans h.rowP,
    (key _ (by omega) (by omega)).trans h.row, fun d hd => (key _ (by omega) (by omega)).trans (h.dig d hd),
    (key 0x1118 (by decide) (by omega)).trans h.uLog⟩

/-- Node whose chain is opened at level `d`. -/
def Own.sib (o : Own) (d : Nat) : Nat := o.lf / 2 ^ (roundL o.r - 1 - d) ^^^ 1
def Own.slot (o : Own) (d : Nat) : Nat := slotA (1 + ftsEdgeOff o.r + d)

theorem Own.Ok.slot_le {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : o.slot d % 8 = 0 ∧ 0x2000 ≤ o.slot d ∧ o.slot d + 32 ≤ 0x2600 := by
  have := (shape o.r ok.r).2.2.2.1
  unfold Own.slot slotA; omega

theorem Own.Ok.sib_lt {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : o.sib d < 2 ^ (d + 1) := by
  refine Nat.xor_lt_two_pow ?_ (Nat.one_lt_two_pow (by omega))
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show d + 1 + (roundL o.r - 1 - d) = roundL o.r by omega]
  exact ok.lf

theorem Own.Ok.cap_le {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : cap o.r d ≤ 14 ∧ ¬ (o.r = 14 ∧ d = 2) := by
  have h := shape o.r ok.r
  have h1 : ¬ (o.r = 14 ∧ d = 2) := by rintro ⟨h1, rfl⟩; have := h.2.2.1 h1; omega
  exact ⟨(h.2.2.2.2 d (by omega)).resolve_right h1, h1⟩

/-! ### One chain -/

bbo_block jA 153 14
bbo_block jB 167 13
bbo_block jC 180 15
bbo_block jD 195 1
bbo_block jE 196 5
bbo_block jF 201 9

/-- Load node `j` and compare `j` with the opened sibling. -/
theorem jA_run {o : Own} (ok : o.Ok) {d j : Nat} {nd : Node} (hpc : s.pc = pcO 153) (c : Ctx o s) (hd : d < roundL o.r) (hj : j < 16)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (hn : Nd s (0x5c200 + 32 * j) nd) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = (if BitVec.ofNat 64 j = s.getReg .x26 then pcO 167 else pcO 196) ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD o.r j d 0 0 ∧ Fr callerClob [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1
  refine ⟨jA.res.toState s, blk jA (by decide) hpc ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, frR rfl rfl _⟩
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [jA.res, h27]
    by_cases h : BitVec.ofNat 64 j = s.getReg .x26 <;> simp [h] <;> rfl
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w0 (by omega)
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w1 (by omega)
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w2 (by omega)
  · ev [jA.res, h27, h24, c.x8]; exact hdr' (k := 3) (j := j) (by decide) (by omega) (by omega) (by omega)

/-- First part of the opened chain. -/
theorem jB_run {o : Own} (ok : o.Ok) {d : Nat} {hd0 : BitVec 64} (hpc : s.pc = pcO 167) (c : Ctx o s) (hd : d < roundL o.r)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d)) (h13 : s.getReg .x13 = hd0) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 180 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (BitVec.ofNat 64 (o.F + 120)) = hd0 ∧ t.getMem (BitVec.ofNat 64 (o.F + 128)) = BitVec.ofNat 64 (o.ds.getD d 0) ∧
      t.getMem (BitVec.ofNat 64 (o.F + 136)) = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) ∧
      Fr [.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x17] [(o.F + 120, o.F + 144)] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8
  have hcl : roundL o.r ≤ (caps o.r).length := by unfold roundL caps; split_ifs <;> first | decide | omega
  have hc := ok.cap_le hd
  have hD : s.getMem (BitVec.ofNat 64 (d * 8 + 4672)) = BitVec.ofNat 64 (o.ds.getD d 0) := by
    rw [← c.dig d (by omega)]; congr 2; omega
  have hsub : BitVec.ofNat 64 (cap o.r d) - BitVec.ofNat 64 (o.ds.getD d 0) = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) := bv_ofNat_sub (ok.ds d) (by omega)
  have hm : ∀ x, (jB.res.toState s).getMem x = if x = BitVec.ofNat 64 (o.F + 136) then BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) else
      if x = BitVec.ofNat 64 (o.F + 128) then BitVec.ofNat 64 (o.ds.getD d 0) else if x = BitVec.ofNat 64 (o.F + 120) then hd0 else s.getMem x := fun x => by
    rw [Result.toState_getMem]
    ev [jB.res, memEval, c.x2, h24, h25, h13, shl_nat, bv_ofNat_add, hD, hsub]
  refine ⟨jB.res.toState s, blk jB (by decide) hpc ?_, rfl, rfl, c.x20, rfl, ?_, rfl, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun x hx => ?_⟩
  · ev [jB.res, c.x2, h24, shl_nat, bv_ofNat_add]
    refine ⟨av8 (by omega) (by omega), av8 (by omega) (by omega), ?_, av8 (by omega) (by omega), av8 (by omega) (by omega)⟩
    rw [Ne, ofNat_inj (by omega) (by omega)]; omega
  · ev [jB.res, h24, h25, shl_nat, bv_ofNat_add, hD, hsub]
  · rw [hm, if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_pos rfl]
  · rw [hm, if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_pos rfl]
  · rw [hm, if_pos rfl]
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, 120 ≤ k → k < 144 → x ≠ BitVec.ofNat 64 (o.F + k) := by
      rintro k hk hk' rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    rw [hm, if_neg (hn 136 (by omega) (by omega)), if_neg (hn 128 (by omega) (by omega)), if_neg (hn 120 (by omega) (by omega))]

/-- Save the edge, then the second part. -/
theorem jC_run {o : Own} (ok : o.Ok) {d e n : Nat} {hd0 : BitVec 64} {nd : Node} (hpc : s.pc = pcO 180) (c : Ctx o s) (hd : d < roundL o.r)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h : NodeRegs s .x10 .x11 .x12 nd) (m0 : s.getMem (BitVec.ofNat 64 (o.F + 120)) = hd0)
    (m1 : s.getMem (BitVec.ofNat 64 (o.F + 128)) = BitVec.ofNat 64 e) (m2 : s.getMem (BitVec.ofNat 64 (o.F + 136)) = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 195 ∧ t.getReg .x13 = hd0 ∧
      t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧ t.getReg .x15 = BitVec.ofNat 64 n ∧ t.getReg .x16 = BitVec.ofNat 64 e ∧ t.getReg .x17 = 0#64 ∧
      Nd t (o.slot d) nd ∧ Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [(o.slot d, o.slot d + 24)] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8; have h6 := ok.slot_le hd
  have hb : UnOp.eval (.ld .bu 7) (rowW o.r) = BitVec.ofNat 64 (1 + ftsEdgeOff o.r) := (row_facts o.r ok.r).2.2
  have hS : (1 + ftsEdgeOff o.r + d) * 32 + 0x2000 = o.slot d := by unfold Own.slot slotA; omega
  have hm := store3 (s := s) (t := jC.res.toState s) (a := o.slot d) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1) (by ev [c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨jC.res.toState s, blk jC (by decide) hpc ?_, rfl, rfl, ?_, c.x20, ?_, ?_, rfl, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [jC.res, c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | exact av8 (by omega) (by omega) | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega) | exact av1 (by omega) | omega
  · ev [jC.res, c.x2, bv_ofNat_add, m0]
  · ev [jC.res, c.x2, bv_ofNat_add, m2]
  · ev [jC.res, c.x2, bv_ofNat_add, m1]

/-- Whole chain. -/
theorem jE_run {o : Own} {cp : Nat} (hpc : s.pc = pcO 196) (c : Ctx o s) (h25 : s.getReg .x25 = BitVec.ofNat 64 cp) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 201 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 cp ∧ t.getReg .x17 = 0#64 ∧ Fr [.x1, .x14, .x15, .x16, .x17] [] s t :=
  ⟨jE.res.toState s, blk jE (by decide) hpc trivial, rfl, rfl, c.x20, rfl, h25, rfl, frR rfl rfl _⟩

/-- Store the end of chain `j` and close the loop. -/
theorem jF_run {j n : Nat} {nd : Node} (hpc : s.pc = pcO 201) (hj : j < 16) (hn : n ≤ 16) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (h22 : s.getReg .x22 = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = (if j + 1 < n then pcO 153 else pcO 210) ∧ t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c400 + 32 * j) nd ∧ Fr (.x27 :: callerClob) [(0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s t := by
  have hm := store3 (s := s) (t := jF.res.toState s) (a := 0x5c400 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h27, shl_nat, bv_ofNat_add]; congr 1; omega) (by ev [h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h27, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨jF.res.toState s, blk jF (by decide) hpc ?_, ?_, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [jF.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [jF.res, h27, h22, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [jF.res, h27, bv_ofNat_add]

/-- What one chain may write besides its end. -/
def edR (o : Own) (d : Nat) : List (Nat × Nat) := [hbR, (o.F + 120, o.F + 144), if o.act then (o.slot d, o.slot d + 24) else hbR]

/-- Chain `j` of level `d`, up to the store of its end. -/
theorem chain_one {o : Own} (ok : o.Ok) {d j : Nat} {nd : Node} (hpc : s.pc = pcO 153) (c : Ctx o s) (hd : d < roundL o.r) (hj : j < 16)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d))
    (h26 : s.getReg .x26 = if o.act then BitVec.ofNat 64 (o.sib d) else -1) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (hn : Nd s (0x5c200 + 32 * j) nd) :
    Run s (ftsChainSaveM o.pos o.r o.ow d j (o.ds.getD d 0) nd) (96 + 21 * cap o.r d) (cap o.r d) fun t b =>
      t.pc = pcO 201 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧ Fr callerClob (if o.act ∧ j = o.sib d then edR o d else [hbR]) s t ∧
        (o.act → j = o.sib d → Nd t (o.slot d) b.2) := by
  obtain ⟨t1, s1, p1, n1, a1, f1⟩ := jA_run ok hpc c hd hj h24 h27 hn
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
    obtain ⟨t2, s2, p2, ra2, a2, b2, d2, e2, m0, m1, m2, f2⟩ := jB_run ok p1 c1 hd ((f1.1 _ (by decide)).trans h24) ((f1.1 _ (by decide)).trans h25) a1
    have f2' : Fr callerClob (edR o d) t1 t2 := f2.weaken (by decide) (by simp [Sub, edR])
    have c2 : Ctx o t2 := c1.frame ok f2 (by decide) (by simp [Sub, cWr])
    have n2 : NodeRegs t2 .x10 .x11 .x12 nd := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_pos hopen]
    unfold ftsChainSaveM
    have hds := ok.ds d
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind (chainCall p2 (R := pcO 180) (by rw [ra2]; decide) o.pos o.r o.ow d j 0 _ nd (by omega) n2
      ((f2.1 _ (by decide)).trans a1) a2 b2 d2 (by rw [if_neg hcap.2]; exact e2)) (K' := 15 + (26 + 21 * o.ds.getD d 0 + (1 + 0))) (B' := o.ds.getD d 0 + 0) fun t3 mid h3 => ?_))).mono
      (by omega) (by omega) fun _ _ h => h
    obtain ⟨p3, n3, f3⟩ := h3
    have c3 : Ctx o t3 := c2.frame ok f3 (by decide) sbh
    have hk : ∀ k, 120 ≤ k → k < 144 → t3.getMem (BitVec.ofNat 64 (o.F + k)) = t2.getMem (BitVec.ofNat 64 (o.F + k)) := fun k _ _ => mem_nat f3.2 (by omega) (by
      simp only [List.mem_singleton, forall_eq]; omega)
    obtain ⟨t4, s4, p4, ra4, a4, b4, d4, e4, g4, N4, f4⟩ := jC_run ok p3 c3 hd (by rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h24) n3
      ((hk 120 (by omega) (by omega)).trans m0) ((hk 128 (by omega) (by omega)).trans m1) ((hk 136 (by omega) (by omega)).trans m2)
    have n4 : NodeRegs t4 .x10 .x11 .x12 mid := ⟨(f4.1 _ (by decide)).trans n3.1, (f4.1 _ (by decide)).trans n3.2.1, (f4.1 _ (by decide)).trans n3.2.2⟩
    refine Run.steps s4 le_rfl (Run.bind (chainCall p4 (R := pcO 195) (by rw [ra4]; decide) o.pos o.r o.ow d j _ _ mid (by omega) n4 a4 b4 d4 e4
      (by rw [if_neg hcap.2]; exact g4)) fun t5 fin h5 => ?_)
    obtain ⟨p5, n5, f5⟩ := h5
    have s6 := blk jD (by decide) p5 trivial
    have f6 : Fr callerClob (edR o d) t5 (jD.res.toState t5) := frR rfl rfl _
    have hb : Sub [hbR] (edR o d) := by simp [Sub, edR]
    have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
    refine Run.steps s6 (by decide) (Run.ret ⟨rfl, n5, ((((f1.weaken hid (by simp [Sub])).trans f2').trans (f3.weaken hid hb)).trans
      (f4.weaken (by decide) (by simp [Sub, edR, hopen.1]))).trans ((f5.weaken hid hb).trans f6), fun _ _ => ?_⟩)
    exact (N4.frame f5.2 (by omega) (by simp only [List.mem_singleton, forall_eq]; omega)).frame (frR rfl rfl [] : Fr callerClob [] t5 (jD.res.toState t5)).2 (by omega) (by simp)
  · rw [if_neg (fun h => hopen (hiff.mp h))] at p1
    obtain ⟨t2, s2, p2, ra2, a2, b2, d2, e2, f2⟩ := jE_run p1 c1 ((f1.1 _ (by decide)).trans h25)
    have n2 : NodeRegs t2 .x10 .x11 .x12 nd := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_neg hopen]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (chain_full (ok.ds d) (chainCall p2 (R := pcO 201) (by rw [ra2]; decide) o.pos o.r o.ow d j 0 _ nd (by omega) n2
      ((f2.1 _ (by decide)).trans a1) a2 b2 d2 (by rw [if_neg hcap.2]; exact e2))))).mono (by omega) le_rfl ?_
    rintro t ⟨b, m⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, ((f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans h3, fun h h' => absurd ⟨h, h'⟩ hopen⟩

end ShrincsGolfCandidate.S2795.Machine.FtsOwn
