import ShrincsGolfCandidate.Match.Machine.SmAll

section -- FtsVerClimb
/-! # `bgs_verify`: one level of an owner tree, and the climb -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

abbrev cut (off n : Nat) : List (BitVec 32) := (CODE_bgs_verify.drop off).take n
shrincs_block c1   := symRun {} (cut 75 1)  0x1690#64 8
shrincs_block c2   := symRun {} (cut 77 3)  0x1698#64 16
shrincs_block c3   := symRun {} (cut 80 1)  0x16a4#64 8
shrincs_block c4a  := symRun {} (cut 81 5)  0x16a8#64 16
shrincs_block c4b  := symRun {} (cut 86 6)  0x16bc#64 16
shrincs_block c5   := symRun {} (cut 92 8)  0x16d4#64 16
shrincs_block c7   := symRun {} (cut 100 2) 0x16f4#64 8
shrincs_block c8   := symRun {} (cut 102 1) 0x16fc#64 8
shrincs_block c10  := symRun {} (cut 103 10) 0x1700#64 16
shrincs_block c10n := symRun {} (cut 113 3) 0x1728#64 8
shrincs_block c10j := symRun {} (cut 116 2) 0x1734#64 8
shrincs_block c11  := symRun {} (cut 118 3) 0x173c#64 8
shrincs_block c15b := symRun {} (cut 121 2) 0x1748#64 8

/-- Head of `bgs_lv_loop`, level `d`. -/
structure Hd (e : Env gd p) (r d idx : Nat) (cur : Node) (s : MachineState) : Prop where
  lv : Lv e r s
  pc : s.pc = 0x1690#64
  x26 : s.getReg .x26 = BitVec.ofNat 64 d
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x10 .x11 .x12 cur

/-- Registers of one level after its set-up. -/
structure Mid (e : Env gd p) (r d idx : Nat) (s : MachineState) : Prop where
  lv : Lv e r s
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  x26 : s.getReg .x26 = BitVec.ofNat 64 d
  x27 : s.getReg .x27 = BitVec.ofNat 64 (CodeW.cap r d)

theorem Mid.step {e : Env gd p} {r d idx : Nat} {s t : MachineState} (h : Mid e r d idx s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside vfHashBufRange s t) (hc : ∀ r ∈ [Reg.x8, .x9, .x24, .x21, .x25, .x23, .x26, .x27], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ allClob := by decide) : Mid e r d idx t where
  lv := h.lv.step hr hm (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x23 := (hr _ (hc _ (by simp))).trans h.x23
  x26 := (hr _ (hc _ (by simp))).trans h.x26
  x27 := (hr _ (hc _ (by simp))).trans h.x27

theorem byteAt (s : MachineState) (a b : Nat) (h8 : a % 8 = 0) (hb : b < 8) (ha : a + 8 < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (a + b)) = extractByte (s.getMem (BitVec.ofNat 64 a)) b := by
  have e := bv_ofNat_toNat_of_lt (n := a) (by omega)
  have h := getByte_aligned_eq s (BitVec.ofNat 64 a) (by rw [e]; exact h8) 0 b hb (by rw [e]; omega)
  rw [e, Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h
  exact h

private theorem order_xor1 (idx : Nat) (a b : Node) : order (idx ^^^ 1) b a = order idx a b := by
  unfold order
  have htb := Nat.testBit_xor idx 1 0
  simp only [Nat.testBit_zero] at htb
  rcases Nat.mod_two_eq_zero_or_one idx with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (idx ^^^ 1) with h' | h' <;>
    simp [h, h'] at htb ⊢

private theorem div2_xor1 (idx : Nat) : (idx ^^^ 1) / 2 = idx / 2 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor]
  have : (1 : Nat).testBit (i + 1) = false := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero i))]; rfl
  rw [this, Bool.xor_false]

/-- Chain of the current node. -/
theorem lvlA {e : Env gd p} {r d idx : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 4096) :
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d idx 0 (CodeW.cap r d) cur) (5 + (33 + 23 * CodeW.cap r d)) (CodeW.cap r d) (fun t a =>
      Mid e r d idx t ∧ t.pc = 0x16a4#64 ∧ NodeRegs t .x10 .x11 .x12 a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le r hr d (by omega)
  have st1 := blk 75 1 c1 rfl (by decide) s h.pc (by simp [Result.obligs, c1.res, Oblig.all])
  set u := c1.res.toState s with hu
  have ur : RegsPreserved [.x5] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (RO_RND + 8 * r + d) := by
    simp only [hu, Result.toState_getReg, c1.res, RegFile.get, E.eval, BinOp.eval, h.lv.x25, h.x26, bv_ofNat_add]
  have hf : fetch verifyImage u = some (.base (.LBU .x27 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_bgs_verify 76 _ rfl u rfl]; rfl
  have e5 : u.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (RO_RND + 8 * r + d) := by rw [u5]; exact BitVec.add_zero _
  have st2 := Steps.of_lbu hf (by
    rw [e5]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND MEMORY_BYTES; omega) (Nat.mod_one _))
  set v := (u.setReg .x27 ((u.getByte (u.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hv
  have vr : RegsPreserved [.x27] u v := fun r hr => by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; simp))]
  have vm : ∀ a, v.getMem a = u.getMem a := fun a => by rw [hv, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have v27 : v.getReg .x27 = BitVec.ofNat 64 (CodeW.cap r d) := by
    have hb := byteAt u (RO_RND + 8 * r) d (by unfold RO_RND; omega) (by omega) (by unfold RO_RND; omega)
    rw [um, h.lv.toFr.rndW hr] at hb
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), e5, hb]
    exact rnd_cap r hr d hd
  have hMv : Mid e r d idx v := by
    have r1 : RegsPreserved [.x5, .x27] s v := ur.trans vr (by decide) (by decide)
    exact ⟨h.lv.step r1 (memAll fun a => (vm a).trans (um a)) (by decide), (r1 _ (by decide)).trans h.x23,
      (r1 _ (by decide)).trans h.x26, v27⟩
  have hnv : NodeRegs v .x10 .x11 .x12 cur :=
    ⟨((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.1, ((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.2.1,
      ((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.2.2⟩
  have vpc : v.pc = 0x1698#64 := rfl
  clear_value v
  have st3 := blk 77 3 c2 rfl (by decide) v vpc (by simp [Result.obligs, c2.res, Oblig.all])
  set w := c2.res.toState v with hw
  have wr : RegsPreserved [.x1, .x15, .x16] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wpc : w.pc = VF_PC_vf_bgs_ch := rfl
  have w1 : w.getReg .x1 = 0x16a4#64 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have w10 : w.getReg .x10 = nodeLo0 cur := (wr .x10 (by decide)).trans hnv.1
  have w11 : w.getReg .x11 = nodeLo1 cur := (wr .x11 (by decide)).trans hnv.2.1
  have w12 : w.getReg .x12 = BitVec.ofNat 64 (nodeHiBit cur) := (wr .x12 (by decide)).trans hnv.2.2
  have w15 : w.getReg .x15 = BitVec.ofNat 64 0 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have w16 := (show w.getReg .x16 = v.getReg .x27 by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]).trans v27
  have hMw : Mid e r d idx w := hMv.step wr (memAll wm) (by decide)
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  refine (Sim.steps ((st1.trans st2).trans st3) 5 (by decide) (by decide) (vf_bgs_ch_spec w wpc ((hMw.lv.gp .x3 (by decide)).trans e.hgp)
    hMw.lv.toFr.z48 hMw.lv.toFr.z56 gd.pos.nat r (gd.owner r) d idx 0 (CodeW.cap r d) (by omega) hi (by omega) hne cur (by omega)
    ⟨w10, w11, w12⟩ hMw.lv.x9 hMw.x23 hMw.x26 hMw.lv.x24 w15 w16)).mono le_rfl le_rfl ?_
  rintro t a ⟨h1, h2, h3, h4⟩
  exact ⟨hMw.step h3 h4 (by decide), by rw [h1, w1]; rfl, h2⟩

/-- Chain of the sent node (saves the first chain end in `x18..x20` via `vf_mv18`, loads sent node via `vf_ld3`, flips `x23` in place). -/
theorem lvlB {e : Env gd p} {r d idx : Nat} {a : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x16a4#64)
    (hn : NodeRegs s .x10 .x11 .x12 a) (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) :
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (CodeW.cap r d - (gd.ch.digits r).getD d 0) ((gd.ch.digits r).getD d 0)
        (p.chainLike (1 + ftsEdgeOff r + d))) (5 + (15 + (33 + 23 * (gd.ch.digits r).getD d 0))) ((gd.ch.digits r).getD d 0) (fun t b =>
      Mid e r d (idx ^^^ 1) t ∧ t.pc = 0x16d4#64 ∧ NodeRegs t .x10 .x11 .x12 b ∧ NodeRegs t .x18 .x19 .x20 a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le r hr d (by omega)
  have hdc : d < (S2795.caps r).length := lt_of_lt_of_le hd (roundL_caps r hr)
  have hdig := digit_le gd hr hdc
  have hedge := edge_le r hr d hd
  set dg := (gd.ch.digits r).getD d 0 with hdg
  have st1a := blk 80 1 c3 rfl (by decide) s hpc (by simp [Result.obligs, c3.res, Oblig.all])
  set u0 := c3.res.toState s with hu0
  have r0 : RegsPreserved [.x29] s u0 := resRegs rfl s
  have m0 : ∀ x, u0.getMem x = s.getMem x := resMem rfl s
  have u0_29 : u0.getReg .x29 = 0x16a8#64 := rfl
  have hMu0 : Mid e r d idx u0 := h.step r0 (memAll m0) (by decide)
  obtain ⟨u, st1b, upc, uN, r1, m1⟩ := vf_mv18_spec u0 rfl a ⟨(r0 _ (by decide)).trans hn.1, (r0 _ (by decide)).trans hn.2.1, (r0 _ (by decide)).trans hn.2.2⟩
  rw [u0_29] at upc
  have hMu : Mid e r d idx u := hMu0.step r1 (memAll m1) (by decide)
  have m2 := hMu.lv.toFr.rndW hr
  have m3 : (extractByte (roWords.getD (89 + r) 0) 7).zeroExtend 64 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := rnd_off r hr
  have aN : 8192#64 + (BitVec.ofNat 64 (1 + ftsEdgeOff r) + BitVec.ofNat 64 d) <<< 5 =
      BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) := by
    rw [bv_ofNat_add, bv_shl_ofNat_eq _ 5 (by decide) (by omega), show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add]
    congr 1; unfold slotA; omega
  have hA : slotA (1 + ftsEdgeOff r + d) % 8 = 0 ∧ slotA (1 + ftsEdgeOff r + d) < 0x4000 := by unfold slotA; omega
  have hob2a : c4a.res.obligs u := by
    simp only [Result.obligs, c4a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hMu.lv.x25, and_true]
    refine ⟨?_, ?_⟩
    · rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND; omega
    · rw [bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND MEMORY_BYTES; omega) (Nat.mod_one _)
  have st2a := blk 81 5 c4a rfl (by decide) u (upc.trans rfl) hob2a
  set v0 := c4a.res.toState u with hv0
  have rv0 : RegsPreserved [.x5, .x29] u v0 := resRegs rfl u
  have mv0 : ∀ a, v0.getMem a = u.getMem a := resMem rfl u
  have v0_29 : v0.getReg .x29 = 0x16bc#64 := rfl
  have v0_5 : v0.getReg .x5 = BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) := by
    simp only [hv0, Result.toState_getReg, c4a.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord,
      hMu.lv.x25, hMu.x26, hMu.lv.toFr.x2, m2, m3, BitVec.reduceToNat, Nat.reduceMod]
    exact aN
  have hacc0 : accessValid (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d))) 8 = true :=
    valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  have hacc8 : accessValid (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) + 8#64) 8 = true := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  have hacc16 : accessValid (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) + 16#64) 8 = true := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  obtain ⟨v1, st2b, v1pc, v1_10, v1_11, v1_12, rv1, mv1⟩ := vf_ld3_spec v0 rfl _ v0_5 hacc0 hacc8 hacc16
  rw [v0_29] at v1pc
  have hMv1 : Mid e r d idx v1 := (hMu.step rv0 (memAll mv0) (by decide)).step rv1 (memAll mv1) (by decide)
  have v1_3 : v1.getReg .x3 = 0x1000#64 := (hMv1.lv.gp .x3 (by decide)).trans e.hgp
  have aD : 0x1000#64 + (BitVec.ofNat 64 d) <<< 3 + 576#64 = ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, show (576#64 : Word) = BitVec.ofNat 64 576 from rfl, bv_ofNat_add,
      show ADDR_BGS_DIGS = BitVec.ofNat 64 0x1240 from rfl, bv_ofNat_add]; congr 1; omega
  have m4 := hMv1.lv.digs d hdc
  have hob2b : c4b.res.obligs v1 := by
    simp only [Result.obligs, c4b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hMv1.x26, v1_3,
      BitVec.reduceToNat, Nat.reduceMod, and_true]
    rw [aD, BitVec.ofNat_add_ofNat]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  have st2c := blk 86 6 c4b rfl (by decide) v1 (v1pc.trans rfl) hob2b
  set w := c4b.res.toState v1 with hw
  have wr : RegsPreserved [.x1, .x5, .x6, .x15, .x16, .x23] v1 w := resRegs rfl v1
  have wm : ∀ a, w.getMem a = v1.getMem a := resMem rfl v1
  have wpc : w.pc = VF_PC_vf_bgs_ch := rfl
  have w1 : w.getReg .x1 = 0x16d4#64 := by simp only [hw, Result.toState_getReg, c4b.res, RegFile.get, E.eval]
  have w23 : w.getReg .x23 = BitVec.ofNat 64 (idx ^^^ 1) := by
    simp only [hw, Result.toState_getReg, c4b.res, RegFile.get, E.eval, BinOp.eval, hMv1.x23]
    exact xor1 idx (by omega)
  have hMw : Mid e r d (idx ^^^ 1) w :=
    ⟨hMv1.lv.step wr (memAll wm) (by decide), w23, (wr _ (by decide)).trans hMv1.x26, (wr _ (by decide)).trans hMv1.x27⟩
  have wN : NodeRegs w .x18 .x19 .x20 a :=
    ⟨(wr _ (by decide)).trans ((rv1 _ (by decide)).trans ((rv0 _ (by decide)).trans uN.1)),
     (wr _ (by decide)).trans ((rv1 _ (by decide)).trans ((rv0 _ (by decide)).trans uN.2.1)),
     (wr _ (by decide)).trans ((rv1 _ (by decide)).trans ((rv0 _ (by decide)).trans uN.2.2))⟩
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  have hsig := e.sig.chains (1 + ftsEdgeOff r + d) hedge
  have hg : ∀ k ≤ 16, v0.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) + BitVec.ofNat 64 k) =
      e.s0.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) + BitVec.ofNat 64 k) := fun k hk => by
    rw [mv0, bv_ofNat_add, hMu.lv.toFr.get _ (by unfold slotA; omega)]
  refine (Sim.steps (st1a.trans st1b) 5 (by decide) (by decide) (Sim.steps ((st2a.trans st2b).trans st2c) 15 (by decide) (by decide)
    (vf_bgs_ch_spec w wpc ((hMw.lv.gp .x3 (by decide)).trans e.hgp) hMw.lv.toFr.z48 hMw.lv.toFr.z56
      gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (CodeW.cap r d - dg) dg (by omega)
      (Nat.xor_lt_two_pow (n := 12) hi (by decide)) (by omega) hne _ (by omega)
    ⟨?_, ?_, ?_⟩ hMw.lv.x9 hMw.x23 hMw.x26 hMw.lv.x24 ?_ ?_))).mono le_rfl le_rfl ?_
  · rw [wr .x10 (by decide), v1_10]; have := hg 0 (by omega); rw [BitVec.add_zero] at this; rw [this]; exact hsig.1
  · rw [wr .x11 (by decide), v1_11, hg 8 (by omega)]; exact hsig.2.1
  · rw [wr .x12 (by decide), v1_12, hg 16 (by omega)]; exact hsig.2.2
  · simp only [hw, Result.toState_getReg, c4b.res, RegFile.get, E.eval, BinOp.eval, hMv1.x26, hMv1.x27, v1_3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, m4]; exact bv_ofNat_sub hdig (by omega)
  · simp only [hw, Result.toState_getReg, c4b.res, RegFile.get, E.eval, BinOp.eval, hMv1.x26, v1_3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, m4]
  · rintro t b ⟨h1, h2, h3, h4⟩
    exact ⟨hMw.step h3 h4 (by decide), by rw [h1, w1]; rfl, h2,
      (h3 _ (by decide)).trans wN.1, (h3 _ (by decide)).trans wN.2.1, (h3 _ (by decide)).trans wN.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end -- FtsVerClimb

section -- FtsVerLevel
/-! # `bgs_verify`: end of a level, and the climb through one owner tree -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

/-- Put the two chain ends in order (via `vf_lr_ord`, using flipped `x23 = idx ^^^ 1` and `(b, a)`). -/
theorem lvlC {e : Env gd p} {r d idx : Nat} {a b : Node} {s : MachineState} (h : Mid e r d (idx ^^^ 1) s) (hpc : s.pc = 0x16d4#64)
    (hb : NodeRegs s .x10 .x11 .x12 b) (ha : NodeRegs s .x18 .x19 .x20 a) (hi : idx < 4096) :
    ∃ t k, k ≤ 20 ∧ Steps verifyImage s k k t ∧ Mid e r d (idx ^^^ 1) t ∧ t.pc = 0x16f4#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx a b).2 := by
  have st1 := blk 92 8 c5 rfl (by decide) s hpc (by simp [Result.obligs, c5.res, Oblig.all])
  set u := c5.res.toState s with hu
  have ur : RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17, .x29] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d (idx ^^^ 1) u := h.step ur (memAll um) (by decide)
  have upc : u.pc = VF_PC_vf_lr_ord := rfl
  have u29 : u.getReg .x29 = 0x16f4#64 := rfl
  have hxi : idx ^^^ 1 < 4096 := Nat.xor_lt_two_pow (n := 12) hi (by decide)
  have u5 : u.getReg .x5 = BitVec.ofNat 64 ((idx ^^^ 1) % 2) := by
    rw [← and1 _ (by omega), ← h.x23]; rfl
  have ub : NodeRegs u .x12 .x13 .x14 b := ⟨hb.1, hb.2.1, hb.2.2⟩
  have ua : NodeRegs u .x15 .x16 .x17 a := ⟨ha.1, ha.2.1, ha.2.2⟩
  clear_value u
  obtain ⟨t, n, hn, st2, tpc, o1, o2, tr, tm⟩ := vf_lr_ord_spec u upc (idx ^^^ 1) (by omega) b a u5 ub ua
  rw [order_xor1] at o1 o2
  exact ⟨t, 8 + n, by omega, st1.trans st2, hMu.step tr (memAll tm) (by decide), by rw [tpc, u29]; rfl, o1, o2⟩

/-- End of a round: the top pair stays directly in `x12..x17`! -/
structure Top (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x1750#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : NodeRegs s .x12 .x13 .x14 q.1
  snd : NodeRegs s .x15 .x16 .x17 q.2

/-- End of a climb. In round 0 the pair stays in `x12..x17` for the hash with the nonce. -/
structure Root (e : Env gd p) (q : Node × Node) (s : MachineState) : Prop where
  md : Mid e 0 0 0 s
  pc : s.pc = 0x1700#64
  fst : NodeRegs s .x12 .x13 .x14 q.1
  snd : NodeRegs s .x15 .x16 .x17 q.2
def TopQ (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop := if r = 0 then Root e q s else Top e r q s

/-- Halve the index; either the round ends (`0x1750`) or the parent is hashed (`0x1700`). -/
theorem lvlD {e : Env gd p} {r d idx : Nat} {q : Node × Node} {s : MachineState} (h : Mid e r d (idx ^^^ 1) s) (hpc : s.pc = 0x16f4#64)
    (h1 : NodeRegs s .x12 .x13 .x14 q.1) (h2 : NodeRegs s .x15 .x16 .x17 q.2) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t k, k ≤ 3 ∧ Steps verifyImage s k k t ∧
      if r ≠ 0 ∧ d = 0 then Top e r q t
      else Mid e r d (idx / 2) t ∧ t.pc = 0x1700#64 ∧ NodeRegs t .x12 .x13 .x14 q.1 ∧ NodeRegs t .x15 .x16 .x17 q.2 := by
  have st1 := blk 100 2 c7 rfl (by decide) s hpc (by simp [Result.obligs, c7.res, Oblig.all])
  set u := c7.res.toState s with hu
  have ur : RegsPreserved [.x23] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hxi : idx ^^^ 1 < 4096 := Nat.xor_lt_two_pow (n := 12) hi (by decide)
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, c7.res, RegFile.get, E.eval, BinOp.eval, h.x23, BitVec.reduceToNat, Nat.reduceMod]
    rw [shr1 (idx ^^^ 1) (by omega), div2_xor1]
  have hMu : Mid e r d (idx / 2) u :=
    ⟨h.lv.step ur (memAll um) (by decide), u23, (ur _ (by decide)).trans h.x26, (ur _ (by decide)).trans h.x27⟩
  have upc : u.pc = if d = 0 then 0x16fc#64 else 0x1700#64 := by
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
  have st2 := blk 102 1 c8 rfl (by decide) u upc (by simp [Result.obligs, c8.res, Oblig.all])
  set v := c8.res.toState u with hv
  have vr : RegsPreserved [] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vpc : v.pc = if r = 0 then 0x1700#64 else 0x1750#64 := by
    simp only [hv, Result.toState_pc, c8.res, E.eval, CmpOp.eval, hMu.lv.x9]
    clear * - hr; revert r; decide
  have hMv : Mid e r d (idx / 2) v := hMu.step vr (memAll vm) (by decide)
  have v1 : NodeRegs v .x12 .x13 .x14 q.1 := ⟨(vr _ (by decide)).trans u1.1, (vr _ (by decide)).trans u1.2.1, (vr _ (by decide)).trans u1.2.2⟩
  have v2 : NodeRegs v .x15 .x16 .x17 q.2 := ⟨(vr _ (by decide)).trans u2.1, (vr _ (by decide)).trans u2.2.1, (vr _ (by decide)).trans u2.2.2⟩
  clear_value v
  by_cases hr0 : r = 0
  · rw [if_pos hr0] at vpc
    exact ⟨v, 3, le_rfl, Steps.of_eq (st1.trans st2) rfl rfl, by rw [if_neg (by tauto)]; exact ⟨hMv, vpc, v1, v2⟩⟩
  rw [if_neg hr0] at vpc
  exact ⟨v, 3, le_rfl, Steps.of_eq (st1.trans st2) rfl rfl, by rw [if_pos ⟨hr0, hd0⟩]; exact ⟨hMv.lv.toFr, vpc, hMv.lv.x9, v1, v2⟩⟩

/-- Branchless reduction of the hash of a node at level `d` (`sltiu x5, x28, 1; addi x5, x5, 7; jal x1, hout_nodem_x5`). -/
theorem nodeRed {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x173c#64) (hr : r < 15) (hd : d < 4)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 r ||| BitVec.ofNat 64 d)
    (ans : BitVec 256) (hm : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t k c, k ≤ 19 ∧ c ≤ 22 ∧ Steps verifyImage s k c t ∧ Mid e r d idx t ∧ t.pc = 0x1748#64 ∧
      NodeRegs t .x10 .x11 .x12 (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans) := by
  have st1 := blk 118 3 c11 rfl (by decide) s hpc (by simp [Result.obligs, c11.res, Oblig.all])
  set u := c11.res.toState s with hu
  have ur : RegsPreserved [.x1, .x5] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have u1 : u.getReg .x1 = 0x1748#64 := rfl
  have upc : u.pc = VF_PC_hout_nodem + 4#64 := rfl
  have u5 : u.getReg .x5 = if r = 0 ∧ d = 0 then 8#64 else 7#64 := by
    simp only [hu, Result.toState_getReg, c11.res, RegFile.get, E.eval, BinOp.eval, h28]
    exact (by decide : ∀ r < 15, ∀ d < 4,
      ((if (BitVec.ofNat 64 r ||| BitVec.ofNat 64 d).ult 1#64 then 1#64 else 0#64) + 7#64) =
      if r = 0 ∧ d = 0 then 8#64 else 7#64) r hr d hd
  simp only [← um] at hm
  clear_value u
  split_ifs at u5 ⊢ with h0
  · obtain ⟨t, st2, tpc, t1, t2, t3, tr, tm⟩ :=
      houtCore_merkle_specV codeAt_VF_hout_nodem u upc ((hMu.lv.gp .x3 (by decide)).trans e.hgp) u5 ans hm.1 hm.2.1 hm.2.2
    exact ⟨t, _, _, by decide, by decide, st1.trans st2, hMu.step tr (memAll tm) (by decide), by rw [tpc, u1]; rfl, t1, t2, t3⟩
  · obtain ⟨t, st2, tpc, t1, t2, t3, tr, tm⟩ :=
      houtCore_chain_specV codeAt_VF_hout_nodem u upc ((hMu.lv.gp .x3 (by decide)).trans e.hgp) u5 ans hm.1 hm.2.1 hm.2.2
    exact ⟨t, _, _, by decide, by decide, st1.trans st2, hMu.step tr (memAll tm) (by decide), by rw [tpc, u1]; rfl, t1, t2, t3⟩

/-- The header of a node, and the test for the quarter-nonce (`r = 0 ∧ d = 2`). -/
theorem nodeH {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1700#64) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t, Steps verifyImage s 10 10 t ∧ RegsPreserved [.x5, .x10, .x11] s t ∧ Mid e r d idx t ∧ t.pc = (if r = 0 ∧ d = 2 then 0x1728#64 else 0x1734#64) ∧
      t.getReg .x10 = packHdr0 0 KIND_BGS_NODE r idx d 0 0 ∧ t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) := by
  have st1 := blk 103 10 c10 rfl (by decide) s hpc (by simp [Result.obligs, c10.res, Oblig.all])
  have ur : RegsPreserved [.x5, .x10, .x11] s (c10.res.toState s) := resRegs rfl s
  refine ⟨_, st1, ur, h.step ur (memAll (resMem rfl s)) (by decide), ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, c10.res, E.eval, BinOp.eval, CmpOp.eval, h.lv.x9, h.x26]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if ((BitVec.ofNat 64 d + 18446744073709551614#64) ||| BitVec.ofNat 64 r != 0#64) = true then 0x1734#64 else 0x1728#64) =
      if r = 0 ∧ d = 2 then 0x1728#64 else 0x1734#64) r hr d hd
  · simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval, BinOp.eval, h.lv.x9, h.x23, h.x26, BitVec.reduceToNat, Nat.reduceMod]
    exact hdrNode r idx d (by omega) hi (by omega)
  · exact (show (c10.res.toState s).getReg .x11 = s.getReg .x24 by simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval]).trans h.lv.x24

/-- The hash of a node, from `c10j` (`or x28, x9, x26; jal hash_merge_mV`) to the end of the level. -/
theorem nodeT {e : Env gd p} {r d idx qidx n : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1734#64)
    (h10 : s.getReg .x10 = packHdr0 0 KIND_BGS_NODE r qidx d n 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)))
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) :
    Sim s (do let ans ← hQuery (wireCircuit 1 le_rfl KIND_BGS_NODE r (bgsWord1 gd.pos.nat 0 (gd.owner r)) qidx d n [l, r'])
              pure (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans)) (2 + (16 + (22 + (7 + 0)))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ (d ≠ 0 → t.getReg .x26 = BitVec.ofNat 64 (d - 1)) ∧ NodeRegs t .x10 .x11 .x12 nd ∧
        t.pc = (if d = 0 then 0x1750#64 else 0x1690#64) ∧ (r = 0 ∧ d = 0 → nodeHiBit nd = 0)) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have st1 := blk 116 2 c10j rfl (by decide) s hpc (by simp [Result.obligs, c10j.res, Oblig.all])
  set u := c10j.res.toState s with hu
  have ur : RegsPreserved [.x1, .x28] s u := resRegs rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll (resMem rfl s)) (by decide)
  have upc : u.pc = VF_PC_hash_merge_m := rfl
  have u1 : u.getReg .x1 = 0x173c#64 := by simp only [hu, Result.toState_getReg, c10j.res, RegFile.get, E.eval]
  have u10 := (ur .x10 (by decide)).trans h10
  have u11 := (ur .x11 (by decide)).trans h11
  have u28 : u.getReg .x28 = BitVec.ofNat 64 r ||| BitVec.ofNat 64 d := by
    simp only [hu, Result.toState_getReg, c10j.res, RegFile.get, E.eval, BinOp.eval, h.lv.x9, h.x26]
  have ul : NodeRegs u .x12 .x13 .x14 l := ⟨(ur _ (by decide)).trans h1.1, (ur _ (by decide)).trans h1.2.1, (ur _ (by decide)).trans h1.2.2⟩
  have u2 : NodeRegs u .x15 .x16 .x17 r' := ⟨(ur _ (by decide)).trans h2.1, (ur _ (by decide)).trans h2.2.1, (ur _ (by decide)).trans h2.2.2⟩
  clear_value u
  refine Sim.steps st1 2 (by decide) (by decide) (Sim.bind (mergeCall u upc ((hMu.lv.gp .x3 (by decide)).trans e.hgp)
    hMu.lv.toFr.z48 hMu.lv.toFr.z56 KIND_BGS_NODE r _ qidx d n l r' u10 u11 ul u2) ?_)
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  obtain ⟨w, k, c, hk, hc, st2, hMw, wpc, wn⟩ := nodeRed (hMu.step vr vme (by decide)) (vpc.trans rfl) hr (by omega) ((vr .x28 (by decide)).trans u28) ans vm
  refine Sim.steps st2 22 (by omega) hc ?_
  have st3c := blk 121 2 c15b rfl (by decide) w wpc (by simp [Result.obligs, c15b.res, Oblig.all])
  refine Sim.steps st3c 7 (by decide) (by decide) (Sim.pure ?_)
  have tr : RegsPreserved [.x26] w (c15b.res.toState w) := resRegs rfl w
  have hd4 : d < 4 := by omega
  refine ⟨hMw.lv.step tr (memAll (resMem rfl w)) (by decide), (tr _ (by decide)).trans hMw.x23, ?_,
    ⟨(tr _ (by decide)).trans wn.1, (tr _ (by decide)).trans wn.2.1, (tr _ (by decide)).trans wn.2.2⟩, ?_, ?_⟩
  · intro hd0
    simp only [Result.toState_getReg, c15b.res, RegFile.get, E.eval, BinOp.eval, hMw.x26]
    clear * - hd4 hd0; revert d; decide
  · simp only [Result.toState_pc, c15b.res, E.eval, BinOp.eval, CmpOp.eval, hMw.x26]
    clear * - hd4; revert d; decide
  · intro h00; rw [if_pos h00]; exact merkle_hiBit_zero (inMerkle_merkleNodeOf ans)

/-- Parent node below the root, and the end of the level. -/
theorem lvlN {e : Env gd p} {r d idx : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1700#64)
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) (hd0 : d ≠ 0) :
    Sim s (ftsNodeM gd.pos.nat r (gd.owner r) d idx (p.non 4) l r') (10 + (3 + (2 + (16 + (22 + (7 + 0)))))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x26 = BitVec.ofNat 64 (d - 1) ∧ NodeRegs t .x10 .x11 .x12 nd ∧ t.pc = 0x1690#64) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  obtain ⟨t, st, tr, hM, tpc, t10, t11⟩ := nodeH h hpc hr (by omega) hi
  have hl : NodeRegs t .x12 .x13 .x14 l := ⟨(tr _ (by decide)).trans h1.1, (tr _ (by decide)).trans h1.2.1, (tr _ (by decide)).trans h1.2.2⟩
  have hr' : NodeRegs t .x15 .x16 .x17 r' := ⟨(tr _ (by decide)).trans h2.1, (tr _ (by decide)).trans h2.2.1, (tr _ (by decide)).trans h2.2.2⟩
  refine Sim.steps st 10 le_rfl le_rfl ?_
  unfold ftsNodeM
  split at tpc
  · rename_i hq
    rw [if_pos hq]
    obtain ⟨rfl, rfl⟩ := hq
    have tx2 : t.getReg .x2 = 0x2000#64 := hM.lv.toFr.x2
    have hn : t.getMem 0x1a40#64 = BitVec.ofNat 64 (p.non 4) := (hM.lv.toFr.get 0x1a40 (by omega)).trans (e.sig.nonce 4 (by decide))
    have st2 := blk 113 3 c10n rfl (by decide) t tpc (by
      simp only [Result.obligs, c10n.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, tx2]; decide)
    have ur : RegsPreserved [.x5, .x10] t (c10n.res.toState t) := resRegs rfl t
    have u10 : (c10n.res.toState t).getReg .x10 = packHdr0 0 KIND_BGS_NODE 0 idx 2 (p.non 4) 0 := by
      simp only [Result.toState_getReg, c10n.res, RegFile.get, E.eval, BinOp.eval, t10, tx2,
        show (0x2000#64 + 0xfffffffffffffa40#64 : Word) = 0x1a40#64 from rfl, hn, BitVec.reduceToNat, Nat.reduceMod]
      exact hdr_nonce _ _ _ _ _ e.non
    have g := nodeT (hM.step ur (memAll (resMem rfl t)) (by decide)) rfl u10 ((ur _ (by decide)).trans t11)
      ⟨(ur _ (by decide)).trans hl.1, (ur _ (by decide)).trans hl.2.1, (ur _ (by decide)).trans hl.2.2⟩
      ⟨(ur _ (by decide)).trans hr'.1, (ur _ (by decide)).trans hr'.2.1, (ur _ (by decide)).trans hr'.2.2⟩ hr hd
    exact Sim.steps st2 3 le_rfl le_rfl (g.mono le_rfl le_rfl fun _ _ x => ⟨x.1, x.2.1, x.2.2.1 hd0, x.2.2.2.1, x.2.2.2.2.1⟩)
  · rename_i hq
    rw [if_neg hq]
    have g := nodeT hM tpc t10 t11 hl hr' hr hd
    simp only [if_neg hd0, if_neg (show ¬ (r = 0 ∧ d = 0) by tauto)] at g
    exact g.mono (by decide) le_rfl fun _ _ x => ⟨x.1, x.2.1, x.2.2.1 hd0, x.2.2.2.1, x.2.2.2.2.1⟩

/-- The owner root of round 0 uses zero in both index fields and in the step. -/
theorem rootN {e : Env gd p} {q : Node × Node} {s : MachineState} (h : Root e q s) :
    Sim s (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) 0 q.1 q.2); pure (merkleNodeOf ans)) (10 + (3 + (2 + (16 + (22 + (7 + 0)))))) (1 + 0)
      (fun t nd => Lv e 0 t ∧ NodeRegs t .x10 .x11 .x12 nd ∧ t.pc = 0x1750#64 ∧ nodeHiBit nd = 0) := by
  obtain ⟨t, st, tr, hM, tpc, t10, t11⟩ := nodeH h.md h.pc (by decide) (by decide) (by decide)
  rw [if_neg (by decide)] at tpc
  have g := nodeT hM tpc t10 t11
    ⟨(tr _ (by decide)).trans h.fst.1, (tr _ (by decide)).trans h.fst.2.1, (tr _ (by decide)).trans h.fst.2.2⟩
    ⟨(tr _ (by decide)).trans h.snd.1, (tr _ (by decide)).trans h.snd.2.1, (tr _ (by decide)).trans h.snd.2.2⟩ (by decide) (by decide)
  exact Sim.steps st 10 le_rfl le_rfl (g.mono (by decide) le_rfl fun _ _ x => ⟨x.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2 ⟨rfl, rfl⟩⟩)

/-- Chain steps of the levels below `n`. -/
def wk (r : Nat) (ds : List Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => wk r ds d + (CodeW.cap r d + ds.getD d 0)

/-- One level, then the rest of the climb. -/
theorem level {e : Env gd p} {r d idx K B : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 2 ^ (d + 1))
    (hrec : ∀ nd t, d ≠ 0 → Lv e r t → t.getReg .x23 = BitVec.ofNat 64 (idx / 2) → t.getReg .x26 = BitVec.ofNat 64 (d - 1) →
      NodeRegs t .x10 .x11 .x12 nd → t.pc = 0x1690#64 →
      Sim t (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) d (idx / 2) nd) K B (fun t q => TopQ e r q t)) :
    Sim s (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (188 + 23 * (CodeW.cap r d + (gd.ch.digits r).getD d 0) + K) ((if d = 0 then 0 else 1) + (CodeW.cap r d + (gd.ch.digits r).getD d 0) + B) (fun t q => TopQ e r q t) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hi' : idx < 4096 := lt_of_lt_of_le hi ((Nat.pow_le_pow_right (by decide) (show d + 1 ≤ 4 by omega)).trans (by decide))
  rw [ftsVerifyClimbM]
  refine (Sim.bind (lvlA h hr hd hi') (K' := (5 + (15 + (33 + 23 * (gd.ch.digits r).getD d 0))) + (20 + (3 + (60 + K))))
    (B' := (gd.ch.digits r).getD d 0 + ((if d = 0 then 0 else 1) + B)) ?_).mono (by omega) (by omega) (fun _ _ h => h)
  rintro t1 a ⟨hM1, hpc1, hn1⟩
  refine Sim.bind (lvlB hM1 hpc1 hn1 hr hd hi') ?_
  rintro t2 b ⟨hM2, hpc2, hn2, hs2⟩
  obtain ⟨t3, k3, hk3, st3, hM3, hpc3, hl3, hr3⟩ := lvlC hM2 hpc2 hn2 hs2 hi'
  refine Sim.steps st3 20 hk3 hk3 ?_
  obtain ⟨t4, k4, hk4, st4, h4⟩ := lvlD hM3 hpc3 hl3 hr3 hr (by omega) hi'
  refine Sim.steps st4 3 hk4 hk4 ?_
  by_cases hd0 : d = 0
  · subst hd0
    simp only [if_true]
    refine (Sim.pure (?_ : TopQ e r _ t4)).mono (Nat.zero_le _) (Nat.zero_le _) (fun _ _ h => h)
    unfold TopQ
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_neg (by tauto), show idx / 2 = 0 by omega] at h4
      exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩
    · rw [if_pos ⟨hr0, rfl⟩] at h4
      rwa [if_neg hr0]
  · rw [if_neg (by tauto)] at h4
    simp only [if_neg hd0]
    obtain ⟨hM4, hpc4, hl4, hr4⟩ := h4
    refine Sim.bind (lvlN hM4 hpc4 hl4 hr4 hr hd (by omega) hd0) ?_
    rintro t5 nd ⟨h1, h2, h3, h5, h6⟩
    exact hrec nd t5 hd0 h1 h2 h3 h5 h6

/-- The climb from level `d` to the top of the owner tree. -/
theorem climb {e : Env gd p} {r : Nat} (hr : r < 15) : ∀ (d idx : Nat) (cur : Node) (s : MachineState), d < roundL r → idx < 2 ^ (d + 1) → Hd e r d idx cur s →
    Sim s (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (188 * (d + 1) + 23 * wk r (gd.ch.digits r) (d + 1)) (d + wk r (gd.ch.digits r) (d + 1)) (fun t q => TopQ e r q t)
  | 0, idx, cur, s, hd, hi, h =>
    (level (K := 0) (B := 0) h hr hd hi fun nd t hc => absurd rfl hc).mono (by simp only [wk]; omega) (by simp only [wk]; simp) (fun _ _ h => h)
  | d + 1, idx, cur, s, hd, hi, h => by
    refine (level h hr hd hi fun nd t hc h1 h2 h3 h4 h5 => climb hr d (idx / 2) nd t (by omega) (by rw [pow_succ] at hi; omega)
      ⟨h1, h5, h3.trans (by congr 1), h2, h4⟩).mono ?_ ?_ (fun _ _ h => h)
    · simp only [wk]; omega
    · simp only [wk, if_neg (Nat.succ_ne_zero d)]; omega

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end -- FtsVerLevel

section -- FtsVerRound
/-! # `bgs_verify`: the 15 rounds -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

shrincs_block d1  := symRun {} (cut 2 8)   0x156c#64 16
shrincs_block d3  := symRun {} (cut 31 4)  0x15e0#64 8
shrincs_block d4a := symRun {} (cut 35 3)  0x15f0#64 8
shrincs_block d4b := symRun {} (cut 38 5)  0x15fc#64 16
shrincs_block d5  := symRun {} (cut 43 1)  0x1610#64 8
shrincs_block d6  := symRun {} (cut 44 5)  0x1614#64 12
shrincs_block d9  := symRun {} (cut 74 1)  0x168c#64 8
shrincs_block d10 := symRun {} (cut 123 2) 0x1750#64 8

private theorem rnd_caps_len : ∀ r < 15, (extractByte (roWords.getD (89 + r) 0) 4).zeroExtend 64 = BitVec.ofNat 64 (CodeW.caps r).length := by decide +kernel

/-- Head of `bgs_round`: round `r`, top pair `t` of round `r + 1` in `x12..x17`. -/
structure Rh (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x156c#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : r ≠ 14 → NodeRegs s .x12 .x13 .x14 t.1
  snd : r ≠ 14 → NodeRegs s .x15 .x16 .x17 t.2

/-- After `unrank_cwI`. -/
structure Ru (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  x21 : r ≠ 14 → s.getReg .x21 = BitVec.ofNat 64 (roundL r)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)
  x25 : s.getReg .x25 = BitVec.ofNat 64 (RO_RND + 8 * r)
  digs : FDigs s r (gd.ch.digits r)
  fst : r ≠ 14 → NodeRegs s .x12 .x13 .x14 t.1
  snd : r ≠ 14 → NodeRegs s .x15 .x16 .x17 t.2

theorem nodeKeep {s t : MachineState} {c : List Reg} (hr : RegsPreserved c s t) {a b d : Reg} {nd : Node} (h : NodeRegs s a b d nd)
    (hc : ∀ r ∈ [a, b, d], r ∉ c) : NodeRegs t a b d nd :=
  ⟨(hr _ (hc _ (by simp))).trans h.1, (hr _ (hc _ (by simp))).trans h.2.1, (hr _ (hc _ (by simp))).trans h.2.2⟩

theorem roundA {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Rh e r q s) (hr : r < 15) :
    ∃ t k c, k ≤ 307 ∧ c ≤ 307 ∧ Steps verifyImage s k c t ∧ Ru e r q t ∧ t.pc = 0x15e0#64 ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.owner r) := by
  have ear : ∀ k, (BitVec.ofNat 64 r) <<< 3 + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 8 * r) := fun k => by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  have s3 : s.getReg .x3 = 0x1000#64 := (h.fr.gp .x3 (by decide)).trans e.hgp
  have s4 : s.getReg .x4 = 0x1000000#64 := (h.fr.gp .x4 (by decide)).trans e.htp
  have ernd : 0x1000000#64 + 18446744073709550904#64 + BitVec.ofNat 64 r <<< 3 = BitVec.ofNat 64 (RO_RND + 8 * r) := by
    rw [show (0x1000000#64 + 18446744073709550904#64 : Word) = BitVec.ofNat 64 RO_RND from rfl, BitVec.add_comm]; exact ear RO_RND
  have e5120 : 0x1000#64 + BitVec.ofNat 64 r <<< 3 + 1024#64 = BitVec.ofNat 64 (8 * r + 5120) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl, bv_ofNat_add,
      show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl, bv_ofNat_add]; congr 1; omega
  have e5248 : 0x1000#64 + BitVec.ofNat 64 r <<< 3 + 1152#64 = BitVec.ofNat 64 (8 * r + 5248) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl, bv_ofNat_add,
      show (1152#64 : Word) = BitVec.ofNat 64 1152 from rfl, bv_ofNat_add]; congr 1; omega
  have e5376 : 0x1000#64 + BitVec.ofNat 64 r <<< 3 + 1280#64 = BitVec.ofNat 64 (8 * r + 5376) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl, bv_ofNat_add,
      show (1280#64 : Word) = BitVec.ofNat 64 1280 from rfl, bv_ofNat_add]; congr 1; omega
  have g : ∀ a, 0x1400 ≤ a → a < 0x1578 → s.getMem (BitVec.ofNat 64 a) = e.s0.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => h.fr.get a (by omega)
  have w1 := h.fr.rndW hr
  have l1 : s.getMem (BitVec.ofNat 64 (8 * r + 5120)) = BitVec.ofNat 64 (gd.ch.leaf r) := by
    rw [← e.dg.leaves r hr, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l2 : s.getMem (BitVec.ofNat 64 (8 * r + 5248)) = BitVec.ofNat 64 (gd.owner r) := by
    rw [← e.dg.owners r hr, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l3 : s.getMem (BitVec.ofNat 64 (8 * r + 5376)) = BitVec.ofNat 64 (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) := by
    rw [← e.dg.words ⟨r, hr⟩, g _ (by omega) (by omega), bv_ofNat_add]
    congr 2; simp only; omega
  have hob : d1.res.obligs s := by
    simp only [Result.obligs, d1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, s3, s4, h.x9, ernd, e5376, e5248, e5120,
      BitVec.reduceToNat, Nat.reduceMod, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND; omega
    · rw [bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND MEMORY_BYTES; omega) (Nat.mod_one _)
  have st1 := blk 2 8 d1 rfl (by decide) s h.pc hob
  set v := d1.res.toState s with hv
  have vr : RegsPreserved [.x6, .x11, .x21, .x22, .x23, .x25] s v := resRegs rfl s
  have vm : ∀ a, v.getMem a = s.getMem a := resMem rfl s
  have vpc : v.pc = VF_PC_unrank_cw := rfl
  have v11 : v.getReg .x11 = BitVec.ofNat 64 (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) := by
    simp only [hv, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, s3, h.x9, BitVec.reduceToNat, Nat.reduceMod, e5376, l3]
  have v22 : v.getReg .x22 = BitVec.ofNat 64 (gd.owner r) := by
    simp only [hv, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, s3, h.x9, BitVec.reduceToNat, Nat.reduceMod, e5248, l2]
  have v23 : v.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r) := by
    simp only [hv, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, s3, h.x9, BitVec.reduceToNat, Nat.reduceMod, e5120, l1]
  have v25 : v.getReg .x25 = BitVec.ofNat 64 (RO_RND + 8 * r) := by
    simp only [hv, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, s4, h.x9, BitVec.reduceToNat, Nat.reduceMod, ernd]
  have v21c : v.getReg .x21 = BitVec.ofNat 64 (CodeW.caps r).length := by
    simp only [hv, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, s4, h.x9, BitVec.reduceToNat, Nat.reduceMod, ernd, w1]
    exact rnd_caps_len r hr
  have v21 : r ≠ 14 → v.getReg .x21 = BitVec.ofNat 64 (roundL r) := fun hr14 => by
    simp only [hv, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, s4, h.x9, BitVec.reduceToNat, Nat.reduceMod, ernd, w1]
    exact rnd_lvl r (by omega)
  have hFv : Fr e v := h.fr.step vr (memAll vm) (by decide)
  have v9 := (vr .x9 (by decide)).trans h.x9
  have vf : r ≠ 14 → NodeRegs v .x12 .x13 .x14 q.1 := fun h14 => nodeKeep vr (h.fst h14) (by decide)
  have vs : r ≠ 14 → NodeRegs v .x15 .x16 .x17 q.2 := fun h14 => nodeKeep vr (h.snd h14) (by decide)
  clear_value v
  -- digits (inlined 21w unrank_cwI preserving x12..x17, x21, x22, x23, x25!)
  have hro : VfRodataAt v :=
    ⟨fun i hi => (hFv.get _ (by unfold VF_RO_LO; omega)).trans (e.ro.1 i hi),
     fun i h1 h2 => (hFv.get _ (by unfold RODATA_LO; omega)).trans (e.ro.2 i h1 h2)⟩
  obtain ⟨t, n, cyc, hn, hc, st2, ⟨tpc, tr, tm⟩, td⟩ :=
    unrankCw_specI codeAt_VF_unrank_cw v vpc ((hFv.gp .x3 (by decide)).trans e.hgp) ((hFv.gp .x4 (by decide)).trans e.htp)
      r _ hr (CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt).1 hro v21c v25 v11
  have hds : gd.ch.digits r = CodeW.plainDigitsOf r (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) := by
    rw [Choice.digits, dif_pos hr]; exact (CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt).2
  refine ⟨t, _, _, ?_, ?_, st1.trans st2, ⟨hFv.step tr (digs_callRg tm) (by decide), (tr _ (by decide)).trans v9,
    fun h14 => (tr _ (by decide)).trans (v21 h14), (tr _ (by decide)).trans v23, (tr _ (by decide)).trans v25,
    hds ▸ td, fun h14 => nodeKeep tr (vf h14) (by decide), fun h14 => nodeKeep tr (vs h14) (by decide)⟩,
    by rw [tpc]; rfl, (tr _ (by decide)).trans v22⟩
  · simp only [d1.res]; omega
  · simp only [d1.res]; omega

/-- What `ftsVerifyRoundsM` does at the bottom of round `r`. -/
def botM (gd : GoodDigest) (p : ParsedSig) (r : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 (gd.ch.leaf r) (CodeW.cap 14 2 - (gd.ch.digits r).getD 2 0) ((gd.ch.digits r).getD 2 0) p.guard
  else ftsVerifyMergeM gd.pos.nat r (gd.owner r) (gd.ch.leaf r) t

theorem rounds_succ (r : Nat) (t : Node × Node) : ftsVerifyRoundsM gd p (r + 1) t = (botM gd p r t >>= fun nd =>
    ftsVerifyClimbM gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (roundL r) (gd.ch.leaf r) nd >>=
      ftsVerifyRoundsM gd p r) := by
  rw [ftsVerifyRoundsM, botM]
  by_cases h : r = 14
  · simp only [if_pos h]
  · simp only [if_neg h]

/-- Non-hash cycle bound and hash-call bound at the bottom of round `r`. -/
def botK (r : Nat) (ds : List Nat) : Nat :=
  if r = 14 then 54 + 23 * ds.getD 2 0 else if 1 ≤ r ∧ r < 14 then 363 else 47
def botB (r : Nat) (ds : List Nat) : Nat :=
  if r = 14 then ds.getD 2 0 else if 1 ≤ r ∧ r < 14 then 2 else 1

/-- Shared tail at `0x168c` for `r ≠ 14`: initializes `x26 = roundL r - 1`. -/
theorem roundC {e : Env gd p} {r : Nat} (hr14 : r ≠ 14) {nd : Node} {s : MachineState} (h : Lv e r s) (hpc : s.pc = 0x168c#64)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps verifyImage s 1 1 t ∧ Hd e r (roundL r - 1) (gd.ch.leaf r) nd t := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have st3 := blk 74 1 d9 rfl (by decide) s hpc (by simp [Result.obligs, d9.res, Oblig.all])
  have tr : RegsPreserved [.x26] s (d9.res.toState s) := resRegs rfl s
  refine ⟨_, st3,
    h.step tr (memAll (resMem rfl s)) (by decide), rfl, ?_,
    (tr _ (by decide)).trans h23,
    nodeKeep tr hn (by decide)⟩
  simp only [Result.toState_getReg, d9.res, RegFile.get, E.eval, BinOp.eval, h.x21 hr14]
  rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
    bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]

theorem roundB {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Ru e r q s) (hr : r < 15) (hpc : s.pc = 0x15e0#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) :
    Sim s (botM gd p r q) (botK r (gd.ch.digits r)) (botB r (gd.ch.digits r)) (fun t nd => Hd e r (roundL r - 1) (gd.ch.leaf r) nd t) := by
  have hlf : gd.ch.leaf r < 4096 := lt_of_lt_of_le (leaf_lt gd hr) ((Nat.pow_le_pow_right (by decide) (roundL_le r).2).trans (by decide))
  have st1 := blk 31 4 d3 rfl (by decide) s hpc (by simp [Result.obligs, d3.res, Oblig.all])
  set u := d3.res.toState s with hu
  have ur : RegsPreserved [.x5, .x7, .x24] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u24 : u.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) := by
    simp only [hu, Result.toState_getReg, d3.res, RegFile.get, E.eval, BinOp.eval, h.fr.x8, h22, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 _ _ (lt_trans (posNat_lt gd.pos) (by decide)) (lt_trans (owner_lt gd r) (by decide))
  have upc : u.pc = if r = 14 then 0x15f0#64 else 0x1614#64 := by
    simp only [hu, Result.toState_pc, d3.res, E.eval, CmpOp.eval, h.x9]
    clear * - hr; revert r; decide
  have hFu : Fr e u := h.fr.step ur (memAll um) (by decide)
  have u9 := (ur .x9 (by decide)).trans h.x9
  have u23 := (ur .x23 (by decide)).trans h.x23
  have u25 := (ur .x25 (by decide)).trans h.x25
  have u21 := fun h14 => (ur .x21 (by decide)).trans (h.x21 h14)
  have uf := fun h14 => nodeKeep ur (h.fst h14) (by decide)
  have us := fun h14 => nodeKeep ur (h.snd h14) (by decide)
  have ud : FDigs u r (gd.ch.digits r) := fun d hd => (um _).trans (h.digs d hd)
  clear_value u
  by_cases h14 : r = 14
  · subst h14
    rw [if_pos rfl] at upc
    simp only [botM, botK, botB, if_true]
    have hdg := digit_le gd (r := 14) (d := 2) (by decide) (by decide)
    have hc2 : CodeW.cap 14 2 = 19 := rfl
    have hm2 := ud 2 (by decide)
    set dg := (gd.ch.digits 14).getD 2 0 with hdgd
    have hg := e.sig.chains 0 (by decide)
    have g0 : u.getMem 8192#64 = nodeLo0 p.guard := (hFu.get 8192 (by omega)).trans hg.1
    have g1 : u.getMem 8200#64 = nodeLo1 p.guard := (hFu.get 8200 (by omega)).trans hg.2.1
    have g2 : u.getMem 8208#64 = BitVec.ofNat 64 (nodeHiBit p.guard) := (hFu.get 8208 (by omega)).trans hg.2.2
    have hm2' : u.getMem 4688#64 = BitVec.ofNat 64 dg := hm2
    have st2a := blk 35 3 d4a rfl (by decide) u upc (by simp [Result.obligs, d4a.res, Oblig.all])
    set v0 := d4a.res.toState u with hv0
    have rv0 : RegsPreserved [.x5, .x26, .x29] u v0 := resRegs rfl u
    have mv0 : ∀ a, v0.getMem a = u.getMem a := resMem rfl u
    have v0_29 : v0.getReg .x29 = 0x15fc#64 := rfl
    have v0_5 : v0.getReg .x5 = 8192#64 := hFu.x2
    have v0_26 : v0.getReg .x26 = BitVec.ofNat 64 2 := rfl
    obtain ⟨v1, st2b, v1pc, v1_10, v1_11, v1_12, rv1, mv1⟩ := vf_ld3_spec v0 rfl 8192#64 v0_5 (by decide) (by decide) (by decide)
    rw [v0_29] at v1pc
    have r01 : RegsPreserved [.x5, .x10, .x11, .x12, .x26, .x29] u v1 := rv0.trans rv1 (by decide) (by decide)
    have m01 : ∀ a, v1.getMem a = u.getMem a := fun a => (mv1 a).trans (mv0 a)
    have v1_3 : v1.getReg .x3 = 0x1000#64 := ((r01 .x3 (by decide)).trans (hFu.gp .x3 (by decide))).trans e.hgp
    have st2c := blk 38 5 d4b rfl (by decide) v1 (v1pc.trans rfl) (by
      simp only [Result.obligs, d4b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v1_3]; decide)
    set v := d4b.res.toState v1 with hv
    have rv2 : RegsPreserved [.x1, .x6, .x15, .x16, .x17] v1 v := resRegs rfl v1
    have mv2 : ∀ a, v.getMem a = v1.getMem a := resMem rfl v1
    have vr : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x15, .x16, .x17, .x26, .x29] u v :=
      r01.trans rv2 (by decide) (by decide)
    have vm : ∀ a, v.getMem a = u.getMem a := fun a => (mv2 a).trans (m01 a)
    have vpc : v.pc = VF_PC_vf_bgs_ch + 4#64 := rfl
    have v1_ret : v.getReg .x1 = 0x1610#64 := rfl
    have vn : NodeRegs v .x10 .x11 .x12 p.guard :=
      ⟨(rv2 .x10 (by decide)).trans (v1_10.trans ((mv0 _).trans g0)),
       (rv2 .x11 (by decide)).trans (v1_11.trans ((mv0 _).trans g1)),
       (rv2 .x12 (by decide)).trans (v1_12.trans ((mv0 _).trans g2))⟩
    have v23 : v.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf 14) := (vr .x23 (by decide)).trans u23
    have v26 : v.getReg .x26 = BitVec.ofNat 64 2 := (rv2 .x26 (by decide)).trans ((rv1 .x26 (by decide)).trans v0_26)
    have v15 : v.getReg .x15 = BitVec.ofNat 64 (CodeW.cap 14 2 - dg) := by
      simp only [hv, Result.toState_getReg, d4b.res, RegFile.get, E.eval, BinOp.eval, v1_3]
      change BitVec.ofNat 64 19 - v1.getMem 4688#64 = _
      rw [m01, hm2']; exact bv_ofNat_sub (a := 19) (by omega) (by omega)
    have v16 : v.getReg .x16 = BitVec.ofNat 64 dg := by
      simp only [hv, Result.toState_getReg, d4b.res, RegFile.get, E.eval, BinOp.eval, v1_3]
      change v1.getMem 4688#64 = _; rw [m01, hm2']
    have v17 : v.getReg .x17 = if decide (14 = 14 ∧ 2 = 2) then 1#64 else 0#64 := rfl
    have hLv : Lv e 14 v := ⟨hFu.step vr (memAll vm) (by decide), (vr _ (by decide)).trans u9, (vr _ (by decide)).trans u24,
      fun h => absurd rfl h, (vr _ (by decide)).trans u25, fun d hd => (vm _).trans (ud d hd)⟩
    clear_value v
    refine Sim.mono (K := 4 + (12 + ((32 + 23 * dg) + (1 + (2 + 0))))) (B := dg + 0) ?_ (by omega) (by omega) (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps ((st2a.trans st2b).trans st2c) 12 (by decide) (by decide) ?_)
    rw [← bind_pure (ftsChainM _ _ _ _ _ _ _ _)]
    refine Sim.bind (vf_bgs_ch1_spec v vpc ((hLv.gp .x3 (by decide)).trans e.hgp) hLv.toFr.z48 hLv.toFr.z56
      gd.pos.nat 14 (gd.owner 14) 2 _ (CodeW.cap 14 2 - dg) dg
      (by decide) hlf (by decide) p.guard (by omega) vn hLv.x9 v23 v26 hLv.x24 v15 v16 v17) ?_
    rintro w nd ⟨wpc, wn, wr, wm⟩
    rw [v1_ret] at wpc
    have st3 := blk 43 1 d5 rfl (by decide) w (wpc.trans rfl) (by simp [Result.obligs, d5.res, Oblig.all])
    set y0 := d5.res.toState w with hy0
    have r3 : RegsPreserved [] w y0 := resRegs rfl w
    have y0_26 : y0.getReg .x26 = BitVec.ofNat 64 2 := (r3 .x26 (by decide)).trans ((wr .x26 (by decide)).trans v26)
    have hLy0 : Lv e 14 y0 := (hLv.step wr wm (by decide)).step r3 (memAll (resMem rfl w)) (by decide)
    have st4 := blk 121 2 c15b rfl (by decide) y0 rfl (by simp [Result.obligs, c15b.res, Oblig.all])
    have r4 : RegsPreserved [.x26] y0 (c15b.res.toState y0) := resRegs rfl y0
    refine Sim.steps st3 1 le_rfl le_rfl (Sim.steps st4 2 le_rfl le_rfl (Sim.pure ?_))
    refine ⟨hLy0.step r4 (memAll (resMem rfl y0)) (by decide), ?_, ?_,
      (r4 .x23 (by decide)).trans ((r3 .x23 (by decide)).trans ((wr .x23 (by decide)).trans v23)),
      nodeKeep r4 (nodeKeep r3 wn (by decide)) (by decide)⟩
    · simp only [Result.toState_pc, c15b.res, E.eval, BinOp.eval, CmpOp.eval, y0_26]; decide
    · simp only [Result.toState_getReg, c15b.res, RegFile.get, E.eval, BinOp.eval, y0_26]; decide
  · rw [if_neg h14] at upc
    simp only [botM, botK, botB, if_neg h14]
    have uf := uf h14
    have us := us h14
    have st2 := blk 44 5 d6 rfl (by decide) u upc (by simp [Result.obligs, d6.res, Oblig.all])
    set v := d6.res.toState u with hv
    have vr : RegsPreserved [.x5, .x10, .x11] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have vpc : v.pc = 0x1628#64 := rfl
    have v22 := (vr .x22 (by decide)).trans ((ur _ (by decide)).trans h22)
    have v10 : v.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 0 := by
      simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, BinOp.eval, u9, u23, BitVec.reduceToNat, Nat.reduceMod]
      exact hdrLeaf r _ (by omega) hlf
    have v11 := (show v.getReg .x11 = u.getReg .x24 by simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval]).trans u24
    have vl : NodeRegs v .x12 .x13 .x14 q.1 := nodeKeep vr uf (by decide)
    have vr' : NodeRegs v .x15 .x16 .x17 q.2 := nodeKeep vr us (by decide)
    have hLv : Lv e r v := ⟨hFu.step vr (memAll vm) (by decide), (vr _ (by decide)).trans u9, (vr _ (by decide)).trans u24,
      fun h => (vr _ (by decide)).trans (u21 h), (vr _ (by decide)).trans u25, fun d hd => (vm _).trans (ud d hd)⟩
    have v23 := (vr .x23 (by decide)).trans u23
    clear_value v
    have ready : Ready e r q v := ⟨⟨hLv, v23⟩, ⟨v10, vl, vr'⟩, v11, v22⟩
    refine Sim.mono (K := 4 + (5 + ((if 1 ≤ r ∧ r < 14 then 351 else 35) + (1 + 0))))
      (B := (if 1 ≤ r ∧ r < 14 then 2 else 1) + 0) ?_ (by split_ifs <;> omega) (by omega) (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps st2 5 (by decide) (by decide) ?_)
    rw [← bind_pure (ftsVerifyMergeM _ _ _ _ _)]
    refine Sim.bind (mergeRunV (by omega : r < 14) vpc ready) ?_
    rintro y nd ⟨yl, ypc, yn⟩
    obtain ⟨t, st6, ht⟩ := roundC h14 yl.toLv ypc yl.leaf yn
    exact Sim.steps st6 1 le_rfl le_rfl (Sim.pure ht)

/-- Cost of one round, and of rounds `n - 1` down to 0. -/
def rK (r : Nat) : Nat := if r = 0 then 1974 else if r = 1 then 2290 else if r < 14 then 2060 else 1783
def rB (r : Nat) : Nat := if r = 0 then 40 else if r = 1 then 39 else if r < 14 then 39 else 45
def sumK : Nat → Nat | 0 => 0 | r + 1 => rK r + sumK r
def sumB : Nat → Nat | 0 => 0 | r + 1 => rB r + sumB r

private theorem cost_ok_0 : ∀ w ∈ CodeW.words 0, 309 + botK 0 w + 188 * roundL 0 + 23 * wk 0 w (roundL 0) ≤ rK 0 ∧
    botB 0 w + (roundL 0 + wk 0 w (roundL 0)) ≤ rB 0 := by decide +kernel
private theorem cost_ok_1 : ∀ w ∈ CodeW.words 1, 309 + botK 1 w + 188 * roundL 1 + 23 * wk 1 w (roundL 1) ≤ rK 1 ∧
    botB 1 w + (roundL 1 + wk 1 w (roundL 1)) ≤ rB 1 := by decide +kernel
private theorem cost_ok_2 : ∀ w ∈ CodeW.words 2, 309 + botK 2 w + 188 * roundL 2 + 23 * wk 2 w (roundL 2) ≤ rK 2 ∧
    botB 2 w + (roundL 2 + wk 2 w (roundL 2)) ≤ rB 2 := by decide +kernel
private theorem cost_ok_14 : ∀ w ∈ CodeW.words 14, 309 + botK 14 w + 188 * roundL 14 + 23 * wk 14 w (roundL 14) ≤ rK 14 ∧
    botB 14 w + (roundL 14 + wk 14 w (roundL 14)) ≤ rB 14 := by decide +kernel

theorem cost_ok : ∀ r < 15, ∀ w ∈ CodeW.words r, 309 + botK r w + 188 * roundL r + 23 * wk r w (roundL r) ≤ rK r ∧
    botB r w + (roundL r + wk r w (roundL r)) ≤ rB r := by
  intro r hr
  interval_cases r
  · exact cost_ok_0
  · exact cost_ok_1
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_2
  · exact cost_ok_14

/-- One round without the rest. -/
theorem round {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Rh e r q s) (hr : r < 15) {K B : Nat}
    {Q : MachineState → Node × Node → Prop} (hrec : ∀ t q', TopQ e r q' t → Sim t (ftsVerifyRoundsM gd p r q') (2 + K) B Q) :
    Sim s (ftsVerifyRoundsM gd p (r + 1) q) (rK r + K) (rB r + B) Q := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  obtain ⟨c1, c2⟩ := cost_ok r hr _ (digits_mem gd hr)
  have hlf := leaf_lt gd hr
  obtain ⟨t, k, c, hk, hc, st, hu, tpc, t22⟩ := roundA h hr
  rw [rounds_succ]
  obtain ⟨L, hL⟩ : ∃ L, roundL r = L + 1 := ⟨roundL r - 1, by omega⟩
  refine Sim.mono (K := 307 + (botK r (gd.ch.digits r) + ((188 * (L + 1) + 23 * wk r (gd.ch.digits r) (L + 1)) + (2 + K))))
    (B := botB r (gd.ch.digits r) + ((L + wk r (gd.ch.digits r) (L + 1)) + B)) ?_ (by rw [hL] at c1; omega) (by rw [hL] at c2; omega) (fun _ _ h => h)
  refine Sim.steps st 307 hk hc (Sim.bind (roundB hu hr tpc t22) fun u nd hH => ?_)
  rw [hL] at hlf ⊢
  rw [hL, Nat.add_sub_cancel] at hH
  exact Sim.bind (climb hr L _ nd u (by omega) hlf hH) hrec

/-- Rounds `n` down to 0. -/
theorem rounds {e : Env gd p} : ∀ (n : Nat) (q : Node × Node) (s : MachineState), n < 15 → Rh e n q s →
    Sim s (ftsVerifyRoundsM gd p (n + 1) q) (sumK (n + 1)) (sumB (n + 1)) (fun t q => Root e q t) := by
  intro n
  induction n with
  | zero =>
    intro q s _ h
    refine round h (by decide) (K := 0) (B := 0) fun t q' ht => ?_
    rw [ftsVerifyRoundsM]
    exact (Sim.pure (Q := fun t q => Root e q t) (by simpa only [TopQ, if_true] using ht)).mono (Nat.zero_le _) le_rfl (fun _ _ h => h)
  | succ r ih =>
    intro q s hr h
    refine round h hr (K := sumK (r + 1)) (B := sumB (r + 1)) fun t q' ht => ?_
    rw [TopQ, if_neg (Nat.succ_ne_zero r)] at ht
    have st := blk 123 2 d10 rfl (by decide) t ht.pc (by simp [Result.obligs, d10.res, Oblig.all])
    have ur : RegsPreserved [.x9] t (d10.res.toState t) := resRegs rfl t
    refine Sim.steps st 2 le_rfl le_rfl (ih q' _ (by omega) ⟨ht.fr.step ur (memAll (resMem rfl t)) (by decide), ?_, ?_, fun _ => nodeKeep ur ht.fst (by decide),
      fun _ => nodeKeep ur ht.snd (by decide)⟩)
    · simp only [Result.toState_pc, d10.res, E.eval, BinOp.eval, CmpOp.eval, ht.x9]
      have h14 : r < 14 := by omega
      clear * - h14; revert r; decide
    · simp only [Result.toState_getReg, d10.res, RegFile.get, E.eval, BinOp.eval, ht.x9]
      clear * - hr
      rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        bv_ofNat_toNat_of_lt (by omega)]; rfl

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end -- FtsVerRound

section -- FtsVerTree
/-! # `bgs_verify`: the tree over the round-0 owners, entry and return -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

shrincs_block b0  := symRun {} (cut 0 2)   0x1564#64 8
shrincs_block e1  := symRun {} (cut 125 7) 0x1758#64 16
shrincs_block e2  := symRun {} (cut 132 1) 0x1774#64 8
shrincs_block e4b := symRun {} (cut 133 1) 0x1778#64 8
shrincs_block e5  := symRun {} (cut 134 3) 0x177c#64 16
shrincs_block e7b := symRun {} (cut 137 1) 0x1788#64 8

private def msPre  : List (BitVec 32) := CODE_vf_merkle_step.take 6
private def msMid  : List (BitVec 32) := (CODE_vf_merkle_step.drop 6).take 1
private def msTail : List (BitVec 32) := (CODE_vf_merkle_step.drop 7).take 4

shrincs_block msPreSym  := symRun {} msPre  VF_PC_vf_merkle_step 16
shrincs_block msMidSym  := symRun {} msMid  (VF_PC_vf_merkle_step + 24#64) 8
shrincs_block msTailSym := symRun {} msTail (VF_PC_vf_merkle_step + 28#64) 8

private theorem vf_merkle_tail_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_merkle_step + 28#64) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      t.getReg .x20 = s.getReg .x10 ∧ t.getReg .x21 = s.getReg .x11 ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      RegsPreserved [.x20, .x21, .x26] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have st := symRun_sound msTailSym (by simpa [msTail] using CodeAt.sub codeAt_VF_vf_merkle_step 7 4 (by decide)) s hpc
    (by simp [Result.obligs, msTailSym.res, Oblig.all])
  refine ⟨msTailSym.res.toState s, st, ?_, rfl, rfl, rfl, SymState.regsPreserved (by decide) s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, msTailSym.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl

/-- In the loop `bgs_top_loop` with `h` levels: node `cur` of height `k` in `x20/x21`, cursor in `x27`. -/
structure Tr (e : Env gd p) (h k idx : Nat) (cur : Node) (s : MachineState) : Prop where
  fr : Fr e s
  x23 : s.getReg .x23 = BitVec.ofNat 64 h
  x27 : s.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * k)
  x26 : s.getReg .x26 = BitVec.ofNat 64 k
  x25 : s.getReg .x25 = BitVec.ofNat 64 idx
  x20 : s.getReg .x20 = nodeLo0 cur
  x21 : s.getReg .x21 = nodeLo1 cur
  hhi : nodeHiBit cur = 0

private theorem mask_nonneg (b : Nat) (hb : b ≤ 19) : (BitVec.ofNat 64 (2 ^ b - 1)).slt 0#64 = false := by
  interval_cases b <;> decide

/-- A path node (plus non-negativity of its mask `< 2^19 < 2^63`). -/
theorem sibW {e : Env gd p} {s : MachineState} (h : Fr e s) {j : Nat} (hj : j < 36) (cur : Node) :
    (∀ k ≤ 24, k % 8 = 0 → accessValid (BitVec.ofNat 64 (32 * j + (0x30a0 + k))) 8 = true) ∧
      (s.getMem (BitVec.ofNat 64 (32 * j + 0x30b8))).slt 0#64 = false ∧
      s.getMem (BitVec.ofNat 64 (32 * j + 0x30a0)) ||| (s.getMem (BitVec.ofNat 64 (32 * j + 0x30b8)) &&& nodeLo0 cur) = nodeLo0 (sibAt gd.pos p j cur) ∧
      s.getMem (BitVec.ofNat 64 (32 * j + 0x30a8)) = nodeLo1 (sibAt gd.pos p j cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p j cur)) := by
  have g := e.sl.join (fun j => (e.hd j).trans (by decide)) hj cur
  have hm := (e.sl j hj).mask
  rw [show mnodeA j = 32 * j + 0x30a0 by unfold mnodeA; omega] at g
  rw [show mnodeA j + 24 = 32 * j + 0x30b8 by unfold mnodeA; omega] at hm
  rw [show 32 * j + 0x30a0 + 24 = 32 * j + 0x30b8 by omega, show 32 * j + 0x30a0 + 8 = 32 * j + 0x30a8 by omega] at g
  refine ⟨fun k hk h8 => valid8 (by omega) (by unfold MEMORY_BYTES; omega), ?_, ?_, ?_, g.2.2⟩
  · rw [h.get _ (by omega), hm]; exact mask_nonneg _ (slotBits_le gd.pos j)
  · rw [h.get _ (by omega), h.get _ (by omega)]; exact g.1
  · rw [h.get _ (by omega)]; exact g.2.1

theorem shl5 {j : Nat} (hj : j < 36) (k : Nat) : BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + k) := by
  rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem shl5' {j : Nat} (hj : j < 36) (k : Nat) : 0x30a0#64 + BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + (0x30a0 + k)) := by
  rw [BitVec.add_comm 0x30a0#64, show (0x30a0#64 : Word) = BitVec.ofNat 64 0x30a0 from rfl, shl5 hj, bv_ofNat_add, Nat.add_assoc]

/-- The path node as `bgs_top_loop` and the tail compute it. -/
theorem sibX {e : Env gd p} {s : MachineState} (h : Fr e s) {j : Nat} (hj : j < 36) (cur : Node) :
    (accessValid (0x30a0#64 + BitVec.ofNat 64 j <<< 5) 8 = true ∧ accessValid (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 8#64) 8 = true ∧
      accessValid (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 24#64) 8 = true) ∧
    (s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 24#64)).slt 0#64 = false ∧
    s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5) ||| (s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 24#64) &&& nodeLo0 cur) = nodeLo0 (sibAt gd.pos p j cur) ∧
      s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 8#64) = nodeLo1 (sibAt gd.pos p j cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p j cur)) := by
  obtain ⟨va, mpos, m1, m2, m3⟩ := sibW h hj cur
  have q0 := shl5' hj 0
  have q1 := shl5' hj 8
  have q2 := shl5' hj 24
  rw [BitVec.add_zero] at q0
  rw [q1, q2, q0]
  exact ⟨⟨va 0 (by omega) (by omega), va 8 (by omega) (by omega), va 24 (by omega) (by omega)⟩, mpos, m1, m2, m3⟩

/-- Both children in order, at `0x1778` (via `vf_sib_step` + `vf_sib_ord`). -/
theorem treeA {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x1774#64) (hk : k < 36)
    (hi : idx < 4096) :
    ∃ t n, n ≤ 29 ∧ Steps verifyImage s n n t ∧ Fr e t ∧ t.getReg .x23 = BitVec.ofNat 64 h ∧
      t.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * (k + 1)) ∧ t.getReg .x26 = BitVec.ofNat 64 k ∧
      t.getReg .x25 = BitVec.ofNat 64 idx ∧
      t.pc = 0x1778#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur (sibAt gd.pos p k cur)).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur (sibAt gd.pos p k cur)).2 ∧ nodeHiBit (sibAt gd.pos p k cur) = 0 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨⟨va, vb, vc⟩, mpos, m1, m2, m3⟩ := sibX H.fr hk cur
  have heq5 : 0x30a0#64 + BitVec.ofNat 64 k <<< 5 = BitVec.ofNat 64 (0x30a0 + 32 * k) := by
    have q0 := shl5' hk 0; rw [BitVec.add_zero, Nat.add_zero] at q0; rw [q0]; congr 1; omega
  rw [heq5] at va vb vc mpos m1 m2
  have st1a := blk 132 1 e2 rfl (by decide) s hpc (by simp [Result.obligs, e2.res, Oblig.all])
  set u0 := e2.res.toState s with hu0
  have ur0 : RegsPreserved [.x29] s u0 := resRegs rfl s
  have um0 : ∀ a, u0.getMem a = s.getMem a := resMem rfl s
  have u0_29 : u0.getReg .x29 = 0x1778#64 := rfl
  obtain ⟨u, st1b, upc, u5, u27_raw, ur1, um1⟩ := vf_sib_step_spec u0 rfl _ ((ur0 .x27 (by decide)).trans H.x27)
  have ur : RegsPreserved [.x5, .x27, .x29] s u := ur0.trans ur1 (by decide) (by decide)
  have um : ∀ a, u.getMem a = s.getMem a := fun a => (um1 a).trans (um0 a)
  have ufr : Fr e u := H.fr.step ur (memAll um) (by decide)
  have u23 : u.getReg .x23 = BitVec.ofNat 64 h := (ur _ (by decide)).trans H.x23
  have u27 : u.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * (k + 1)) := by
    rw [u27_raw, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have u26 : u.getReg .x26 = BitVec.ofNat 64 k := (ur _ (by decide)).trans H.x26
  have u25 : u.getReg .x25 = BitVec.ofNat 64 idx := (ur _ (by decide)).trans H.x25
  have u29 : u.getReg .x29 = 0x1778#64 := (ur1 .x29 (by decide)).trans u0_29
  have u20 : u.getReg .x20 = nodeLo0 cur := (ur .x20 (by decide)).trans H.x20
  have u21 : u.getReg .x21 = nodeLo1 cur := (ur .x21 (by decide)).trans H.x21
  have hhi0 : nodeHiBit (sibAt gd.pos p k cur) = 0 := by
    have hlt : nodeHiBit (sibAt gd.pos p k cur) < 2 := nodeHiBit_lt2 _
    have := congrArg BitVec.toNat m3.symm
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    exact this
  obtain ⟨t, n, hn, st2, tpc, o1, o2, tr, tm⟩ := vf_sib_ht_spec u upc idx (by omega) (BitVec.ofNat 64 (0x30a0 + 32 * k)) cur (sibAt gd.pos p k cur)
    u5 u25 u20 u21 H.hhi va vb vc (by rw [um]; exact mpos) (by rw [um, um]; exact m1) (by rw [um]; exact m2) hhi0
  exact ⟨t, 1 + 2 + n, by omega, (st1a.trans st1b).trans st2, ufr.step tr (memAll tm) (by decide), (tr _ (by decide)).trans u23,
    (tr _ (by decide)).trans u27, (tr _ (by decide)).trans u26, (tr _ (by decide)).trans u25,
    by rw [tpc, u29]; rfl, o1, o2, hhi0, fun a => (tm a).trans (um a)⟩

/-- One hashed level via `vf_merkle_step`. -/
theorem treeB {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x1774#64) (hk : k < h) (hh : h < 36 - 4)
    (hi : idx < 4096) :
    Sim s (do let ans ← hQuery (wireBgsMerkle gd.pos.nat k (idx / 2) (order idx cur (sibAt gd.pos p k cur)).1 (order idx cur (sibAt gd.pos p k cur)).2)
              pure (merkleNodeOf ans)) (29 + (1 + (3 + (6 + (16 + (1 + (16 + (4 + (1 + 0))))))))) (1 + 0)
      (fun t nd => Tr e h (k + 1) (idx / 2) nd t ∧ t.pc = 0x1774#64) := by
  obtain ⟨t, n, hn, st0, tfr, t23, t27, t26, t25, tpc, hl, hr, -, -⟩ := treeA H hpc (by omega) hi
  refine Sim.steps st0 29 hn hn ?_
  have stB := blk 133 1 e4b rfl (by decide) t tpc (by simp [Result.obligs, e4b.res, Oblig.all])
  refine Sim.steps stB 1 le_rfl le_rfl ?_
  have tBpc : (e4b.res.toState t).pc = 0x177c#64 := by
    simp only [Result.toState_pc, e4b.res, E.eval, CmpOp.eval, t26, t23]
    have hne : BitVec.ofNat 64 k ≠ BitVec.ofNat 64 h := fun e => by
      replace e := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at e; omega
    simp [hne]
  have rB : RegsPreserved [] t (e4b.res.toState t) := resRegs rfl t
  have tfr := tfr.step rB (memAll (resMem rfl t)) (by decide)
  have t23 := (rB _ (by decide)).trans t23
  have t27 := (rB _ (by decide)).trans t27
  have t26 := (rB _ (by decide)).trans t26
  have t25 := (rB _ (by decide)).trans t25
  have hl := nodeKeep rB hl (by decide)
  have hr := nodeKeep rB hr (by decide)
  generalize e4b.res.toState t = t at *
  have st1 := blk 134 3 e5 rfl (by decide) t tBpc (by simp [Result.obligs, e5.res, Oblig.all])
  refine Sim.steps st1 3 (by decide) (by decide) ?_
  set u0 := e5.res.toState t with hu0
  have ur0 : RegsPreserved [.x10, .x11, .x29] t u0 := resRegs rfl t
  have u0_29 : u0.getReg .x29 = 0x1788#64 := rfl
  have u0_10 : u0.getReg .x10 = 1536#64 := rfl
  have hw1 : bgsWord1 gd.pos.nat 0 0 = gd.pos.nat := by
    unfold bgsWord1; rw [Nat.mod_eq_of_lt (lt_trans (posNat_lt gd.pos) (by decide))]; simp
  have u0_11 : u0.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 0) := by
    rw [hw1]; exact (show u0.getReg .x11 = t.getReg .x8 by simp only [hu0, Result.toState_getReg, e5.res, RegFile.get, E.eval]).trans tfr.x8
  have stPre := symRun_sound msPreSym (by simpa [msPre] using CodeAt.sub codeAt_VF_vf_merkle_step 0 6 (by decide)) u0 rfl
    (by simp [Result.obligs, msPreSym.res, Oblig.all])
  refine Sim.steps stPre 6 (by decide) (by decide) ?_
  set u := msPreSym.res.toState u0 with hu
  have ur1 : RegsPreserved [.x1, .x5, .x10, .x25] u0 u := SymState.regsPreserved (by decide) u0 _
  have um1 : ∀ a, u.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  have ur : RegsPreserved [.x1, .x5, .x10, .x11, .x25, .x29] t u := ur0.trans ur1 (by decide) (by decide)
  have u1 : u.getReg .x1 = VF_PC_vf_merkle_step + 24#64 := by simp only [hu, Result.toState_getReg, msPreSym.res, RegFile.get, E.eval]; rfl
  have u29 : u.getReg .x29 = 0x1788#64 := (ur1 .x29 (by decide)).trans u0_29
  have hsr : BitVec.ofNat 64 idx >>> 1 = BitVec.ofNat 64 (idx / 2) := shr1 idx (by omega)
  have u0_25 : u0.getReg .x25 = BitVec.ofNat 64 idx := (ur0 .x25 (by decide)).trans t25
  have u0_26 : u0.getReg .x26 = BitVec.ofNat 64 k := (ur0 .x26 (by decide)).trans t26
  have u25 : u.getReg .x25 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, msPreSym.res, RegFile.get, E.eval, BinOp.eval, u0_25, BitVec.reduceToNat, Nat.reduceMod, hsr]
  have u10 : u.getReg .x10 = packHdr0 0 KIND_BGS_MERKLE 0 (idx / 2) k 0 0 := by
    simp only [hu, Result.toState_getReg, msPreSym.res, RegFile.get, E.eval, BinOp.eval, u0_10, u0_25, u0_26, BitVec.reduceToNat, Nat.reduceMod, hsr]
    rw [BitVec.or_comm 1536#64]; exact hdrMerkle _ _ (by omega) (by omega)
  have u11 : u.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 0) := (ur1 .x11 (by decide)).trans u0_11
  have ufr : Fr e u := tfr.step ur (memAll fun a => (um1 a).trans (resMem rfl t a)) (by decide)
  have u23 := (ur _ (by decide)).trans t23
  have u27 := (ur _ (by decide)).trans t27
  have u26 := (ur _ (by decide)).trans t26
  have ul := nodeKeep ur hl (by decide)
  have ur' := nodeKeep ur hr (by decide)
  have upc : u.pc = VF_PC_hash_merge_m := rfl
  clear_value u
  have hmc : Sim u (hQuery (wireBgsMerkle gd.pos.nat k (idx / 2) (order idx cur (sibAt gd.pos p k cur)).1 (order idx cur (sibAt gd.pos p k cur)).2)) 16 1
      (fun t ans => t.pc = u.getReg .x1 &&& ~~~1#64 ∧ (t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) ∧ RegsPreserved hashMergeMClob u t ∧ MemEqOutside vfHashBufRange u t) := by
    refine (hashMergeN_z56 u upc ((ufr.gp .x3 (by decide)).trans e.hgp) ufr.z48 ufr.z56 KIND_BGS_MERKLE 0 _ (idx / 2) k 0 _ _ u10 u11 ul.1 ul.2.1 ul.2.2 ur'.1 ur'.2.1 ur'.2.2).conseq (by decide) ?_
    rintro t a c ⟨h1, h2, h3, h4, _, _, h6, h7, rfl⟩ _
    exact ⟨⟨h1, ⟨h2, h3, h4⟩, h6, h7⟩, by simp only [Cost]; constructor <;> omega⟩
  refine Sim.bind hmc ?_
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  have vfr := ufr.step vr (hash_callRg vme) (by decide)
  have stMid := symRun_sound msMidSym (by simpa [msMid] using CodeAt.sub codeAt_VF_vf_merkle_step 6 1 (by decide)) v (vpc.trans rfl)
    (by simp [Result.obligs, msMidSym.res, Oblig.all])
  refine Sim.steps stMid 1 (by decide) (by decide) ?_
  set w := msMidSym.res.toState v with hw
  have wr : RegsPreserved [.x1] v w := SymState.regsPreserved (by decide) v _
  have wm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have w1 : w.getReg .x1 = VF_PC_vf_merkle_step + 28#64 := by simp only [hw, Result.toState_getReg, msMidSym.res, RegFile.get, E.eval]; rfl
  have wpc : w.pc = VF_PC_hout_nodem := rfl
  have wfr := vfr.step wr (memAll wm) (by decide)
  simp only [← wm] at vm
  clear_value w
  obtain ⟨x, st3, xpc, x1, x2, x3, xr, xm⟩ := houtNodeM_specV codeAt_VF_hout_nodem w wpc ((wfr.gp .x3 (by decide)).trans e.hgp) ans vm.1 vm.2.1 vm.2.2
  rw [w1] at xpc
  have xfr := wfr.step xr (memAll xm) (by decide)
  refine Sim.steps st3 16 (by decide) (by decide) ?_
  obtain ⟨y, stT, ypc, y20, y21, y26, ry, my⟩ := vf_merkle_tail_spec x (xpc.trans rfl)
  refine Sim.steps stT 4 (by decide) (by decide) ?_
  have kp : ∀ r ∈ ([Reg.x23, .x27, .x25, .x26, .x29] : List Reg), x.getReg r = u.getReg r := fun r hr => by
    have h3 : r ∉ houtNodeC1Clob := by revert hr; cases r <;> decide
    have h4 : r ∉ ([Reg.x1] : List Reg) := by revert hr; cases r <;> decide
    have h5 : r ∉ hashMergeMClob := by revert hr; cases r <;> decide
    rw [xr r h3, wr r h4, vr r h5]
  have ypc' : y.pc = 0x1788#64 := by rw [ypc, kp .x29 (by decide), u29]; rfl
  have stJ := blk 137 1 e7b rfl (by decide) y ypc' (by simp [Result.obligs, e7b.res, Oblig.all])
  refine Sim.steps stJ 1 (by decide) (by decide) (Sim.pure ?_)
  have rz : RegsPreserved [] y (e7b.res.toState y) := resRegs rfl y
  have yfr := xfr.step ry (memAll my) (by decide)
  have h26 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
  refine ⟨⟨yfr.step rz (memAll (resMem rfl y)) (by decide),
    (rz _ (by decide)).trans ((ry _ (by decide)).trans ((kp .x23 (by decide)).trans u23)),
    (rz _ (by decide)).trans ((ry _ (by decide)).trans ((kp .x27 (by decide)).trans u27)),
    (rz _ (by decide)).trans (y26.trans (by rw [kp .x26 (by decide), u26, h26])),
    (rz _ (by decide)).trans ((ry _ (by decide)).trans ((kp .x25 (by decide)).trans u25)),
    (rz _ (by decide)).trans (y20.trans x1),
    (rz _ (by decide)).trans (y21.trans x2),
    merkle_hiBit_zero (inMerkle_merkleNodeOf ans)⟩, rfl⟩

theorem climb_succ (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) (n k idx : Nat) (cur : Node) :
    climbM ask sib (n + 1) k idx cur = (do let ans ← hQuery (ask k (idx / 2) (order idx cur (sib k cur)).1 (order idx cur (sib k cur)).2); pure (merkleNodeOf ans)) >>=
      climbM ask sib n (k + 1) (idx / 2) := by
  simp only [climbM, bind_assoc, pure_bind]

/-- The loop: `n + 1` levels left. -/
theorem tree {e : Env gd p} {h : Nat} (hh : h < 36 - 4) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState), k + (n + 1) = h → idx < 4096 →
    Tr e h k idx cur s → s.pc = 0x1774#64 →
    Sim s (climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (n + 1) k idx cur) (79 * (n + 1)) (n + 1) (fun t nd =>
      Tr e h h (idx / 2 ^ (n + 1)) nd t ∧ t.pc = 0x1774#64)
  | 0, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]; simp only [climbM]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 0) (B' := 0) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc⟩
    refine Sim.pure ⟨?_, tpc⟩
    have : k + 1 = h := by omega
    rw [pow_one, ← this]; rw [← this] at hT; exact hT
  | n + 1, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 79 * (n + 1)) (B' := n + 1) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc⟩
    refine (tree hh n (k + 1) (idx / 2) nd t (by omega) (by omega) hT tpc).mono le_rfl le_rfl ?_
    intro u a hu
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hu

/-- The pair below the root: falls directly into `ht_verify` with `(L, R)` in `x12..x17` and `x27 = 0x30a0 + 32*(h+1)`. -/
theorem tail {e : Env gd p} {h idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h h idx cur s) (hpc : s.pc = 0x1774#64) (hh : h < 36)
    (hi : idx < 4096) :
    ∃ t n c, n ≤ 30 ∧ c ≤ 30 ∧ Steps verifyImage s n c t ∧ t.pc = VF_PC_ht_verify ∧
      RegsPreserved allClob e.s0 t ∧ MemEqOutside callRg e.s0 t ∧ NodeRegs t .x12 .x13 .x14 (order idx cur (sibAt gd.pos p h cur)).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur (sibAt gd.pos p h cur)).2 ∧ t.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * (h + 1)) ∧
      nodeHiBit (order idx cur (sibAt gd.pos p h cur)).1 = 0 ∧ nodeHiBit (order idx cur (sibAt gd.pos p h cur)).2 = 0 := by
  obtain ⟨u, n0, hn0, st0, ufr, u23, u27, u26, _, upc, hl, hr, hshi, -⟩ := treeA H hpc hh hi
  have stB := blk 133 1 e4b rfl (by decide) u upc (by simp [Result.obligs, e4b.res, Oblig.all])
  have rB : RegsPreserved [] u (e4b.res.toState u) := resRegs rfl u
  have vBpc : (e4b.res.toState u).pc = VF_PC_ht_verify := by
    simp only [Result.toState_pc, e4b.res, E.eval, CmpOp.eval, u26, u23]; simp
  have vfr := ufr.step rB (memAll (resMem rfl u)) (by decide)
  have hord : nodeHiBit (order idx cur (sibAt gd.pos p h cur)).1 = 0 ∧ nodeHiBit (order idx cur (sibAt gd.pos p h cur)).2 = 0 := by
    unfold order; split_ifs <;> (first | exact ⟨H.hhi, hshi⟩ | exact ⟨hshi, H.hhi⟩)
  exact ⟨e4b.res.toState u, n0 + 1, n0 + 1, by omega, by omega, st0.trans stB, vBpc, vfr.gp, vfr.mem,
    nodeKeep rB hl (by decide), nodeKeep rB hr (by decide), (rB _ (by decide)).trans u27, hord.1, hord.2⟩

/-- Entry: load the position, start with round 14 (zero stack!). -/
theorem entry {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = VF_PC_bgs_verify) :
    ∃ t, Steps verifyImage s 2 2 t ∧ Rh e 14 0 t := by
  subst hs
  have s3 : e.s0.getReg .x3 = 0x1000#64 := e.hgp
  have st := blk 0 2 b0 rfl (by decide) e.s0 hpc (by simp [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, s3]; decide)
  have vr : RegsPreserved [.x8, .x9] e.s0 (b0.res.toState e.s0) := resRegs rfl e.s0
  have vm : ∀ a, (b0.res.toState e.s0).getMem a = e.s0.getMem a := resMem rfl e.s0
  refine ⟨_, st, ⟨?_, memAll vm, vr.mono (by decide)⟩, rfl, ?_, fun h => absurd rfl h, fun h => absurd rfl h⟩
  · simp only [Result.toState_getReg, b0.res, RegFile.get, E.eval, BinOp.eval, s3]; exact e.dg.pos
  · simp only [Result.toState_getReg, b0.res, RegFile.get, E.eval]

/-- From the top of round 0 to the tree loop (calls `vf_merkle_step + 28` to set `x20/x21/x26`). -/
theorem mid {e : Env gd p} {s : MachineState} {cur : Node} (h0 : Lv e 0 s) (hpc : s.pc = 0x1750#64) (hn : NodeRegs s .x10 .x11 .x12 cur) (hhi : nodeHiBit cur = 0) :
    ∃ t, Steps verifyImage s 13 13 t ∧ Tr e (gd.pos.uLog - 1) 0 (gd.owner 0) cur t ∧ t.pc = 0x1774#64 := by
  have st0 := blk 123 2 d10 rfl (by decide) s hpc (by simp [Result.obligs, d10.res, Oblig.all])
  have r0 : RegsPreserved [.x9] s (d10.res.toState s) := resRegs rfl s
  have h := h0.toFr.step r0 (memAll (resMem rfl s)) (by decide)
  have hpc' : (d10.res.toState s).pc = 0x1758#64 := by
    simp only [Result.toState_pc, d10.res, E.eval, BinOp.eval, CmpOp.eval, h0.x9]; decide
  replace hn := nodeKeep r0 hn (by decide)
  generalize d10.res.toState s = s' at *
  have h1 : s'.getMem 4368#64 = BitVec.ofNat 64 (gd.owner 0) := (h.get 4368 (by omega)).trans e.dg.own0
  have h2 : s'.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := (h.get 4376 (by omega)).trans e.dg.uLog
  have s3 : s'.getReg .x3 = 0x1000#64 := (h.gp .x3 (by decide)).trans e.hgp
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have st := blk 125 7 e1 rfl (by decide) s' hpc' (by simp [Result.obligs, e1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, s3]; decide)
  set u := e1.res.toState s' with hu
  have tr : RegsPreserved [.x23, .x25, .x26, .x27, .x29] s' u := resRegs rfl s'
  have um : ∀ a, u.getMem a = s'.getMem a := resMem rfl s'
  have u29 : u.getReg .x29 = 0x1774#64 := rfl
  have u26 : u.getReg .x26 = 0xffffffffffffffff#64 := rfl
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (gd.pos.uLog - 1) := by
    simp only [hu, Result.toState_getReg, e1.res, RegFile.get, E.eval, BinOp.eval, s3]
    change s'.getMem 4376#64 + 18446744073709551615#64 = _
    rw [h2, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      bv_ofNat_toNat_of_lt (by omega)]
  have u27 : u.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * 0) := by
    simp only [hu, Result.toState_getReg, e1.res, RegFile.get, E.eval]
  have u25 : u.getReg .x25 = BitVec.ofNat 64 (gd.owner 0) := by
    simp only [hu, Result.toState_getReg, e1.res, RegFile.get, E.eval, BinOp.eval, s3]; exact h1
  obtain ⟨v, stT, vpc, v20, v21, v26, rv, mv⟩ := vf_merkle_tail_spec u rfl
  have hFu := h.step tr (memAll um) (by decide)
  refine ⟨v, Steps.of_eq ((st0.trans st).trans stT) rfl rfl,
    ⟨hFu.step rv (memAll mv) (by decide),
     (rv _ (by decide)).trans u23,
     (rv _ (by decide)).trans u27,
     by rw [v26, u26]; rfl,
     (rv _ (by decide)).trans u25,
     v20.trans ((tr .x10 (by decide)).trans hn.1),
     v21.trans ((tr .x11 (by decide)).trans hn.2.1),
     hhi⟩,
    by rw [vpc, u29]; rfl⟩

/-- The whole routine. -/
theorem whole {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = VF_PC_bgs_verify) :
    Sim s (ftsVerifyM gd p) 31300 600 (fun t r => t.pc = VF_PC_ht_verify ∧
      RegsPreserved allClob e.s0 t ∧ MemEqOutside callRg e.s0 t ∧ NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0) := by
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have how := owner_lt gd 0
  obtain ⟨n, hn⟩ : ∃ n, gd.pos.uLog - 1 = n + 1 := ⟨gd.pos.uLog - 2, by omega⟩
  have hK : sumK (14 + 1) ≤ 30767 ∧ sumB (14 + 1) ≤ 592 := by decide
  obtain ⟨t, st, ht⟩ := entry (e := e) hs hpc
  have hE : ftsVerifyM gd p = (ftsVerifyRoundsM gd p ROUNDS 0 >>= fun t =>
      (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) 0 t.1 t.2); pure (merkleNodeOf ans)) >>= fun r =>
      climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (gd.pos.uLog - 1) 0 (gd.owner 0) r >>= fun nd =>
      pure (order (gd.owner 0 / 2 ^ (gd.pos.uLog - 1)) nd (sibAt gd.pos p (gd.pos.uLog - 1) nd))) := by
    simp only [ftsVerifyM, bind_assoc, pure_bind]
  rw [hE]
  refine Sim.mono (K := 2 + (sumK (14 + 1) + ((10 + (3 + (2 + (16 + (22 + (7 + 0)))))) + (13 + (79 * (n + 1) + (30 + 0)))))) (B := sumB (14 + 1) + (1 + 0 + (n + 1 + 0))) ?_
    (by omega) (by omega) (fun _ _ h => h)
  refine Sim.steps st 2 le_rfl le_rfl (Sim.bind (rounds 14 0 t (by decide) ht) ?_)
  rintro u q hR
  refine Sim.bind (rootN hR) ?_
  rintro u' r ⟨hF, un, upc, uhi⟩
  obtain ⟨v, st2, hT, vpc⟩ := mid hF upc un uhi
  refine Sim.steps st2 13 le_rfl le_rfl ?_
  rw [hn] at hT ⊢
  refine Sim.bind (tree (by omega) n 0 (gd.owner 0) r v (by omega) (by omega) hT vpc) ?_
  rintro w nd ⟨hW, wpc⟩
  obtain ⟨x, n', c, h1, h2, st3, h3, h5, h6, h7, h8, h9, h10, h11⟩ := tail hW wpc (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  have huEq : n + 1 + 1 = gd.pos.uLog := by omega
  rw [huEq] at h9
  exact Sim.steps st3 30 h1 h2 (Sim.pure ⟨h3, h5, h6, h7, h8, h9, h10, h11⟩)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end -- FtsVerTree

section -- FtsVer
/-! # Lane V1: `bgs_verify` (stackless 138w, cursor in `x27`) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem bgsVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_bgs_verify) (hx2 : s.getReg .x2 = 0x2000#64) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (gd : GoodDigest) (p : ParsedSig) (hro : VfRodataAt s) (hsig : SigInMemV s p)
    (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hdig : ∀ j, p.hi j < 135) (hnon : p.non 4 < 128) :
    SimRun verifyImage s (ftsVerifyM gd p) 31300 (fun t r c =>
      (t.pc = VF_PC_ht_verify ∧ RegsPreserved allClob s t ∧
        MemEqOutside [(0x1000, 0x1030), (0x1040, 0x1060), (0x1240, 0x1260)] s t) ∧ NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0 ∧ Cost c 31300 600) := by
  let e : FtsVerP.Env gd p := ⟨s, hx2, hgp, htp, hz48, hz56, hro, hsig, hgd, hsl, hdig, hnon⟩
  refine SimRun.conseq (FtsVerP.whole (e := e) rfl hpc) (by decide) ?_
  rintro t r c ⟨⟨h1, h3, h4, h5, h6, h7, h8, h9⟩, hc⟩ _
  exact ⟨⟨h1, h3, h4⟩, h5, h6, h7, h8, h9, hc⟩

end ShrincsGolfCandidate.S2769.Machine
end -- FtsVer
