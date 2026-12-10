import ShrincsGolfCandidate.Match.Machine.FtsVerBase

/-! # `bgs_verify`: one level of an owner tree, and the climb -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_bgs_verify CODE_run_chain CODE_hash_merge_m CODE_hout_nodem CODE_hout_node_c1 CODE_unrank_cw
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

abbrev cut (off n : Nat) : List (BitVec 32) := (CODE_bgs_verify.drop off).take n
shrincs_block c1 := symRun {} (cut 64 4) 0x1cc0#64 40
shrincs_block c2 := symRun {} (cut 69 15) 0x1cd4#64 40
shrincs_block c3 := symRun {} (cut 84 3) 0x1d10#64 40
shrincs_block c4 := symRun {} (cut 87 24) 0x1d1c#64 40
shrincs_block c5 := symRun {} (cut 111 2) 0x1d7c#64 40
shrincs_block c6e := symRun {} (cut 113 7) 0x1d84#64 40
shrincs_block c6o := symRun {} (cut 120 6) 0x1da0#64 40
shrincs_block c7 := symRun {} (cut 126 2) 0x1db8#64 40
shrincs_block c8 := symRun {} (cut 128 1) 0x1dc0#64 40
shrincs_block c9 := symRun {} (cut 129 7) 0x1dc4#64 40
shrincs_block c10 := symRun {} (cut 136 10) 0x1de0#64 40
shrincs_block c10n := symRun {} (cut 146 3) 0x1e08#64 40
shrincs_block c10j := symRun {} (cut 149 1) 0x1e14#64 40
shrincs_block c11 := symRun {} (cut 150 2) 0x1e18#64 40
shrincs_block c12 := symRun {} (cut 152 1) 0x1e20#64 40
shrincs_block c13 := symRun {} (cut 153 1) 0x1e24#64 40
shrincs_block c14 := symRun {} (cut 154 2) 0x1e28#64 40
shrincs_block c15 := symRun {} (cut 156 5) 0x1e30#64 40

/-- Head of `bv_climb_loop`, level `d`. -/
structure Hd (e : Env gd p) (r d idx : Nat) (cur : Node) (s : MachineState) : Prop where
  lv : Lv e r s
  pc : s.pc = 0x1cc0#64
  x25 : s.getReg .x25 = BitVec.ofNat 64 (roundL r - 1 - d)
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x18 .x19 .x20 cur

/-- Registers of one level after its set-up. -/
structure Mid (e : Env gd p) (r d idx : Nat) (s : MachineState) : Prop where
  lv : Lv e r s
  x25 : s.getReg .x25 = BitVec.ofNat 64 (roundL r - 1 - d)
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  x26 : s.getReg .x26 = BitVec.ofNat 64 d
  x27 : s.getReg .x27 = BitVec.ofNat 64 (cap r d)

theorem Mid.step {e : Env gd p} {r d idx : Nat} {s t : MachineState} (h : Mid e r d idx s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x9, .x24, .x21, .x25, .x23, .x26, .x27], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Mid e r d idx t where
  lv := h.lv.step hr hm (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x25 := (hr _ (hc _ (by simp))).trans h.x25
  x23 := (hr _ (hc _ (by simp))).trans h.x23
  x26 := (hr _ (hc _ (by simp))).trans h.x26
  x27 := (hr _ (hc _ (by simp))).trans h.x27

theorem byteAt (s : MachineState) (a b : Nat) (h8 : a % 8 = 0) (hb : b < 8) (ha : a + 8 < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (a + b)) = extractByte (s.getMem (BitVec.ofNat 64 a)) b := by
  have e := bv_ofNat_toNat_of_lt (n := a) (by omega)
  have h := getByte_aligned_eq s (BitVec.ofNat 64 a) (by rw [e]; exact h8) 0 b hb (by rw [e]; omega)
  rw [e, Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h
  exact h

/-- Chain of the current node. -/
theorem lvlA {e : Env gd p} {r d idx : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 4096) :
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d idx 0 (cap r d) cur) (20 + (26 + 21 * cap r d)) (cap r d) (fun t a =>
      Mid e r d idx t ∧ t.pc = 0x1d10#64 ∧ NodeRegs t .x10 .x11 .x12 a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le r hr d (by omega)
  have hrnd := h.lv.rnd
  -- level number and cap address
  have hob : c1.res.obligs s := by
    simp only [Result.obligs, c1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2, and_true]
    exact e.slotOk (k := 104) (by omega) (by omega)
  have st1 := blk 64 4 c1 rfl (by decide) s h.pc hob
  set u := c1.res.toState s with hu
  have ur : RegsPreserved [.x5, .x26] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hdd : BitVec.ofNat 64 (roundL r) - BitVec.ofNat 64 (roundL r - 1 - d) + 18446744073709551615#64 = BitVec.ofNat 64 d := by
    rw [bv_ofNat_sub (by omega) (by omega), show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
    congr 1; omega
  have u26 : u.getReg .x26 = BitVec.ofNat 64 d := by
    simp only [hu, Result.toState_getReg, c1.res, RegFile.get, E.eval, BinOp.eval, h.lv.x21, h.x25]; exact hdd
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (RO_RND + 8 * r + d) := by
    simp only [hu, Result.toState_getReg, c1.res, RegFile.get, E.eval, BinOp.eval, h.lv.x21, h.x25, h.lv.x2, hrnd]
    rw [BitVec.add_assoc, hdd, bv_ofNat_add]
  have hf : fetch verifyImage u = some (.base (.LBU .x27 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_bgs_verify 68 _ rfl u rfl]; rfl
  have e5 : u.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (RO_RND + 8 * r + d) := by rw [u5]; exact BitVec.add_zero _
  have st2 := Steps.of_lbu hf (by
    rw [e5]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND MEMORY_BYTES; omega) (Nat.mod_one _))
  set v := (u.setReg .x27 ((u.getByte (u.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hv
  have vr : RegsPreserved [.x27] u v := fun r hr => by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; simp))]
  have vm : ∀ a, v.getMem a = u.getMem a := fun a => by rw [hv, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have v27 : v.getReg .x27 = BitVec.ofNat 64 (cap r d) := by
    have hb := byteAt u (RO_RND + 8 * r) d (by unfold RO_RND; omega) (by omega) (by unfold RO_RND; omega)
    rw [um, h.lv.toFr.rndW hr] at hb
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), e5, hb]
    exact rnd_cap r hr d hd
  have hMv : Mid e r d idx v := by
    have r1 : RegsPreserved [.x5, .x26, .x27] s v := ur.trans vr (by decide) (by decide)
    exact ⟨h.lv.step r1 (memAll fun a => (vm a).trans (um a)) (by decide), (r1 _ (by decide)).trans h.x25, (r1 _ (by decide)).trans h.x23,
      (vr _ (by decide)).trans u26, v27⟩
  have hnv : NodeRegs v .x18 .x19 .x20 cur :=
    ⟨((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.1, ((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.2.1,
      ((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.2.2⟩
  -- arguments
  have vpc : v.pc = 0x1cd4#64 := rfl
  clear_value v
  have st3 := blk 69 15 c2 rfl (by decide) v vpc (by simp [Result.obligs, c2.res, Oblig.all])
  set w := c2.res.toState v with hw
  have wr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wpc : w.pc = VF_PC_run_chain := rfl
  have w1 : w.getReg .x1 = 0x1d10#64 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have w10 : w.getReg .x10 = nodeLo0 cur := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, hnv.1]
  have w11 : w.getReg .x11 = nodeLo1 cur := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, hnv.2.1]
  have w12 : w.getReg .x12 = BitVec.ofNat 64 (nodeHiBit cur) := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, hnv.2.2]
  have w14 := (show w.getReg .x14 = v.getReg .x24 by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]).trans hMv.lv.x24
  have w15 : w.getReg .x15 = BitVec.ofNat 64 0 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have w16 := (show w.getReg .x16 = v.getReg .x27 by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]).trans v27
  have w17 : w.getReg .x17 = 0#64 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have hMw : Mid e r d idx w := hMv.step wr (memAll wm) (by decide)
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  refine (Sim.steps ((st1.trans st2).trans st3) 20 (by decide) (by decide) (chainCall w wpc hMw.lv.toFr.x3 gd.pos.nat r (gd.owner r) d idx 0 (cap r d) cur (by omega)
    ⟨w10, w11, w12⟩ ?_ w14 w15 w16 ?_)).mono le_rfl le_rfl ?_
  · simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, BinOp.eval, hMv.lv.x9, hMv.x23, hMv.x26, BitVec.reduceToNat, Nat.reduceMod]
    exact hdrGuard r idx d (by omega) hi (by omega)
  · rw [decide_eq_false hne]; exact w17
  · rintro t a ⟨h1, h2, h3, h4⟩
    exact ⟨hMw.step h3 h4 (by decide), by rw [h1, w1]; rfl, h2⟩

/-- Chain of the sent node. -/
theorem lvlB {e : Env gd p} {r d idx : Nat} {a : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1d10#64)
    (hn : NodeRegs s .x10 .x11 .x12 a) (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) :
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (cap r d - (gd.ch.digits r).getD d 0) ((gd.ch.digits r).getD d 0)
        (p.chainLike (1 + ftsEdgeOff r + d))) (3 + (26 + (26 + 21 * (gd.ch.digits r).getD d 0))) ((gd.ch.digits r).getD d 0) (fun t b =>
      Mid e r d idx t ∧ t.pc = 0x1d7c#64 ∧ NodeRegs t .x10 .x11 .x12 b ∧ NodeAt t (e.sp + 112#64) a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le r hr d (by omega)
  have hdc : d < (caps r).length := lt_of_lt_of_le hd (roundL_caps r hr)
  have hdig := digit_le gd hr hdc
  have hedge := edge_le r hr d hd
  set dg := (gd.ch.digits r).getD d 0 with hdg
  -- save the first chain end
  have hob : c3.res.obligs s := by
    simp only [Result.obligs, c3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2, and_true]
    exact ⟨e.slotOk (k := 128) (by omega) (by omega), e.slotOk (k := 120) (by omega) (by omega), e.slotOk (k := 112) (by omega) (by omega)⟩
  have st1 := blk 84 3 c3 rfl (by decide) s hpc hob
  set u := c3.res.toState s with hu
  have ur : RegsPreserved [] s u := resRegs rfl s
  have uo : ∀ b : Word, (b.toNat < e.sp.toNat + 112 ∨ e.sp.toNat + 136 ≤ b.toNat) → u.getMem b = s.getMem b := fun b hb => by
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [c3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h.lv.x2] <;> intro hh <;> have hh := congrArg BitVec.toNat hh
    · have : (e.sp + 128#64).toNat = _ := e.slot (k := 128) (by omega); omega
    · have : (e.sp + 120#64).toNat = _ := e.slot (k := 120) (by omega); omega
    · have : (e.sp + 112#64).toNat = _ := e.slot (k := 112) (by omega); omega
  have uN : NodeAt u (e.sp + 112#64) a := by
    obtain ⟨n1, n2, n3⟩ := hn
    refine ⟨?_, ?_, ?_⟩ <;> simp [hu, c3.res, memEval, Addr.eval, E.eval, h.lv.x2, BitVec.add_assoc, n1, n2, n3]
  have hMu : Mid e r d idx u := by
    have hlo := e.lo
    have s104 := e.slot (k := 104) (by omega)
    have hlen := caps_le r
    refine ⟨⟨⟨(ur _ (by decide)).trans h.lv.x2, (ur _ (by decide)).trans h.lv.x8, ?_, ?_, h.lv.gp.trans ur (fun _ h => h) (by decide)⟩, (ur _ (by decide)).trans h.lv.x9,
      (ur _ (by decide)).trans h.lv.x24, (ur _ (by decide)).trans h.lv.x21, ?_, ?_⟩, (ur _ (by decide)).trans h.x25, (ur _ (by decide)).trans h.x23,
      (ur _ (by decide)).trans h.x26, (ur _ (by decide)).trans h.x27⟩
    · intro b hb
      have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
      rw [uo b (by simp only at this; omega)]; exact h.lv.mem b hb
    · rw [uo _ (by omega)]; exact h.lv.ra
    · rw [uo _ (by left; rw [show (104#64 : Word) = BitVec.ofNat 64 104 from rfl, s104]; omega)]; exact h.lv.rnd
    · intro k hk
      rw [uo _ (by left; rw [BitVec.ofNat_add_ofNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact h.lv.digs k hk
  have upc : u.pc = 0x1d1c#64 := rfl
  clear_value u
  -- arguments
  have m1 : u.getMem (e.sp + 104#64) = BitVec.ofNat 64 (RO_RND + 8 * r) := hMu.lv.rnd
  have m2 := hMu.lv.toFr.rndW hr
  have m3 : LoadKind.fromWord .bu (roWords.getD (89 + r) 0) 7 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := rnd_off r hr
  have aN : ∀ k, (0x2000#64 + (BitVec.ofNat 64 (1 + ftsEdgeOff r) + BitVec.ofNat 64 d) <<< 5) + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d) + k) := fun k => by
    rw [bv_ofNat_add, bv_shl_ofNat_eq _ 5 (by decide) (by omega), show (0x2000#64 : Word) = BitVec.ofNat 64 0x2000 from rfl, bv_ofNat_add, bv_ofNat_add]; congr 1; unfold slotA; omega
  have aD : 0x1000#64 + 576#64 + (BitVec.ofNat 64 d) <<< 3 = ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega)]; congr 2; omega
  have m4 := hMu.lv.digs d hdc
  have hob2 : c4.res.obligs u := by
    have hA : slotA (1 + ftsEdgeOff r + d) % 8 = 0 ∧ slotA (1 + ftsEdgeOff r + d) < 0x4000 := by unfold slotA; omega
    simp only [Result.obligs, c4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, hMu.lv.toFr.x3, hMu.lv.toFr.x4, m1, m2, m3, and_true,
      BitVec.reduceToNat, Nat.reduceMod]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [aD, BitVec.ofNat_add_ofNat, BitVec.add_zero]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 16]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 0]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND; omega
    · rw [bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND MEMORY_BYTES; omega) (Nat.mod_one _)
    · exact e.slotOk (k := 104) (by omega) (by omega)
  have st2 := blk 87 24 c4 rfl (by decide) u upc hob2
  set w := c4.res.toState u with hw
  have wr : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
  have wm : ∀ a, w.getMem a = u.getMem a := resMem rfl u
  have wpc : w.pc = VF_PC_run_chain := rfl
  have w1 : w.getReg .x1 = 0x1d7c#64 := by simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval]
  have w14 := (show w.getReg .x14 = u.getReg .x24 by simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval]).trans hMu.lv.x24
  have w17 : w.getReg .x17 = 0#64 := by simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval]
  have hMw : Mid e r d idx w := hMu.step wr (memAll wm) (by decide)
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  have hsig := e.sig.chains (1 + ftsEdgeOff r + d) hedge
  have hg : ∀ k ≤ 16, u.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d) + k)) =
      e.s0.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) + BitVec.ofNat 64 k) := fun k hk => by
    rw [hMu.lv.toFr.get _ (by unfold slotA; omega), bv_ofNat_add]
  refine (Sim.steps st1 3 (by decide) (by decide) (Sim.steps st2 26 (by decide) (by decide)
    (chainCall w wpc hMw.lv.toFr.x3 gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (cap r d - dg) dg _ (by omega)
    ⟨?_, ?_, ?_⟩ ?_ w14 ?_ ?_ ?_))).mono le_rfl le_rfl ?_
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, hMu.lv.toFr.x4, m1, m2, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [show (0x2000#64 + (BitVec.ofNat 64 (1 + ftsEdgeOff r) + BitVec.ofNat 64 d) <<< 5) = (0x2000#64 + (BitVec.ofNat 64 (1 + ftsEdgeOff r) + BitVec.ofNat 64 d) <<< 5) + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, aN 0, hg 0 (by omega), BitVec.add_zero]; exact hsig.1
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, hMu.lv.toFr.x4, m1, m2, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 8, hg 8 (by omega)]; exact hsig.2.1
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, hMu.lv.toFr.x4, m1, m2, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 16, hg 16 (by omega)]; exact hsig.2.2
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, hMu.lv.x9, hMu.x23, hMu.x26, BitVec.reduceToNat, Nat.reduceMod]
    rw [xor1 idx (by omega)]
    exact hdrGuard r _ d (by omega) (Nat.xor_lt_two_pow (n := 12) hi (by decide)) (by omega)
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, hMu.x26, hMu.x27, hMu.lv.toFr.x3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, m4]; exact bv_ofNat_sub hdig (by omega)
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, hMu.x26, hMu.lv.toFr.x3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, m4]
  · rw [decide_eq_false hne]; exact w17
  · rintro t b ⟨h1, h2, h3, h4⟩
    refine ⟨hMw.step h3 h4 (by decide), by rw [h1, w1]; rfl, h2, ?_⟩
    have hk : ∀ k < 144, t.getMem (e.sp + BitVec.ofNat 64 k) = u.getMem (e.sp + BitVec.ofNat 64 k) := fun k hk =>
      (hash_callRg h4 _ (callRg_slot e hk)).trans (wm _)
    obtain ⟨n1, n2, n3⟩ := uN
    refine ⟨(hk 112 (by omega)).trans n1, ?_, ?_⟩
    · rw [BitVec.add_assoc] at n2 ⊢; exact (hk 120 (by omega)).trans n2
    · rw [BitVec.add_assoc] at n3 ⊢; exact (hk 128 (by omega)).trans n3

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
