import ShrincsGolfCandidate.Match.Machine.FtsVerBase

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
shrincs_block c1 := symRun {} (cut 74 4) 0x1738#64 40
shrincs_block c2 := symRun {} (cut 79 7) 0x174c#64 40
shrincs_block c3 := symRun {} (cut 86 3) 0x1768#64 40
shrincs_block c4 := symRun {} (cut 89 15) 0x1774#64 40
shrincs_block c5 := symRun {} (cut 104 8) 0x17b0#64 40
shrincs_block c7 := symRun {} (cut 112 2) 0x17d0#64 40
shrincs_block c8 := symRun {} (cut 114 1) 0x17d8#64 40
shrincs_block c9 := symRun {} (cut 115 7) 0x17dc#64 40
shrincs_block c10 := symRun {} (cut 122 9) 0x17f8#64 40
shrincs_block c10n := symRun {} (cut 131 4) 0x181c#64 40
shrincs_block c10j := symRun {} (cut 135 1) 0x182c#64 40
shrincs_block c11 := symRun {} (cut 136 1) 0x1830#64 40
shrincs_block c12 := symRun {} (cut 137 1) 0x1834#64 40
shrincs_block c13 := symRun {} (cut 138 1) 0x1838#64 40
shrincs_block c14 := symRun {} (cut 139 1) 0x183c#64 40
shrincs_block c15a := symRun {} (cut 140 1) 0x1840#64 40
shrincs_block c15b := symRun {} (cut 141 2) 0x1844#64 40

/-- Head of `bv_climb_loop`, level `d`. -/
structure Hd (e : Env gd p) (r d idx : Nat) (cur : Node) (s : MachineState) : Prop where
  lv : Lv e r s
  pc : s.pc = 0x1738#64
  x25 : s.getReg .x25 = BitVec.ofNat 64 (roundL r - 1 - d)
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x18 .x19 .x20 cur

/-- Registers of one level after its set-up. -/
structure Mid (e : Env gd p) (r d idx : Nat) (s : MachineState) : Prop where
  lv : Lv e r s
  x25 : s.getReg .x25 = BitVec.ofNat 64 (roundL r - 1 - d)
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  x26 : s.getReg .x26 = BitVec.ofNat 64 d
  x27 : s.getReg .x27 = BitVec.ofNat 64 (CodeW.cap r d)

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
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d idx 0 (CodeW.cap r d) cur) (12 + (35 + 23 * CodeW.cap r d)) (CodeW.cap r d) (fun t a =>
      Mid e r d idx t ∧ t.pc = 0x1768#64 ∧ NodeRegs t .x10 .x11 .x12 a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le r hr d (by omega)
  have hrnd := h.lv.rnd
  -- level number and cap address
  have hob : c1.res.obligs s := by
    simp only [Result.obligs, c1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2, and_true]
    exact e.slotOk (k := 104) (by omega) (by omega)
  have st1 := blk 74 4 c1 rfl (by decide) s h.pc hob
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
    rw [CodeAt.fetch_at codeAt_VF_bgs_verify 78 _ rfl u rfl]; rfl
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
    have r1 : RegsPreserved [.x5, .x26, .x27] s v := ur.trans vr (by decide) (by decide)
    exact ⟨h.lv.step r1 (memAll fun a => (vm a).trans (um a)) (by decide), (r1 _ (by decide)).trans h.x25, (r1 _ (by decide)).trans h.x23,
      (vr _ (by decide)).trans u26, v27⟩
  have hnv : NodeRegs v .x18 .x19 .x20 cur :=
    ⟨((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.1, ((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.2.1,
      ((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.2.2⟩
  -- arguments + call vf_bgs_ch
  have vpc : v.pc = 0x174c#64 := rfl
  clear_value v
  have st3 := blk 79 7 c2 rfl (by decide) v vpc (by simp [Result.obligs, c2.res, Oblig.all])
  set w := c2.res.toState v with hw
  have wr : RegsPreserved [.x1, .x7, .x10, .x11, .x12, .x15, .x16] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wpc : w.pc = VF_PC_vf_bgs_ch := rfl
  have w1 : w.getReg .x1 = 0x1768#64 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have w10 : w.getReg .x10 = nodeLo0 cur := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, hnv.1]
  have w11 : w.getReg .x11 = nodeLo1 cur := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, hnv.2.1]
  have w12 : w.getReg .x12 = BitVec.ofNat 64 (nodeHiBit cur) := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, hnv.2.2]
  have w7 : w.getReg .x7 = BitVec.ofNat 64 idx := (show w.getReg .x7 = v.getReg .x23 by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]).trans hMv.x23
  have w15 : w.getReg .x15 = BitVec.ofNat 64 0 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have w16 := (show w.getReg .x16 = v.getReg .x27 by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]).trans v27
  have hMw : Mid e r d idx w := hMv.step wr (memAll wm) (by decide)
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  refine (Sim.steps ((st1.trans st2).trans st3) 12 (by decide) (by decide) (vf_bgs_ch_spec w wpc ((hMw.lv.gp .x3 (by decide)).trans e.hgp) gd.pos.nat r (gd.owner r) d idx 0 (CodeW.cap r d) (by omega) hi (by omega) hne cur (by omega)
    ⟨w10, w11, w12⟩ hMw.lv.x9 w7 hMw.x26 hMw.lv.x24 w15 w16)).mono le_rfl le_rfl ?_
  rintro t a ⟨h1, h2, h3, h4⟩
  exact ⟨hMw.step h3 h4 (by decide), by rw [h1, w1]; rfl, h2⟩

/-- Chain of the sent node. -/
theorem lvlB {e : Env gd p} {r d idx : Nat} {a : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1768#64)
    (hn : NodeRegs s .x10 .x11 .x12 a) (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) :
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (CodeW.cap r d - (gd.ch.digits r).getD d 0) ((gd.ch.digits r).getD d 0)
        (p.chainLike (1 + ftsEdgeOff r + d))) (3 + (18 + (35 + 23 * (gd.ch.digits r).getD d 0))) ((gd.ch.digits r).getD d 0) (fun t b =>
      Mid e r d idx t ∧ t.pc = 0x17b0#64 ∧ NodeRegs t .x10 .x11 .x12 b ∧ NodeAt t (e.sp + 112#64) a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le r hr d (by omega)
  have hdc : d < (S2795.caps r).length := lt_of_lt_of_le hd (roundL_caps r hr)
  have hdig := digit_le gd hr hdc
  have hedge := edge_le r hr d hd
  set dg := (gd.ch.digits r).getD d 0 with hdg
  -- save the first chain end
  have hob : c3.res.obligs s := by
    simp only [Result.obligs, c3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2, and_true]
    exact ⟨e.slotOk (k := 128) (by omega) (by omega), e.slotOk (k := 120) (by omega) (by omega), e.slotOk (k := 112) (by omega) (by omega)⟩
  have st1 := blk 86 3 c3 rfl (by decide) s hpc hob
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
  have upc : u.pc = 0x1774#64 := rfl
  clear_value u
  -- arguments + call vf_bgs_ch
  have m1 : u.getMem (e.sp + 104#64) = BitVec.ofNat 64 (RO_RND + 8 * r) := hMu.lv.rnd
  have m2 := hMu.lv.toFr.rndW hr
  have m3 : LoadKind.fromWord .bu (roWords.getD (89 + r) 0) 7 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := rnd_off r hr
  have aN : ∀ k, (BitVec.ofNat 64 (1 + ftsEdgeOff r) + BitVec.ofNat 64 d) <<< 5 + BitVec.ofNat 64 (8192 + k) =
      BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d) + k) := fun k => by
    rw [bv_ofNat_add, bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]; congr 1; unfold slotA; omega
  have aD : 0x1000#64 + (BitVec.ofNat 64 d) <<< 3 + 576#64 = ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, show (576#64 : Word) = BitVec.ofNat 64 576 from rfl, bv_ofNat_add,
      show ADDR_BGS_DIGS = BitVec.ofNat 64 0x1240 from rfl, bv_ofNat_add]; congr 1; omega
  have u3 : u.getReg .x3 = 0x1000#64 := (hMu.lv.gp .x3 (by decide)).trans e.hgp
  have m4 := hMu.lv.digs d hdc
  have hob2 : c4.res.obligs u := by
    have hA : slotA (1 + ftsEdgeOff r + d) % 8 = 0 ∧ slotA (1 + ftsEdgeOff r + d) < 0x4000 := by unfold slotA; omega
    simp only [Result.obligs, c4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, u3, m1, m2, m3, and_true,
      BitVec.reduceToNat, Nat.reduceMod]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [aD, BitVec.ofNat_add_ofNat]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 16]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 0]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND; omega
    · rw [bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND MEMORY_BYTES; omega) (Nat.mod_one _)
    · exact e.slotOk (k := 104) (by omega) (by omega)
  have st2 := blk 89 15 c4 rfl (by decide) u upc hob2
  set w := c4.res.toState u with hw
  have wr : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16] u w := resRegs rfl u
  have wm : ∀ a, w.getMem a = u.getMem a := resMem rfl u
  have wpc : w.pc = VF_PC_vf_bgs_ch := rfl
  have w1 : w.getReg .x1 = 0x17b0#64 := by simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval]
  have hMw : Mid e r d idx w := hMu.step wr (memAll wm) (by decide)
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  have hsig := e.sig.chains (1 + ftsEdgeOff r + d) hedge
  have hg : ∀ k ≤ 16, u.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d) + k)) =
      e.s0.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) + BitVec.ofNat 64 k) := fun k hk => by
    rw [hMu.lv.toFr.get _ (by unfold slotA; omega), bv_ofNat_add]
  refine (Sim.steps st1 3 (by decide) (by decide) (Sim.steps st2 18 (by decide) (by decide)
    (vf_bgs_ch_spec w wpc ((hMw.lv.gp .x3 (by decide)).trans e.hgp) gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (CodeW.cap r d - dg) dg (by omega)
      (Nat.xor_lt_two_pow (n := 12) hi (by decide)) (by omega) hne _ (by omega)
    ⟨?_, ?_, ?_⟩ hMw.lv.x9 ?_ hMw.x26 hMw.lv.x24 ?_ ?_))).mono le_rfl le_rfl ?_
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m2, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 0, hg 0 (by omega), BitVec.add_zero]; exact hsig.1
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m2, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 8, hg 8 (by omega)]; exact hsig.2.1
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m2, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 16, hg 16 (by omega)]; exact hsig.2.2
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, hMu.x23]
    exact xor1 idx (by omega)
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, hMu.x26, hMu.x27, u3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, m4]; exact bv_ofNat_sub hdig (by omega)
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, hMu.x26, u3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, m4]
  · rintro t b ⟨h1, h2, h3, h4⟩
    refine ⟨hMw.step h3 h4 (by decide), by rw [h1, w1]; rfl, h2, ?_⟩
    have hk : ∀ k < 144, t.getMem (e.sp + BitVec.ofNat 64 k) = u.getMem (e.sp + BitVec.ofNat 64 k) := fun k hk =>
      (hash_callRg h4 _ (callRg_slot e hk)).trans (wm _)
    obtain ⟨n1, n2, n3⟩ := uN
    refine ⟨(hk 112 (by omega)).trans n1, ?_, ?_⟩
    · rw [BitVec.add_assoc] at n2 ⊢; exact (hk 120 (by omega)).trans n2
    · rw [BitVec.add_assoc] at n3 ⊢; exact (hk 128 (by omega)).trans n3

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

/-- Put the two chain ends in order (via `vf_lr_ord`). -/
theorem lvlC {e : Env gd p} {r d idx : Nat} {a b : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x17b0#64)
    (hb : NodeRegs s .x10 .x11 .x12 b) (ha : NodeAt s (e.sp + 112#64) a) (hi : idx < 4096) :
    ∃ t k, k ≤ 20 ∧ Steps verifyImage s k k t ∧ Mid e r d idx t ∧ t.pc = 0x17d0#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx a b).2 := by
  have a1 := ha.1
  have a2 : s.getMem (e.sp + 120#64) = nodeLo1 a := by have := ha.2.1; rwa [BitVec.add_assoc] at this
  have a3 : s.getMem (e.sp + 128#64) = BitVec.ofNat 64 (nodeHiBit a) := by have := ha.2.2; rwa [BitVec.add_assoc] at this
  have hob : ∀ k, k + 8 ≤ 144 → k % 8 = 0 → accessValid (e.sp + BitVec.ofNat 64 k) 8 = true := fun k => e.slotOk
  have st1 := blk 104 8 c5 rfl (by decide) s hpc (by
    simp only [Result.obligs, c5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2, and_true]
    exact ⟨hob 128 (by omega) (by omega), hob 120 (by omega) (by omega), hob 112 (by omega) (by omega)⟩)
  set u := c5.res.toState s with hu
  have ur : RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17, .x29] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = VF_PC_vf_lr_ord := rfl
  have u29 : u.getReg .x29 = 0x17d0#64 := rfl
  have u5 : u.getReg .x5 = BitVec.ofNat 64 idx := h.x23
  have ua : NodeRegs u .x12 .x13 .x14 a := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu, Result.toState_getReg, c5.res, RegFile.get, E.eval, BinOp.eval, h.lv.x2, a1, a2, a3]
  have ub : NodeRegs u .x15 .x16 .x17 b := ⟨hb.1, hb.2.1, hb.2.2⟩
  clear_value u
  obtain ⟨t, n, hn, st2, tpc, o1, o2, tr, tm⟩ := vf_lr_ord_spec u upc idx (by omega) a b u5 ua ub
  exact ⟨t, 8 + n, by omega, st1.trans st2, hMu.step tr (memAll tm) (by decide), by rw [tpc, u29]; rfl, o1, o2⟩

/-- End of a round: the top pair. -/
structure Top (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x184c#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : NodeRegs s .x18 .x19 .x20 q.1
  snd : NodeRegs s .x25 .x26 .x27 q.2

/-- End of a climb. In round 0 the pair stays in the argument registers for the hash with the nonce. -/
structure Root (e : Env gd p) (q : Node × Node) (s : MachineState) : Prop where
  md : Mid e 0 0 0 s
  pc : s.pc = 0x17f8#64
  fst : NodeRegs s .x12 .x13 .x14 q.1
  snd : NodeRegs s .x15 .x16 .x17 q.2
def TopQ (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop := if r = 0 then Root e q s else Top e r q s

/-- At `bv_do_merge`: halve the index; either the round ends or the parent is hashed. -/
theorem lvlD {e : Env gd p} {r d idx : Nat} {q : Node × Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x17d0#64)
    (h1 : NodeRegs s .x12 .x13 .x14 q.1) (h2 : NodeRegs s .x15 .x16 .x17 q.2) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t k, k ≤ 10 ∧ Steps verifyImage s k k t ∧
      if r ≠ 0 ∧ d = 0 then Top e r q t
      else Mid e r d (idx / 2) t ∧ t.pc = 0x17f8#64 ∧ NodeRegs t .x12 .x13 .x14 q.1 ∧ NodeRegs t .x15 .x16 .x17 q.2 := by
  have st1 := blk 112 2 c7 rfl (by decide) s hpc (by simp [Result.obligs, c7.res, Oblig.all])
  set u := c7.res.toState s with hu
  have ur : RegsPreserved [.x23] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, c7.res, RegFile.get, E.eval, BinOp.eval, h.x23, BitVec.reduceToNat, Nat.reduceMod]
    exact shr1 idx (by omega)
  have hMu : Mid e r d (idx / 2) u :=
    ⟨h.lv.step ur (memAll um) (by decide), (ur _ (by decide)).trans h.x25, u23, (ur _ (by decide)).trans h.x26, (ur _ (by decide)).trans h.x27⟩
  have upc : u.pc = if d = 0 then 0x17d8#64 else 0x17f8#64 := by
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
  have st2 := blk 114 1 c8 rfl (by decide) u upc (by simp [Result.obligs, c8.res, Oblig.all])
  set v := c8.res.toState u with hv
  have vr : RegsPreserved [] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vpc : v.pc = if r = 0 then 0x17f8#64 else 0x17dc#64 := by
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
  have st3 := blk 115 7 c9 rfl (by decide) v vpc (by simp [Result.obligs, c9.res, Oblig.all])
  set w := c9.res.toState v with hw
  have wr : RegsPreserved [.x18, .x19, .x20, .x25, .x26, .x27] v w := resRegs rfl v
  refine ⟨w, 10, le_rfl, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, ?_⟩
  rw [if_pos ⟨hr0, hd0⟩]
  refine ⟨hMv.lv.toFr.step wr (memAll (resMem rfl v)) (by decide), rfl, (wr _ (by decide)).trans hMv.lv.x9, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v1.1, v1.2.1, v1.2.2]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v2.1, v2.2.1, v2.2.2]

/-- Reduction of the hash of a node at level `d` (reusing `x28 = r ||| d`). -/
theorem nodeRed {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1830#64) (hr : r < 15) (hd : d < 4)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 r ||| BitVec.ofNat 64 d)
    (ans : BitVec 256) (hm : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t k c, k ≤ 20 ∧ c ≤ 20 ∧ Steps verifyImage s k c t ∧ Mid e r d idx t ∧ t.pc = 0x1840#64 ∧
      NodeRegs t .x10 .x11 .x12 (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans) := by
  have st1 := blk 136 1 c11 rfl (by decide) s hpc (by simp [Result.obligs, c11.res, Oblig.all])
  set u := c11.res.toState s with hu
  have ur : RegsPreserved [] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = if r = 0 ∧ d = 0 then 0x1834#64 else 0x183c#64 := by
    simp only [hu, Result.toState_pc, c11.res, E.eval, BinOp.eval, CmpOp.eval, h28]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if (BitVec.ofNat 64 r ||| BitVec.ofNat 64 d != 0#64) = true then 0x183c#64 else 0x1834#64) =
      if r = 0 ∧ d = 0 then 0x1834#64 else 0x183c#64) r hr d hd
  simp only [← um] at hm
  clear_value u
  split_ifs at upc ⊢ with h0
  · have st2 := blk 137 1 c12 rfl (by decide) u upc (by simp [Result.obligs, c12.res, Oblig.all])
    set v := c12.res.toState u with hv
    have vr : RegsPreserved [.x1] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x1838#64 := by simp only [hv, Result.toState_getReg, c12.res, RegFile.get, E.eval]
    have vpc : v.pc = VF_PC_hout_nodem := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    simp only [← vm] at hm
    clear_value v
    obtain ⟨t, st3, tpc, t1, t2, t3, tr, tm⟩ := houtNodeM_spec codeAt_VF_hout_nodem v vpc ((hMv.lv.gp .x3 (by decide)).trans e.hgp) ans hm.1 hm.2.1 hm.2.2
    have hMt : Mid e r d idx t := hMv.step tr (memAll tm) (by decide)
    have st4 := blk 138 1 c13 rfl (by decide) t (by rw [tpc, v1]; rfl) (by simp [Result.obligs, c13.res, Oblig.all])
    have wr : RegsPreserved [] t (c13.res.toState t) := resRegs rfl t
    exact ⟨_, _, _, by decide, by decide, ((st1.trans st2).trans st3).trans st4, hMt.step wr (memAll (resMem rfl t)) (by decide), rfl,
      (wr _ (by decide)).trans t1, (wr _ (by decide)).trans t2, (wr _ (by decide)).trans t3⟩
  · have st2 := blk 139 1 c14 rfl (by decide) u upc (by simp [Result.obligs, c14.res, Oblig.all])
    set v := c14.res.toState u with hv
    have vr : RegsPreserved [.x1] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x1840#64 := by simp only [hv, Result.toState_getReg, c14.res, RegFile.get, E.eval]
    have vpc : v.pc = VF_PC_hout_node_c1 := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    simp only [← vm] at hm
    clear_value v
    obtain ⟨t, st3, tpc, t1, t2, t3, tr, tm⟩ := houtNodeChain_spec codeAt_VF_hout_node_c1 codeAt_VF_hout_nodem v vpc ((hMv.lv.gp .x3 (by decide)).trans e.hgp) ans hm.1 hm.2.1 hm.2.2
    exact ⟨t, _, _, by decide, by decide, (st1.trans st2).trans st3, hMv.step tr (memAll tm) (by decide), by rw [tpc, v1]; rfl, t1, t2, t3⟩

/-- The header of a node, and the test for the nonce (sets `x28 = r ||| d`). -/
theorem nodeH {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x17f8#64) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t, Steps verifyImage s 9 9 t ∧ RegsPreserved [.x5, .x10, .x11, .x28] s t ∧ Mid e r d idx t ∧ t.pc = (if r = 0 ∧ d = 0 then 0x181c#64 else 0x182c#64) ∧
      t.getReg .x10 = packHdr0 0 KIND_BGS_NODE r idx d 0 0 ∧ t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) ∧
      t.getReg .x28 = BitVec.ofNat 64 r ||| BitVec.ofNat 64 d := by
  have st1 := blk 122 9 c10 rfl (by decide) s hpc (by simp [Result.obligs, c10.res, Oblig.all])
  have ur : RegsPreserved [.x5, .x10, .x11, .x28] s (c10.res.toState s) := resRegs rfl s
  refine ⟨_, st1, ur, h.step ur (memAll (resMem rfl s)) (by decide), ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, c10.res, E.eval, BinOp.eval, CmpOp.eval, h.lv.x9, h.x26]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if (BitVec.ofNat 64 r ||| BitVec.ofNat 64 d != 0#64) = true then 0x182c#64 else 0x181c#64) =
      if r = 0 ∧ d = 0 then 0x181c#64 else 0x182c#64) r hr d hd
  · simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval, BinOp.eval, h.lv.x9, h.x23, h.x26, BitVec.reduceToNat, Nat.reduceMod]
    exact hdrNode r idx d (by omega) hi (by omega)
  · exact (show (c10.res.toState s).getReg .x11 = s.getReg .x24 by simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval]).trans h.lv.x24
  · simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval, BinOp.eval, h.lv.x9, h.x26]

/-- The hash of a node, from the call to the end of the level. -/
theorem nodeT {e : Env gd p} {r d idx qidx n : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x182c#64)
    (h10 : s.getReg .x10 = packHdr0 0 KIND_BGS_NODE r qidx d n 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 r ||| BitVec.ofNat 64 d)
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) :
    Sim s (do let ans ← hQuery (wireCircuit 1 le_rfl KIND_BGS_NODE r (bgsWord1 gd.pos.nat 0 (gd.owner r)) qidx d n [l, r'])
              pure (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans)) (1 + (20 + (20 + (7 + 0)))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) ∧ NodeRegs t .x18 .x19 .x20 nd ∧
        t.pc = if d = 0 then 0x184c#64 else 0x1738#64) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have st1 := blk 135 1 c10j rfl (by decide) s hpc (by simp [Result.obligs, c10j.res, Oblig.all])
  set u := c10j.res.toState s with hu
  have ur : RegsPreserved [.x1] s u := resRegs rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll (resMem rfl s)) (by decide)
  have upc : u.pc = VF_PC_hash_merge_m := rfl
  have u1 : u.getReg .x1 = 0x1830#64 := by simp only [hu, Result.toState_getReg, c10j.res, RegFile.get, E.eval]
  have u10 := (ur .x10 (by decide)).trans h10
  have u11 := (ur .x11 (by decide)).trans h11
  have u28 := (ur .x28 (by decide)).trans h28
  have ul : NodeRegs u .x12 .x13 .x14 l := ⟨(ur _ (by decide)).trans h1.1, (ur _ (by decide)).trans h1.2.1, (ur _ (by decide)).trans h1.2.2⟩
  have u2 : NodeRegs u .x15 .x16 .x17 r' := ⟨(ur _ (by decide)).trans h2.1, (ur _ (by decide)).trans h2.2.1, (ur _ (by decide)).trans h2.2.2⟩
  clear_value u
  refine Sim.steps st1 1 (by decide) (by decide) (Sim.bind (mergeCall u upc ((hMu.lv.gp .x3 (by decide)).trans e.hgp) KIND_BGS_NODE r _ qidx d n l r' u10 u11 ul u2) ?_)
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  obtain ⟨w, k, c, hk, hc, st2, hMw, wpc, wn⟩ := nodeRed (hMu.step vr vme (by decide)) (vpc.trans rfl) hr (by omega) ((vr .x28 (by decide)).trans u28) ans vm
  refine Sim.steps st2 20 hk hc ?_
  have st3a := blk 140 1 c15a rfl (by decide) w wpc (by simp [Result.obligs, c15a.res, Oblig.all])
  set w1 := c15a.res.toState w with hw1
  have rw1 : RegsPreserved [.x29] w w1 := resRegs rfl w
  have mw1 : ∀ a, w1.getMem a = w.getMem a := resMem rfl w
  have w1_29 : w1.getReg .x29 = 0x1844#64 := rfl
  have w1_pc : w1.pc = VF_PC_vf_mv18 := rfl
  have w1n : NodeRegs w1 .x10 .x11 .x12 _ := ⟨(rw1 _ (by decide)).trans wn.1, (rw1 _ (by decide)).trans wn.2.1, (rw1 _ (by decide)).trans wn.2.2⟩
  have hMw1 : Mid e r d idx w1 := hMw.step rw1 (memAll mw1) (by decide)
  clear_value w1
  obtain ⟨w2, st3b, w2pc, w2n, rw2, mw2⟩ := vf_mv18_spec w1 w1_pc _ w1n
  have hMw2 : Mid e r d idx w2 := hMw1.step rw2 (memAll mw2) (by decide)
  have st3c := blk 141 2 c15b rfl (by decide) w2 (by rw [w2pc, w1_29]; rfl) (by simp [Result.obligs, c15b.res, Oblig.all])
  refine Sim.steps ((st3a.trans st3b).trans st3c) 7 (by decide) (by decide) (Sim.pure ?_)
  have tr : RegsPreserved [.x25] w2 (c15b.res.toState w2) := resRegs rfl w2
  have h25 : BitVec.ofNat 64 (roundL r - 1 - d) + 1#64 = BitVec.ofNat 64 (roundL r - d) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨hMw2.lv.step tr (memAll (resMem rfl w2)) (by decide), (tr _ (by decide)).trans hMw2.x23, ?_,
    ⟨(tr _ (by decide)).trans w2n.1, (tr _ (by decide)).trans w2n.2.1, (tr _ (by decide)).trans w2n.2.2⟩, ?_⟩
  · simp only [Result.toState_getReg, c15b.res, RegFile.get, E.eval, BinOp.eval, hMw2.x25]; exact h25
  · simp only [Result.toState_pc, c15b.res, E.eval, BinOp.eval, CmpOp.eval, hMw2.x25, hMw2.lv.x21, h25, bv_ult_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hd0 : d = 0
    · rw [if_pos hd0, decide_eq_false (by omega)]; rfl
    · rw [if_neg hd0, decide_eq_true (by omega)]; rfl

/-- Parent node below the root, and the end of the level. -/
theorem lvlN {e : Env gd p} {r d idx : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x17f8#64)
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) (hd0 : d ≠ 0) :
    Sim s (ftsNodeM gd.pos.nat r (gd.owner r) d idx l r') (10 + (1 + (20 + (20 + (7 + 0))))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) ∧ NodeRegs t .x18 .x19 .x20 nd ∧ t.pc = 0x1738#64) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  obtain ⟨t, st, tr, hM, tpc, t10, t11, t28⟩ := nodeH h hpc hr (by omega) hi
  rw [if_neg (by tauto)] at tpc
  have g := nodeT hM tpc t10 t11 t28 ⟨(tr _ (by decide)).trans h1.1, (tr _ (by decide)).trans h1.2.1, (tr _ (by decide)).trans h1.2.2⟩
    ⟨(tr _ (by decide)).trans h2.1, (tr _ (by decide)).trans h2.2.1, (tr _ (by decide)).trans h2.2.2⟩ hr hd
  simp only [if_neg hd0, if_neg (show ¬ (r = 0 ∧ d = 0) by tauto)] at g
  exact Sim.steps st 10 (by decide) (by decide) g

/-- The owner root of round 0: its hash takes the nonce. -/
theorem rootN {e : Env gd p} {q : Node × Node} {s : MachineState} (h : Root e q s) :
    Sim s (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) (p.non 4) q.1 q.2); pure (merkleNodeOf ans)) (10 + (4 + (1 + (20 + (20 + (7 + 0)))))) (1 + 0)
      (fun t nd => Lv e 0 t ∧ NodeRegs t .x18 .x19 .x20 nd ∧ t.pc = 0x184c#64) := by
  obtain ⟨t, st, tr, hM, tpc, t10, t11, t28⟩ := nodeH h.md h.pc (by decide) (by decide) (by decide)
  rw [if_pos ⟨rfl, rfl⟩] at tpc
  have hn : t.getMem 0x1a40#64 = BitVec.ofNat 64 (p.non 4) := (hM.lv.toFr.get 0x1a40 (by omega)).trans (e.sig.nonce 4 (by decide))
  have st2 := blk 131 4 c10n rfl (by decide) t tpc (by simp [Result.obligs, c10n.res, Oblig.all])
  have ur : RegsPreserved [.x5, .x10] t (c10n.res.toState t) := resRegs rfl t
  have u10 : (c10n.res.toState t).getReg .x10 = packHdr0 0 KIND_BGS_NODE 0 (p.non 4) 0 0 0 := by
    simp only [Result.toState_getReg, c10n.res, RegFile.get, E.eval, BinOp.eval, t10, hn, BitVec.reduceToNat, Nat.reduceMod]
    exact hdr_root _ (e.non.trans (by decide))
  have r2 := tr.trans ur (c := [.x5, .x10, .x11, .x28]) (by decide) (by decide)
  have um : ∀ a, (c10n.res.toState t).getMem a = t.getMem a := resMem rfl t
  have upc : (c10n.res.toState t).pc = 0x182c#64 := rfl
  generalize c10n.res.toState t = u at *
  have gu : Mid e 0 0 0 u := hM.step ur (memAll um) (by decide)
  have g := nodeT (qidx := p.non 4) gu upc u10 ((ur _ (by decide)).trans t11) ((ur _ (by decide)).trans t28)
    ⟨(r2 _ (by decide)).trans h.fst.1, (r2 _ (by decide)).trans h.fst.2.1, (r2 _ (by decide)).trans h.fst.2.2⟩
    ⟨(r2 _ (by decide)).trans h.snd.1, (r2 _ (by decide)).trans h.snd.2.1, (r2 _ (by decide)).trans h.snd.2.2⟩ (by decide) (by decide)
  exact Sim.steps st 10 (by decide) (by decide) (Sim.steps st2 4 (by decide) (by decide) (g.mono le_rfl le_rfl fun _ _ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩))

/-- Chain steps of the levels below `n`. -/
def wk (r : Nat) (ds : List Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => wk r ds d + (CodeW.cap r d + ds.getD d 0)

/-- One level, then the rest of the climb. -/
theorem level {e : Env gd p} {r d idx K B : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 2 ^ (d + 1))
    (hrec : ∀ nd t, d ≠ 0 → Lv e r t → t.getReg .x23 = BitVec.ofNat 64 (idx / 2) → t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) →
      NodeRegs t .x18 .x19 .x20 nd → t.pc = 0x1738#64 →
      Sim t (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) d (idx / 2) nd) K B (fun t q => TopQ e r q t)) :
    Sim s (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (195 + 23 * (CodeW.cap r d + (gd.ch.digits r).getD d 0) + K) ((if d = 0 then 0 else 1) + (CodeW.cap r d + (gd.ch.digits r).getD d 0) + B) (fun t q => TopQ e r q t) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hi' : idx < 4096 := lt_of_lt_of_le hi ((Nat.pow_le_pow_right (by decide) (show d + 1 ≤ 4 by omega)).trans (by decide))
  rw [ftsVerifyClimbM]
  refine (Sim.bind (lvlA h hr hd hi') (K' := (3 + (18 + (35 + 23 * (gd.ch.digits r).getD d 0))) + (20 + (10 + (58 + K))))
    (B' := (gd.ch.digits r).getD d 0 + ((if d = 0 then 0 else 1) + B)) ?_).mono (by omega) (by omega) (fun _ _ h => h)
  rintro t1 a ⟨hM1, hpc1, hn1⟩
  refine Sim.bind (lvlB hM1 hpc1 hn1 hr hd hi') ?_
  rintro t2 b ⟨hM2, hpc2, hn2, hs2⟩
  obtain ⟨t3, k3, hk3, st3, hM3, hpc3, hl3, hr3⟩ := lvlC hM2 hpc2 hn2 hs2 hi'
  refine Sim.steps st3 20 hk3 hk3 ?_
  obtain ⟨t4, k4, hk4, st4, h4⟩ := lvlD hM3 hpc3 hl3 hr3 hr (by omega) hi'
  refine Sim.steps st4 10 hk4 hk4 ?_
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
    Sim s (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (195 * (d + 1) + 23 * wk r (gd.ch.digits r) (d + 1)) (d + wk r (gd.ch.digits r) (d + 1)) (fun t q => TopQ e r q t)
  | 0, idx, cur, s, hd, hi, h =>
    (level (K := 0) (B := 0) h hr hd hi fun nd t hc => absurd rfl hc).mono (by simp only [wk]; omega) (by simp only [wk]; simp) (fun _ _ h => h)
  | d + 1, idx, cur, s, hd, hi, h => by
    refine (level h hr hd hi fun nd t hc h1 h2 h3 h4 h5 => climb hr d (idx / 2) nd t (by omega) (by rw [pow_succ] at hi; omega)
      ⟨h1, h5, h3.trans (by congr 1; omega), h2, h4⟩).mono ?_ ?_ (fun _ _ h => h)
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

shrincs_block d1 := symRun {} (cut 3 5) 0x161c#64 40
shrincs_block d2 := symRun {} (cut 8 6) 0x1630#64 40
shrincs_block d3 := symRun {} (cut 38 4) 0x16a8#64 40
shrincs_block d4 := symRun {} (cut 42 15) 0x16b8#64 40
shrincs_block d5a := symRun {} (cut 57 1) 0x16f4#64 40
shrincs_block d5b := symRun {} (cut 58 1) 0x16f8#64 40
shrincs_block d6 := symRun {} (cut 59 12) 0x16fc#64 40
shrincs_block d7 := symRun {} (cut 71 1) 0x172c#64 40
shrincs_block d8 := symRun {} (cut 72 1) 0x1730#64 40
shrincs_block d9 := symRun {} (cut 73 1) 0x1734#64 40
shrincs_block d10 := symRun {} (cut 143 2) 0x184c#64 40

/-- Head of `bv_round_loop`: round `r`, top pair `t` of round `r + 1`. -/
structure Rh (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x161c#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : r ≠ 14 → NodeRegs s .x18 .x19 .x20 t.1
  snd : r ≠ 14 → NodeRegs s .x25 .x26 .x27 t.2

/-- After `unrank_cw`. -/
structure Ru (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  x21 : r ≠ 14 → s.getReg .x21 = BitVec.ofNat 64 (roundL r)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)
  rnd : s.getMem (e.sp + 104#64) = BitVec.ofNat 64 (RO_RND + 8 * r)
  digs : FDigs s r (gd.ch.digits r)
  fst : r ≠ 14 → NodeRegs s .x18 .x19 .x20 t.1
  snd : r ≠ 14 → NodeRegs s .x25 .x26 .x27 t.2

theorem nodeKeep {s t : MachineState} {c : List Reg} (hr : RegsPreserved c s t) {a b d : Reg} {nd : Node} (h : NodeRegs s a b d nd)
    (hc : ∀ r ∈ [a, b, d], r ∉ c) : NodeRegs t a b d nd :=
  ⟨(hr _ (hc _ (by simp))).trans h.1, (hr _ (hc _ (by simp))).trans h.2.1, (hr _ (hc _ (by simp))).trans h.2.2⟩

theorem roundA {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Rh e r q s) (hr : r < 15) :
    ∃ t k c, k ≤ 316 ∧ c ≤ 316 ∧ Steps verifyImage s k c t ∧ Ru e r q t ∧ t.pc = 0x16a8#64 ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.owner r) := by
  have hlo := e.lo
  have ear : ∀ k, (BitVec.ofNat 64 r) <<< 3 + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 8 * r) := fun k => by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  -- address of the table row
  have st1 := blk 3 5 d1 rfl (by decide) s h.pc (by
    simp only [Result.obligs, d1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.fr.x2, and_true]; exact e.slotOk (k := 104) (by omega) (by omega))
  set u := d1.res.toState s with hu
  have ur : RegsPreserved [.x5, .x6, .x10] s u := resRegs rfl s
  have s4 : s.getReg .x4 = 0x1000000#64 := (h.fr.gp .x4 (by decide)).trans e.htp
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (RO_RND + 8 * r) := by
    simp only [hu, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, h.x9, s4, BitVec.reduceToNat, Nat.reduceMod]
    rw [BitVec.add_comm]; exact ear RO_RND
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (8 * r) := by
    simp only [hu, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, h.x9, BitVec.reduceToNat, Nat.reduceMod]
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega)]; congr 1; omega
  have u10 : u.getReg .x10 = BitVec.ofNat 64 r := by simp only [hu, Result.toState_getReg, d1.res, RegFile.get, E.eval, h.x9]
  have s104 : (e.sp + 104#64).toNat = e.sp.toNat + 104 := e.slot (k := 104) (by omega)
  have uo : ∀ b : Word, (b.toNat < e.sp.toNat + 104 ∨ e.sp.toNat + 112 ≤ b.toNat) → u.getMem b = s.getMem b := fun b hb => by
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [d1.res, List.mem_singleton] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, h.fr.x2]
    intro hh
    have hh := congrArg BitVec.toNat hh
    omega
  have urnd : u.getMem (e.sp + 104#64) = BitVec.ofNat 64 (RO_RND + 8 * r) := by
    rw [← u5]
    simp only [hu, Result.toState_getMem, Result.toState_getReg, d1.res, memEval, Addr.eval, E.eval, RegFile.get, h.fr.x2, if_true]
  have hFu : Fr e u := by
    refine ⟨(ur _ (by decide)).trans h.fr.x2, (ur _ (by decide)).trans h.fr.x8, ?_, ?_, h.fr.gp.trans ur (fun _ h => h) (by decide)⟩
    · intro b hb
      have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
      rw [uo b (by simp only at this; omega)]; exact h.fr.mem b hb
    · rw [uo _ (by omega)]; exact h.fr.ra
  have upc : u.pc = 0x1630#64 := rfl
  clear_value u
  -- leaf, owner, word number
  have g : ∀ a, 0x1400 ≤ a → a < 0x1578 → u.getMem (BitVec.ofNat 64 a) = e.s0.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => hFu.get a (by omega)
  have w1 := hFu.rndW hr
  have u3 : u.getReg .x3 = 0x1000#64 := (hFu.gp .x3 (by decide)).trans e.hgp
  have e5120 : 0x1000#64 + BitVec.ofNat 64 (8 * r) + 1024#64 = BitVec.ofNat 64 (8 * r + 5120) := by
    rw [show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl, bv_ofNat_add, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl, bv_ofNat_add]; congr 1; omega
  have e5248 : 0x1000#64 + BitVec.ofNat 64 (8 * r) + 1152#64 = BitVec.ofNat 64 (8 * r + 5248) := by
    rw [show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl, bv_ofNat_add, show (1152#64 : Word) = BitVec.ofNat 64 1152 from rfl, bv_ofNat_add]; congr 1; omega
  have e5376 : 0x1000#64 + BitVec.ofNat 64 (8 * r) + 1280#64 = BitVec.ofNat 64 (8 * r + 5376) := by
    rw [show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl, bv_ofNat_add, show (1280#64 : Word) = BitVec.ofNat 64 1280 from rfl, bv_ofNat_add]; congr 1; omega
  have l1 : u.getMem (BitVec.ofNat 64 (8 * r + 5120)) = BitVec.ofNat 64 (gd.ch.leaf r) := by
    rw [← e.dg.leaves r hr, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l2 : u.getMem (BitVec.ofNat 64 (8 * r + 5248)) = BitVec.ofNat 64 (gd.owner r) := by
    rw [← e.dg.owners r hr, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l3 : u.getMem (BitVec.ofNat 64 (8 * r + 5376)) = BitVec.ofNat 64 (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) := by
    rw [← e.dg.words ⟨r, hr⟩, g _ (by omega) (by omega), bv_ofNat_add]
    congr 2; simp only; omega
  have hob2 : d2.res.obligs u := by
    simp only [Result.obligs, d2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u3, u5, u6, e5376, e5248, e5120, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND; omega
    · rw [bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND MEMORY_BYTES; omega) (Nat.mod_one _)
  have st2 := blk 8 6 d2 rfl (by decide) u upc hob2
  set v := d2.res.toState u with hv
  have vr : RegsPreserved [.x1, .x5, .x11, .x12, .x21, .x22, .x23] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vpc : v.pc = VF_PC_unrank_cw := rfl
  have v11 : v.getReg .x11 = BitVec.ofNat 64 (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) := by
    simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u3, u6, e5376, l3]
  have v12 : v.getReg .x12 = ADDR_BGS_DIGS := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u3]; rfl
  have v22 : v.getReg .x22 = BitVec.ofNat 64 (gd.owner r) := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u3, u6, e5248, l2]
  have v23 : v.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r) := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u3, u6, e5120, l1]
  have v21 : r ≠ 14 → v.getReg .x21 = BitVec.ofNat 64 (roundL r) := fun hr14 => by
    simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, BitVec.add_zero, u5, w1]
    exact rnd_lvl r (by omega)
  have hFv : Fr e v := hFu.step vr (memAll vm) (by decide)
  have vrnd := (vm _).trans urnd
  have v10 := (vr .x10 (by decide)).trans u10
  have v9 := ((vr .x9 (by decide)).trans (ur .x9 (by decide))).trans h.x9
  have vf : r ≠ 14 → NodeRegs v .x18 .x19 .x20 q.1 := fun h14 => nodeKeep vr (nodeKeep ur (h.fst h14) (by decide)) (by decide)
  have vs : r ≠ 14 → NodeRegs v .x25 .x26 .x27 q.2 := fun h14 => nodeKeep vr (nodeKeep ur (h.snd h14) (by decide)) (by decide)
  clear_value v
  -- digits
  have hro : RodataAt v := fun i hi => (hFv.get _ (by unfold RODATA_LO RO_R0; omega)).trans (e.ro i hi)
  obtain ⟨t, n, cyc, hn, hc, st3, ⟨tpc, tr, tm⟩, td⟩ :=
    unrankCw_specI codeAt_VF_unrank_cw v vpc ((hFv.gp .x4 (by decide)).trans e.htp) r _ hr (CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt).1 hro v10 v11 v12
  have hds : gd.ch.digits r = CodeW.plainDigitsOf r (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) := by
    rw [Choice.digits, dif_pos hr]; exact (CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt).2
  refine ⟨t, _, _, ?_, ?_, (st1.trans st2).trans st3, ⟨hFv.step tr (digs_callRg tm) (by decide), (tr _ (by decide)).trans v9,
    fun h14 => (tr _ (by decide)).trans (v21 h14), (tr _ (by decide)).trans v23,
    ((digs_callRg tm) _ (callRg_slot e (k := 104) (by omega))).trans vrnd, hds ▸ td, fun h14 => nodeKeep tr (vf h14) (by decide),
    fun h14 => nodeKeep tr (vs h14) (by decide)⟩, by rw [tpc]; rfl, (tr _ (by decide)).trans v22⟩
  · simp only [d1.res, d2.res]; omega
  · simp only [d1.res, d2.res]; omega

/-- What `ftsVerifyRoundsM` does at the bottom of round `r`. -/
def botM (gd : GoodDigest) (p : ParsedSig) (r : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 (gd.ch.leaf r) (CodeW.cap 14 2 - (gd.ch.digits r).getD 2 0) ((gd.ch.digits r).getD 2 0) p.guard
  else do
    let ans ← hQuery (wireBgsMerge gd.pos.nat r (gd.owner r) (gd.ch.leaf r) t.1 t.2)
    pure (chainNodeOf ans)

theorem rounds_succ (r : Nat) (t : Node × Node) : ftsVerifyRoundsM gd p (r + 1) t = (botM gd p r t >>= fun nd =>
    ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (roundL r) (gd.ch.leaf r) nd >>=
      ftsVerifyRoundsM gd p r) := by
  rw [ftsVerifyRoundsM, botM]
  by_cases h : r = 14
  · simp only [if_pos h]
  · simp only [if_neg h, bind_assoc, pure_bind]

/-- Hash calls at the bottom of round `r`. -/
def botN (r : Nat) (ds : List Nat) : Nat := if r = 14 then ds.getD 2 0 else 1

/-- After the last register moves: to the head of the climb. -/
theorem roundC {e : Env gd p} {r : Nat} {nd : Node} {s : MachineState} (h : Lv e r s) (hpc : s.pc = 0x1734#64)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)) (hn : NodeRegs s .x18 .x19 .x20 nd) :
    ∃ t, Steps verifyImage s 1 1 t ∧ Hd e r (roundL r - 1) (gd.ch.leaf r) nd t := by
  have st := blk 73 1 d9 rfl (by decide) s hpc (by simp [Result.obligs, d9.res, Oblig.all])
  have tr : RegsPreserved [.x25] s (d9.res.toState s) := resRegs rfl s
  refine ⟨_, st, h.step tr (memAll (resMem rfl s)) (by decide), rfl, ?_, (tr _ (by decide)).trans h23, nodeKeep tr hn (by decide)⟩
  rw [Nat.sub_self]
  simp only [Result.toState_getReg, d9.res, RegFile.get, E.eval]

theorem roundB {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Ru e r q s) (hr : r < 15) (hpc : s.pc = 0x16a8#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) :
    Sim s (botM gd p r q) (64 + 23 * botN r (gd.ch.digits r)) (botN r (gd.ch.digits r)) (fun t nd => Hd e r (roundL r - 1) (gd.ch.leaf r) nd t) := by
  have hlf : gd.ch.leaf r < 4096 := lt_of_lt_of_le (leaf_lt gd hr) ((Nat.pow_le_pow_right (by decide) (roundL_le r).2).trans (by decide))
  have st1 := blk 38 4 d3 rfl (by decide) s hpc (by simp [Result.obligs, d3.res, Oblig.all])
  set u := d3.res.toState s with hu
  have ur : RegsPreserved [.x5, .x7, .x24] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u24 : u.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) := by
    simp only [hu, Result.toState_getReg, d3.res, RegFile.get, E.eval, BinOp.eval, h.fr.x8, h22, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 _ _ (lt_trans (posNat_lt gd.pos) (by decide)) (lt_trans (owner_lt gd r) (by decide))
  have upc : u.pc = if r = 14 then 0x16b8#64 else 0x16fc#64 := by
    simp only [hu, Result.toState_pc, d3.res, E.eval, CmpOp.eval, h.x9]
    clear * - hr; revert r; decide
  have hFu : Fr e u := h.fr.step ur (memAll um) (by decide)
  have u9 := (ur .x9 (by decide)).trans h.x9
  have u23 := (ur .x23 (by decide)).trans h.x23
  have u21 := fun h14 => (ur .x21 (by decide)).trans (h.x21 h14)
  have uf := fun h14 => nodeKeep ur (h.fst h14) (by decide)
  have us := fun h14 => nodeKeep ur (h.snd h14) (by decide)
  have urnd := (um _).trans h.rnd
  have ud : FDigs u r (gd.ch.digits r) := fun d hd => (um _).trans (h.digs d hd)
  clear_value u
  by_cases h14 : r = 14
  · subst h14
    rw [if_pos rfl] at upc
    simp only [botM, botN, if_true]
    have hdg := digit_le gd (r := 14) (d := 2) (by decide) (by decide)
    have hc2 : CodeW.cap 14 2 = 19 := rfl
    have hm2 := ud 2 (by decide)
    set dg := (gd.ch.digits 14).getD 2 0 with hdgd
    have hg := e.sig.chains 0 (by decide)
    have g0 : u.getMem 8192#64 = nodeLo0 p.guard := (hFu.get 8192 (by omega)).trans hg.1
    have g1 : u.getMem 8200#64 = nodeLo1 p.guard := (hFu.get 8200 (by omega)).trans hg.2.1
    have g2 : u.getMem 8208#64 = BitVec.ofNat 64 (nodeHiBit p.guard) := (hFu.get 8208 (by omega)).trans hg.2.2
    have hm2' : u.getMem 4688#64 = BitVec.ofNat 64 dg := hm2
    have u3 : u.getReg .x3 = 0x1000#64 := (hFu.gp .x3 (by decide)).trans e.hgp
    have st2 := blk 42 15 d4 rfl (by decide) u upc (by simp [Result.obligs, d4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u3]; decide)
    set v := d4.res.toState u with hv
    have vr : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have vpc : v.pc = VF_PC_run_chain := rfl
    have v1 : v.getReg .x1 = 0x16f4#64 := by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]
    have v21 : v.getReg .x21 = BitVec.ofNat 64 (roundL 14) := by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]; rfl
    have vn : NodeRegs v .x10 .x11 .x12 p.guard := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, g0, g1, g2]
    have v13 : v.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 (gd.ch.leaf 14) 2 0 0 := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, BinOp.eval, u23, BitVec.reduceToNat, Nat.reduceMod]; exact hdrLast _ hlf
    have v14 := (show v.getReg .x14 = u.getReg .x24 by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]).trans u24
    have v15 : v.getReg .x15 = BitVec.ofNat 64 (CodeW.cap 14 2 - dg) := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, BinOp.eval, u3]; change BitVec.ofNat 64 19 - u.getMem 4688#64 = _; rw [hm2']; exact bv_ofNat_sub (a := 19) (by omega) (by omega)
    have v16 : v.getReg .x16 = BitVec.ofNat 64 dg := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, BinOp.eval, u3]; exact hm2'
    have v17 : v.getReg .x17 = if decide (14 = 14 ∧ 2 = 2) then 1#64 else 0#64 := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]; rfl
    have hLv : Lv e 14 v := ⟨hFu.step vr (memAll vm) (by decide), (vr _ (by decide)).trans u9, (vr _ (by decide)).trans u24, v21, (vm _).trans urnd,
      fun d hd => (vm _).trans (ud d hd)⟩
    have v23 := (vr .x23 (by decide)).trans u23
    clear_value v
    refine Sim.mono (K := 4 + (17 + ((26 + 23 * dg) + (6 + (1 + 0))))) (B := dg + 0) ?_ (by omega) (by omega) (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps st2 17 (by decide) (by decide) ?_)
    rw [← bind_pure (ftsChainM _ _ _ _ _ _ _ _)]
    refine Sim.bind (chainCall v vpc ((hLv.gp .x3 (by decide)).trans e.hgp) gd.pos.nat 14 (gd.owner 14) 2 _ (CodeW.cap 14 2 - dg) dg p.guard (by omega) vn v13 v14 v15 v16 v17) ?_
    rintro w nd ⟨wpc, wn, wr, wm⟩
    rw [v1] at wpc
    have hLw := hLv.step wr wm (by decide)
    have w23 := (wr .x23 (by decide)).trans v23
    have st3a := blk 57 1 d5a rfl (by decide) w (wpc.trans rfl) (by simp [Result.obligs, d5a.res, Oblig.all])
    set w1 := d5a.res.toState w with hw1
    have rw1 : RegsPreserved [.x29] w w1 := resRegs rfl w
    have mw1 : ∀ a, w1.getMem a = w.getMem a := resMem rfl w
    have w1_29 : w1.getReg .x29 = 0x16f8#64 := rfl
    have w1_pc : w1.pc = VF_PC_vf_mv18 := rfl
    have w1n : NodeRegs w1 .x10 .x11 .x12 nd := nodeKeep rw1 wn (by decide)
    have hLw1 := hLw.step rw1 (memAll mw1) (by decide)
    clear_value w1
    obtain ⟨w2, st3b, w2pc, w2n, rw2, mw2⟩ := vf_mv18_spec w1 w1_pc nd w1n
    have hLw2 := hLw1.step rw2 (memAll mw2) (by decide)
    have st3c := blk 58 1 d5b rfl (by decide) w2 (by rw [w2pc, w1_29]; rfl) (by simp [Result.obligs, d5b.res, Oblig.all])
    have rw3 : RegsPreserved [] w2 (d5b.res.toState w2) := resRegs rfl w2
    obtain ⟨y, st4, hy⟩ := roundC (hLw2.step rw3 (memAll (resMem rfl w2)) (by decide)) rfl
      ((rw3 _ (by decide)).trans ((rw2 _ (by decide)).trans ((rw1 _ (by decide)).trans w23))) (nodeKeep rw3 w2n (by decide))
    exact Sim.steps ((st3a.trans st3b).trans st3c) 6 (by decide) (by decide) (Sim.steps st4 1 le_rfl le_rfl (Sim.pure hy))
  · rw [if_neg h14] at upc
    simp only [botM, botN, if_neg h14]
    have uf := uf h14
    have us := us h14
    have st2 := blk 59 12 d6 rfl (by decide) u upc (by simp [Result.obligs, d6.res, Oblig.all])
    set v := d6.res.toState u with hv
    have vr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have vpc : v.pc = VF_PC_hash_merge_m := rfl
    have v1 : v.getReg .x1 = 0x172c#64 := by simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval]
    have v10 : v.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 0 := by
      simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, BinOp.eval, u9, u23, BitVec.reduceToNat, Nat.reduceMod]
      exact hdrLeaf r _ (by omega) hlf
    have v11 := (show v.getReg .x11 = u.getReg .x24 by simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval]).trans u24
    have vl : NodeRegs v .x12 .x13 .x14 q.1 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, uf.1, uf.2.1, uf.2.2]
    have vr' : NodeRegs v .x15 .x16 .x17 q.2 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, us.1, us.2.1, us.2.2]
    have hLv : Lv e r v := ⟨hFu.step vr (memAll vm) (by decide), (vr _ (by decide)).trans u9, (vr _ (by decide)).trans u24,
      (vr _ (by decide)).trans (u21 h14), (vm _).trans urnd, fun d hd => (vm _).trans (ud d hd)⟩
    have v23 := (vr .x23 (by decide)).trans u23
    clear_value v
    refine Sim.mono (K := 4 + (13 + (20 + (2 + (17 + (5 + (1 + 0))))))) (B := 1 + 0) ?_ (by omega) (by omega) (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps st2 13 (by decide) (by decide) ?_)
    refine Sim.bind (mergeCall v vpc ((hLv.gp .x3 (by decide)).trans e.hgp) KIND_BGS_LEAF r _ _ 0 0 q.1 q.2 v10 v11 vl vr') ?_
    rintro w ans ⟨wpc, wh, wr, wm⟩
    rw [v1] at wpc
    have hLw := hLv.step wr wm (by decide)
    have w23 := (wr .x23 (by decide)).trans v23
    have st3 := blk 71 1 d7 rfl (by decide) w (wpc.trans rfl) (by simp [Result.obligs, d7.res, Oblig.all])
    refine Sim.steps st3 2 (by decide) (by decide) ?_
    set x := d7.res.toState w with hx
    have xr : RegsPreserved [.x1] w x := resRegs rfl w
    have xm : ∀ a, x.getMem a = w.getMem a := resMem rfl w
    have x1 : x.getReg .x1 = 0x1730#64 := by simp only [hx, Result.toState_getReg, d7.res, RegFile.get, E.eval]
    have xpc : x.pc = VF_PC_hout_node_c1 := rfl
    have hLx := hLw.step xr (memAll xm) (by decide)
    have x23 := (xr .x23 (by decide)).trans w23
    simp only [← xm] at wh
    clear_value x
    obtain ⟨y, st4, ypc, y1, y2, y3, yr, ym⟩ := houtNodeChain_spec codeAt_VF_hout_node_c1 codeAt_VF_hout_nodem x xpc ((hLx.gp .x3 (by decide)).trans e.hgp) ans wh.1 wh.2.1 wh.2.2
    refine Sim.steps st4 17 (by decide) (by decide) ?_
    rw [x1] at ypc
    have hLy := hLx.step yr (memAll ym) (by decide)
    have st5a := blk 72 1 d8 rfl (by decide) y (ypc.trans rfl) (by simp [Result.obligs, d8.res, Oblig.all])
    set z := d8.res.toState y with hz
    have zr : RegsPreserved [.x29] y z := resRegs rfl y
    have zm : ∀ a, z.getMem a = y.getMem a := resMem rfl y
    have z29 : z.getReg .x29 = 0x1734#64 := rfl
    have zpc : z.pc = VF_PC_vf_mv18 := rfl
    have hLz := hLy.step zr (memAll zm) (by decide)
    have zn : NodeRegs z .x10 .x11 .x12 (chainNodeOf ans) := nodeKeep zr ⟨y1, y2, y3⟩ (by decide)
    clear_value z
    obtain ⟨z2, st5b, z2pc, z2n, rz2, mz2⟩ := vf_mv18_spec z zpc (chainNodeOf ans) zn
    obtain ⟨t, st6, ht⟩ := roundC (hLz.step rz2 (memAll mz2) (by decide)) (by rw [z2pc, z29]; rfl)
      ((rz2 _ (by decide)).trans ((zr _ (by decide)).trans ((yr _ (by decide)).trans x23))) z2n
    exact Sim.steps (st5a.trans st5b) 5 (by decide) (by decide) (Sim.steps st6 1 le_rfl le_rfl (Sim.pure ht))

/-- Cost of one round, and of rounds `n - 1` down to 0. -/
def rK (r : Nat) : Nat := if r < 2 then 2024 else 1820
def rB (r : Nat) : Nat := if r = 0 then 40 else if r < 14 then 38 else 45
def sumK : Nat → Nat | 0 => 0 | r + 1 => rK r + sumK r
def sumB : Nat → Nat | 0 => 0 | r + 1 => rB r + sumB r

theorem cost_ok : ∀ r < 15, ∀ w ∈ CodeW.words r, 382 + 195 * roundL r + 23 * (botN r w + wk r w (roundL r)) ≤ rK r ∧
    botN r w + (roundL r + wk r w (roundL r)) ≤ rB r := by decide +kernel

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
  refine Sim.mono (K := 316 + ((64 + 23 * botN r (gd.ch.digits r)) + ((195 * (L + 1) + 23 * wk r (gd.ch.digits r) (L + 1)) + (2 + K))))
    (B := botN r (gd.ch.digits r) + ((L + wk r (gd.ch.digits r) (L + 1)) + B)) ?_ (by rw [hL] at c1; omega) (by rw [hL] at c2; omega) (fun _ _ h => h)
  refine Sim.steps st 316 hk hc (Sim.bind (roundB hu hr tpc t22) fun u nd hH => ?_)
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
    have st := blk 143 2 d10 rfl (by decide) t ht.pc (by simp [Result.obligs, d10.res, Oblig.all])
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

shrincs_block e1 := symRun {} (cut 145 6) 0x1854#64 40
shrincs_block e2 := symRun {} (cut 151 7) 0x186c#64 40
shrincs_block e4b := symRun {} (cut 158 1) 0x1888#64 10
shrincs_block e5 := symRun {} (cut 159 7) 0x188c#64 40
shrincs_block e6 := symRun {} (cut 166 1) 0x18a8#64 40
shrincs_block e7a := symRun {} (cut 167 1) 0x18ac#64 40
shrincs_block e7b := symRun {} (cut 168 2) 0x18b0#64 40
shrincs_block b1 := symRun {} (cut 0 1) 0x1610#64 40
shrincs_block b2 := symRun {} (cut 1 2) 0x1614#64 40

/-- In the loop `bv_mk_loop` with `h` levels: node `cur` of height `k`. -/
structure Tr (e : Env gd p) (h k idx : Nat) (cur : Node) (s : MachineState) : Prop where
  fr : Fr e s
  x21 : s.getReg .x21 = BitVec.ofNat 64 h
  x22 : s.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * k)
  x25 : s.getReg .x25 = BitVec.ofNat 64 k
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x18 .x19 .x20 cur

theorem Tr.step {e : Env gd p} {h k idx : Nat} {cur : Node} {s t : MachineState} (H : Tr e h k idx cur s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x21, .x22, .x25, .x23, .x18, .x19, .x20], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Tr e h k idx cur t where
  fr := H.fr.step hr (hash_callRg hm) (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x21 := (hr _ (hc _ (by simp))).trans H.x21
  x22 := (hr _ (hc _ (by simp))).trans H.x22
  x25 := (hr _ (hc _ (by simp))).trans H.x25
  x23 := (hr _ (hc _ (by simp))).trans H.x23
  nd := nodeKeep hr H.nd (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))

/-- A path node. -/
theorem sibW {e : Env gd p} {s : MachineState} (h : Fr e s) {j : Nat} (hj : j < 36) (cur : Node) :
    (∀ k ≤ 24, k % 8 = 0 → accessValid (BitVec.ofNat 64 (32 * j + (0x30a0 + k))) 8 = true) ∧
      s.getMem (BitVec.ofNat 64 (32 * j + 0x30a0)) ||| (s.getMem (BitVec.ofNat 64 (32 * j + 0x30b8)) &&& nodeLo0 cur) = nodeLo0 (sibAt gd.pos p j cur) ∧
      s.getMem (BitVec.ofNat 64 (32 * j + 0x30a8)) = nodeLo1 (sibAt gd.pos p j cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p j cur)) := by
  have g := e.sl.join (fun j => (e.hd j).trans (by decide)) hj cur
  rw [show mnodeA j + 24 = 32 * j + 0x30b8 by unfold mnodeA; omega, show mnodeA j + 8 = 32 * j + 0x30a8 by unfold mnodeA; omega,
    show mnodeA j = 32 * j + 0x30a0 by unfold mnodeA; omega] at g
  refine ⟨fun k hk h8 => valid8 (by omega) (by unfold MEMORY_BYTES; omega), ?_, ?_, g.2.2⟩
  · rw [h.get _ (by omega), h.get _ (by omega)]; exact g.1
  · rw [h.get _ (by omega)]; exact g.2.1

theorem shl5 {j : Nat} (hj : j < 36) (k : Nat) : BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + k) := by
  rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem shl5' {j : Nat} (hj : j < 36) (k : Nat) : 0x30a0#64 + BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + (0x30a0 + k)) := by
  rw [BitVec.add_comm 0x30a0#64, show (0x30a0#64 : Word) = BitVec.ofNat 64 0x30a0 from rfl, shl5 hj, bv_ofNat_add, Nat.add_assoc]

/-- The path node as `bv_mk_loop` and the tail compute it. -/
theorem sibX {e : Env gd p} {s : MachineState} (h : Fr e s) {j : Nat} (hj : j < 36) (cur : Node) :
    (accessValid (0x30a0#64 + BitVec.ofNat 64 j <<< 5) 8 = true ∧ accessValid (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 8#64) 8 = true ∧
      accessValid (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 24#64) 8 = true) ∧
    s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5) ||| (s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 24#64) &&& nodeLo0 cur) = nodeLo0 (sibAt gd.pos p j cur) ∧
      s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 8#64) = nodeLo1 (sibAt gd.pos p j cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p j cur)) := by
  obtain ⟨va, m1, m2, m3⟩ := sibW h hj cur
  have q0 := shl5' hj 0
  have q1 := shl5' hj 8
  have q2 := shl5' hj 24
  rw [BitVec.add_zero] at q0
  rw [q1, q2, q0]
  exact ⟨⟨va 0 (by omega) (by omega), va 8 (by omega) (by omega), va 24 (by omega) (by omega)⟩, m1, m2, m3⟩

/-- Both children in order, at `bv_mk_merge` (via `vf_sib_ord`). -/
theorem treeA {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x186c#64) (hk : k < 36)
    (hi : idx < 4096) :
    ∃ t n, n ≤ 27 ∧ Steps verifyImage s n n t ∧ Fr e t ∧ t.getReg .x21 = BitVec.ofNat 64 h ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * (k + 1)) ∧ t.getReg .x25 = BitVec.ofNat 64 k ∧
      t.getReg .x23 = BitVec.ofNat 64 idx ∧ NodeRegs t .x18 .x19 .x20 cur ∧
      t.pc = 0x1888#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur (sibAt gd.pos p k cur)).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur (sibAt gd.pos p k cur)).2 ∧ nodeHiBit (sibAt gd.pos p k cur) = 0 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨⟨va, vb, vc⟩, m1, m2, m3⟩ := sibX H.fr hk cur
  have heq5 : 0x30a0#64 + BitVec.ofNat 64 k <<< 5 = BitVec.ofNat 64 (0x30a0 + 32 * k) := by
    have q0 := shl5' hk 0; rw [BitVec.add_zero, Nat.add_zero] at q0; rw [q0]; congr 1; omega
  rw [heq5] at va vb vc m1 m2
  have st1 := blk 151 7 e2 rfl (by decide) s hpc (by simp [Result.obligs, e2.res, Oblig.all])
  set u := e2.res.toState s with hu
  have ur : RegsPreserved [.x5, .x12, .x13, .x14, .x22, .x28, .x29] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have ufr : Fr e u := H.fr.step ur (memAll um) (by decide)
  have u21 : u.getReg .x21 = BitVec.ofNat 64 h := (ur _ (by decide)).trans H.x21
  have u22 : u.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * (k + 1)) := by
    simp only [hu, Result.toState_getReg, e2.res, RegFile.get, E.eval, BinOp.eval, H.x22]
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have u25 : u.getReg .x25 = BitVec.ofNat 64 k := (ur _ (by decide)).trans H.x25
  have u23 : u.getReg .x23 = BitVec.ofNat 64 idx := (ur _ (by decide)).trans H.x23
  have und : NodeRegs u .x18 .x19 .x20 cur := nodeKeep ur H.nd (by decide)
  have upc : u.pc = VF_PC_vf_sib_ord + 16#64 := rfl
  have u29 : u.getReg .x29 = 0x1888#64 := rfl
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (0x30a0 + 32 * k) := H.x22
  have u28 : u.getReg .x28 = BitVec.ofNat 64 idx := H.x23
  have ua : NodeRegs u .x12 .x13 .x14 cur := ⟨H.nd.1, H.nd.2.1, H.nd.2.2⟩
  have hhi0 : nodeHiBit (sibAt gd.pos p k cur) = 0 := by
    have hlt : nodeHiBit (sibAt gd.pos p k cur) < 2 := nodeHiBit_lt2 _
    have := congrArg BitVec.toNat m3.symm
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    exact this
  clear_value u
  obtain ⟨t, n, hn, st2, tpc, o1, o2, tr, tm⟩ := vf_sib_ord_spec u upc idx (by omega) (BitVec.ofNat 64 (0x30a0 + 32 * k)) cur (sibAt gd.pos p k cur)
    u5 u28 ua va vb vc (by rw [um, um]; exact m1) (by rw [um]; exact m2) hhi0
  exact ⟨t, 7 + n, by omega, st1.trans st2, ufr.step tr (memAll tm) (by decide), (tr _ (by decide)).trans u21,
    (tr _ (by decide)).trans u22, (tr _ (by decide)).trans u25, (tr _ (by decide)).trans u23, nodeKeep tr und (by decide),
    by rw [tpc, u29]; rfl, o1, o2, hhi0, fun a => (tm a).trans (um a)⟩

/-- One hashed level. -/
theorem treeB {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x186c#64) (hk : k < h) (hh : h < 36 - 4)
    (hi : idx < 4096) :
    Sim s (do let ans ← hQuery (wireBgsMerkle gd.pos.nat k (idx / 2) (order idx cur (sibAt gd.pos p k cur)).1 (order idx cur (sibAt gd.pos p k cur)).2)
              pure (merkleNodeOf ans)) (27 + (1 + (8 + (20 + (1 + (16 + (7 + 0))))))) (1 + 0)
      (fun t nd => Tr e h (k + 1) (idx / 2) nd t ∧ t.pc = 0x186c#64 ∧ nodeHiBit nd = 0) := by
  obtain ⟨t, n, hn, st0, tfr, t21, t22, t25, t23, tnd, tpc, hl, hr, -, -⟩ := treeA H hpc (by omega) hi
  refine Sim.steps st0 27 hn hn ?_
  have stB := blk 158 1 e4b rfl (by decide) t tpc (by simp [Result.obligs, e4b.res, Oblig.all])
  refine Sim.steps stB 1 le_rfl le_rfl ?_
  have tBpc : (e4b.res.toState t).pc = 0x188c#64 := by
    simp only [Result.toState_pc, e4b.res, E.eval, CmpOp.eval, t25, t21]
    have hne : BitVec.ofNat 64 k ≠ BitVec.ofNat 64 h := fun e => by
      replace e := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at e; omega
    simp [hne]
  have rB : RegsPreserved [] t (e4b.res.toState t) := resRegs rfl t
  have tfr := tfr.step rB (memAll (resMem rfl t)) (by decide)
  have t21 := (rB _ (by decide)).trans t21
  have t22 := (rB _ (by decide)).trans t22
  have t25 := (rB _ (by decide)).trans t25
  have t23 := (rB _ (by decide)).trans t23
  have tnd := nodeKeep rB tnd (by decide)
  have hl := nodeKeep rB hl (by decide)
  have hr := nodeKeep rB hr (by decide)
  generalize e4b.res.toState t = t at *
  have st1 := blk 159 7 e5 rfl (by decide) t tBpc (by simp [Result.obligs, e5.res, Oblig.all])
  refine Sim.steps st1 8 (by decide) (by decide) ?_
  set u := e5.res.toState t with hu
  have ur : RegsPreserved [.x1, .x5, .x10, .x11, .x23] t u := resRegs rfl t
  have u1 : u.getReg .x1 = 0x18a8#64 := by simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval]
  have hsr : BitVec.ofNat 64 idx >>> 1 = BitVec.ofNat 64 (idx / 2) := shr1 idx (by omega)
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, t23, BitVec.reduceToNat, Nat.reduceMod, hsr]
  have u10 : u.getReg .x10 = packHdr0 0 KIND_BGS_MERKLE 0 (idx / 2) k 0 0 := by
    simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, t23, t25, BitVec.reduceToNat, Nat.reduceMod, hsr]
    exact hdrMerkle _ _ (by omega) (by omega)
  have hw1 : bgsWord1 gd.pos.nat 0 0 = gd.pos.nat := by
    unfold bgsWord1; rw [Nat.mod_eq_of_lt (lt_trans (posNat_lt gd.pos) (by decide))]; simp
  have u11 : u.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 0) := by
    rw [hw1]; exact (show u.getReg .x11 = t.getReg .x8 by simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval]).trans tfr.x8
  have ufr : Fr e u := tfr.step ur (memAll (resMem rfl t)) (by decide)
  have u21 := (ur _ (by decide)).trans t21
  have u22 := (ur _ (by decide)).trans t22
  have u25 := (ur _ (by decide)).trans t25
  have ul := nodeKeep ur hl (by decide)
  have ur' := nodeKeep ur hr (by decide)
  have upc : u.pc = VF_PC_hash_merge_m := rfl
  clear_value u
  have hmc : Sim u (hQuery (wireBgsMerkle gd.pos.nat k (idx / 2) (order idx cur (sibAt gd.pos p k cur)).1 (order idx cur (sibAt gd.pos p k cur)).2)) 20 1
      (fun t ans => t.pc = u.getReg .x1 &&& ~~~1#64 ∧ (t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) ∧ RegsPreserved hashMergeMClob u t ∧ MemEqOutside hashBufRange u t) := by
    refine (hashMergeN_z56 u upc ((ufr.gp .x3 (by decide)).trans e.hgp) KIND_BGS_MERKLE 0 _ (idx / 2) k 0 _ _ u10 u11 ul.1 ul.2.1 ul.2.2 ur'.1 ur'.2.1 ur'.2.2).conseq (by decide) ?_
    rintro t a c ⟨h1, h2, h3, h4, _, _, h6, h7, rfl⟩ _
    exact ⟨⟨h1, ⟨h2, h3, h4⟩, h6, h7⟩, by simp only [Cost]; constructor <;> omega⟩
  refine Sim.bind hmc ?_
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  have vfr := ufr.step vr (hash_callRg vme) (by decide)
  have st2 := blk 166 1 e6 rfl (by decide) v (vpc.trans rfl) (by simp [Result.obligs, e6.res, Oblig.all])
  refine Sim.steps st2 1 (by decide) (by decide) ?_
  set w := e6.res.toState v with hw
  have wr : RegsPreserved [.x1] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have w1 : w.getReg .x1 = 0x18ac#64 := by simp only [hw, Result.toState_getReg, e6.res, RegFile.get, E.eval]
  have wpc : w.pc = VF_PC_hout_nodem := rfl
  have wfr := vfr.step wr (memAll wm) (by decide)
  simp only [← wm] at vm
  clear_value w
  obtain ⟨x, st3, xpc, x1, x2, x3, xr, xm⟩ := houtNodeM_spec codeAt_VF_hout_nodem w wpc ((wfr.gp .x3 (by decide)).trans e.hgp) ans vm.1 vm.2.1 vm.2.2
  rw [w1] at xpc
  have xfr := wfr.step xr (memAll xm) (by decide)
  refine Sim.steps st3 16 (by decide) (by decide) ?_
  have st4a := blk 167 1 e7a rfl (by decide) x (xpc.trans rfl) (by simp [Result.obligs, e7a.res, Oblig.all])
  set x' := e7a.res.toState x with hx'
  have rx' : RegsPreserved [.x29] x x' := resRegs rfl x
  have mx' : ∀ a, x'.getMem a = x.getMem a := resMem rfl x
  have x'29 : x'.getReg .x29 = 0x18b0#64 := rfl
  have x'pc : x'.pc = VF_PC_vf_mv18 := rfl
  have x'n : NodeRegs x' .x10 .x11 .x12 (merkleNodeOf ans) := nodeKeep rx' ⟨x1, x2, x3⟩ (by decide)
  have x'fr := xfr.step rx' (memAll mx') (by decide)
  clear_value x'
  obtain ⟨y, st4b, ypc, yn, ry, my⟩ := vf_mv18_spec x' x'pc (merkleNodeOf ans) x'n
  have st4c := blk 168 2 e7b rfl (by decide) y (by rw [ypc, x'29]; rfl) (by simp [Result.obligs, e7b.res, Oblig.all])
  refine Sim.steps ((st4a.trans st4b).trans st4c) 7 (by decide) (by decide) (Sim.pure ?_)
  have rz : RegsPreserved [.x25] y (e7b.res.toState y) := resRegs rfl y
  have h25 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
  have kp : ∀ r ∈ ([Reg.x21, .x22, .x23, .x25] : List Reg), y.getReg r = u.getReg r := fun r hr => by
    have h1 : r ∉ ([Reg.x18, .x19, .x20] : List Reg) := by revert hr; cases r <;> decide
    have h2 : r ∉ ([Reg.x29] : List Reg) := by revert hr; cases r <;> decide
    have h3 : r ∉ houtNodeC1Clob := by revert hr; cases r <;> decide
    have h4 : r ∉ ([Reg.x1] : List Reg) := by revert hr; cases r <;> decide
    have h5 : r ∉ hashMergeMClob := by revert hr; cases r <;> decide
    rw [ry r h1, rx' r h2, xr r h3, wr r h4, vr r h5]
  refine ⟨⟨(x'fr.step ry (memAll my) (by decide)).step rz (memAll (resMem rfl y)) (by decide),
    (rz _ (by decide)).trans ((kp .x21 (by decide)).trans u21),
    (rz _ (by decide)).trans ((kp .x22 (by decide)).trans u22), ?_,
    (rz _ (by decide)).trans ((kp .x23 (by decide)).trans u23),
    nodeKeep rz yn (by decide)⟩, rfl, merkle_hiBit_zero (inMerkle_merkleNodeOf ans)⟩
  simp only [Result.toState_getReg, e7b.res, RegFile.get, E.eval, BinOp.eval, (kp .x25 (by decide)).trans u25, h25]

theorem climb_succ (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) (n k idx : Nat) (cur : Node) :
    climbM ask sib (n + 1) k idx cur = (do let ans ← hQuery (ask k (idx / 2) (order idx cur (sib k cur)).1 (order idx cur (sib k cur)).2); pure (merkleNodeOf ans)) >>=
      climbM ask sib n (k + 1) (idx / 2) := by
  simp only [climbM, bind_assoc, pure_bind]

/-- The loop: `n + 1` levels left. -/
theorem tree {e : Env gd p} {h : Nat} (hh : h < 36 - 4) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState), k + (n + 1) = h → idx < 4096 →
    Tr e h k idx cur s → s.pc = 0x186c#64 →
    Sim s (climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (n + 1) k idx cur) (80 * (n + 1)) (n + 1) (fun t nd =>
      Tr e h h (idx / 2 ^ (n + 1)) nd t ∧ t.pc = 0x186c#64 ∧ nodeHiBit nd = 0)
  | 0, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]; simp only [climbM]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 0) (B' := 0) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc, thi⟩
    refine Sim.pure ⟨?_, tpc, thi⟩
    have : k + 1 = h := by omega
    rw [pow_one, ← this]; rw [← this] at hT; exact hT
  | n + 1, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 80 * (n + 1)) (B' := n + 1) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc, -⟩
    refine (tree hh n (k + 1) (idx / 2) nd t (by omega) (by omega) hT tpc).mono le_rfl le_rfl ?_
    intro u a hu
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hu

/-- The pair below the root: falls directly into `ht_verify` with `(L, R)` in `x12..x17`, `x22 = 0x30a0 + 32*(h+1)` and `sp = e.sp`. -/
theorem tail {e : Env gd p} {h idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h h idx cur s) (hpc : s.pc = 0x186c#64) (hh : h < 36)
    (hi : idx < 4096) (hhi : nodeHiBit cur = 0) :
    ∃ t n c, n ≤ 35 ∧ c ≤ 35 ∧ Steps verifyImage s n c t ∧ t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = e.sp ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧ NodeRegs t .x12 .x13 .x14 (order idx cur (sibAt gd.pos p h cur)).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur (sibAt gd.pos p h cur)).2 ∧ t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * (h + 1)) ∧
      nodeHiBit (order idx cur (sibAt gd.pos p h cur)).1 = 0 ∧ nodeHiBit (order idx cur (sibAt gd.pos p h cur)).2 = 0 := by
  obtain ⟨u, n0, hn0, st0, ufr, u21, u22, u25, _, _, upc, hl, hr, hshi, -⟩ := treeA H hpc hh hi
  have stB := blk 158 1 e4b rfl (by decide) u upc (by simp [Result.obligs, e4b.res, Oblig.all])
  have rB : RegsPreserved [] u (e4b.res.toState u) := resRegs rfl u
  have vBpc : (e4b.res.toState u).pc = VF_PC_ht_verify := by
    simp only [Result.toState_pc, e4b.res, E.eval, CmpOp.eval, u25, u21]; simp
  have vfr := ufr.step rB (memAll (resMem rfl u)) (by decide)
  have hord : nodeHiBit (order idx cur (sibAt gd.pos p h cur)).1 = 0 ∧ nodeHiBit (order idx cur (sibAt gd.pos p h cur)).2 = 0 := by
    unfold order; split_ifs <;> (first | exact ⟨hhi, hshi⟩ | exact ⟨hshi, hhi⟩)
  exact ⟨e4b.res.toState u, n0 + 1, n0 + 1, by omega, by omega, st0.trans stB, vBpc, vfr.x2, vfr.gp, vfr.mem,
    nodeKeep rB hl (by decide), nodeKeep rB hr (by decide), (rB _ (by decide)).trans u22, hord.1, hord.2⟩

/-- Entry: load the position, start with round 14. The slot 0 of the frame keeps what it held. -/
theorem entry {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getMem e.sp = e.ra) : ∃ t, Steps verifyImage s 3 3 t ∧ Rh e 14 0 t := by
  have hlo := e.lo
  have hhi := e.hi
  have st1 := blk 0 1 b1 rfl (by decide) s hpc (by simp [Result.obligs, b1.res, Oblig.all])
  set u := b1.res.toState s with hu
  have ur : RegsPreserved [.x2] s u := resRegs rfl s
  have u2 : u.getReg .x2 = e.sp := by simp only [hu, Result.toState_getReg, b1.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have uo : ∀ b, b ≠ e.sp → u.getMem b = s.getMem b := fun b _ => by rw [hu]; exact resMem rfl s b
  have ura : u.getMem e.sp = e.ra := by rw [hu]; exact (resMem rfl s e.sp).trans hra
  have upc : u.pc = 0x1614#64 := rfl
  clear_value u
  have um : MemEqOutside e.rg e.s0 u := fun b hb => by
    rw [hs]
    refine uo b ?_
    rintro rfl
    have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
    simp only at this; omega
  have upos : u.getMem 4320#64 = BitVec.ofNat 64 gd.pos.nat := by
    rw [uo _ (fun h => by have := congrArg BitVec.toNat h; rw [← this] at hlo; revert hlo; decide), ← hs]; exact e.dg.pos
  have u3 : u.getReg .x3 = 0x1000#64 := (ur .x3 (by decide)).trans (hs ▸ e.hgp)
  have st2 := blk 1 2 b2 rfl (by decide) u upc (by simp [Result.obligs, b2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u3]; decide)
  have vr : RegsPreserved [.x8, .x9] u (b2.res.toState u) := resRegs rfl u
  have vm : ∀ a, (b2.res.toState u).getMem a = u.getMem a := resMem rfl u
  refine ⟨_, Steps.of_eq (st1.trans st2) rfl rfl, ⟨(vr _ (by decide)).trans u2, ?_, um.trans (memAll vm), (vm _).trans ura, ?_⟩, rfl, ?_,
    fun h => absurd rfl h, fun h => absurd rfl h⟩
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval, BinOp.eval, u3]; exact upos
  · rw [hs]; exact ur.trans vr (by decide) (by decide)
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval]

/-- From the top of round 0 to the tree loop. -/
theorem mid {e : Env gd p} {s : MachineState} {cur : Node} (h0 : Lv e 0 s) (hpc : s.pc = 0x184c#64) (hn : NodeRegs s .x18 .x19 .x20 cur) :
    ∃ t, Steps verifyImage s 8 8 t ∧ Tr e (gd.pos.uLog - 1) 0 (gd.owner 0) cur t ∧ t.pc = 0x186c#64 := by
  have st0 := blk 143 2 d10 rfl (by decide) s hpc (by simp [Result.obligs, d10.res, Oblig.all])
  have r0 : RegsPreserved [.x9] s (d10.res.toState s) := resRegs rfl s
  have h := h0.toFr.step r0 (memAll (resMem rfl s)) (by decide)
  have hpc' : (d10.res.toState s).pc = 0x1854#64 := by
    simp only [Result.toState_pc, d10.res, E.eval, BinOp.eval, CmpOp.eval, h0.x9]; decide
  replace hn := nodeKeep r0 hn (by decide)
  generalize d10.res.toState s = s' at *
  have h1 : s'.getMem 4368#64 = BitVec.ofNat 64 (gd.owner 0) := (h.get 4368 (by omega)).trans e.dg.own0
  have h2 : s'.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := (h.get 4376 (by omega)).trans e.dg.uLog
  have s3 : s'.getReg .x3 = 0x1000#64 := (h.gp .x3 (by decide)).trans e.hgp
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have st := blk 145 6 e1 rfl (by decide) s' hpc' (by simp [Result.obligs, e1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, s3]; decide)
  have tr : RegsPreserved [.x5, .x21, .x22, .x23, .x25] s' (e1.res.toState s') := resRegs rfl s'
  refine ⟨_, Steps.of_eq (st0.trans st) rfl rfl, ⟨h.step tr (memAll (resMem rfl s')) (by decide), ?_, ?_, ?_, ?_, nodeKeep tr hn (by decide)⟩, rfl⟩
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, BinOp.eval, s3]
    change s'.getMem 4376#64 + 18446744073709551615#64 = _
    rw [h2, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      bv_ofNat_toNat_of_lt (by omega)]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, BinOp.eval, s3]; exact h1

/-- The whole routine. -/
theorem whole {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getMem e.sp = e.ra) :
    Sim s (ftsVerifyM gd p) 28400 600 (fun t r => t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = e.sp ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧ NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0) := by
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have how := owner_lt gd 0
  obtain ⟨n, hn⟩ : ∃ n, gd.pos.uLog - 1 = n + 1 := ⟨gd.pos.uLog - 2, by omega⟩
  have hK : sumK (14 + 1) ≤ 27710 ∧ sumB (14 + 1) ≤ 580 := by decide
  obtain ⟨t, st, ht⟩ := entry (e := e) hs hpc hsp hra
  have hE : ftsVerifyM gd p = (ftsVerifyRoundsM gd p ROUNDS 0 >>= fun t =>
      (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) (p.non 4) t.1 t.2); pure (merkleNodeOf ans)) >>= fun r =>
      climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (gd.pos.uLog - 1) 0 (gd.owner 0) r >>= fun nd =>
      pure (order (gd.owner 0 / 2 ^ (gd.pos.uLog - 1)) nd (sibAt gd.pos p (gd.pos.uLog - 1) nd))) := by
    simp only [ftsVerifyM, bind_assoc, pure_bind]
  rw [hE]
  refine Sim.mono (K := 9 + (sumK (14 + 1) + ((10 + (4 + (1 + (20 + (20 + (7 + 0)))))) + (10 + (80 * (n + 1) + (35 + 0)))))) (B := sumB (14 + 1) + (1 + 0 + (n + 1 + 0))) ?_
    (by omega) (by omega) (fun _ _ h => h)
  refine Sim.steps st 9 (by decide) (by decide) (Sim.bind (rounds 14 0 t (by decide) ht) ?_)
  rintro u q hR
  refine Sim.bind (rootN hR) ?_
  rintro u' r ⟨hF, un, upc⟩
  obtain ⟨v, st2, hT, vpc⟩ := mid hF upc un
  refine Sim.steps st2 10 (by decide) (by decide) ?_
  rw [hn] at hT ⊢
  refine Sim.bind (tree (by omega) n 0 (gd.owner 0) r v (by omega) (by omega) hT vpc) ?_
  rintro w nd ⟨hW, wpc, whi⟩
  obtain ⟨x, n', c, h1, h2, st3, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := tail hW wpc (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) whi
  have huEq : n + 1 + 1 = gd.pos.uLog := by omega
  rw [huEq] at h9
  exact Sim.steps st3 35 h1 h2 (Sim.pure ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11⟩)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end -- FtsVerTree

section -- FtsVer
/-! # Lane V1: `bgs_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem bgsVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_bgs_verify) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (gd : GoodDigest) (p : ParsedSig) (hro : RodataAt s) (hsig : SigInMem s p)
    (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hdig : ∀ j, p.hi j < 135) (hnon : p.non 4 < 256) (hsp : StackOK s 144) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    SimRun verifyImage s (ftsVerifyM gd p) 28400 (fun t r c =>
      (t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144) ∧ RegsPreserved (.x2 :: allClob) s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), stk s 144] s t) ∧ NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0 ∧ Cost c 28400 600) := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hsub : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144) := S2795.Machine.VfCommonHelpers.bv_add_neg_imm (k := 144) (by omega)
  have hn : (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)).toNat = (s.getReg .x2).toNat - 144 := bv_ofNat_toNat_of_lt (by omega)
  let e : FtsVerP.Env gd p := ⟨s, BitVec.ofNat 64 ((s.getReg .x2).toNat - 144), s.getMem (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)), hgp, htp, hro, hsig, hgd, hsl, hdig, hnon, by rw [hn]; omega, by rw [hn]; omega,
    by rw [hn]; omega⟩
  refine SimRun.conseq (FtsVerP.whole (e := e) rfl hpc hsub rfl) (by decide) ?_
  rintro t r c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hc⟩ _
  refine ⟨⟨h1, h2, h3, h4.mono fun a ha rng hr => ?_⟩, h5, h6, h7, h8, h9, hc⟩
  have hs := ha (stk s 144) (by simp)
  simp only [FtsVerP.Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ha _ (by simp)
  · exact ha _ (by simp)
  · simp only [stk] at hs
    simp only [e, hn]; omega

end ShrincsGolfCandidate.S2769.Machine
end -- FtsVer

