import ShrincsGolfCandidate.Bgs4.Machine.SignFinal

/-!
# `S = 2,880 B` signer (gate carry): `pack_sig` halts on ANY wire nodes (`SignPackGen.lean`, SIGN-CAP)

`SigPack.packSig_spec` needs `Encodable p` because its Horner invariants track the exact `SMALL` value. The
lockstep simulation is pathwise, so the final phase must also be shown to halt (in the same number of steps) when
the `NARR` nodes are arbitrary 129-bit values. This file re-runs the `pack_sig` phases with control-flow-only
invariants: the limb vector stays `LimbsOK` because every `SMALL` digit is `< 2^32` (node hi parts are `< 2^8`,
counters `< htMaxCtr ≤ 2^23`), and the raw-stream walk / final copy are value-independent. `finalHalts` then gives
the halting `ecall` after exactly `FINAL_STEPS` steps; with `Steps.det`, `final_spec` supplies the buffer whenever
`Encodable` holds. Gate carry: the buffer is `encodeSig (gcStripSig p)` for the signer's full view `p` in `NARR`
(`EncodableFull p`); `SignFinalG.lean` assembles `SignFinal.finalGenG` (the pack + halt phase `SignProof.FinalGenG`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignPackGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Machine.SigPack
open ShrincsGolfCandidate.Bgs4.Machine.SignFinal
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

/-! ### 0. Determinism of `Steps` -/

theorem Steps.det {image : Image} {s t t' : MachineState} {k c c' : Nat}
    (h : Steps image s k c t) (h' : Steps image s k c' t') : t = t' := by
  induction h generalizing c' t' with
  | refl s => cases h'; rfl
  | step hf hs tail ih =>
    cases h' with
    | step hf' hs' tail' =>
      rw [hf] at hf'; cases hf'
      rw [hs] at hs'; cases hs'
      exact ih tail'

/-! ### 1. Digit bounds without `Encodable` -/

/-- Counters in range (the only value fact the control flow needs). -/
def CtrsOK (p : ParsedSig) : Prop := ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val

theorem node_div_lt (x : Node) (k : Nat) (hk : 97 ≤ k) : x.toNat / 2 ^ k < 2 ^ 32 := by
  apply Nat.div_lt_of_lt_mul
  calc x.toNat < 2 ^ 129 := x.isLt
    _ ≤ 2 ^ k * 2 ^ 32 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem smallDigits_lt32 (p : ParsedSig) (hc : CtrsOK p) {d : Nat} (hd : d < 183) :
    (smallDigits p).getD d 0 < 2 ^ 32 := by
  rw [smallDigits_getD p hd]
  unfold smallDigitAt
  split_ifs with h0 h1 h2 h3
  · have := hc ⟨d, h0⟩; have := htMaxCtr_le d; dsimp only at *; omega
  · exact node_div_lt _ 121 (by norm_num)
  · exact node_div_lt _ 122 (by norm_num)
  · exact node_div_lt _ _ (by unfold merkleRawBits MERKLE_GC_LO MERKLE_WIRE_LO; split_ifs <;> norm_num)
  all_goals norm_num

theorem horner_step_w (p : ParsedSig) (hc : CtrsOK p) {d : Nat} (hd : d < 183) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) :
    (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 := by
  have hrD : smallRadices.getD d 0 ≤ 2 ^ 32 := le_trans (smallRadices_getD_le hd) (by norm_num)
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hrD hok (smallDigits_lt32 p hc hd)
  exact ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok'⟩

/-! ### 2. Phase 1 (Horner over the node hi digits), control only -/

def HorInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_hor_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s0 p) (i : Nat) (hi : i ≤ 179) (u : MachineState) (hpc : u.pc = pcP 10)
    (hinv : HorInvW s0 i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 30) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc psS10 psI10 (CodeAt.sub codeAt_ps 10 2 (by decide)) u hpc trivial
  set u0 := psS10.res.st.toState u (psS10.res.pc.eval u + (pcP 10 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP10 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM10 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0pc : u0.pc = (if i = 13 then pcP 28 else pcP 12) := by
    simp only [hu0, SymState.toState_pc, psS10.res, E.eval, CmpOp.eval, h9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  have htail : ∀ w : MachineState, w.pc = pcP 28 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 30) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
    have hst := symRun_reloc psS28 psI28 (CodeAt.sub codeAt_ps 28 2 (by decide)) w hwpc trivial
    set v := psS28.res.st.toState w (psS28.res.pc.eval w + (pcP 28 - 0x1000#64)) with hv
    have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP28 w _
    have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM28 w _
    refine ⟨v, hst, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    · simp only [hv, SymState.toState_pc, psS28.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
      by_cases h1 : 1 ≤ i
      · rw [if_pos h1, show i = (i - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
          show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
        simp only [show ¬ (i - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
      · rw [if_neg h1, show i = 0 by omega]; decide
    · simp only [hv, SymState.toState_getReg, psS28.res, RegFile.get, E.eval, BinOp.eval, hw9]
  by_cases hR : i = 13
  · rw [if_pos hR] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by rw [hR]; try rfl) (by rw [hR]; try rfl), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
  · rw [if_neg hR] at hu0pc
    have hi' : i < 180 := by omega
    have hst1 := symRun_reloc psS12 psI12 (CodeAt.sub codeAt_ps 12 1 (by decide)) u0 hu0pc trivial
    set u1 := psS12.res.st.toState u0 (psS12.res.pc.eval u0 + (pcP 12 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP12 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM12 u0 _
    have hu1pc : u1.pc = pcP 13 := by simp only [hu1, SymState.toState_pc, psS12.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 13 0xf38ff0ef#32 0x1ff738#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS12.res, RegFile.get, E.eval, hu0x9]) (narrNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
    have hst3 := symRun_reloc psS14 psI14 (CodeAt.sub codeAt_ps 14 13 (by decide)) u2 hpc2 trivial
    set u3 := psS14.res.st.toState u2 (psS14.res.pc.eval u2 + (pcP 14 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP14 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM14 u2 _
    have hu3pc : u3.pc = pcP 27 := by simp only [hu3, SymState.toState_pc, psS14.res, E.eval]; decide
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    have hnb := wireNb_cases i
    have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
    have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits (gcStripSig p)).getD (4 + hcount i) 0) := by
      simp only [hu3, SymState.toState_getReg, psS14.res, RegFile.get, E.eval, hu2x9]
      rw [kindNb_eval i (by omega), h15, h16]
      simp only [BinOp.eval, hsh1, hsub, hsh2]
      rw [hiDigit_regs _ _ hnb, smallDigit_node_gc p hi' hR]
    have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (4 + hcount i) 0) := by
      rw [smallRadix_node hi' hR]
      simp only [hu3, SymState.toState_getReg, psS14.res, RegFile.get, E.eval, hu2x9]
      rw [sltu13_eval i (by omega)]
      by_cases h13 : i < 14
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, ↓reduceIte]; decide
    have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
    have hhc := hcount_lt hi' hR
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 27 0xf15ff0ef#32 0x1fff14#21 rfl rfl
      (by decide) (by norm_num) u3 hu3pc hfr3 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
      (smallDigits_lt32 (gcStripSig p) hc (by omega)) ls hlen hok
      (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]
                      exact hla j hj) hrad hdig
    have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hu2x9]
    obtain ⟨v, hs5, hpc5, hx9, hm5, hfr5⟩ := htail u4 hpc4 hu4x9 hfr4
    obtain ⟨hlen', hok'⟩ := horner_step_w (gcStripSig p) hc (d := 4 + hcount i) (by omega) hlen hok
    refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5))
      (by rw [show hcost i = 327 by simp [hcost, hR]]; try rfl)
      (by rw [show hcostc i = 441 by simp [hcostc, hR]]; try rfl), hpc5, hx9,
      ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5⟩, ?_, hfr5⟩
    intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

theorem ps_hor_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s0 p) :
    ∀ i, i ≤ 179 → ∀ u : MachineState, u.pc = pcP 10 → HorInvW s0 i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 30 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
        WbufZero v ∧ PsFrame s0 v := by
  intro i
  induction i with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_hor_iter_w s0 hsp p hc hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, hs, hpc1, hls, hwz, hfr⟩
  | succ i ih =>
    intro hi u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_hor_iter_w s0 hsp p hc hnarr (i + 1) hi u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, hs.trans hs2, hpc2, hres⟩

theorem ps_q1_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s0 p) (u : MachineState) (hpc : u.pc = pcP 9)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 58538 78944 v ∧ v.pc = pcP 30 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS9 psI9 (CodeAt.sub codeAt_ps 9 1 (by decide)) u hpc trivial
  set u0 := psS9.res.st.toState u (psS9.res.pc.eval u + (pcP 9 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP9 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM9 u _
  have hu0pc : u0.pc = pcP 10 := by simp only [hu0, SymState.toState_pc, psS9.res, E.eval]; decide
  have hinv : HorInvW s0 179 u0 := by
    refine ⟨?_, ⟨List.replicate 37 0, by simp [N_LIMBS], fun l hl => ?_,
      LimbsAt.of_getMem' (limbsAt_zero hz) hm0⟩, fun k hk => ?_,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS9.res, RegFile.get, E.eval] <;> try rfl
    · rw [List.eq_of_mem_replicate hl]; norm_num
    · rw [hm0, show wbufW k = BitVec.ofNat 64 (0x4800 + 8 * (256 + k)) by unfold wbufW; congr 1; omega]
      exact hz (256 + k) (by omega)
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_hor_loop_w s0 hsp p hc hnarr 179 le_rfl u0 hu0pc hinv
  rw [hsum_180.1, hsum_180.2] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### 3. Phase 2 (Horner over the counters), control only -/

def CtrInvW (s0 : MachineState) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_ctr_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 31) (hinv : CtrInvW s0 l u) :
    ∃ v, Steps signImage u 313 424 v ∧ v.pc = (if 1 ≤ l then pcP 31 else pcP 44) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hobl : psS31.res.obligs u := by
    simp only [Result.obligs, psS31.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7, h3]
    rw [ctr_addr]
    exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega)
  have hst0 := symRun_reloc psS31 psI31 (CodeAt.sub codeAt_ps 31 10 (by decide)) u hpc hobl
  set u0 := psS31.res.st.toState u (psS31.res.pc.eval u + (pcP 31 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved psP31 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM31 u _
  have hu0pc : u0.pc = pcP 41 := by simp only [hu0, SymState.toState_pc, psS31.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS31.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [smallRadices_getD_lo hl]; rfl
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS31.res, RegFile.get, E.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 41 0xeddff0ef#32 0x1ffedc#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (smallDigits_lt32 p hc (by omega)) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc psS42 psI42 (CodeAt.sub codeAt_ps 42 2 (by decide)) u1 hpc1 trivial
  set v := psS42.res.st.toState u1 (psS42.res.pc.eval u1 + (pcP 42 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP42 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM42 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := l) (by omega) hlen hok
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS42.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, show l = (l - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (l - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show l = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, psS42.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk
    rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem ps_ctr_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcP 31 → CtrInvW s0 l u →
      ∃ v, Steps signImage u (313 * (l + 1)) (424 * (l + 1)) v ∧ v.pc = pcP 44 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧ WbufZero v ∧
        PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_ctr_iter_w s0 hsp p hc hctrs ht 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, by simpa using hs, hpc1, hls, hwz, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_ctr_iter_w s0 hsp p hc hctrs ht (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hres⟩

theorem ps_q2_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (u : MachineState) (hpc : u.pc = pcP 30)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1253 1697 v ∧ v.pc = pcP 44 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧ WbufZero v ∧
      PsFrame s0 v := by
  have hst0 := symRun_reloc psS30 psI30 (CodeAt.sub codeAt_ps 30 1 (by decide)) u hpc trivial
  set u0 := psS30.res.st.toState u (psS30.res.pc.eval u + (pcP 30 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP30 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM30 u _
  have hu0pc : u0.pc = pcP 31 := by simp only [hu0, SymState.toState_pc, psS30.res, E.eval]; decide
  obtain ⟨ls, hl1, hl2, hl3⟩ := hls
  have hinv0 : CtrInvW s0 3 u0 := by
    refine ⟨?_, ⟨ls, hl1, hl2, LimbsAt.of_getMem' hl3 hm0⟩, fun k hk => by rw [hm0]; exact hwz k hk,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    simp only [hu0, SymState.toState_getReg, psS30.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_ctr_loop_w s0 hsp p hc hctrs ht 3 (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### 4. Phase 3 (limb copy), control only -/

theorem ps_q3_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2))
    (u : MachineState) (hpc : u.pc = pcP 44) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls) (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 229 229 v ∧ v.pc = pcP 57 ∧ v.getReg .x9 = BitVec.ofNat 64 0 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos 0) ∧ v.getReg .x19 = BitVec.ofNat 64 180 ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS44 psI44 (CodeAt.sub codeAt_ps 44 4 (by decide)) u hpc trivial
  set u0 := psS44.res.st.toState u (psS44.res.pc.eval u + (pcP 44 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP44 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM44 u _
  have hu0pc : u0.pc = pcP 48 := by simp only [hu0, SymState.toState_pc, psS44.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS44.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS44.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS44.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, _, _, _, _, _, hfr1⟩ :=
    ps_lcp_loop s0 hsp ls hok 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst4 := symRun_reloc psS56 psI56 (CodeAt.sub codeAt_ps 54 3 (by decide)) u1 hpc1 trivial
  set v := psS56.res.st.toState u1 (psS56.res.pc.eval u1 + (pcP 54 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9, .x18, .x19] u1 v := SymState.regsPreserved psP56 u1 _
  have hm4 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM56 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst4) rfl rfl, ?_, ?_, ?_, ?_,
    hfr1.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS56.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS56.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS56.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS56.res, RegFile.get, E.eval] <;> try rfl

/-! ### 5. Phase 4 (the raw-stream walk), control only -/

def PWalkInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePosG i) ∧
  u.getReg .x19 = BitVec.ofNat 64 180 ∧ PsFrame s0 u

theorem ps_walk_pre_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (i : Nat) (hi : i < 180) (u : MachineState) (hpc : u.pc = pcP 57) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u 37 37 v ∧ v.pc = pcP 67 ∧
      v.getReg .x15 = nodeLo1 (narrNodeOf p i) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i - gcSh i) ∧
      v.getReg .x19 = BitVec.ofNat 64 180 ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  rw [wirePosG_lt hi] at h18
  have hp2 := wirePos_le (i := i) (by omega)
  have hge := wirePos_ge (i := i)
  have hs := gcSh_le i
  have hst0 := symRun_reloc psS59 psI59 (CodeAt.sub codeAt_ps 57 1 (by decide)) u hpc trivial
  set u0 := psS59.res.st.toState u (psS59.res.pc.eval u + (pcP 57 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP59 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM59 u _
  have hu0pc : u0.pc = pcP 58 := by simp only [hu0, SymState.toState_pc, psS59.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 58 0xe84ff0ef#32 0x1ff684#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS59.res, RegFile.get, E.eval, h9]) (narrNodeOf p i)
    (hfr0.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hst2 := symRun_reloc psS61 psI61 (CodeAt.sub codeAt_ps 59 7 (by decide)) u1 hpc1 trivial
  set u2 := psS61.res.st.toState u1 (psS61.res.pc.eval u1 + (pcP 59 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x10, .x11, .x12, .x18] u1 u2 := SymState.regsPreserved psP61 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM61 u1 _
  have hu2pc : u2.pc = pcP 66 := by simp only [hu2, SymState.toState_pc, psS61.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x5, .x10, .x11, .x12, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos i - gcSh i) := by
    simp only [hu2, SymState.toState_getReg, psS61.res, RegFile.get, E.eval, hu1x9, hu1x18, gcSh_eval i hi]
    simp only [BinOp.eval]; exact bv_ofNat_sub (by omega) (by omega)
  have hu2x10 : u2.getReg .x10 = BitVec.ofNat 64 (wirePos i) := by
    simp only [hu2, SymState.toState_getReg, psS61.res, RegFile.get, E.eval, hu1x9, hu1x18, gcSh_eval i hi]
    simp only [BinOp.eval, BitVec.sub_add_cancel]
  have hu2x11 : u2.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hu2, SymState.toState_getReg, psS61.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u3, hs3, hpc3, hput, hr3, hfr3⟩ := ps_call_putbits s0 hsp 66 0xea9ff0ef#32 0x1ffea8#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (u2.getReg .x12) (by omega)
    (by norm_num) le_rfl hu2x10 hu2x11 rfl
  refine ⟨u3, Steps.of_eq (((hst0.trans hs1).trans hst2).trans hs3) rfl rfl, hpc3, ?_, ?_, ?_, ?_, hfr3⟩
  · rw [hr3 .x15 (by decide), hr2 .x15 (by decide), h15]
  · rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hu1x9]
  · rw [hr3 .x18 (by decide), hu2x18]
  · rw [hr3 .x19 (by decide), hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]

theorem ps_walk_lo_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (i : Nat) (hi : i < 180)
    (hR : i ≠ 13) (u : MachineState) (hpc : u.pc = pcP 67) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf p i)) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i - gcSh i))
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 31 31 v ∧ v.pc = pcP 80 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePosG (i + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧ PsFrame s0 v := by
  have hnb := wireNb_cases i
  have hs := gcSh_le i
  have hp1 := wirePos_le (i := i) (by omega)
  have hge := wirePos_ge (i := i)
  have hw1 : wirePos i - gcSh i + 64 + wireNb i = wirePosG (i + 1) := by
    by_cases h179 : i = 179
    · subst h179; rfl
    · have e : gcSh i = 0 := by unfold gcSh; rw [if_neg h179]
      rw [e, wirePosG_lt (by omega), wirePos_succ hi]; unfold wireW; rw [if_neg hR]; omega
  have hst0 := symRun_reloc psS65 psI65 (CodeAt.sub codeAt_ps 67 2 (by decide)) u hpc trivial
  set u0 := psS65.res.st.toState u (psS65.res.pc.eval u + (pcP 67 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP65 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM65 u _
  have hu0pc : u0.pc = pcP 71 := by
    simp only [hu0, SymState.toState_pc, psS65.res, E.eval, CmpOp.eval, h9]
    have hne : BitVec.ofNat 64 i ≠ 13#64 := by
      intro he; have := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hR this
    simp only [bne_iff_ne.mpr hne, ↓reduceIte]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  have hu0x18 : u0.getReg .x18 = BitVec.ofNat 64 (wirePos i - gcSh i) := by rw [hr0 .x18 (by decide), h18]
  have hst1 := symRun_reloc psS67 psI67 (CodeAt.sub codeAt_ps 71 6 (by decide)) u0 hu0pc trivial
  set u1 := psS67.res.st.toState u0 (psS67.res.pc.eval u0 + (pcP 71 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] u0 u1 := SymState.regsPreserved psP67 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM67 u0 _
  have hu1pc : u1.pc = pcP 77 := by simp only [hu1, SymState.toState_pc, psS67.res, E.eval]; decide
  have hu1x11 : u1.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu1, SymState.toState_getReg, psS67.res, RegFile.get, E.eval, hu0x9]; exact kindNb_eval i (by omega)
  have hfr1 := (hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step hsp
    (c := [.x5, .x6, .x10, .x11, .x12]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  obtain ⟨u2, hs2, hpc2, hput, hr2, hfr2⟩ := ps_call_putbits s0 hsp 77 0xe7dff0ef#32 0x1ffe7c#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1
    (wirePos i - gcSh i + 64) (wireNb i) (u1.getReg .x12) (by omega) (by omega) (by omega)
    (by simp only [hu1, SymState.toState_getReg, psS67.res, RegFile.get, E.eval, BinOp.eval, hu0x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    hu1x11 rfl
  have hst3 := symRun_reloc psS74 psI74 (CodeAt.sub codeAt_ps 78 2 (by decide)) u2 hpc2 trivial
  set v := psS74.res.st.toState u2 (psS74.res.pc.eval u2 + (pcP 78 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x18] u2 v := SymState.regsPreserved psP74 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM74 u2 _
  refine ⟨v, Steps.of_eq (((hst0.trans hst1).trans hs2).trans hst3) rfl rfl, ?_, ?_,
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).sigCat hr3).mono (by decide),
    hfr2.step hsp (c := [.x18]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS74.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS74.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hu0x18, hr2 .x11 (by decide), hu1x11, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
    congr 1; omega

theorem ps_walk_r_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 67) (h9 : u.getReg .x9 = BitVec.ofNat 64 13) (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf p 13))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 13 - gcSh 13)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 29 29 v ∧ v.pc = pcP 80 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePosG (13 + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧ PsFrame s0 v := by
  have hw12 : wirePos 13 = 2747 := rfl
  have hsh : gcSh 13 = 0 := rfl
  have hw13 : wirePosG (13 + 1) = wirePos 13 + 64 + 33 := rfl
  simp only [hsh, Nat.sub_zero] at h18
  have hst0 := symRun_reloc psS65 psI65 (CodeAt.sub codeAt_ps 67 2 (by decide)) u hpc trivial
  set u0 := psS65.res.st.toState u (psS65.res.pc.eval u + (pcP 67 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP65 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM65 u _
  have hu0pc : u0.pc = pcP 69 := by
    simp only [hu0, SymState.toState_pc, psS65.res, E.eval, CmpOp.eval, h9]; decide
  have hst1 := symRun_reloc psS69 psI69 (CodeAt.sub codeAt_ps 69 2 (by decide)) u0 hu0pc trivial
  set u1 := psS69.res.st.toState u0 (psS69.res.pc.eval u0 + (pcP 69 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x11] u0 u1 := SymState.regsPreserved psP69 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM69 u0 _
  have hu1pc : u1.pc = pcP 75 := by simp only [hu1, SymState.toState_pc, psS69.res, E.eval]; decide
  have hu1x11 : u1.getReg .x11 = BitVec.ofNat 64 33 := by
    simp only [hu1, SymState.toState_getReg, psS69.res, RegFile.get, E.eval] <;> try rfl
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos 13) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc psS75 psI75 (CodeAt.sub codeAt_ps 75 2 (by decide)) u1 hu1pc trivial
  set u2 := psS75.res.st.toState u1 (psS75.res.pc.eval u1 + (pcP 75 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x12] u1 u2 := SymState.regsPreserved psP75 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM75 u1 _
  have hu2pc : u2.pc = pcP 77 := by simp only [hu2, SymState.toState_pc, psS75.res, E.eval]; decide
  have hfr2 := ((hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step hsp
    (c := [.x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step hsp
    (c := [.x10, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hput, hr3, hfr3⟩ := ps_call_putbits s0 hsp 77 0xe7dff0ef#32 0x1ffe7c#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos 13 + 64) 33 (u2.getReg .x12) (by omega)
    (by norm_num) (by norm_num)
    (by simp only [hu2, SymState.toState_getReg, psS75.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by rw [hr2 .x11 (by decide), hu1x11]) rfl
  have hst4 := symRun_reloc psS74 psI74 (CodeAt.sub codeAt_ps 78 2 (by decide)) u3 hpc3 trivial
  set v := psS74.res.st.toState u3 (psS74.res.pc.eval u3 + (pcP 78 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved psP74 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM74 u3 _
  refine ⟨v, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_,
    ((((RegsPreserved.sigCat hr0 hr1).sigCat hr2).sigCat hr3).sigCat hr4).mono (by decide),
    hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS74.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS74.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr3 .x18 (by decide), hr2 .x18 (by decide), hu1x18, hr3 .x11 (by decide), hr2 .x11 (by decide), hu1x11,
      bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw13]

theorem ps_walk_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (i : Nat) (hi : i < 180) (u : MachineState) (hpc : u.pc = pcP 57) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 180 then pcP 57 else pcP 82) ∧
      PWalkInvW s0 (i + 1) v := by
  obtain ⟨u1, hs1, hpc1, h15, h9, h18, h19, hfr1⟩ := ps_walk_pre_w s0 hsp p hnarr i hi u hpc hinv
  have hmid : ∃ u2 k, Steps signImage u1 k k u2 ∧ k + 39 = pwcost i ∧ u2.pc = pcP 80 ∧
      u2.getReg .x9 = BitVec.ofNat 64 i ∧ u2.getReg .x18 = BitVec.ofNat 64 (wirePosG (i + 1)) ∧
      u2.getReg .x19 = BitVec.ofNat 64 180 ∧ PsFrame s0 u2 := by
    by_cases hR : i = 13
    · subst hR
      obtain ⟨u2, hs2, hpc2, h18', hr2, hfr2⟩ := ps_walk_r_w s0 hsp p u1 hpc1 h9 h15 h18 hfr1
      exact ⟨u2, 29, hs2, by simp [pwcost], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hfr2⟩
    · obtain ⟨u2, hs2, hpc2, h18', hr2, hfr2⟩ := ps_walk_lo_w s0 hsp p i hi hR u1 hpc1 h9 h15 h18 hfr1
      exact ⟨u2, 31, hs2, by simp [pwcost, hR], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hfr2⟩
  obtain ⟨u2, k, hs2, hk, hpc2, h9', h18', h19', hfr2⟩ := hmid
  have hst3 := symRun_reloc psS82 psI82 (CodeAt.sub codeAt_ps 80 2 (by decide)) u2 hpc2 trivial
  set v := psS82.res.st.toState u2 (psS82.res.pc.eval u2 + (pcP 80 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9] u2 v := SymState.regsPreserved psP82 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM82 u2 _
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) (by rw [← hk]; show 37 + k + 2 = k + 39; omega)
    (by rw [← hk]; show 37 + k + 2 = k + 39; omega), ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS82.res, E.eval, CmpOp.eval, BinOp.eval, h9', h19']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 180
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, psS82.res, RegFile.get, E.eval, BinOp.eval, h9']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr3 .x18 (by decide), h18']
  · rw [hr3 .x19 (by decide), h19']

theorem ps_walk_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p) :
    ∀ m i, i + m = 180 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 57 → PWalkInvW s0 i u →
      ∃ v, Steps signImage u (pwsum i m) (pwsum i m) v ∧ v.pc = pcP 82 ∧ PWalkInvW s0 180 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_walk_iter_w s0 hsp p hnarr i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 180 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [pwsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

/-! ### 6. Phase 5 (`WBUF → SIG` + epilogue), control only -/

theorem ps_q5_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState)
    (hpc : u.pc = pcP 82) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17287 17287 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hst0 := symRun_reloc psS84 psI84 (CodeAt.sub codeAt_ps 82 4 (by decide)) u hpc trivial
  set u0 := psS84.res.st.toState u (psS84.res.pc.eval u + (pcP 82 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP84 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM84 u _
  have hu0pc : u0.pc = pcP 86 := by simp only [hu0, SymState.toState_pc, psS84.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS84.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS84.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS84.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, hb1, _, hfr1⟩⟩ := ps_cp_loop s0 u hsp 2880 0 rfl (by norm_num) u0 hu0pc hinv0
  have hobl : psS94.res.obligs u1 := by
    simp only [Result.obligs, psS94.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr1.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS94 psI94 (CodeAt.sub codeAt_ps 92 2 (by decide)) u1 hpc1 hobl
  set w := psS94.res.st.toState u1 (psS94.res.pc.eval u1 + (pcP 92 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 94 := by simp only [hw, SymState.toState_pc, psS94.res, E.eval]; decide
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS94.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hret := Steps.of_ret codeAt_ps 94 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

/-! ### 7. `pack_sig` and the final phase halt on any wire nodes -/

theorem packSig_halts (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 := by
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1_w s hsp p hc hnarr t0 hpc0 hz0 hfr0
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla⟩, hwz, hfr2⟩ := ps_q2_w s hsp p hc hctrs ht t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hfr3⟩ := ps_q3_w s hsp t2 hpc2 ls hlen hok hla hwz hfr2
  obtain ⟨t4, hs4, hpc4, ⟨_, _, _, hfr4⟩⟩ := ps_walk_loop_w s hsp p hnarr 180 0 rfl (by norm_num) t3 hpc3
    ⟨h9, h18, h19, hfr3⟩
  rw [pwsum_walk] at hs4
  obtain ⟨t, hs5, hpc5⟩ := ps_q5_w s hsp t4 hpc4 hfr4
  exact ⟨t, Steps.of_eq ((((hs0.trans hs1).trans hs2).trans hs3).trans hs4 |>.trans hs5) rfl rfl, hpc5⟩

/-- The packing call and halt setup reach the halting `ecall` from `0x14a0` for any wire nodes in
    `NARR` (counters in range), after exactly `FINAL_STEPS` steps / `FINAL_CYCLES` cycles. -/
theorem final_halts (s : MachineState) (hpc : s.pc = 0x14a0#64) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 := by
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x14a4#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f289 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x14a4#64).setPC AutoLayout.SG_PC_pack_sig with hs1
  have hm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp1 : SpOK (s1.getReg .x2) := by
    have e : s1.getReg .x2 = s.getReg .x2 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)
    rw [e, hsp]; exact spOK_SEL_BASE
  have hnarr1 : NarrSigAt s1 p := fun i hi => by
    obtain ⟨e0, e8, e16⟩ := hnarr i hi
    exact ⟨(hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
  have hctrs1 : ∀ l : Fin D_LAYERS, s1.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l) := fun l =>
    (hm1 _).trans (hctrs l)
  have ht1 : HtParamsTableAt s1 := htParams_of_getMem ht (fun a _ _ => hm1 a)
  obtain ⟨t1, hst1, hpc1⟩ := packSig_halts s1 rfl p hc hnarr1 hctrs1 ht1 hsp1
  have hpc1' : t1.pc = 0x14a4#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  obtain ⟨t, hst2, hf, h5, h10, -⟩ := finalHalt_steps t1 hpc1'
  exact ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, hf, h5, h10⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
