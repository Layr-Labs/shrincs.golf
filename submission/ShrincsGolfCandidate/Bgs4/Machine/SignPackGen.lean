import ShrincsGolfCandidate.Bgs4.Machine.SignFinal

/-!
# `S = 2,874 B` signer: `pack_sig` halts on ANY wire nodes (`SignPackGen.lean`, SIGN-CAP)

`SigPack.packSig_spec` needs the signer's full view because its Horner invariants track the exact `SMALL` value.
The lockstep simulation is pathwise, so the final phase must also be shown to halt (in the same number of steps)
when the `NARR` nodes are arbitrary 129-bit values. This file re-runs the stage-2 `pack_sig` phases (code, blocks
and shared loops from `SigPackCode`) with control-flow-only invariants: the limb vector stays `LimbsOK` because
every Horner digit is `< 2^32` (node hi parts `NARR[i] >> 121/122` are `< 2^8`, the carried `sq` digits
`(NARR[i] >> 107) / T_l` are `< 2^22`, counters `< htMaxCtr ≤ 2^23`) and every radix is `≤ 2^32`
(`150`/`69`, `htCarrySqRadix l ≤ 21`, `HT_PARAMS[l] + 64 = htMaxCtr l`); the raw-stream walk, the gate-carry stub
`gcpk` and the final copy are value-independent. Exactly `PS_STEPS` steps / `PS_CYCLES` cycles:
0. prologue + zeroing (`ps_q0`): `2,501`;
1. Horner over wire nodes `179..0` (`R` = node `13` and the carried nodes `171..174` only decrement):
   `1 + hsum 179 = 57,783` steps / `1 + hsumc 179 = 77,733` cycles;
2. `j pk2`, the four carried `sq` digits (`328` / `445` each), the four counters (`311` / `422` each), `j back`:
   `2,560` / `3,472`;
3. limb copy: `225`;
4. raw-stream walk over nodes `0..178` (`pwsum 0 179 = 12,356`), then `j gcpk` + `gcpk` (`60`);
5. `WBUF → SIG` (`2,874` bytes) + epilogue: `17,250`.

`final_halts` then gives the halting `ecall` after exactly `FINAL_STEPS` steps; with `Steps.det`, `final_spec`
supplies the buffer whenever the signer's view is encodable.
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

/-! ### 1. Digit bounds without the signer's view -/

/-- Counters in range (the only value fact the control flow needs). -/
def CtrsOK (p : ParsedSig) : Prop := ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val

theorem node_div_lt (x : Node) (k : Nat) (hk : 97 ≤ k) : x.toNat / 2 ^ k < 2 ^ 32 := by
  apply Nat.div_lt_of_lt_mul
  calc x.toNat < 2 ^ 129 := x.isLt
    _ ≤ 2 ^ k * 2 ^ 32 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- One `muladd_limbs` step with any radix `D ≤ 2^32` and digit `c < 2^32` keeps the limb vector well-formed. -/
theorem muladd_ok {D c : Nat} (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32) {ls : List Nat} (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) :
    (FracCodec.mulAddLimbs32 D ls c).1.length = N_LIMBS ∧ FracCodec.LimbsOK (FracCodec.mulAddLimbs32 D ls c).1 := by
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hD hok hc
  exact ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok'⟩

/-! ### 2. Phase 1 (Horner over the node hi digits), control only

The digit fed to `muladd_limbs` is the machine's `NARR[i] >> (64 + wireNb i)` of whatever node is in `NARR` (for the
gate-carry node `179` that is the FULL node); `R` (node `13`) and the HT-carried nodes `171..174` are skipped. -/

/-- Loop invariant shared by the three Horner loops (`s1` = the loop index). -/
def HorInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

/-- The common tail `addi s1, s1, -1; bgez s1, ps_hor` (words `31..32`). -/
theorem ps_hor_tail_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i ≤ 179)
    (w : MachineState) (hwpc : w.pc = pcP 31) (hw9 : w.getReg .x9 = BitVec.ofNat 64 i) (hwfr : PsFrame s0 w) :
    ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 33) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
      PsFrame s0 v := by
  have hst := symRun_reloc psS31 psI31 (CodeAt.sub codeAt_ps 31 2 (by decide)) w hwpc trivial
  set v := psS31.res.st.toState w (psS31.res.pc.eval w + (pcP 31 - 0x1000#64)) with hv
  have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP31 w _
  have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM31 w _
  refine ⟨v, hst, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
  · simp only [hv, SymState.toState_pc, psS31.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
    by_cases h1 : 1 ≤ i
    · rw [if_pos h1, show i = (i - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (i - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show i = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, psS31.res, RegFile.get, E.eval, BinOp.eval, hw9]

theorem ps_hor_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig)
    (hnarr : NarrSigAt s0 p) (i : Nat) (hi : i ≤ 179) (u : MachineState) (hpc : u.pc = pcP 10)
    (hinv : HorInvW s0 i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 33) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc psS10 psI10 (CodeAt.sub codeAt_ps 10 2 (by decide)) u hpc trivial
  set u0 := psS10.res.st.toState u (psS10.res.pc.eval u + (pcP 10 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP10 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM10 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0pc : u0.pc = (if i = 13 then pcP 31 else pcP 12) := by
    simp only [hu0, SymState.toState_pc, psS10.res, E.eval, CmpOp.eval, h9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  by_cases hR : i = 13
  · -- `R`: no hi digit
    rw [if_pos hR] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := ps_hor_tail_w s0 hsp i hi u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by rw [show hcost i = 4 by subst hR; decide]; try rfl)
      (by rw [show hcostc i = 4 by subst hR; decide]; try rfl), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
  · rw [if_neg hR] at hu0pc
    have hst1 := symRun_reloc psS12 psI12 (CodeAt.sub codeAt_ps 12 3 (by decide)) u0 hu0pc trivial
    set u1 := psS12.res.st.toState u0 (psS12.res.pc.eval u0 + (pcP 12 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x5] u0 u1 := SymState.regsPreserved psP12 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM12 u0 _
    have hfr1 := hfr0.step hsp (c := [.x5]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hu0x9]
    by_cases hcar : 171 ≤ i ∧ i < 175
    · -- an HT-carried node: its `sq` digit is fed by `pk2`
      have hu1pc : u1.pc = pcP 31 := by
        simp only [hu1, SymState.toState_pc, psS12.res, E.eval, CmpOp.eval, BinOp.eval, hu0x9]
        rw [carried_ult_t hcar]; decide
      obtain ⟨v, hs2, hpc2, hx9, hm2, hfr2⟩ := ps_hor_tail_w s0 hsp i hi u1 hu1pc hu1x9 hfr1
      refine ⟨v, Steps.of_eq ((hst0.trans hst1).trans hs2)
        (by rw [show hcost i = 7 by unfold hcost; rw [if_neg hR, if_pos hcar]]; try rfl)
        (by rw [show hcostc i = 7 by unfold hcostc; rw [if_neg hR, if_pos hcar]]; try rfl), hpc2, hx9,
        ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1) hm2⟩,
        fun k hk => by rw [hm2, hm1, hm0]; exact hwz k hk, hfr2⟩
    · have hu1pc : u1.pc = pcP 15 := by
        simp only [hu1, SymState.toState_pc, psS12.res, E.eval, CmpOp.eval, BinOp.eval, hu0x9]
        rw [carried_ult_f (by omega) hcar]; decide
      have hst2 := symRun_reloc psS15 psI15 (CodeAt.sub codeAt_ps 15 1 (by decide)) u1 hu1pc trivial
      set u2 := psS15.res.st.toState u1 (psS15.res.pc.eval u1 + (pcP 15 - 0x1000#64)) with hu2
      have hr2 : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved psP15 u1 _
      have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM15 u1 _
      have hu2pc : u2.pc = pcP 16 := by simp only [hu2, SymState.toState_pc, psS15.res, E.eval]; decide
      have hfr2 := hfr1.step hsp (c := [.x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
      have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hu1x9]
      obtain ⟨u3, hs3, hpc3, h14, h15, h16, hr3, hm3, hfr3⟩ := ps_call_rsn s0 hsp 16 0xf34ff0ef#32 0x1ff734#21
        rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 i (by unfold N_NARR; omega)
        (by simp only [hu2, SymState.toState_getReg, psS15.res, RegFile.get, E.eval, hu1x9]) (narrNodeOf p i)
        (hfr2.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
      have hst4 := symRun_reloc psS17 psI17 (CodeAt.sub codeAt_ps 17 13 (by decide)) u3 hpc3 trivial
      set u4 := psS17.res.st.toState u3 (psS17.res.pc.eval u3 + (pcP 17 - 0x1000#64)) with hu4
      have hr4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u3 u4 := SymState.regsPreserved psP17 u3 _
      have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil psM17 u3 _
      have hu4pc : u4.pc = pcP 30 := by simp only [hu4, SymState.toState_pc, psS17.res, E.eval]; decide
      have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by rw [hr3 .x9 (by decide), hu2x9]
      have hnb : wireNb i = 57 ∨ wireNb i = 58 := by
        unfold wireNb; split_ifs <;> first | omega | simp
      have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
      have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      have hdig : u4.getReg .x11 = BitVec.ofNat 64 ((narrNodeOf p i).toNat / 2 ^ (64 + wireNb i)) := by
        simp only [hu4, SymState.toState_getReg, psS17.res, RegFile.get, E.eval, hu3x9]
        rw [kindNb_eval i (by omega) hcar, h15, h16]
        simp only [BinOp.eval, hsh1, hsub, hsh2]
        rw [hiDigit_regs _ _ hnb]
      have hrad : u4.getReg .x10 = BitVec.ofNat 64 (if i < 13 then 150 else 69) := by
        simp only [hu4, SymState.toState_getReg, psS17.res, RegFile.get, E.eval, hu3x9]
        rw [sltu13_eval i (by omega)]
        by_cases h13 : i < 13
        · simp only [h13, ↓reduceIte]; decide
        · simp only [h13, ↓reduceIte]; decide
      have hfr4 := hfr3.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr4
        (fun a _ => hm4 a)
      have hD : (if i < 13 then 150 else 69) ≤ 2 ^ 32 := by split <;> norm_num
      have hcd := node_div_lt (narrNodeOf p i) (64 + wireNb i) (by omega)
      obtain ⟨u5, hs5, hpc5, hla5, hr5, hm5, hfr5⟩ := ps_call_muladd s0 hsp 30 0xf09ff0ef#32 0x1fff08#21 rfl rfl
        (by decide) (by norm_num) u4 hu4pc hfr4 _ _ hD hcd ls hlen hok
        (fun j hj => by
          rw [getWord32_congr hm4, getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1,
            getWord32_congr hm0]
          exact hla j hj) hrad hdig
      have hu5x9 : u5.getReg .x9 = BitVec.ofNat 64 i := by rw [hr5 .x9 (by decide), hr4 .x9 (by decide), hu3x9]
      obtain ⟨v, hs6, hpc6, hx9, hm6, hfr6⟩ := ps_hor_tail_w s0 hsp i hi u5 hpc5 hu5x9 hfr5
      obtain ⟨hlen', hok'⟩ := muladd_ok hD hcd hlen hok
      refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6)
        (by rw [show hcost i = 330 by unfold hcost; rw [if_neg hR, if_neg hcar]]; try rfl)
        (by rw [show hcostc i = 444 by unfold hcostc; rw [if_neg hR, if_neg hcar]]; try rfl), hpc6, hx9,
        ⟨_, hlen', hok', LimbsAt.of_getMem' hla5 hm6⟩, ?_, hfr6⟩
      intro k hk
      rw [hm6, hm5 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm4, hm3, hm2, hm1, hm0]; exact hwz k hk

theorem ps_hor_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p) :
    ∀ i, i ≤ 179 → ∀ u : MachineState, u.pc = pcP 10 → HorInvW s0 i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 33 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
        WbufZero v ∧ PsFrame s0 v := by
  intro i
  induction i with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_hor_iter_w s0 hsp p hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, hs, hpc1, hls, hwz, hfr⟩
  | succ i ih =>
    intro hi u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_hor_iter_w s0 hsp p hnarr (i + 1) hi u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, hs.trans hs2, hpc2, hres⟩

theorem ps_q1_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig)
    (hnarr : NarrSigAt s0 p) (u : MachineState) (hpc : u.pc = pcP 9)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 57783 77733 v ∧ v.pc = pcP 33 ∧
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
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_hor_loop_w s0 hsp p hnarr 179 le_rfl u0 hu0pc hinv
  rw [hsum_180.1, hsum_180.2] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### 3. Phase 2 (`pk2`: the carried `sq` digits, then the counters), control only -/

/-- One `sq` iteration (`pk2` words `1..21`, layer `l`): `a0 = sqNode l`, `read_sig_node`,
    `a1 = (node >> 107) / T_l`, `a0 = htCarrySqRadix l`, `muladd_limbs`, `addi s1, -1; bgez`. -/
theorem ps_sq_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcK 1) (hinv : HorInvW s0 l u) :
    ∃ v, Steps signImage u 328 445 v ∧ v.pc = (if 1 ≤ l then pcK 1 else pcK 22) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc pkS1 pkI1 (CodeAt.sub codeAt_pk 1 4 (by decide)) u hpc trivial
  set u0 := pkS1.res.st.toState u (pkS1.res.pc.eval u + (pcK 1 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x10] u u0 := SymState.regsPreserved pkP1 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil pkM1 u _
  have hu0pc : u0.pc = pcK 5 := by simp only [hu0, SymState.toState_pc, pkS1.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x5, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 l := by rw [hr0 .x9 (by decide), h9]
  have hsq := sqNode_range hl
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := pk_call_rsn s0 hsp 5 0x96dfe0ef#32 0x1fe96c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (sqNode l) (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, pkS1.res, RegFile.get, E.eval, h9]; exact sq_node_eval hl)
    (narrNodeOf p (sqNode l)) (hfr0.narr hsp (by unfold N_NARR; omega) (hnarr _ (by unfold N_NARR; omega)))
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hu0x9]
  have hst2 := symRun_reloc pkS6 pkI6 (CodeAt.sub codeAt_pk 6 13 (by decide)) u1 hpc1 trivial
  set u2 := pkS6.res.st.toState u1 (pkS6.res.pc.eval u1 + (pcK 6 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11] u1 u2 := SymState.regsPreserved pkP6 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil pkM6 u1 _
  have hu2pc : u2.pc = pcK 19 := by simp only [hu2, SymState.toState_pc, pkS6.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x5, .x6, .x7, .x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hrad : u2.getReg .x10 = BitVec.ofNat 64 (htCarrySqRadix l) := by
    simp only [hu2, SymState.toState_getReg, pkS6.res, RegFile.get, E.eval, hu1x9]; exact sq_rad_eval hl
  have hdig : u2.getReg .x11 = BitVec.ofNat 64 (htCarrySq l (narrNodeOf p (sqNode l))) := by
    simp only [hu2, SymState.toState_getReg, pkS6.res, RegFile.get, E.eval, hu1x9, h15, h16]
    exact sq_div_eval _ hl
  have hD : htCarrySqRadix l ≤ 2 ^ 32 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hcd : htCarrySq l (narrNodeOf p (sqNode l)) < 2 ^ 32 := by
    show (narrNodeOf p (sqNode l)).toNat / 2 ^ 107 / htCarryT l < 2 ^ 32
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (node_div_lt _ 107 (by norm_num))
  obtain ⟨u3, hs3, hpc3, hla3, hr3, hm3, hfr3⟩ := pk_call_muladd s0 hsp 19 0x940ff0ef#32 0x1ff140#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 _ _ hD hcd ls hlen hok
    (fun j hj => by rw [getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj) hrad hdig
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 l := by rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hu1x9]
  have hst4 := symRun_reloc pkS20 pkI20 (CodeAt.sub codeAt_pk 20 2 (by decide)) u3 hpc3 trivial
  set v := pkS20.res.st.toState u3 (pkS20.res.pc.eval u3 + (pcK 20 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9] u3 v := SymState.regsPreserved pkP20 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil pkM20 u3 _
  obtain ⟨hlen', hok'⟩ := muladd_ok hD hcd hlen hok
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla3 hm4⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, pkS20.res, E.eval, CmpOp.eval, BinOp.eval, hu3x9]
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, show l = (l - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (l - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show l = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, pkS20.res, RegFile.get, E.eval, BinOp.eval, hu3x9]
  · intro k hk
    rw [hm4, hm3 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm2, hm1, hm0]; exact hwz k hk
  · exact hfr3.step hsp (c := [.x9]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem ps_sq_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcK 1 → HorInvW s0 l u →
      ∃ v, Steps signImage u (328 * (l + 1)) (445 * (l + 1)) v ∧ v.pc = pcK 22 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧ WbufZero v ∧
        PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_sq_iter_w s0 hsp p hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, by simpa using hs, hpc1, hls, hwz, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_sq_iter_w s0 hsp p hnarr (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hres⟩

/-- One counter iteration (`pk2` words `23..33`, layer `l`): `a0 = HT_PARAMS[l] + 64 = htMaxCtr l`,
    `a1 = CTRS[1 + l]`, `muladd_limbs`, `addi s1, -1; bgez`. -/
theorem ps_ctr_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcK 23) (hinv : HorInvW s0 l u) :
    ∃ v, Steps signImage u 311 422 v ∧ v.pc = (if 1 ≤ l then pcK 23 else pcK 34) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hctrA : (ctrW l).toNat = 0x1358 + 8 * l := ctrW_toNat hl
  have hhpA : (BitVec.ofNat 64 (0x2c40 + 128 * l) : Word).toNat = 0x2c40 + 128 * l :=
    bv_ofNat_toNat_of_lt (by omega)
  have hobl : pkS23.res.obligs u := by
    simp only [Result.obligs, pkS23.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h3, h7]
    refine ⟨?_, ?_⟩ <;> first
      | (rw [ctr_addr]
         exact accessValid_of_nat _ 8 (by rw [hctrA]; unfold MEMORY_BYTES; omega) (by rw [hctrA]; omega))
      | (rw [hp_addr_nat]
         exact accessValid_of_nat _ 8 (by rw [hhpA]; unfold MEMORY_BYTES; omega) (by rw [hhpA]; omega))
  have hst0 := symRun_reloc pkS23 pkI23 (CodeAt.sub codeAt_pk 23 8 (by decide)) u hpc hobl
  set u0 := pkS23.res.st.toState u (pkS23.res.pc.eval u + (pcK 23 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved pkP23 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil pkM23 u _
  have hu0pc : u0.pc = pcK 31 := by simp only [hu0, SymState.toState_pc, pkS23.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) := by
    simp only [hu0, SymState.toState_getReg, pkS23.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr', HtParamsTableAt.radix (hfr.htParams hsp ht) hl]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 (p.ctrsHt ⟨l, by unfold D_LAYERS; omega⟩) := by
    simp only [hu0, SymState.toState_getReg, pkS23.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [hctrA]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hD : htMaxCtr l ≤ 2 ^ 32 := le_trans (htMaxCtr_le l) (by norm_num)
  have hcd : p.ctrsHt ⟨l, by unfold D_LAYERS; omega⟩ < 2 ^ 32 :=
    lt_of_lt_of_le (hc ⟨l, by unfold D_LAYERS; omega⟩) hD
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := pk_call_muladd s0 hsp 31 0x910ff0ef#32 0x1ff110#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ hD hcd ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc pkS32 pkI32 (CodeAt.sub codeAt_pk 32 2 (by decide)) u1 hpc1 trivial
  set v := pkS32.res.st.toState u1 (pkS32.res.pc.eval u1 + (pcK 32 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved pkP32 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil pkM32 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok'⟩ := muladd_ok hD hcd hlen hok
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, pkS32.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, show l = (l - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (l - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show l = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, pkS32.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk
    rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem ps_ctr_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcK 23 → HorInvW s0 l u →
      ∃ v, Steps signImage u (311 * (l + 1)) (422 * (l + 1)) v ∧ v.pc = pcK 34 ∧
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

/-- Phase 2: `j pk2` (word `33`), `li s1, 3`, the `sq` loop, `li s1, 3`, the counter loop, `j pack_sig + 160`. -/
theorem ps_q2_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s0 p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (u : MachineState) (hpc : u.pc = pcP 33)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 2560 3472 v ∧ v.pc = pcP 40 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧ WbufZero v ∧
      PsFrame s0 v := by
  have hst0 := symRun_reloc psS33 psI33 (CodeAt.sub codeAt_ps 33 1 (by decide)) u hpc trivial
  set u0 := psS33.res.st.toState u (psS33.res.pc.eval u + (pcP 33 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved psP33 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM33 u _
  have hu0pc : u0.pc = pcK 0 := by simp only [hu0, SymState.toState_pc, psS33.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hst1 := symRun_reloc pkS0 pkI0 (CodeAt.sub codeAt_pk 0 1 (by decide)) u0 hu0pc trivial
  set u1 := pkS0.res.st.toState u0 (pkS0.res.pc.eval u0 + (pcK 0 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x9] u0 u1 := SymState.regsPreserved pkP0 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil pkM0 u0 _
  have hu1pc : u1.pc = pcK 1 := by simp only [hu1, SymState.toState_pc, pkS0.res, E.eval]; decide
  obtain ⟨ls, hl1, hl2, hl3⟩ := hls
  have hinv1 : HorInvW s0 3 u1 := by
    refine ⟨?_, ⟨ls, hl1, hl2, LimbsAt.of_getMem' (LimbsAt.of_getMem' hl3 hm0) hm1⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk,
      hfr0.step hsp (c := [.x9]) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩
    simp only [hu1, SymState.toState_getReg, pkS0.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u2, hs2, hpc2, hls2, hwz2, hfr2⟩ := ps_sq_loop_w s0 hsp p hnarr 3 (by norm_num) u1 hu1pc hinv1
  have hst3 := symRun_reloc pkS22 pkI22 (CodeAt.sub codeAt_pk 22 1 (by decide)) u2 hpc2 trivial
  set u3 := pkS22.res.st.toState u2 (pkS22.res.pc.eval u2 + (pcK 22 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x9] u2 u3 := SymState.regsPreserved pkP22 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil pkM22 u2 _
  have hu3pc : u3.pc = pcK 23 := by simp only [hu3, SymState.toState_pc, pkS22.res, E.eval]; decide
  obtain ⟨ls2, hl21, hl22, hl23⟩ := hls2
  have hinv3 : HorInvW s0 3 u3 := by
    refine ⟨?_, ⟨ls2, hl21, hl22, LimbsAt.of_getMem' hl23 hm3⟩, fun k hk => by rw [hm3]; exact hwz2 k hk,
      hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
    simp only [hu3, SymState.toState_getReg, pkS22.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u4, hs4, hpc4, ⟨ls4, hl41, hl42, hl43⟩, hwz4, hfr4⟩ :=
    ps_ctr_loop_w s0 hsp p hc hctrs ht 3 (by norm_num) u3 hu3pc hinv3
  have hst5 := symRun_reloc pkS34 pkI34 (CodeAt.sub codeAt_pk 34 1 (by decide)) u4 hpc4 trivial
  set v := pkS34.res.st.toState u4 (pkS34.res.pc.eval u4 + (pcK 34 - 0x1000#64)) with hv
  have hr5 : RegsPreserved [] u4 v := SymState.regsPreserved pkP34 u4 _
  have hm5 : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil pkM34 u4 _
  refine ⟨v, Steps.of_eq (((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hst5) rfl rfl, ?_,
    ⟨ls4, hl41, hl42, LimbsAt.of_getMem' hl43 hm5⟩, fun k hk => by rw [hm5]; exact hwz4 k hk,
    hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
  simp only [hv, SymState.toState_pc, pkS34.res, E.eval]; decide

/-! ### 4. Phase 3 (limb copy), control only -/

theorem ps_q3_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2))
    (u : MachineState) (hpc : u.pc = pcP 40) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls) (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 225 225 v ∧ v.pc = pcP 55 ∧ v.getReg .x9 = BitVec.ofNat 64 0 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos 0) ∧ v.getReg .x19 = BitVec.ofNat 64 179 ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS40 psI40 (CodeAt.sub codeAt_ps 40 4 (by decide)) u hpc trivial
  set u0 := psS40.res.st.toState u (psS40.res.pc.eval u + (pcP 40 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP40 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM40 u _
  have hu0pc : u0.pc = pcP 44 := by simp only [hu0, SymState.toState_pc, psS40.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, h5, h6, _, hla1, hwb1, hfr1⟩ := ps_lcp_loop s0 hsp ls hok 36 0 rfl (by norm_num) u0 hu0pc hinv0
  obtain ⟨u2, hs2, hpc2, hr2, hla2, hwb2, hfr2⟩ := ps_limb_copy s0 hsp ls hok 36 (by omega) 50 rfl rfl u1 hpc1 h5 h6
    hla1 hwb1 hfr1
  have hst4 := symRun_reloc psS52 psI52 (CodeAt.sub codeAt_ps 52 3 (by decide)) u2 hpc2 trivial
  set v := psS52.res.st.toState u2 (psS52.res.pc.eval u2 + (pcP 52 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9, .x18, .x19] u2 v := SymState.regsPreserved psP52 u2 _
  have hm4 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM52 u2 _
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst4) rfl rfl, ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS52.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl

/-! ### 5. Phase 4 (the raw-stream walk over nodes `0..178`, then `gcpk`), control only -/

def PWalkInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 179 ∧ PsFrame s0 u

/-- Words `55..60`: `a0 = s1`, `read_sig_node`, `put_bits(s2, 64, a4)`. -/
theorem ps_walk_pre_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcP 55) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u 33 33 v ∧ v.pc = pcP 61 ∧ v.getReg .x15 = nodeLo1 (narrNodeOf p i) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
      v.getReg .x19 = BitVec.ofNat 64 179 ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hp1 := wirePos_succ (show i < 180 by omega)
  have hw := wireW_ge i
  have hst0 := symRun_reloc psS55 psI55 (CodeAt.sub codeAt_ps 55 1 (by decide)) u hpc trivial
  set u0 := psS55.res.st.toState u (psS55.res.pc.eval u + (pcP 55 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM55 u _
  have hu0pc : u0.pc = pcP 56 := by simp only [hu0, SymState.toState_pc, psS55.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 56 0xe94ff0ef#32 0x1ff694#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS55.res, RegFile.get, E.eval, h9]) (narrNodeOf p i)
    (hfr0.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc psS57 psI57 (CodeAt.sub codeAt_ps 57 3 (by decide)) u1 hpc1 trivial
  set u2 := psS57.res.st.toState u1 (psS57.res.pc.eval u1 + (pcP 57 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP57 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM57 u1 _
  have hu2pc : u2.pc = pcP 60 := by simp only [hu2, SymState.toState_pc, psS57.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hput, hr3, hfr3⟩ := ps_call_putbits s0 hsp 60 0xec1ff0ef#32 0x1ffec0#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 (narrNodeOf p i)) (by omega) (by norm_num) le_rfl
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, h14])
  have hu3 : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u1 u3 :=
    (RegsPreserved.sigCat hr2 hr3).mono (by decide)
  refine ⟨u3, Steps.of_eq (((hst0.trans hs1).trans hst2).trans hs3) rfl rfl, hpc3, ?_, ?_, ?_, ?_, hfr3⟩
  · rw [hu3 .x15 (by decide), h15]
  · rw [hu3 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  · rw [hu3 .x18 (by decide), hu1x18]
  · rw [hu3 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]

/-- Words `61..67`: `a1 = kind_nb`; `R` (node `13`) takes `li a1, 33`. Away from the carried nodes `a1` is the
    `lo1` width `wireW i - 64`. -/
theorem ps_walk_kind_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i < 179)
    (u : MachineState) (hpc : u.pc = pcP 61) (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (hfr : PsFrame s0 u) :
    ∃ v k, Steps signImage u k k v ∧ k = (if i = 13 then 7 else 6) ∧ v.pc = pcP 68 ∧
      (¬ (171 ≤ i ∧ i < 175) → v.getReg .x11 = BitVec.ofNat 64 (wireW i - 64)) ∧
      RegsPreserved [.x5, .x6, .x11] u v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS61 psI61 (CodeAt.sub codeAt_ps 61 6 (by decide)) u hpc trivial
  set u0 := psS61.res.st.toState u (psS61.res.pc.eval u + (pcP 61 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x11] u u0 := SymState.regsPreserved psP61 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM61 u _
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  by_cases hR : i = 13
  · subst hR
    have hu0pc : u0.pc = pcP 67 := by
      simp only [hu0, SymState.toState_pc, psS61.res, E.eval, CmpOp.eval, BinOp.eval, h9]; decide
    have hst1 := symRun_reloc psS67 psI67 (CodeAt.sub codeAt_ps 67 1 (by decide)) u0 hu0pc trivial
    set v := psS67.res.st.toState u0 (psS67.res.pc.eval u0 + (pcP 67 - 0x1000#64)) with hv
    have hr1 : RegsPreserved [.x11] u0 v := SymState.regsPreserved psP67 u0 _
    have hm1 : ∀ a, v.getMem a = u0.getMem a := SymState.memEq_of_nil psM67 u0 _
    refine ⟨v, 7, Steps.of_eq (hst0.trans hst1) rfl rfl, by decide, ?_, fun _ => ?_,
      (RegsPreserved.sigCat hr0 hr1).mono (by decide),
      hfr0.step hsp (c := [.x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩
    · simp only [hv, SymState.toState_pc, psS67.res, E.eval]; decide
    · simp only [hv, SymState.toState_getReg, psS67.res, RegFile.get, E.eval] <;> decide
  · have hu0pc : u0.pc = pcP 68 := by
      simp only [hu0, SymState.toState_pc, psS61.res, E.eval, CmpOp.eval, BinOp.eval, h9]
      simp only [bne_iff_ne.mpr (r_ne (by omega) hR), ↓reduceIte]; decide
    refine ⟨u0, 6, Steps.of_eq hst0 rfl rfl, by rw [if_neg hR], hu0pc, fun hcar => ?_, hr0, hfr0⟩
    rw [wireW_of_ne hR (by omega), show 64 + wireNb i - 64 = wireNb i by omega]
    simp only [hu0, SymState.toState_getReg, psS61.res, RegFile.get, E.eval, h9]
    exact kindNb_eval i (by omega) hcar

/-- Words `68..71`: the carried nodes `171..174` take `li a1, 43`; afterwards `a1 = wireW i - 64` always. -/
theorem ps_walk_car_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i < 179)
    (u : MachineState) (hpc : u.pc = pcP 68) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h11 : ¬ (171 ≤ i ∧ i < 175) → u.getReg .x11 = BitVec.ofNat 64 (wireW i - 64)) (hfr : PsFrame s0 u) :
    ∃ v k, Steps signImage u k k v ∧ k = (if 171 ≤ i ∧ i < 175 then 4 else 3) ∧ v.pc = pcP 72 ∧
      v.getReg .x11 = BitVec.ofNat 64 (wireW i - 64) ∧ RegsPreserved [.x5, .x11] u v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS68 psI68 (CodeAt.sub codeAt_ps 68 3 (by decide)) u hpc trivial
  set u0 := psS68.res.st.toState u (psS68.res.pc.eval u + (pcP 68 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP68 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM68 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  by_cases hcar : 171 ≤ i ∧ i < 175
  · have hu0pc : u0.pc = pcP 71 := by
      simp only [hu0, SymState.toState_pc, psS68.res, E.eval, CmpOp.eval, BinOp.eval, h9]
      rw [carried_ult_t hcar]; decide
    have hst1 := symRun_reloc psS71 psI71 (CodeAt.sub codeAt_ps 71 1 (by decide)) u0 hu0pc trivial
    set v := psS71.res.st.toState u0 (psS71.res.pc.eval u0 + (pcP 71 - 0x1000#64)) with hv
    have hr1 : RegsPreserved [.x11] u0 v := SymState.regsPreserved psP71 u0 _
    have hm1 : ∀ a, v.getMem a = u0.getMem a := SymState.memEq_of_nil psM71 u0 _
    have hw : wireW i - 64 = 43 := by unfold wireW wireNb; split_ifs <;> omega
    refine ⟨v, 4, Steps.of_eq (hst0.trans hst1) rfl rfl, by rw [if_pos hcar], ?_, ?_,
      (RegsPreserved.sigCat hr0 hr1).mono (by decide),
      hfr0.step hsp (c := [.x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩
    · simp only [hv, SymState.toState_pc, psS71.res, E.eval]; decide
    · rw [hw]; simp only [hv, SymState.toState_getReg, psS71.res, RegFile.get, E.eval] <;> decide
  · have hu0pc : u0.pc = pcP 72 := by
      simp only [hu0, SymState.toState_pc, psS68.res, E.eval, CmpOp.eval, BinOp.eval, h9]
      rw [carried_ult_f (by omega) hcar]; decide
    exact ⟨u0, 3, Steps.of_eq hst0 rfl rfl, by rw [if_neg hcar], hu0pc,
      by rw [hr0 .x11 (by decide)]; exact h11 hcar, hr0.mono (by decide), hfr0⟩

/-- Words `72..78`: `put_bits(s2 + 64, a1, a5)`, `s2 += a1 + 64`, `s1++`, `blt s1, s3`. -/
theorem ps_walk_post_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (i : Nat) (hi : i < 179)
    (u : MachineState) (hpc : u.pc = pcP 72) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h11 : u.getReg .x11 = BitVec.ofNat 64 (wireW i - 64)) (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf p i))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i)) (h19 : u.getReg .x19 = BitVec.ofNat 64 179)
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 27 27 v ∧ v.pc = (if i + 1 < 179 then pcP 55 else pcP 79) ∧
      PWalkInvW s0 (i + 1) v := by
  have hwW := wireW_ge i
  have hn : 1 ≤ wireW i - 64 ∧ wireW i - 64 ≤ 58 := by unfold wireW wireNb; split_ifs <;> omega
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hp1 := wirePos_succ (show i < 180 by omega)
  have hst0 := symRun_reloc psS72 psI72 (CodeAt.sub codeAt_ps 72 2 (by decide)) u hpc trivial
  set u0 := psS72.res.st.toState u (psS72.res.pc.eval u + (pcP 72 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x12] u u0 := SymState.regsPreserved psP72 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM72 u _
  have hu0pc : u0.pc = pcP 74 := by simp only [hu0, SymState.toState_pc, psS72.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 74 0xe89ff0ef#32 0x1ffe88#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireW i - 64) (nodeLo1 (narrNodeOf p i)) (by omega) hn.1 (by omega)
    (by simp only [hu0, SymState.toState_getReg, psS72.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by rw [hr0 .x11 (by decide), h11])
    (by simp only [hu0, SymState.toState_getReg, psS72.res, RegFile.get, E.eval, h15])
  have hr01 : RegsPreserved ([.x10, .x12] ++ (.x1 :: putBitsClob)) u u1 := RegsPreserved.sigCat hr0 hr1
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr01 .x9 (by decide), h9]
  have hu1x11 : u1.getReg .x11 = BitVec.ofNat 64 (wireW i - 64) := by rw [hr01 .x11 (by decide), h11]
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by rw [hr01 .x18 (by decide), h18]
  have hu1x19 : u1.getReg .x19 = BitVec.ofNat 64 179 := by rw [hr01 .x19 (by decide), h19]
  have hst2 := symRun_reloc psS75 psI75 (CodeAt.sub codeAt_ps 75 4 (by decide)) u1 hpc1 trivial
  set v := psS75.res.st.toState u1 (psS75.res.pc.eval u1 + (pcP 75 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x18] u1 v := SymState.regsPreserved psP75 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM75 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_,
    hfr1.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS75.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hu1x19]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 179
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, psS75.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · simp only [hv, SymState.toState_getReg, psS75.res, RegFile.get, E.eval, BinOp.eval, hu1x18, hu1x11]
    rw [bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hp1]
    congr 1; omega
  · rw [hr2 .x19 (by decide), hu1x19]

theorem ps_walk_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcP 55) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 179 then pcP 55 else pcP 79) ∧
      PWalkInvW s0 (i + 1) v := by
  obtain ⟨u1, hs1, hpc1, h15, h9, h18, h19, hfr1⟩ := ps_walk_pre_w s0 hsp p hnarr i hi u hpc hinv
  obtain ⟨u2, k1, hs2, hk1, hpc2, h11a, hr2, hfr2⟩ := ps_walk_kind_w s0 hsp i hi u1 hpc1 h9 hfr1
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), h9]
  obtain ⟨u3, k2, hs3, hk2, hpc3, h11, hr3, hfr3⟩ := ps_walk_car_w s0 hsp i hi u2 hpc2 hu2x9 h11a hfr2
  have hr23 := RegsPreserved.sigCat hr2 hr3
  obtain ⟨v, hs4, hpc4, hinv4⟩ := ps_walk_post_w s0 hsp p i hi u3 hpc3 (by rw [hr3 .x9 (by decide), hu2x9]) h11
    (by rw [hr23 .x15 (by decide), h15]) (by rw [hr23 .x18 (by decide), h18]) (by rw [hr23 .x19 (by decide), h19])
    hfr3
  refine ⟨v, Steps.of_eq (((hs1.trans hs2).trans hs3).trans hs4) ?_ ?_, hpc4, hinv4⟩ <;>
    (rw [hk1, hk2]; unfold pwcost; split_ifs <;> omega)

theorem ps_walk_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p) :
    ∀ m i, i + m = 179 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 55 → PWalkInvW s0 i u →
      ∃ v, Steps signImage u (pwsum i m) (pwsum i m) v ∧ v.pc = pcP 79 ∧ PWalkInvW s0 179 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_walk_iter_w s0 hsp p hnarr i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 179 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [pwsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxHeartbeats 800000 in
/-- `j gcpk` (word `79`) and `gcpk` (control only): node `179` from whatever full node `x` is in `NARR[179]`, back at
    word `81` with `t0 = WBUF`. -/
theorem ps_f179_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (x : Node) (hxn : NarrAt s0 179 x)
    (u : MachineState) (hpc : u.pc = pcP 79) (hinv : PWalkInvW s0 179 u) :
    ∃ v, Steps signImage u 60 60 v ∧ v.pc = pcP 81 ∧ v.getReg .x5 = BitVec.ofNat 64 0x5000 ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  have hp179 : wirePos 179 = 22886 := wirePos_179
  have hst0 := symRun_reloc psS79 psI79 (CodeAt.sub codeAt_ps 79 1 (by decide)) u hpc trivial
  set u0 := psS79.res.st.toState u (psS79.res.pc.eval u + (pcP 79 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved psP79 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM79 u _
  have hu0pc : u0.pc = pcG 0 := by simp only [hu0, SymState.toState_pc, psS79.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hst1 := symRun_reloc gpS0 gpI0 (CodeAt.sub codeAt_gp 0 1 (by decide)) u0 hu0pc trivial
  set u1 := gpS0.res.st.toState u0 (gpS0.res.pc.eval u0 + (pcG 0 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved gpP0 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil gpM0 u0 _
  have hu1pc : u1.pc = pcG 1 := by simp only [hu1, SymState.toState_pc, gpS0.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := gp_call_rsn s0 hsp 1 0xbb8ff0ef#32 0x1ff3b8#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 179 (by decide)
    (by simp only [hu1, SymState.toState_getReg, gpS0.res, RegFile.get, E.eval] <;> try rfl) x
    (hfr1.narr hsp (by decide) hxn)
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := by
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst3 := symRun_reloc gpS2 gpI2 (CodeAt.sub codeAt_gp 2 3 (by decide)) u2 hpc2 trivial
  set u3 := gpS2.res.st.toState u2 (gpS2.res.pc.eval u2 + (pcG 2 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x10, .x11, .x12] u2 u3 := SymState.regsPreserved gpP2 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil gpM2 u2 _
  have hu3pc : u3.pc = pcG 5 := by simp only [hu3, SymState.toState_pc, gpS2.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  obtain ⟨u4, hs4, hpc4, _, hr4, hfr4⟩ := gp_call_putbits s0 hsp 5 0xbe5ff0ef#32 0x1ffbe4#21 rfl rfl
    (by decide) (by norm_num) u3 hu3pc hfr3 (wirePos 179) 48 (nodeLo0 x >>> 16) (by rw [hp179]; norm_num)
    (by norm_num) (by norm_num)
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval, hu2x18])
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval, BinOp.eval, h14] <;> rfl)
  have hu4r : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u2 u4 :=
    (RegsPreserved.sigCat hr3 hr4).mono (by decide)
  have hu4x15 : u4.getReg .x15 = nodeLo1 x := by rw [hu4r .x15 (by decide), h15]
  have hu4x18 : u4.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := by rw [hu4r .x18 (by decide), hu2x18]
  have hst5 := symRun_reloc gpS6 gpI6 (CodeAt.sub codeAt_gp 6 3 (by decide)) u4 hpc4 trivial
  set u5 := gpS6.res.st.toState u4 (gpS6.res.pc.eval u4 + (pcG 6 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10, .x11, .x12] u4 u5 := SymState.regsPreserved gpP6 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil gpM6 u4 _
  have hu5pc : u5.pc = pcG 9 := by simp only [hu5, SymState.toState_pc, gpS6.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  obtain ⟨u6, hs6, hpc6, _, hr6, hfr6⟩ := gp_call_putbits s0 hsp 9 0xbd5ff0ef#32 0x1ffbd4#21 rfl rfl
    (by decide) (by norm_num) u5 hu5pc hfr5 (wirePos 179 + 48) 57 (nodeLo1 x) (by rw [hp179]; norm_num)
    (by norm_num) (by norm_num)
    (by simp only [hu5, SymState.toState_getReg, gpS6.res, RegFile.get, E.eval, BinOp.eval, hu4x18]
        rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add])
    (by simp only [hu5, SymState.toState_getReg, gpS6.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu5, SymState.toState_getReg, gpS6.res, RegFile.get, E.eval, hu4x15])
  have hst7 := symRun_reloc gpS10 gpI10 (CodeAt.sub codeAt_gp 10 2 (by decide)) u6 hpc6 trivial
  set v := gpS10.res.st.toState u6 (gpS10.res.pc.eval u6 + (pcG 10 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x5] u6 v := SymState.regsPreserved gpP10 u6 _
  have hm7 : ∀ a, v.getMem a = u6.getMem a := SymState.memEq_of_nil gpM10 u6 _
  exact ⟨v, Steps.of_eq (((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hst5).trans hs6).trans hst7)
      rfl rfl,
    by simp only [hv, SymState.toState_pc, gpS10.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, gpS10.res, RegFile.get, E.eval] <;> rfl,
    hfr6.step hsp (c := [.x5]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩

/-! ### 6. Phase 5 (`WBUF → SIG` + epilogue), control only -/

theorem ps_q5_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState)
    (hpc : u.pc = pcP 81) (hx5 : u.getReg .x5 = BitVec.ofNat 64 0x5000) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17250 17250 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hst0 := symRun_reloc psS81 psI81 (CodeAt.sub codeAt_ps 81 3 (by decide)) u hpc trivial
  set u0 := psS81.res.st.toState u (psS81.res.pc.eval u + (pcP 81 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6, .x7] u u0 := SymState.regsPreserved psP81 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM81 u _
  have hu0pc : u0.pc = pcP 84 := by simp only [hu0, SymState.toState_pc, psS81.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step hsp (c := [.x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · rw [hr0 .x5 (by decide), hx5]
    · simp only [hu0, SymState.toState_getReg, psS81.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS81.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, hb1, _, hfr1⟩⟩ := ps_cp_loop s0 u hsp 2874 0 rfl (by norm_num) u0 hu0pc hinv0
  have hobl : psS90.res.obligs u1 := by
    simp only [Result.obligs, psS90.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr1.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS90 psI90 (CodeAt.sub codeAt_ps 90 2 (by decide)) u1 hpc1 hobl
  set w := psS90.res.st.toState u1 (psS90.res.pc.eval u1 + (pcP 90 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 92 := by simp only [hw, SymState.toState_pc, psS90.res, E.eval]; decide
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS90.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hret := Steps.of_ret codeAt_ps 92 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

/-! ### 7. `pack_sig` and the final phase halt on any wire nodes -/

theorem packSig_halts (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 := by
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1_w s hsp p hnarr t0 hpc0 hz0 hfr0
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla⟩, hwz, hfr2⟩ :=
    ps_q2_w s hsp p hc hnarr hctrs ht t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hfr3⟩ := ps_q3_w s hsp t2 hpc2 ls hlen hok hla hwz hfr2
  obtain ⟨t4, hs4, hpc4, hinv4⟩ := ps_walk_loop_w s hsp p hnarr 179 0 rfl (by norm_num) t3 hpc3
    ⟨h9, h18, h19, hfr3⟩
  rw [pwsum_walk] at hs4
  obtain ⟨t5, hs5, hpc5, hx5, hfr5⟩ := ps_f179_w s hsp _ (hnarr 179 (by unfold N_NARR; omega)) t4 hpc4 hinv4
  obtain ⟨t, hs6, hpc6⟩ := ps_q5_w s hsp t5 hpc5 hx5 hfr5
  exact ⟨t, Steps.of_eq (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5 |>.trans hs6) rfl rfl, hpc6⟩

/-- `call pack_sig` and the exit sequence reach the halting `ecall` from `0x14c0` for ANY wire nodes in
    `NARR` (counters in range), after exactly `FINAL_STEPS` steps / `FINAL_CYCLES` cycles. -/
theorem final_halts (s : MachineState) (hpc : s.pc = 0x14c0#64) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 := by
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x14c4#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f304 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x14c4#64).setPC AutoLayout.SG_PC_pack_sig with hs1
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
  have hpc1' : t1.pc = 0x14c4#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  obtain ⟨t, hst2, hf, h5, h10, -⟩ := halt_steps t1 hpc1'
  exact ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, hf, h5, h10⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
