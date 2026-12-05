import ShrincsGolfCandidate.Bgs4.Machine.SignFinal

/-!
# `S = 2,889 B` signer: `pack_sig` halts on ANY wire nodes (`SignPackGen.lean`, SIGN-CAP)

`SigPack.packSig_spec` needs `EncodableFull p` because its Horner invariants track the exact `SMALL` value. The
lockstep simulation is pathwise, so the final phase must also be shown to halt (in the same number of steps) when
the `NARR` nodes are arbitrary 129-bit values. This file re-runs the `pack_sig` phases with control-flow-only
invariants: the limb vector stays `LimbsOK` because every digit `pack_sig` feeds the multiply-add is `< 2^32` (node
hi parts are `< 2^8`, carried `lo1 / 2^41 < 2^23`, counters `< htMaxCtr ≤ 2^23`), and the swap prologue, raw-stream
walk and final copy are value-independent. `finalHalts` then gives
the halting `ecall` after exactly `FINAL_STEPS` steps; with `Steps.det`, `final_spec` supplies the buffer whenever
`EncodableFull` holds.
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

/-- The counter digits (`SMALL` digits `0..3`) are `< 2^32`. -/
theorem smallDigits_lt32 (p : ParsedSig) (hc : CtrsOK p) {l : Nat} (hl : l < 4) :
    (smallDigits p).getD l 0 < 2 ^ 32 := by
  rw [smallDigits_getD_lo p hl]
  have := hc ⟨l, by unfold D_LAYERS; omega⟩; have := htMaxCtr_le l; dsimp only at *; omega

/-- The hi digit `pack_sig` computes from ANY node is `< 2^32`. -/
theorem hdigit_lt32 (i : Nat) (nd : Node) : hdigit i nd < 2 ^ 32 := by
  unfold hdigit
  split_ifs with h
  · exact node_div_lt _ _ (by unfold wireNb0; split_ifs <;> omega)
  · apply Nat.div_lt_of_lt_mul
    have := (nodeLo1 nd).isLt
    norm_num at this ⊢; omega

theorem hdrRad_le32 (i : Nat) : hdrRad i ≤ 2 ^ 32 := by
  unfold hdrRad; split_ifs
  · norm_num
  · norm_num
  · exact le_trans (carryRHi_le _) (by norm_num)

theorem horner_step_w {r x : Nat} (hr : r ≤ 2 ^ 32) (hx : x < 2 ^ 32) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) :
    (FracCodec.mulAddLimbs32 r ls x).1.length = N_LIMBS ∧ FracCodec.LimbsOK (FracCodec.mulAddLimbs32 r ls x).1 := by
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hr hok hx
  exact ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok'⟩

/-! ### 2. Phase 1 (Horner over the node hi digits), control only -/

def HorInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_hor_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrWireAt s0 p) (i : Nat) (hi : i ≤ 180) (u : MachineState) (hpc : u.pc = pcP 46)
    (hinv : HorInvW s0 i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 46 else pcP 79) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc psS46 psI46 (CodeAt.sub codeAt_ps 46 2 (by decide)) u hpc trivial
  set u0 := psS46.res.st.toState u (psS46.res.pc.eval u + (pcP 46 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP46 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM46 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0pc : u0.pc = (if i = 12 then pcP 77 else pcP 48) := by
    simp only [hu0, SymState.toState_pc, psS46.res, E.eval, CmpOp.eval, h9]
    by_cases h : i = 12
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 12#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  have htail : ∀ w : MachineState, w.pc = pcP 77 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 46 else pcP 79) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
    have hst := symRun_reloc psS77 psI77 (CodeAt.sub codeAt_ps 77 2 (by decide)) w hwpc trivial
    set v := psS77.res.st.toState w (psS77.res.pc.eval w + (pcP 77 - 0x1000#64)) with hv
    have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP77 w _
    have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM77 w _
    refine ⟨v, hst, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    · simp only [hv, SymState.toState_pc, psS77.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
      by_cases h1 : 1 ≤ i
      · rw [if_pos h1, show i = (i - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
          show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
        simp only [show ¬ (i - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
      · rw [if_neg h1, show i = 0 by omega]; decide
    · simp only [hv, SymState.toState_getReg, psS77.res, RegFile.get, E.eval, BinOp.eval, hw9]
  by_cases hR : i = 12
  · rw [if_pos hR] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by rw [hR]; try rfl) (by rw [hR]; try rfl), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
  · rw [if_neg hR] at hu0pc
    have hi' : i < 181 := by omega
    have hst1 := symRun_reloc psS48 psI48 (CodeAt.sub codeAt_ps 48 1 (by decide)) u0 hu0pc trivial
    set u1 := psS48.res.st.toState u0 (psS48.res.pc.eval u0 + (pcP 48 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP48 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM48 u0 _
    have hu1pc : u1.pc = pcP 49 := by simp only [hu1, SymState.toState_pc, psS48.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 49 0xea4ff0ef#32 0x1ff6a4#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS48.res, RegFile.get, E.eval, hu0x9]) (wireNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    obtain ⟨u3, hst3, hu3pc, hrad, hdig, hu3x9, hm3, hfr3⟩ :=
      ps_hor_dr s0 hsp i hi' hR (wireNodeOf p i) u2 hpc2 hu2x9 h15 h16 hfr2
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 76 0xe51ff0ef#32 0x1ffe50#21 rfl rfl
      (by decide) (by norm_num) u3 hu3pc hfr3 _ _ (hdrRad_le32 i) (hdigit_lt32 i _) ls hlen hok
      (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]
                      exact hla j hj) hrad hdig
    have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hu3x9]
    obtain ⟨v, hs5, hpc5, hx9, hm5, hfr5⟩ := htail u4 hpc4 hu4x9 hfr4
    obtain ⟨hlen', hok'⟩ := horner_step_w (hdrRad_le32 i) (hdigit_lt32 i (wireNodeOf p i)) hlen hok
    refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5))
      (by unfold hcost hdrK; rw [if_neg hR]; split_ifs <;> first | omega | rfl)
      (by unfold hcostc hdrC; rw [if_neg hR]; split_ifs <;> first | omega | rfl), hpc5, hx9,
      ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5⟩, ?_, hfr5⟩
    intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

theorem ps_hor_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrWireAt s0 p) :
    ∀ i, i ≤ 180 → ∀ u : MachineState, u.pc = pcP 46 → HorInvW s0 i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 79 ∧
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
    (hnarr : NarrWireAt s0 p) (u : MachineState) (hpc : u.pc = pcP 45)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 60807 81852 v ∧ v.pc = pcP 79 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS45 psI45 (CodeAt.sub codeAt_ps 45 1 (by decide)) u hpc trivial
  set u0 := psS45.res.st.toState u (psS45.res.pc.eval u + (pcP 45 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP45 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM45 u _
  have hu0pc : u0.pc = pcP 46 := by simp only [hu0, SymState.toState_pc, psS45.res, E.eval]; decide
  have hinv : HorInvW s0 180 u0 := by
    refine ⟨?_, ⟨List.replicate 38 0, by simp [N_LIMBS], fun l hl => ?_,
      LimbsAt.of_getMem' (limbsAt_zero hz) hm0⟩, fun k hk => ?_,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS45.res, RegFile.get, E.eval] <;> try rfl
    · rw [List.eq_of_mem_replicate hl]; norm_num
    · rw [hm0, show wbufW k = BitVec.ofNat 64 (0x4800 + 8 * (256 + k)) by unfold wbufW; congr 1; omega]
      exact hz (256 + k) (by omega)
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_hor_loop_w s0 hsp p hc hnarr 180 le_rfl u0 hu0pc hinv
  rw [hsum_180.1, hsum_180.2] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### 3. Phase 2 (Horner over the counters), control only -/

def CtrInvW (s0 : MachineState) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_ctr_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 80) (hinv : CtrInvW s0 l u) :
    ∃ v, Steps signImage u 321 435 v ∧ v.pc = (if 1 ≤ l then pcP 80 else pcP 93) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have hp6 := HtParamsTableAt.radix (hfr.htParams hsp ht) hl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hA7 : (BitVec.ofNat 64 l <<< 7) + 11328#64 = BitVec.ofNat 64 (11328 + 128 * l) := by
    rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add]
    rw [show l * 2 ^ 7 + 11328 = 11328 + 128 * l by omega]
  have hobl : psS80.res.obligs u := by
    simp only [Result.obligs, psS80.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7, h3]
    rw [ctr_addr, hA7]
    exact ⟨accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega),
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst0 := symRun_reloc psS80 psI80 (CodeAt.sub codeAt_ps 80 10 (by decide)) u hpc hobl
  set u0 := psS80.res.st.toState u (psS80.res.pc.eval u + (pcP 80 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved psP80 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM80 u _
  have hu0pc : u0.pc = pcP 90 := by simp only [hu0, SymState.toState_pc, psS80.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS80.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr' l, hp6, smallRadices_getD_lo hl]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS80.res, RegFile.get, E.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 90 0xe19ff0ef#32 0x1ffe18#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (smallDigits_lt32 p hc (by omega)) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc psS91 psI91 (CodeAt.sub codeAt_ps 91 2 (by decide)) u1 hpc1 trivial
  set v := psS91.res.st.toState u1 (psS91.res.pc.eval u1 + (pcP 91 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP91 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM91 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok'⟩ := horner_step_w (le_trans (smallRadices_getD_le (d := l) (by omega)) (by norm_num))
    (smallDigits_lt32 p hc hl) hlen hok
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS91.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, show l = (l - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (l - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show l = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, psS91.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk
    rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem ps_ctr_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcP 80 → CtrInvW s0 l u →
      ∃ v, Steps signImage u (321 * (l + 1)) (435 * (l + 1)) v ∧ v.pc = pcP 93 ∧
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
    (u : MachineState) (hpc : u.pc = pcP 79)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1285 1741 v ∧ v.pc = pcP 93 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧ WbufZero v ∧
      PsFrame s0 v := by
  have hst0 := symRun_reloc psS79 psI79 (CodeAt.sub codeAt_ps 79 1 (by decide)) u hpc trivial
  set u0 := psS79.res.st.toState u (psS79.res.pc.eval u + (pcP 79 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP79 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM79 u _
  have hu0pc : u0.pc = pcP 80 := by simp only [hu0, SymState.toState_pc, psS79.res, E.eval]; decide
  obtain ⟨ls, hl1, hl2, hl3⟩ := hls
  have hinv0 : CtrInvW s0 3 u0 := by
    refine ⟨?_, ⟨ls, hl1, hl2, LimbsAt.of_getMem' hl3 hm0⟩, fun k hk => by rw [hm0]; exact hwz k hk,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    simp only [hu0, SymState.toState_getReg, psS79.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_ctr_loop_w s0 hsp p hc hctrs ht 3 (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### 4. Phase 3 (limb copy), control only -/

theorem ps_q3_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2))
    (u : MachineState) (hpc : u.pc = pcP 93) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls) (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 231 231 v ∧ v.pc = pcP 108 ∧ v.getReg .x9 = BitVec.ofNat 64 0 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos 0) ∧ v.getReg .x19 = BitVec.ofNat 64 181 ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS93 psI93 (CodeAt.sub codeAt_ps 93 4 (by decide)) u hpc trivial
  set u0 := psS93.res.st.toState u (psS93.res.pc.eval u + (pcP 93 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP93 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM93 u _
  have hu0pc : u0.pc = pcP 97 := by simp only [hu0, SymState.toState_pc, psS93.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS93.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS93.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS93.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, h5, h6, _, hla1, hwb1, hfr1⟩ := ps_lcp_loop s0 hsp ls hok 37 0 rfl (by norm_num) u0 hu0pc hinv0
  obtain ⟨u2, hs2, hpc2, hr2, hla2, hwb2, hfr2⟩ := ps_limb_copy s0 hsp ls hok 37 (by omega) 103 rfl rfl u1 hpc1 h5 h6
    hla1 hwb1 hfr1
  have hst4 := symRun_reloc psS105 psI105 (CodeAt.sub codeAt_ps 105 3 (by decide)) u2 hpc2 trivial
  set v := psS105.res.st.toState u2 (psS105.res.pc.eval u2 + (pcP 105 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9, .x18, .x19] u2 v := SymState.regsPreserved psP105 u2 _
  have hm4 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM105 u2 _
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst4) rfl rfl, ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS105.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS105.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS105.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS105.res, RegFile.get, E.eval] <;> try rfl

/-! ### 5. Phase 4 (the raw-stream walk), control only -/

def PWalkInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 181 ∧ PsFrame s0 u

theorem ps_walk_pre_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrWireAt s0 p)
    (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcP 108) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u 35 35 v ∧ v.pc = (if i = 12 then pcP 130 else pcP 116) ∧
      v.getReg .x15 = nodeLo1 (wireNodeOf p i) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
      v.getReg .x19 = BitVec.ofNat 64 181 ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hp1 := wirePos_succ hi
  have hw := wireW_ge i
  have hst0 := symRun_reloc psS108 psI108 (CodeAt.sub codeAt_ps 108 1 (by decide)) u hpc trivial
  set u0 := psS108.res.st.toState u (psS108.res.pc.eval u + (pcP 108 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP108 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM108 u _
  have hu0pc : u0.pc = pcP 109 := by simp only [hu0, SymState.toState_pc, psS108.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 109 0xdb4ff0ef#32 0x1ff5b4#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS108.res, RegFile.get, E.eval, h9]) (wireNodeOf p i)
    (hfr0.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc psS110 psI110 (CodeAt.sub codeAt_ps 110 3 (by decide)) u1 hpc1 trivial
  set u2 := psS110.res.st.toState u1 (psS110.res.pc.eval u1 + (pcP 110 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP110 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM110 u1 _
  have hu2pc : u2.pc = pcP 113 := by simp only [hu2, SymState.toState_pc, psS110.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hput, hr3, hfr3⟩ := ps_call_putbits s0 hsp 113 0xdedff0ef#32 0x1ffdec#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 (wireNodeOf p i)) (by omega) (by norm_num) le_rfl
    (by simp only [hu2, SymState.toState_getReg, psS110.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS110.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, psS110.res, RegFile.get, E.eval, h14])
  have hst4 := symRun_reloc psS114 psI114 (CodeAt.sub codeAt_ps 114 2 (by decide)) u3 hpc3 trivial
  set v := psS114.res.st.toState u3 (psS114.res.pc.eval u3 + (pcP 114 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x5] u3 v := SymState.regsPreserved psP114 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM114 u3 _
  have hu3 : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u1 u3 :=
    (RegsPreserved.sigCat hr2 hr3).mono (by decide)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hu3 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_,
    ?_, hfr3.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS114.res, E.eval, CmpOp.eval, hu3x9]
    by_cases h : i = 12
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 12#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [hr4 .x15 (by decide), hu3 .x15 (by decide), h15]
  · rw [hr4 .x9 (by decide), hu3x9]
  · rw [hr4 .x18 (by decide), hu3 .x18 (by decide), hu1x18]
  · rw [hr4 .x19 (by decide), hu3 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]

theorem ps_walk_lo_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (i : Nat) (hi : i < 181)
    (hR : i ≠ 12) (u : MachineState) (hpc : u.pc = pcP 116) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h15 : u.getReg .x15 = nodeLo1 (wireNodeOf p i)) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 34 34 v ∧ v.pc = pcP 135 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧ PsFrame s0 v := by
  have hw1 : wirePos (i + 1) = wirePos i + 64 + wireNb i := by
    rw [wirePos_succ hi]; unfold wireW; rw [if_neg hR]; omega
  have hnb := wireNb_cases i
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hst0 := symRun_reloc psS116 psI116 (CodeAt.sub codeAt_ps 116 10 (by decide)) u hpc trivial
  set u0 := psS116.res.st.toState u (psS116.res.pc.eval u + (pcP 116 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] u u0 := SymState.regsPreserved psP116 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM116 u _
  have hu0pc : u0.pc = pcP 126 := by simp only [hu0, SymState.toState_pc, psS116.res, E.eval]; decide
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, psS116.res, RegFile.get, E.eval, h9]
    rw [kindNb_eval i (by omega), carryAdj_eval i (by omega)]
    simp only [BinOp.eval]
    rw [bv_ofNat_sub (by unfold wireNb0; split_ifs <;> omega) (by unfold wireNb0; split_ifs <;> omega), ← wireNb_eq]
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 126 0xdb9ff0ef#32 0x1ffdb8#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (nodeLo1 (wireNodeOf p i)) (by omega) (by omega) (by omega)
    (by simp only [hu0, SymState.toState_getReg, psS116.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    hu0x11
    (by simp only [hu0, SymState.toState_getReg, psS116.res, RegFile.get, E.eval, h15])
  have hst2 := symRun_reloc psS127 psI127 (CodeAt.sub codeAt_ps 127 3 (by decide)) u1 hpc1 trivial
  set v := psS127.res.st.toState u1 (psS127.res.pc.eval u1 + (pcP 127 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP127 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM127 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS127.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS127.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, hr1 .x11 (by decide), hu0x11, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw1]
    congr 1; omega

theorem ps_walk_r_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 130) (h15 : u.getReg .x15 = nodeLo1 (wireNodeOf p 12))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 12)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 25 25 v ∧ v.pc = pcP 135 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (12 + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧ PsFrame s0 v := by
  have hw12 : wirePos 12 = 2639 := rfl
  have hst0 := symRun_reloc psS130 psI130 (CodeAt.sub codeAt_ps 130 3 (by decide)) u hpc trivial
  set u0 := psS130.res.st.toState u (psS130.res.pc.eval u + (pcP 130 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11, .x12] u u0 := SymState.regsPreserved psP130 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM130 u _
  have hu0pc : u0.pc = pcP 133 := by simp only [hu0, SymState.toState_pc, psS130.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 133 0xd9dff0ef#32 0x1ffd9c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos 12 + 64) 33 (nodeLo1 (wireNodeOf p 12)) (by omega) (by norm_num) (by norm_num)
    (by simp only [hu0, SymState.toState_getReg, psS130.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, psS130.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu0, SymState.toState_getReg, psS130.res, RegFile.get, E.eval, h15])
  have hst2 := symRun_reloc psS134 psI134 (CodeAt.sub codeAt_ps 134 1 (by decide)) u1 hpc1 trivial
  set v := psS134.res.st.toState u1 (psS134.res.pc.eval u1 + (pcP 134 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP134 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM134 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS134.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS134.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, show (97#64 : Word) = BitVec.ofNat 64 97 from rfl,
      bv_ofNat_add, show wirePos 12 + 97 = wirePos (12 + 1) from rfl]

theorem ps_walk_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrWireAt s0 p)
    (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcP 108) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 181 then pcP 108 else pcP 137) ∧
      PWalkInvW s0 (i + 1) v := by
  obtain ⟨u1, hs1, hpc1, h15, h9, h18, h19, hfr1⟩ := ps_walk_pre_w s0 hsp p hnarr i hi u hpc hinv
  have hmid : ∃ u2 k, Steps signImage u1 k k u2 ∧ k + 37 = pwcost i ∧ u2.pc = pcP 135 ∧
      u2.getReg .x9 = BitVec.ofNat 64 i ∧ u2.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      u2.getReg .x19 = BitVec.ofNat 64 181 ∧ PsFrame s0 u2 := by
    by_cases hR : i = 12
    · subst hR
      rw [if_pos rfl] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hfr2⟩ := ps_walk_r_w s0 hsp p u1 hpc1 h15 h18 hfr1
      exact ⟨u2, 25, hs2, by simp [pwcost], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hfr2⟩
    · rw [if_neg hR] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hfr2⟩ := ps_walk_lo_w s0 hsp p i hi hR u1 hpc1 h9 h15 h18 hfr1
      exact ⟨u2, 34, hs2, by simp [pwcost, hR], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hfr2⟩
  obtain ⟨u2, k, hs2, hk, hpc2, h9', h18', h19', hfr2⟩ := hmid
  have hst3 := symRun_reloc psS135 psI135 (CodeAt.sub codeAt_ps 135 2 (by decide)) u2 hpc2 trivial
  set v := psS135.res.st.toState u2 (psS135.res.pc.eval u2 + (pcP 135 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9] u2 v := SymState.regsPreserved psP135 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM135 u2 _
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) (by rw [← hk]; show 35 + k + 2 = k + 37; omega)
    (by rw [← hk]; show 35 + k + 2 = k + 37; omega), ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS135.res, E.eval, CmpOp.eval, BinOp.eval, h9', h19']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 181
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, psS135.res, RegFile.get, E.eval, BinOp.eval, h9']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr3 .x18 (by decide), h18']
  · rw [hr3 .x19 (by decide), h19']

theorem ps_walk_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrWireAt s0 p) :
    ∀ m i, i + m = 181 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 108 → PWalkInvW s0 i u →
      ∃ v, Steps signImage u (pwsum i m) (pwsum i m) v ∧ v.pc = pcP 137 ∧ PWalkInvW s0 181 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_walk_iter_w s0 hsp p hnarr i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 181 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [pwsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

/-! ### 6. Phase 5 (`WBUF → SIG` + epilogue), control only -/

theorem ps_q5_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState)
    (hpc : u.pc = pcP 137) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17341 17341 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hst0 := symRun_reloc psS137 psI137 (CodeAt.sub codeAt_ps 137 4 (by decide)) u hpc trivial
  set u0 := psS137.res.st.toState u (psS137.res.pc.eval u + (pcP 137 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP137 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM137 u _
  have hu0pc : u0.pc = pcP 141 := by simp only [hu0, SymState.toState_pc, psS137.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS137.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS137.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS137.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, hb1, _, hfr1⟩⟩ := ps_cp_loop s0 u hsp 2889 0 rfl (by norm_num) u0 hu0pc hinv0
  have hobl : psS147.res.obligs u1 := by
    simp only [Result.obligs, psS147.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr1.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS147 psI147 (CodeAt.sub codeAt_ps 147 2 (by decide)) u1 hpc1 hobl
  set w := psS147.res.st.toState u1 (psS147.res.pc.eval u1 + (pcP 147 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 149 := by simp only [hw, SymState.toState_pc, psS147.res, E.eval]; decide
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS147.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hret := Steps.of_ret codeAt_ps 149 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

/-! ### 7. `pack_sig` and the final phase halt on any wire nodes -/

theorem packSig_halts (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 := by
  obtain ⟨u, hs0, hpc0, hnw, hpre⟩ := ps_pre s (by rw [hpc]; decide) hsp p hnarr
  have hsp0 : SpOK ((virt s u).getReg .x2) := by rw [virt_x2]; exact hsp
  have hfr : PsFrame (virt s u) u := hpre.virt
  have hnarr0 : NarrWireAt (virt s u) (packView p) := fun i hi => psNarr_congr (virt_getMem s u) (hnw i hi)
  have hlo := hsp.2.1
  have hfar : ∀ a : Word, a.toNat < 0x3000 → (virt s u).getMem a = s.getMem a := fun a ha => by
    rw [virt_getMem]; exact hpre.mem a (Or.inl ha) (Or.inl (by omega))
  have hctrs0 : ∀ l : Fin D_LAYERS, (virt s u).getMem (ctrW l.val) = BitVec.ofNat 64 ((packView p).ctrsHt l) :=
    fun l => by
      have hl := l.isLt; unfold D_LAYERS at hl
      rw [hfar _ (by unfold ctrW; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hctrs l
  have ht0 : HtParamsTableAt (virt s u) := htParams_of_getMem ht (fun a h1 h2 => hfar a (by omega))
  have hc0 : CtrsOK (packView p) := hc
  obtain ⟨t0, hs1, hpc1, hz0, hfr0⟩ := ps_q0 (virt s u) u hpc0 hsp0 hfr
  obtain ⟨t1, hs2, hpc2, hls1, hwz1, hfr1⟩ := ps_q1_w _ hsp0 _ hc0 hnarr0 t0 hpc1 hz0 hfr0
  obtain ⟨t2, hs3, hpc3, ⟨ls, hlen, hok, hla⟩, hwz, hfr2⟩ := ps_q2_w _ hsp0 _ hc0 hctrs0 ht0 t1 hpc2 hls1 hwz1 hfr1
  obtain ⟨t3, hs4, hpc4, h9, h18, h19, hfr3⟩ := ps_q3_w _ hsp0 t2 hpc3 ls hlen hok hla hwz hfr2
  obtain ⟨t4, hs5, hpc5, ⟨_, _, _, hfr4⟩⟩ := ps_walk_loop_w _ hsp0 _ hnarr0 181 0 rfl (by norm_num) t3 hpc4
    ⟨h9, h18, h19, hfr3⟩
  rw [pwsum_walk] at hs5
  obtain ⟨t, hs6, hpc6⟩ := ps_q5_w _ hsp0 t4 hpc5 hfr4
  exact ⟨t, Steps.of_eq (hs0.trans (((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hs6))
    (by unfold PS_STEPS; omega) (by unfold PS_CYCLES; omega), by rw [hpc6, virt_x1]⟩

/-- `call pack_sig` + `li t0, 1; li a0, 0` reach the halting `ecall` from `0x1510` for ANY wire nodes in `NARR`
    (counters in range), after exactly `FINAL_STEPS` steps / `FINAL_CYCLES` cycles. -/
theorem final_halts (s : MachineState) (hpc : s.pc = 0x1510#64) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = ShrincsGolfCandidate.Bgs4.Machine.Images.WOTS_DP_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 := by
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x1514#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f324 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x1514#64).setPC AutoLayout.SG_PC_pack_sig with hs1
  have hm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp1 : SpOK (s1.getReg .x2) := by
    have e : s1.getReg .x2 = s.getReg .x2 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)
    rw [e, hsp]; exact spOK_WOTS_DP_BASE
  have hnarr1 : NarrSigAt s1 p := fun i hi => by
    obtain ⟨e0, e8, e16⟩ := hnarr i hi
    exact ⟨(hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
  have hctrs1 : ∀ l : Fin D_LAYERS, s1.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l) := fun l =>
    (hm1 _).trans (hctrs l)
  have ht1 : HtParamsTableAt s1 := htParams_of_getMem ht (fun a _ _ => hm1 a)
  obtain ⟨t1, hst1, hpc1⟩ := packSig_halts s1 rfl p hc hnarr1 hctrs1 ht1 hsp1
  have hpc1' : t1.pc = 0x1514#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hst2 := symRun_reloc fSymRet fIndepRet codeAt_f325 t1 hpc1' trivial
  set t := fSymRet.res.st.toState t1 (fSymRet.res.pc.eval t1 + (0x1514#64 - 0x1000#64)) with ht_def
  refine ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, ?_, ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_f327 0 _ rfl _ (by simp only [t, SymState.toState_pc, fSymRet.res, E.eval]; decide),
      decode_ecall]
  · simp [t, fSymRet.res, RegFile.get, E.eval]
  · simp [t, fSymRet.res, RegFile.get, E.eval]

end ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
