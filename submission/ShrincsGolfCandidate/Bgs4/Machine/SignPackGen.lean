import ShrincsGolfCandidate.Bgs4.Machine.SignFinal

/-!
# `S = 2,892 B` signer: `pack_sig` halts on ANY wire nodes (`SignPackGen.lean`, SIGN-CAP)

`SigPack.packSig_spec` needs `Encodable p` because its Horner invariants track the exact `SMALL` value. The
lockstep simulation is pathwise, so the final phase must also be shown to halt (in the same number of steps) when
the `NARR` nodes are arbitrary 129-bit values (with carried `auth[l][0]` slots storing `InMerkle` pre-strip nodes).
This file re-runs the `pack_sig` phases with control-flow-only invariants: the limb vector stays `LimbsOK` because
every `SMALL` digit is `< 2^32` (node hi parts are `< 2^8`, carried `sq` parts `< 2^21`, counters `< htMaxCtr ≤ 2^23`),
and the raw-stream walk / final copy are value-independent. `final_halts` then gives the halting `ecall` after
exactly `FINAL_STEPS` steps; with `Steps.det`, `final_spec` supplies the buffer whenever `Encodable` holds.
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

theorem merkleRawBits_ge97 (k : Nat) : 97 ≤ merkleRawBits k := by
  unfold merkleRawBits
  split
  · unfold htCarryRawBits; split <;> omega
  · unfold MERKLE_GC_LO MERKLE_WIRE_LO; split_ifs <;> omega

theorem smallDigits_lt32 (p : ParsedSig) (hc : CtrsOK p) {d : Nat} (hd : d < 184) :
    (smallDigits p).getD d 0 < 2 ^ 32 := by
  rw [smallDigits_getD p hd]
  unfold smallDigitAt
  split_ifs with h0 hsq h1 h2
  · have := hc ⟨d, h0⟩; have := htMaxCtr_le d; dsimp only at *; omega
  · dsimp only; split_ifs
    · exact node_div_lt _ (htCarryRawBits (d - 4)) (by
        have : d - 4 = 0 ∨ d - 4 = 1 ∨ d - 4 = 2 ∨ d - 4 = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> decide)
    · norm_num
  · exact node_div_lt _ 121 (by norm_num)
  · exact node_div_lt _ 122 (by norm_num)
  · dsimp only; split_ifs
    · exact node_div_lt _ _ (merkleRawBits_ge97 _)
    · norm_num

theorem horner_step_w (p : ParsedSig) (hc : CtrsOK p) {d : Nat} (hd : d < 184) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) :
    (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 := by
  have hrD : smallRadices.getD d 0 ≤ 2 ^ 32 := le_trans (smallRadices_getD_le hd) (by norm_num)
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hrD hok (smallDigits_lt32 p hc hd)
  exact ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok'⟩

/-! ### 2. Phase 1 (Horner over non-carried node hi digits), control only -/

def HorInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_hor_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : (∀ i < 180, NarrAtSign s0 i (narrNodeOf p i))) (i : Nat) (hi : i ≤ 179) (u : MachineState) (hpc : u.pc = pcP 10)
    (hinv : HorInvW s0 i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 38) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  obtain ⟨u0, hst0, hu0pc, hu0x9, hr0, hm0, hfr0⟩ := ps_hor_chk s0 hsp i (by omega) u hpc h9 hfr
  have htail : ∀ w : MachineState, w.pc = pcP 36 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 38) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
    have hst := symRun_reloc psS36 psI36 (CodeAt.sub codeAt_ps 36 2 (by decide)) w hwpc trivial
    set v := psS36.res.st.toState w (psS36.res.pc.eval w + (pcP 36 - 0x1000#64)) with hv
    have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP36 w _
    have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM36 w _
    refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    · simp only [hv, SymState.toState_pc, psS36.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
      by_cases h1 : 1 ≤ i
      · have hsub : BitVec.ofNat 64 i + 0xffffffffffffffff#64 = BitVec.ofNat 64 (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega]
          exact bv_ofNat_add_neg1 (by omega)
        rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
        simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
      · have hi0 : i = 0 := by omega
        subst hi0; rw [if_neg h1]; decide
    · simp only [hv, SymState.toState_getReg, psS36.res, RegFile.get, E.eval, BinOp.eval, hw9]
  by_cases hsk : i = 12 ∨ i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172
  · rw [if_pos hsk] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by simp [hcost, hsk]) (by simp [hcostc, hsk]), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' hla (fun a => (hm1 a).trans (hm0 a))⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
  · have hi' : i < 181 := by omega
    have hR : i ≠ 12 := fun h => hsk (Or.inl h)
    have hnc : narrCarryLayer i = none := by
      have h144 : i ≠ 144 := fun h => hsk (Or.inr (Or.inl h))
      have h153 : i ≠ 153 := fun h => hsk (Or.inr (Or.inr (Or.inl h)))
      have h162 : i ≠ 162 := fun h => hsk (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have h172 : i ≠ 172 := fun h => hsk (Or.inr (Or.inr (Or.inr (Or.inr h))))
      unfold narrCarryLayer; split_ifs with h141
      · rfl
      · unfold merkleCarryLayer; split <;> first | rfl | omega
    rw [if_neg hsk] at hu0pc
    have hst1 := symRun_reloc psS20 psI20 (CodeAt.sub codeAt_ps 20 1 (by decide)) u0 hu0pc trivial
    set u1 := psS20.res.st.toState u0 (psS20.res.pc.eval u0 + (pcP 20 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP20 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM20 u0 _
    have hu1pc : u1.pc = pcP 21 := by simp only [hu1, SymState.toState_pc, psS20.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hni : NarrAt s0 i (narrNodeOf p i) := by
      have h := hnarr i (by omega); unfold NarrAtSign at h; rwa [hnc] at h
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 21 0xf30ff0ef#32 0x1ff730#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS20.res, RegFile.get, E.eval, hu0x9]) (narrNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) hni)
    have hst3 := symRun_reloc psS22 psI22 (CodeAt.sub codeAt_ps 22 13 (by decide)) u2 hpc2 trivial
    set u3 := psS22.res.st.toState u2 (psS22.res.pc.eval u2 + (pcP 22 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP22 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM22 u2 _
    have hu3pc : u3.pc = pcP 35 := by simp only [hu3, SymState.toState_pc, psS22.res, E.eval]; decide
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    have hnb := wireNb_nonCarried (show i < 180 by omega) hR hnc
    have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
    have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (8 + hcount i) 0) := by
      simp only [hu3, SymState.toState_getReg, psS22.res, RegFile.get, E.eval, hu2x9]
      rw [kindNb_eval i (by omega) hR hnc (by omega), h15, h16]
      simp only [BinOp.eval, hsh1, hsub, hsh2]
      rw [hiDigit_regs _ _ hnb, smallDigit_node p hi' hR hnc]
    have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (8 + hcount i) 0) := by
      rw [smallRadix_node hi' hR hnc]
      simp only [hu3, SymState.toState_getReg, psS22.res, RegFile.get, E.eval, hu2x9]
      rw [sltu13_eval i (by omega)]
      by_cases h13 : i < 13
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, ↓reduceIte]; decide
    have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
    have hhc := hcount_lt hi' hR hnc
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 35 0xef5ff0ef#32 0x1ffef4#21 rfl rfl
      (by decide) (by norm_num) u3 hu3pc hfr3 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
      (smallDigits_lt32 p hc (by omega)) ls hlen hok
      (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
      hrad hdig
    have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hu2x9]
    obtain ⟨v, hs5, hpc5, hx9, hm5, hfr5⟩ := htail u4 hpc4 hu4x9 hfr4
    obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := 8 + hcount i) (by omega) hlen hok
    have hchk10 : hchk i = 10 := by
      have h144 : i ≠ 144 := fun h => hsk (Or.inr (Or.inl h))
      have h153 : i ≠ 153 := fun h => hsk (Or.inr (Or.inr (Or.inl h)))
      have h162 : i ≠ 162 := fun h => hsk (Or.inr (Or.inr (Or.inr (Or.inl h))))
      simp [hchk, hR, h144, h153, h162]
    refine ⟨v, Steps.of_eq (((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5)
      (by rw [hchk10, show hcost i = 343 by simp [hcost, hsk]]; try rfl)
      (by rw [hchk10, show hcostc i = 460 by simp [hcostc, hsk]]; try rfl),
      hpc5, hx9, ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5⟩, ?_, hfr5⟩
    intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

theorem ps_hor_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : (∀ i < 180, NarrAtSign s0 i (narrNodeOf p i))) :
    ∀ i, i ≤ 179 → ∀ u : MachineState, u.pc = pcP 10 → HorInvW s0 i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 38 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
        WbufZero v ∧ PsFrame s0 v := by
  intro i
  induction i with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc', _, hls, hwz, hfr⟩ := ps_hor_iter_w s0 hsp p hc hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc'
    exact ⟨v, hs, hpc', hls, hwz, hfr⟩
  | succ i ih =>
    intro hi u hpc hinv
    obtain ⟨w, hs1, hpc1, hx9, hls1, hwz1, hfr1⟩ := ps_hor_iter_w s0 hsp p hc hnarr (i + 1) hi u hpc hinv
    rw [if_pos (by omega)] at hpc1
    have hx9' : w.getReg .x9 = BitVec.ofNat 64 i := by rw [hx9]; exact bv_ofNat_add_neg1 (by omega)
    obtain ⟨v, hs2, hpc2, hls2, hwz2, hfr2⟩ := ih (by omega) w hpc1 ⟨hx9', hls1, hwz1, hfr1⟩
    exact ⟨v, Steps.of_eq (hs1.trans hs2) rfl rfl, hpc2, hls2, hwz2, hfr2⟩

set_option maxHeartbeats 800000 in
/-- Horner iteration `180` on the full slot-`39` node `x` (control only). -/
theorem ps_hor_iter180_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (x : Node) (hx : gcStrip x = narrNodeOf p 180) (hxn : NarrAt s0 180 x)
    (u : MachineState) (hpc : u.pc = pcP 10) (hinv : HorInvW s0 180 u) :
    ∃ v, Steps signImage u (hcost 180) (hcostc 180) v ∧ v.pc = pcP 10 ∧
      v.getReg .x9 = BitVec.ofNat 64 180 + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  obtain ⟨u0, hst0, hu0pc, hu0x9, hr0, hm0, hfr0⟩ := ps_hor_chk s0 hsp 180 (by norm_num) u hpc h9 hfr
  have hsk : ¬ (180 = 12 ∨ 180 = 144 ∨ 180 = 153 ∨ 180 = 162 ∨ 180 = 172) := by decide
  have hR : (180 : Nat) ≠ 12 := by decide
  have hnc : narrCarryLayer 180 = none := by decide
  rw [if_neg hsk] at hu0pc
  have hst1 := symRun_reloc psS20 psI20 (CodeAt.sub codeAt_ps 20 1 (by decide)) u0 hu0pc trivial
  set u1 := psS20.res.st.toState u0 (psS20.res.pc.eval u0 + (pcP 20 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP20 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM20 u0 _
  have hu1pc : u1.pc = pcP 21 := by simp only [hu1, SymState.toState_pc, psS20.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 21 0xf30ff0ef#32 0x1ff730#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 180 (by decide)
    (by simp only [hu1, SymState.toState_getReg, psS20.res, RegFile.get, E.eval, hu0x9]) x
    (hfr1.narr hsp (by decide) hxn)
  have hst3 := symRun_reloc psS22 psI22 (CodeAt.sub codeAt_ps 22 13 (by decide)) u2 hpc2 trivial
  set u3 := psS22.res.st.toState u2 (psS22.res.pc.eval u2 + (pcP 22 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP22 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM22 u2 _
  have hu3pc : u3.pc = pcP 35 := by simp only [hu3, SymState.toState_pc, psS22.res, E.eval]; decide
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 180 := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
  have hsh1 : (BitVec.ofNat 64 57).toNat % 64 = 57 := rfl
  have hsub : (64#64 : Word) - BitVec.ofNat 64 57 = BitVec.ofNat 64 (64 - 57) := by decide
  have hsh2 : (BitVec.ofNat 64 (64 - 57)).toNat % 64 = 64 - 57 := rfl
  have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (8 + hcount 180) 0) := by
    simp only [hu3, SymState.toState_getReg, psS22.res, RegFile.get, E.eval, hu2x9]
    rw [kindNb_180, h15, h16]
    simp only [BinOp.eval, hsh1, hsub, hsh2]
    rw [hiDigit_regs _ _ (Or.inl rfl), smallDigit_180 p hx]
  have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (8 + hcount 180) 0) := by
    rw [smallRadix_node (by decide) hR hnc]
    simp only [hu3, SymState.toState_getReg, psS22.res, RegFile.get, E.eval, hu2x9]
    rw [sltu13_eval 180 (by norm_num)]
    decide
  have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  have hhc := hcount_lt (i := 180) (by decide) hR hnc
  obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 35 0xef5ff0ef#32 0x1ffef4#21 rfl rfl
    (by decide) (by norm_num) u3 hu3pc hfr3 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (smallDigits_lt32 p hc (by omega)) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
    hrad hdig
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 180 := by rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hu2x9]
  have hst5 := symRun_reloc psS36 psI36 (CodeAt.sub codeAt_ps 36 2 (by decide)) u4 hpc4 trivial
  set v := psS36.res.st.toState u4 (psS36.res.pc.eval u4 + (pcP 36 - 0x1000#64)) with hv
  have hr5 : RegsPreserved [.x9] u4 v := SymState.regsPreserved psP36 u4 _
  have hm5 : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil psM36 u4 _
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := 8 + hcount 180) (by omega) hlen hok
  refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hst5))
      (by simp [hcost, hchk, psS20.res, psS22.res, psS36.res]) (by simp [hcostc, hchk, psS20.res, psS22.res, psS36.res]),
    ?_, ?_, ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5⟩, ?_,
    hfr4.step hsp (c := [.x9]) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
  · simp only [hv, SymState.toState_pc, psS36.res, E.eval, CmpOp.eval, BinOp.eval, hu4x9]; decide
  · simp only [hv, SymState.toState_getReg, psS36.res, RegFile.get, E.eval, BinOp.eval, hu4x9]
  · intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

theorem ps_q1_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : (∀ i < 180, NarrAtSign s0 i (narrNodeOf p i))) (x : Node) (hx : gcStrip x = narrNodeOf p 180) (hxn : NarrAt s0 180 x) (u : MachineState) (hpc : u.pc = pcP 9)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 60409 81001 v ∧ v.pc = pcP 38 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS9 psI9 (CodeAt.sub codeAt_ps 9 1 (by decide)) u hpc trivial
  set u0 := psS9.res.st.toState u (psS9.res.pc.eval u + (pcP 9 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP9 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM9 u _
  have hu0pc : u0.pc = pcP 10 := by simp only [hu0, SymState.toState_pc, psS9.res, E.eval]; decide
  have hz0 : ∀ j < 624, u0.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64 := fun j hj => by rw [hm0]; exact hz j hj
  have hinv0 : HorInvW s0 180 u0 :=
    ⟨by simp only [hu0, SymState.toState_getReg, psS9.res, RegFile.get, E.eval] <;> try rfl,
     ⟨List.replicate N_LIMBS 0, by simp [N_LIMBS], fun _ h => by rw [List.mem_replicate.mp h |>.2]; norm_num,
      limbsAt_zero hz0⟩,
     fun k hk => by
       have := hz0 (256 + k) (by omega)
       simpa only [wbufW, show 0x4800 + 8 * (256 + k) = 0x5000 + 8 * k by omega] using this,
     hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
  obtain ⟨w, hs0', hpcw, hx9w, hlsw, hwzw, hfrw⟩ := ps_hor_iter180_w s0 hsp p hc x hx hxn u0 hu0pc hinv0
  obtain ⟨v, hs, hpc', hls, hwz, hfr'⟩ := ps_hor_loop_w s0 hsp p hc hnarr 179 le_rfl w hpcw
    ⟨by rw [hx9w, bv_ofNat_add_neg1 (by omega)], hlsw, hwzw, hfrw⟩
  have h179 := hsum_179
  exact ⟨v, Steps.of_eq (hst0.trans (hs0'.trans hs)) (by simp only [psS9.res, h179.1, hcost, hchk]; decide)
    (by simp only [psS9.res, h179.2, hcostc, hchk]; decide), hpc', hls, hwz, hfr'⟩

/-! ### 2b. Phase 1b (Horner over the 4 carried `sq` digits), control only -/

def SqInvW (s0 : MachineState) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_sq_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : (∀ i < 180, NarrAtSign s0 i (narrNodeOf p i))) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 39) (hinv : SqInvW s0 l u) :
    ∃ v, Steps signImage u (sqcost l) (sqcostc l) v ∧ v.pc = (if 1 ≤ l then pcP 39 else pcP 56) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have htu := hfr.htParams hsp ht l hl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAB, hT, hRL⟩ := htu
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hobl : psS39.res.obligs u := by
    simp only [Result.obligs, psS39.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
    refine ⟨?_, ?_, ?_⟩
    · have hA := hp_off_toNat l 120 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hA]; omega)
    · have hA := hp_off_toNat l 112 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hA]; omega)
    · have hA := hp_off_toNat l 104 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hA]; omega)
  have hst0 := symRun_reloc psS39 psI39 (CodeAt.sub codeAt_ps 39 7 (by decide)) u hpc hobl
  set u0 := psS39.res.st.toState u (psS39.res.pc.eval u + (pcP 39 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x28, .x29] u u0 := SymState.regsPreserved psP39 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM39 u _
  have hu0pc : u0.pc = pcP 46 := by simp only [hu0, SymState.toState_pc, psS39.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    simp only [hu0, SymState.toState_getReg, psS39.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hp_off_addr l 104]; exact hAB
  have hu0t3 : u0.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := by
    simp only [hu0, SymState.toState_getReg, psS39.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hp_off_addr l 112]; exact hT
  have hu0t4 : u0.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
    simp only [hu0, SymState.toState_getReg, psS39.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hp_off_addr l 120]; exact hRL
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x28, .x29]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hab_lt : 141 + htAuthBase l < N_NARR := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hns := hnarr (141 + htAuthBase l) (by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide)
  unfold NarrAtSign at hns
  rw [narrCarryLayer_authBase l hl] at hns
  obtain ⟨a0, ha0M, ha0Strip, ha0Narr⟩ := hns
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 46 0xeccff0ef#32 0x1ff6cc#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (141 + htAuthBase l) hab_lt hu0a0 a0 (hfr0.narr hsp hab_lt ha0Narr)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1t3 : u1.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := by rw [hr1 .x28 (by decide), hu0t3]
  have hu1t4 : u1.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := by rw [hr1 .x29 (by decide), hu0t4]
  have hst2 := symRun_reloc psS47 psI47 (CodeAt.sub codeAt_ps 47 5 (by decide)) u1 hpc1 trivial
  set u2 := psS47.res.st.toState u1 (psS47.res.pc.eval u1 + (pcP 47 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x10, .x11] u1 u2 := SymState.regsPreserved psP47 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM47 u1 _
  have hfr2 := hfr1.step hsp (c := [.x5, .x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hrl_sh : (BitVec.ofNat 64 (htCarryRawBits l - 64)).toNat % 64 = htCarryRawBits l - 64 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hsq_eq : auth0Sq l a0 = (smallDigits p).getD (4 + l) 0 := by
    rw [← auth0Strip_sq ha0M, ha0Strip, smallDigits_getD_sq p hl]
    have e : narrNodeOf p (141 + htAuthBase l) = p.merkle ⟨htAuthBase l, by
        have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide⟩ := by
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [e]
  have hu2a1 : u2.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (4 + l) 0) := by
    simp only [hu2, SymState.toState_getReg, psS47.res, RegFile.get, E.eval, BinOp.eval, h15, hu1t3, hu1t4, hrl_sh]
    rw [carriedSq_regs l ha0M, hsq_eq]
  have hrad_mid : ∃ u3 k, Steps signImage u2 k k u3 ∧ k = (if l < 2 then 1 else 0) ∧ u3.pc = pcP 53 ∧
      u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (4 + l) 0) ∧
      u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (4 + l) 0) ∧
      u3.getReg .x9 = BitVec.ofNat 64 l ∧ (∀ a, u3.getMem a = u2.getMem a) ∧ PsFrame s0 u3 := by
    have hult2 : (BitVec.ofNat 64 l).ult 2#64 = decide (l < 2) := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (2#64 : Word).toNat = 2 from rfl]
    by_cases hl2 : l < 2
    · have hu2pc : u2.pc = pcP 52 := by
        simp only [hu2, SymState.toState_pc, psS47.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hult2, hl2,
          decide_true, ↓reduceIte]; decide
      have hst3 := symRun_reloc psS52 psI52 (CodeAt.sub codeAt_ps 52 1 (by decide)) u2 hu2pc trivial
      set u3 := psS52.res.st.toState u2 (psS52.res.pc.eval u2 + (pcP 52 - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved psP52 u2 _
      have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM52 u2 _
      refine ⟨u3, 1, Steps.of_eq hst3 rfl rfl, by simp [hl2],
        by simp only [hu3, SymState.toState_pc, psS52.res, E.eval]; decide,
        ?_, (hr3 .x11 (by decide)).trans hu2a1, (hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans hu1x9),
        hm3, hfr2.step hsp (c := [.x10]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
      rw [smallRadices_getD_sq hl]
      have : l = 0 ∨ l = 1 := by omega
      rcases this with rfl | rfl <;>
        (simp only [hu3, SymState.toState_getReg, psS52.res, RegFile.get, E.eval]; decide)
    · have hu2pc : u2.pc = pcP 53 := by
        simp only [hu2, SymState.toState_pc, psS47.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hult2, hl2,
          decide_false, ↓reduceIte]; decide
      refine ⟨u2, 0, Steps.refl _, by simp [hl2], hu2pc, ?_, hu2a1, (hr2 .x9 (by decide)).trans hu1x9,
        fun _ => rfl, hfr2⟩
      rw [smallRadices_getD_sq hl]
      have : l = 2 ∨ l = 3 := by omega
      rcases this with rfl | rfl <;>
        (simp only [hu2, SymState.toState_getReg, psS47.res, RegFile.get, E.eval]; decide)
  obtain ⟨u3, km, hst3, hkm, hu3pc, hu3a0, hu3a1, hu3x9, hm3, hfr3⟩ := hrad_mid
  obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 53 0xeadff0ef#32 0x1ffeac#21 rfl rfl
    (by decide) (by norm_num) u3 hu3pc hfr3 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (smallDigits_lt32 p hc (by omega)) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
    hu3a0 hu3a1
  have hst5 := symRun_reloc psS54 psI54 (CodeAt.sub codeAt_ps 54 2 (by decide)) u4 hpc4 trivial
  set v := psS54.res.st.toState u4 (psS54.res.pc.eval u4 + (pcP 54 - 0x1000#64)) with hv
  have hr5 : RegsPreserved [.x9] u4 v := SymState.regsPreserved psP54 u4 _
  have hm5 : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil psM54 u4 _
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 l := (hr4 .x9 (by decide)).trans hu3x9
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := 4 + l) (by omega) hlen hok
  refine ⟨v, Steps.of_eq (((((hst0.trans hs1).trans hst2).trans hst3).trans hs4).trans hst5)
    (by simp only [psS39.res, psS47.res, psS54.res, hkm, sqcost]; split_ifs <;> omega)
    (by simp only [psS39.res, psS47.res, psS54.res, hkm, sqcostc]; split_ifs <;> omega),
    ?_, ?_, ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5⟩, ?_,
    hfr4.step hsp (c := [.x9]) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
  · simp only [hv, SymState.toState_pc, psS54.res, E.eval, CmpOp.eval, BinOp.eval, hu4x9]
    by_cases h1 : 1 ≤ l
    · have hsub : BitVec.ofNat 64 l + 0xffffffffffffffff#64 = BitVec.ofNat 64 (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact bv_ofNat_add_neg1 (by omega)
      rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
    · have hl0 : l = 0 := by omega
      subst hl0; rw [if_neg h1]; decide
  · simp only [hv, SymState.toState_getReg, psS54.res, RegFile.get, E.eval, BinOp.eval, hu4x9]
  · intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

theorem ps_q1b_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : (∀ i < 180, NarrAtSign s0 i (narrNodeOf p i))) (ht : HtParamsTableAt s0) (u : MachineState) (hpc : u.pc = pcP 38)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1327 1795 v ∧ v.pc = pcP 56 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS38 psI38 (CodeAt.sub codeAt_ps 38 1 (by decide)) u hpc trivial
  set u0 := psS38.res.st.toState u (psS38.res.pc.eval u + (pcP 38 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP38 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM38 u _
  have hu0pc : u0.pc = pcP 39 := by simp only [hu0, SymState.toState_pc, psS38.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨ls, hlen, hok, hla⟩ := hls
  have hinv3 : SqInvW s0 3 u0 := ⟨by simp only [hu0, SymState.toState_getReg, psS38.res, RegFile.get, E.eval] <;> try rfl,
    ⟨ls, hlen, hok, LimbsAt.of_getMem' hla hm0⟩, fun k hk => by rw [hm0]; exact hwz k hk, hfr0⟩
  obtain ⟨u1, hs1, hpc1, hx1, hls1, hwz1, hfr1⟩ := ps_sq_iter_w s0 hsp p hc hnarr ht 3 (by norm_num) u0 hu0pc hinv3
  rw [if_pos (by norm_num)] at hpc1
  obtain ⟨u2, hs2, hpc2, hx2, hls2, hwz2, hfr2⟩ := ps_sq_iter_w s0 hsp p hc hnarr ht 2 (by norm_num) u1 hpc1
    ⟨by rw [hx1]; decide, hls1, hwz1, hfr1⟩
  rw [if_pos (by norm_num)] at hpc2
  obtain ⟨u3, hs3, hpc3, hx3, hls3, hwz3, hfr3⟩ := ps_sq_iter_w s0 hsp p hc hnarr ht 1 (by norm_num) u2 hpc2
    ⟨by rw [hx2]; decide, hls2, hwz2, hfr2⟩
  rw [if_pos (by norm_num)] at hpc3
  obtain ⟨v, hs4, hpc4, _, hls4, hwz4, hfr4⟩ := ps_sq_iter_w s0 hsp p hc hnarr ht 0 (by norm_num) u3 hpc3
    ⟨by rw [hx3]; decide, hls3, hwz3, hfr3⟩
  rw [if_neg (by norm_num)] at hpc4
  exact ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hs2).trans hs3).trans hs4) rfl rfl, hpc4, hls4, hwz4, hfr4⟩

/-! ### 3. Phase 2 (Horner over counters), control only -/

def CtrInvW (s0 : MachineState) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_ctr_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s0) (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 57)
    (hinv : CtrInvW s0 l u) :
    ∃ v, Steps signImage u 321 435 v ∧ v.pc = (if 1 ≤ l then pcP 57 else pcP 70) ∧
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
  have hobl : psS57.res.obligs u := by
    simp only [Result.obligs, psS57.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7, h3]
    rw [ctr_addr, hA7]
    exact ⟨accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega),
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst0 := symRun_reloc psS57 psI57 (CodeAt.sub codeAt_ps 57 10 (by decide)) u hpc hobl
  set u0 := psS57.res.st.toState u (psS57.res.pc.eval u + (pcP 57 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved psP57 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM57 u _
  have hu0pc : u0.pc = pcP 67 := by simp only [hu0, SymState.toState_pc, psS57.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr' l, hp6, smallRadices_getD_lo hl]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 67 0xe75ff0ef#32 0x1ffe74#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (smallDigits_lt32 p hc (by omega)) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc psS68 psI68 (CodeAt.sub codeAt_ps 68 2 (by decide)) u1 hpc1 trivial
  set v := psS68.res.st.toState u1 (psS68.res.pc.eval u1 + (pcP 68 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP68 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM68 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := l) (by omega) hlen hok
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2⟩, ?_,
    hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS68.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · have hsub : BitVec.ofNat 64 l + 0xffffffffffffffff#64 = BitVec.ofNat 64 (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact bv_ofNat_add_neg1 (by omega)
      rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
    · have hl0 : l = 0 := by omega
      subst hl0; rw [if_neg h1]; decide
  · simp only [hv, SymState.toState_getReg, psS68.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk
    rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk

theorem ps_q2_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (u : MachineState) (hpc : u.pc = pcP 56)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1285 1741 v ∧ v.pc = pcP 70 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS56 psI56 (CodeAt.sub codeAt_ps 56 1 (by decide)) u hpc trivial
  set u0 := psS56.res.st.toState u (psS56.res.pc.eval u + (pcP 56 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP56 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM56 u _
  have hu0pc : u0.pc = pcP 57 := by simp only [hu0, SymState.toState_pc, psS56.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨ls, hlen, hok, hla⟩ := hls
  have hinv3 : CtrInvW s0 3 u0 := ⟨by simp only [hu0, SymState.toState_getReg, psS56.res, RegFile.get, E.eval] <;> try rfl,
    ⟨ls, hlen, hok, LimbsAt.of_getMem' hla hm0⟩, fun k hk => by rw [hm0]; exact hwz k hk, hfr0⟩
  obtain ⟨u1, hs1, hpc1, hx1, hls1, hwz1, hfr1⟩ := ps_ctr_iter_w s0 hsp p hc hctrs ht 3 (by norm_num) u0 hu0pc hinv3
  rw [if_pos (by norm_num)] at hpc1
  obtain ⟨u2, hs2, hpc2, hx2, hls2, hwz2, hfr2⟩ := ps_ctr_iter_w s0 hsp p hc hctrs ht 2 (by norm_num) u1 hpc1
    ⟨by rw [hx1]; decide, hls1, hwz1, hfr1⟩
  rw [if_pos (by norm_num)] at hpc2
  obtain ⟨u3, hs3, hpc3, hx3, hls3, hwz3, hfr3⟩ := ps_ctr_iter_w s0 hsp p hc hctrs ht 1 (by norm_num) u2 hpc2
    ⟨by rw [hx2]; decide, hls2, hwz2, hfr2⟩
  rw [if_pos (by norm_num)] at hpc3
  obtain ⟨v, hs4, hpc4, _, hls4, hwz4, hfr4⟩ := ps_ctr_iter_w s0 hsp p hc hctrs ht 0 (by norm_num) u3 hpc3
    ⟨by rw [hx3]; decide, hls3, hwz3, hfr3⟩
  rw [if_neg (by norm_num)] at hpc4
  exact ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hs2).trans hs3).trans hs4) rfl rfl, hpc4, hls4, hwz4, hfr4⟩

/-! ### 4. Phase 3 (limb copy), control only -/

theorem ps_q3_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcP 70)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 229 229 v ∧ v.pc = pcP 83 ∧
      v.getReg .x9 = 0#64 ∧ v.getReg .x18 = BitVec.ofNat 64 1184 ∧ v.getReg .x19 = BitVec.ofNat 64 180 ∧
      PsFrame s0 v := by
  have hst0 := symRun_reloc psS70 psI70 (CodeAt.sub codeAt_ps 70 4 (by decide)) u hpc trivial
  set u0 := psS70.res.st.toState u (psS70.res.pc.eval u + (pcP 70 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP70 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM70 u _
  have hu0pc : u0.pc = pcP 74 := by simp only [hu0, SymState.toState_pc, psS70.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS70.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS70.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS70.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, _, _, hfr1⟩⟩ := ps_lcp_loop s0 hsp ls hok 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc psS80 psI80 (CodeAt.sub codeAt_ps 80 3 (by decide)) u1 hpc1 trivial
  set v := psS80.res.st.toState u1 (psS80.res.pc.eval u1 + (pcP 80 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x18, .x19] u1 v := SymState.regsPreserved psP80 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM80 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl,
    by simp only [hv, SymState.toState_pc, psS80.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, psS80.res, RegFile.get, E.eval] <;> try rfl,
    by simp only [hv, SymState.toState_getReg, psS80.res, RegFile.get, E.eval] <;> try rfl,
    by simp only [hv, SymState.toState_getReg, psS80.res, RegFile.get, E.eval] <;> try rfl,
    hfr1.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩

/-! ### 5. Phase 4 (raw-bit walk), control only -/

def PWalkInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 180 ∧ PsFrame s0 u

theorem ps_walk_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : (∀ i < 180, NarrAtSign s0 i (narrNodeOf p i)))
    (i : Nat) (hi : i < 180) (u : MachineState) (hpc : u.pc = pcP 83) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 180 then pcP 83 else pcP 116) ∧
      PWalkInvW s0 (i + 1) v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  obtain ⟨nd, hndN, _⟩ := sign_node_raw s0 p hnarr hi
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hp1 := wirePos_succ (show i < 181 by omega)
  have hnbB := wireNb_bounds (show i < 181 by omega)
  have hw_def : wireW i = 64 + wireNb i := rfl
  have hst0 := symRun_reloc psS83 psI83 (CodeAt.sub codeAt_ps 83 1 (by decide)) u hpc trivial
  set u0 := psS83.res.st.toState u (psS83.res.pc.eval u + (pcP 83 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP83 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM83 u _
  have hu0pc : u0.pc = pcP 84 := by simp only [hu0, SymState.toState_pc, psS83.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 84 0xe34ff0ef#32 0x1ff634#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS83.res, RegFile.get, E.eval, h9]) nd
    (hfr0.narr hsp (by unfold N_NARR; omega) hndN)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc psS85 psI85 (CodeAt.sub codeAt_ps 85 3 (by decide)) u1 hpc1 trivial
  set u2 := psS85.res.st.toState u1 (psS85.res.pc.eval u1 + (pcP 85 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP85 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM85 u1 _
  have hu2pc : u2.pc = pcP 88 := by simp only [hu2, SymState.toState_pc, psS85.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, _, hr3, hfr3⟩ := ps_call_putbits s0 hsp 88 0xe51ff0ef#32 0x1ffe50#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 nd) (by omega) (by norm_num) le_rfl
    (by simp only [hu2, SymState.toState_getReg, psS85.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS85.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, psS85.res, RegFile.get, E.eval, h14])
  have hu3r : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u1 u3 :=
    (RegsPreserved.sigCat hr2 hr3).mono (by decide)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by rw [hu3r .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu3x15 : u3.getReg .x15 = nodeLo1 nd := by rw [hu3r .x15 (by decide), h15]
  have hu3x18 : u3.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by rw [hu3r .x18 (by decide), hu1x18]
  have hu3x19 : u3.getReg .x19 = BitVec.ofNat 64 180 := by
    rw [hu3r .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]
  obtain ⟨u4, hs4, hpc4, hu4x11, hr4, hm4, hfr4⟩ := ps_walk_nb s0 hsp i hi u3 hpc3 hu3x9 hfr3
  have hst5 := symRun_reloc psS109 psI109 (CodeAt.sub codeAt_ps 109 2 (by decide)) u4 hpc4 trivial
  set u5 := psS109.res.st.toState u4 (psS109.res.pc.eval u4 + (pcP 109 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10, .x12] u4 u5 := SymState.regsPreserved psP109 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil psM109 u4 _
  have hu5pc : u5.pc = pcP 111 := by simp only [hu5, SymState.toState_pc, psS109.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x10, .x12]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  have hu4x18 : u4.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr4 .x18 (by decide)).trans hu3x18
  have hu4x15 : u4.getReg .x15 = nodeLo1 nd := (hr4 .x15 (by decide)).trans hu3x15
  obtain ⟨u6, hs6, hpc6, _, hr6, hfr6⟩ := ps_call_putbits s0 hsp 111 0xdf5ff0ef#32 0x1ffdf4#21 rfl rfl
    (by decide) (by norm_num) u5 hu5pc hfr5 (wirePos i + 64) (wireNb i) (nodeLo1 nd) (by omega) hnbB.1 hnbB.2
    (by simp only [hu5, SymState.toState_getReg, psS109.res, RegFile.get, E.eval, BinOp.eval, hu4x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    ((hr5 .x11 (by decide)).trans hu4x11)
    (by simp only [hu5, SymState.toState_getReg, psS109.res, RegFile.get, E.eval, hu4x15])
  have hst7 := symRun_reloc psS112 psI112 (CodeAt.sub codeAt_ps 112 4 (by decide)) u6 hpc6 trivial
  set v := psS112.res.st.toState u6 (psS112.res.pc.eval u6 + (pcP 112 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x9, .x18] u6 v := SymState.regsPreserved psP112 u6 _
  have hm7 : ∀ a, v.getMem a = u6.getMem a := SymState.memEq_of_nil psM112 u6 _
  have hu6x9 : u6.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hu3x9]
  have hu6x11 : u6.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hu4x11]
  have hu6x18 : u6.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr6 .x18 (by decide), hr5 .x18 (by decide), hu4x18]
  have hu6x19 : u6.getReg .x19 = BitVec.ofNat 64 180 := by
    rw [hr6 .x19 (by decide), hr5 .x19 (by decide), hr4 .x19 (by decide), hu3x19]
  refine ⟨v, Steps.of_eq (((((((hst0.trans hs1).trans hst2).trans hs3).trans hs4).trans hst5).trans hs6).trans hst7)
    (by simp only [psS83.res, psS85.res, psS109.res, psS112.res, pwcost]; omega)
    (by simp only [psS83.res, psS85.res, psS109.res, psS112.res, pwcost]; omega),
    ?_, ?_, ?_, (hr7 .x19 (by decide)).trans hu6x19,
    hfr6.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩
  · simp only [hv, SymState.toState_pc, psS112.res, E.eval, CmpOp.eval, BinOp.eval, hu6x9, hu6x19]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 180
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, psS112.res, RegFile.get, E.eval, BinOp.eval, hu6x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · simp only [hv, SymState.toState_getReg, psS112.res, RegFile.get, E.eval, BinOp.eval, hu6x18, hu6x11]
    rw [bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add,
        show wirePos i + wireNb i + 64 = wirePos (i + 1) by omega]

theorem ps_walk_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : (∀ i < 180, NarrAtSign s0 i (narrNodeOf p i))) :
    ∀ m k, k + m = 180 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 83 → PWalkInvW s0 k u →
      ∃ v, Steps signImage u (pwsum k m) (pwsum k m) v ∧ v.pc = pcP 116 ∧ PWalkInvW s0 180 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_walk_iter_w s0 hsp p hnarr k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 180 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, Steps.of_eq hs1 (by simp [pwsum]) (by simp [pwsum]), hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by simp [pwsum]) (by simp [pwsum]), hpc2, hinv2⟩

/-! ### 6. Phase 5 (byte copy + epilogue + `ret`), control only -/

set_option maxHeartbeats 800000 in
/-- `j sf180` (word `116`) and `sf180` (control only): field `180` from the full node `x`, back at word `117` with
    `t0 = WBUF`. -/
theorem ps_f180_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (x : Node) (hxn : NarrAt s0 180 x)
    (u : MachineState) (hpc : u.pc = pcP 116) (hinv : PWalkInvW s0 180 u) :
    ∃ v, Steps signImage u 60 60 v ∧ v.pc = pcP 117 ∧ v.getReg .x5 = BitVec.ofNat 64 0x5000 ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  have hst0 := symRun_reloc psS116 psI116 (CodeAt.sub codeAt_ps 116 1 (by decide)) u hpc trivial
  set u0 := psS116.res.st.toState u (psS116.res.pc.eval u + (pcP 116 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved psP116 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM116 u _
  have hu0pc : u0.pc = pcF 0 := by simp only [hu0, SymState.toState_pc, psS116.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hst1 := symRun_reloc sfS0 sfI0 (CodeAt.sub codeAt_sf 0 1 (by decide)) u0 hu0pc trivial
  set u1 := sfS0.res.st.toState u0 (sfS0.res.pc.eval u0 + (pcF 0 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved sfP0 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil sfM0 u0 _
  have hu1pc : u1.pc = pcF 1 := by simp only [hu1, SymState.toState_pc, sfS0.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := sf_call_rsn s0 hsp 1 0x910ff0ef#32 0x1ff110#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 180 (by decide)
    (by simp only [hu1, SymState.toState_getReg, sfS0.res, RegFile.get, E.eval] <;> try rfl) x
    (hfr1.narr hsp (by decide) hxn)
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos 180) := by
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst3 := symRun_reloc sfS2 sfI2 (CodeAt.sub codeAt_sf 2 3 (by decide)) u2 hpc2 trivial
  set u3 := sfS2.res.st.toState u2 (sfS2.res.pc.eval u2 + (pcF 2 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x10, .x11, .x12] u2 u3 := SymState.regsPreserved sfP2 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil sfM2 u2 _
  have hu3pc : u3.pc = pcF 5 := by simp only [hu3, SymState.toState_pc, sfS2.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  obtain ⟨u4, hs4, hpc4, _, hr4, hfr4⟩ := sf_call_putbits s0 hsp 5 0x92dff0ef#32 0x1ff92c#21 rfl rfl
    (by decide) (by norm_num) u3 hu3pc hfr3 (wirePos 180) 48 (nodeLo0 x >>> 16) (by decide) (by norm_num) (by norm_num)
    (by simp only [hu3, SymState.toState_getReg, sfS2.res, RegFile.get, E.eval, hu2x18])
    (by simp only [hu3, SymState.toState_getReg, sfS2.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu3, SymState.toState_getReg, sfS2.res, RegFile.get, E.eval, BinOp.eval, h14] <;> rfl)
  have hu4r : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u2 u4 :=
    (RegsPreserved.sigCat hr3 hr4).mono (by decide)
  have hu4x15 : u4.getReg .x15 = nodeLo1 x := by rw [hu4r .x15 (by decide), h15]
  have hu4x18 : u4.getReg .x18 = BitVec.ofNat 64 (wirePos 180) := by rw [hu4r .x18 (by decide), hu2x18]
  have hst5 := symRun_reloc sfS6 sfI6 (CodeAt.sub codeAt_sf 6 3 (by decide)) u4 hpc4 trivial
  set u5 := sfS6.res.st.toState u4 (sfS6.res.pc.eval u4 + (pcF 6 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10, .x11, .x12] u4 u5 := SymState.regsPreserved sfP6 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil sfM6 u4 _
  have hu5pc : u5.pc = pcF 9 := by simp only [hu5, SymState.toState_pc, sfS6.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  obtain ⟨u6, hs6, hpc6, _, hr6, hfr6⟩ := sf_call_putbits s0 hsp 9 0x91dff0ef#32 0x1ff91c#21 rfl rfl
    (by decide) (by norm_num) u5 hu5pc hfr5 (wirePos 180 + 48) 57 (nodeLo1 x) (by decide) (by norm_num) (by norm_num)
    (by simp only [hu5, SymState.toState_getReg, sfS6.res, RegFile.get, E.eval, BinOp.eval, hu4x18]
        rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add])
    (by simp only [hu5, SymState.toState_getReg, sfS6.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu5, SymState.toState_getReg, sfS6.res, RegFile.get, E.eval, hu4x15])
  have hst7 := symRun_reloc sfS10 sfI10 (CodeAt.sub codeAt_sf 10 2 (by decide)) u6 hpc6 trivial
  set v := sfS10.res.st.toState u6 (sfS10.res.pc.eval u6 + (pcF 10 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x5] u6 v := SymState.regsPreserved sfP10 u6 _
  have hm7 : ∀ a, v.getMem a = u6.getMem a := SymState.memEq_of_nil sfM10 u6 _
  exact ⟨v, Steps.of_eq (((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hst5).trans hs6).trans hst7)
      (by simp only [psS116.res, sfS0.res, sfS2.res, sfS6.res, sfS10.res])
      (by simp only [psS116.res, sfS0.res, sfS2.res, sfS6.res, sfS10.res]),
    by simp only [hv, SymState.toState_pc, sfS10.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, sfS10.res, RegFile.get, E.eval] <;> rfl,
    hfr6.step hsp (c := [.x5]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩

theorem ps_q5_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcP 117)
    (hx5 : u.getReg .x5 = BitVec.ofNat 64 0x5000) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17346 17346 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 := by
  have h16 := spP_toNat hsp
  have ⟨hal, hlo, hhi⟩ := hsp
  have hst0 := symRun_reloc psS117 psI117 (CodeAt.sub codeAt_ps 117 3 (by decide)) u hpc trivial
  set u0 := psS117.res.st.toState u (psS117.res.pc.eval u + (pcP 117 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6, .x7] u u0 := SymState.regsPreserved psP117 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM117 u _
  have hu0pc : u0.pc = pcP 120 := by simp only [hu0, SymState.toState_pc, psS117.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step hsp (c := [.x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · rw [hr0 .x5 (by decide), hx5]
    · simp only [hu0, SymState.toState_getReg, psS117.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS117.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, _, _, hfr1⟩⟩ := ps_cp_loop s0 u hsp 2890 0 rfl (by norm_num) u0 hu0pc hinv0
  have hobl : psS126.res.obligs u1 := by
    simp only [Result.obligs, psS126.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr1.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS126 psI126 (CodeAt.sub codeAt_ps 126 2 (by decide)) u1 hpc1 hobl
  set w := psS126.res.st.toState u1 (psS126.res.pc.eval u1 + (pcP 126 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 128 := by simp only [hw, SymState.toState_pc, psS126.res, E.eval]; decide
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS126.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hret := Steps.of_ret codeAt_ps 128 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

/-! ### 7. `pack_sig` and the final phase halt on any wire nodes -/

theorem packSig_halts (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : ∀ i < 180, NarrAtSign s i (narrNodeOf p i)) (x : Node) (hx : gcStrip x = narrNodeOf p 180)
    (hxn : NarrAt s 180 x) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 := by
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1_w s hsp p hc hnarr x hx hxn t0 hpc0 hz0 hfr0
  obtain ⟨t1b, hs1b, hpc1b, hls1b, hwz1b, hfr1b⟩ := ps_q1b_w s hsp p hc hnarr ht t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla⟩, hwz, hfr2⟩ := ps_q2_w s hsp p hc hctrs ht t1b hpc1b hls1b hwz1b hfr1b
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hfr3⟩ := ps_q3_w s hsp t2 hpc2 ls hlen hok hla hwz hfr2
  obtain ⟨t4, hs4, hpc4, hinv4⟩ := ps_walk_loop_w s hsp p hnarr 180 0 rfl (by norm_num) t3 hpc3
    ⟨h9, h18, h19, hfr3⟩
  rw [pwsum_walk] at hs4
  obtain ⟨t5, hs5, hpc5, hx5, hfr5⟩ := ps_f180_w s hsp x hxn t4 hpc4 hinv4
  obtain ⟨t, hs6, hpc6⟩ := ps_q5_w s hsp t5 hpc5 hx5 hfr5
  exact ⟨t, Steps.of_eq ((((((hs0.trans hs1).trans hs1b).trans hs2).trans hs3).trans hs4 |>.trans hs5).trans hs6)
    rfl rfl, hpc6⟩

/-- `call pack_sig` + `li t0, 1; li a0, 0` reach the halting `ecall` from `0x14b4` for ANY wire nodes in `NARR`
    (carried `auth[l][0]` slots storing `InMerkle` pre-strip nodes, counters in range), after exactly
    `FINAL_STEPS` steps / `FINAL_CYCLES` cycles. -/
theorem final_halts (s : MachineState) (hpc : s.pc = 0x14b4#64) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SIGN_SEL_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 := by
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x14b8#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f289 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x14b8#64).setPC AutoLayout.SG_PC_pack_sig with hs1
  have hm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp1 : SpOK (s1.getReg .x2) := by
    have e : s1.getReg .x2 = s.getReg .x2 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)
    rw [e, hsp]; exact spOK_SEL_BASE
  have hnarr1 : NarrSigAtSign s1 p := fun i hi => by
    have h := hnarr i hi
    unfold NarrAtSign at h ⊢
    cases hnc : narrCarryLayer i with
    | none =>
      rw [hnc] at h
      obtain ⟨e0, e8, e16⟩ := h
      exact ⟨(hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
    | some l =>
      rw [hnc] at h
      obtain ⟨a0, hM, hS, e0, e8, e16⟩ := h
      exact ⟨a0, hM, hS, (hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
  have hctrs1 : ∀ l : Fin D_LAYERS, s1.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l) := fun l =>
    (hm1 _).trans (hctrs l)
  have ht1 : HtParamsTableAt s1 := htParams_of_getMem ht (fun a _ _ => hm1 a)
  obtain ⟨hn, hxn, hx⟩ := narrSig_gcStrip hnarr1
  obtain ⟨t1, hst1, hpc1⟩ := packSig_halts s1 rfl (gcStripSig p) hc hn _ hx hxn hctrs1 ht1 hsp1
  have hpc1' : t1.pc = 0x14b8#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hst2 := symRun_reloc fSymRet fIndepRet codeAt_f290 t1 hpc1' trivial
  set t := fSymRet.res.st.toState t1 (fSymRet.res.pc.eval t1 + (0x14b8#64 - 0x1000#64)) with ht_def
  refine ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, ?_, ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_f292 0 _ rfl _ (by simp only [t, SymState.toState_pc, fSymRet.res, E.eval]; decide),
      decode_ecall]
  · simp [t, fSymRet.res, RegFile.get, E.eval]
  · simp [t, fSymRet.res, RegFile.get, E.eval]

end ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
