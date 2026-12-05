import ShrincsGolfCandidate.Bgs4.Machine.SignFinal

/-!
# `S = 2,887 B` signer: `pack_sig` halts on ANY wire nodes (`SignPackGen.lean`, SIGN-CAP)

`SigPack.packSig_spec` needs `Encodable p` because its Horner invariants track the exact `SMALL` value. The
lockstep simulation is pathwise, so the final phase must also be shown to halt (in the same number of steps) when
the `NARR` nodes are arbitrary 129-bit values (with carried `auth[l][0]` & `auth[3][8]` slots storing `InMerkle`
pre-strip nodes). This file re-runs the `pack_sig` phases with control-flow-only invariants (`LimbsOK`,
`WbufZero`, `PsFrame`) so `final_halts` gives the halting `ecall` after exactly `FINAL_STEPS` steps /
`FINAL_CYCLES` cycles; with `Steps.det`, `final_spec` supplies the buffer whenever `Encodable` holds.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignPackGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Machine.SignBgsTree
open ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SignSigMem
open ShrincsGolfCandidate.Bgs4.Machine.SignSigCodec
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
    (h1 : Steps image s k c t) (h2 : Steps image s k c' t') : t = t' ∧ c = c' := by
  induction h1 generalizing t' c' with
  | refl =>
    cases h2; exact ⟨rfl, rfl⟩
  | step hfetch hstep hrest ih =>
    cases h2 with
    | step hfetch' hstep' hrest' =>
      rw [hfetch] at hfetch'; cases hfetch'
      rw [hstep] at hstep'; cases hstep'
      obtain ⟨rfl, rfl⟩ := ih hrest'
      exact ⟨rfl, rfl⟩

/-! ### 1. Digit bounds without `Encodable` -/

/-- Counters in range (the only value fact the control flow needs). -/
def CtrsOK (p : ParsedSig) : Prop := ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val

theorem node_div_lt (x : Node) (k : Nat) (hk : 97 ≤ k) : x.toNat / 2 ^ k < 2 ^ 32 := by
  apply Nat.div_lt_of_lt_mul
  calc x.toNat < 2 ^ 129 := x.isLt
    _ ≤ 2 ^ k * 2 ^ 32 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem smallDigits_lt32 (p : ParsedSig) (hc : CtrsOK p) {d : Nat} (hd : d < 184) :
    (smallDigits p).getD d 0 < 2 ^ 32 := by
  rw [smallDigits_getD p hd]
  unfold smallDigitAt
  split_ifs with h0 hsq hsq38 h1 h2
  · have := hc ⟨d, h0⟩; have := htMaxCtr_le d; dsimp only at *; omega
  · dsimp only; split_ifs
    · exact node_div_lt _ (htCarryRawBits (d - 4)) (by
        have : d - 4 = 0 ∨ d - 4 = 1 ∨ d - 4 = 2 ∨ d - 4 = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> decide)
    · norm_num
  · exact node_div_lt _ HMSG_CARRY_RAW_BITS (by decide)
  · exact node_div_lt _ 121 (by norm_num)
  · exact node_div_lt _ 122 (by norm_num)
  · dsimp only; split_ifs
    · exact node_div_lt _ 121 (by norm_num)
    · norm_num

theorem horner_step_w (p : ParsedSig) (hc : CtrsOK p) {d : Nat} (hd : d < 184) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) :
    (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 := by
  have hrD : smallRadices.getD d 0 ≤ 2 ^ 32 := le_trans (smallRadices_getD_le hd) (by norm_num)
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hrD hok (smallDigits_lt32 p hc hd)
  exact ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok'⟩

/-! ### 2. Phase 1 (Horner over non-carried node hi digits `179..0`), control only -/

def HorInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_hor_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) (i : Nat) (hi : i ≤ 179) (u : MachineState) (hpc : u.pc = pcP 3)
    (hinv : HorInvW s0 i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 3 else pcP 31) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  obtain ⟨u0, hst0, hu0pc, hu0x9, hr0, hm0, hfr0⟩ := ps_hor_chk s0 hsp i hi u hpc h9 hfr
  have htail : ∀ w : MachineState, w.pc = pcP 29 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 3 else pcP 31) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
    have hst := symRun_reloc psS29 psI29 (CodeAt.sub codeAt_ps 29 2 (by decide)) w hwpc trivial
    set v := psS29.res.st.toState w (psS29.res.pc.eval w + (pcP 29 - 0x1000#64)) with hv
    have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP29 w _
    have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM29 w _
    refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    · simp only [hv, SymState.toState_pc, psS29.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
      by_cases h1 : 1 ≤ i
      · have hsub : BitVec.ofNat 64 i + 0xffffffffffffffff#64 = BitVec.ofNat 64 (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega]
          exact bv_ofNat_add_neg1 (by omega)
        rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
        simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
      · have hi0 : i = 0 := by omega
        subst hi0; rw [if_neg h1]; decide
    · simp only [hv, SymState.toState_getReg, psS29.res, RegFile.get, E.eval, BinOp.eval, hw9]
  by_cases hsk : i = 12 ∨ i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172
  · rw [if_pos hsk] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by simp [hcost, hsk]) (by simp [hcostc, hsk]), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' hla (fun a => (hm1 a).trans (hm0 a))⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
  · rw [if_neg hsk] at hu0pc
    have hi' : i < 181 := by omega
    have hR : i ≠ 12 := fun h => hsk (Or.inl h)
    have h180 : i ≠ 180 := by omega
    have hnc : narrCarryLayer i = none := by
      unfold narrCarryLayer
      by_cases h141 : i < 141
      · rw [if_pos h141]
      · rw [if_neg h141]; unfold merkleCarryLayer; split <;> first | omega | rfl
    have hni : NarrAt s0 i (narrNodeOf p i) := by
      have hns := hnarr i (by unfold N_NARR; omega)
      unfold NarrAtSign at hns; rwa [hnc, if_neg h180] at hns
    have hst1 := symRun_reloc psS13 psI13 (CodeAt.sub codeAt_ps 13 1 (by decide)) u0 hu0pc trivial
    set u1 := psS13.res.st.toState u0 (psS13.res.pc.eval u0 + (pcP 13 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP13 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM13 u0 _
    have hu1pc : u1.pc = pcP 14 := by simp only [hu1, SymState.toState_pc, psS13.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 14 0xf14ff0ef#32 0x1ff714#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS13.res, RegFile.get, E.eval, hu0x9]) (narrNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) hni)
    have hst3 := symRun_reloc psS15 psI15 (CodeAt.sub codeAt_ps 15 13 (by decide)) u2 hpc2 trivial
    set u3 := psS15.res.st.toState u2 (psS15.res.pc.eval u2 + (pcP 15 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP15 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM15 u2 _
    have hu3pc : u3.pc = pcP 28 := by simp only [hu3, SymState.toState_pc, psS15.res, E.eval]; decide
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    have hnb := wireNb_nonCarried (by omega) hR hnc
    have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
    have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (9 + hcount i) 0) := by
      simp only [hu3, SymState.toState_getReg, psS15.res, RegFile.get, E.eval, hu2x9]
      rw [kindNb_eval i (by omega) hR hnc h180, h15, h16]
      simp only [BinOp.eval, hsh1, hsub, hsh2]
      rw [hiDigit_regs _ _ hnb, smallDigit_node p (by omega) hR hnc]
    have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (9 + hcount i) 0) := by
      rw [smallRadix_node (by omega) hR hnc]
      simp only [hu3, SymState.toState_getReg, psS15.res, RegFile.get, E.eval, hu2x9]
      rw [sltu13_eval i (by omega)]
      by_cases h13 : i < 13
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, ↓reduceIte]; decide
    have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
    have hcntB : hcount i < 175 := hcount_lt (by omega) hR hnc
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 28 0xf19ff0ef#32 0x1fff18#21 rfl rfl
      (by decide) (by norm_num) u3 hu3pc hfr3 _ _
      (le_trans (smallRadices_getD_le (by omega)) (by norm_num)) (smallDigits_lt32 p hc (by omega)) ls hlen hok
      (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
      hrad hdig
    have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hu2x9]
    obtain ⟨v, hs5, hpc5, hx9, hm5, hfr5⟩ := htail u4 hpc4 hu4x9 hfr4
    obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := 9 + hcount i) (by omega) hlen hok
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
    rw [hm5, hm4 _ (Or.inl (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

theorem ps_hor_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) :
    ∀ i, i ≤ 179 → ∀ u : MachineState, u.pc = pcP 3 → HorInvW s0 i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 31 ∧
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

theorem ps_q1_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) (u : MachineState) (hpc : u.pc = pcP 2)
    (hz : PackScratchZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 60066 80541 v ∧ v.pc = pcP 31 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS2 psI2 (CodeAt.sub codeAt_ps 2 1 (by decide)) u hpc trivial
  set u0 := psS2.res.st.toState u (psS2.res.pc.eval u + (pcP 2 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP2 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM2 u _
  have hu0pc : u0.pc = pcP 3 := by simp only [hu0, SymState.toState_pc, psS2.res, E.eval]; decide
  have hz0 := hz.of_getMem hm0
  have hinv0 : HorInvW s0 179 u0 :=
    ⟨by simp only [hu0, SymState.toState_getReg, psS2.res, RegFile.get, E.eval] <;> try rfl,
     ⟨List.replicate N_LIMBS 0, by simp [N_LIMBS], fun _ h => by rw [List.mem_replicate.mp h |>.2]; norm_num,
      limbsAt_zero hz0.1⟩,
     fun k hk => hz0.2 k hk,
     hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
  obtain ⟨v, hs, hpc', hls, hwz, hfr'⟩ := ps_hor_loop_w s0 hsp p hc hnarr 179 le_rfl u0 hu0pc hinv0
  have h179 := hsum_179
  exact ⟨v, Steps.of_eq (hst0.trans hs) (by simp only [psS2.res, h179.1]) (by simp only [psS2.res, h179.2]),
    hpc', hls, hwz, hfr'⟩

/-! ### 2a. Phase 1a (`auth[3][8]` `sq38` digit, `323` / `440`), control only -/

theorem ps_q1a_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) (u : MachineState) (hpc : u.pc = pcP 31)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 323 440 v ∧ v.pc = pcP 39 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨ls, hlen, hok, hla⟩ := hls
  have hst0 := symRun_reloc psS31 psI31 (CodeAt.sub codeAt_ps 31 1 (by decide)) u hpc trivial
  set u0 := psS31.res.st.toState u (psS31.res.pc.eval u + (pcP 31 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP31 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM31 u _
  have hu0pc : u0.pc = pcP 32 := by simp only [hu0, SymState.toState_pc, psS31.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 180 := by
    simp only [hu0, SymState.toState_getReg, psS31.res, RegFile.get, E.eval]
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hns := hnarr 180 (by decide)
  unfold NarrAtSign at hns
  have hnc180 : narrCarryLayer 180 = none := by decide
  rw [hnc180, if_pos rfl] at hns
  obtain ⟨a38, ha38M, ha38S, ha38N⟩ := hns
  obtain ⟨u1, hs1, hpc1, _, h15, _, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 32 0xeccff0ef#32 0x1ff6cc#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 180 (by decide) hu0a0 a38 (hfr0.narr hsp (by decide) ha38N)
  have hst2 := symRun_reloc psS33 psI33 (CodeAt.sub codeAt_ps 33 5 (by decide)) u1 hpc1 trivial
  set u2 := psS33.res.st.toState u1 (psS33.res.pc.eval u1 + (pcP 33 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x28] u1 u2 := SymState.regsPreserved psP33 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM33 u1 _
  have hu2pc : u2.pc = pcP 38 := by simp only [hu2, SymState.toState_pc, psS33.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x28]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hsq38_eq : auth38Sq a38 = (smallDigits p).getD 8 0 := by
    rw [smallDigits_getD_sq38 p, ← auth38Strip_sq ha38M, ha38S]; rfl
  have hu2a0 : u2.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD 8 0) := by
    rw [smallRadices_getD_sq38]
    simp only [hu2, SymState.toState_getReg, psS33.res, RegFile.get, E.eval]; decide
  have hu2a1 : u2.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD 8 0) := by
    simp only [hu2, SymState.toState_getReg, psS33.res, RegFile.get, E.eval, BinOp.eval, h15]
    have h42 : (42#64 : Word).toNat % 64 = 42 := rfl
    rw [h42, show (42 : Nat) = HMSG_CARRY_RAW_BITS - 64 by decide,
        show (118705#64 : Word) = BitVec.ofNat 64 HMSG_CARRY_T from rfl,
        hmsgCarriedSq_regs ha38M, hsq38_eq]
  obtain ⟨u3, hs3, hpc3, hla3, hr3, hm3, hfr3⟩ := ps_call_muladd s0 hsp 38 0xef1ff0ef#32 0x1ffef0#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 _ _ (le_trans (smallRadices_getD_le (by decide)) (by norm_num))
    (smallDigits_lt32 p hc (by decide)) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
    hu2a0 hu2a1
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := 8) (by decide) hlen hok
  refine ⟨u3, Steps.of_eq (((hst0.trans hs1).trans hst2).trans hs3) rfl rfl, hpc3,
    ⟨_, hlen', hok', hla3⟩,
    fun k hk => by rw [hm3 _ (Or.inl (by rw [wbufW_toNat (by omega)]; omega)), hm2, hm1, hm0]; exact hwz k hk,
    hfr3⟩

/-! ### 2b. Phase 1b (Horner over the 4 carried `sq` digits, `1,321` / `1,789`), control only -/

def SqInvW (s0 : MachineState) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_sq_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 40) (hinv : SqInvW s0 l u) :
    ∃ v, Steps signImage u 330 447 v ∧ v.pc = (if 1 ≤ l then pcP 40 else pcP 55) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have hht := hfr.htParams hsp ht l hl
  have hSQR : u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 88#64) =
      BitVec.ofNat 64 (htCarrySqRadix l) := hht.2.2.2.2.2.2.2.2.2.2.2.1
  have hAB : u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 104#64) =
      BitVec.ofNat 64 (141 + htAuthBase l) := hht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT : u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 112#64) =
      BitVec.ofNat 64 (htCarryT l) := hht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRL : u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 120#64) =
      BitVec.ofNat 64 (htCarryRawBits l - 64) := hht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hobl : psS40.res.obligs u := by
    simp only [Result.obligs, psS40.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hA := hp_off_toNat l 88 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl, hA]; omega)
    · have hA := hp_off_toNat l 120 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hA]; omega)
    · have hA := hp_off_toNat l 112 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hA]; omega)
    · have hA := hp_off_toNat l 104 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hA]; omega)
  have hst0 := symRun_reloc psS40 psI40 (CodeAt.sub codeAt_ps 40 8 (by decide)) u hpc hobl
  set u0 := psS40.res.st.toState u (psS40.res.pc.eval u + (pcP 40 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x28, .x29, .x30] u u0 := SymState.regsPreserved psP40 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM40 u _
  have hu0pc : u0.pc = pcP 48 := by simp only [hu0, SymState.toState_pc, psS40.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h9, h7]
    rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hp_off_addr, hAB]
  have hu0t3 : u0.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := by
    simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hp_off_addr l 112]; exact hT
  have hu0t4 : u0.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
    simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hp_off_addr l 120]; exact hRL
  have hu0t5 : u0.getReg .x30 = BitVec.ofNat 64 (htCarrySqRadix l) := by
    simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl, hp_off_addr l 88]; exact hSQR
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x28, .x29, .x30]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hab_lt : 141 + htAuthBase l < N_NARR := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hns := hnarr (141 + htAuthBase l) hab_lt
  unfold NarrAtSign at hns
  rw [narrCarryLayer_authBase l hl] at hns
  obtain ⟨a0, ha0M, ha0S, ha0N⟩ := hns
  obtain ⟨u1, hs1, hpc1, _, h15, _, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 48 0xe8cff0ef#32 0x1ff68c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (141 + htAuthBase l) hab_lt hu0a0 a0 (hfr0.narr hsp hab_lt ha0N)
  have hu1t3 : u1.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := (hr1 .x28 (by decide)).trans hu0t3
  have hu1t4 : u1.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := (hr1 .x29 (by decide)).trans hu0t4
  have hu1t5 : u1.getReg .x30 = BitVec.ofNat 64 (htCarrySqRadix l) := (hr1 .x30 (by decide)).trans hu0t5
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := (hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9)
  have hst2 := symRun_reloc psS49 psI49 (CodeAt.sub codeAt_ps 49 3 (by decide)) u1 hpc1 trivial
  set u2 := psS49.res.st.toState u1 (psS49.res.pc.eval u1 + (pcP 49 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved psP49 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM49 u1 _
  have hu2pc : u2.pc = pcP 52 := by simp only [hu2, SymState.toState_pc, psS49.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hrl_sh : (BitVec.ofNat 64 (htCarryRawBits l - 64)).toNat % 64 = htCarryRawBits l - 64 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hsq_eq : auth0Sq l a0 = (smallDigits p).getD (4 + l) 0 := by
    rw [smallDigits_getD_sq p hl, ← auth0Strip_sq ha0M, ha0S]
    have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl4 with rfl | rfl | rfl | rfl <;> rfl
  have hu2a0 : u2.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (4 + l) 0) := by
    rw [smallRadices_getD_sq_ht hl]
    simp only [hu2, SymState.toState_getReg, psS49.res, RegFile.get, E.eval, hu1t5]
  have hu2a1 : u2.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (4 + l) 0) := by
    simp only [hu2, SymState.toState_getReg, psS49.res, RegFile.get, E.eval, BinOp.eval, h15, hu1t3, hu1t4, hrl_sh]
    rw [carriedSq_regs l ha0M, hsq_eq]
  obtain ⟨u3, hs3, hpc3, hla3, hr3, hm3, hfr3⟩ := ps_call_muladd s0 hsp 52 0xeb9ff0ef#32 0x1ffeb8#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 _ _
    (le_trans (smallRadices_getD_le (by omega)) (by norm_num)) (smallDigits_lt32 p hc (by omega)) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
    hu2a0 hu2a1
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 l := (hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans hu1x9)
  have hst4 := symRun_reloc psS53 psI53 (CodeAt.sub codeAt_ps 53 2 (by decide)) u3 hpc3 trivial
  set v := psS53.res.st.toState u3 (psS53.res.pc.eval u3 + (pcP 53 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9] u3 v := SymState.regsPreserved psP53 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM53 u3 _
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := 4 + l) (by omega) hlen hok
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla3 hm4⟩, ?_,
    hfr3.step hsp (c := [.x9]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS53.res, E.eval, CmpOp.eval, BinOp.eval, hu3x9]
    by_cases h1 : 1 ≤ l
    · have hsub : BitVec.ofNat 64 l + 0xffffffffffffffff#64 = BitVec.ofNat 64 (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact bv_ofNat_add_neg1 (by omega)
      rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
    · have hl0 : l = 0 := by omega
      subst hl0; rw [if_neg h1]; decide
  · simp only [hv, SymState.toState_getReg, psS53.res, RegFile.get, E.eval, BinOp.eval, hu3x9]
  · intro k hk; rw [hm4, hm3 _ (Or.inl (by rw [wbufW_toNat (by omega)]; omega)), hm2, hm1, hm0]; exact hwz k hk

theorem ps_q1b_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) (ht : HtParamsTableAt s0) (u : MachineState) (hpc : u.pc = pcP 39)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1321 1789 v ∧ v.pc = pcP 55 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS39 psI39 (CodeAt.sub codeAt_ps 39 1 (by decide)) u hpc trivial
  set u0 := psS39.res.st.toState u (psS39.res.pc.eval u + (pcP 39 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP39 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM39 u _
  have hu0pc : u0.pc = pcP 40 := by simp only [hu0, SymState.toState_pc, psS39.res, E.eval]; decide
  obtain ⟨ls, hlen, hok, hla⟩ := hls
  have hinv3 : SqInvW s0 3 u0 :=
    ⟨by simp only [hu0, SymState.toState_getReg, psS39.res, RegFile.get, E.eval] <;> try rfl,
     ⟨ls, hlen, hok, LimbsAt.of_getMem' hla hm0⟩,
     fun k hk => by rw [hm0]; exact hwz k hk,
     hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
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

/-! ### 3. Phase 2 (Horner over counters, `1,285` / `1,741`), control only -/

def CtrInvW (s0 : MachineState) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_ctr_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 56) (hinv : CtrInvW s0 l u) :
    ∃ v, Steps signImage u 321 435 v ∧ v.pc = (if 1 ≤ l then pcP 56 else pcP 69) ∧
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
  have hobl : psS56.res.obligs u := by
    simp only [Result.obligs, psS56.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7, h3]
    rw [ctr_addr, hA7]
    exact ⟨accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega),
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst0 := symRun_reloc psS56 psI56 (CodeAt.sub codeAt_ps 56 10 (by decide)) u hpc hobl
  set u0 := psS56.res.st.toState u (psS56.res.pc.eval u + (pcP 56 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved psP56 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM56 u _
  have hu0pc : u0.pc = pcP 66 := by simp only [hu0, SymState.toState_pc, psS56.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS56.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr' l, hp6, smallRadices_getD_lo hl]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS56.res, RegFile.get, E.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 66 0xe81ff0ef#32 0x1ffe80#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (smallDigits_lt32 p hc (by omega)) ls hlen hok (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := (hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9)
  have hst2 := symRun_reloc psS67 psI67 (CodeAt.sub codeAt_ps 67 2 (by decide)) u1 hpc1 trivial
  set v := psS67.res.st.toState u1 (psS67.res.pc.eval u1 + (pcP 67 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP67 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM67 u1 _
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := l) (by omega) hlen hok
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2⟩, ?_,
    hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS67.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · have hsub : BitVec.ofNat 64 l + 0xffffffffffffffff#64 = BitVec.ofNat 64 (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact bv_ofNat_add_neg1 (by omega)
      rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
    · have hl0 : l = 0 := by omega
      subst hl0; rw [if_neg h1]; decide
  · simp only [hv, SymState.toState_getReg, psS67.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk; rw [hm2, hm1 _ (Or.inl (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk

theorem ps_q2_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (u : MachineState) (hpc : u.pc = pcP 55)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1285 1741 v ∧ v.pc = pcP 69 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS55 psI55 (CodeAt.sub codeAt_ps 55 1 (by decide)) u hpc trivial
  set u0 := psS55.res.st.toState u (psS55.res.pc.eval u + (pcP 55 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM55 u _
  have hu0pc : u0.pc = pcP 56 := by simp only [hu0, SymState.toState_pc, psS55.res, E.eval]; decide
  obtain ⟨ls, hlen, hok, hla⟩ := hls
  have hinv3 : CtrInvW s0 3 u0 :=
    ⟨by simp only [hu0, SymState.toState_getReg, psS55.res, RegFile.get, E.eval] <;> try rfl,
     ⟨ls, hlen, hok, LimbsAt.of_getMem' hla hm0⟩,
     fun k hk => by rw [hm0]; exact hwz k hk,
     hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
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

/-! ### 4. Phase 3 (limb copy to `WBUF`, `229` steps), control only -/

theorem ps_q3_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcP 69)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 229 229 v ∧ v.pc = pcP 82 ∧
      v.getReg .x9 = 0#64 ∧ v.getReg .x18 = BitVec.ofNat 64 1178 ∧ v.getReg .x19 = BitVec.ofNat 64 181 ∧
      PsFrame s0 v := by
  have hst0 := symRun_reloc psS69 psI69 (CodeAt.sub codeAt_ps 69 4 (by decide)) u hpc trivial
  set u0 := psS69.res.st.toState u (psS69.res.pc.eval u + (pcP 69 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP69 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM69 u _
  have hu0pc : u0.pc = pcP 73 := by simp only [hu0, SymState.toState_pc, psS69.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS69.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS69.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS69.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, _, _, hfr1⟩⟩ := ps_lcp_loop s0 hsp ls hok 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc psS79 psI79 (CodeAt.sub codeAt_ps 79 3 (by decide)) u1 hpc1 trivial
  set v := psS79.res.st.toState u1 (psS79.res.pc.eval u1 + (pcP 79 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x18, .x19] u1 v := SymState.regsPreserved psP79 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM79 u1 _
  exact ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl,
    by simp only [hv, SymState.toState_pc, psS79.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, psS79.res, RegFile.get, E.eval] <;> try rfl,
    by simp only [hv, SymState.toState_getReg, psS79.res, RegFile.get, E.eval] <;> try rfl,
    by simp only [hv, SymState.toState_getReg, psS79.res, RegFile.get, E.eval] <;> try rfl,
    hfr1.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩

/-! ### 5. Phase 4 (`181` wire-node OR walk, `13,888` steps), control only -/

def PWalkInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 181 ∧ PsFrame s0 u

theorem ps_walk_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAtSign s0 p)
    (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcP 82) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 181 then pcP 82 else pcP 119) ∧
      PWalkInvW s0 (i + 1) v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  have hst0 := symRun_reloc psS82 psI82 (CodeAt.sub codeAt_ps 82 1 (by decide)) u hpc trivial
  set u0 := psS82.res.st.toState u (psS82.res.pc.eval u + (pcP 82 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP82 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM82 u _
  have hu0pc : u0.pc = pcP 83 := by simp only [hu0, SymState.toState_pc, psS82.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨N, hN_narr, _⟩ := sign_node_raw s0 p hnarr hi
  obtain ⟨u1, hs1, hpc1, h14, h15, _, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 83 0xe00ff0ef#32 0x1ff600#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS82.res, RegFile.get, E.eval, h9]) N
    (hfr0.narr hsp (by unfold N_NARR; omega) hN_narr)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr1 .x18 (by decide)).trans ((hr0 .x18 (by decide)).trans h18)
  have hu1x19 : u1.getReg .x19 = BitVec.ofNat 64 181 := (hr1 .x19 (by decide)).trans ((hr0 .x19 (by decide)).trans h19)
  have hst2 := symRun_reloc psS84 psI84 (CodeAt.sub codeAt_ps 84 3 (by decide)) u1 hpc1 trivial
  set u2 := psS84.res.st.toState u1 (psS84.res.pc.eval u1 + (pcP 84 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP84 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM84 u1 _
  have hu2pc : u2.pc = pcP 87 := by simp only [hu2, SymState.toState_pc, psS84.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hpos_le := wirePos_le (show i ≤ 181 by omega)
  have hpos_ge := wirePos_ge (show i ≤ 181 by omega)
  have hpos_succ_le := wirePos_le (show i + 1 ≤ 181 by omega)
  rw [wirePos_succ hi] at hpos_succ_le
  obtain ⟨u3, hs3, hpc3, _, hr3, hfr3⟩ := ps_call_putbits s0 hsp 87 0xe5dff0ef#32 0x1ffe5c#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 N)
    (by omega) (by norm_num) (by norm_num)
    (by simp only [hu2, SymState.toState_getReg, psS84.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS84.res, RegFile.get, E.eval])
    (by simp only [hu2, SymState.toState_getReg, psS84.res, RegFile.get, E.eval, h14])
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans hu1x9)
  have hu3x15 : u3.getReg .x15 = nodeLo1 N := (hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans h15)
  have hu3x18 : u3.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hu1x18)
  have hu3x19 : u3.getReg .x19 = BitVec.ofNat 64 181 := (hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans hu1x19)
  obtain ⟨u4, hs4, hpc4, hu4x11, hr4, hm4, hfr4⟩ := ps_walk_nb s0 hsp i hi u3 hpc3 hu3x9 hfr3
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := (hr4 .x9 (by decide)).trans hu3x9
  have hu4x15 : u4.getReg .x15 = nodeLo1 N := (hr4 .x15 (by decide)).trans hu3x15
  have hu4x18 : u4.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr4 .x18 (by decide)).trans hu3x18
  have hu4x19 : u4.getReg .x19 = BitVec.ofNat 64 181 := (hr4 .x19 (by decide)).trans hu3x19
  have hst5 := symRun_reloc psS112 psI112 (CodeAt.sub codeAt_ps 112 2 (by decide)) u4 hpc4 trivial
  set u5 := psS112.res.st.toState u4 (psS112.res.pc.eval u4 + (pcP 112 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10, .x12] u4 u5 := SymState.regsPreserved psP112 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil psM112 u4 _
  have hu5pc : u5.pc = pcP 114 := by simp only [hu5, SymState.toState_pc, psS112.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x10, .x12]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  obtain ⟨hnb1, hnb64⟩ := wireNb_bounds hi
  obtain ⟨u6, hs6, hpc6, _, hr6, hfr6⟩ := ps_call_putbits s0 hsp 114 0xdf1ff0ef#32 0x1ffdf0#21 rfl rfl
    (by decide) (by norm_num) u5 hu5pc hfr5 (wirePos i + 64) (wireNb i) (nodeLo1 N)
    (by omega) hnb1 hnb64
    (by simp only [hu5, SymState.toState_getReg, psS112.res, RegFile.get, E.eval, BinOp.eval, hu4x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    ((hr5 .x11 (by decide)).trans hu4x11)
    (by simp only [hu5, SymState.toState_getReg, psS112.res, RegFile.get, E.eval, hu4x15])
  have hu6x9 : u6.getReg .x9 = BitVec.ofNat 64 i := (hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hu4x9)
  have hu6x11 : u6.getReg .x11 = BitVec.ofNat 64 (wireNb i) := (hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hu4x11)
  have hu6x18 : u6.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans hu4x18)
  have hu6x19 : u6.getReg .x19 = BitVec.ofNat 64 181 := (hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans hu4x19)
  have hst7 := symRun_reloc psS115 psI115 (CodeAt.sub codeAt_ps 115 4 (by decide)) u6 hpc6 trivial
  set v := psS115.res.st.toState u6 (psS115.res.pc.eval u6 + (pcP 115 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x9, .x18] u6 v := SymState.regsPreserved psP115 u6 _
  have hm7 : ∀ a, v.getMem a = u6.getMem a := SymState.memEq_of_nil psM115 u6 _
  have hv9 : v.getReg .x9 = BitVec.ofNat 64 (i + 1) := by
    simp only [hv, SymState.toState_getReg, psS115.res, RegFile.get, E.eval, BinOp.eval, hu6x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hv18 : v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) := by
    simp only [hv, SymState.toState_getReg, psS115.res, RegFile.get, E.eval, BinOp.eval, hu6x18, hu6x11]
    rw [bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, wirePos_succ hi]
    unfold wireW; congr 1; omega
  refine ⟨v, Steps.of_eq (((((((hst0.trans hs1).trans hst2).trans hs3).trans hs4).trans hst5).trans hs6).trans hst7)
    (by simp only [psS82.res, psS84.res, psS112.res, psS115.res, pwcost]; omega)
    (by simp only [psS82.res, psS84.res, psS112.res, psS115.res, pwcost]; omega), ?_, hv9, hv18,
    (hr7 .x19 (by decide)).trans hu6x19,
    hfr6.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩
  simp only [hv, SymState.toState_pc, psS115.res, E.eval, CmpOp.eval, BinOp.eval, hu6x9, hu6x19]
  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
      show (181#64 : Word) = BitVec.ofNat 64 181 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
  by_cases hlt : i + 1 < 181 <;> simp [hlt] <;> decide

theorem ps_walk_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAtSign s0 p) :
    ∀ n i, i + n = 181 → 1 ≤ n → ∀ u : MachineState, u.pc = pcP 82 → PWalkInvW s0 i u →
      ∃ v, Steps signImage u (pwsum i n) (pwsum i n) v ∧ v.pc = pcP 119 ∧ PWalkInvW s0 181 v := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro i hin _ u hpc hinv
    obtain ⟨w, hs1, hpc1, hinv1⟩ := ps_walk_iter_w s0 hsp p hnarr i (by omega) u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hi1 : i + 1 = 181 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hi1] at hinv1
      exact ⟨w, Steps.of_eq hs1 (by simp [pwsum]) (by simp [pwsum]), hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨v, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w hpc1 hinv1
      exact ⟨v, Steps.of_eq (hs1.trans hs2) (by simp [pwsum]) (by simp [pwsum]), hpc2, hinv2⟩

/-! ### 7. `pack_sig` and the final phase halt on any wire nodes -/

theorem packSig_halts (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) (hz : PackScratchZero s) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 := by
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp hz
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1_w s hsp p hc hnarr t0 hpc0 hz0 hfr0
  obtain ⟨t1a, hs1a, hpc1a, hls1a, hwz1a, hfr1a⟩ := ps_q1a_w s hsp p hc hnarr t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t1b, hs1b, hpc1b, hls1b, hwz1b, hfr1b⟩ := ps_q1b_w s hsp p hc hnarr ht t1a hpc1a hls1a hwz1a hfr1a
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla⟩, hwz, hfr2⟩ := ps_q2_w s hsp p hc hctrs ht t1b hpc1b hls1b hwz1b hfr1b
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hfr3⟩ := ps_q3_w s hsp t2 hpc2 ls hlen hok hla hwz hfr2
  obtain ⟨t4, hs4, hpc4, ⟨_, _, _, hfr4⟩⟩ := ps_walk_loop_w s hsp p hnarr 181 0 rfl (by norm_num) t3 hpc3
    ⟨h9, h18, h19, hfr3⟩
  rw [pwsum_walk] at hs4
  obtain ⟨t, hs5, hpc5, _, _, _⟩ := ps_epilogue s hsp t4 hpc4 hfr4
  exact ⟨t, Steps.of_eq (((((((hs0.trans hs1).trans hs1a).trans hs1b).trans hs2).trans hs3).trans hs4).trans hs5) rfl rfl,
    hpc5⟩

/-- `call pack_sig` + `li t0, 1; li a0, 0` reach the halting `ecall` from `0x157c` for ANY wire nodes in `NARR`
    (carried `auth[l][0]` & `auth[3][8]` slots storing `InMerkle` pre-strip nodes, counters in range), after
    exactly `FINAL_STEPS` steps / `FINAL_CYCLES` cycles. -/
theorem final_halts (s : MachineState) (hpc : s.pc = 0x157c#64) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SIGN_SEL_BASE) (hz : PackScratchZero s) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 := by
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x1580#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f289 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x1580#64).setPC AutoLayout.SG_PC_pack_sig with hs1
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
      by_cases h180 : i = 180
      · rw [if_pos h180] at h ⊢
        obtain ⟨a38, hM, hS, e0, e8, e16⟩ := h
        exact ⟨a38, hM, hS, (hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
      · rw [if_neg h180] at h ⊢
        obtain ⟨e0, e8, e16⟩ := h
        exact ⟨(hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
    | some l =>
      rw [hnc] at h
      obtain ⟨a0, hM, hS, e0, e8, e16⟩ := h
      exact ⟨a0, hM, hS, (hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
  have hctrs1 : ∀ l : Fin D_LAYERS, s1.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l) := fun l =>
    (hm1 _).trans (hctrs l)
  have ht1 : HtParamsTableAt s1 := htParams_of_getMem ht (fun a _ _ => hm1 a)
  obtain ⟨t1, hst1, hpc1⟩ := packSig_halts s1 rfl p hc hnarr1 hctrs1 ht1 hsp1 (hz.of_getMem hm1)
  have hpc1' : t1.pc = 0x1580#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hst2 := symRun_reloc fSymRet fIndepRet codeAt_f290 t1 hpc1' trivial
  set t := fSymRet.res.st.toState t1 (fSymRet.res.pc.eval t1 + (0x1580#64 - 0x1000#64)) with ht_def
  refine ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, ?_, ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_f292 0 _ rfl _ (by simp only [t, SymState.toState_pc, fSymRet.res, E.eval]; decide),
      decode_ecall]
  · simp [t, fSymRet.res, RegFile.get, E.eval]
  · simp [t, fSymRet.res, RegFile.get, E.eval]

end ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
