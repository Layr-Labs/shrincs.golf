import ShrincsGolfCandidate.Bgs4.Machine.SignFinal

/-!
# `S = 2,888 B` signer: `pack_sig` halts on ANY wire nodes (`SignPackGen.lean`, SIGN-CAP)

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

/-- The five carried wire nodes are stripped from canonical Merkle nodes by the signer. -/
structure CtrsOK (p : ParsedSig) : Prop where
  counter : ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val
  carried : ∀ l < 4, ∀ hk : htAuthBase l < MERKLE_SLOTS, InCarried l (p.merkle ⟨htAuthBase l, hk⟩)
  top : InHMsgCarried (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩)

theorem ctrsOK_of_narr {p : ParsedSig} {s : MachineState} (hnarr : NarrSigAtSign s p)
    (hc : ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val) : CtrsOK p := by
  refine ⟨hc, ?_, ?_⟩
  · intro l hl hk
    have hn := hnarr (141 + htAuthBase l) (by interval_cases l <;> decide)
    have hcl : narrCarryLayer (141 + htAuthBase l) = some l := by interval_cases l <;> rfl
    unfold NarrAtSign at hn
    rw [hcl] at hn
    obtain ⟨x, hx, hxw, _⟩ := hn
    have hw := hxw ▸ inCarried_auth0Strip (l := l) hx
    interval_cases l <;> exact hw
  · obtain ⟨x, hx, hxw, _⟩ := hnarr 180 (by decide)
    change InHMsgCarried (narrNodeOf p 180)
    rw [← hxw]
    exact inHMsgCarried_auth38Strip hx

theorem node_div_lt (x : Node) (k : Nat) (hk : 97 ≤ k) : x.toNat / 2 ^ k < 2 ^ 32 := by
  apply Nat.div_lt_of_lt_mul
  calc x.toNat < 2 ^ 129 := x.isLt
    _ ≤ 2 ^ k * 2 ^ 32 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem smallDigits_lt32 (p : ParsedSig) (hc : CtrsOK p) {d : Nat} (hd : d < 184) :
    (smallDigits p).getD d 0 < 2 ^ 32 := by
  rw [smallDigits_getD p hd]
  unfold smallDigitAt
  split_ifs with h0 hsq hsq38 h1 h2
  · have := hc.counter ⟨d, h0⟩; have := htMaxCtr_le d; dsimp only at *; omega
  · dsimp only; split_ifs
    · have hl : d - 4 < 4 := by omega
      exact lt_trans (hi_lt_of_inCarried (hc.carried _ hl (by assumption))) (by
        have he : d - 4 = 0 ∨ d - 4 = 1 ∨ d - 4 = 2 ∨ d - 4 = 3 := by omega
        rcases he with h | h | h | h <;> rw [h] <;> decide)
    · norm_num
  · exact lt_trans (hi_lt_of_inHMsgCarried hc.top) (by decide)
  · exact node_div_lt _ 119 (by norm_num)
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
    (hnarr : NarrSigAtSign s0 p) (i : Nat) (hi : i ≤ 179) (u : MachineState) (hpc : u.pc = pcP 10)
    (hinv : HorInvW s0 i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 38) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  obtain ⟨u0, hst0, hu0pc, hu0x9, hr0, hm0, hfr0⟩ := ps_hor_chk s0 hsp i hi u hpc h9 hfr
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
    have hst1 := symRun_reloc psS20 psI20 (CodeAt.sub codeAt_ps 20 1 (by decide)) u0 hu0pc trivial
    set u1 := psS20.res.st.toState u0 (psS20.res.pc.eval u0 + (pcP 20 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP20 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM20 u0 _
    have hu1pc : u1.pc = pcP 21 := by simp only [hu1, SymState.toState_pc, psS20.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 21 0xef0ff0ef#32 0x1ff6f0#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS20.res, RegFile.get, E.eval, hu0x9]) (narrNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) hni)
    have hst3 := symRun_reloc psS22 psI22 (CodeAt.sub codeAt_ps 22 13 (by decide)) u2 hpc2 trivial
    set u3 := psS22.res.st.toState u2 (psS22.res.pc.eval u2 + (pcP 22 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP22 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM22 u2 _
    have hu3pc : u3.pc = pcP 35 := by simp only [hu3, SymState.toState_pc, psS22.res, E.eval]; decide
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    have hnb := wireNb_nonCarried (by omega) hR hnc
    have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsh2 : ((0#64 : Word) - BitVec.ofNat 64 (wireNb i)).toNat % 64 = 64 - wireNb i := by
      rcases hnb with h | h | h <;> rw [h] <;> decide
    have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (9 + hcount i) 0) := by
      simp only [hu3, SymState.toState_getReg, psS22.res, RegFile.get, E.eval, hu2x9]
      rw [packedNb_eval i (by omega) hR hnc h180, h15, h16]
      simp only [BinOp.eval, hsh1, hsh2]
      rw [hiDigit_regs _ _ hnb, smallDigit_node p (by omega) hR hnc]
    have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (9 + hcount i) 0) := by
      rw [smallRadix_node (by omega) hR hnc]
      simp only [hu3, SymState.toState_getReg, psS22.res, RegFile.get, E.eval, hu2x9]
      rw [sltu13_eval i (by omega)]
      by_cases h13 : i < 13
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, ↓reduceIte]; decide
    have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
    have hcntB : hcount i < 175 := hcount_lt (by omega) hR hnc
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 35 0xef5ff0ef#32 0x1ffef4#21 rfl rfl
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
      (by rw [hchk10, show hcost i = 359 by simp [hcost, hsk]]; try rfl)
      (by rw [hchk10, show hcostc i = 485 by simp [hcostc, hsk]]; try rfl),
      hpc5, hx9, ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5⟩, ?_, hfr5⟩
    intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

theorem ps_hor_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) :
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

theorem ps_q1_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) (u : MachineState) (hpc : u.pc = pcP 9)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 62866 84916 v ∧ v.pc = pcP 38 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS9 psI9 (CodeAt.sub codeAt_ps 9 1 (by decide)) u hpc trivial
  set u0 := psS9.res.st.toState u (psS9.res.pc.eval u + (pcP 9 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP9 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM9 u _
  have hu0pc : u0.pc = pcP 10 := by simp only [hu0, SymState.toState_pc, psS9.res, E.eval]; decide
  have hz0 : ∀ j < 624, u0.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64 := fun j hj => by rw [hm0]; exact hz j hj
  have hinv0 : HorInvW s0 179 u0 :=
    ⟨by simp only [hu0, SymState.toState_getReg, psS9.res, RegFile.get, E.eval] <;> try rfl,
     ⟨List.replicate N_LIMBS 0, by simp [N_LIMBS], fun _ h => by rw [List.mem_replicate.mp h |>.2]; norm_num,
      limbsAt_zero hz0⟩,
     fun k hk => by
       have := hz0 (256 + k) (by omega)
       simpa only [wbufW, show 0x4800 + 8 * (256 + k) = 0x5000 + 8 * k by omega] using this,
     hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
  obtain ⟨v, hs, hpc', hls, hwz, hfr'⟩ := ps_hor_loop_w s0 hsp p hc hnarr 179 le_rfl u0 hu0pc hinv0
  have h179 := hsum_179
  exact ⟨v, Steps.of_eq (hst0.trans hs) (by simp only [psS9.res, h179.1]) (by simp only [psS9.res, h179.2]),
    hpc', hls, hwz, hfr'⟩

/-! ### 2a. Phase 1a (`auth[3][8]` `sq38` digit, `342` / `465`), control only -/

theorem ps_q1a_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) (u : MachineState) (hpc : u.pc = pcP 38)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 342 465 v ∧ v.pc = pcP 46 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨ls, hlen, hok, hla⟩ := hls
  have hst0 := symRun_reloc psS38 psI38 (CodeAt.sub codeAt_ps 38 1 (by decide)) u hpc trivial
  set u0 := psS38.res.st.toState u (psS38.res.pc.eval u + (pcP 38 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP38 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM38 u _
  have hu0pc : u0.pc = pcP 39 := by simp only [hu0, SymState.toState_pc, psS38.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 180 := by
    simp only [hu0, SymState.toState_getReg, psS38.res, RegFile.get, E.eval]
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hns := hnarr 180 (by decide)
  unfold NarrAtSign at hns
  have hnc180 : narrCarryLayer 180 = none := by decide
  rw [hnc180, if_pos rfl] at hns
  obtain ⟨a38, ha38M, ha38S, ha38N⟩ := hns
  obtain ⟨u1, hs1, hpc1, _, h15, _, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 39 0xea8ff0ef#32 0x1ff6a8#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 180 (by decide) hu0a0 a38 (hfr0.narr hsp (by decide) ha38N)
  obtain ⟨u2, hst2, hu2pc, arg0, arg1, hr2, hm2⟩ := ps_gate_args u1 hpc1
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x28]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hsq38_eq : auth38Sq a38 = (smallDigits p).getD 8 0 := by
    rw [smallDigits_getD_sq38 p, ← auth38Strip_sq ha38M, ha38S]; rfl
  have hu2a0 : u2.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD 8 0) := by
    rw [smallRadices_getD_sq38]; exact arg0
  have hu2a1 : u2.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD 8 0) := by
    rw [arg1, h15, show (32 : Nat) = HMSG_CARRY_RAW_BITS - 64 by decide,
      hmsgCarriedSq_regs ha38M, hsq38_eq]
  obtain ⟨u3, hs3, hpc3, hla3, hr3, hm3, hfr3⟩ := ps_call_muladd s0 hsp 45 0xecdff0ef#32 0x1ffecc#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 _ _ (le_trans (smallRadices_getD_le (by decide)) (by norm_num))
    (smallDigits_lt32 p hc (by decide)) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
    hu2a0 hu2a1
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := 8) (by decide) hlen hok
  refine ⟨u3, Steps.of_eq (((hst0.trans hs1).trans hst2).trans hs3) rfl rfl, hpc3,
    ⟨_, hlen', hok', hla3⟩,
    fun k hk => by rw [hm3 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm2, hm1, hm0]; exact hwz k hk,
    hfr3⟩

/-! ### 2b. Phase 1b (Horner over the 4 carried `sq` digits, `1,337` / `1,789`), control only -/

def SqInvW (s0 : MachineState) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_sq_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 47) (hinv : SqInvW s0 l u) :
    ∃ v, Steps signImage u 346 469 v ∧ v.pc = (if 1 ≤ l then pcP 47 else pcP 62) ∧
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
  have hobl : psS47.res.obligs u := by
    simp only [Result.obligs, psS47.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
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
  have hst0 := symRun_reloc psS47 psI47 (CodeAt.sub codeAt_ps 47 8 (by decide)) u hpc hobl
  set u0 := psS47.res.st.toState u (psS47.res.pc.eval u + (pcP 47 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x28, .x29, .x30] u u0 := SymState.regsPreserved psP47 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM47 u _
  have hu0pc : u0.pc = pcP 55 := by simp only [hu0, SymState.toState_pc, psS47.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    simp only [hu0, SymState.toState_getReg, psS47.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h9, h7]
    rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hp_off_addr, hAB]
  have hu0t3 : u0.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := by
    simp only [hu0, SymState.toState_getReg, psS47.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hp_off_addr l 112]; exact hT
  have hu0t4 : u0.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
    simp only [hu0, SymState.toState_getReg, psS47.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hp_off_addr l 120]; exact hRL
  have hu0t5 : u0.getReg .x30 = BitVec.ofNat 64 (htCarrySqRadix l) := by
    simp only [hu0, SymState.toState_getReg, psS47.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl, hp_off_addr l 88]; exact hSQR
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x28, .x29, .x30]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hab_lt : 141 + htAuthBase l < N_NARR := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hns := hnarr (141 + htAuthBase l) hab_lt
  unfold NarrAtSign at hns
  rw [narrCarryLayer_authBase l hl] at hns
  obtain ⟨a0, ha0M, ha0S, ha0N⟩ := hns
  obtain ⟨u1, hs1, hpc1, _, h15, _, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 55 0xe68ff0ef#32 0x1ff668#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (141 + htAuthBase l) hab_lt hu0a0 a0 (hfr0.narr hsp hab_lt ha0N)
  have hu1t3 : u1.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := (hr1 .x28 (by decide)).trans hu0t3
  have hu1t4 : u1.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := (hr1 .x29 (by decide)).trans hu0t4
  have hu1t5 : u1.getReg .x30 = BitVec.ofNat 64 (htCarrySqRadix l) := (hr1 .x30 (by decide)).trans hu0t5
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := (hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9)
  have hst2 := symRun_reloc psS56 psI56 (CodeAt.sub codeAt_ps 56 3 (by decide)) u1 hpc1 trivial
  set u2 := psS56.res.st.toState u1 (psS56.res.pc.eval u1 + (pcP 56 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved psP56 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM56 u1 _
  have hu2pc : u2.pc = pcP 59 := by simp only [hu2, SymState.toState_pc, psS56.res, E.eval]; decide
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
    simp only [hu2, SymState.toState_getReg, psS56.res, RegFile.get, E.eval, hu1t5]
  have hu2a1 : u2.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (4 + l) 0) := by
    simp only [hu2, SymState.toState_getReg, psS56.res, RegFile.get, E.eval, BinOp.eval, h15, hu1t3, hu1t4, hrl_sh]
    rw [carriedSq_regs l ha0M, hsq_eq]
  obtain ⟨u3, hs3, hpc3, hla3, hr3, hm3, hfr3⟩ := ps_call_muladd s0 hsp 59 0xe95ff0ef#32 0x1ffe94#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 _ _
    (le_trans (smallRadices_getD_le (by omega)) (by norm_num)) (smallDigits_lt32 p hc (by omega)) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
    hu2a0 hu2a1
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 l := (hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans hu1x9)
  have hst4 := symRun_reloc psS60 psI60 (CodeAt.sub codeAt_ps 60 2 (by decide)) u3 hpc3 trivial
  set v := psS60.res.st.toState u3 (psS60.res.pc.eval u3 + (pcP 60 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9] u3 v := SymState.regsPreserved psP60 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM60 u3 _
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := 4 + l) (by omega) hlen hok
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla3 hm4⟩, ?_,
    hfr3.step hsp (c := [.x9]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS60.res, E.eval, CmpOp.eval, BinOp.eval, hu3x9]
    by_cases h1 : 1 ≤ l
    · have hsub : BitVec.ofNat 64 l + 0xffffffffffffffff#64 = BitVec.ofNat 64 (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact bv_ofNat_add_neg1 (by omega)
      rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
    · have hl0 : l = 0 := by omega
      subst hl0; rw [if_neg h1]; decide
  · simp only [hv, SymState.toState_getReg, psS60.res, RegFile.get, E.eval, BinOp.eval, hu3x9]
  · intro k hk; rw [hm4, hm3 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm2, hm1, hm0]; exact hwz k hk

theorem ps_q1b_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s0 p) (ht : HtParamsTableAt s0) (u : MachineState) (hpc : u.pc = pcP 46)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1385 1877 v ∧ v.pc = pcP 62 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS46 psI46 (CodeAt.sub codeAt_ps 46 1 (by decide)) u hpc trivial
  set u0 := psS46.res.st.toState u (psS46.res.pc.eval u + (pcP 46 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP46 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM46 u _
  have hu0pc : u0.pc = pcP 47 := by simp only [hu0, SymState.toState_pc, psS46.res, E.eval]; decide
  obtain ⟨ls, hlen, hok, hla⟩ := hls
  have hinv3 : SqInvW s0 3 u0 :=
    ⟨by simp only [hu0, SymState.toState_getReg, psS46.res, RegFile.get, E.eval] <;> try rfl,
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
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 63) (hinv : CtrInvW s0 l u) :
    ∃ v, Steps signImage u 337 457 v ∧ v.pc = (if 1 ≤ l then pcP 63 else pcP 76) ∧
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
  have hobl : psS63.res.obligs u := by
    simp only [Result.obligs, psS63.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7, h3]
    rw [ctr_addr, hA7]
    exact ⟨accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega),
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst0 := symRun_reloc psS63 psI63 (CodeAt.sub codeAt_ps 63 10 (by decide)) u hpc hobl
  set u0 := psS63.res.st.toState u (psS63.res.pc.eval u + (pcP 63 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved psP63 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM63 u _
  have hu0pc : u0.pc = pcP 73 := by simp only [hu0, SymState.toState_pc, psS63.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr' l, hp6, smallRadices_getD_lo hl]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 73 0xe5dff0ef#32 0x1ffe5c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (smallDigits_lt32 p hc (by omega)) ls hlen hok (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := (hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9)
  have hst2 := symRun_reloc psS74 psI74 (CodeAt.sub codeAt_ps 74 2 (by decide)) u1 hpc1 trivial
  set v := psS74.res.st.toState u1 (psS74.res.pc.eval u1 + (pcP 74 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP74 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM74 u1 _
  obtain ⟨hlen', hok'⟩ := horner_step_w p hc (d := l) (by omega) hlen hok
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2⟩, ?_,
    hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS74.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · have hsub : BitVec.ofNat 64 l + 0xffffffffffffffff#64 = BitVec.ofNat 64 (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact bv_ofNat_add_neg1 (by omega)
      rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
    · have hl0 : l = 0 := by omega
      subst hl0; rw [if_neg h1]; decide
  · simp only [hv, SymState.toState_getReg, psS74.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk; rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk

theorem ps_q2_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (u : MachineState) (hpc : u.pc = pcP 62)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1349 1829 v ∧ v.pc = pcP 76 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS62 psI62 (CodeAt.sub codeAt_ps 62 1 (by decide)) u hpc trivial
  set u0 := psS62.res.st.toState u (psS62.res.pc.eval u + (pcP 62 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP62 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM62 u _
  have hu0pc : u0.pc = pcP 63 := by simp only [hu0, SymState.toState_pc, psS62.res, E.eval]; decide
  obtain ⟨ls, hlen, hok, hla⟩ := hls
  have hinv3 : CtrInvW s0 3 u0 :=
    ⟨by simp only [hu0, SymState.toState_getReg, psS62.res, RegFile.get, E.eval] <;> try rfl,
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

theorem ps_q3_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcP 76)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 241 241 v ∧ v.pc = pcP 89 ∧
      v.getReg .x9 = 0#64 ∧ v.getReg .x18 = BitVec.ofNat 64 1243 ∧ v.getReg .x19 = BitVec.ofNat 64 181 ∧
      PsFrame s0 v := by
  have hst0 := symRun_reloc psS76 psI76 (CodeAt.sub codeAt_ps 76 4 (by decide)) u hpc trivial
  set u0 := psS76.res.st.toState u (psS76.res.pc.eval u + (pcP 76 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP76 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM76 u _
  have hu0pc : u0.pc = pcP 80 := by simp only [hu0, SymState.toState_pc, psS76.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS76.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS76.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS76.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, _, _, hfr1⟩⟩ := ps_lcp_loop s0 hsp ls hok 39 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc psS86 psI86 (CodeAt.sub codeAt_ps 86 3 (by decide)) u1 hpc1 trivial
  set v := psS86.res.st.toState u1 (psS86.res.pc.eval u1 + (pcP 86 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x18, .x19] u1 v := SymState.regsPreserved psP86 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM86 u1 _
  exact ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl,
    by simp only [hv, SymState.toState_pc, psS86.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, psS86.res, RegFile.get, E.eval] <;> try rfl,
    by simp only [hv, SymState.toState_getReg, psS86.res, RegFile.get, E.eval] <;> try rfl,
    by simp only [hv, SymState.toState_getReg, psS86.res, RegFile.get, E.eval] <;> try rfl,
    hfr1.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩

/-! ### 5. Phase 4 (`181` wire-node OR walk, `13,888` steps), control only -/

def PWalkInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 181 ∧ PsFrame s0 u

theorem ps_walk_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAtSign s0 p)
    (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcP 89) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 181 then pcP 89 else pcP 126) ∧
      PWalkInvW s0 (i + 1) v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  have hst0 := symRun_reloc psS89 psI89 (CodeAt.sub codeAt_ps 89 1 (by decide)) u hpc trivial
  set u0 := psS89.res.st.toState u (psS89.res.pc.eval u + (pcP 89 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP89 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM89 u _
  have hu0pc : u0.pc = pcP 90 := by simp only [hu0, SymState.toState_pc, psS89.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨N, hN_narr, _⟩ := sign_node_raw s0 p hnarr hi
  obtain ⟨u1, hs1, hpc1, h14, h15, _, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 90 0xddcff0ef#32 0x1ff5dc#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS89.res, RegFile.get, E.eval, h9]) N
    (hfr0.narr hsp (by unfold N_NARR; omega) hN_narr)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr1 .x18 (by decide)).trans ((hr0 .x18 (by decide)).trans h18)
  have hu1x19 : u1.getReg .x19 = BitVec.ofNat 64 181 := (hr1 .x19 (by decide)).trans ((hr0 .x19 (by decide)).trans h19)
  have hst2 := symRun_reloc psS91 psI91 (CodeAt.sub codeAt_ps 91 3 (by decide)) u1 hpc1 trivial
  set u2 := psS91.res.st.toState u1 (psS91.res.pc.eval u1 + (pcP 91 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP91 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM91 u1 _
  have hu2pc : u2.pc = pcP 94 := by simp only [hu2, SymState.toState_pc, psS91.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hpos_le := wirePos_le (show i ≤ 181 by omega)
  have hpos_ge := wirePos_ge (show i ≤ 181 by omega)
  have hpos_succ_le := wirePos_le (show i + 1 ≤ 181 by omega)
  rw [wirePos_succ hi] at hpos_succ_le
  obtain ⟨u3, hs3, hpc3, _, hr3, hfr3⟩ := ps_call_putbits s0 hsp 94 0xe39ff0ef#32 0x1ffe38#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 N)
    (by omega) (by norm_num) (by norm_num)
    (by simp only [hu2, SymState.toState_getReg, psS91.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS91.res, RegFile.get, E.eval])
    (by simp only [hu2, SymState.toState_getReg, psS91.res, RegFile.get, E.eval, h14])
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans hu1x9)
  have hu3x15 : u3.getReg .x15 = nodeLo1 N := (hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans h15)
  have hu3x18 : u3.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hu1x18)
  have hu3x19 : u3.getReg .x19 = BitVec.ofNat 64 181 := (hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans hu1x19)
  obtain ⟨u4, hs4, hpc4, hu4x11, hr4, hm4, hfr4⟩ := ps_walk_nb s0 hsp i hi u3 hpc3 hu3x9 hfr3
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := (hr4 .x9 (by decide)).trans hu3x9
  have hu4x15 : u4.getReg .x15 = nodeLo1 N := (hr4 .x15 (by decide)).trans hu3x15
  have hu4x18 : u4.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr4 .x18 (by decide)).trans hu3x18
  have hu4x19 : u4.getReg .x19 = BitVec.ofNat 64 181 := (hr4 .x19 (by decide)).trans hu3x19
  have hst5 := symRun_reloc psS119 psI119 (CodeAt.sub codeAt_ps 119 2 (by decide)) u4 hpc4 trivial
  set u5 := psS119.res.st.toState u4 (psS119.res.pc.eval u4 + (pcP 119 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10, .x12] u4 u5 := SymState.regsPreserved psP119 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil psM119 u4 _
  have hu5pc : u5.pc = pcP 121 := by simp only [hu5, SymState.toState_pc, psS119.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x10, .x12]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  obtain ⟨hnb1, hnb64⟩ := wireNb_bounds hi
  obtain ⟨u6, hs6, hpc6, _, hr6, hfr6⟩ := ps_call_putbits s0 hsp 121 0xdcdff0ef#32 0x1ffdcc#21 rfl rfl
    (by decide) (by norm_num) u5 hu5pc hfr5 (wirePos i + 64) (wireNb i) (nodeLo1 N)
    (by omega) hnb1 hnb64
    (by simp only [hu5, SymState.toState_getReg, psS119.res, RegFile.get, E.eval, BinOp.eval, hu4x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    ((hr5 .x11 (by decide)).trans hu4x11)
    (by simp only [hu5, SymState.toState_getReg, psS119.res, RegFile.get, E.eval, hu4x15])
  have hu6x9 : u6.getReg .x9 = BitVec.ofNat 64 i := (hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hu4x9)
  have hu6x11 : u6.getReg .x11 = BitVec.ofNat 64 (wireNb i) := (hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hu4x11)
  have hu6x18 : u6.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans hu4x18)
  have hu6x19 : u6.getReg .x19 = BitVec.ofNat 64 181 := (hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans hu4x19)
  have hst7 := symRun_reloc psS122 psI122 (CodeAt.sub codeAt_ps 122 4 (by decide)) u6 hpc6 trivial
  set v := psS122.res.st.toState u6 (psS122.res.pc.eval u6 + (pcP 122 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x9, .x18] u6 v := SymState.regsPreserved psP122 u6 _
  have hm7 : ∀ a, v.getMem a = u6.getMem a := SymState.memEq_of_nil psM122 u6 _
  have hv9 : v.getReg .x9 = BitVec.ofNat 64 (i + 1) := by
    simp only [hv, SymState.toState_getReg, psS122.res, RegFile.get, E.eval, BinOp.eval, hu6x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hv18 : v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) := by
    simp only [hv, SymState.toState_getReg, psS122.res, RegFile.get, E.eval, BinOp.eval, hu6x18, hu6x11]
    rw [bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, wirePos_succ hi]
    unfold wireW; congr 1; omega
  refine ⟨v, Steps.of_eq (((((((hst0.trans hs1).trans hst2).trans hs3).trans hs4).trans hst5).trans hs6).trans hst7)
    (by simp only [psS89.res, psS91.res, psS119.res, psS122.res, pwcost]; omega)
    (by simp only [psS89.res, psS91.res, psS119.res, psS122.res, pwcost]; omega), ?_, hv9, hv18,
    (hr7 .x19 (by decide)).trans hu6x19,
    hfr6.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩
  simp only [hv, SymState.toState_pc, psS122.res, E.eval, CmpOp.eval, BinOp.eval, hu6x9, hu6x19]
  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
      show (181#64 : Word) = BitVec.ofNat 64 181 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
  by_cases hlt : i + 1 < 181 <;> simp [hlt] <;> decide

theorem ps_walk_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAtSign s0 p) :
    ∀ n i, i + n = 181 → 1 ≤ n → ∀ u : MachineState, u.pc = pcP 89 → PWalkInvW s0 i u →
      ∃ v, Steps signImage u (pwsum i n) (pwsum i n) v ∧ v.pc = pcP 126 ∧ PWalkInvW s0 181 v := by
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

/-! ### 6. Phase 5 (copy `2,888` bytes + epilogue, `17,335` steps), control only -/

theorem ps_q5_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcP 126)
    (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17329 17329 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 := by
  have h16 := spP_toNat hsp
  have ⟨hal, hlo, hhi⟩ := hsp
  have hst0 := symRun_reloc psS126 psI126 (CodeAt.sub codeAt_ps 126 4 (by decide)) u hpc trivial
  set u0 := psS126.res.st.toState u (psS126.res.pc.eval u + (pcP 126 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP126 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM126 u _
  have hu0pc : u0.pc = pcP 130 := by simp only [hu0, SymState.toState_pc, psS126.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS126.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS126.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS126.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, _, _, hfr1⟩⟩ := ps_cp_loop s0 u hsp 2887 0 rfl (by norm_num) u0 hu0pc hinv0
  have hobl : psS136.res.obligs u1 := by
    simp only [Result.obligs, psS136.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr1.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS136 psI136 (CodeAt.sub codeAt_ps 136 2 (by decide)) u1 hpc1 hobl
  set w := psS136.res.st.toState u1 (psS136.res.pc.eval u1 + (pcP 136 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 138 := by simp only [hw, SymState.toState_pc, psS136.res, E.eval]; decide
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS136.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hret := Steps.of_ret codeAt_ps 138 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

/-! ### 7. `pack_sig` and the final phase halt on any wire nodes -/

theorem packSig_halts (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 := by
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1_w s hsp p hc hnarr t0 hpc0 hz0 hfr0
  obtain ⟨t1a, hs1a, hpc1a, hls1a, hwz1a, hfr1a⟩ := ps_q1a_w s hsp p hc hnarr t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t1b, hs1b, hpc1b, hls1b, hwz1b, hfr1b⟩ := ps_q1b_w s hsp p hc hnarr ht t1a hpc1a hls1a hwz1a hfr1a
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla⟩, hwz, hfr2⟩ := ps_q2_w s hsp p hc hctrs ht t1b hpc1b hls1b hwz1b hfr1b
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hfr3⟩ := ps_q3_w s hsp t2 hpc2 ls hlen hok hla hwz hfr2
  obtain ⟨t4, hs4, hpc4, ⟨_, _, _, hfr4⟩⟩ := ps_walk_loop_w s hsp p hnarr 181 0 rfl (by norm_num) t3 hpc3
    ⟨h9, h18, h19, hfr3⟩
  rw [pwsum_walk] at hs4
  obtain ⟨t, hs5, hpc5⟩ := ps_q5_w s hsp t4 hpc4 hfr4
  exact ⟨t, Steps.of_eq (((((((hs0.trans hs1).trans hs1a).trans hs1b).trans hs2).trans hs3).trans hs4).trans hs5) rfl rfl,
    hpc5⟩

/-- `call pack_sig` + `li t0, 1; li a0, 0` reach the halting `ecall` from `0x157c` for ANY wire nodes in `NARR`
    (carried `auth[l][0]` & `auth[3][8]` slots storing `InMerkle` pre-strip nodes, counters in range), after
    exactly `FINAL_STEPS` steps / `FINAL_CYCLES` cycles. -/
theorem final_halts (s : MachineState) (hpc : s.pc = 0x157c#64) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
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
  obtain ⟨t1, hst1, hpc1⟩ := packSig_halts s1 rfl p hc hnarr1 hctrs1 ht1 hsp1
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
