import ShrincsGolfCandidate.Bgs4.Machine.SigPackCode

/-!
# `S = 2,874 B` `pack_sig` ↔ `Scheme.encodeSig` (`SigPack.lean`, gate carry + `U-T` HT carries)

`packSig_spec`: with the signer's FULL view `P` in `NARR` (`EncodableFull`: full Merkle nodes in the gate-carry
slot `40` and in the four HT-carry slots `32..35`), sign's `pack_sig` (`93` words at `SG_PC_pack_sig`) with its
stubs `pk2` (`35` words, `SG_PC_pk2`) and `gcpk` (`12` words, `SG_PC_gcpk`) writes the wire view
`wv P = gcStripSig (htCarryStripSig P)` as `encodeSig (wv P)` to `SIG = 80`:
0. zero `[LIMBS, WBUF_END)`;
1. Horner over the `175` node hi digits of wire nodes `179..0` (`SMALL` digits `182..8`; `R` = node `13` and the
   four HT-carried nodes `171..174` are skipped): `read_sig_node` + `muladd_limbs` by `150` (step-1 slots) / `69`;
   node `179`'s digit is `x >> 121` of the full gate-carry node (= the stripped node's `>> 105`); `j pk2`;
2. `pk2`: the four carried `sq` digits (`SMALL` digits `7..4`, layer `l = 3..0`, node `139 + htCarrySlot l`,
   `sq = (x >> 107) / T_l`, radix `htCarrySqRadix l`), then the four counters (radix `HT_PARAMS[l] + 64 =
   htMaxCtr l`); `j pack_sig + 160`;
3. copy the `37` limbs into `WBUF` (`SMALL` = bits `[0, 1182)`);
4. raw-stream walk over wire nodes `0..178` (`put_bits`: `13 × 121 | R 97 | 125 × 122 | Merkle 0..31 × 121 |
   carried 32..35 × 107 (the low bits of the full node = those of the stripped node) | 36..39 × 121`), then `gcpk`
   writes node `179` as the `105` bits `x >> 16`;
5. copy `2,874` bytes `WBUF → SIG`.
Exactly `92,735` steps / `113,597` cycles.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigPack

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
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

/-! ### The wire view `wv P` of the signer's full view `P` -/

/-- The transmitted (wire) view of the signer's full view `P`: HT carries stripped, then the gate carry. -/
abbrev wv (P : ParsedSig) : ParsedSig := gcStripSig (htCarryStripSig P)

theorem narrNodeOf_merkle (p : ParsedSig) {i k : Nat} (hi : i < 180) (h139 : 139 ≤ i) (hk : i - 139 = k)
    (hkm : k < MERKLE_SLOTS) : narrNodeOf p i = p.merkle ⟨k, hkm⟩ := by
  subst hk; unfold narrNodeOf; rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos hi]

theorem narrNodeOf_wv_lo (P : ParsedSig) {i : Nat} (hi : i < 139) : narrNodeOf (wv P) i = narrNodeOf P i := by
  unfold narrNodeOf
  split_ifs <;> first | rfl | omega

theorem wv_merkle_gc (P : ParsedSig) :
    (wv P).merkle ⟨GC_SLOT, by decide⟩ = gcStrip (P.merkle ⟨GC_SLOT, by decide⟩) := by
  rw [gcStripSig_merkle_gc, htCarryStripSig_merkle_gc]

theorem wv_merkle_plain (P : ParsedSig) {k : Fin MERKLE_SLOTS} (hk : k.val ≠ GC_SLOT)
    (hc : merkleCarryLayer k.val = none) : (wv P).merkle k = P.merkle k := by
  rw [gcStripSig_merkle_ne _ hk, htCarryStripSig_merkle_none _ hc]

theorem wv_merkle_carry (P : ParsedSig) {l : Nat} (hl : l < 4) :
    (wv P).merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩ =
      htCarryStrip l (P.merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩) := by
  rw [gcStripSig_merkle_ne _ (htCarrySlot_ne_gc l), htCarryStripSig_merkle_carry _ hl]

/-- HT layer whose digest carry the wire node `i ∈ [171, 175)` holds (Merkle slot `i - 139 = htCarrySlot l`). -/
def narrLayer (i : Nat) : Nat := if i = 171 then 3 else i - 172

theorem narrLayer_lt {i : Nat} (h2 : i < 175) : narrLayer i < 4 := by
  unfold narrLayer; split_ifs <;> omega

theorem htCarrySlot_narrLayer {i : Nat} (h1 : 171 ≤ i) (h2 : i < 175) : htCarrySlot (narrLayer i) = i - 139 := by
  rw [htCarrySlot_eq]; unfold narrLayer htCarryLevel; split_ifs <;> omega

theorem narrNodeOf_wv_gc (P : ParsedSig) : narrNodeOf (wv P) 179 = gcStrip (narrNodeOf P 179) := by
  have hm : GC_SLOT < MERKLE_SLOTS := by decide
  rw [narrNodeOf_merkle (wv P) (i := 179) (by decide) (by decide) (by decide) hm,
    narrNodeOf_merkle P (i := 179) (by decide) (by decide) (by decide) hm, wv_merkle_gc]

theorem narrNodeOf_wv_carry (P : ParsedSig) {i : Nat} (h1 : 171 ≤ i) (h2 : i < 175) :
    narrNodeOf (wv P) i = htCarryStrip (narrLayer i) (narrNodeOf P i) := by
  have hl := narrLayer_lt h2
  have hs := htCarrySlot_narrLayer h1 h2
  rw [narrNodeOf_merkle (wv P) (i := i) (by omega) (by omega) hs.symm (htCarrySlot_lt _),
    narrNodeOf_merkle P (i := i) (by omega) (by omega) hs.symm (htCarrySlot_lt _), wv_merkle_carry P hl]

theorem narrNodeOf_wv_plain (P : ParsedSig) {i : Nat} (hi : i < 179) (hc : ¬ (171 ≤ i ∧ i < 175)) :
    narrNodeOf (wv P) i = narrNodeOf P i := by
  by_cases h139 : i < 139
  · exact narrNodeOf_wv_lo P h139
  · have hm : i - 139 < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
    rw [narrNodeOf_merkle (wv P) (i := i) (by omega) (by omega) rfl hm,
      narrNodeOf_merkle P (i := i) (by omega) (by omega) rfl hm]
    exact wv_merkle_plain P (show i - 139 ≠ GC_SLOT by unfold GC_SLOT; omega)
      (merkleCarryLayer_none.mpr (show i - 139 < 32 ∨ 36 ≤ i - 139 by omega))

/-- Bits `j < wireW i` of `NARR[i]` (full view) are those of the wire node `i` (`i < 179`): the carried nodes
    `171..174` go out as `107` low bits, which `htCarryStrip` keeps. -/
theorem narr_wire_bit (P : ParsedSig) (hP : EncodableFull P) {i j : Nat} (hi : i < 179) (hj : j < wireW i) :
    (narrNodeOf P i).getLsbD j = (narrNodeOf (wv P) i).getLsbD j := by
  by_cases hc : 171 ≤ i ∧ i < 175
  · rw [narrNodeOf_wv_carry P hc.1 hc.2]
    have hw : wireW i = 107 := by unfold wireW wireNb; split_ifs <;> omega
    have hx : InMerkle (narrNodeOf P i) := by
      rw [narrNodeOf_merkle P (i := i) (by omega) (by omega) rfl (by unfold MERKLE_SLOTS; omega)]
      exact hP.2.2.2 _
    unfold htCarryStrip
    rw [ofParts_getLsbD (carried_fits _) _ (htCarrySq_lt _ hx) (by unfold HT_CARRY_LO; omega),
      BitVec.getLsbD_setWidth]
    simp [show j < HT_CARRY_LO by unfold HT_CARRY_LO; omega]
  · rw [narrNodeOf_wv_plain P hi hc]

/-! ### Phase 1: Horner over the `175` node hi digits (`1 + 175 × 330 + 4 × 7 + 4` steps) -/

/-- `SMALL` index of the hi digit of wire node `n` (`n ≠ 13, 171..174`); for every `n ≤ 180` the first `SMALL` index
    of the nodes `≥ n` (`R` and the four carried nodes contribute no node digit). -/
def hidx (n : Nat) : Nat := if n ≤ 13 then n + 8 else if n ≤ 171 then n + 7 else if n ≤ 175 then 178 else n + 3

theorem hidx_succ {i : Nat} (hR : i ≠ 13) (hc : ¬ (171 ≤ i ∧ i < 175)) : hidx (i + 1) = hidx i + 1 := by
  unfold hidx; split_ifs <;> omega

theorem hidx_succ_c {i : Nat} (hc : 171 ≤ i ∧ i < 175) : hidx (i + 1) = hidx i := by
  unfold hidx; split_ifs <;> omega

theorem hidx_range {i : Nat} (hi : i < 180) : 8 ≤ hidx i ∧ hidx i < 183 := by
  unfold hidx; split_ifs <;> omega

theorem hidx_lt21 {i : Nat} (hi : i < 180) : hidx i < 21 ↔ i < 13 := by
  unfold hidx; split_ifs <;> omega

theorem wireNb_plain {i : Nat} (hc : ¬ (171 ≤ i ∧ i < 175)) : wireNb i = 57 ∨ wireNb i = 58 := by
  unfold wireNb; rw [if_neg hc]; split_ifs <;> simp

/-- The `SMALL` hi digit of wire node `i` (`i ≠ 13`, not carried) of the wire view is the machine's
    `NARR[i] / 2^(64 + wireNb i)` of the FULL node (for `i = 179`: `x >> 121` = `gcStrip x >> 105`). -/
theorem smallDigit_hor (P : ParsedSig) {i : Nat} (hi : i < 180) (hR : i ≠ 13) (hc : ¬ (171 ≤ i ∧ i < 175)) :
    (smallDigits (wv P)).getD (hidx i) 0 = (narrNodeOf P i).toNat / 2 ^ (64 + wireNb i) := by
  have hr := hidx_range hi
  rw [smallDigits_getD (wv P) hr.2]
  by_cases h13 : i < 13
  · have e1 : hidx i = 8 + i := by unfold hidx; rw [if_pos (by omega)]; omega
    have e2 : narrNodeOf P i = P.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by
      unfold narrNodeOf; rw [dif_pos h13]
    have e3 : 64 + wireNb i = 121 := by unfold wireNb; rw [if_pos h13]
    rw [e1, e2, e3]
    exact smallDigitAt_step1 (wv P) ⟨i, by unfold STEP1_SLOTS; omega⟩
  · by_cases h139 : i < 139
    · have e1 : hidx i = 21 + (i - 14) := by unfold hidx; split_ifs <;> omega
      have e2 : narrNodeOf P i = P.chains ⟨i - 14, by unfold CHAIN_SLOTS; omega⟩ := by
        unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_pos h139]
      have e3 : 64 + wireNb i = 122 := by unfold wireNb; rw [if_neg h13, if_pos h139]
      rw [e1, e2, e3]
      exact smallDigitAt_chain (wv P) ⟨i - 14, by unfold CHAIN_SLOTS; omega⟩
    · have hk : i - 139 < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
      have e3 : 64 + wireNb i = 121 := by unfold wireNb; rw [if_neg h13, if_neg h139, if_neg hc]
      have e1 : hidx i = merkleSmallIdx (i - 139) := by unfold hidx merkleSmallIdx; split_ifs <;> omega
      rw [e1, smallDigitAt_merkle (wv P) hk, e3]
      by_cases h179 : i = 179
      · subst h179
        rw [narrNodeOf_merkle P (i := 179) (by decide) (by decide) rfl hk]
        show ((wv P).merkle ⟨GC_SLOT, by decide⟩).toNat / 2 ^ merkleLoBits GC_SLOT =
          (P.merkle ⟨GC_SLOT, by decide⟩).toNat / 2 ^ 121
        rw [wv_merkle_gc, merkleLoBits_gc, gcStrip_toNat, Nat.div_div_eq_div_mul,
          show (2 : Nat) ^ 16 * 2 ^ 105 = 2 ^ 121 by norm_num]
      · rw [narrNodeOf_merkle P (i := i) (by omega) (by omega) rfl hk,
          wv_merkle_plain P (show i - 139 ≠ GC_SLOT by unfold GC_SLOT; omega)
            (merkleCarryLayer_none.mpr (show i - 139 < 32 ∨ 36 ≤ i - 139 by omega)),
          show merkleLoBits (i - 139) = 121 by unfold merkleLoBits; split_ifs <;> omega]

/-- The radix of `SMALL` digit `hidx i`: `150` for step-1 slots (`i < 13`), `69` otherwise. -/
theorem smallRadix_hor {i : Nat} (hi : i < 180) :
    smallRadices.getD (hidx i) 0 = if i < 13 then 150 else 69 := by
  have hr := hidx_range hi
  have h21 := hidx_lt21 hi
  rw [show hidx i = 4 + (hidx i - 4) by omega, smallRadices_getD_hi (by omega)]
  unfold hiRad
  rw [if_neg (by omega)]
  by_cases h13 : i < 13
  · rw [if_pos (by omega), if_pos h13]
  · rw [if_neg (by omega), if_neg h13]


theorem hidx_succ_skip {i : Nat} (h : i = 13 ∨ (171 ≤ i ∧ i < 175)) : hidx (i + 1) = hidx i := by
  unfold hidx; split_ifs <;> omega

/-- One Horner step `acc ← acc · r_d + x_d` keeps the limb vector exact (no carry out). -/
theorem horner_step (p : ParsedSig) (hp : Encodable p) {d : Nat} (hd : d < 183) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls)
    (hval : FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (d + 1)) ((smallDigits p).drop (d + 1))) :
    (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 ∧
    FracCodec.ofLimbs (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 =
      FracCodec.encode (smallRadices.drop d) ((smallDigits p).drop d) := by
  have hv := valid_smallDigits hp
  obtain ⟨_, hlt⟩ := (valid_iff_getD _ _).mp hv
  have hxr : (smallDigits p).getD d 0 < smallRadices.getD d 0 := hlt d (by rw [smallDigits_length]; omega)
  have hr := smallRadices_getD_le hd
  have hrD : smallRadices.getD d 0 ≤ 2 ^ 32 := le_trans hr (by norm_num)
  have hxc : (smallDigits p).getD d 0 < 2 ^ 32 := by omega
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hrD hok hxc
  have hspec := FracCodec.mulAddLimbs32_spec (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)
  have henc := encode_drop_succ (rs := smallRadices) (xs := smallDigits p) (i := d)
    (by rw [smallRadices_length]; omega) (by rw [smallDigits_length]; omega)
  have hbound := encode_drop_lt hv smallRadices_pos d
  have hP : smallRadices.prod < 2 ^ (32 * ls.length) := by
    rw [hlen]; unfold N_LIMBS
    exact lt_trans smallRadices_prod_lt (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hE : FracCodec.ofLimbs ls * smallRadices.getD d 0 + (smallDigits p).getD d 0 =
      FracCodec.encode (smallRadices.drop d) ((smallDigits p).drop d) := by rw [henc, hval]; ring
  rw [hE] at hspec
  have hc0 : (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).2 = 0 := by
    rcases Nat.eq_zero_or_pos (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).2
      with h | h
    · exact h
    · exfalso
      have h1 := Nat.le_mul_of_pos_right (2 ^ (32 * ls.length)) h
      omega
  refine ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok', ?_⟩
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hspec
  exact hspec


/-- Horner invariant at the loop head (`pcP 10`, `s1 = i`): the limbs hold the encoding of the wire view's `SMALL`
    digits from `hidx (i + 1)` on. -/
def HorInv (s0 : MachineState) (P : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (hidx (i + 1)))
      ((smallDigits (wv P)).drop (hidx (i + 1)))) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_hor_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hp : Encodable (wv P))
    (hnarr : NarrSigAt s0 P) (i : Nat) (hi : i ≤ 179) (u : MachineState) (hpc : u.pc = pcP 10)
    (hinv : HorInv s0 P i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 33) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (hidx i)) ((smallDigits (wv P)).drop (hidx i))) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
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
  -- the common tail `addi s1, s1, -1; bgez s1, ps_hor` (words `31..32`)
  have htail : ∀ w : MachineState, w.pc = pcP 31 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 33) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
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
  by_cases hR : i = 13
  · rw [if_pos hR] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by rw [hR]; try rfl) (by rw [hR]; try rfl), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1, ?_⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
    rw [hval, hidx_succ_skip (Or.inl hR)]
  · rw [if_neg hR] at hu0pc
    have hst1 := symRun_reloc psS12 psI12 (CodeAt.sub codeAt_ps 12 3 (by decide)) u0 hu0pc trivial
    set u1 := psS12.res.st.toState u0 (psS12.res.pc.eval u0 + (pcP 12 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x5] u0 u1 := SymState.regsPreserved psP12 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM12 u0 _
    have hfr1 := hfr0.step hsp (c := [.x5]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hu0x9]
    have hu1pc : u1.pc = (if 171 ≤ i ∧ i < 175 then pcP 31 else pcP 15) := by
      simp only [hu1, SymState.toState_pc, psS12.res, E.eval, CmpOp.eval, BinOp.eval, hu0x9]
      by_cases hc : 171 ≤ i ∧ i < 175
      · rw [carried_ult_t hc, if_pos hc]; decide
      · rw [carried_ult_f (by omega) hc, if_neg hc]; decide
    by_cases hc : 171 ≤ i ∧ i < 175
    · rw [if_pos hc] at hu1pc
      obtain ⟨v, hs2, hpc2, hx9, hm2, hfr2⟩ := htail u1 hu1pc hu1x9 hfr1
      refine ⟨v, Steps.of_eq ((hst0.trans hst1).trans hs2) (by simp only [hcost, hR, hc]; rfl)
        (by simp only [hcostc, hR, hc]; rfl), hpc2, hx9,
        ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1) hm2, ?_⟩,
        fun k hk => by rw [hm2, hm1, hm0]; exact hwz k hk, hfr2⟩
      rw [hval, hidx_succ_skip (Or.inr hc)]
    · rw [if_neg hc] at hu1pc
      have hi' : i < 180 := by omega
      have hst2 := symRun_reloc psS15 psI15 (CodeAt.sub codeAt_ps 15 1 (by decide)) u1 hu1pc trivial
      set u2 := psS15.res.st.toState u1 (psS15.res.pc.eval u1 + (pcP 15 - 0x1000#64)) with hu2
      have hr2 : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved psP15 u1 _
      have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM15 u1 _
      have hu2pc : u2.pc = pcP 16 := by simp only [hu2, SymState.toState_pc, psS15.res, E.eval]; decide
      have hfr2 := hfr1.step hsp (c := [.x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
      obtain ⟨u3, hs3, hpc3, h14, h15, h16, hr3, hm3, hfr3⟩ := ps_call_rsn s0 hsp 16 0xf34ff0ef#32 0x1ff734#21 rfl rfl
        (by decide) (by norm_num) u2 hu2pc hfr2 i (by unfold N_NARR; omega)
        (by simp only [hu2, SymState.toState_getReg, psS15.res, RegFile.get, E.eval, hu1x9]) (narrNodeOf P i)
        (hfr2.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
      have hst4 := symRun_reloc psS17 psI17 (CodeAt.sub codeAt_ps 17 13 (by decide)) u3 hpc3 trivial
      set u4 := psS17.res.st.toState u3 (psS17.res.pc.eval u3 + (pcP 17 - 0x1000#64)) with hu4
      have hr4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u3 u4 := SymState.regsPreserved psP17 u3 _
      have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil psM17 u3 _
      have hu4pc : u4.pc = pcP 30 := by simp only [hu4, SymState.toState_pc, psS17.res, E.eval]; decide
      have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hu1x9]
      have hnb := wireNb_plain hc
      have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
      have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      have hdig : u4.getReg .x11 = BitVec.ofNat 64 ((smallDigits (wv P)).getD (hidx i) 0) := by
        simp only [hu4, SymState.toState_getReg, psS17.res, RegFile.get, E.eval, hu3x9]
        rw [kindNb_eval i (by omega) hc, h15, h16]
        simp only [BinOp.eval, hsh1, hsub, hsh2]
        rw [hiDigit_regs _ _ hnb, smallDigit_hor P hi' hR hc]
      have hrad : u4.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (hidx i) 0) := by
        rw [smallRadix_hor hi']
        simp only [hu4, SymState.toState_getReg, psS17.res, RegFile.get, E.eval, hu3x9]
        rw [sltu13_eval i (by omega)]
        by_cases h13 : i < 13
        · simp only [h13, ↓reduceIte]; decide
        · simp only [h13, ↓reduceIte]; decide
      have hfr4 := hfr3.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr4
        (fun a _ => hm4 a)
      have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
      have hhr := hidx_range hi'
      obtain ⟨u5, hs5, hpc5, hla5, hr5, hm5, hfr5⟩ := ps_call_muladd s0 hsp 30 0xf09ff0ef#32 0x1fff08#21 rfl rfl
        (by decide) (by norm_num) u4 hu4pc hfr4 _ _ (le_trans (smallRadices_getD_le hhr.2) (by norm_num))
        (lt_of_lt_of_le (hsx.2 (hidx i) (by rw [smallDigits_length]; exact hhr.2))
          (le_trans (smallRadices_getD_le hhr.2) (by norm_num))) ls hlen hok
        (fun j hj => by
          rw [getWord32_congr hm4, getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1,
            getWord32_congr hm0]
          exact hla j hj) hrad hdig
      have hu5x9 : u5.getReg .x9 = BitVec.ofNat 64 i := by rw [hr5 .x9 (by decide), hr4 .x9 (by decide), hu3x9]
      obtain ⟨v, hs6, hpc6, hx9, hm6, hfr6⟩ := htail u5 hpc5 hu5x9 hfr5
      obtain ⟨hlen', hok', hval'⟩ := horner_step (wv P) hp (d := hidx i) hhr.2 hlen hok
        (by rw [hval, hidx_succ hR hc])
      refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6)
        (by simp only [hcost, hR, hc]; rfl) (by simp only [hcostc, hR, hc]; rfl), hpc6, hx9,
        ⟨_, hlen', hok', LimbsAt.of_getMem' hla5 hm6, hval'⟩, ?_, hfr6⟩
      intro k hk
      rw [hm6, hm5 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm4, hm3, hm2, hm1, hm0]; exact hwz k hk

theorem ps_hor_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hp : Encodable (wv P))
    (hnarr : NarrSigAt s0 P) :
    ∀ i, i ≤ 179 → ∀ u : MachineState, u.pc = pcP 10 → HorInv s0 P i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 33 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 8) ((smallDigits (wv P)).drop 8)) ∧
        WbufZero v ∧ PsFrame s0 v := by
  intro i
  induction i with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_hor_iter s0 hsp P hp hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, hs, hpc1, hls, hwz, hfr⟩
  | succ i ih =>
    intro hi u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_hor_iter s0 hsp P hp hnarr (i + 1) hi u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, hs.trans hs2, hpc2, hres⟩

theorem ps_q1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hp : Encodable (wv P))
    (hnarr : NarrSigAt s0 P) (u : MachineState) (hpc : u.pc = pcP 9)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 57783 77733 v ∧ v.pc = pcP 33 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 8) ((smallDigits (wv P)).drop 8)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS9 psI9 (CodeAt.sub codeAt_ps 9 1 (by decide)) u hpc trivial
  set u0 := psS9.res.st.toState u (psS9.res.pc.eval u + (pcP 9 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP9 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM9 u _
  have hu0pc : u0.pc = pcP 10 := by simp only [hu0, SymState.toState_pc, psS9.res, E.eval]; decide
  have hinv : HorInv s0 P 179 u0 := by
    refine ⟨?_, ⟨List.replicate 37 0, by simp [N_LIMBS], fun l hl => ?_,
      LimbsAt.of_getMem' (limbsAt_zero hz) hm0, ?_⟩, fun k hk => ?_,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS9.res, RegFile.get, E.eval] <;> try rfl
    · rw [List.eq_of_mem_replicate hl]; norm_num
    · rw [show hidx (179 + 1) = 183 from rfl, List.drop_eq_nil_of_le (by rw [smallRadices_length]),
        FracCodec.encode_nil_left]
      simp [FracCodec.ofLimbs]
    · rw [hm0, show wbufW k = BitVec.ofNat 64 (0x4800 + 8 * (256 + k)) by unfold wbufW; congr 1; omega]
      exact hz (256 + k) (by omega)
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_hor_loop s0 hsp P hp hnarr 179 le_rfl u0 hu0pc hinv
  rw [hsum_180.1, hsum_180.2] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩


/-! ### Phase 2: `pk2` — the four carried `sq` digits (`SMALL` `7..4`), then the four counters (`SMALL` `3..0`) -/

/-- The carried `sq` digit of layer `l` (`SMALL` digit `4 + l`) of the wire view is `htCarrySq l` of the full node
    in `NARR[sqNode l]`. -/
theorem sqDigit (P : ParsedSig) (hP : EncodableFull P) {l : Nat} (hl : l < 4) :
    (smallDigits (wv P)).getD (4 + l) 0 = htCarrySq l (narrNodeOf P (sqNode l)) := by
  have hx : InMerkle (P.merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩) := hP.2.2.2 _
  have hsr := sqNode_range hl
  rw [smallDigits_getD _ (by omega), ← merkleSmallIdx_carry hl, smallDigitAt_merkle (wv P) (htCarrySlot_lt l),
    merkleLoBits_carry, wv_merkle_carry P hl, htCarryStrip_toNat l hx,
    narrNodeOf_merkle P (i := sqNode l) (by omega) (by omega) (by rw [sqNode_eq hl]; omega) (htCarrySlot_lt l),
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.zero_add]

theorem sqRadix {l : Nat} (hl : l < 4) : smallRadices.getD (4 + l) 0 = htCarrySqRadix l := by
  rw [smallRadices_getD_hi (by omega)]; unfold hiRad; rw [if_pos hl]

def SqInv (s0 : MachineState) (P : ParsedSig) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + l + 1)) ((smallDigits (wv P)).drop (4 + l + 1))) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_sq_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hP : EncodableFull P)
    (hp : Encodable (wv P)) (hnarr : NarrSigAt s0 P) (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcK 1)
    (hinv : SqInv s0 P l u) :
    ∃ v, Steps signImage u 328 445 v ∧ v.pc = (if 1 ≤ l then pcK 1 else pcK 22) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + l)) ((smallDigits (wv P)).drop (4 + l))) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have hsr := sqNode_range hl
  have hst0 := symRun_reloc pkS1 pkI1 (CodeAt.sub codeAt_pk 1 4 (by decide)) u hpc trivial
  set u0 := pkS1.res.st.toState u (pkS1.res.pc.eval u + (pcK 1 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x10] u u0 := SymState.regsPreserved pkP1 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil pkM1 u _
  have hu0pc : u0.pc = pcK 5 := by simp only [hu0, SymState.toState_pc, pkS1.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x5, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 l := by rw [hr0 .x9 (by decide), h9]
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := pk_call_rsn s0 hsp 5 0x96dfe0ef#32 0x1fe96c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (sqNode l) (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, pkS1.res, RegFile.get, E.eval, h9]; exact sq_node_eval hl)
    (narrNodeOf P (sqNode l)) (hfr0.narr hsp (by unfold N_NARR; omega) (hnarr _ (by unfold N_NARR; omega)))
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hu0x9]
  have hst2 := symRun_reloc pkS6 pkI6 (CodeAt.sub codeAt_pk 6 13 (by decide)) u1 hpc1 trivial
  set u2 := pkS6.res.st.toState u1 (pkS6.res.pc.eval u1 + (pcK 6 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11] u1 u2 := SymState.regsPreserved pkP6 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil pkM6 u1 _
  have hu2pc : u2.pc = pcK 19 := by simp only [hu2, SymState.toState_pc, pkS6.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x5, .x6, .x7, .x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hrad : u2.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (4 + l) 0) := by
    rw [sqRadix hl]
    simp only [hu2, SymState.toState_getReg, pkS6.res, RegFile.get, E.eval, hu1x9]; exact sq_rad_eval hl
  have hdig : u2.getReg .x11 = BitVec.ofNat 64 ((smallDigits (wv P)).getD (4 + l) 0) := by
    rw [sqDigit P hP hl]
    simp only [hu2, SymState.toState_getReg, pkS6.res, RegFile.get, E.eval, hu1x9, h15, h16]
    exact sq_div_eval _ hl
  have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
  obtain ⟨u3, hs3, hpc3, hla3, hr3, hm3, hfr3⟩ := pk_call_muladd s0 hsp 19 0x940ff0ef#32 0x1ff140#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (lt_of_lt_of_le (hsx.2 (4 + l) (by rw [smallDigits_length]; omega))
      (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj) hrad hdig
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 l := by rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hu1x9]
  have hst4 := symRun_reloc pkS20 pkI20 (CodeAt.sub codeAt_pk 20 2 (by decide)) u3 hpc3 trivial
  set v := pkS20.res.st.toState u3 (pkS20.res.pc.eval u3 + (pcK 20 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9] u3 v := SymState.regsPreserved pkP20 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil pkM20 u3 _
  obtain ⟨hlen', hok', hval'⟩ := horner_step (wv P) hp (d := 4 + l) (by omega) hlen hok hval
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla3 hm4, hval'⟩, ?_, ?_⟩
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

theorem ps_sq_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hP : EncodableFull P)
    (hp : Encodable (wv P)) (hnarr : NarrSigAt s0 P) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcK 1 → SqInv s0 P l u →
      ∃ v, Steps signImage u (328 * (l + 1)) (445 * (l + 1)) v ∧ v.pc = pcK 22 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits (wv P)).drop 4)) ∧
        WbufZero v ∧ PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_sq_iter s0 hsp P hP hp hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, by simpa using hs, hpc1, hls, hwz, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_sq_iter s0 hsp P hP hp hnarr (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hres⟩

def CtrInvP (s0 : MachineState) (P : ParsedSig) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (l + 1)) ((smallDigits (wv P)).drop (l + 1))) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hp : Encodable (wv P))
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (P.ctrsHt l)) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcK 23) (hinv : CtrInvP s0 P l u) :
    ∃ v, Steps signImage u 311 422 v ∧ v.pc = (if 1 ≤ l then pcK 23 else pcK 34) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop l) ((smallDigits (wv P)).drop l)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hobl : pkS23.res.obligs u := by
    simp only [Result.obligs, pkS23.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h3, h7]
    rw [ctr_addr, hp_addr_nat]
    exact ⟨accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega),
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst0 := symRun_reloc pkS23 pkI23 (CodeAt.sub codeAt_pk 23 8 (by decide)) u hpc hobl
  set u0 := pkS23.res.st.toState u (pkS23.res.pc.eval u + (pcK 23 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved pkP23 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil pkM23 u _
  have hu0pc : u0.pc = pcK 31 := by simp only [hu0, SymState.toState_pc, pkS23.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, pkS23.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr', HtParamsTableAt.radix (hfr.htParams hsp ht) hl, smallRadices_getD_lo hl] <;> rfl
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits (wv P)).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, pkS23.res, RegFile.get, E.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo (wv P) hl] <;> rfl
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := pk_call_muladd s0 hsp 31 0x910ff0ef#32 0x1ff110#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (lt_of_lt_of_le (hsx.2 l (by rw [smallDigits_length]; omega))
      (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc pkS32 pkI32 (CodeAt.sub codeAt_pk 32 2 (by decide)) u1 hpc1 trivial
  set v := pkS32.res.st.toState u1 (pkS32.res.pc.eval u1 + (pcK 32 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved pkP32 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil pkM32 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok', hval'⟩ := horner_step (wv P) hp (d := l) (by omega) hlen hok hval
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2, hval'⟩, ?_, ?_⟩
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

theorem ps_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hp : Encodable (wv P))
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (P.ctrsHt l)) (ht : HtParamsTableAt s0) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcK 23 → CtrInvP s0 P l u →
      ∃ v, Steps signImage u (311 * (l + 1)) (422 * (l + 1)) v ∧ v.pc = pcK 34 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = smallOf (wv P)) ∧ WbufZero v ∧ PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, ⟨ls, hl1, hl2, hl3, hl4⟩, hwz, hfr⟩ := ps_ctr_iter s0 hsp P hp hctrs ht 0 (by norm_num) u
      hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, by simpa using hs, hpc1, ⟨ls, hl1, hl2, hl3, by rw [hl4]; rfl⟩, hwz, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_ctr_iter s0 hsp P hp hctrs ht (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hres⟩

/-- Phase 2: `j pk2`, the `sq` loop, the counter loop, `j pack_sig + 160` (`2,560` steps / `3,472` cycles). -/
theorem ps_q2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hP : EncodableFull P)
    (hp : Encodable (wv P)) (hnarr : NarrSigAt s0 P)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (P.ctrsHt l)) (ht : HtParamsTableAt s0)
    (u : MachineState) (hpc : u.pc = pcP 33)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 8) ((smallDigits (wv P)).drop 8))
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 2560 3472 v ∧ v.pc = pcP 40 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = smallOf (wv P)) ∧ WbufZero v ∧ PsFrame s0 v := by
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
  obtain ⟨ls, hl1, hl2, hl3, hl4⟩ := hls
  have hinv1 : SqInv s0 P 3 u1 := by
    refine ⟨?_, ⟨ls, hl1, hl2, LimbsAt.of_getMem' (LimbsAt.of_getMem' hl3 hm0) hm1, by rw [hl4]⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk,
      hfr0.step hsp (c := [.x9]) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩
    simp only [hu1, SymState.toState_getReg, pkS0.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u2, hs2, hpc2, ⟨ls2, hm21, hm22, hm23, hm24⟩, hwz2, hfr2⟩ :=
    ps_sq_loop s0 hsp P hP hp hnarr 3 (by norm_num) u1 hu1pc hinv1
  have hst3 := symRun_reloc pkS22 pkI22 (CodeAt.sub codeAt_pk 22 1 (by decide)) u2 hpc2 trivial
  set u3 := pkS22.res.st.toState u2 (pkS22.res.pc.eval u2 + (pcK 22 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x9] u2 u3 := SymState.regsPreserved pkP22 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil pkM22 u2 _
  have hu3pc : u3.pc = pcK 23 := by simp only [hu3, SymState.toState_pc, pkS22.res, E.eval]; decide
  have hinv3 : CtrInvP s0 P 3 u3 := by
    refine ⟨?_, ⟨ls2, hm21, hm22, LimbsAt.of_getMem' hm23 hm3, by rw [hm24]⟩,
      fun k hk => by rw [hm3]; exact hwz2 k hk,
      hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
    simp only [hu3, SymState.toState_getReg, pkS22.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u4, hs4, hpc4, ⟨ls4, h41, h42, h43, h44⟩, hwz4, hfr4⟩ :=
    ps_ctr_loop s0 hsp P hp hctrs ht 3 (by norm_num) u3 hu3pc hinv3
  have hst5 := symRun_reloc pkS34 pkI34 (CodeAt.sub codeAt_pk 34 1 (by decide)) u4 hpc4 trivial
  set v := pkS34.res.st.toState u4 (pkS34.res.pc.eval u4 + (pcK 34 - 0x1000#64)) with hv
  have hr5 : RegsPreserved [] u4 v := SymState.regsPreserved pkP34 u4 _
  have hm5 : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil pkM34 u4 _
  refine ⟨v, Steps.of_eq (((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hst5) rfl rfl, ?_,
    ⟨ls4, h41, h42, LimbsAt.of_getMem' h43 hm5, h44⟩, fun k hk => by rw [hm5]; exact hwz4 k hk,
    hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
  simp only [hv, SymState.toState_pc, pkS34.res, E.eval]; decide

/-! ### Phase 3: `LIMBS → WBUF` (`225` steps) -/

theorem ps_q3 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hp : Encodable (wv P))
    (u : MachineState) (hpc : u.pc = pcP 40) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls) (hval : FracCodec.ofLimbs ls = smallOf (wv P)) (hwz : WbufZero u)
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 225 225 v ∧ v.pc = pcP 55 ∧ v.getReg .x9 = BitVec.ofNat 64 0 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos 0) ∧ v.getReg .x19 = BitVec.ofNat 64 179 ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos 0 then sigBit (wv P) b else false)) ∧ PsFrame s0 v := by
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
  have hsmall := smallOf_lt hp
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS52.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · intro b hb
    unfold WbufBit; rw [hm4]
    have := hwb2 b hb; unfold WbufBit at this; rw [this, wirePos_0, hval]
    by_cases hlt : b < 1182
    · rw [if_pos (by omega), if_pos hlt, sigBit_small (wv P) hlt]
    · rw [if_neg hlt]
      by_cases h2 : b < 32 * (36 + 1)
      · rw [if_pos h2]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hsmall (Nat.pow_le_pow_right (by decide) (by omega)))
      · rw [if_neg h2]


/-! ### Phase 4: the raw-stream walk over wire nodes `0..178` (`179 × 69 + 5` steps), then `gcpk` (node `179`) -/

def PWalkInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 179 ∧
  (∀ b < 23552, WbufBit u b = (if b < wirePos i then sigBit p b else false)) ∧ PsFrame s0 u

theorem wireW_le (i : Nat) : wireW i ≤ 122 := by unfold wireW wireNb; split_ifs <;> omega

/-- Words `55..60`: `read_sig_node(s1)`, `put_bits(s2, 64, lo0)`. -/
theorem ps_walk_pre (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hP : EncodableFull P)
    (hnarr : NarrSigAt s0 P) (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcP 55)
    (hinv : PWalkInv s0 (wv P) i u) :
    ∃ v, Steps signImage u 33 33 v ∧ v.pc = pcP 61 ∧
      v.getReg .x15 = nodeLo1 (narrNodeOf P i) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
      v.getReg .x19 = BitVec.ofNat 64 179 ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos i + 64 then sigBit (wv P) b else false)) ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hwb, hfr⟩ := hinv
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
    (by simp only [hu0, SymState.toState_getReg, psS55.res, RegFile.get, E.eval, h9]) (narrNodeOf P i)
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
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 (narrNodeOf P i)) (by omega) (by norm_num)
    le_rfl
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, h14])
  have hu3 : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u1 u3 :=
    (RegsPreserved.sigCat hr2 hr3).mono (by decide)
  have hwb3 := wbuf_put_step (wv P) (wirePos i) 64 (nodeLo0 (narrNodeOf P i)) hput
    (fun b hb => by unfold WbufBit; rw [hm2, hm1, hm0]; exact hwb b hb)
    (fun j hj => by
      rw [nodeLo0_getLsbD _ hj, narr_wire_bit P hP hi (by omega), sigBit_wire (wv P) (by omega) (by omega)])
  refine ⟨u3, Steps.of_eq (((hst0.trans hs1).trans hst2).trans hs3) rfl rfl, hpc3, ?_, ?_, ?_, ?_, hwb3, hfr3⟩
  · rw [hu3 .x15 (by decide), h15]
  · rw [hu3 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  · rw [hu3 .x18 (by decide), hu1x18]
  · rw [hu3 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]

/-- Words `61..71`: `a1 = wireW i - 64` (`kind_nb`; `33` for `R`, `43` for the HT-carried nodes). -/
theorem ps_walk_kind (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i < 179) (u : MachineState)
    (hpc : u.pc = pcP 61) (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (hfr : PsFrame s0 u) :
    ∃ v k, Steps signImage u k k v ∧ k + 60 = pwcost i ∧ v.pc = pcP 72 ∧
      v.getReg .x11 = BitVec.ofNat 64 (wireW i - 64) ∧ RegsPreserved [.x5, .x6, .x11] u v ∧
      (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS61 psI61 (CodeAt.sub codeAt_ps 61 6 (by decide)) u hpc trivial
  set u0 := psS61.res.st.toState u (psS61.res.pc.eval u + (pcP 61 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x11] u u0 := SymState.regsPreserved psP61 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM61 u _
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  have hu0pc : u0.pc = (if i = 13 then pcP 67 else pcP 68) := by
    simp only [hu0, SymState.toState_pc, psS61.res, E.eval, CmpOp.eval, BinOp.eval, h9]
    by_cases hR : i = 13
    · subst hR; decide
    · simp only [bne_iff_ne.mpr (r_ne (by omega) hR), ↓reduceIte, if_neg hR]; decide
  -- words `68..70`: `addi t0, s1, -171; sltiu t0, t0, 4; beqz t0, w72`
  have h68 : ∀ w : MachineState, w.pc = pcP 68 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ w', Steps signImage w 3 3 w' ∧ w'.pc = (if 171 ≤ i ∧ i < 175 then pcP 71 else pcP 72) ∧
        RegsPreserved [.x5] w w' ∧ (∀ a, w'.getMem a = w.getMem a) ∧ PsFrame s0 w' := by
    intro w hw hw9 hwfr
    have hst := symRun_reloc psS68 psI68 (CodeAt.sub codeAt_ps 68 3 (by decide)) w hw trivial
    set w' := psS68.res.st.toState w (psS68.res.pc.eval w + (pcP 68 - 0x1000#64)) with hw'
    have hr : RegsPreserved [.x5] w w' := SymState.regsPreserved psP68 w _
    have hm : ∀ a, w'.getMem a = w.getMem a := SymState.memEq_of_nil psM68 w _
    refine ⟨w', hst, ?_, hr, hm, hwfr.step hsp (c := [.x5]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    simp only [hw', SymState.toState_pc, psS68.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
    by_cases hc : 171 ≤ i ∧ i < 175
    · rw [carried_ult_t hc, if_pos hc]; decide
    · rw [carried_ult_f (by omega) hc, if_neg hc]; decide
  by_cases hR : i = 13
  · subst hR
    rw [if_pos rfl] at hu0pc
    have hst1 := symRun_reloc psS67 psI67 (CodeAt.sub codeAt_ps 67 1 (by decide)) u0 hu0pc trivial
    set u1 := psS67.res.st.toState u0 (psS67.res.pc.eval u0 + (pcP 67 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x11] u0 u1 := SymState.regsPreserved psP67 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM67 u0 _
    have hu1pc : u1.pc = pcP 68 := by simp only [hu1, SymState.toState_pc, psS67.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    obtain ⟨u2, hs2, hpc2, hr2, hm2, hfr2⟩ := h68 u1 hu1pc (by rw [hr1 .x9 (by decide), hu0x9]) hfr1
    rw [if_neg (by decide)] at hpc2
    refine ⟨u2, 10, Steps.of_eq ((hst0.trans hst1).trans hs2) rfl rfl, by decide, hpc2, ?_,
      ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), fun a => by rw [hm2, hm1, hm0], hfr2⟩
    rw [hr2 .x11 (by decide)]
    simp only [hu1, SymState.toState_getReg, psS67.res, RegFile.get, E.eval]; decide
  · rw [if_neg hR] at hu0pc
    obtain ⟨u1, hs1, hpc1, hr1, hm1, hfr1⟩ := h68 u0 hu0pc hu0x9 hfr0
    by_cases hc : 171 ≤ i ∧ i < 175
    · rw [if_pos hc] at hpc1
      have hst2 := symRun_reloc psS71 psI71 (CodeAt.sub codeAt_ps 71 1 (by decide)) u1 hpc1 trivial
      set u2 := psS71.res.st.toState u1 (psS71.res.pc.eval u1 + (pcP 71 - 0x1000#64)) with hu2
      have hr2 : RegsPreserved [.x11] u1 u2 := SymState.regsPreserved psP71 u1 _
      have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM71 u1 _
      have hw107 : wireW i = 107 := by unfold wireW wireNb; split_ifs <;> omega
      refine ⟨u2, 10, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, by simp [pwcost, hc],
        by simp only [hu2, SymState.toState_pc, psS71.res, E.eval]; decide, ?_,
        ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), fun a => by rw [hm2, hm1, hm0],
        hfr1.step hsp (c := [.x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
      rw [hw107]
      simp only [hu2, SymState.toState_getReg, psS71.res, RegFile.get, E.eval] <;> decide
    · rw [if_neg hc] at hpc1
      refine ⟨u1, 9, Steps.of_eq (hst0.trans hs1) rfl rfl, by simp [pwcost, hR, hc], hpc1, ?_,
        (RegsPreserved.sigCat hr0 hr1).mono (by decide), fun a => by rw [hm1, hm0], hfr1⟩
      rw [hr1 .x11 (by decide)]
      simp only [hu0, SymState.toState_getReg, psS61.res, RegFile.get, E.eval, h9]
      rw [kindNb_eval i (by omega) hc, wireW_of_ne hR (by omega), Nat.add_sub_cancel_left]

/-- Words `72..78`: `put_bits(s2 + 64, a1, lo1)`, `s2 += a1 + 64`, `s1++`, loop. -/
theorem ps_walk_post (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hP : EncodableFull P)
    (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcP 72) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h11 : u.getReg .x11 = BitVec.ofNat 64 (wireW i - 64)) (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf P i))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i)) (h19 : u.getReg .x19 = BitVec.ofNat 64 179)
    (hwb : ∀ b < 23552, WbufBit u b = (if b < wirePos i + 64 then sigBit (wv P) b else false)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 27 27 v ∧ v.pc = (if i + 1 < 179 then pcP 55 else pcP 79) ∧
      PWalkInv s0 (wv P) (i + 1) v := by
  have hw1 : wirePos (i + 1) = wirePos i + 64 + (wireW i - 64) := by
    rw [wirePos_succ (by omega)]; have := wireW_ge i; omega
  have hwl := wireW_le i
  have hwg := wireW_ge i
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hst0 := symRun_reloc psS72 psI72 (CodeAt.sub codeAt_ps 72 2 (by decide)) u hpc trivial
  set u0 := psS72.res.st.toState u (psS72.res.pc.eval u + (pcP 72 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x12] u u0 := SymState.regsPreserved psP72 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM72 u _
  have hu0pc : u0.pc = pcP 74 := by simp only [hu0, SymState.toState_pc, psS72.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 74 0xe89ff0ef#32 0x1ffe88#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireW i - 64) (nodeLo1 (narrNodeOf P i)) (by omega) (by omega) (by omega)
    (by simp only [hu0, SymState.toState_getReg, psS72.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by rw [hr0 .x11 (by decide), h11])
    (by simp only [hu0, SymState.toState_getReg, psS72.res, RegFile.get, E.eval, h15])
  have hwb1 := wbuf_put_step (wv P) (wirePos i + 64) (wireW i - 64) (nodeLo1 (narrNodeOf P i)) hput
    (fun b hb => by unfold WbufBit; rw [hm0]; exact hwb b hb)
    (fun j hj => by
      rw [nodeLo1_getLsbD _ (by omega), narr_wire_bit P hP hi (by omega), Nat.add_assoc,
        sigBit_wire (wv P) (by omega) (by omega)])
  have hr01 : RegsPreserved [.x10, .x12, .x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u u1 :=
    (RegsPreserved.sigCat hr0 hr1).mono (by decide)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr01 .x9 (by decide), h9]
  have hu1x19 : u1.getReg .x19 = BitVec.ofNat 64 179 := by rw [hr01 .x19 (by decide), h19]
  have hst2 := symRun_reloc psS75 psI75 (CodeAt.sub codeAt_ps 75 4 (by decide)) u1 hpc1 trivial
  set v := psS75.res.st.toState u1 (psS75.res.pc.eval u1 + (pcP 75 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x18] u1 v := SymState.regsPreserved psP75 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM75 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hfr1.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS75.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hu1x19]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 179
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, psS75.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · simp only [hv, SymState.toState_getReg, psS75.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr01 .x18 (by decide), h18, hr1 .x11 (by decide), hr0 .x11 (by decide), h11, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw1]
    congr 1; omega
  · rw [hr2 .x19 (by decide), hu1x19]
  · intro b hb; unfold WbufBit; rw [hm2]; have := hwb1 b hb; unfold WbufBit at this; rw [this, hw1]

theorem ps_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hP : EncodableFull P)
    (hnarr : NarrSigAt s0 P) (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcP 55)
    (hinv : PWalkInv s0 (wv P) i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 179 then pcP 55 else pcP 79) ∧
      PWalkInv s0 (wv P) (i + 1) v := by
  obtain ⟨u1, hs1, hpc1, h15, h9, h18, h19, hwb, hfr1⟩ := ps_walk_pre s0 hsp P hP hnarr i hi u hpc hinv
  obtain ⟨u2, k, hs2, hk, hpc2, h11, hr2, hm2, hfr2⟩ := ps_walk_kind s0 hsp i hi u1 hpc1 h9 hfr1
  obtain ⟨v, hs3, hpc3, hinv3⟩ := ps_walk_post s0 hsp P hP i hi u2 hpc2 (by rw [hr2 .x9 (by decide), h9]) h11
    (by rw [hr2 .x15 (by decide), h15]) (by rw [hr2 .x18 (by decide), h18]) (by rw [hr2 .x19 (by decide), h19])
    (fun b hb => by unfold WbufBit; rw [hm2]; exact hwb b hb) hfr2
  exact ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs3) (by omega) (by omega), hpc3, hinv3⟩

theorem ps_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hP : EncodableFull P)
    (hnarr : NarrSigAt s0 P) :
    ∀ m i, i + m = 179 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 55 → PWalkInv s0 (wv P) i u →
      ∃ v, Steps signImage u (pwsum i m) (pwsum i m) v ∧ v.pc = pcP 79 ∧ PWalkInv s0 (wv P) 179 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_walk_iter s0 hsp P hP hnarr i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 179 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [pwsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxHeartbeats 800000 in
/-- `j gcpk` (word `79`) and `gcpk`: writes wire node `179` = `(x >> 16) mod 2^105` at `wirePos 179` and returns to
    word `81` with `t0 = WBUF`. -/
theorem ps_f179 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (x : Node)
    (hx : gcStrip x = narrNodeOf p 179) (hxn : NarrAt s0 179 x)
    (u : MachineState) (hpc : u.pc = pcP 79) (hinv : PWalkInv s0 p 179 u) :
    ∃ v, Steps signImage u 60 60 v ∧ v.pc = pcP 81 ∧ v.getReg .x5 = BitVec.ofNat 64 0x5000 ∧
      (∀ b < 23552, WbufBit v b = sigBit p b) ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hwb, hfr⟩ := hinv
  have hp179 : wirePos 179 = 22886 := wirePos_179
  have hW : wireW 179 = 105 := rfl
  -- w79: `j gcpk`
  have hst0 := symRun_reloc psS79 psI79 (CodeAt.sub codeAt_ps 79 1 (by decide)) u hpc trivial
  set u0 := psS79.res.st.toState u (psS79.res.pc.eval u + (pcP 79 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved psP79 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM79 u _
  have hu0pc : u0.pc = pcG 0 := by simp only [hu0, SymState.toState_pc, psS79.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- gp0: `a0 = 179`
  have hst1 := symRun_reloc gpS0 gpI0 (CodeAt.sub codeAt_gp 0 1 (by decide)) u0 hu0pc trivial
  set u1 := gpS0.res.st.toState u0 (gpS0.res.pc.eval u0 + (pcG 0 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved gpP0 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil gpM0 u0 _
  have hu1pc : u1.pc = pcG 1 := by simp only [hu1, SymState.toState_pc, gpS0.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  -- gp1: `read_sig_node(179)` = the full node `x`
  obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := gp_call_rsn s0 hsp 1 0xbb8ff0ef#32 0x1ff3b8#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 179 (by decide)
    (by simp only [hu1, SymState.toState_getReg, gpS0.res, RegFile.get, E.eval] <;> try rfl) x
    (hfr1.narr hsp (by decide) hxn)
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := by
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  -- gp2..4: `a0 = s2`, `a1 = 48`, `a2 = a4 >> 16`
  have hst3 := symRun_reloc gpS2 gpI2 (CodeAt.sub codeAt_gp 2 3 (by decide)) u2 hpc2 trivial
  set u3 := gpS2.res.st.toState u2 (gpS2.res.pc.eval u2 + (pcG 2 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x10, .x11, .x12] u2 u3 := SymState.regsPreserved gpP2 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil gpM2 u2 _
  have hu3pc : u3.pc = pcG 5 := by simp only [hu3, SymState.toState_pc, gpS2.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  -- gp5: `put_bits(wirePos 179, 48, lo0 >> 16)`
  obtain ⟨u4, hs4, hpc4, hput1, hr4, hfr4⟩ := gp_call_putbits s0 hsp 5 0xbe5ff0ef#32 0x1ffbe4#21 rfl rfl
    (by decide) (by norm_num) u3 hu3pc hfr3 (wirePos 179) 48 (nodeLo0 x >>> 16) (by rw [hp179]; norm_num)
    (by norm_num) (by norm_num)
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval, hu2x18])
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval, BinOp.eval, h14] <;> rfl)
  have hwb4 := wbuf_put_step p (wirePos 179) 48 (nodeLo0 x >>> 16) hput1
    (fun b hb => by unfold WbufBit; rw [hm3, hm2, hm1, hm0]; exact hwb b hb)
    (fun j hj => by
      rw [BitVec.getLsbD_ushiftRight, nodeLo0_getLsbD _ (by omega), ← gcStrip_getLsbD x (by omega), hx,
        sigBit_wire p (i := 179) (j := j) (by decide) (by rw [hW]; omega)])
  have hu4r : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u2 u4 :=
    (RegsPreserved.sigCat hr3 hr4).mono (by decide)
  have hu4x15 : u4.getReg .x15 = nodeLo1 x := by rw [hu4r .x15 (by decide), h15]
  have hu4x18 : u4.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := by rw [hu4r .x18 (by decide), hu2x18]
  -- gp6..8: `a0 = s2 + 48`, `a1 = 57`, `a2 = a5`
  have hst5 := symRun_reloc gpS6 gpI6 (CodeAt.sub codeAt_gp 6 3 (by decide)) u4 hpc4 trivial
  set u5 := gpS6.res.st.toState u4 (gpS6.res.pc.eval u4 + (pcG 6 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10, .x11, .x12] u4 u5 := SymState.regsPreserved gpP6 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil gpM6 u4 _
  have hu5pc : u5.pc = pcG 9 := by simp only [hu5, SymState.toState_pc, gpS6.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  -- gp9: `put_bits(wirePos 179 + 48, 57, lo1)`
  obtain ⟨u6, hs6, hpc6, hput2, hr6, hfr6⟩ := gp_call_putbits s0 hsp 9 0xbd5ff0ef#32 0x1ffbd4#21 rfl rfl
    (by decide) (by norm_num) u5 hu5pc hfr5 (wirePos 179 + 48) 57 (nodeLo1 x) (by rw [hp179]; norm_num)
    (by norm_num) (by norm_num)
    (by simp only [hu5, SymState.toState_getReg, gpS6.res, RegFile.get, E.eval, BinOp.eval, hu4x18]
        rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add])
    (by simp only [hu5, SymState.toState_getReg, gpS6.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu5, SymState.toState_getReg, gpS6.res, RegFile.get, E.eval, hu4x15])
  have hwb6 := wbuf_put_step p (wirePos 179 + 48) 57 (nodeLo1 x) hput2
    (fun b hb => by unfold WbufBit; rw [hm5]; exact hwb4 b hb)
    (fun j hj => by
      rw [nodeLo1_getLsbD _ (by omega), show 64 + j = 16 + (48 + j) by omega, ← gcStrip_getLsbD x (by omega), hx,
        Nat.add_assoc, sigBit_wire p (i := 179) (j := 48 + j) (by decide) (by rw [hW]; omega)])
  -- gp10..11: `t0 = WBUF`, `j pcP 81`
  have hst7 := symRun_reloc gpS10 gpI10 (CodeAt.sub codeAt_gp 10 2 (by decide)) u6 hpc6 trivial
  set v := gpS10.res.st.toState u6 (gpS10.res.pc.eval u6 + (pcG 10 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x5] u6 v := SymState.regsPreserved gpP10 u6 _
  have hm7 : ∀ a, v.getMem a = u6.getMem a := SymState.memEq_of_nil gpM10 u6 _
  refine ⟨v, Steps.of_eq (((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hst5).trans hs6).trans hst7)
      rfl rfl,
    by simp only [hv, SymState.toState_pc, gpS10.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, gpS10.res, RegFile.get, E.eval] <;> rfl, fun b hb => ?_,
    hfr6.step hsp (c := [.x5]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩
  unfold WbufBit; rw [hm7]
  have h6 := hwb6 b hb; unfold WbufBit at h6; rw [h6, hp179]
  by_cases h : b < 22886 + 48 + 57
  · rw [if_pos h]
  · rw [if_neg h]; exact (sigBit_pad p (by omega)).symm


/-- Raw-bit walk over wire nodes `0..178`, then `gcpk` (node `179`). -/
theorem ps_q4 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (P : ParsedSig) (hP : EncodableFull P)
    (hnarr : NarrSigAt s0 P) (u : MachineState) (hpc : u.pc = pcP 55) (hinv : PWalkInv s0 (wv P) 0 u) :
    ∃ v, Steps signImage u 12416 12416 v ∧ v.pc = pcP 81 ∧ v.getReg .x5 = BitVec.ofNat 64 0x5000 ∧
      (∀ b < 23552, WbufBit v b = sigBit (wv P) b) ∧ PsFrame s0 v := by
  obtain ⟨w, hs, hpc1, hinv1⟩ := ps_walk_loop s0 hsp P hP hnarr 179 0 rfl (by norm_num) u hpc hinv
  rw [pwsum_walk] at hs
  obtain ⟨v, hs2, hpc2, hx5, hwb, hfr⟩ := ps_f179 s0 hsp (wv P) (narrNodeOf P 179) (narrNodeOf_wv_gc P).symm
    (hnarr 179 (by unfold N_NARR; omega)) w hpc1 hinv1
  exact ⟨v, Steps.of_eq (hs.trans hs2) rfl rfl, hpc2, hx5, hwb, hfr⟩

/-! ### Phase 5: `WBUF → SIG` (`3 + 2,874 × 6` steps), epilogue -/

theorem ps_q5 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 81) (hx5 : u.getReg .x5 = BitVec.ofNat 64 0x5000)
    (hwb : ∀ b < 23552, WbufBit u b = sigBit p b) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17250 17250 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s0 t ∧
      MemEqOutside (psMem (s0.getReg .x2)) s0 t := by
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
  have hr2 : RegsPreserved [.x1, .x2] u1 w := SymState.regsPreserved psP90 u1 _
  have hm2 : ∀ a, w.getMem a = u1.getMem a := SymState.memEq_of_nil psM90 u1 _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS90.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by
    simp only [hw, SymState.toState_getReg, psS90.res, RegFile.get, E.eval, BinOp.eval]; rw [hfr1.sp, spP_add16]
  have hret := Steps.of_ret codeAt_ps 92 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' : i < 22992 := by unfold S_BYTES at hi; omega
    rw [readBuffer_getLsbD _ 80 S_BYTES i hi, getLsbD_encodeSig p i hi]
    unfold MachineState.getByte; rw [MachineState.getMem_setPC, hm2]
    have := hb1 (i / 8) (by omega); unfold MachineState.getByte at this; rw [this]
    have hbit := wbuf_getByte_bit u (k := i / 8) (r := i % 8) (by omega) (Nat.mod_lt _ (by norm_num))
    unfold MachineState.getByte at hbit
    rw [hbit, show 8 * (i / 8) + i % 8 = i by omega, hwb i (by omega)]
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases e1 : r = .x1
    · subst e1; exact hw1
    · by_cases e2 : r = .x2
      · subst e2; exact hw2
      · rw [hr2 r (by simp [e1, e2])]
        apply hfr1.regs r
        show r ∉ Reg.x1 :: Reg.x2 :: packSigClob
        simp only [List.mem_cons, not_or]; exact ⟨e1, e2, hr⟩
  · intro a ha; rw [MachineState.getMem_setPC, hm2]; exact hfr1.mem a ha

/-! ### `pack_sig` ↔ `encodeSig (gcStripSig (htCarryStripSig P))` -/

/-- **`pack_sig` spec** (sign image, called with `ra` and an `SpOK` stack): with the signer's FULL view `P` in `NARR`
    (`EncodableFull`: full Merkle nodes at the gate-carry slot `40` and the HT-carry slots `32..35`), its counters
    at `CTRS[1..4]` and `HT_PARAMS` initialised, `pack_sig` returns to `ra` with
    `readBuffer t 80 2874 = encodeSig (gcStripSig (htCarryStripSig P))` (slot `40` goes out as `auth[3][8] >> 16`,
    the carried slots as their `107` low bits + `sq` digits), in exactly `PS_STEPS = 92,735` steps /
    `PS_CYCLES = 113,597` cycles. Only `psMem sp` (`SIG` dwords `[80, 2968)`, `[LIMBS, WBUF_END)`, its `16`-byte
    stack slot) and `packSigClob` change. -/
theorem packSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (P : ParsedSig)
    (hP : EncodableFull P) (hnarr : NarrSigAt s P)
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (P.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig (gcStripSig (htCarryStripSig P)) ∧ RegsPreserved packSigClob s t ∧
      MemEqOutside (psMem (s.getReg .x2)) s t := by
  have hp : Encodable (wv P) := encodable_gcStripSig_htCarryStripSig hP
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1 s hsp P hp hnarr t0 hpc0 hz0 hfr0
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr2⟩ :=
    ps_q2 s hsp P hP hp hnarr hctrs ht t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hwb3, hfr3⟩ := ps_q3 s hsp P hp t2 hpc2 ls hlen hok hla hval hwz hfr2
  obtain ⟨t4, hs4, hpc4, hx5, hwb4, hfr4⟩ := ps_q4 s hsp P hP hnarr t3 hpc3 ⟨h9, h18, h19, hwb3, hfr3⟩
  obtain ⟨t, hs5, hpc5, hbuf, hregs, hmem⟩ := ps_q5 s hsp (wv P) t4 hpc4 hx5 hwb4 hfr4
  exact ⟨t, Steps.of_eq ((((hs0.trans hs1).trans hs2).trans hs3).trans hs4 |>.trans hs5) rfl rfl, hpc5, hbuf,
    hregs, hmem⟩

end ShrincsGolfCandidate.Bgs4.Machine.SigPack
