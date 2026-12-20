-- Modified 2026-12-19 (Yukon, keygen KD): the one-byte-distance decoder (YBHM056, PR 1024, 4c9c375c) is replaced by a zero-run token loop that writes the book straight to 0xfff690, and an 8-word loop that fills column 5 of rows 1..12 as a prefix sum; the copy lemmas follow Sikloon-btc's Lz.lean (PR 983).
import ShrincsGolfCandidate.Match.Machine.Lz

/-! Keygen book decoder (Yukon KD).  A token byte `b` skips `b / 8` bytes (left zero) and copies
the next `b % 8` stream bytes.  The model `zrRun` runs on one byte buffer that holds both the stream
and the book.  `kd_sum_run` is the prefix-sum loop `w5[r] = w1[r] * w3[r] + w5[r-1]`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Lz

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)

set_option maxRecDepth 8000

/-- Tokens until the write offset is `e`; returns the buffer and the read offset. -/
def zrRun (n e : Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, M, r, w =>
    if r < n ∧ byteOf M r % 8 ≠ 0 then
      match lzCopy n (byteOf M r % 8) M (r + 1) (w + byteOf M r / 8) with
      | none => none
      | some M' =>
        if w + byteOf M r / 8 + byteOf M r % 8 = e then some (M', r + 1 + byteOf M r % 8)
        else zrRun n e f M' (r + 1 + byteOf M r % 8) (w + byteOf M r / 8 + byteOf M r % 8)
    else none

/-- The stage: book pointer and end, token loop (word 3), prefix-sum loop (word 15). -/
def kdCode : List (BitVec 32) := [
  0x00fff537#32, 0x69050513#32, 0x36050613#32,
  0x00014283#32, 0x00110113#32, 0x0032d313#32, 0x00650533#32, 0x0072f293#32,
  0x00014303#32, 0x00650023#32, 0x00110113#32, 0x00150513#32, 0xfff28293#32, 0xfe0296e3#32,
  0xfcc51ae3#32,
  0xd0050393#32, 0xfe83b283#32, 0xff83b303#32, 0x026282b3#32, 0xfc83b303#32, 0x006282b3#32,
  0x0053b423#32, 0x04038393#32, 0xfea392e3#32]

abbrev kdSetCode := kdCode.take 3
abbrev kdTokCode := (kdCode.drop 3).take 12
abbrev kdHeadCode := (kdTokCode.drop 1).take 4
abbrev kdCopyCode := (kdTokCode.drop 5).take 6
abbrev kdCpTailCode := (kdCopyCode.drop 2).take 4
abbrev kdEndCode := (kdTokCode.drop 11).take 1
abbrev kdPreCode := (kdCode.drop 15).take 1
abbrev kdBodyCode := kdCode.drop 16

shrincs_block kdSetBlock := symRun {} kdSetCode 0x1000#64 3
shrincs_block kdHeadBlock := symRun {} kdHeadCode 0x1000#64 4
shrincs_block kdCpTailBlock := symRun {} kdCpTailCode 0x1000#64 4
shrincs_block kdEndBlock := symRun {} kdEndCode 0x1000#64 1
shrincs_block kdPreBlock := symRun {} kdPreCode 0x1000#64 1
shrincs_block kdBodyBlock := symRun {} kdBodyCode 0x1000#64 8

theorem kd_set_run {im : Image} {pc : Word} (hc : CodeAt im pc kdSetCode) (s : MachineState)
    (hp : s.pc = pc) :
    ∃ u, Steps im s 3 3 u ∧ u.pc = pc + W 12 ∧ u.getReg .x10 = W 0xfff690 ∧
      u.getReg .x12 = W 0xfff9f0 ∧ u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc kdSetBlock (by decide) hc s hp
    (by simp [Result.obligs, kdSetBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, kdSetBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, kdSetBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, kdSetBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem kd_head_run {im : Image} {pc : Word} (hc : CodeAt im pc kdHeadCode) (s : MachineState)
    (hp : s.pc = pc) {b a r : Nat} (hb : b < 256) (ha : a + b / 8 < 2 ^ 64)
    (h5 : s.getReg .x5 = W b) (h2 : s.getReg .x2 = W r) (h10 : s.getReg .x10 = W a) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = pc + W 16 ∧ u.getReg .x2 = W (r + 1) ∧
      u.getReg .x10 = W (a + b / 8) ∧ u.getReg .x5 = W (b % 8) ∧ u.getReg .x12 = s.getReg .x12 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc kdHeadBlock (by decide) hc s hp
    (by simp [Result.obligs, kdHeadBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, kdHeadBlock.res, RegFile.get, E.eval, BinOp.eval, h2]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, kdHeadBlock.res, RegFile.get, E.eval, BinOp.eval, h5, h10]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    norm_num
  · simp only [SymState.toState_getReg, kdHeadBlock.res, RegFile.get, E.eval, BinOp.eval, h5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod b 3
  · simp only [SymState.toState_getReg, kdHeadBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem kd_cpTail_run {im : Image} {cp : Word} (hc : CodeAt im (cp + W 8) kdCpTailCode)
    (s : MachineState) (hp : s.pc = cp + W 8) {cnt a b : Nat}
    (hc1 : 1 ≤ cnt) (hc2 : cnt < 2 ^ 62)
    (h5 : s.getReg .x5 = W cnt) (h2 : s.getReg .x2 = W a) (h10 : s.getReg .x10 = W b) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = (if cnt = 1 then cp + W 24 else cp) ∧
      u.getReg .x5 = W (cnt - 1) ∧ u.getReg .x2 = W (a + 1) ∧ u.getReg .x10 = W (b + 1) ∧
      u.getReg .x12 = s.getReg .x12 ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hpred : W cnt + 18446744073709551615#64 = W (cnt - 1) :=
    W_add_neg (k := 1) hc1 (by omega) (by decide)
  refine ⟨_, symRun_reloc kdCpTailBlock (by decide) hc s hp
    (by simp [Result.obligs, kdCpTailBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : kdCpTailBlock.res.pc.eval s =
        if (W (cnt - 1) != 0#64) = true then 4088#64 else 4112#64 := by
      simp only [kdCpTailBlock.res, E.eval, CmpOp.eval, BinOp.eval, h5, hpred]
    rw [hev]
    by_cases h : cnt = 1
    · subst h
      rw [if_pos rfl, if_neg (by decide)]
      exact bv_reloc_off cp (W 8) 4112#64 (W 24) (by decide)
    · have hne : (W (cnt - 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro e
        have := W_inj (a := cnt - 1) (b := 0) (by omega) (by decide) e
        omega
      rw [if_neg h, if_pos hne]
      exact (bv_reloc_off cp (W 8) 4088#64 0#64 (by decide)).trans (BitVec.add_zero _)
  · simp only [SymState.toState_getReg, kdCpTailBlock.res, RegFile.get, E.eval, BinOp.eval, h5, hpred]
  · simp only [SymState.toState_getReg, kdCpTailBlock.res, RegFile.get, E.eval, BinOp.eval, h2]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, kdCpTailBlock.res, RegFile.get, E.eval, BinOp.eval, h10]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, kdCpTailBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem kd_end_run {im : Image} {base : Word} (hc : CodeAt im (base + W 44) kdEndCode)
    (s : MachineState) (hp : s.pc = base + W 44) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h10 : s.getReg .x10 = W a) (h12 : s.getReg .x12 = W b) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = (if a = b then base + W 48 else base) ∧
      (∀ q, u.getReg q = s.getReg q) ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc kdEndBlock (by decide) hc s hp
    (by simp [Result.obligs, kdEndBlock.res, Oblig.all]), ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : kdEndBlock.res.pc.eval s =
        if (W a != W b) = true then 4052#64 else 4100#64 := by
      simp only [kdEndBlock.res, E.eval, CmpOp.eval, h10, h12]
    rw [hev]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_neg (by simp)]
      exact bv_reloc_off base (W 44) 4100#64 (W 48) (by decide)
    · have hne : (W a != W b) = true := by
        rw [bne_iff_ne]; exact fun e => h (W_inj ha hb e)
      rw [if_neg h, if_pos hne]
      exact (bv_reloc_off base (W 44) 4052#64 0#64 (by decide)).trans (BitVec.add_zero _)
  · exact fun q => SymState.regsPreserved (clob := []) rfl s _ q List.not_mem_nil
  · exact SymState.memEq_of_nil rfl s _

theorem kd_copy_iter {im : Image} {cp : Word} (hc : CodeAt im cp kdCopyCode)
    {B n : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES)
    {M src w cnt : Nat} {s : MachineState} (hsrc : src < n) (hw : w < n)
    (hc1 : 1 ≤ cnt) (hc2 : cnt ≤ 256)
    (hp : s.pc = cp) (h2 : s.getReg .x2 = W (B + src)) (h10 : s.getReg .x10 = W (B + w))
    (h5 : s.getReg .x5 = W cnt) (hb : BytesAt s B n M) :
    ∃ u, Steps im s 6 6 u ∧ u.pc = (if cnt = 1 then cp + W 24 else cp) ∧
      u.getReg .x2 = W (B + (src + 1)) ∧ u.getReg .x10 = W (B + (w + 1)) ∧
      u.getReg .x5 = W (cnt - 1) ∧ u.getReg .x12 = s.getReg .x12 ∧
      BytesAt u B n (setB M w (byteOf M src)) ∧ MemEqOutside [(B, B + n)] s u := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have st1 := lbu_step hc 0 (w := 0x00014303#32) (rd := .x6) (rs := .x2) rfl rfl
    (hp.trans (BitVec.add_zero _).symm) hBn hb hsrc h2
  obtain ⟨h1pc, h1_6, h1r, h1mem⟩ := step_frame s (rd := .x6) (W (byteOf M src)) (by decide)
  generalize (s.setReg .x6 (W (byteOf M src))).setPC (s.pc + 4#64) = s1 at st1 h1pc h1_6 h1r h1mem
  have h1pc' : s1.pc = cp + W (4 * 1) := by rw [h1pc, hp]
  have st2 := sb_step hc 1 (w := 0x00650023#32) (rs1 := .x10) (rs2 := .x6) rfl rfl h1pc' hBn hw
    ((h1r _ (by decide)).trans h10) h1_6
  have h2pc : ((s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64)).pc =
      cp + W 8 := by
    show s1.pc + 4#64 = _
    rw [h1pc']; exact pc_add cp 1 1
  have h2r : ∀ q : Reg,
      ((s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64)).getReg q =
        s1.getReg q := fun q => by cases q <;> rfl
  have h2b : BytesAt ((s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64))
      B n (setB M w (byteOf M src)) :=
    ((hb.congr h1mem).store (by omega) hw (byteOf_lt M src)).congr
      (fun a => MachineState.getMem_setPC)
  have h2out : MemEqOutside [(B, B + n)] s
      ((s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64)) :=
    fun a ha => by
      rw [MachineState.getMem_setPC, setByte_outside s1 hB (by omega) hw _ a ha, h1mem]
  generalize (s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64) = s2
    at st2 h2pc h2r h2b h2out
  obtain ⟨u, st3, hupc, hu5, hu2, hu10, hu12, humem⟩ :=
    kd_cpTail_run (CodeAt.sub hc 2 4 (by decide)) s2 h2pc hc1 (by omega)
      ((h2r _).trans ((h1r _ (by decide)).trans h5))
      ((h2r _).trans ((h1r _ (by decide)).trans h2))
      ((h2r _).trans ((h1r _ (by decide)).trans h10))
  refine ⟨u, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, hupc, ?_, ?_, hu5, ?_,
    h2b.congr humem, fun a ha => (humem a).trans (h2out a ha)⟩
  · rw [hu2, Nat.add_assoc]
  · rw [hu10, Nat.add_assoc]
  · rw [hu12, h2r, h1r _ (by decide)]

theorem kd_copy_run {im : Image} {cp : Word} (hc : CodeAt im cp kdCopyCode)
    {B n : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) :
    ∀ (cnt M src w M' : Nat) (s : MachineState), 1 ≤ cnt → cnt ≤ 256 →
      lzCopy n cnt M src w = some M' →
      s.pc = cp → s.getReg .x2 = W (B + src) → s.getReg .x10 = W (B + w) →
      s.getReg .x5 = W cnt → BytesAt s B n M →
      ∃ t, Steps im s (6 * cnt) (6 * cnt) t ∧ t.pc = cp + W 24 ∧
        t.getReg .x2 = W (B + (src + cnt)) ∧ t.getReg .x10 = W (B + (w + cnt)) ∧
        t.getReg .x12 = s.getReg .x12 ∧ BytesAt t B n M' ∧ MemEqOutside [(B, B + n)] s t := by
  intro cnt
  induction cnt with
  | zero => intro M src w M' s h; omega
  | succ k ih =>
    intro M src w M' s _ hk hcopy hp h2 h10 h5 hb
    rw [lzCopy] at hcopy
    split at hcopy
    · rename_i hcond
      obtain ⟨u, hst, hupc, hu2, hu10, hu5, hu12, hub, hout⟩ :=
        kd_copy_iter hc hB hBn hcond.1 hcond.2 (by omega) hk hp h2 h10 h5 hb
      cases k with
      | zero =>
        rw [lzCopy] at hcopy
        cases hcopy
        exact ⟨u, hst, by rw [hupc, if_pos rfl], hu2, hu10, hu12, hub, hout⟩
      | succ k =>
        rw [if_neg (by omega)] at hupc
        obtain ⟨t, hst2, htpc, ht2, ht10, ht12, htb, htout⟩ :=
          ih _ _ _ M' u (by omega) (by omega) hcopy hupc hu2 hu10 hu5 hub
        refine ⟨t, Steps.of_eq (hst.trans hst2) (by omega) (by omega), htpc, ?_, ?_,
          ht12.trans hu12, htb, fun a ha => (htout a ha).trans (hout a ha)⟩
        · rw [ht2]; congr 2; omega
        · rw [ht10]; congr 2; omega
    · cases hcopy

/-- The token loop, from a token to the loop exit (word 12 of `kdTokCode`). -/
theorem kd_loop_run {im : Image} {base : Word} (hc : CodeAt im base kdTokCode)
    {B n e : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) (he : e ≤ n) :
    ∀ (f M r w Mf rf : Nat) (s : MachineState), w ≤ n →
      zrRun n e f M r w = some (Mf, rf) →
      s.pc = base → s.getReg .x2 = W (B + r) → s.getReg .x10 = W (B + w) →
      s.getReg .x12 = W (B + e) → BytesAt s B n M →
      ∃ t, Steps im s (6 * (rf - r)) (6 * (rf - r)) t ∧ r < rf ∧ t.pc = base + W 48 ∧
        t.getReg .x2 = W (B + rf) ∧ t.getReg .x10 = W (B + e) ∧
        BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro f
  induction f with
  | zero => intro M r w Mf rf s _ h; rw [zrRun] at h; cases h
  | succ f ih =>
    intro M r w Mf rf s hw hrun hp h2 h10 h12 hb
    rw [zrRun] at hrun
    split at hrun
    swap
    · cases hrun
    rename_i hcond
    split at hrun
    · cases hrun
    rename_i M' hcopy
    have hb256 := byteOf_lt M r
    obtain ⟨hsrcL, hwL⟩ := lzCopy_bounds _ M _ _ M' (by omega) hcopy
    -- lbu x5, 0(x2)
    have st1 := lbu_step hc 0 (w := 0x00014283#32) (rd := .x5) (rs := .x2) rfl rfl
      (hp.trans (BitVec.add_zero _).symm) hBn hb hcond.1 h2
    obtain ⟨h1pc, h1_5, h1r, h1mem⟩ := step_frame s (rd := .x5) (W (byteOf M r)) (by decide)
    generalize (s.setReg .x5 (W (byteOf M r))).setPC (s.pc + 4#64) = s1 at st1 h1pc h1_5 h1r h1mem
    have h1pc' : s1.pc = base + W 4 := by rw [h1pc, hp]
    obtain ⟨u, st2, hupc, hu2, hu10, hu5, hu12, humem⟩ :=
      kd_head_run (CodeAt.sub hc 1 4 (by decide)) s1 h1pc' hb256 (a := B + w) (by omega) h1_5
        ((h1r _ (by decide)).trans h2) ((h1r _ (by decide)).trans h10)
    have hupc' : u.pc = base + W 20 := by rw [hupc, BitVec.add_assoc]; rfl
    obtain ⟨v, st3, hvpc, hv2, hv10, hv12, hvb, hvout⟩ :=
      kd_copy_run (CodeAt.sub hc 5 6 (by decide)) hB hBn _ M (r + 1) (w + byteOf M r / 8) M' u
        (by omega) (by omega) hcopy hupc' (by rw [hu2, Nat.add_assoc]) (by rw [hu10, Nat.add_assoc]) hu5
        (hb.congr (fun a => (humem a).trans (h1mem a)))
    have hvpc' : v.pc = base + W 44 := by rw [hvpc, BitVec.add_assoc]; rfl
    have h12' : v.getReg .x12 = W (B + e) := by
      rw [hv12, hu12, h1r _ (by decide), h12]
    obtain ⟨x, st4, hxpc, hxr, hxmem⟩ :=
      kd_end_run (CodeAt.sub hc 11 1 (by decide)) v hvpc' (a := B + (w + byteOf M r / 8 + byteOf M r % 8))
        (b := B + e) (by omega) (by omega) (by rw [hv10]) h12'
    have hxb : BytesAt x B n M' := hvb.congr hxmem
    have hxout : MemEqOutside [(B, B + n)] s x := fun a ha =>
      (hxmem a).trans ((hvout a ha).trans ((humem a).trans (h1mem a)))
    have hst : Steps im s (6 * (1 + byteOf M r % 8)) (6 * (1 + byteOf M r % 8)) x :=
      Steps.of_eq (((st1.trans st2).trans st3).trans st4) (by omega) (by omega)
    split at hrun
    · rename_i hdone
      cases hrun
      rw [if_pos (by omega)] at hxpc
      refine ⟨x, Steps.of_eq hst (by omega) (by omega), by omega, hxpc, ?_, ?_, hxb, hxout⟩
      · rw [hxr, hv2]
      · rw [hxr, hv10, hdone]
    · rename_i hmore
      rw [if_neg (by omega)] at hxpc
      obtain ⟨t, st5, hlt, htpc, ht2, ht10, htb, htout⟩ :=
        ih M' _ _ Mf rf x (by omega) hrun hxpc (by rw [hxr, hv2])
          (by rw [hxr, hv10]) (by rw [hxr, h12']) hxb
      exact ⟨t, Steps.of_eq (hst.trans st5) (by omega) (by omega), by omega, htpc, ht2, ht10, htb,
        fun a ha => (htout a ha).trans (hxout a ha)⟩

theorem kd_pre_run {im : Image} {pc : Word} (hc : CodeAt im pc kdPreCode) (s : MachineState)
    (hp : s.pc = pc) {a : Nat} (ha : 768 ≤ a) (ha2 : a < 2 ^ 64) (h10 : s.getReg .x10 = W a) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = pc + W 4 ∧ u.getReg .x7 = W (a - 768) ∧
      RegsPreserved [.x7] s u ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc kdPreBlock (by decide) hc s hp
    (by simp [Result.obligs, kdPreBlock.res, Oblig.all]), ?_, ?_, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, kdPreBlock.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact W_add_neg (k := 768) ha ha2 (by decide)

private theorem kd_off {x : Nat} (d : Nat) {c : Word} (hc : c.toNat + d = 2 ^ 64) (hd : d ≤ x)
    (hx : x < 2 ^ 64) : W x + c = W (x - d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt (by omega)]
  omega

/-- The prefix-sum loop from row `k` on: `T` is the book (as words) and every word that is not a
pending column-5 word already holds it. -/
theorem kd_sum_run {im : Image} {pc : Word} (hc : CodeAt im pc kdBodyCode)
    {B : Nat} (hB : B % 8 = 0) (hBn : B + 864 ≤ MEMORY_BYTES) (T : Nat → Word)
    (hT : ∀ r, 1 ≤ r → r ≤ 12 → T (8 * r + 5) = T (8 * r + 1) * T (8 * r + 3) + T (8 * r - 3)) :
    ∀ (rem k : Nat) (s : MachineState), 1 ≤ k → k ≤ 12 → k + rem = 13 → s.pc = pc →
      s.getReg .x7 = W (B + 64 * k + 32) → s.getReg .x10 = W (B + 864) →
      (∀ j < 108, (j % 8 = 5 ∧ k ≤ j / 8) ∨ s.getMem (W (B + 8 * j)) = T j) →
      ∃ t, Steps im s (8 * rem) (11 * rem) t ∧ t.pc = pc + W 32 ∧
        (∀ j < 108, t.getMem (W (B + 8 * j)) = T j) ∧
        (∀ a : Word, (a.toNat < B ∨ B + 864 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x5, .x6, .x7] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro rem
  induction rem with
  | zero => intro k s hk hk12 hsum; omega
  | succ rem ih =>
    intro k s hk hk12 hsum hp h7 h10 hinv
    have a1 : s.getReg .x7 + 18446744073709551592#64 = W (B + 8 * (8 * k + 1)) := by
      rw [h7, kd_off 24 rfl (by omega) (by omega)]; congr 1; omega
    have a3 : s.getReg .x7 + 18446744073709551608#64 = W (B + 8 * (8 * k + 3)) := by
      rw [h7, kd_off 8 rfl (by omega) (by omega)]; congr 1; omega
    have a5 : s.getReg .x7 + 18446744073709551560#64 = W (B + 8 * (8 * k - 3)) := by
      rw [h7, kd_off 56 rfl (by omega) (by omega)]; congr 1; omega
    have aw : s.getReg .x7 + 8#64 = W (B + 8 * (8 * k + 5)) := by
      rw [h7, bv_ofNat_add]; congr 1; omega
    have av : ∀ j < 108, accessValid (W (B + 8 * j)) 8 = true := fun j hj =>
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hoblig : kdBodyBlock.res.obligs s := by
      simp only [Result.obligs, kdBodyBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      rw [a1, a3, a5, aw]
      exact ⟨av _ (by omega), av _ (by omega), av _ (by omega), av _ (by omega)⟩
    let u := kdBodyBlock.res.st.toState s (kdBodyBlock.res.pc.eval s + (pc - 0x1000#64))
    have hrun : Steps im s 8 11 u := symRun_reloc kdBodyBlock (by decide) hc s hp hoblig
    have r1 : s.getMem (W (B + 8 * (8 * k + 1))) = T (8 * k + 1) :=
      (hinv _ (by omega)).resolve_left (by omega)
    have r3 : s.getMem (W (B + 8 * (8 * k + 3))) = T (8 * k + 3) :=
      (hinv _ (by omega)).resolve_left (by omega)
    have r5 : s.getMem (W (B + 8 * (8 * k - 3))) = T (8 * k - 3) :=
      (hinv _ (by omega)).resolve_left (by omega)
    have hu_mem : ∀ a, u.getMem a =
        if a = W (B + 8 * (8 * k + 5)) then T (8 * k + 5) else s.getMem a := by
      intro a
      simp only [u, SymState.toState_getMem, kdBodyBlock.res, memEval_cons, memEval_nil, Addr.eval,
        E.eval, BinOp.eval, a1, a3, a5, aw, r1, r3, r5]
      rw [hT k hk (by omega)]
    have hu_pres : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved rfl s _
    have hu7 : u.getReg .x7 = W (B + 64 * (k + 1) + 32) := by
      simp only [u, SymState.toState_getReg, kdBodyBlock.res, RegFile.get, E.eval, BinOp.eval, h7]
      rw [bv_ofNat_add]; congr 1
    have hev : kdBodyBlock.res.pc.eval s =
        if (W (B + 64 * (k + 1) + 32) != W (B + 864)) = true then 4096#64 else 4128#64 := by
      simp only [kdBodyBlock.res, E.eval, CmpOp.eval, BinOp.eval, h7, h10]
      rw [bv_ofNat_add, show B + 64 * k + 32 + 64 = B + 64 * (k + 1) + 32 by omega]
    have hne : ∀ j < 108, j ≠ 8 * k + 5 → W (B + 8 * j) ≠ W (B + 8 * (8 * k + 5)) := by
      intro j hj hjk e; have := W_inj (by omega) (by omega) e; omega
    have hout : ∀ a : Word, (a.toNat < B ∨ B + 864 ≤ a.toNat) → u.getMem a = s.getMem a := by
      intro a ha; rw [hu_mem, if_neg]; intro e; rw [e, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    have hinv' : ∀ j < 108, (j % 8 = 5 ∧ k + 1 ≤ j / 8) ∨ u.getMem (W (B + 8 * j)) = T j := by
      intro j hj
      by_cases hjk : j = 8 * k + 5
      · subst hjk; right; rw [hu_mem, if_pos rfl]
      · rw [hu_mem, if_neg (hne j hj hjk)]
        rcases hinv j hj with h | h
        · by_cases hjr : k + 1 ≤ j / 8
          · exact .inl ⟨h.1, hjr⟩
          · exfalso; omega
        · exact .inr h
    cases rem with
    | zero =>
      have hupc : u.pc = pc + W 32 := by
        dsimp only [u]
        rw [SymState.toState_pc, hev, show B + 64 * (k + 1) + 32 = B + 864 by omega, bne_self_eq_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq pc _ _ rfl
      refine ⟨u, by simpa using hrun, hupc, fun j hj => ?_, hout, hu_pres⟩
      rcases hinv' j hj with h | h
      · omega
      · exact h
    | succ rem' =>
      have hne' : (W (B + 64 * (k + 1) + 32) != W (B + 864)) = true := by
        rw [bne_iff_ne]; intro e; have := W_inj (by omega) (by omega) e; omega
      have hupc : u.pc = pc := by
        dsimp only [u]
        rw [SymState.toState_pc, hev, hne']
        simp only [↓reduceIte]
        exact (bv_reloc_eq pc _ _ rfl).trans (BitVec.add_zero _)
      obtain ⟨t, hrt, htpc, htT, htout, htpres⟩ :=
        ih (k + 1) u (by omega) (by omega) (by omega) hupc hu7 ((hu_pres .x10 (by decide)).trans h10) hinv'
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc, htT,
        fun a ha => (htout a ha).trans (hout a ha), hu_pres.trans htpres (fun _ h => h) (fun _ h => h)⟩

/-- Leaving the byte view at an aligned offset `k` of the region. -/
theorem BytesAt.dataAt_off {s : MachineState} {B n M k : Nat} {target : List Byte}
    (hb : BytesAt s B n M) (hB : B % 8 = 0) (hk : k % 8 = 0) (hBn : B + n < 2 ^ 64)
    (hl : target.length % 8 = 0) (hkn : k + target.length ≤ n)
    (hget : ∀ i < target.length, target[i]? = some (BitVec.ofNat 8 (byteOf M (k + i)))) :
    DataAt target (B + k) s := by
  intro i hi
  apply word_ext; intro j hj
  have h1 := getByte_of_word s (B := B + k) (by omega) (8 * i + j) (by omega)
  rw [show 8 * ((8 * i + j) / 8) = 8 * i by omega, show (8 * i + j) % 8 = j by omega] at h1
  rw [← h1, show B + k + (8 * i + j) = B + (k + (8 * i + j)) by omega, hb _ (by omega),
    extractByte_bytesToWordLE _ j hj, List.getElem?_take_of_lt hj, List.getElem?_drop,
    hget (8 * i + j) (by omega)]
  rfl

end ShrincsGolfCandidate.S2769.Machine.Lz
