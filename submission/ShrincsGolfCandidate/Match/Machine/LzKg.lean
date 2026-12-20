-- (0ba8e4cd), keeping its K2/K3 schedule. Direct 864-byte book, short descriptors,
-- and no final generator increment. Key generation 1,688 words + 322 bytes = 7,074 bytes.
-- (92501051-1e1a-4078-9655-cf3670f065b4) with its 554-word schedule and PR 1029 setup.
-- Retain the PR 1037 signer and our 10,076-byte verifier. Keygen 7,238 bytes. Total 43,346 bytes.
-- Loader lineage includes YBHM056 PR 1024, iwantaname21 PR 1027, PR 1013,
-- RKursatV PR 998 and Sikloon-btc PR 983.
import ShrincsGolfCandidate.Match.Machine.LzE

/-! Keygen-specific decoder, adapted from Sikloon-btc's Lz.lean (PR 983).
The new stream uses only one-byte distances. A distance of zero keeps
a run of initial zero bytes in place. The proof checks all reads and
writes on one buffer, including runs crossing the original input region.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Lz

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)

set_option maxRecDepth 8000


def shortHead (n M r w : Nat) : Option (Nat × Nat × Nat) :=
  if r < n then
    if byteOf M r < 32 then some (byteOf M r + 1, r + 1, r + 1 + (byteOf M r + 1))
    else if byteOf M r - 32 < 128 then
      if 0 < (byteOf M r - 32) % 64 ∧ (if byteOf M r - 32 < 64 then 0 else 64) ≤ w then
        some ((byteOf M r - 32) % 64, w - (if byteOf M r - 32 < 64 then 0 else 64), r + 1)
      else none
    else if r + 1 < n ∧ byteOf M (r + 1) ≤ w ∧ 0 < (byteOf M r - 32) % 64 then
      some ((byteOf M r - 32) % 64, w - byteOf M (r + 1), r + 2) else none
  else none

/-- Lengths 1..63 with either an implicit distance of zero or 64 or a following
distance byte. Literal runs retain the original encoding. All arms reach word 15. -/
def shortCode : List (BitVec 32) := [
  0x00054283#32, 0x00150513#32, 0xfe028313#32, 0x00035a63#32,
  0x00128313#32, 0x00050393#32, 0x00650533#32, 0x0200006f#32,
  0x04037393#32, 0x08037293#32, 0x03f37313#32, 0x00028663#32,
  0x00054383#32, 0x00150513#32, 0x407583b3#32,
  0x0003ce03#32, 0x01c58023#32, 0x00138393#32, 0x00158593#32, 0xfff30313#32, 0xfe0316e3#32,
  0xfac596e3#32]

abbrev shortLitCode := (shortCode.drop 4).take 4
abbrev shortTagCode := (shortCode.drop 8).take 4
abbrev shortIncCode := (shortCode.drop 13).take 1
abbrev shortSubCode := (shortCode.drop 14).take 1
abbrev shortEndCode := (shortCode.drop 21).take 1

shrincs_block shortLitBlock := symRun {} shortLitCode 0x1000#64 4
shrincs_block shortTagBlock := symRun {} shortTagCode 0x1000#64 4
shrincs_block shortIncBlock := symRun {} shortIncCode 0x1000#64 1
shrincs_block shortSubBlock := symRun {} shortSubCode 0x1000#64 1
shrincs_block shortEndBlock := symRun {} shortEndCode 0x1000#64 1

theorem short_lit_run {im : Image} {pc : Word} (hc : CodeAt im pc shortLitCode) (s : MachineState)
    (hp : s.pc = pc) {c a : Nat} (h5 : s.getReg .x5 = W c) (h10 : s.getReg .x10 = W a) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = pc + W (4 * 11) ∧
      u.getReg .x6 = W (c + 1) ∧ u.getReg .x7 = W a ∧ u.getReg .x10 = W (a + (c + 1)) ∧
      u.getReg .x11 = s.getReg .x11 ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc shortLitBlock (by decide) hc s hp
    (by simp [Result.obligs, shortLitBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : shortLitBlock.res.pc.eval s = 4140#64 := by simp only [shortLitBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, shortLitBlock.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, shortLitBlock.res, RegFile.get, E.eval, h10]
  · simp only [SymState.toState_getReg, shortLitBlock.res, RegFile.get, E.eval, BinOp.eval, h5, h10]
    rw [bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]
  · simp only [SymState.toState_getReg, shortLitBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, shortLitBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, shortLitBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem short_inc_run {im : Image} {pc : Word} (hc : CodeAt im pc shortIncCode) (s : MachineState)
    (hp : s.pc = pc) {x : Nat} (hx : x < 224) (h6 : s.getReg .x6 = W x) :
    ∃ u, Steps im s 1 1 u ∧
      u.pc = pc + W (4 * 1) ∧
      u.getReg .x10 = s.getReg .x10 + 1#64 ∧
      u.getReg .x6 = W x ∧ u.getReg .x7 = s.getReg .x7 ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc shortIncBlock (by decide) hc s hp
    (by simp [Result.obligs, shortIncBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : shortIncBlock.res.pc.eval s = 4100#64 := by simp only [shortIncBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, shortIncBlock.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, shortIncBlock.res, RegFile.get, E.eval, h6]
  · simp only [SymState.toState_getReg, shortIncBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, shortIncBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, shortIncBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, shortIncBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem short_end_run {im : Image} {base : Word} (hc : CodeAt im (base + W (4 * 21)) shortEndCode)
    (s : MachineState) (hp : s.pc = base + W (4 * 21)) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h11 : s.getReg .x11 = W a) (h12 : s.getReg .x12 = W b) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = (if a = b then base + W (4 * 22) else base) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W a ∧ u.getReg .x12 = W b ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc shortEndBlock (by decide) hc s hp
    (by simp [Result.obligs, shortEndBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : shortEndBlock.res.pc.eval s =
        if (W a != W b) = true then 4012#64 else 4100#64 := by
      simp only [shortEndBlock.res, E.eval, CmpOp.eval, h11, h12]
    rw [hev]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_neg (by simp)]
      exact bv_reloc_off base (W (4 * 21)) 4100#64 (W (4 * 22)) (by decide)
    · have hne : (W a != W b) = true := by
        rw [bne_iff_ne]; exact fun e => h (W_inj ha hb e)
      rw [if_neg h, if_pos hne]
      exact (bv_reloc_off base (W (4 * 21)) 4012#64 0#64 (by decide)).trans (BitVec.add_zero _)
  · simp only [SymState.toState_getReg, shortEndBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, shortEndBlock.res, RegFile.get, E.eval, h11]
  · simp only [SymState.toState_getReg, shortEndBlock.res, RegFile.get, E.eval, h12]
  · simp only [SymState.toState_getReg, shortEndBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

private theorem short_masks {x : Nat} (hx : x < 224) :
    ((W x &&& 128#64) == 0#64) = decide (x < 128) ∧
    (W x &&& 63#64) = W (x % 64) ∧
    (x < 128 → (W x &&& 64#64) = W (if x < 64 then 0 else 64)) := by
  have h : ∀ i : Fin 224, ((W i.val &&& 128#64) == 0#64) = decide (i.val < 128) ∧
      (W i.val &&& 63#64) = W (i.val % 64) ∧
      (i.val < 128 → (W i.val &&& 64#64) = W (if i.val < 64 then 0 else 64)) := by
    decide +kernel
  exact h ⟨x, hx⟩

theorem short_tag_run {im : Image} {pc : Word} (hc : CodeAt im pc shortTagCode) (s : MachineState)
    (hp : s.pc = pc) {x : Nat} (hx : x < 224) (h6 : s.getReg .x6 = W x) :
    ∃ u, Steps im s 4 4 u ∧
      u.pc = (if x < 128 then pc + W (4 * 6) else pc + W (4 * 4)) ∧
      u.getReg .x6 = W (x % 64) ∧
      (x < 128 → u.getReg .x7 = W (if x < 64 then 0 else 64)) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  obtain ⟨flag, len, dist⟩ := short_masks hx
  refine ⟨_, symRun_reloc shortTagBlock (by decide) hc s hp
    (by simp [Result.obligs, shortTagBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : shortTagBlock.res.pc.eval s =
        if ((W x &&& 128#64) == 0#64) = true then 4120#64 else 4112#64 := by
      change (if ((s.getReg .x6 &&& 128#64) == 0#64) = true then 4120#64 else 4112#64) = _
      rw [h6]
    rw [hev, flag]
    by_cases h : x < 128
    · rw [if_pos h, if_pos (by simpa using h)]; exact bv_reloc_eq pc _ _ rfl
    · rw [if_neg h, if_neg (by simpa using h)]; exact bv_reloc_eq pc _ _ rfl
  · change (s.getReg .x6 &&& 63#64) = _
    rw [h6, len]
  · intro h
    change (s.getReg .x6 &&& 64#64) = _
    rw [h6, dist h]
  · rfl
  · rfl
  · rfl
  · rfl
  · exact SymState.memEq_of_nil rfl s _

theorem short_sub_run {im : Image} {pc : Word} (hc : CodeAt im pc shortSubCode) (s : MachineState)
    (hp : s.pc = pc) {x a d : Nat} (hda : d ≤ a) (ha : a < 2 ^ 64)
    (h6 : s.getReg .x6 = W x) (h11 : s.getReg .x11 = W a) (h7 : s.getReg .x7 = W d) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = pc + W (4 * 1) ∧
      u.getReg .x6 = W x ∧ u.getReg .x7 = W (a - d) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W a ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc shortSubBlock (by decide) hc s hp
    (by simp [Result.obligs, shortSubBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : shortSubBlock.res.pc.eval s = 4100#64 := by simp only [shortSubBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · exact h6
  · change s.getReg .x11 - s.getReg .x7 = _
    rw [h11, h7]
    exact bv_ofNat_sub hda ha
  · rfl
  · exact h11
  · rfl
  · rfl
  · exact SymState.memEq_of_nil rfl s _

theorem short_head_run {im : Image} {base : Word} (hc : CodeAt im base shortCode)
    {B n : Nat} (hBn : B + n ≤ MEMORY_BYTES)
    {M r w L src r' : Nat} {s : MachineState} (hhead : shortHead n M r w = some (L, src, r'))
    (hw : w ≤ n) (hp : s.pc = base) (h10 : s.getReg .x10 = W (B + r))
    (h11 : s.getReg .x11 = W (B + w)) (hb : BytesAt s B n M) :
    ∃ u k, k + 1 ≤ 12 ∧ r < r' ∧ (r' ≤ n ∨ r' = src + L) ∧ 1 ≤ L ∧ L ≤ 256 ∧
      Steps im s k k u ∧ u.pc = base + W (4 * 15) ∧
      u.getReg .x7 = W (B + src) ∧ u.getReg .x6 = W L ∧ u.getReg .x10 = W (B + r') ∧
      u.getReg .x11 = W (B + w) ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hc256 := byteOf_lt M r
  unfold shortHead at hhead
  split at hhead
  swap
  · cases hhead
  rename_i hr
  -- lbu t0, 0(a0)
  have st1 := lbu_step hc 0 (w := 0x00054283#32) (rd := .x5) (rs := .x10) rfl rfl
    (hp.trans (BitVec.add_zero _).symm) hBn hb hr h10
  obtain ⟨h1pc, h1_5, h1r, h1mem⟩ := step_frame s (rd := .x5) (W (byteOf M r)) (by decide)
  generalize (s.setReg .x5 (W (byteOf M r))).setPC (s.pc + 4#64) = s1 at st1 h1pc h1_5 h1r h1mem
  have h1pc' : s1.pc = base + W (4 * 1) := by rw [h1pc, hp]
  obtain ⟨u1, st2, hu1pc, hu1_10, hu1_6, hu1_5, hu1_11, hu1_12, hu1_2, hu1mem⟩ :=
    d1_run (CodeAt.sub hc 1 3 (by decide)) s1 h1pc' hc256 h1_5
  have hu1_10' : u1.getReg .x10 = W (B + (r + 1)) := by
    rw [hu1_10, h1r _ (by decide), h10, bv_ofNat_add, Nat.add_assoc]
  have hu1_11' : u1.getReg .x11 = W (B + w) := by rw [hu1_11, h1r _ (by decide), h11]
  have hu1_12' : u1.getReg .x12 = s.getReg .x12 := by rw [hu1_12, h1r _ (by decide)]
  have hu1_2' : u1.getReg .x2 = s.getReg .x2 := by rw [hu1_2, h1r _ (by decide)]
  have hu1mem' : ∀ a, u1.getMem a = s.getMem a := fun a => (hu1mem a).trans (h1mem a)
  have hu1b : BytesAt u1 B n M := hb.congr hu1mem'
  split at hhead
  · -- literal run
    rename_i hlt
    cases hhead
    rw [if_neg (by omega), pc_add] at hu1pc
    obtain ⟨u2, st3, hu2pc, hu2_6, hu2_7, hu2_10, hu2_11, hu2_12, hu2_2, hu2mem⟩ :=
      short_lit_run (CodeAt.sub hc 4 4 (by decide)) u1 hu1pc hu1_5 hu1_10'
    refine ⟨u2, 8, by omega, by omega, Or.inr rfl, by omega, by omega,
      Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, by rw [hu2pc, pc_add], hu2_7, hu2_6,
      ?_, hu2_11.trans hu1_11', hu2_12.trans hu1_12', hu2_2.trans hu1_2',
      fun a => (hu2mem a).trans (hu1mem' a)⟩
    rw [hu2_10]; congr 1; omega
  · rename_i hge
    rw [if_pos (by omega), pc_add] at hu1pc
    have hu1_6' : u1.getReg .x6 = W (byteOf M r - 32) := by
      rw [hu1_6]; exact W_add_neg (by omega) (by omega) (by decide)
    obtain ⟨u2, stTag, hu2pc, hu2_6, hu2_7, hu2_10, hu2_11, hu2_12, hu2_2, hu2mem⟩ :=
      short_tag_run (CodeAt.sub hc 8 4 (by decide)) u1 hu1pc (by omega) hu1_6'
    have hu2_10' := hu2_10.trans hu1_10'
    have hu2_11' := hu2_11.trans hu1_11'
    have hu2_12' := hu2_12.trans hu1_12'
    have hu2_2' := hu2_2.trans hu1_2'
    have hu2mem' : ∀ a, u2.getMem a = s.getMem a := fun a => (hu2mem a).trans (hu1mem' a)
    have hl := Nat.mod_lt (byteOf M r - 32) (by decide : 0 < 64)
    split at hhead
    · rename_i hshort
      rw [if_pos hshort, pc_add] at hu2pc
      have hcond : 0 < (byteOf M r - 32) % 64 ∧ (if byteOf M r - 32 < 64 then 0 else 64) ≤ w := by
        by_contra h
        rw [if_neg h] at hhead
        cases hhead
      rw [if_pos hcond] at hhead
      cases hhead
      obtain ⟨u4, st5, hu4pc, hu4_6, hu4_7, hu4_10, hu4_11, hu4_12, hu4_2, hu4mem⟩ :=
        short_sub_run (CodeAt.sub hc 14 1 (by decide)) u2 hu2pc
          (x := (byteOf M r - 32) % 64) (a := B + w) (d := if byteOf M r - 32 < 64 then 0 else 64)
          (Nat.le_trans hcond.2 (Nat.le_add_left _ _)) (by omega) hu2_6 hu2_11' (hu2_7 hshort)
      refine ⟨u4, 9, by decide, by omega, Or.inl (by omega), hcond.1, by omega,
        Steps.of_eq (((st1.trans st2).trans stTag).trans st5) rfl rfl, by rw [hu4pc, pc_add],
        ?_, hu4_6, hu4_10.trans hu2_10', hu4_11, hu4_12.trans hu2_12', hu4_2.trans hu2_2',
        fun a => (hu4mem a).trans (hu2mem' a)⟩
      rw [hu4_7, Nat.add_sub_assoc hcond.2]
    · rename_i hlong
      rw [if_neg hlong, pc_add] at hu2pc
      split at hhead
      swap
      · cases hhead
      rename_i hcond
      cases hhead
      have hu2b : BytesAt u2 B n M := hb.congr hu2mem'
      have st3 := lbu_step hc 12 (w := 0x00054383#32) (rd := .x7) (rs := .x10) rfl rfl
        hu2pc hBn hu2b hcond.1 hu2_10'
      obtain ⟨h3pc, h3_7, h3r, h3mem⟩ :=
        step_frame u2 (rd := .x7) (W (byteOf M (r + 1))) (by decide)
      generalize (u2.setReg .x7 (W (byteOf M (r + 1)))).setPC (u2.pc + 4#64) = s3
        at st3 h3pc h3_7 h3r h3mem
      have h3pc' : s3.pc = base + W (4 * 13) := by rw [h3pc, hu2pc]; exact pc_add base 12 1
      obtain ⟨u3, st4, hu3pc, hu3_10, hu3_6, hu3_7, hu3_11, hu3_12, hu3_2, hu3mem⟩ :=
        short_inc_run (CodeAt.sub hc 13 1 (by decide)) s3 h3pc' (x := (byteOf M r - 32) % 64) (by omega)
          ((h3r _ (by decide)).trans hu2_6)
      rw [pc_add] at hu3pc
      obtain ⟨u4, st5, hu4pc, hu4_6, hu4_7, hu4_10, hu4_11, hu4_12, hu4_2, hu4mem⟩ :=
        short_sub_run (CodeAt.sub hc 14 1 (by decide)) u3 hu3pc (x := (byteOf M r - 32) % 64)
          (a := B + w) (d := byteOf M (r + 1)) (by omega) (by omega) hu3_6
          (hu3_11.trans ((h3r _ (by decide)).trans hu2_11')) (hu3_7.trans h3_7)
      refine ⟨u4, 11, by decide, by omega, Or.inl (by omega), hcond.2.2, by omega,
        Steps.of_eq (((((st1.trans st2).trans stTag).trans st3).trans st4).trans st5) rfl rfl,
        by rw [hu4pc, pc_add], ?_, hu4_6, ?_, hu4_11, ?_, ?_,
        fun a => (hu4mem a).trans ((hu3mem a).trans ((h3mem a).trans (hu2mem' a)))⟩
      · rw [hu4_7, Nat.add_sub_assoc hcond.2.1]
      · rw [hu4_10, hu3_10, h3r _ (by decide), hu2_10', bv_ofNat_add]
        exact congrArg W (by omega)
      · rw [hu4_12, hu3_12, h3r _ (by decide), hu2_12']
      · rw [hu4_2, hu3_2, h3r _ (by decide), hu2_2']

/-- The whole token loop: from the first token to the exit of the loop. -/
def shortRunE (n e : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, M, r, w =>
    match shortHead n M r w with
    | none => none
    | some (L, src, r') =>
      match lzCopy n L M src w with
      | none => none
      | some M' =>
        if w + L = e then some M' else if w + L < e then shortRunE n e f M' r' (w + L) else none

/-- The token loop with the limit register at `B + e`. -/
theorem short_loop_runE {im : Image} {base : Word} (hc : CodeAt im base shortCode)
    {B n e : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) (he : e ≤ n) :
    ∀ (f M r w Mf : Nat) (s : MachineState), w ≤ e → r ≤ n →
      shortRunE n e f M r w = some Mf →
      s.pc = base → s.getReg .x10 = W (B + r) → s.getReg .x11 = W (B + w) →
      s.getReg .x12 = W (B + e) → BytesAt s B n M →
      ∃ t k, k ≤ 6 * (e - w) + 12 * f ∧ Steps im s k k t ∧ t.pc = base + W (4 * 22) ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x11 = W (B + e) ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro f
  induction f with
  | zero => intro M r w Mf s _ _ h; rw [shortRunE] at h; cases h
  | succ f ih =>
    intro M r w Mf s hw hr hrun hp h10 h11 h12 hb
    rw [shortRunE] at hrun
    split at hrun
    · cases hrun
    · rename_i L src r' hhead
      split at hrun
      · cases hrun
      · rename_i M' hcopy
        obtain ⟨u, k1, hk1, hrr, hr', hL1, hL2, st1, hupc, hu7, hu6, hu10, hu11, hu12, hu2, humem⟩ :=
          short_head_run hc hBn hhead (hw.trans he) hp h10 h11 hb
        obtain ⟨hsrcL, hwL⟩ := lzCopy_bounds L M src w M' hL1 hcopy
        have hr'n : r' ≤ n := by rcases hr' with h | h <;> omega
        obtain ⟨v, st2, hvpc, hv11, hv10, hv12, hv2, hvb, hvout⟩ :=
          copy_run (CodeAt.sub hc 15 6 (by decide)) hB hBn L M src w M' u hL1 hL2 hcopy hupc
            hu7 hu11 hu6 (hb.congr humem)
        rw [pc_add] at hvpc
        obtain ⟨x, st3, hxpc, hx10, hx11, hx12, hx2, hxmem⟩ :=
          short_end_run (CodeAt.sub hc 21 1 (by decide)) v hvpc (a := B + (w + L)) (b := B + e)
            (by omega) (by omega) hv11 (hv12.trans (hu12.trans h12))
        have hxb : BytesAt x B n M' := hvb.congr hxmem
        have hxout : MemEqOutside [(B, B + n)] s x := fun a ha =>
          (hxmem a).trans ((hvout a ha).trans (humem a))
        have hx2' : x.getReg .x2 = s.getReg .x2 := by rw [hx2, hv2, hu2]
        split at hrun
        · rename_i hdone
          cases hrun
          rw [if_pos (by omega)] at hxpc
          exact ⟨x, k1 + 6 * L + 1, by omega, (st1.trans st2).trans st3, hxpc, hx2', by rw [hx11, hdone], hxb, hxout⟩
        · rename_i hmore
          split at hrun
          · rename_i hlt
            rw [if_neg (by omega)] at hxpc
            obtain ⟨t, k2, hk2, st4, htpc, ht2, ht11, htb, htout⟩ :=
              ih M' r' (w + L) Mf x (by omega) hr'n hrun hxpc (hx10.trans (hv10.trans hu10))
                hx11 hx12 hxb
            exact ⟨t, k1 + 6 * L + 1 + k2, by omega, ((st1.trans st2).trans st3).trans st4, htpc,
              ht2.trans hx2', ht11, htb, fun a ha => (htout a ha).trans (hxout a ha)⟩
          · cases hrun

def kgLzNat : Nat := 0x47492559e74902580f7700050004000200000000002666a27ef1a86859c0016f64002748002778002d0d97c002240138310263d2a000982ae005270500279c00842264bf200096aea0056f27a36c027001754e0064b8e0009634c005670d00274e006e1a4001344ba264af20008e354005678c0027190059ad78270064ac00008bfe10052301006b270080ae16b001340fa263da10000088890580a879002774a4f5ab1e0035300065d0000084c940050ca7a00058b275a428e001340ba264900000823b400597a600da0127f2a635a664a366600133aa2a5000656c00007f0840052324000002220427a8a2291000000119700534600064d92c00007aa280062380000005dd0467a82a20000005514005347000320000d805670da51c5c0148ad2440003c0204012ca400700123080010ab220d0027010025dad288022598ec0002

def kgLzOut : Nat := 0x13800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec00 + (kgLzNat <<< (8 * 2080))

theorem kgLzNat_lt : kgLzNat < 2 ^ (8 * 322) := by decide +kernel

theorem kgLz_run : shortRunE 2408 864 132 (kgLzNat <<< (8 * 2080)) 2080 0 = some kgLzOut := by
  decide +kernel

end ShrincsGolfCandidate.S2769.Machine.Lz

namespace ShrincsGolfCandidate.S2769.Machine.LzKg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)
open ShrincsGolfCandidate.S2769.Machine.Lz (W)

set_option maxRecDepth 8000

/-- Read from the initial sp, write from 0xfff690 to 0xfff9f0, retain the descriptor pointer. -/
def setupCode : List (BitVec 32) :=
  [0x00010513#32, 0xb4010613#32, 0xca060593#32, 0x13010113#32]

def stage : List (BitVec 32) := setupCode ++ Lz.shortCode

theorem stage_length : stage.length = 26 := rfl

shrincs_block setupBlock := symRun {} setupCode 0x2964#64 4

def data : List Byte := Lz.natBytes 322 Lz.kgLzNat

theorem data_length : data.length = 322 := Lz.natBytes_length _ _

/-- Keep the previous bound for the complete startup budget. -/
abbrev stageSteps : Nat := 8454

theorem run {im : Image} (hc : CodeAt im 0x2964#64 stage) {target desc : List Byte}
    (hlen : target.length = 864) (hm : Lz.bytesMatch target Lz.kgLzOut 0 = true)
    (hd : desc.length = 24) (hdm : Lz.bytesMatch desc (Lz.kgLzOut >>> (8 * 2384)) 0 = true)
    (s : MachineState) (hpc : s.pc = 0x2964#64) (hsp : s.getReg .x2 = W 0xfffeb0)
    (hdata : DataAt data 0xfffeb0 s)
    (hzero : ∀ a : Word, 0xfff690 ≤ a.toNat → (a.toNat < 0xfffeb0 ∨ 0xfffff2 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t k, k ≤ stageSteps ∧ Steps im s k k t ∧ t.pc = 0x29cc#64 ∧ t.getReg .x2 = W 0xffffe0 ∧
      DataAt target 0xfff690 t ∧ t.getReg .x11 = W 0xfff9f0 ∧ DataAt desc 0xffffe0 t ∧
      MemEqOutside [(0xfff690, 0x1000000)] s t := by
  have hcSetup : CodeAt im 0x2964#64 setupCode := CodeAt.sub hc 0 4 (by decide)
  have hcLoop : CodeAt im 0x2974#64 Lz.shortCode := CodeAt.sub hc 4 22 (by decide)
  let u := setupBlock.res.toState s
  have st1 : Steps im s 4 4 u := symRun_sound setupBlock hcSetup s hpc trivial
  have hu_mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu2 : u.getReg .x2 = W 0xffffe0 := by
    change s.getReg .x2 + 304#64 = _
    rw [hsp]; decide
  have hu10 : u.getReg .x10 = W 0xfffeb0 := hsp
  have hu11 : u.getReg .x11 = W 0xfff690 := by
    change s.getReg .x2 + 0xfffffffffffff7e0#64 = _
    rw [hsp]; decide
  have hu12 : u.getReg .x12 = W 0xfff9f0 := by
    change s.getReg .x2 + 0xfffffffffffffb40#64 = _
    rw [hsp]; decide
  have hb : Lz.BytesAt u 0xfff690 2408 (Lz.kgLzNat <<< (8 * 2080)) :=
    Lz.BytesAt.init (B := 0xfff690) (n := 2408) (k := 2080) (c := 322)
      (by decide) (by decide) (by decide) Lz.kgLzNat_lt
      (fun i hi => (hu_mem _).trans (hdata i hi))
      (fun a lo high hor => (hu_mem a).trans (hzero a lo hor))
  obtain ⟨v,j,hj,st2,hvpc,hv2,hv11,hb',ho⟩ :=
    Lz.short_loop_runE hcLoop (B := 0xfff690) (n := 2408) (e := 864)
      (by decide) (by decide) (by decide) 132 _ 2080 0 _ u (by decide) (by decide)
      Lz.kgLz_run rfl hu10 hu11 hu12 hb
  refine ⟨v,4+j,by unfold stageSteps; omega,st1.trans st2,hvpc,hv2.trans hu2,?_,hv11,?_,?_⟩
  · exact hb'.dataAt_le (by decide) (by decide) (by decide) (by decide) hlen hm
  · exact (hb'.suffix 2384 (by decide)).dataAt (by decide) (by decide) (by decide) hd hdm
  · intro a ha
    exact (ho a (by simp at ha ⊢; omega)).trans (hu_mem a)

end ShrincsGolfCandidate.S2769.Machine.LzKg
