import ShrincsGolfCandidate.Match.Machine.Lz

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
    else if r + 1 < n ∧ byteOf M (r + 1) ≤ w then
      some (byteOf M r - 30, w - byteOf M (r + 1), r + 2) else none
  else none

def shortRun (n : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, M, r, w =>
    match shortHead n M r w with
    | none => none
    | some (L, src, r') =>
      match lzCopy n L M src w with
      | none => none
      | some M' => if w + L = n then some M' else shortRun n f M' r' (w + L)


/-- Both arms converge on the shared six-word copy loop at word 12. -/
def shortCode : List (BitVec 32) := [
  0x00054283#32, 0x00150513#32, 0xfe028313#32, 0x00035a63#32,
  0x00128313#32, 0x00050393#32, 0x00650533#32, 0x0140006f#32,
  0x00054383#32, 0x00150513#32, 0x00230313#32, 0x407583b3#32,
  0x0003ce03#32, 0x01c58023#32, 0x00138393#32, 0x00158593#32, 0xfff30313#32, 0xfe0316e3#32,
  0xfac59ce3#32]

abbrev shortLitCode := (shortCode.drop 4).take 4
abbrev shortIncCode := (shortCode.drop 9).take 1
abbrev shortEndCode := (shortCode.drop 18).take 1

shrincs_block shortLitBlock := symRun {} shortLitCode 0x1000#64 4
shrincs_block shortIncBlock := symRun {} shortIncCode 0x1000#64 1
shrincs_block shortEndBlock := symRun {} shortEndCode 0x1000#64 1

theorem short_lit_run {im : Image} {pc : Word} (hc : CodeAt im pc shortLitCode) (s : MachineState)
    (hp : s.pc = pc) {c a : Nat} (h5 : s.getReg .x5 = W c) (h10 : s.getReg .x10 = W a) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = pc + W (4 * 8) ∧
      u.getReg .x6 = W (c + 1) ∧ u.getReg .x7 = W a ∧ u.getReg .x10 = W (a + (c + 1)) ∧
      u.getReg .x11 = s.getReg .x11 ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc shortLitBlock (by decide) hc s hp
    (by simp [Result.obligs, shortLitBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : shortLitBlock.res.pc.eval s = 4128#64 := by simp only [shortLitBlock.res, E.eval]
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

theorem short_end_run {im : Image} {base : Word} (hc : CodeAt im (base + W (4 * 18)) shortEndCode)
    (s : MachineState) (hp : s.pc = base + W (4 * 18)) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h11 : s.getReg .x11 = W a) (h12 : s.getReg .x12 = W b) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = (if a = b then base + W (4 * 19) else base) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W a ∧ u.getReg .x12 = W b ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc shortEndBlock (by decide) hc s hp
    (by simp [Result.obligs, shortEndBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : shortEndBlock.res.pc.eval s =
        if (W a != W b) = true then 4024#64 else 4100#64 := by
      simp only [shortEndBlock.res, E.eval, CmpOp.eval, h11, h12]
    rw [hev]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_neg (by simp)]
      exact bv_reloc_off base (W (4 * 18)) 4100#64 (W (4 * 19)) (by decide)
    · have hne : (W a != W b) = true := by
        rw [bne_iff_ne]; exact fun e => h (W_inj ha hb e)
      rw [if_neg h, if_pos hne]
      exact (bv_reloc_off base (W (4 * 18)) 4024#64 0#64 (by decide)).trans (BitVec.add_zero _)
  · simp only [SymState.toState_getReg, shortEndBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, shortEndBlock.res, RegFile.get, E.eval, h11]
  · simp only [SymState.toState_getReg, shortEndBlock.res, RegFile.get, E.eval, h12]
  · simp only [SymState.toState_getReg, shortEndBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem short_head_run {im : Image} {base : Word} (hc : CodeAt im base shortCode)
    {B n : Nat} (hBn : B + n ≤ MEMORY_BYTES)
    {M r w L src r' : Nat} {s : MachineState} (hhead : shortHead n M r w = some (L, src, r'))
    (hw : w ≤ n) (hp : s.pc = base) (h10 : s.getReg .x10 = W (B + r))
    (h11 : s.getReg .x11 = W (B + w)) (hb : BytesAt s B n M) :
    ∃ u k, k + 1 ≤ 8 * (r' - r) ∧ r < r' ∧ (r' ≤ n ∨ r' = src + L) ∧ 1 ≤ L ∧ L ≤ 256 ∧
      Steps im s k k u ∧ u.pc = base + W (4 * 12) ∧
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
    split at hhead
    swap
    · cases hhead
    rename_i hcond
    cases hhead
    have st3 := lbu_step hc 8 (w := 0x00054383#32) (rd := .x7) (rs := .x10) rfl rfl
      hu1pc hBn hu1b hcond.1 hu1_10'
    obtain ⟨h3pc, h3_7, h3r, h3mem⟩ :=
      step_frame u1 (rd := .x7) (W (byteOf M (r + 1))) (by decide)
    generalize (u1.setReg .x7 (W (byteOf M (r + 1)))).setPC (u1.pc + 4#64) = s3
      at st3 h3pc h3_7 h3r h3mem
    have h3pc' : s3.pc = base + W (4 * 9) := by rw [h3pc, hu1pc]; exact pc_add base 8 1
    obtain ⟨u3, st4, hu3pc, hu3_10, hu3_6, hu3_7, hu3_11, hu3_12, hu3_2, hu3mem⟩ :=
      short_inc_run (CodeAt.sub hc 9 1 (by decide)) s3 h3pc' (x := byteOf M r - 32) (by omega)
        ((h3r _ (by decide)).trans hu1_6')
    rw [pc_add] at hu3pc
    obtain ⟨u4, st5, hu4pc, hu4_6, hu4_7, hu4_10, hu4_11, hu4_12, hu4_2, hu4mem⟩ :=
      m2_run (CodeAt.sub hc 10 2 (by decide)) u3 hu3pc (x := byteOf M r - 32) (a := B + w)
        (d := byteOf M (r + 1)) (by omega) (by omega) hu3_6
        (hu3_11.trans ((h3r _ (by decide)).trans hu1_11')) (hu3_7.trans h3_7)
    refine ⟨u4, 8, by omega, by omega, Or.inl (by omega), by omega, by omega,
      Steps.of_eq ((((st1.trans st2).trans st3).trans st4).trans st5) rfl rfl,
      by rw [hu4pc, pc_add], ?_, ?_, ?_, hu4_11, ?_, ?_,
      fun a => (hu4mem a).trans ((hu3mem a).trans ((h3mem a).trans (hu1mem' a)))⟩
    · rw [hu4_7]; congr 1; omega
    · rw [hu4_6]; congr 1; omega
    · rw [hu4_10, hu3_10, h3r _ (by decide), hu1_10', bv_ofNat_add]
      exact congrArg W (by omega)
    · rw [hu4_12, hu3_12, h3r _ (by decide), hu1_12']
    · rw [hu4_2, hu3_2, h3r _ (by decide), hu1_2']

/-- The whole token loop: from the first token to the exit of the loop. -/
theorem short_loop_run {im : Image} {base : Word} (hc : CodeAt im base shortCode)
    {B n : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) :
    ∀ (f M r w Mf : Nat) (s : MachineState), w ≤ n → r ≤ n →
      shortRun n f M r w = some Mf →
      s.pc = base → s.getReg .x10 = W (B + r) → s.getReg .x11 = W (B + w) →
      s.getReg .x12 = W (B + n) → BytesAt s B n M →
      ∃ t k, k ≤ 6 * (n - w) + 8 * (n - r) ∧ Steps im s k k t ∧ t.pc = base + W (4 * 19) ∧
        t.getReg .x2 = s.getReg .x2 ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro f
  induction f with
  | zero => intro M r w Mf s _ _ h; rw [shortRun] at h; cases h
  | succ f ih =>
    intro M r w Mf s hw hr hrun hp h10 h11 h12 hb
    rw [shortRun] at hrun
    split at hrun
    · cases hrun
    · rename_i L src r' hhead
      split at hrun
      · cases hrun
      · rename_i M' hcopy
        obtain ⟨u, k1, hk1, hrr, hr', hL1, hL2, st1, hupc, hu7, hu6, hu10, hu11, hu12, hu2, humem⟩ :=
          short_head_run hc hBn hhead hw hp h10 h11 hb
        obtain ⟨hsrcL, hwL⟩ := lzCopy_bounds L M src w M' hL1 hcopy
        have hr'n : r' ≤ n := by rcases hr' with h | h <;> omega
        obtain ⟨v, st2, hvpc, hv11, hv10, hv12, hv2, hvb, hvout⟩ :=
          copy_run (CodeAt.sub hc 12 6 (by decide)) hB hBn L M src w M' u hL1 hL2 hcopy hupc
            hu7 hu11 hu6 (hb.congr humem)
        rw [pc_add] at hvpc
        obtain ⟨x, st3, hxpc, hx10, hx11, hx12, hx2, hxmem⟩ :=
          short_end_run (CodeAt.sub hc 18 1 (by decide)) v hvpc (a := B + (w + L)) (b := B + n)
            (by omega) (by omega) hv11 (hv12.trans (hu12.trans h12))
        have hxb : BytesAt x B n M' := hvb.congr hxmem
        have hxout : MemEqOutside [(B, B + n)] s x := fun a ha =>
          (hxmem a).trans ((hvout a ha).trans (humem a))
        have hx2' : x.getReg .x2 = s.getReg .x2 := by rw [hx2, hv2, hu2]
        split at hrun
        · rename_i hdone
          cases hrun
          rw [if_pos (by omega)] at hxpc
          exact ⟨x, k1 + 6 * L + 1, by omega, (st1.trans st2).trans st3, hxpc, hx2', hxb, hxout⟩
        · rename_i hmore
          rw [if_neg (by omega)] at hxpc
          obtain ⟨t, k2, hk2, st4, htpc, ht2, htb, htout⟩ :=
            ih M' r' (w + L) Mf x hwL hr'n hrun hxpc (hx10.trans (hv10.trans hu10)) hx11 hx12 hxb
          exact ⟨t, k1 + 6 * L + 1 + k2, by omega, ((st1.trans st2).trans st3).trans st4, htpc,
            ht2.trans hx2', htb, fun a ha => (htout a ha).trans (hxout a ha)⟩

theorem short_unpack_run {im : Image} {base : Word} (hcode : CodeAt im base shortCode)
    {B n k c pad N f Mf : Nat} {target : List Byte}
    (hB : B % 8 = 0) (hn : n % 8 = 0) (hk : k % 8 = 0)
    (hBn : B + n ≤ MEMORY_BYTES) (hkn : k + pad ≤ n) (hN : N < 2 ^ (8 * c))
    (hrun : shortRun n f (N <<< (8 * k)) (k + pad) 0 = some Mf)
    (hlen : target.length = n) (hm : bytesMatch target Mf 0 = true)
    (s : MachineState) (hpc : s.pc = base)
    (h10 : s.getReg .x10 = W (B + k + pad)) (h11 : s.getReg .x11 = W B)
    (h12 : s.getReg .x12 = W (B + n))
    (hdata : DataAt (natBytes c N) (B + k) s)
    (hzero : ∀ a : Word, B ≤ a.toNat → a.toNat < B + n → (a.toNat < B + k ∨ B + k + c ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t j, j ≤ 6 * n + 8 * (n - (k + pad)) ∧ Steps im s j j t ∧ t.pc = base + W (4 * 19) ∧
      t.getReg .x2 = s.getReg .x2 ∧ DataAt target B t ∧ MemEqOutside [(B, B + n)] s t := by
  have hm24 : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, j, hj, st, htpc, ht2, htb, htout⟩ :=
    short_loop_run hcode hB hBn f (N <<< (8 * k)) (k + pad) 0 Mf s (Nat.zero_le _) hkn hrun hpc
      (by rw [h10, Nat.add_assoc]) (by rw [h11, Nat.add_zero]) h12
      (BytesAt.init hB hk (by omega) hN hdata hzero)
  exact ⟨t, j, by omega, st, htpc, ht2, htb.dataAt hB hn (by omega) hlen hm, htout⟩

end ShrincsGolfCandidate.S2769.Machine.Lz
