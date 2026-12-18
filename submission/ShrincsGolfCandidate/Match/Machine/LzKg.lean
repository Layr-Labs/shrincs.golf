-- Modified 2026-12-18 (Yukon, X5: one-byte-distance keygen stream and a 19-word unpacking loop; one-byte-distance keygen decoder: YBHM056, submission 4c9c375c): `lz1Head`/`lz1Run`, the 19-word `lz1LoopCode` and `unpack1_run` (new); the re-coded stream (one-byte distances, two zero bytes first); 4 setup words; the stage is 24 words.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
import ShrincsGolfCandidate.Match.Machine.Lz
-- Added 2026-12-16 (Yukon, packed data): the key generator's data segment is stored packed and unpacked in place at startup; base PiHiker PR 984.

/-! # The key generator's packed data segment (`LzKg`)

`kgLzNat` is the packed data segment of the key generator (373 bytes, little-endian, as one
number) and `kgLzOut` the unpacked region `[0xfffc80, 2^24)` (896 bytes), which is the data segment
the startup code was written for.  The packed segment is loaded at `0xfffe80`, offset `512` of the
region.  `kgLz_run` is the kernel evaluation of the unpacking model on it; `run` lifts it to
any image that holds the 32-word stage at `0x2ae0`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Lz

section OneByte
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)

set_option maxRecDepth 8000

/-! ### Yukon X5: the one-byte-distance unpacking loop (key generator)

One-byte-distance keygen decoder: YBHM056, submission 4c9c375c.  The key generator's stream uses
only one-byte distances, so its loop drops the two-byte branch: 19 words, the same literal and copy
code as `lzLoopCode`.  The proof follows Sections 6-9 with the shorter head. -/

/-- One token with one-byte distances only: `c < 32` starts a literal run of `c + 1` bytes, every
other control byte a back reference of length `c - 30` at the distance in the next byte. -/
def lz1Head (n M r w : Nat) : Option (Nat × Nat × Nat) :=
  if r < n then
    if byteOf M r < 32 then some (byteOf M r + 1, r + 1, r + 1 + (byteOf M r + 1))
    else if r + 1 < n ∧ byteOf M (r + 1) ≤ w then
      some (byteOf M r - 30, w - byteOf M (r + 1), r + 2) else none
  else none

/-- The token loop of `lz1Head`. -/
def lz1Run (n : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, M, r, w =>
    match lz1Head n M r w with
    | none => none
    | some (L, src, r') =>
      match lzCopy n L M src w with
      | none => none
      | some M' => if w + L = n then some M' else lz1Run n f M' r' (w + L)

/-- The one-byte-distance token loop (19 words, position independent). -/
def lz1LoopCode : List (BitVec 32) := [
  0x00054283#32, 0x00150513#32, 0xfe028313#32, 0x00035a63#32,
  0x00128313#32, 0x00050393#32, 0x00650533#32, 0x0140006f#32,
  0x00054383#32, 0x00150513#32, 0x00230313#32, 0x407583b3#32,
  0x0003ce03#32, 0x01c58023#32, 0x00138393#32, 0x00158593#32,
  0xfff30313#32, 0xfe0316e3#32, 0xfac59ce3#32]

theorem lz1LoopCode_length : lz1LoopCode.length = 19 := rfl

abbrev lz1LitCode : List (BitVec 32) := (lz1LoopCode.drop 4).take 4
abbrev lz1MCode : List (BitVec 32) := (lz1LoopCode.drop 9).take 3
abbrev lz1EndCode : List (BitVec 32) := (lz1LoopCode.drop 18).take 1

shrincs_block lz1LitBlock := symRun {} lz1LitCode 0x1000#64 4
shrincs_block lz1MBlock := symRun {} lz1MCode 0x1000#64 3
shrincs_block lz1EndBlock := symRun {} lz1EndCode 0x1000#64 1

theorem lit1_run {im : Image} {pc : Word} (hc : CodeAt im pc lz1LitCode) (s : MachineState)
    (hp : s.pc = pc) {c a : Nat} (h5 : s.getReg .x5 = W c) (h10 : s.getReg .x10 = W a) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = pc + W (4 * 8) ∧
      u.getReg .x6 = W (c + 1) ∧ u.getReg .x7 = W a ∧ u.getReg .x10 = W (a + (c + 1)) ∧
      u.getReg .x11 = s.getReg .x11 ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lz1LitBlock (by decide) hc s hp
    (by simp [Result.obligs, lz1LitBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lz1LitBlock.res.pc.eval s = 4128#64 := by simp only [lz1LitBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lz1LitBlock.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, lz1LitBlock.res, RegFile.get, E.eval, h10]
  · simp only [SymState.toState_getReg, lz1LitBlock.res, RegFile.get, E.eval, BinOp.eval, h5, h10]
    rw [bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]
  · simp only [SymState.toState_getReg, lz1LitBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lz1LitBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lz1LitBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem mt1_run {im : Image} {pc : Word} (hc : CodeAt im pc lz1MCode) (s : MachineState)
    (hp : s.pc = pc) {x a d : Nat} (hda : d ≤ a) (ha : a < 2 ^ 64)
    (h6 : s.getReg .x6 = W x) (h11 : s.getReg .x11 = W a) (h7 : s.getReg .x7 = W d) :
    ∃ u, Steps im s 3 3 u ∧ u.pc = pc + W (4 * 3) ∧
      u.getReg .x6 = W (x + 2) ∧ u.getReg .x7 = W (a - d) ∧
      u.getReg .x10 = s.getReg .x10 + 1#64 ∧ u.getReg .x11 = W a ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lz1MBlock (by decide) hc s hp
    (by simp [Result.obligs, lz1MBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lz1MBlock.res.pc.eval s = 4108#64 := by simp only [lz1MBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lz1MBlock.res, RegFile.get, E.eval, BinOp.eval, h6]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, lz1MBlock.res, RegFile.get, E.eval, BinOp.eval, h7, h11]
    exact bv_ofNat_sub hda ha
  · simp only [SymState.toState_getReg, lz1MBlock.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, lz1MBlock.res, RegFile.get, E.eval, h11]
  · simp only [SymState.toState_getReg, lz1MBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lz1MBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem end1_run {im : Image} {base : Word} (hc : CodeAt im (base + W (4 * 18)) lz1EndCode)
    (s : MachineState) (hp : s.pc = base + W (4 * 18)) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h11 : s.getReg .x11 = W a) (h12 : s.getReg .x12 = W b) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = (if a = b then base + W (4 * 19) else base) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W a ∧ u.getReg .x12 = W b ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lz1EndBlock (by decide) hc s hp
    (by simp [Result.obligs, lz1EndBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lz1EndBlock.res.pc.eval s =
        if (W a != W b) = true then 4024#64 else 4100#64 := by
      simp only [lz1EndBlock.res, E.eval, CmpOp.eval, h11, h12]
    rw [hev]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_neg (by simp)]
      exact bv_reloc_off base (W (4 * 18)) 4100#64 (W (4 * 19)) (by decide)
    · have hne : (W a != W b) = true := by
        rw [bne_iff_ne]; exact fun e => h (W_inj ha hb e)
      rw [if_neg h, if_pos hne]
      exact (bv_reloc_off base (W (4 * 18)) 4024#64 0#64 (by decide)).trans (BitVec.add_zero _)
  · simp only [SymState.toState_getReg, lz1EndBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lz1EndBlock.res, RegFile.get, E.eval, h11]
  · simp only [SymState.toState_getReg, lz1EndBlock.res, RegFile.get, E.eval, h12]
  · simp only [SymState.toState_getReg, lz1EndBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem head1_run {im : Image} {base : Word} (hc : CodeAt im base lz1LoopCode)
    {B n : Nat} (hBn : B + n ≤ MEMORY_BYTES)
    {M r w L src r' : Nat} {s : MachineState} (hhead : lz1Head n M r w = some (L, src, r'))
    (hw : w ≤ n) (hp : s.pc = base) (h10 : s.getReg .x10 = W (B + r))
    (h11 : s.getReg .x11 = W (B + w)) (hb : BytesAt s B n M) :
    ∃ u k, k + 1 ≤ 8 * (r' - r) ∧ r < r' ∧ (r' ≤ n ∨ r' = src + L) ∧ 1 ≤ L ∧ L ≤ 256 ∧
      Steps im s k k u ∧ u.pc = base + W (4 * 12) ∧
      u.getReg .x7 = W (B + src) ∧ u.getReg .x6 = W L ∧ u.getReg .x10 = W (B + r') ∧
      u.getReg .x11 = W (B + w) ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hc256 := byteOf_lt M r
  unfold lz1Head at hhead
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
  have hcD1 : CodeAt im (base + W (4 * 1)) lzD1Code := CodeAt.sub hc 1 3 (by decide)
  obtain ⟨u1, st2, hu1pc, hu1_10, hu1_6, hu1_5, hu1_11, hu1_12, hu1_2, hu1mem⟩ :=
    d1_run hcD1 s1 h1pc' hc256 h1_5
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
      lit1_run (CodeAt.sub hc 4 4 (by decide)) u1 hu1pc hu1_5 hu1_10'
    refine ⟨u2, 8, by omega, by omega, Or.inr rfl, by omega, by omega,
      Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, by rw [hu2pc, pc_add], hu2_7, hu2_6,
      ?_, hu2_11.trans hu1_11', hu2_12.trans hu1_12', hu2_2.trans hu1_2',
      fun a => (hu2mem a).trans (hu1mem' a)⟩
    rw [hu2_10]; congr 1; omega
  · -- match with a one-byte distance
    rename_i hge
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
    obtain ⟨u4, st4, hu4pc, hu4_6, hu4_7, hu4_10, hu4_11, hu4_12, hu4_2, hu4mem⟩ :=
      mt1_run (CodeAt.sub hc 9 3 (by decide)) s3 h3pc' (x := byteOf M r - 32) (a := B + w)
        (d := byteOf M (r + 1)) (by omega) (by omega) ((h3r _ (by decide)).trans hu1_6')
        ((h3r _ (by decide)).trans hu1_11') h3_7
    refine ⟨u4, 8, by omega, by omega, Or.inl (by omega), by omega, by omega,
      Steps.of_eq (((st1.trans st2).trans st3).trans st4) rfl rfl,
      by rw [hu4pc, pc_add], ?_, ?_, ?_, hu4_11, ?_, ?_,
      fun a => (hu4mem a).trans ((h3mem a).trans (hu1mem' a))⟩
    · rw [hu4_7]; congr 1; omega
    · rw [hu4_6]; congr 1; omega
    · rw [hu4_10, h3r _ (by decide), hu1_10', bv_ofNat_add]
      exact congrArg W (by omega)
    · rw [hu4_12, h3r _ (by decide), hu1_12']
    · rw [hu4_2, h3r _ (by decide), hu1_2']

/-- The whole one-byte-distance token loop. -/
theorem loop1_run {im : Image} {base : Word} (hc : CodeAt im base lz1LoopCode)
    {B n : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) :
    ∀ (f M r w Mf : Nat) (s : MachineState), w ≤ n → r ≤ n →
      lz1Run n f M r w = some Mf →
      s.pc = base → s.getReg .x10 = W (B + r) → s.getReg .x11 = W (B + w) →
      s.getReg .x12 = W (B + n) → BytesAt s B n M →
      ∃ t k, k ≤ 6 * (n - w) + 8 * (n - r) ∧ Steps im s k k t ∧ t.pc = base + W (4 * 19) ∧
        t.getReg .x2 = s.getReg .x2 ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hcCopy : CodeAt im (base + W (4 * 12)) lzCopyCode := CodeAt.sub hc 12 6 (by decide)
  intro f
  induction f with
  | zero => intro M r w Mf s _ _ h; rw [lz1Run] at h; cases h
  | succ f ih =>
    intro M r w Mf s hw hr hrun hp h10 h11 h12 hb
    rw [lz1Run] at hrun
    split at hrun
    · cases hrun
    · rename_i L src r' hhead
      split at hrun
      · cases hrun
      · rename_i M' hcopy
        obtain ⟨u, k1, hk1, hrr, hr', hL1, hL2, st1, hupc, hu7, hu6, hu10, hu11, hu12, hu2, humem⟩ :=
          head1_run hc hBn hhead hw hp h10 h11 hb
        obtain ⟨hsrcL, hwL⟩ := lzCopy_bounds L M src w M' hL1 hcopy
        have hr'n : r' ≤ n := by rcases hr' with h | h <;> omega
        obtain ⟨v, st2, hvpc, hv11, hv10, hv12, hv2, hvb, hvout⟩ :=
          copy_run hcCopy hB hBn L M src w M' u hL1 hL2 hcopy hupc
            hu7 hu11 hu6 (hb.congr humem)
        rw [pc_add] at hvpc
        obtain ⟨x, st3, hxpc, hx10, hx11, hx12, hx2, hxmem⟩ :=
          end1_run (CodeAt.sub hc 18 1 (by decide)) v hvpc (a := B + (w + L)) (b := B + n)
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

/-- The whole one-byte-distance unpacking loop (as `unpack_run`). -/
theorem unpack1_run {im : Image} {base : Word} (hcode : CodeAt im base lz1LoopCode)
    {B n k c pad N f Mf : Nat} {target : List Byte}
    (hB : B % 8 = 0) (hn : n % 8 = 0) (hk : k % 8 = 0)
    (hBn : B + n ≤ MEMORY_BYTES) (hkn : k + pad ≤ n) (hN : N < 2 ^ (8 * c))
    (hrun : lz1Run n f (N <<< (8 * k)) (k + pad) 0 = some Mf)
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
    loop1_run hcode hB hBn f (N <<< (8 * k)) (k + pad) 0 Mf s (Nat.zero_le _) hkn hrun hpc
      (by rw [h10, Nat.add_assoc]) (by rw [h11, Nat.add_zero]) h12
      (BytesAt.init hB hk (by omega) hN hdata hzero)
  exact ⟨t, j, by omega, st, htpc, ht2, htb.dataAt hB hn (by omega) hlen hm, htout⟩

end OneByte

/-- The packed data segment of the key generator (Yukon X5: one-byte distances only, behind two zero
bytes; one-byte-distance keygen decoder: YBHM056, submission 4c9c375c). -/
def kgLzNat : Nat := 0xb82c47492559e74902580f77094621040002021a266620403cf126402659c001402d64000825480008257800402b0d970190224f203831014021d2a000982ae0050825050008259c0040421923dabf200096aea006402d2721402a02700140334e004022b8e0009634c00540250d0008254e00402c1a400140324b204022af20008e35400540258c0008251900592b403627004022ac00008bfe048422010040292700802c16b00100320f204021da0049218889018026790000257422f5291e00003330004023d0000084c940050c25a0005830752228e00100320b204022900000823b4005972400da010025f2243524642166600133280028500040236c00007f080460222400492122000025a820002710006521197001003260004022d92c00007aa28006002180001721dd00672600282000000551043a330920320000d80340250d231c5c01482b00224000003a0204012c2200700100210800102900200d00002501000023dad28802002398ec00020000

/-- The unpacked region of the key generator. -/
def kgLzOut : Nat := 0x47492559e74902580f770005000400020000000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec00

theorem kgLzNat_lt : kgLzNat < 2 ^ (8 * 373) := by decide +kernel

/-- The model unpacks the key generator's data segment in place, from offset 514. -/
theorem kgLz_run : lz1Run 896 896 (kgLzNat <<< (8 * 512)) 514 0 = some kgLzOut := by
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

/-- The setup words of the unpacking stage: `a0` = the packed stream (the initial `sp` + 2),
`a2` = the memory limit, `sp` = `a1` = the base `0xfffc80` of the region (`a2 - 896`; Yukon X5). -/
def setupCode : List (BitVec 32) :=
  [0x00210513#32, 0x01000637#32, 0xc8060113#32, 0x00010593#32]

/-- The unpacking stage: setup, the unpacking loop, and the jump to the old entry target
`0x2a34`. -/
def stage : List (BitVec 32) := setupCode ++ (Lz.lz1LoopCode ++ [0xef9ff06f#32])

theorem stage_length : stage.length = 24 := rfl

shrincs_block setupBlock := symRun {} setupCode 0x1000#64 4

/-- The stored (packed) data segment. -/
def data : List Byte := Lz.natBytes 373 Lz.kgLzNat

theorem data_length : data.length = 373 := Lz.natBytes_length _ _

/-- Steps of the stage: 4 setup words, the loop, the final jump (a bound; Yukon X5 needs 8437). -/
abbrev stageSteps : Nat := 8454

private theorem setup {im : Image} {pc : Word} (hc : CodeAt im pc setupCode)
    (s : MachineState) (hp : s.pc = pc) {d : Nat} (h2 : s.getReg .x2 = W d) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = pc + W (4 * 4) ∧ u.getReg .x2 = W 0xfffc80 ∧
      u.getReg .x10 = W (d + 2) ∧ u.getReg .x11 = W 0xfffc80 ∧ u.getReg .x12 = W 0x1000000 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc setupBlock (by decide) hc s hp
    (by simp [Result.obligs, setupBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, setupBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, setupBlock.res, RegFile.get, E.eval, BinOp.eval, h2]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, setupBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, setupBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

/-- The unpacking stage, for any image that holds it at `0x2ae0`: from the packed data at
`0xfffe80` (the initial `sp`) to the list `target` in `[0xfffc80, 2^24)`, ending at the old entry
target `0x2a34` with `sp` = `0xfffc80`.  `target` is any list matching the kernel-evaluated region
`Lz.kgLzOut`.  Yukon X5: the one-byte-distance loop, the stream two bytes in. -/
theorem run {im : Image} (hc : CodeAt im 0x2ae0#64 stage) {target : List Byte}
    (hlen : target.length = 896) (hm : Lz.bytesMatch target Lz.kgLzOut 0 = true)
    (s : MachineState) (hpc : s.pc = 0x2ae0#64) (hsp : s.getReg .x2 = W 0xfffe80)
    (hdata : DataAt data 0xfffe80 s)
    (hzero : ∀ a : Word, 0xfffc80 ≤ a.toNat → (a.toNat < 0xfffe80 ∨ 0xfffff5 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t k, k ≤ stageSteps ∧ Steps im s k k t ∧ t.pc = 0x2a34#64 ∧ t.getReg .x2 = W 0xfffc80 ∧
      DataAt target 0xfffc80 t ∧ MemEqOutside [(0xfffc80, 0x1000000)] s t := by
  have hcSetup : CodeAt im 0x2ae0#64 setupCode := CodeAt.sub hc 0 4 (by decide)
  have hcLoop : CodeAt im 0x2af0#64 Lz.lz1LoopCode := CodeAt.sub hc 4 19 (by decide)
  have hcJ : CodeAt im 0x2b3c#64 [0xef9ff06f#32] := CodeAt.sub hc 23 1 (by decide)
  obtain ⟨u, st1, hu_pc, hu2, hu10, hu11, hu12, hu_mem⟩ := setup hcSetup s hpc hsp
  obtain ⟨v, j, hj, st2, hv_pc, hv2, hv_data, hv_out⟩ :=
    Lz.unpack1_run hcLoop (B := 0xfffc80) (n := 896) (k := 512) (c := 373) (pad := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      Lz.kgLzNat_lt Lz.kgLz_run hlen hm u hu_pc hu10 hu11 hu12
      (fun i hi => (hu_mem _).trans (hdata i hi))
      (fun a hlo _ hor => (hu_mem a).trans (hzero a hlo hor))
  have hf : fetch im v = some (.base (.JAL .x0 0x1ffef8#21)) := by
    rw [CodeAt.fetch_at hcJ 0 0xef9ff06f#32 rfl v (hv_pc.trans (by decide))]; rfl
  refine ⟨v.setPC (v.pc + signExtend21 0x1ffef8#21), 4 + j + 1, by unfold stageSteps; omega,
    (st1.trans st2).trans (Steps.of_j hf), ?_, ?_, ?_, ?_⟩
  · change v.pc + signExtend21 0x1ffef8#21 = _
    rw [hv_pc]; decide
  · exact MachineState.getReg_setPC.trans (hv2.trans hu2)
  · intro i hi
    exact MachineState.getMem_setPC.trans (hv_data i hi)
  · intro a ha
    exact MachineState.getMem_setPC.trans ((hv_out a ha).trans (hu_mem a))

end ShrincsGolfCandidate.S2769.Machine.LzKg
