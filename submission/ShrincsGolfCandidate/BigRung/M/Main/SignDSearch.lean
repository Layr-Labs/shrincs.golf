/-
M.Main.SignDSearch (SIGN-M). The message-digest search loop `S_dig` of the sign image's `_start`
(CONTRACTS.md 5, `_start`), against `Spec.search (digestInput R msg) frozen.parseDigest 0 (2^25)`.
Code (offsets from `_start`):

    +136 head: t1 := digest cutoff (sp+400)     +140 beq s0, t1, FAIL
    +144 MB[0] := s0 << 8 | 14; a0, a1 := MB, 64; jal t6, HN      +168 jal ra, ADMIT
    +172 beq a0, zero, ok (+184)        +176 s0 += 1; j head
    +496 FAIL: a0 := 1     +500 t0 := 1     +504 ecall (HALT)

Head of try `n` (`Head`): pc at the head, `s0 = n`, `sp` at the data table, MB holding R, the message and
zero padding (`Pre`), the table loaded. One try asks exactly `inp n = mdigQuery n R msg`; ADMIT accepts
iff `Admissible` of its answer. Result (`run`): every try rejected and the HALT `ecall` reached with
`a0 = 1` after the `DIGEST_CUTOFF` inputs; or the first accepted try `n` and the state at `ok` with
`s0 = n`, the digest in NB, IDX / CT / RHO holding its fields. `run_spec`: next to `Spec.search`.
-/
import ShrincsGolfCandidate.BigRung.M.Main.SignLSearch
import ShrincsGolfCandidate.BigRung.M.Dig.ADMIT

namespace ShrincsGolfCandidate.BigRung.M.Main.DSearch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region NB lo64 hi64)
open ShrincsGolfCandidate.BigRung.M.Main.LSearch (beq_steps ofNat_ne pc_add)
open ShrincsGolfCandidate.BigRung.M.Lib (word256)

set_option maxRecDepth 4096

/-- The path equations of the message-digest search loop (generated: `M.Main.Blocks.SignDSearchBlocks`). -/
structure Blocks (image : Image) where
  entry : Word
  hn : M.Lib.HN.Blocks image
  adm : M.Dig.ADMIT.Blocks image
  head : ∀ s : MachineState, s.pc = entry + 136 → accessValid (s.getReg .x2 + 400) 8 = true →
    ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 140 ∧ t.getReg .x6 = s.getMem (s.getReg .x2 + 400) ∧
      (∀ r, r ≠ .x6 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  headBr : ∀ s : MachineState, s.pc = entry + 140 → fetch image s = some (.base (.BEQ .x8 .x6 356))
  call : ∀ s : MachineState, s.pc = entry + 144 → ∃ t, Steps image s 6 6 t ∧ t.pc = hn.entry ∧
    t.getReg .x31 = entry + 168 ∧ t.getReg .x10 = 0x100 ∧ t.getReg .x11 = 0x40 ∧
    (∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 0x100 then (s.getReg .x8 <<< 8 ||| 14) else s.getMem a
  acall : ∀ s : MachineState, s.pc = entry + 168 → ∃ t, Steps image s 1 1 t ∧ t.pc = adm.entry ∧
    t.getReg .x1 = entry + 172 ∧ (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  okBr : ∀ s : MachineState, s.pc = entry + 172 → fetch image s = some (.base (.BEQ .x10 .x0 12))
  next : ∀ s : MachineState, s.pc = entry + 176 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 136 ∧
    t.getReg .x8 = s.getReg .x8 + 1 ∧ (∀ r, r ≠ .x8 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  fail : ∀ s : MachineState, s.pc = entry + 496 → ∃ t, Steps image s 2 2 t ∧
    fetch image t = some (.base .ECALL) ∧ t.pc = entry + 504 ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 1 ∧
    (∀ r, r ≠ .x5 → r ≠ .x10 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  even168 : (entry + 168).toNat % 2 = 0
  even172 : (entry + 172).toNat % 2 = 0

/-- The input of try `n`. -/
def inp (R : BitVec 128) (msg : Message) (n : ℕ) : Query := mdigQuery (BitVec.ofNat 56 n) R msg

/-- Memory the loop writes: MB[0..7], the answer NB[8..39], IDX / CT / RHO. -/
def Written (a : Word) : Prop := a = 0x100 ∨ (NB.sub 8 32).contains a ∨ M.Dig.ADMIT.OUT.contains a

/-- Registers the loop may change. -/
def clob : List Reg := [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x18, .x19, .x28, .x29, .x31]

theorem nclob {r : Reg} (hr : r ∉ clob) : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x8 ∧ r ≠ .x10 ∧
    r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x31 := by
  simp only [clob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hr

theorem nw (a : ℕ) (h : a < 2 ^ 64) (h1 : a ≠ 0x100) (h2 : a < 200 ∨ 232 ≤ a) (h3 : a < 1280 ∨ 1352 ≤ a) :
    ¬ Written (BitVec.ofNat 64 a) := by
  simp only [Written, Region.contains, Region.sub, NB, M.Dig.ADMIT.OUT, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h]
  intro hw
  rcases hw with hw | hw | hw
  · apply h1
    have := congrArg BitVec.toNat hw
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  · omega
  · omega

theorem not_written_data (j : ℕ) (hj : j < 116) :
    ¬ Written (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) :=
  nw _ (by simp only [show Rv.DATA.base = 16776288 from rfl]; omega)
    (by simp only [show Rv.DATA.base = 16776288 from rfl]; omega)
    (by simp only [show Rv.DATA.base = 16776288 from rfl]; omega)
    (by simp only [show Rv.DATA.base = 16776288 from rfl]; omega)

theorem loaded_of {s u : MachineState} (h : Image.Loaded s) (hm : ∀ a, ¬ Written a → u.getMem a = s.getMem a) :
    Image.Loaded u := fun j hj => by rw [hm _ (not_written_data j hj)]; exact h j hj

/-- The digest cutoff field of the data table. -/
theorem cutoff_field (s : MachineState) (h : Image.Loaded s) :
    s.getMem (BitVec.ofNat 64 Rv.DATA.base + 400) = BitVec.ofNat 64 DIGEST_CUTOFF := by
  rw [show BitVec.ofNat 64 Rv.DATA.base + 400 = BitVec.ofNat 64 (Rv.DATA.base + 8 * 50) from rfl,
    h 50 (by norm_num)]
  exact Image.data_cutoff

theorem acc400 : accessValid (BitVec.ofNat 64 Rv.DATA.base + 400) 8 = true := by
  simp only [accessValid, rangeValid, MEMORY_BYTES, Rv.DATA]; decide

/-- The counter word: `ctr << 8 | 14` is the MDIG word for a counter below `2^56`. -/
theorem ctr_word (n : ℕ) (hn : n < 2 ^ 56) :
    (BitVec.ofNat 64 n <<< 8 ||| 14) = (BitVec.ofNat 56 n ++ 14#8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_append, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h14 : (14 : Word).toNat = 14 := rfl
  rw [h14, show (14#8).toNat = 14 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num)]

variable {image : Image} (B : Blocks image) (H : Hash) (R : BitVec 128) (msg : Message)

/-- The state the loop is entered with. -/
structure Pre (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base
  loaded : Image.Loaded s
  mb1 : s.getMem 0x108 = lo64 R
  mb2 : s.getMem 0x110 = hi64 R
  mb3 : s.getMem 0x118 = word256 msg 0
  mb4 : s.getMem 0x120 = word256 msg 1
  mb5 : s.getMem 0x128 = word256 msg 2
  mb6 : s.getMem 0x130 = word256 msg 3
  mb7 : s.getMem 0x138 = 0

/-- The loop head before try `n`. -/
structure Head (s : MachineState) (n : ℕ) (u : MachineState) : Prop where
  pc : u.pc = B.entry + 136
  ctr : u.getReg .x8 = BitVec.ofNat 64 n
  le : n ≤ DIGEST_CUTOFF
  regs : ∀ r, r ∉ clob → u.getReg r = s.getReg r
  mem : ∀ a, ¬ Written a → u.getMem a = s.getMem a

/-- The accepting exit after try `n`: at `ok`, `s0 = n`, the digest and its fields stored. -/
structure Ok (s : MachineState) (n : ℕ) (v : MachineState) : Prop where
  pc : v.pc = B.entry + 184
  ctr : v.getReg .x8 = BitVec.ofNat 64 n
  regs : ∀ r, r ∉ clob → v.getReg r = s.getReg r
  mem : ∀ a, ¬ Written a → v.getMem a = s.getMem a
  digest : M.Dig.ADMIT.digest v = H (inp R msg n)
  idx : v.getMem 0x500 = BitVec.ofNat 64 (digestIndex (H (inp R msg n))).toNat
  ct : ∀ j : Fin FOREST_TREES,
    v.getMem (BitVec.ofNat 64 (1288 + 8 * j.val)) = BitVec.ofNat 64 (digestChild (H (inp R msg n)) j)
  rho : ∀ j : Fin FOREST_TREES,
    v.getMem (BitVec.ofNat 64 (1320 + 8 * j.val)) = BitVec.ofNat 64 (digestRank (H (inp R msg n)) j)

/-- Steps of try `n` (14 to `ok` when accepted, 16 back to the head when rejected, plus ADMIT). -/
def K (n : ℕ) : ℕ :=
  (if Admissible (H (inp R msg n)) then 14 else 16) + M.Dig.ADMIT.steps (H (inp R msg n))

/-- Cycles of try `n` (HN: 133; ADMIT: as many cycles as steps). -/
def C (n : ℕ) : ℕ :=
  (if Admissible (H (inp R msg n)) then 143 else 145) + M.Dig.ADMIT.steps (H (inp R msg n))

theorem reached_four (d : BitVec 256) (h : Admissible d) : M.Dig.ADMIT.reached d = 4 := by
  obtain ⟨hg, hf⟩ := (M.Dig.ADMIT.admissible_iff d).1 h
  simp only [M.Dig.ADMIT.reached, M.Dig.ADMIT.GateOk, if_pos hg, hf]
  rfl

variable (s : MachineState)

/-- A try up to ADMIT's return. -/
theorem tryCommon (hs : Pre R msg s) (n : ℕ) (hn : n < DIGEST_CUTOFF) (u : MachineState)
    (hu : Head B s n u) :
    ∃ w, Reaches H image u w (13 + M.Dig.ADMIT.steps (H (inp R msg n)))
        (142 + M.Dig.ADMIT.steps (H (inp R msg n))) [inp R msg n] ∧ w.pc = B.entry + 172 ∧
      w.getReg .x10 = (if Admissible (H (inp R msg n)) then 0 else 1) ∧
      w.getReg .x8 = BitVec.ofNat 64 n ∧ (∀ r, r ∉ clob → w.getReg r = s.getReg r) ∧
      (∀ a, ¬ Written a → w.getMem a = s.getMem a) ∧
      (Admissible (H (inp R msg n)) → Ok B H R msg s n (w.setPC (B.entry + 184))) := by
  have hN : DIGEST_CUTOFF = 2 ^ 25 := rfl
  have h2 : u.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base := by rw [hu.regs _ (by decide)]; exact hs.sp
  have hlu : Image.Loaded u := loaded_of hs.loaded hu.mem
  obtain ⟨u₁, st₁, pc₁, x6₁, rg₁, mm₁⟩ := B.head u hu.pc (by rw [h2]; exact acc400)
  have hcut : u₁.getReg .x6 = BitVec.ofNat 64 DIGEST_CUTOFF := by
    rw [x6₁, h2]; exact cutoff_field u hlu
  have st₂ := beq_steps (B.headBr u₁ pc₁)
  have hne : u₁.getReg .x8 ≠ u₁.getReg .x6 := by
    rw [rg₁ _ (by decide), hu.ctr, hcut]
    exact ofNat_ne (by omega) (by rw [hN]; omega) (by omega)
  rw [if_neg hne, pc₁, pc_add _ _ _ 144 rfl] at st₂
  set u₂ := u₁.setPC (B.entry + 144)
  obtain ⟨u₃, st₃, pc₃, l₃, a0₃, a1₃, rg₃, mm₃⟩ := B.call u₂ rfl
  have r₃ := ((Reaches.of_steps (H := H) st₁).trans (Reaches.of_steps st₂)).trans (Reaches.of_steps st₃)
  have hmem₃ : ∀ a, a ≠ 0x100 → u₃.getMem a = u.getMem a := fun a ha => by
    rw [mm₃, if_neg ha]; exact mm₁ a
  have h8₂ : u₂.getReg .x8 = BitVec.ofNat 64 n := by
    simp only [u₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; rw [rg₁ _ (by decide), hu.ctr]
  have hpre : M.Lib.HN.Pre u₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a0₃, a1₃, l₃]
    · decide
    · decide
    · decide
    · simp only [MEMORY_BYTES]; decide
    · exact B.even168
  obtain ⟨u₄, r₄, pc₄, post₄⟩ := (M.Lib.HN.contract B.hn H).call r₃ pc₃ hpre
  have hb : M.Lib.HN.blocks u₃ = 0 := by simp only [M.Lib.HN.blocks, a1₃]; rfl
  have hq : M.Lib.HN.query u₃ = inp R msg n := by
    simp only [M.Lib.HN.query, hb, a0₃]
    show queryOfWords 0 [u₃.getMem 0x100, u₃.getMem 0x108, u₃.getMem 0x110, u₃.getMem 0x118,
      u₃.getMem 0x120, u₃.getMem 0x128, u₃.getMem 0x130, u₃.getMem 0x138] = _
    have e : ∀ a : Word, a ≠ 0x100 → ¬ Written a → u₃.getMem a = s.getMem a := fun a h1 h2 => by
      rw [hmem₃ a h1, hu.mem a h2]
    rw [show u₃.getMem 0x100 = BitVec.ofNat 56 n ++ 14#8 by
        rw [mm₃, if_pos rfl, h8₂, ctr_word n (by rw [hN] at hn; omega)],
      e 0x108 (by decide) (nw 264 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x110 (by decide) (nw 272 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x118 (by decide) (nw 280 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x120 (by decide) (nw 288 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x128 (by decide) (nw 296 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x130 (by decide) (nw 304 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x138 (by decide) (nw 312 (by norm_num) (by norm_num) (by norm_num) (by norm_num))]
    rw [hs.mb1, hs.mb2, hs.mb3, hs.mb4, hs.mb5, hs.mb6, hs.mb7]
    exact M.Lib.mdig_words (BitVec.ofNat 56 n) R msg
  rw [hq] at post₄ r₄
  set a := H (inp R msg n) with ha
  rw [l₃] at pc₄
  obtain ⟨u₅, st₅, pc₅, l₅, rg₅, mm₅⟩ := B.acall u₄ pc₄
  have r₅ := r₄.trans (Reaches.of_steps (H := H) st₅)
  have hreg₄ : ∀ r, r ∉ clob → u₄.getReg r = s.getReg r := fun r hr => by
    obtain ⟨h1, h5, h6, h7, h8, h10, h11, h12, h18, h19, h28, h29, h31⟩ := nclob hr
    rw [post₄.regs r (by simp [h5, h12]), rg₃ r h6 h10 h11 h31]
    simp only [u₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
    rw [rg₁ r h6, hu.regs r hr]
  have hmem₄ : ∀ a', ¬ Written a' → u₄.getMem a' = s.getMem a' := fun a' hw => by
    simp only [Written, not_or] at hw
    rw [post₄.frame a' hw.2.1, hmem₃ a' hw.1, hu.mem a' (by simp only [Written, not_or]; exact hw)]
  have hdig : M.Dig.ADMIT.digest u₅ = a := by
    apply M.Dig.ADMIT.digest_of_words <;> rw [mm₅]
    exacts [post₄.w0, post₄.w1, post₄.w2, post₄.w3]
  have hpa : M.Dig.ADMIT.Pre u₅ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [rg₅ _ (by decide)]; exact (hreg₄ _ (by decide)).trans hs.sp
    · exact loaded_of hs.loaded fun a' hw => by rw [mm₅]; exact hmem₄ a' hw
    · rw [l₅]; exact B.even172
  obtain ⟨u₆, r₆, pc₆, post₆⟩ := (M.Dig.ADMIT.contract B.adm H).call r₅ pc₅ hpa
  simp only [hdig] at r₆
  have hreg₆ : ∀ r, r ∉ clob → u₆.getReg r = s.getReg r := fun r hr => by
    obtain ⟨h1, h5, h6, h7, h8, h10, h11, h12, h18, h19, h28, h29, h31⟩ := nclob hr
    rw [post₆.regs r (by simp [M.Dig.ADMIT.clobbers, h6, h7, h10, h11, h12, h18, h19, h28, h29, h31]),
      rg₅ r h1]
    exact hreg₄ r hr
  have hmem₆ : ∀ a', ¬ Written a' → u₆.getMem a' = s.getMem a' := fun a' hw => by
    have hw' := hw
    simp only [Written, not_or] at hw'
    rw [post₆.frame a' hw'.2.2, mm₅]; exact hmem₄ a' hw
  have h8₆ : u₆.getReg .x8 = BitVec.ofNat 64 n := by
    rw [post₆.regs _ (by decide), rg₅ _ (by decide), post₄.regs _ (by decide),
      rg₃ _ (by decide) (by decide) (by decide) (by decide)]
    exact h8₂
  have hc : M.Lib.HN.blocks u₃ = 0 := hb
  refine ⟨u₆, r₆.of_eq (by omega) (by rw [hc]) rfl, by rw [pc₆, l₅], by rw [post₆.a0, hdig], h8₆, hreg₆, hmem₆,
    fun hA => ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact h8₆
  · intro r hr; simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact hreg₆ r hr
  · exact hmem₆
  · show M.Dig.ADMIT.digest u₆ = a
    rw [← hdig]; exact M.Dig.ADMIT.digest_congr post₆.frame
  · show u₆.getMem 0x500 = _; rw [post₆.idx, hdig]
  · intro j; show u₆.getMem _ = _
    have := post₆.ct j (by rw [hdig, reached_four _ hA]; exact j.isLt); rwa [hdig] at this
  · intro j; show u₆.getMem _ = _
    have := post₆.rho j (by rw [hdig, reached_four _ hA]; exact j.isLt); rwa [hdig] at this

theorem tryAcc (hs : Pre R msg s) (n : ℕ) (hn : n < DIGEST_CUTOFF) (u : MachineState) (hu : Head B s n u)
    (hA : Admissible (H (inp R msg n))) :
    ∃ v, Reaches H image u v (K H R msg n) (C H R msg n) [inp R msg n] ∧ Ok B H R msg s n v := by
  obtain ⟨w, rw, pcw, a0, _, _, _, ok⟩ := tryCommon B H R msg s hs n hn u hu
  have st := beq_steps (B.okBr w pcw)
  rw [if_pos (by rw [a0, if_pos hA]; rfl), pcw, pc_add _ _ _ 184 rfl] at st
  exact ⟨_, (rw.trans (Reaches.of_steps st)).of_eq (by unfold K; rw [if_pos hA]; omega)
    (by unfold C; rw [if_pos hA]; omega) rfl, ok hA⟩

theorem tryRej (hs : Pre R msg s) (n : ℕ) (hn : n < DIGEST_CUTOFF) (u : MachineState) (hu : Head B s n u)
    (hA : ¬ Admissible (H (inp R msg n))) :
    ∃ v, Reaches H image u v (K H R msg n) (C H R msg n) [inp R msg n] ∧ Head B s (n + 1) v := by
  obtain ⟨w, rw, pcw, a0, x8, rg, mm, _⟩ := tryCommon B H R msg s hs n hn u hu
  have st := beq_steps (B.okBr w pcw)
  rw [if_neg (by rw [a0, if_neg hA]; intro h; have h0 : w.getReg .x0 = 0 := rfl; rw [h0] at h; exact absurd h (by decide)), pcw, pc_add _ _ _ 176 rfl] at st
  obtain ⟨v, st', pcv, x8v, rgv, mmv⟩ := B.next (w.setPC (B.entry + 176)) rfl
  refine ⟨v, ((rw.trans (Reaches.of_steps st)).trans (Reaches.of_steps st')).of_eq ?_ ?_ rfl,
    pcv, ?_, by omega, ?_, ?_⟩
  · unfold K; rw [if_neg hA]; omega
  · unfold C; rw [if_neg hA]; omega
  · rw [x8v]; simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; rw [x8]
    exact BitVec.ofNat_add_ofNat ..
  · intro r hr
    rw [rgv r (fun h => hr (by simp [clob, h]))]
    simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact rg r hr
  · intro a hw; rw [mmv]; exact mm a hw

theorem failExit (hs : Pre R msg s) (u : MachineState) (hu : Head B s DIGEST_CUTOFF u) :
    ∃ v, Reaches H image u v 4 4 [] ∧ LSearch.Fail (image := image) v := by
  have h2 : u.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base := by rw [hu.regs _ (by decide)]; exact hs.sp
  obtain ⟨u₁, st₁, pc₁, x6₁, rg₁, mm₁⟩ := B.head u hu.pc (by rw [h2]; exact acc400)
  have hcut : u₁.getReg .x6 = BitVec.ofNat 64 DIGEST_CUTOFF := by
    rw [x6₁, h2]; exact cutoff_field u (loaded_of hs.loaded hu.mem)
  have st₂ := beq_steps (B.headBr u₁ pc₁)
  rw [if_pos (by rw [rg₁ _ (by decide), hu.ctr, hcut]), pc₁, pc_add _ _ _ 496 rfl] at st₂
  obtain ⟨v, st₃, f, _, t0, a0, _, _⟩ := B.fail (u₁.setPC (B.entry + 496)) rfl
  exact ⟨v, (((Reaches.of_steps st₁).trans (Reaches.of_steps st₂)).trans (Reaches.of_steps st₃)).of_eq
    rfl rfl rfl, f, t0, a0⟩

/-- **The message-digest search loop.** -/
theorem run (hs : Pre R msg s) (u : MachineState) (hu : Head B s 0 u) :
    ((∀ j < DIGEST_CUTOFF, ¬ Admissible (H (inp R msg j))) ∧
      ∃ v, Reaches H image u v (∑ j ∈ Finset.range DIGEST_CUTOFF, K H R msg j + 4)
        (∑ j ∈ Finset.range DIGEST_CUTOFF, C H R msg j + 4) ((List.range DIGEST_CUTOFF).map (inp R msg)) ∧
        LSearch.Fail (image := image) v) ∨
    (∃ n < DIGEST_CUTOFF, Admissible (H (inp R msg n)) ∧ (∀ j < n, ¬ Admissible (H (inp R msg j))) ∧
      ∃ v, Reaches H image u v (∑ j ∈ Finset.range (n + 1), K H R msg j)
        (∑ j ∈ Finset.range (n + 1), C H R msg j) ((List.range (n + 1)).map (inp R msg)) ∧
        Ok B H R msg s n v) :=
  Search.run DIGEST_CUTOFF (inp R msg) (fun n => Admissible (H (inp R msg n)))
    (K H R msg) (C H R msg) (Head B s) (Ok B H R msg s) LSearch.Fail 4 4
    (fun n hn u hu hA => tryAcc B H R msg s hs n hn u hu hA)
    (fun n hn u hu hA => tryRej B H R msg s hs n hn u hu hA)
    (fun u hu => failExit B H R msg s hs u hu) hu

/-- **Machine and functional search side by side**: the same result and the same inputs. -/
theorem run_spec (hs : Pre R msg s) (u : MachineState) (hu : Head B s 0 u) :
    let sp := search (digestInput R msg) frozen.parseDigest 0 (2 ^ frozen.dctrBits)
    (eval H sp = none ∧ ∃ v k c, Reaches H image u v k c (qtrace H sp) ∧ LSearch.Fail (image := image) v) ∨
    (∃ n f, eval H sp = some (n, f) ∧ frozen.parseDigest (H (digestInput R msg n)) = some f ∧
      Admissible (H (digestInput R msg n)) ∧
      ∃ v k c, Reaches H image u v k c (qtrace H sp) ∧ Ok B H R msg s n v) := by
  intro sp
  have hN : 2 ^ frozen.dctrBits = DIGEST_CUTOFF := rfl
  rcases run B H R msg s hs u hu with ⟨hrej, v, rv, hv⟩ | ⟨n, hn, hA, hrej, v, rv, hv⟩
  · obtain ⟨e1, e2⟩ := Search.spec_none H (digestInput R msg) frozen.parseDigest
      (2 ^ frozen.dctrBits) fun j hj => by rw [parseDigest_bridge, if_neg (show ¬ Admissible (H (digestInput R msg j)) from hrej j (by omega))]
    refine Or.inl ⟨e1, v, _, _, rv.of_eq rfl rfl ?_, hv⟩
    show _ = qtrace H (search _ _ 0 _); rw [e2, hN]; rfl
  · obtain ⟨e1, e2⟩ := Search.spec_some H (digestInput R msg) frozen.parseDigest
      (2 ^ frozen.dctrBits) n (by omega) _ (by rw [parseDigest_bridge, if_pos (show Admissible (H (digestInput R msg n)) from hA)])
      fun j hj => by rw [parseDigest_bridge, if_neg (show ¬ Admissible (H (digestInput R msg j)) from hrej j hj)]
    exact Or.inr ⟨n, _, e1, by rw [parseDigest_bridge, if_pos (show Admissible (H (digestInput R msg n)) from hA)], hA, v, _, _,
      rv.of_eq rfl rfl (by show _ = qtrace H (search _ _ 0 _); rw [e2]; rfl), hv⟩

end ShrincsGolfCandidate.BigRung.M.Main.DSearch

#print axioms ShrincsGolfCandidate.BigRung.M.Main.DSearch.run
#print axioms ShrincsGolfCandidate.BigRung.M.Main.DSearch.run_spec
