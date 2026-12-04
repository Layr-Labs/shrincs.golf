/-
M.Main.SignLSearch (SIGN-M). The layer-digest search loop `S_lsearch` of the sign image's `_start`
(CONTRACTS.md 5, `_start`), against `Spec.search (layerInput i q M) (decodeDigits L_i) 0 (2^b_i)`.
Code (offsets from `_start`):

    +356 head: t1 := cutoff (s5+88)     +360 beq s2, t1, FAIL
    +364 DB[8] := s2; a0, a1 := DB, 64; jal t6, HN       +380 a0 := s5; jal t6, DECODE
    +388 beq a0, zero, ok (+400)        +392 s2 += 1; j head
    +496 FAIL: a0 := 1     +500 t0 := 1     +504 ecall (HALT)

Head of try `n` (`Head`): pc at the head, `s2 = n`, `s5` = layer entry `i` of the data table, DB holding
`AH(5, i, 0, q)`, M and zero padding (`Pre`, on the state the loop is entered with), the table loaded.
One try asks exactly `inp n = odigQuery i q n M`; DECODE accepts iff `LayerAccept (layer i)` of its
answer. Result (`run`): every try rejected and the HALT `ecall` reached with `a0 = 1` after the
`LAYER_CUTOFF` inputs; or the first accepted try `n` and the state at `ok` with `s2 = n`, XD holding the
digits of the answer (`layerDigit`). Costs summed over the tries (`K`, `C`, data-dependent through
DECODE's exit). `run_spec` puts it next to `Spec.search` (same result, same inputs in the same order).
-/
import ShrincsGolfCandidate.BigRung.M.Main.SignSearch
import ShrincsGolfCandidate.BigRung.M.Lib.HN
import ShrincsGolfCandidate.BigRung.M.Lib.Frames
import ShrincsGolfCandidate.BigRung.M.Dig.DECODE
import ShrincsGolfCandidate.BigRung.Spec.Bridge

namespace ShrincsGolfCandidate.BigRung.M.Main.LSearch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region NB XD lo64 hi64)

set_option maxRecDepth 4096

/-- The path equations of the layer-digest search loop (generated: `M.Main.Blocks.SignLSearchBlocks`). -/
structure Blocks (image : Image) where
  entry : Word
  hn : M.Lib.HN.Blocks image
  dec : M.Dig.DECODE.Blocks image
  head : ∀ s : MachineState, s.pc = entry + 356 → accessValid (s.getReg .x21 + 88) 8 = true →
    ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 360 ∧ t.getReg .x6 = s.getMem (s.getReg .x21 + 88) ∧
      (∀ r, r ≠ .x6 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  headBr : ∀ s : MachineState, s.pc = entry + 360 → fetch image s = some (.base (.BEQ .x18 .x6 136))
  call : ∀ s : MachineState, s.pc = entry + 364 → ∃ t, Steps image s 4 4 t ∧ t.pc = hn.entry ∧
    t.getReg .x31 = entry + 380 ∧ t.getReg .x10 = 0x140 ∧ t.getReg .x11 = 0x40 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 0x148 then s.getReg .x18 else s.getMem a
  dcall : ∀ s : MachineState, s.pc = entry + 380 → ∃ t, Steps image s 2 2 t ∧ t.pc = dec.entry ∧
    t.getReg .x31 = entry + 388 ∧ t.getReg .x10 = s.getReg .x21 ∧
    (∀ r, r ≠ .x10 → r ≠ .x31 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  okBr : ∀ s : MachineState, s.pc = entry + 388 → fetch image s = some (.base (.BEQ .x10 .x0 12))
  next : ∀ s : MachineState, s.pc = entry + 392 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 356 ∧
    t.getReg .x18 = s.getReg .x18 + 1 ∧ (∀ r, r ≠ .x18 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  fail : ∀ s : MachineState, s.pc = entry + 496 → ∃ t, Steps image s 2 2 t ∧
    fetch image t = some (.base .ECALL) ∧ t.pc = entry + 504 ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 1 ∧
    (∀ r, r ≠ .x5 → r ≠ .x10 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  even380 : (entry + 380).toNat % 2 = 0
  even388 : (entry + 388).toNat % 2 = 0

/-! ### Helpers -/

theorem beq_steps {image : Image} {s : MachineState} {a b : Reg} {imm : BitVec 13}
    (hf : fetch image s = some (.base (.BEQ a b imm))) :
    Steps image s 1 1 (s.setPC (if s.getReg a = s.getReg b then s.pc + signExtend13 imm
      else s.pc + 4)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch hf
    (show classify (.base (.BEQ a b imm)) = some (.branch .eq a b (signExtend13 imm)) from rfl) rfl
  convert h using 2
  by_cases hu : s.getReg a = s.getReg b <;> simp [hu, CmpOp.eval]

theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e; apply h
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The address of layer entry `i` of the data table. -/
def entryAddr (i : Fin LAYERS) : Word := BitVec.ofNat 64 (Rv.DATA.base + Image.entryOffset i)

/-- The input of try `n`. -/
def inp (i : Fin LAYERS) (q : BitVec 40) (Ml : BitVec 128) (n : ℕ) : Query :=
  odigQuery i q (BitVec.ofNat 64 n) Ml

/-- Memory the loop writes: DB[8..15], the answer NB[8..39], the digits XD. -/
def Written (a : Word) : Prop := a = 0x148 ∨ (NB.sub 8 32).contains a ∨ XD.contains a

/-- Registers the loop may change. -/
def clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x28, .x29, .x31]

theorem not_written_data (j : ℕ) (hj : j < 116) :
    ¬ Written (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) := by
  have hD : Rv.DATA.base = 16776288 := rfl
  simp only [Written, Region.contains, Region.sub, NB, XD, BitVec.toNat_ofNat, hD]
  intro h
  rcases h with h | h | h
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega

theorem loaded_of {s u : MachineState} (h : Image.Loaded s) (hm : ∀ a, ¬ Written a → u.getMem a = s.getMem a) :
    Image.Loaded u := fun j hj => by rw [hm _ (not_written_data j hj)]; exact h j hj

/-- The cutoff field of layer entry `i`. -/
theorem cutoff_field (i : Fin LAYERS) (s : MachineState) (h : Image.Loaded s) :
    s.getMem (entryAddr i + 88) = BitVec.ofNat 64 LAYER_CUTOFF := by
  have hi : (i : ℕ) < 4 := i.isLt
  have e : entryAddr i + 88 = BitVec.ofNat 64 (Rv.DATA.base + 8 * (12 * i + 11)) := by
    apply BitVec.eq_of_toNat_eq
    have h88 : (88 : Word).toNat = 88 := rfl
    simp only [entryAddr, BitVec.toNat_add, BitVec.toNat_ofNat, show Rv.DATA.base = 16776288 from rfl,
      Image.entryOffset, h88]
    omega
  rw [e, h _ (by omega)]
  have := Image.data_entries i ⟨11, by omega⟩
  simpa [Image.LayerEntry.fields, Image.layerEntry] using this

/-! ### Head, pre, exits -/

variable {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (q : BitVec 40) (Ml : BitVec 128)

/-- The state the loop is entered with. -/
structure Pre (s : MachineState) : Prop where
  s5 : s.getReg .x21 = entryAddr i
  loaded : Image.Loaded s
  db0 : s.getMem 0x140 = AH 5#8 i 0#8 q
  db2 : s.getMem 0x150 = lo64 Ml
  db3 : s.getMem 0x158 = hi64 Ml
  db4 : s.getMem 0x160 = 0
  db5 : s.getMem 0x168 = 0
  db6 : s.getMem 0x170 = 0
  db7 : s.getMem 0x178 = 0

/-- The loop head before try `n`. -/
structure Head (s : MachineState) (n : ℕ) (u : MachineState) : Prop where
  pc : u.pc = B.entry + 356
  ctr : u.getReg .x18 = BitVec.ofNat 64 n
  le : n ≤ LAYER_CUTOFF
  regs : ∀ r, r ∉ clob → u.getReg r = s.getReg r
  mem : ∀ a, ¬ Written a → u.getMem a = s.getMem a

/-- The accepting exit after try `n`: at `ok`, `s2 = n`, the digits in XD. -/
structure Ok (s : MachineState) (n : ℕ) (v : MachineState) : Prop where
  pc : v.pc = B.entry + 400
  ctr : v.getReg .x18 = BitVec.ofNat 64 n
  regs : ∀ r, r ∉ clob → v.getReg r = s.getReg r
  mem : ∀ a, ¬ Written a → v.getMem a = s.getMem a
  digits : ∀ c < (layer i).chains,
    v.getByte (M.Dig.DECODE.xdAddr c) = BitVec.ofNat 8 (layerDigit (layer i) (H (inp i q Ml n)) c)

/-- The failure exit: the HALT `ecall` with `t0 = 1`, `a0 = 1`. -/
structure Fail (v : MachineState) : Prop where
  fetch : fetch image v = some (.base .ECALL)
  t0 : v.getReg .x5 = 1
  a0 : v.getReg .x10 = 1

/-- Steps of DECODE on answer `a` (`DECODE.steps` on the words of `a`). -/
def dSteps (a : BitVec 256) : ℕ :=
  let L := layer i
  if ¬ lowWord a < L.radix ^ L.split then 10 + 7 * L.split
  else if ¬ highWord a < L.radix ^ (L.chains - L.split) then 13 + 7 * L.chains
  else if ∑ c ∈ Finset.range L.chains, wordDigit L (lowWord a) (highWord a) c ≠ L.digitSum then
    15 + 7 * L.chains
  else 16 + 7 * L.chains

/-- Cycles of DECODE on answer `a`. -/
def dCycles (a : BitVec 256) : ℕ :=
  let L := layer i
  if ¬ lowWord a < L.radix ^ L.split then 10 + 13 * L.split
  else if ¬ highWord a < L.radix ^ (L.chains - L.split) then 13 + 13 * L.chains
  else if ∑ c ∈ Finset.range L.chains, wordDigit L (lowWord a) (highWord a) c ≠ L.digitSum then
    15 + 13 * L.chains
  else 16 + 13 * L.chains

/-- Steps of try `n` (13 to `ok` when accepted, 15 back to the head when rejected, plus DECODE). -/
def K (n : ℕ) : ℕ :=
  (if LayerAccept (layer i) (H (inp i q Ml n)) then 13 else 15) + dSteps i (H (inp i q Ml n))

/-- Cycles of try `n` (HN: 133). -/
def C (n : ℕ) : ℕ :=
  (if LayerAccept (layer i) (H (inp i q Ml n)) then 142 else 144) + dCycles i (H (inp i q Ml n))

/-! ### One try -/

theorem pc_add (e a b c : Word) (h : a + b = c) : e + a + b = e + c := by
  rw [BitVec.add_assoc, h]

theorem entryAddr_toNat (i : Fin LAYERS) : (entryAddr i).toNat = 16776288 + 96 * i.val := by
  have := i.isLt
  simp only [entryAddr, BitVec.toNat_ofNat, show Rv.DATA.base = 16776288 from rfl, Image.entryOffset]
  have : LAYERS = 4 := rfl
  omega

theorem acc88 (i : Fin LAYERS) : accessValid (entryAddr i + 88) 8 = true := by
  have := i.isLt
  have h4 : LAYERS = 4 := rfl
  have h88 : (88 : Word).toNat = 88 := rfl
  simp only [accessValid, rangeValid, MEMORY_BYTES, BitVec.toNat_add, entryAddr_toNat, h88,
    Bool.and_eq_true, decide_eq_true_eq, Nat.mod_eq_of_lt (show 16776288 + 96 * i.val + 88 < 2 ^ 64 by omega)]
  omega

theorem nclob {r : Reg} (hr : r ∉ clob) : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧
    r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x18 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x31 := by
  simp only [clob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hr

theorem nw (a : ℕ) (h : a < 2 ^ 64) (h1 : a ≠ 0x148) (h2 : a < 200 ∨ 232 ≤ a) (h3 : a < 1352 ∨ 1384 ≤ a) :
    ¬ Written (BitVec.ofNat 64 a) := by
  simp only [Written, Region.contains, Region.sub, NB, XD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  intro hw
  rcases hw with hw | hw | hw
  · apply h1
    have := congrArg BitVec.toNat hw
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  · omega
  · omega

variable (s : MachineState)

/-- A try up to DECODE's return: 12 steps, 141 cycles plus DECODE's, the one input `inp n`. -/
theorem tryCommon (hs : Pre i q Ml s) (n : ℕ) (hn : n < LAYER_CUTOFF) (u : MachineState)
    (hu : Head B s n u) :
    ∃ w, Reaches H image u w (12 + dSteps i (H (inp i q Ml n))) (141 + dCycles i (H (inp i q Ml n)))
        [inp i q Ml n] ∧ w.pc = B.entry + 388 ∧
      (LayerAccept (layer i) (H (inp i q Ml n)) → w.getReg .x10 = 0) ∧
      (¬ LayerAccept (layer i) (H (inp i q Ml n)) → w.getReg .x10 = 1) ∧
      w.getReg .x18 = BitVec.ofNat 64 n ∧ (∀ r, r ∉ clob → w.getReg r = s.getReg r) ∧
      (∀ a, ¬ Written a → w.getMem a = s.getMem a) ∧
      (LayerAccept (layer i) (H (inp i q Ml n)) → ∀ c < (layer i).chains,
        w.getByte (M.Dig.DECODE.xdAddr c) = BitVec.ofNat 8 (layerDigit (layer i) (H (inp i q Ml n)) c)) := by
  have hN : LAYER_CUTOFF = 2 ^ 23 := rfl
  have h21 : u.getReg .x21 = entryAddr i := by rw [hu.regs _ (by decide)]; exact hs.s5
  have hlu : Image.Loaded u := loaded_of hs.loaded hu.mem
  -- head: t1 := cutoff
  obtain ⟨u₁, st₁, pc₁, x6₁, rg₁, mm₁⟩ := B.head u hu.pc (by rw [h21]; exact acc88 i)
  rw [h21, ← mm₁ _] at x6₁
  have hcut : u₁.getReg .x6 = BitVec.ofNat 64 LAYER_CUTOFF := by
    rw [x6₁, mm₁]; exact cutoff_field i u hlu
  -- beq s2, t1, FAIL: not taken
  have st₂ := beq_steps (B.headBr u₁ pc₁)
  have hne : u₁.getReg .x18 ≠ u₁.getReg .x6 := by
    rw [rg₁ _ (by decide), hu.ctr, hcut]
    exact ofNat_ne (by omega) (by rw [hN]; omega) (by omega)
  rw [if_neg hne, pc₁, pc_add _ _ _ 364 rfl] at st₂
  set u₂ := u₁.setPC (B.entry + 364)
  -- DB[8] := s2; call HN
  obtain ⟨u₃, st₃, pc₃, l₃, a0₃, a1₃, rg₃, mm₃⟩ := B.call u₂ rfl
  have r₃ := ((Reaches.of_steps (H := H) st₁).trans (Reaches.of_steps st₂)).trans (Reaches.of_steps st₃)
  have hmem₃ : ∀ a, a ≠ 0x148 → u₃.getMem a = u.getMem a := fun a ha => by
    rw [mm₃, if_neg ha]; exact mm₁ a
  have h18₂ : u₂.getReg .x18 = BitVec.ofNat 64 n := by
    simp only [u₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; rw [rg₁ _ (by decide), hu.ctr]
  have hpre : M.Lib.HN.Pre u₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a0₃, a1₃, l₃]
    · decide
    · decide
    · decide
    · simp only [MEMORY_BYTES]; decide
    · exact B.even380
  obtain ⟨u₄, r₄, pc₄, post₄⟩ := (M.Lib.HN.contract B.hn H).call r₃ pc₃ hpre
  have hb : M.Lib.HN.blocks u₃ = 0 := by simp only [M.Lib.HN.blocks, a1₃]; rfl
  have hq : M.Lib.HN.query u₃ = inp i q Ml n := by
    simp only [M.Lib.HN.query, hb, a0₃]
    show queryOfWords 0 [u₃.getMem 0x140, u₃.getMem 0x148, u₃.getMem 0x150, u₃.getMem 0x158,
      u₃.getMem 0x160, u₃.getMem 0x168, u₃.getMem 0x170, u₃.getMem 0x178] = _
    have e : ∀ a : Word, a ≠ 0x148 → ¬ Written a → u₃.getMem a = s.getMem a := fun a h1 h2 => by
      rw [hmem₃ a h1, hu.mem a h2]
    rw [show u₃.getMem 0x148 = BitVec.ofNat 64 n by rw [mm₃, if_pos rfl, h18₂],
      e 0x140 (by decide) (nw 320 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x150 (by decide) (nw 336 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x158 (by decide) (nw 344 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x160 (by decide) (nw 352 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x168 (by decide) (nw 360 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x170 (by decide) (nw 368 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      e 0x178 (by decide) (nw 376 (by norm_num) (by norm_num) (by norm_num) (by norm_num))]
    rw [hs.db0, hs.db2, hs.db3, hs.db4, hs.db5, hs.db6, hs.db7]
    exact M.Lib.odig_words i q (BitVec.ofNat 64 n) Ml
  rw [hq] at post₄ r₄
  set a := H (inp i q Ml n) with ha
  rw [l₃] at pc₄
  -- a0 := s5; call DECODE
  obtain ⟨u₅, st₅, pc₅, l₅, a0₅, rg₅, mm₅⟩ := B.dcall u₄ pc₄
  have r₅ := r₄.trans (Reaches.of_steps (H := H) st₅)
  have hreg₄ : ∀ r, r ∉ clob → u₄.getReg r = s.getReg r := fun r hr => by
    obtain ⟨h5, h6, h7, h10, h11, h12, h13, h18, h28, h29, h31⟩ := nclob hr
    rw [post₄.regs r (by simp [h5, h12]), rg₃ r h10 h11 h31]
    simp only [u₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
    rw [rg₁ r h6, hu.regs r hr]
  have hmem₄ : ∀ a', ¬ Written a' → u₄.getMem a' = s.getMem a' := fun a' hw => by
    simp only [Written, not_or] at hw
    rw [post₄.frame a' hw.2.1, hmem₃ a' hw.1, hu.mem a' (by simp only [Written, not_or]; exact hw)]
  have hlo : M.Dig.DECODE.lo u₅ = lowWord a := by
    simp only [M.Dig.DECODE.lo, mm₅, post₄.w0]; rfl
  have hhi : M.Dig.DECODE.hi u₅ = highWord a := by
    simp only [M.Dig.DECODE.hi, mm₅, post₄.w1]; rfl
  have hpl : M.Dig.DECODE.PreLayer i u₅ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [a0₅, hreg₄ _ (by decide), hs.s5]; rfl
    · exact loaded_of hs.loaded fun a' hw => by rw [mm₅]; exact hmem₄ a' hw
    · rw [l₅]; exact B.even388
  obtain ⟨u₆, r₆, pc₆, post₆⟩ := (M.Dig.DECODE.contract_layer B.dec H i).call r₅ pc₅ hpl
  have hst : M.Dig.DECODE.steps (layer i) u₅ = dSteps i a := by
    unfold M.Dig.DECODE.steps dSteps; rw [hlo, hhi]
  have hcy : M.Dig.DECODE.cycles (layer i) u₅ = dCycles i a := by
    unfold M.Dig.DECODE.cycles dCycles; rw [hlo, hhi]
  have hacc : LayerAccept (layer i) a ↔ AcceptWords (layer i) (M.Dig.DECODE.lo u₅) (M.Dig.DECODE.hi u₅) := by
    rw [hlo, hhi]; exact layerAccept_iff_words _ _
  refine ⟨u₆, r₆.of_eq ?_ ?_ rfl, by rw [pc₆, l₅], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst]
  · rw [hcy, hb]
  · intro hA; rw [post₆.result, if_pos (hacc.1 hA)]
  · intro hA; rw [post₆.result, if_neg (fun h => hA (hacc.2 h))]
  · rw [post₆.regs _ (by decide), rg₅ _ (by decide) (by decide), post₄.regs _ (by decide),
      rg₃ _ (by decide) (by decide) (by decide)]
    exact h18₂
  · intro r hr
    obtain ⟨h5, h6, h7, h10, h11, h12, h13, h18, h28, h29, h31⟩ := nclob hr
    rw [post₆.regs r (by simp [h6, h7, h10, h11, h12, h13, h28, h29]), rg₅ r h10 h31]
    exact hreg₄ r hr
  · intro a' hw
    have hw' := hw
    simp only [Written, not_or] at hw'
    rw [post₆.frame a' hw'.2.2, mm₅]; exact hmem₄ a' hw
  · intro hA c hc
    rw [post₆.digits (hacc.1 hA) c hc, hlo, hhi]
    rfl

/-- An accepted try: from the head to `ok`. -/
theorem tryAcc (hs : Pre i q Ml s) (n : ℕ) (hn : n < LAYER_CUTOFF) (u : MachineState) (hu : Head B s n u)
    (hA : LayerAccept (layer i) (H (inp i q Ml n))) :
    ∃ v, Reaches H image u v (K H i q Ml n) (C H i q Ml n) [inp i q Ml n] ∧ Ok B H i q Ml s n v := by
  obtain ⟨w, rw, pcw, a0y, _, x18, rg, mm, dg⟩ := tryCommon B H i q Ml s hs n hn u hu
  have st := beq_steps (B.okBr w pcw)
  rw [if_pos (by rw [a0y hA]; rfl), pcw, pc_add _ _ _ 400 rfl] at st
  refine ⟨_, (rw.trans (Reaches.of_steps st)).of_eq ?_ ?_ rfl, rfl, ?_, ?_, mm, dg hA⟩
  · simp only [K, if_pos hA]; omega
  · simp only [C, if_pos hA]; omega
  · simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact x18
  · intro r hr; simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact rg r hr

/-- A rejected try: from the head back to the head with the next counter. -/
theorem tryRej (hs : Pre i q Ml s) (n : ℕ) (hn : n < LAYER_CUTOFF) (u : MachineState) (hu : Head B s n u)
    (hA : ¬ LayerAccept (layer i) (H (inp i q Ml n))) :
    ∃ v, Reaches H image u v (K H i q Ml n) (C H i q Ml n) [inp i q Ml n] ∧ Head B s (n + 1) v := by
  obtain ⟨w, rw, pcw, _, a0n, x18, rg, mm, _⟩ := tryCommon B H i q Ml s hs n hn u hu
  have st := beq_steps (B.okBr w pcw)
  rw [if_neg (by rw [a0n hA]; intro h; have h0 : w.getReg .x0 = 0 := rfl; rw [h0] at h; exact absurd h (by decide)), pcw, pc_add _ _ _ 392 rfl] at st
  obtain ⟨v, st', pcv, x18v, rgv, mmv⟩ := B.next (w.setPC (B.entry + 392)) rfl
  refine ⟨v, ((rw.trans (Reaches.of_steps st)).trans (Reaches.of_steps st')).of_eq ?_ ?_ rfl,
    pcv, ?_, by omega, ?_, ?_⟩
  · simp only [K, if_neg hA]; omega
  · simp only [C, if_neg hA]; omega
  · rw [x18v]; simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; rw [x18]; exact BitVec.ofNat_add_ofNat ..
  · intro r hr
    rw [rgv r (fun h => hr (by simp [clob, h]))]
    simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact rg r hr
  · intro a hw; rw [mmv]; exact mm a hw

/-- The cutoff: from the head with `s2 = LAYER_CUTOFF` to the HALT `ecall` with `a0 = 1`. -/
theorem failExit (hs : Pre i q Ml s) (u : MachineState) (hu : Head B s LAYER_CUTOFF u) :
    ∃ v, Reaches H image u v 4 4 [] ∧ Fail (image := image) v := by
  have h21 : u.getReg .x21 = entryAddr i := by rw [hu.regs _ (by decide)]; exact hs.s5
  obtain ⟨u₁, st₁, pc₁, x6₁, rg₁, mm₁⟩ := B.head u hu.pc (by rw [h21]; exact acc88 i)
  have hcut : u₁.getReg .x6 = BitVec.ofNat 64 LAYER_CUTOFF := by
    rw [x6₁, h21]; exact cutoff_field i u (loaded_of hs.loaded hu.mem)
  have st₂ := beq_steps (B.headBr u₁ pc₁)
  rw [if_pos (by rw [rg₁ _ (by decide), hu.ctr, hcut]), pc₁, pc_add _ _ _ 496 rfl] at st₂
  obtain ⟨v, st₃, f, _, t0, a0, _, _⟩ := B.fail (u₁.setPC (B.entry + 496)) rfl
  exact ⟨v, (((Reaches.of_steps st₁).trans (Reaches.of_steps st₂)).trans (Reaches.of_steps st₃)).of_eq
    rfl rfl rfl, f, t0, a0⟩

/-- **The layer-digest search loop.** From the loop head with `s2 = 0`: either every try `n < 2^23` is
rejected and the HALT `ecall` with `a0 = 1` is reached after the inputs `inp 0, ..., inp (2^23 - 1)`; or
`n` is the first accepted try and `ok` is reached after `inp 0, ..., inp n`, `s2 = n`, XD = the digits. -/
theorem run (hs : Pre i q Ml s) (u : MachineState) (hu : Head B s 0 u) :
    ((∀ j < LAYER_CUTOFF, ¬ LayerAccept (layer i) (H (inp i q Ml j))) ∧
      ∃ v, Reaches H image u v (∑ j ∈ Finset.range LAYER_CUTOFF, K H i q Ml j + 4)
        (∑ j ∈ Finset.range LAYER_CUTOFF, C H i q Ml j + 4) ((List.range LAYER_CUTOFF).map (inp i q Ml)) ∧
        Fail (image := image) v) ∨
    (∃ n < LAYER_CUTOFF, LayerAccept (layer i) (H (inp i q Ml n)) ∧
      (∀ j < n, ¬ LayerAccept (layer i) (H (inp i q Ml j))) ∧
      ∃ v, Reaches H image u v (∑ j ∈ Finset.range (n + 1), K H i q Ml j)
        (∑ j ∈ Finset.range (n + 1), C H i q Ml j) ((List.range (n + 1)).map (inp i q Ml)) ∧
        Ok B H i q Ml s n v) :=
  Search.run LAYER_CUTOFF (inp i q Ml) (fun n => LayerAccept (layer i) (H (inp i q Ml n)))
    (K H i q Ml) (C H i q Ml) (Head B s) (Ok B H i q Ml s) Fail 4 4
    (fun n hn u hu hA => tryAcc B H i q Ml s hs n hn u hu hA)
    (fun n hn u hu hA => tryRej B H i q Ml s hs n hn u hu hA)
    (fun u hu => failExit B H i q Ml s hs u hu) hu

/-- The functional search this loop refines: `Spec.search` at layer `i` of the frozen set, for key `q`. -/
theorem spec_input (q : ℕ) (Ml : BitVec 128) (n : ℕ) :
    layerInput i.val q Ml n = inp i (BitVec.ofNat 40 q) Ml n := rfl

theorem spec_acc (a : BitVec 256) :
    decodeDigits (frozen.layer i) a = if LayerAccept (layer i) a then
      some ((List.range (layer i).chains).map (layerDigit (layer i) a)) else none := by
  rw [decode_bridge, decode_eq]
  · exact (M.Dig.DECODE.layerOk i).radix_pos
  · exact (M.Dig.DECODE.layerOk i).split_le

/-- **Machine and functional search side by side**: the same result and the same inputs. -/
theorem run_spec (qn : ℕ) (hs : Pre i (BitVec.ofNat 40 qn) Ml s) (u : MachineState)
    (hu : Head B s 0 u) :
    let sp := search (layerInput i.val qn Ml) (decodeDigits (frozen.layer i)) 0 (2 ^ (frozen.layer i).ctrBits)
    (eval H sp = none ∧ ∃ v k c, Reaches H image u v k c (qtrace H sp) ∧ Fail (image := image) v) ∨
    (∃ n x, eval H sp = some (n, x) ∧ x = (List.range (layer i).chains).map
        (layerDigit (layer i) (H (layerInput i.val qn Ml n))) ∧
      ∃ v k c, Reaches H image u v k c (qtrace H sp) ∧ Ok B H i (BitVec.ofNat 40 qn) Ml s n v) := by
  intro sp
  have hN : 2 ^ (frozen.layer i).ctrBits = LAYER_CUTOFF := by
    rw [layer_cutoff_eq i, frozen_layer]; rfl
  have hacc : ∀ j, decodeDigits (frozen.layer i) (H (layerInput i.val qn Ml j)) =
      if LayerAccept (layer i) (H (inp i (BitVec.ofNat 40 qn) Ml j)) then
        some ((List.range (layer i).chains).map (layerDigit (layer i) (H (inp i (BitVec.ofNat 40 qn) Ml j))))
      else none := fun j => spec_acc i _
  rcases run B H i (BitVec.ofNat 40 qn) Ml s hs u hu with ⟨hrej, v, rv, hv⟩ | ⟨n, hn, hA, hrej, v, rv, hv⟩
  · obtain ⟨e1, e2⟩ := Search.spec_none H (layerInput i.val qn Ml) (decodeDigits (frozen.layer i))
      (2 ^ (frozen.layer i).ctrBits) fun j hj => by rw [hacc, if_neg (hrej j (by omega))]
    refine Or.inl ⟨e1, v, _, _, rv.of_eq rfl rfl ?_, hv⟩
    show _ = qtrace H (search _ _ 0 _); rw [e2, hN]; rfl
  · obtain ⟨e1, e2⟩ := Search.spec_some H (layerInput i.val qn Ml) (decodeDigits (frozen.layer i))
      (2 ^ (frozen.layer i).ctrBits) n (by omega) _ (by rw [hacc, if_pos hA])
      fun j hj => by rw [hacc, if_neg (hrej j hj)]
    exact Or.inr ⟨n, _, e1, rfl, v, _, _, rv.of_eq rfl rfl (by show _ = qtrace H (search _ _ 0 _); rw [e2]; rfl), hv⟩

end ShrincsGolfCandidate.BigRung.M.Main.LSearch

#print axioms ShrincsGolfCandidate.BigRung.M.Main.LSearch.run
#print axioms ShrincsGolfCandidate.BigRung.M.Main.LSearch.run_spec
