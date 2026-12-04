/-
M.Dig.ADMIT (MLIB). The digest admission routine ADMIT (CONTRACTS.md 5, level ra; 33 instructions,
link ra; sign and verify), against `Spec.Digest`. Code (offsets from the entry):

    +0  a0,a1,a2 := NB+8, 0, 39; GETBITS          +16 IDX := a0; a0,a1,a2 := NB+8, 39, 32; GETBITS
    +36 t1 := tau (sp+384)    +40 bgeu a0, t1, no   +44 s2, s3 := 0, 71
    +52 loop: a0,a1,a2 := NB+8, s3, 7; GETBITS      +68 CT[s2] := a0; a0,a1,a2 := NB+8, s3+7, 37; GETBITS
    +88 RHO[s2] := a0; t1 := |C| (sp+392)    +96 bgeu a0, t1, no
    +100 s3 += 44; s2 += 8; t1 := 32    +112 bne s2, t1, loop    +116 a0 := 0; j ret    +124 no: a0 := 1
    +128 ret: jalr zero, 0(ra)

Contract (`contract`): with `sp` at the data table, the table loaded (`Image.Loaded`), an even return
address; `d = digest s` (NB[8..39]): no oracle input, `steps d` steps and as many cycles (every instruction
is single-cycle): 43 if the gate rejects, `87 + 46 t` if tree `t` is the first rank to reject, 230 if
admissible; a0 = 0 iff `Spec.Admissible d`; IDX = `digestIndex d`; for every tree reached, CT[t] =
`digestChild d t` and RHO[t] = `digestRank d t`; nothing written outside IDX..RHO; registers preserved
except t1..t4, a0..a2, s2, s3, t6. The gate threshold is the table's (`Image.TAU`, never retyped).
-/
import ShrincsGolfCandidate.BigRung.M.Dig.ADMITAux
import ShrincsGolfCandidate.BigRung.Image.Data

namespace ShrincsGolfCandidate.BigRung.M.Dig.ADMIT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.M.Lib (field)
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region)

set_option maxRecDepth 4096

/-- The path equations of one instance of ADMIT (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  gb : M.Lib.GETBITS.Blocks image
  call0 : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 4 4 t ∧ t.pc = gb.entry ∧
    t.getReg .x31 = entry + 16 ∧ t.getReg .x10 = 0xc8 ∧ t.getReg .x11 = 0 ∧ t.getReg .x12 = 39 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  call1 : ∀ s : MachineState, s.pc = entry + 16 → ∃ t, Steps image s 5 5 t ∧ t.pc = gb.entry ∧
    t.getReg .x31 = entry + 36 ∧ t.getReg .x10 = 0xc8 ∧ t.getReg .x11 = 39 ∧ t.getReg .x12 = 32 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 1280 then s.getReg .x10 else s.getMem a
  gate : ∀ s : MachineState, s.pc = entry + 36 → accessValid (s.getReg .x2 + 608) 8 = true →
    ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 40 ∧ t.getReg .x6 = s.getMem (s.getReg .x2 + 608) ∧
    (∀ r, r ≠ .x6 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  gateBr : ∀ s : MachineState, s.pc = entry + 40 → fetch image s = some (.base (.BGEU .x10 .x6 84))
  init : ∀ s : MachineState, s.pc = entry + 44 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 52 ∧
    t.getReg .x18 = 0 ∧ t.getReg .x19 = 71 ∧
    (∀ r, r ≠ .x18 → r ≠ .x19 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  call2 : ∀ s : MachineState, s.pc = entry + 52 → ∃ t, Steps image s 4 4 t ∧ t.pc = gb.entry ∧
    t.getReg .x31 = entry + 68 ∧ t.getReg .x10 = 0xc8 ∧ t.getReg .x11 = s.getReg .x19 ∧ t.getReg .x12 = 7 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  call3 : ∀ s : MachineState, s.pc = entry + 68 → accessValid (s.getReg .x18 + 1288) 8 = true →
    ∃ t, Steps image s 5 5 t ∧ t.pc = gb.entry ∧
    t.getReg .x31 = entry + 88 ∧ t.getReg .x10 = 0xc8 ∧ t.getReg .x11 = s.getReg .x19 + 7 ∧
    t.getReg .x12 = 37 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = s.getReg .x18 + 1288 then s.getReg .x10 else s.getMem a
  tail : ∀ s : MachineState, s.pc = entry + 88 →
    (s.getReg .x2 + 616 ≠ s.getReg .x18 + 1320 ∧ accessValid (s.getReg .x2 + 616) 8 = true ∧
      accessValid (s.getReg .x18 + 1320) 8 = true) →
    ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 96 ∧ t.getReg .x6 = s.getMem (s.getReg .x2 + 616) ∧
    (∀ r, r ≠ .x6 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = s.getReg .x18 + 1320 then s.getReg .x10 else s.getMem a
  rankBr : ∀ s : MachineState, s.pc = entry + 96 → fetch image s = some (.base (.BGEU .x10 .x6 28))
  next : ∀ s : MachineState, s.pc = entry + 100 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 112 ∧
    t.getReg .x6 = 32 ∧ t.getReg .x18 = s.getReg .x18 + 8 ∧ t.getReg .x19 = s.getReg .x19 + 44 ∧
    (∀ r, r ≠ .x6 → r ≠ .x18 → r ≠ .x19 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  loopBr : ∀ s : MachineState, s.pc = entry + 112 → fetch image s = some (.base (.BNE .x18 .x6 0x1fc4))
  yes : ∀ s : MachineState, s.pc = entry + 116 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 128 ∧
    t.getReg .x10 = 0 ∧ (∀ r, r ≠ .x10 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  no : ∀ s : MachineState, s.pc = entry + 124 → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 128 ∧
    t.getReg .x10 = 1 ∧ (∀ r, r ≠ .x10 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 128 → fetch image s = some (.base (.JALR .x0 .x1 0))
  even16 : (entry + 16).toNat % 2 = 0
  even36 : (entry + 36).toNat % 2 = 0
  even68 : (entry + 68).toNat % 2 = 0
  even88 : (entry + 88).toNat % 2 = 0

/-! ### Specification-side quantities -/

/-- Child index of tree `j` as a natural number field. -/
def childN (d : BitVec 256) (j : ℕ) : ℕ := (d.extractLsb' (71 + 44 * j) 7).toNat
/-- Rank of tree `j`. -/
def rankN (d : BitVec 256) (j : ℕ) : ℕ := (d.extractLsb' (78 + 44 * j) 37).toNat
/-- Rank of tree `j` passes. -/
def Ok (d : BitVec 256) (j : ℕ) : Prop := rankN d j < CODEWORDS

instance (d : BitVec 256) (j : ℕ) : Decidable (Ok d j) := by unfold Ok; infer_instance

theorem childN_eq (d : BitVec 256) (t : Fin FOREST_TREES) : digestChild d t = childN d t := by
  simp only [digestChild, childN, childIndexOffset_val, FOREST_HEIGHT]
theorem rankN_eq (d : BitVec 256) (t : Fin FOREST_TREES) : digestRank d t = rankN d t := by
  simp only [digestRank, rankN, rankOffset_val, RANK_BITS]
theorem gate_eq (d : BitVec 256) : digestGate d = (d.extractLsb' 39 32).toNat := rfl

/-- The first tree whose rank rejects (4 if none). -/
def firstBad (d : BitVec 256) : ℕ :=
  if ¬ Ok d 0 then 0 else if ¬ Ok d 1 then 1 else if ¬ Ok d 2 then 2 else if ¬ Ok d 3 then 3 else 4

theorem firstBad_of (d : BitVec 256) (i : ℕ) (hi : i ≤ 4) (hok : ∀ j < i, Ok d j)
    (hbad : i < 4 → ¬ Ok d i) : firstBad d = i := by
  unfold firstBad
  interval_cases i
  · simp [hbad (by omega)]
  · simp [hok 0 (by omega), hbad (by omega)]
  · simp [hok 0 (by omega), hok 1 (by omega), hbad (by omega)]
  · simp [hok 0 (by omega), hok 1 (by omega), hok 2 (by omega), hbad (by omega)]
  · simp [hok 0 (by omega), hok 1 (by omega), hok 2 (by omega), hok 3 (by omega)]

theorem admissible_iff (d : BitVec 256) :
    Admissible d ↔ (d.extractLsb' 39 32).toNat < Image.TAU ∧ firstBad d = 4 := by
  unfold Admissible
  rw [gate_eq]
  constructor
  · rintro ⟨hg, hr⟩
    refine ⟨hg, firstBad_of d 4 le_rfl (fun j hj => ?_) (by omega)⟩
    have := hr ⟨j, hj⟩; rw [rankN_eq] at this; exact this
  · rintro ⟨hg, hf⟩
    refine ⟨hg, fun t => ?_⟩
    rw [rankN_eq]
    have hall : ∀ j < 4, Ok d j := by
      unfold firstBad at hf
      by_cases h0 : Ok d 0 <;> by_cases h1 : Ok d 1 <;> by_cases h2 : Ok d 2 <;> by_cases h3 : Ok d 3 <;>
        simp [h0, h1, h2, h3] at hf
      intro j hj; interval_cases j <;> assumption
    exact hall t t.isLt

/-- Gate passes. -/
def GateOk (d : BitVec 256) : Prop := (d.extractLsb' 39 32).toNat < Image.TAU

instance (d : BitVec 256) : Decidable (GateOk d) := by unfold GateOk; infer_instance

/-- Trees whose fields ADMIT stores. -/
def reached (d : BitVec 256) : ℕ := if GateOk d then min (firstBad d + 1) 4 else 0

/-- Steps (= cycles) of ADMIT. -/
def steps (d : BitVec 256) : ℕ :=
  if GateOk d then (if firstBad d < 4 then 87 + 46 * firstBad d else 230) else 43

/-! ### Contract -/

structure Pre (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base
  loaded : Image.Loaded s
  link : (s.getReg .x1).toNat % 2 = 0

/-- Registers ADMIT may change. -/
abbrev clobbers : List Reg := [.x6, .x7, .x10, .x11, .x12, .x18, .x19, .x28, .x29, .x31]

/-- The region IDX, CT, RHO. -/
def OUT : Region := ⟨1280, 72⟩

structure Post (s t : MachineState) : Prop where
  a0 : t.getReg .x10 = if Admissible (digest s) then 0 else 1
  idx : t.getMem 0x500 = BitVec.ofNat 64 (digestIndex (digest s)).toNat
  ct : ∀ j : Fin FOREST_TREES, j.val < reached (digest s) →
    t.getMem (BitVec.ofNat 64 (1288 + 8 * j.val)) = BitVec.ofNat 64 (digestChild (digest s) j)
  rho : ∀ j : Fin FOREST_TREES, j.val < reached (digest s) →
    t.getMem (BitVec.ofNat 64 (1320 + 8 * j.val)) = BitVec.ofNat 64 (digestRank (digest s) j)
  frame : Frame s t OUT
  regs : RegsPreserved s t clobbers

/-! ### Helpers -/

theorem digest_congr {s u : MachineState} (h : Frame s u OUT) : digest u = digest s := by
  unfold digest
  rw [h 0xe0 (by decide), h 0xd8 (by decide), h 0xd0 (by decide), h 0xc8 (by decide)]

theorem ult_ofNat (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bgeu_steps {image : Image} {s : MachineState} {imm : BitVec 13}
    (hf : fetch image s = some (.base (.BGEU .x10 .x6 imm))) :
    Steps image s 1 1 (s.setPC (if BitVec.ult (s.getReg .x10) (s.getReg .x6) then s.pc + 4
      else s.pc + signExtend13 imm)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch hf
    (show classify (.base (.BGEU .x10 .x6 imm)) = some (.branch .geu .x10 .x6 (signExtend13 imm)) from rfl) rfl
  convert h using 2
  by_cases hu : BitVec.ult (s.getReg .x10) (s.getReg .x6) <;> simp [hu, CmpOp.eval]

theorem bne_steps {image : Image} {s : MachineState} {imm : BitVec 13}
    (hf : fetch image s = some (.base (.BNE .x18 .x6 imm))) :
    Steps image s 1 1 (s.setPC (if s.getReg .x18 = s.getReg .x6 then s.pc + 4
      else s.pc + signExtend13 imm)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch hf
    (show classify (.base (.BNE .x18 .x6 imm)) = some (.branch .ne .x18 .x6 (signExtend13 imm)) from rfl) rfl
  convert h using 2
  by_cases hu : s.getReg .x18 = s.getReg .x6 <;> simp [hu, CmpOp.eval]

theorem regs_mono {s t : MachineState} {l : List Reg} (h : RegsPreserved s t l) (h' : ∀ r ∈ l, r ∈ clobbers) :
    RegsPreserved s t clobbers := fun r hr => h r (fun hm => hr (h' r hm))

/-- A GETBITS call on the digest. -/
theorem gb_call {image : Image} (B : Blocks image) (H : Hash) {s₀ u : MachineState} {k : ℕ}
    (r : Reaches H image s₀ u k k []) (hpc : u.pc = B.gb.entry) (ha0 : u.getReg .x10 = 0xc8)
    (p w : ℕ) (hp : (u.getReg .x11).toNat = p) (hw : (u.getReg .x12).toNat = w) (hw64 : w < 64)
    (hpw : p + w ≤ 256) (hr : p % 64 + w ≤ 128) (hl : (u.getReg .x31).toNat % 2 = 0) :
    ∃ v, Reaches H image s₀ v (k + 15) (k + 15) [] ∧ v.pc = u.getReg .x31 ∧
      v.getReg .x10 = BitVec.ofNat 64 ((digest u).extractLsb' p w).toNat ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved u v [.x6, .x7, .x10, .x28, .x29] := by
  have hpre : M.Lib.GETBITS.Pre u := by
    refine ⟨by unfold M.Lib.GETBITS.width; omega, by rw [ha0]; rfl, ?_, hl⟩
    rw [ha0]; unfold M.Lib.GETBITS.pos; rw [hp]; simp only [MEMORY_BYTES]
    show 200 + 8 * (p / 64) + 16 ≤ 2 ^ 24; omega
  obtain ⟨v, rv, hpcv, hpost⟩ := (M.Lib.GETBITS.contract B.gb H).call r hpc hpre
  refine ⟨v, rv.of_eq rfl rfl rfl, hpcv, ?_, hpost.mem, hpost.regs⟩
  rw [hpost.value, hpost.addr, ha0]
  unfold M.Lib.GETBITS.pos M.Lib.GETBITS.width
  rw [hp, hw, getbits_digest u p w hpw hr]

theorem ofNat_add_lit (a b : ℕ) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.ofNat_add_ofNat ..

theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e; apply h
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem out_contains (x : ℕ) (h1 : 1280 ≤ x) (h2 : x < 1352) : OUT.contains (BitVec.ofNat 64 x) := by
  simp only [OUT, Region.contains, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem ne_of_out {a b : Word} (ha : ¬ OUT.contains a) (hb : OUT.contains b) : a ≠ b := by
  rintro rfl; exact ha hb

theorem frame_step {s u v : MachineState} (h : Frame s u OUT)
    (hv : ∀ a, ¬ OUT.contains a → v.getMem a = u.getMem a) : Frame s v OUT :=
  fun a ha => (hv a ha).trans (h a ha)

theorem not_clob {r : Reg} (h6 : r ≠ .x6) (h7 : r ≠ .x7) (h10 : r ≠ .x10) (h11 : r ≠ .x11)
    (h12 : r ≠ .x12) (h18 : r ≠ .x18) (h19 : r ≠ .x19) (h28 : r ≠ .x28) (h29 : r ≠ .x29) (h31 : r ≠ .x31) :
    r ∉ clobbers := by
  simp [clobbers, h6, h7, h10, h11, h12, h18, h19, h28, h29, h31]

theorem gb_ok {r : Reg} (h6 : r ≠ .x6) (h7 : r ≠ .x7) (h10 : r ≠ .x10) (h28 : r ≠ .x28) (h29 : r ≠ .x29) :
    r ∉ ([.x6, .x7, .x10, .x28, .x29] : List Reg) := by
  simp [h6, h7, h10, h28, h29]

/-! ### One iteration of the tree loop -/

/-- What holds at the loop head before tree `i`. -/
structure Head {image : Image} (B : Blocks image) (s : MachineState) (i : ℕ) (u : MachineState) : Prop where
  pc : u.pc = B.entry + 52
  lt : i < 4
  s2 : u.getReg .x18 = BitVec.ofNat 64 (8 * i)
  s3 : u.getReg .x19 = BitVec.ofNat 64 (71 + 44 * i)

/-- What holds of every state of the loop (trees `< i` stored). -/
structure Mid (s : MachineState) (i : ℕ) (u : MachineState) : Prop where
  regs : RegsPreserved s u clobbers
  frame : Frame s u OUT
  idx : u.getMem 0x500 = BitVec.ofNat 64 (digestIndex (digest s)).toNat
  trees : ∀ j < i, u.getMem (BitVec.ofNat 64 (1288 + 8 * j)) = BitVec.ofNat 64 (childN (digest s) j) ∧
    u.getMem (BitVec.ofNat 64 (1320 + 8 * j)) = BitVec.ofNat 64 (rankN (digest s) j)

theorem pc_add (e : Word) (a b : ℕ) : e + BitVec.ofNat 64 a + BitVec.ofNat 64 b = e + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ofNat_add_lit]

theorem iteration {image : Image} (B : Blocks image) (H : Hash) (s : MachineState) (hs : Pre s) (i : ℕ)
    (u : MachineState) (hh : Head B s i u) (hm : Mid s i u) :
    ∃ v k, Reaches H image u v k k [] ∧ Mid s (i + 1) v ∧
      ((Ok (digest s) i ∧ k = 46 ∧ ((i + 1 < 4 ∧ Head B s (i + 1) v) ∨ (i + 1 = 4 ∧ v.pc = B.entry + 116))) ∨
        (¬ Ok (digest s) i ∧ k = 42 ∧ v.pc = B.entry + 124)) := by
  have hi := hh.lt
  have hsp : u.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base := by rw [hm.regs .x2 (by decide)]; exact hs.sp
  have hd : digest u = digest s := digest_congr hm.frame
  -- call2
  obtain ⟨u₁, st₁, pc₁, l₁, a0₁, a1₁, a2₁, rg₁, mm₁⟩ := B.call2 u hh.pc
  have r₁ := Reaches.of_steps (H := H) st₁
  obtain ⟨u₂, r₂, pc₂, v₂, mm₂, rg₂⟩ := gb_call B H r₁ pc₁ a0₁ (71 + 44 * i) 7
    (by rw [a1₁, hh.s3, BitVec.toNat_ofNat]; omega) (by rw [a2₁]; rfl) (by omega) (by omega)
    (by interval_cases i <;> omega) (by rw [l₁]; exact B.even68)
  have hd₁ : digest u₁ = digest s := by rw [← hd]; unfold digest; simp only [mm₁]
  rw [l₁] at pc₂
  -- call3
  have h18₂ : u₂.getReg .x18 = BitVec.ofNat 64 (8 * i) := by
    rw [rg₂ .x18 (by decide), rg₁ .x18 (by decide) (by decide) (by decide) (by decide), hh.s2]
  have hct : u₂.getReg .x18 + 1288 = BitVec.ofNat 64 (1288 + 8 * i) := by
    rw [h18₂, show (1288 : Word) = BitVec.ofNat 64 1288 from rfl, ofNat_add_lit, Nat.add_comm]
  have hv₃ : accessValid (u₂.getReg .x18 + 1288) 8 = true := by
    rw [hct]; simp only [accessValid, rangeValid, MEMORY_BYTES, BitVec.toNat_ofNat]
    simp; omega
  obtain ⟨u₃, st₃, pc₃, l₃, a0₃, a1₃, a2₃, rg₃, mm₃⟩ := B.call3 u₂ pc₂ hv₃
  have r₃ := r₂.trans (Reaches.of_steps (H := H) st₃)
  obtain ⟨u₄, r₄, pc₄, v₄, mm₄, rg₄⟩ := gb_call B H r₃ pc₃ a0₃ (78 + 44 * i) 37
    (by rw [a1₃, rg₂ .x19 (by decide), rg₁ .x19 (by decide) (by decide) (by decide) (by decide), hh.s3,
          show (7 : Word) = BitVec.ofNat 64 7 from rfl, ofNat_add_lit, BitVec.toNat_ofNat]; omega)
    (by rw [a2₃]; rfl) (by omega) (by omega) (by interval_cases i <;> omega) (by rw [l₃]; exact B.even88)
  rw [l₃] at pc₄
  have F₁ : Frame s u₁ OUT := frame_step hm.frame (fun a _ => mm₁ a)
  have F₂ : Frame s u₂ OUT := frame_step F₁ (fun a _ => mm₂ a)
  have hCT : OUT.contains (BitVec.ofNat 64 (1288 + 8 * i)) := out_contains _ (by omega) (by omega)
  have hRHO : OUT.contains (BitVec.ofNat 64 (1320 + 8 * i)) := out_contains _ (by omega) (by omega)
  have F₃ : Frame s u₃ OUT := frame_step F₂ (fun a ha => by
    rw [mm₃, hct, if_neg (ne_of_out ha hCT)])
  have F₄ : Frame s u₄ OUT := frame_step F₃ (fun a _ => mm₄ a)
  have hv2 : u₂.getReg .x10 = BitVec.ofNat 64 (childN (digest s) i) := by
    rw [v₂, digest_congr F₁]; rfl
  have hv4 : u₄.getReg .x10 = BitVec.ofNat 64 (rankN (digest s) i) := by
    rw [v₄, digest_congr F₃]; rfl
  -- registers u → u₄
  have rg04 : ∀ r, r ∉ clobbers → u₄.getReg r = s.getReg r := by
    intro r hr
    simp only [clobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h6, h7, h10, h11, h12, h18, h19, h28, h29, h31⟩ := hr
    rw [rg₄ r (gb_ok h6 h7 h10 h28 h29), rg₃ r h10 h11 h12 h31, rg₂ r (gb_ok h6 h7 h10 h28 h29),
      rg₁ r h10 h11 h12 h31, hm.regs r (not_clob h6 h7 h10 h11 h12 h18 h19 h28 h29 h31)]
  have hsp4 : u₄.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base := by rw [rg04 .x2 (by decide)]; exact hs.sp
  have h18₄ : u₄.getReg .x18 = BitVec.ofNat 64 (8 * i) := by
    rw [rg₄ .x18 (by decide), rg₃ .x18 (by decide) (by decide) (by decide) (by decide), h18₂]
  have h19₄ : u₄.getReg .x19 = BitVec.ofNat 64 (71 + 44 * i) := by
    rw [rg₄ .x19 (by decide), rg₃ .x19 (by decide) (by decide) (by decide) (by decide),
      rg₂ .x19 (by decide), rg₁ .x19 (by decide) (by decide) (by decide) (by decide), hh.s3]
  have hrho : u₄.getReg .x18 + 1320 = BitVec.ofNat 64 (1320 + 8 * i) := by
    rw [h18₄, show (1320 : Word) = BitVec.ofNat 64 1320 from rfl, ofNat_add_lit, Nat.add_comm]
  have hcwa : u₄.getReg .x2 + 616 = BitVec.ofNat 64 (Rv.DATA.base + 8 * 77) := by rw [hsp4]; rfl
  have hob : u₄.getReg .x2 + 616 ≠ u₄.getReg .x18 + 1320 ∧ accessValid (u₄.getReg .x2 + 616) 8 = true ∧
      accessValid (u₄.getReg .x18 + 1320) 8 = true := by
    rw [hcwa, hrho]
    refine ⟨ofNat_ne (by simp [Rv.DATA]) (by omega) (by simp [Rv.DATA]; omega), ?_, ?_⟩
    · simp [accessValid, rangeValid, MEMORY_BYTES, Rv.DATA]
    · simp only [accessValid, rangeValid, MEMORY_BYTES, BitVec.toNat_ofNat]; simp; omega
  obtain ⟨u₅, st₅, pc₅, x6₅, rg₅, mm₅⟩ := B.tail u₄ pc₄ hob
  have r₅ := r₄.trans (Reaches.of_steps (H := H) st₅)
  have hcw : u₅.getReg .x6 = BitVec.ofNat 64 CODEWORDS := by
    rw [x6₅, hcwa, F₄ _ (by simp [OUT, Region.contains, Rv.DATA]), hs.loaded 77 (by norm_num)]
    exact Image.data_codewords
  have hx10₅ : u₅.getReg .x10 = BitVec.ofNat 64 (rankN (digest s) i) := by rw [rg₅ .x10 (by decide), hv4]
  have hmem5 : ∀ a, u₅.getMem a = if a = BitVec.ofNat 64 (1320 + 8 * i) then BitVec.ofNat 64 (rankN (digest s) i)
      else if a = BitVec.ofNat 64 (1288 + 8 * i) then BitVec.ofNat 64 (childN (digest s) i) else u.getMem a := by
    intro a
    rw [mm₅, hrho, hv4, mm₄, mm₃, hct, hv2, mm₂, mm₁]
  have rg05 : ∀ r, r ∉ clobbers → u₅.getReg r = s.getReg r := fun r hr => by
    rw [rg₅ r (fun e => hr (by subst e; decide)), rg04 r hr]
  have hMid : ∀ v : MachineState, (∀ a, v.getMem a = u₅.getMem a) →
      (∀ r, r ∉ clobbers → v.getReg r = u₅.getReg r) → Mid s (i + 1) v := by
    intro v hvm hvr
    refine ⟨fun r hr => (hvr r hr).trans (rg05 r hr), fun a ha => ?_, ?_, ?_⟩
    · rw [hvm, hmem5, if_neg (ne_of_out ha hRHO), if_neg (ne_of_out ha hCT)]; exact hm.frame a ha
    · rw [hvm, hmem5, show (0x500 : Word) = BitVec.ofNat 64 1280 from rfl,
        if_neg (ofNat_ne (by norm_num) (by omega) (by omega)),
        if_neg (ofNat_ne (by norm_num) (by omega) (by omega))]
      exact hm.idx
    · intro j hj
      rw [hvm, hvm, hmem5, hmem5]
      by_cases hji : j = i
      · subst hji
        have hne : BitVec.ofNat 64 (1288 + 8 * j) ≠ BitVec.ofNat 64 (1320 + 8 * j) :=
          ofNat_ne (by omega) (by omega) (by omega)
        simp [hne]
      · have hj' : j < i := by omega
        rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
          if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]
        exact hm.trees j hj'
  -- the rank test
  have st₆ := bgeu_steps (B.rankBr u₅ pc₅)
  rw [hx10₅, hcw, ult_ofNat (rankN (digest s) i) CODEWORDS
    (by unfold rankN; exact lt_trans (BitVec.isLt _) (by norm_num)) (by decide), pc₅] at st₆
  have r₆ := r₅.trans (Reaches.of_steps (H := H) st₆)
  by_cases hok : Ok (digest s) i
  · have hd : decide (rankN (digest s) i < CODEWORDS) = true := by unfold Ok at hok; simpa using hok
    rw [hd, if_pos rfl, show B.entry + 96 + 4 = B.entry + 100 by rw [BitVec.add_assoc]; rfl] at r₆
    obtain ⟨u₇, st₇, pc₇, x6₇, x18₇, x19₇, rg₇, mm₇⟩ := B.next (u₅.setPC (B.entry + 100)) rfl
    have r₇ := r₆.trans (Reaches.of_steps (H := H) st₇)
    have st₈ := bne_steps (B.loopBr u₇ pc₇)
    have r₈ := r₇.trans (Reaches.of_steps (H := H) st₈)
    have h18₇ : u₇.getReg .x18 = BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [x18₇, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, rg₅ .x18 (by decide), h18₄,
        show (8 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add_lit]; congr 1
    have h19₇ : u₇.getReg .x19 = BitVec.ofNat 64 (71 + 44 * (i + 1)) := by
      rw [x19₇, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, rg₅ .x19 (by decide), h19₄,
        show (44 : Word) = BitVec.ofNat 64 44 from rfl, ofNat_add_lit]; congr 1
    have hvm : ∀ (v : MachineState), v.mem = u₇.mem → ∀ a, v.getMem a = u₅.getMem a := by
      intro v hv a
      show v.mem a = _
      rw [hv]; exact (mm₇ a).trans rfl
    have hvr : ∀ (pc : Word) (r : Reg), r ∉ clobbers → (u₇.setPC pc).getReg r = u₅.getReg r := by
      intro pc r hr
      rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC,
        rg₇ r (fun e => hr (by subst e; decide)) (fun e => hr (by subst e; decide)) (fun e => hr (by subst e; decide))]
      rfl
    refine ⟨_, _, r₈.of_eq rfl rfl rfl, hMid _ (hvm _ rfl) (hvr _), Or.inl ⟨hok, rfl, ?_⟩⟩
    by_cases hlast : i + 1 = 4
    · right
      refine ⟨hlast, ?_⟩
      have : u₇.getReg .x18 = u₇.getReg .x6 := by rw [h18₇, x6₇, hlast]; rfl
      simp only [this, if_true, pc₇]
      rw [BitVec.add_assoc]; rfl
    · left
      refine ⟨by omega, ?_, by omega, ?_, ?_⟩
      · have : u₇.getReg .x18 ≠ u₇.getReg .x6 := by
          rw [h18₇, x6₇, show (32 : Word) = BitVec.ofNat 64 32 from rfl]
          exact ofNat_ne (by omega) (by norm_num) (by omega)
        simp only [this, if_false, pc₇]
        rw [BitVec.add_assoc]; rfl
      · rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact h18₇
      · rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact h19₇
  · have hd : decide (rankN (digest s) i < CODEWORDS) = false := by unfold Ok at hok; simpa using hok
    rw [hd, if_neg (by decide)] at r₆
    refine ⟨_, _, r₆.of_eq rfl rfl rfl, hMid _ (fun a => rfl)
      (fun r _ => ShrincsGolfCandidate.BigRung.Rv.getReg_setPC _ _ _), Or.inr ⟨hok, rfl, ?_⟩⟩
    show B.entry + 96 + signExtend13 28 = B.entry + 124
    rw [BitVec.add_assoc]; rfl

end ShrincsGolfCandidate.BigRung.M.Dig.ADMIT

namespace ShrincsGolfCandidate.BigRung.M.Dig.ADMIT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region)

set_option maxRecDepth 4096

theorem entry_ne (e : Word) (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    e + BitVec.ofNat 64 a ≠ e + BitVec.ofNat 64 b := fun h' => ofNat_ne ha hb h (add_left_cancel h')

/-- The loop invariant (at the loop head, or at the two exits of the loop). -/
def Inv {image : Image} (B : Blocks image) (s : MachineState) (t : MachineState) (k c : ℕ)
    (qs : List Query) : Prop :=
  qs = [] ∧ c = k ∧ ∃ i ≤ 4, Mid s i t ∧
    ((Head B s i t ∧ k = 46 * i ∧ ∀ j < i, Ok (digest s) j) ∨
      (t.pc = B.entry + 116 ∧ i = 4 ∧ k = 184 ∧ ∀ j < 4, Ok (digest s) j) ∨
      (t.pc = B.entry + 124 ∧ 0 < i ∧ k = 46 * (i - 1) + 42 ∧ (∀ j < i - 1, Ok (digest s) j) ∧
        ¬ Ok (digest s) (i - 1)))

theorem ne52_116 (e : Word) : e + 116 ≠ e + 52 := entry_ne e 116 52 (by norm_num) (by norm_num) (by norm_num)
theorem ne52_124 (e : Word) : e + 124 ≠ e + 52 := entry_ne e 124 52 (by norm_num) (by norm_num) (by norm_num)

/-- **ADMIT**: `steps d` instructions and cycles, no oracle input; a0 = 0 iff `Admissible d`. -/
theorem contract {image : Image} (B : Blocks image) (H : Hash) :
    Routine H image B.entry .x1 Pre (fun s => steps (digest s)) (fun s => steps (digest s)) (fun _ => [])
      Post := by
  intro s hpc hs
  set d := digest s with hdef
  -- index field
  obtain ⟨s₁, st₁, pc₁, l₁, a0₁, a1₁, a2₁, rg₁, mm₁⟩ := B.call0 s hpc
  have r₁ := Reaches.of_steps (H := H) st₁
  obtain ⟨s₂, r₂, pc₂, v₂, mm₂, rg₂⟩ := gb_call B H r₁ pc₁ a0₁ 0 39 (by rw [a1₁]; rfl) (by rw [a2₁]; rfl)
    (by omega) (by omega) (by omega) (by rw [l₁]; exact B.even16)
  rw [l₁] at pc₂
  have F₁ : Frame s s₁ OUT := fun a _ => mm₁ a
  have F₂ : Frame s s₂ OUT := frame_step F₁ (fun a _ => mm₂ a)
  -- gate field
  obtain ⟨s₃, st₃, pc₃, l₃, a0₃, a1₃, a2₃, rg₃, mm₃⟩ := B.call1 s₂ pc₂
  have r₃ := r₂.trans (Reaches.of_steps (H := H) st₃)
  have F₃ : Frame s s₃ OUT := frame_step F₂ (fun a ha => by
    rw [mm₃, if_neg (show a ≠ 1280 from ne_of_out ha (out_contains 1280 (by omega) (by omega)))])
  obtain ⟨s₄, r₄, pc₄, v₄, mm₄, rg₄⟩ := gb_call B H r₃ pc₃ a0₃ 39 32 (by rw [a1₃]; rfl) (by rw [a2₃]; rfl)
    (by omega) (by omega) (by omega) (by rw [l₃]; exact B.even36)
  rw [l₃] at pc₄
  have F₄ : Frame s s₄ OUT := frame_step F₃ (fun a _ => mm₄ a)
  have rg04 : ∀ r, r ∉ clobbers → s₄.getReg r = s.getReg r := by
    intro r hr
    simp only [clobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h6, h7, h10, h11, h12, h18, h19, h28, h29, h31⟩ := hr
    rw [rg₄ r (gb_ok h6 h7 h10 h28 h29), rg₃ r h10 h11 h12 h31, rg₂ r (gb_ok h6 h7 h10 h28 h29),
      rg₁ r h10 h11 h12 h31]
  have hsp4 : s₄.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base := by rw [rg04 .x2 (by decide)]; exact hs.sp
  have htaua : s₄.getReg .x2 + 608 = BitVec.ofNat 64 (Rv.DATA.base + 8 * 76) := by rw [hsp4]; rfl
  obtain ⟨s₅, st₅, pc₅, x6₅, rg₅, mm₅⟩ := B.gate s₄ pc₄ (by rw [htaua]; simp [accessValid, rangeValid,
    MEMORY_BYTES, Rv.DATA])
  have r₅ := r₄.trans (Reaches.of_steps (H := H) st₅)
  have htau : s₅.getReg .x6 = BitVec.ofNat 64 Image.TAU := by
    rw [x6₅, htaua, F₄ _ (by simp [OUT, Region.contains, Rv.DATA]), hs.loaded 76 (by norm_num)]
    exact Image.data_tau
  have hg5 : s₅.getReg .x10 = BitVec.ofNat 64 ((d.extractLsb' 39 32).toNat) := by
    rw [rg₅ .x10 (by decide), v₄, digest_congr F₃]
  have hidx : s₅.getMem 0x500 = BitVec.ofNat 64 (digestIndex d).toNat := by
    rw [mm₅, mm₄, mm₃, if_pos rfl, v₂, digest_congr F₁]; rfl
  have F₅ : Frame s s₅ OUT := frame_step F₄ (fun a _ => mm₅ a)
  have rg05 : ∀ r, r ∉ clobbers → s₅.getReg r = s.getReg r := fun r hr => by
    rw [rg₅ r (fun e => hr (by subst e; decide)), rg04 r hr]
  have st₆ := bgeu_steps (B.gateBr s₅ pc₅)
  rw [hg5, htau, ult_ofNat _ _ (lt_trans (BitVec.isLt _) (by norm_num)) (by decide), pc₅] at st₆
  have r₆ := r₅.trans (Reaches.of_steps (H := H) st₆)
  have hlink : ∀ t : MachineState, RegsPreserved s t clobbers →
      (t.setPC (t.getReg .x1 &&& ~~~1#64)).pc = s.getReg .x1 := by
    intro t ht
    show (t.getReg .x1 &&& ~~~1#64) = _
    rw [ht .x1 (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hs.link
  by_cases hgate : GateOk d
  swap
  · -- the gate rejects
    have hdc : decide ((d.extractLsb' 39 32).toNat < Image.TAU) = false := by
      unfold GateOk at hgate; simpa using hgate
    rw [hdc, if_neg (by decide), show B.entry + 40 + signExtend13 84 = B.entry + 124 by
      rw [BitVec.add_assoc]; rfl] at r₆
    obtain ⟨s₇, st₇, pc₇, a0₇, rg₇, mm₇⟩ := B.no (s₅.setPC (B.entry + 124)) rfl
    have r₇ := r₆.trans (Reaches.of_steps (H := H) st₇)
    have r₈ := r₇.trans (Reaches.of_steps (H := H)
      (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret s₇ pc₇)))
    have rg7 : RegsPreserved s s₇ clobbers := fun r hr => by
      rw [rg₇ r (fun e => hr (by subst e; decide))]; exact rg05 r hr
    refine ⟨_, r₈.of_eq ?_ ?_ rfl, hlink s₇ rg7, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show _ = steps d; simp [steps, hgate]
    · show _ = steps d; simp [steps, hgate]
    · show s₇.getReg .x10 = _
      rw [a0₇, if_neg]
      rw [admissible_iff]; exact fun h => hgate h.1
    · show s₇.getMem _ = _; rw [mm₇]; exact hidx
    · intro j hj; rw [← hdef] at hj; simp [reached, hgate] at hj
    · intro j hj; rw [← hdef] at hj; simp [reached, hgate] at hj
    · intro a ha; show s₇.getMem a = _; rw [mm₇]; exact F₅ a ha
    · intro r hr; show s₇.getReg r = _; exact rg7 r hr
  · -- the gate passes: the tree loop
    have hdc : decide ((d.extractLsb' 39 32).toNat < Image.TAU) = true := by
      unfold GateOk at hgate; simpa using hgate
    rw [hdc, if_pos rfl, show B.entry + 40 + 4 = B.entry + 44 by rw [BitVec.add_assoc]; rfl] at r₆
    obtain ⟨s₇, st₇, pc₇, x18₇, x19₇, rg₇, mm₇⟩ := B.init (s₅.setPC (B.entry + 44)) rfl
    have r₇ := r₆.trans (Reaches.of_steps (H := H) st₇)
    have hmid0 : Mid s 0 s₇ := by
      refine ⟨fun r hr => ?_, fun a ha => ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rw [rg₇ r (fun e => hr (by subst e; decide)) (fun e => hr (by subst e; decide))]
        exact rg05 r hr
      · rw [mm₇]; exact F₅ a ha
      · rw [mm₇]; exact hidx
    have hhead0 : Head B s 0 s₇ := ⟨pc₇, by omega, x18₇, x19₇⟩
    obtain ⟨t, k, c, qs, rl, ⟨hqs, hck, i, hi4, hmid, hcase⟩, hdone⟩ :=
      Reaches.loop (H := H) (image := image) (Inv B s) (fun t => t.pc ≠ B.entry + 52)
        (fun t => if t.pc = B.entry + 52 then 40 - (t.getReg .x18).toNat else 0)
        (s := s₇) ⟨rfl, rfl, 0, by omega, hmid0, Or.inl ⟨hhead0, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
        (by
          intro t k c qs _ ⟨hqs, hck, i, hi4, hmid, hcase⟩ hnd
          have hpc52 : t.pc = B.entry + 52 := not_not.mp hnd
          rcases hcase with ⟨hh, hk, hok⟩ | ⟨hp, -⟩ | ⟨hp, -⟩
          rotate_left
          · exact absurd (hp.symm.trans hpc52) (ne52_116 _)
          · exact absurd (hp.symm.trans hpc52) (ne52_124 _)
          obtain ⟨v, k', rv, hmv, hres⟩ := iteration B H s hs i t hh hmid
          have hμt : (if t.pc = B.entry + 52 then 40 - (t.getReg .x18).toNat else 0) = 40 - 8 * i := by
            rw [if_pos hpc52, hh.s2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hh.lt; omega)]
          refine ⟨v, k', k', [], rv, ⟨by rw [hqs]; rfl, by rw [hck], i + 1, ?_, hmv, ?_⟩, ?_⟩
          · have := hh.lt; omega
          · rcases hres with ⟨hok', hk', (⟨hlt, hh'⟩ | ⟨heq, hpv⟩)⟩ | ⟨hbad, hk', hpv⟩
            · exact Or.inl ⟨hh', by omega, fun j hj => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
                · exact hok j h
                · exact h ▸ hok'⟩
            · exact Or.inr (Or.inl ⟨hpv, heq, by have := hh.lt; omega, fun j hj => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp (heq ▸ hj) with h | h
                · exact hok j h
                · exact h ▸ hok'⟩)
            · exact Or.inr (Or.inr ⟨hpv, by omega, by simp only [Nat.add_sub_cancel]; omega,
                by simpa using hok, by simpa using hbad⟩)
          · rw [hμt]
            rcases hres with ⟨-, -, (⟨hlt, hh'⟩ | ⟨-, hpv⟩)⟩ | ⟨-, -, hpv⟩
            · rw [if_pos hh'.pc, hh'.s2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have := hh.lt; omega
            · rw [if_neg (by rw [hpv]; exact ne52_116 _)]; have := hh.lt; omega
            · rw [if_neg (by rw [hpv]; exact ne52_124 _)]; have := hh.lt; omega)
    subst hqs hck
    have rprefix := r₇.trans rl
    have hregsT : RegsPreserved s t clobbers := hmid.regs
    rcases hcase with ⟨hh, -⟩ | ⟨hp, hi, hk, hok⟩ | ⟨hp, hi0, hk, hok, hbad⟩
    · exact absurd hh.pc hdone
    · -- admissible
      subst hi
      have hfb : firstBad d = 4 := firstBad_of d 4 le_rfl hok (by omega)
      obtain ⟨t₂, stt, pct, a0t, rgt, mmt⟩ := B.yes t hp
      have r₈ := (rprefix.trans (Reaches.of_steps (H := H) stt)).trans (Reaches.of_steps (H := H)
        (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret t₂ pct)))
      have rgT : RegsPreserved s t₂ clobbers := fun r hr => by
        rw [rgt r (fun e => hr (by subst e; decide))]; exact hregsT r hr
      refine ⟨_, r₈.of_eq ?_ ?_ rfl, hlink t₂ rgT, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show _ = steps d; simp [steps, hgate, hfb, hk]
      · show _ = steps d; simp [steps, hgate, hfb, hk]
      · show t₂.getReg .x10 = _
        rw [a0t, if_pos ((admissible_iff d).2 ⟨hgate, hfb⟩)]
      · show t₂.getMem _ = _; rw [mmt]; exact hmid.idx
      · intro j _; show t₂.getMem _ = _; rw [mmt, childN_eq]; exact (hmid.trees j j.isLt).1
      · intro j _; show t₂.getMem _ = _; rw [mmt, rankN_eq]; exact (hmid.trees j j.isLt).2
      · intro a ha; show t₂.getMem a = _; rw [mmt]; exact hmid.frame a ha
      · intro r hr; exact rgT r hr
    · -- tree i - 1 rejects
      have hfb : firstBad d = i - 1 := firstBad_of d (i - 1) (by omega) hok (fun _ => hbad)
      obtain ⟨t₂, stt, pct, a0t, rgt, mmt⟩ := B.no t hp
      have r₈ := (rprefix.trans (Reaches.of_steps (H := H) stt)).trans (Reaches.of_steps (H := H)
        (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret t₂ pct)))
      have rgT : RegsPreserved s t₂ clobbers := fun r hr => by
        rw [rgt r (fun e => hr (by subst e; decide))]; exact hregsT r hr
      have hreach : reached d = i := by simp only [reached, hgate, if_true, hfb]; omega
      refine ⟨_, r₈.of_eq ?_ ?_ rfl, hlink t₂ rgT, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show _ = steps d; simp only [steps, hgate, if_true, hfb, show i - 1 < 4 by omega, hk]; omega
      · show _ = steps d; simp only [steps, hgate, if_true, hfb, show i - 1 < 4 by omega, hk]; omega
      · show t₂.getReg .x10 = _
        rw [a0t, if_neg (fun h => by have := ((admissible_iff d).1 h).2; omega)]
      · show t₂.getMem _ = _; rw [mmt]; exact hmid.idx
      · intro j hj; show t₂.getMem _ = _; rw [hreach] at hj; rw [mmt, childN_eq]; exact (hmid.trees j hj).1
      · intro j hj; show t₂.getMem _ = _; rw [hreach] at hj; rw [mmt, rankN_eq]; exact (hmid.trees j hj).2
      · intro a ha; show t₂.getMem a = _; rw [mmt]; exact hmid.frame a ha
      · intro r hr; exact rgT r hr

end ShrincsGolfCandidate.BigRung.M.Dig.ADMIT

#print axioms ShrincsGolfCandidate.BigRung.M.Dig.ADMIT.contract
