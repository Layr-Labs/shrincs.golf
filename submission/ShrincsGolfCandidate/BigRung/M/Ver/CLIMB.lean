/-
M.Ver.CLIMB (VERIFY-M). The authentication-path climb CLIMB of the verify image (CONTRACTS.md 5, level gp;
36 instructions, link gp). Code (offsets from the entry):

    +0  mv s6..s11, a0..a5        +24 li a7, 1
    +28 loop: bltu s8, a7, end    +32 andi t1, s7, 1    +36 beqz t1, even
    +40 odd:  NB+24 := NB+8 (4)   +56 NB+8 := [s11] ; j hash ... (falls into hash)
    +76 even: NB+24 := [s11] (4)
    +92 hash: s7 >>= 1; NB[0] := (a7 << s9 | s7 << s10) | s6; s11 += 16; HN(NB, 64)   +132 a7 += 1; j loop
    +140 end: jalr zero, 0(gp)

Contract (`contract`): for a node word function `nw` and a path `P` that the caller identifies with the
machine's word computation (`Pre.words`) and the path slots in memory (`Pre.path`), CLIMB asks exactly the
inputs of `Spec.climb nw pos P 0 node h` (node = NB[8..23] on entry, `pos = a1`, `h = a2`) and leaves its
value in NB[8..23]; it writes nothing outside NB[0..39]. Costs are exact: per height 28 steps / 157 cycles on
an odd position bit, 23 / 152 on an even one, plus 9 / 9.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.HN
import ShrincsGolfCandidate.BigRung.M.Lib.Frames
import ShrincsGolfCandidate.BigRung.Spec.Trees

namespace ShrincsGolfCandidate.BigRung.M.Ver.CLIMB

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Base
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region NB read128)


/-- The node word the code forms at height `e` for the node index `y`: `(e << se | y << sy) | base`. -/
def word (b se sy : Word) (e y : ℕ) : Word :=
  BinOp.eval .or (BinOp.eval .or (BinOp.eval .sll (BitVec.ofNat 64 e) se)
    (BinOp.eval .sll (BitVec.ofNat 64 y) sy)) b

/-- The word the code stores at NB[0] (from the head-of-iteration registers a7, s6, s7, s9, s10). -/
def cword (s : MachineState) : Word :=
  BinOp.eval .or (BinOp.eval .or (BinOp.eval .sll (s.getReg .x17) (s.getReg .x25))
    (BinOp.eval .sll (BinOp.eval .srl (s.getReg .x23) 1) (s.getReg .x26))) (s.getReg .x22)

/-- The memory obligations of the two path loads (`ld [s11]`, `ld [s11 + 8]`). -/
def Obl (s : MachineState) : Prop :=
  accessValid (s.getReg .x27 + 8) 8 = true ∧ accessValid (s.getReg .x27 + 0) 8 = true

/-- The path equations of CLIMB (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  hn : Lib.HN.Blocks image
  init : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 7 7 t ∧ t.pc = entry + 28 ∧
    t.getReg .x22 = s.getReg .x10 ∧ t.getReg .x23 = s.getReg .x11 ∧ t.getReg .x24 = s.getReg .x12 ∧
    t.getReg .x25 = s.getReg .x13 ∧ t.getReg .x26 = s.getReg .x14 ∧ t.getReg .x27 = s.getReg .x15 ∧
    t.getReg .x17 = 1 ∧ RegsPreserved s t [.x17, .x22, .x23, .x24, .x25, .x26, .x27] ∧
    ∀ a, t.getMem a = s.getMem a
  head : ∀ s : MachineState, s.pc = entry + 28 → fetch image s = some (.base (.BLTU .x24 .x17 0x70))
  test : ∀ s : MachineState, s.pc = entry + 32 → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 36 ∧
    t.getReg .x6 = BinOp.eval .and (s.getReg .x23) 1 ∧ RegsPreserved s t [.x6] ∧ ∀ a, t.getMem a = s.getMem a
  par : ∀ s : MachineState, s.pc = entry + 36 → fetch image s = some (.base (.BEQ .x6 .x0 0x28))
  odd : ∀ s : MachineState, s.pc = entry + 40 → ∃ t, Steps image s 4 4 t ∧ t.pc = entry + 56 ∧
    RegsPreserved s t [.x7, .x28] ∧
    ∀ a, t.getMem a = if a = 224 then s.getMem 208 else if a = 216 then s.getMem 200 else s.getMem a
  oddLoad : ∀ s : MachineState, s.pc = entry + 56 → Obl s → ∃ t, Steps image s 15 15 t ∧ t.pc = hn.entry ∧
    t.getReg .x10 = 192 ∧ t.getReg .x11 = 64 ∧ t.getReg .x31 = entry + 132 ∧
    t.getReg .x23 = BinOp.eval .srl (s.getReg .x23) 1 ∧ t.getReg .x27 = s.getReg .x27 + 16 ∧
    RegsPreserved s t [.x6, .x7, .x10, .x11, .x23, .x27, .x28, .x31] ∧
    ∀ a, t.getMem a = if a = 192 then cword s
      else if a = 208 then s.getMem (s.getReg .x27 + 8)
      else if a = 200 then s.getMem (s.getReg .x27) else s.getMem a
  even : ∀ s : MachineState, s.pc = entry + 76 → Obl s → ∃ t, Steps image s 14 14 t ∧ t.pc = hn.entry ∧
    t.getReg .x10 = 192 ∧ t.getReg .x11 = 64 ∧ t.getReg .x31 = entry + 132 ∧
    t.getReg .x23 = BinOp.eval .srl (s.getReg .x23) 1 ∧ t.getReg .x27 = s.getReg .x27 + 16 ∧
    RegsPreserved s t [.x6, .x7, .x10, .x11, .x23, .x27, .x28, .x31] ∧
    ∀ a, t.getMem a = if a = 192 then cword s
      else if a = 224 then s.getMem (s.getReg .x27 + 8)
      else if a = 216 then s.getMem (s.getReg .x27) else s.getMem a
  back : ∀ s : MachineState, s.pc = entry + 132 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 28 ∧
    t.getReg .x17 = s.getReg .x17 + 1 ∧ RegsPreserved s t [.x17] ∧ ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 140 → fetch image s = some (.base (.JALR .x0 .x3 0))
  pcExit : entry + 28 + 0x70 = entry + 140
  pcBody : entry + 28 + 4 = entry + 32
  pcEven : entry + 36 + 0x28 = entry + 76
  pcOdd : entry + 36 + 4 = entry + 40
  link_even : (entry + 132).toNat % 2 = 0

/-! ### Generic facts -/

theorem regs_mono {s t : MachineState} {l l' : List Reg} (h : RegsPreserved s t l) (hl : ∀ r ∈ l, r ∈ l') :
    RegsPreserved s t l' := fun r hr => h r (fun hm => hr (hl r hm))

/-- A node input read from the buffer words. -/
theorem node_words (w a0 a1 b0 b1 : Word) :
    queryOfWords 0 [w, a0, a1, b0, b1, 0, 0, 0] = Spec.nodeQuery w.toNat (a1 ++ a0) (b1 ++ b0) := by
  simp only [queryOfWords, Spec.nodeQuery, Spec.leQuery]
  congr 1
  simp only [wordsToNat, Lib.toNat_append_add, Lib.toNat_zero']
  ring_nf

theorem and_one (n : ℕ) : BinOp.eval .and (BitVec.ofNat 64 n) 1 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.eval, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 64), Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64)]

theorem srl_one (n : ℕ) (hn : n < 2 ^ 64) :
    BinOp.eval .srl (BitVec.ofNat 64 n) 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [show (1 : Word).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow, pow_one,
    Nat.mod_eq_of_lt (by omega)]

/-! ### The contract -/

def pos (s : MachineState) : ℕ := (s.getReg .x11).toNat
def hgt (s : MachineState) : ℕ := (s.getReg .x12).toNat
/-- Address of path node `e`. -/
def pathAddr (s : MachineState) (e : ℕ) : Word := s.getReg .x15 + BitVec.ofNat 64 (16 * e)

/-- The input of height `e` of `Spec.climb` (the sibling on the left iff bit `e` of the position is set). -/
def query (nw : ℕ → ℕ → ℕ) (pos : ℕ) (P : List (BitVec 128)) (e : ℕ) (node : BitVec 128) : Query :=
  if pos / 2 ^ e % 2 = 1 then Spec.nodeQuery (nw (e + 1) (pos / 2 ^ (e + 1))) (P.getD e 0) node
  else Spec.nodeQuery (nw (e + 1) (pos / 2 ^ (e + 1))) node (P.getD e 0)

theorem climb_succ (nw : ℕ → ℕ → ℕ) (pos : ℕ) (P : List (BitVec 128)) (e : ℕ) (node : BitVec 128) (n : ℕ) :
    Spec.climb nw pos P e node (n + 1) =
      Spec.ask (query nw pos P e node) >>= fun a => Spec.climb nw pos P (e + 1) (Spec.T128 a) n := rfl

/-- What the caller provides: a height at most 32, the node words, the path in memory at an 8-aligned
address past NB, the zero tail of NB, an even return address. -/
structure Pre (nw : ℕ → ℕ → ℕ) (P : List (BitVec 128)) (s : MachineState) : Prop where
  height : hgt s ≤ 32
  words : ∀ e, 1 ≤ e → e ≤ hgt s →
    (word (s.getReg .x10) (s.getReg .x13) (s.getReg .x14) e (pos s / 2 ^ e)).toNat = nw e (pos s / 2 ^ e)
  align : (s.getReg .x15).toNat % 8 = 0
  lo : 256 ≤ (s.getReg .x15).toNat
  hi : (s.getReg .x15).toNat + 16 * hgt s ≤ MEMORY_BYTES
  path : ∀ e, e < hgt s → read128 s (pathAddr s e) = P.getD e 0
  z0 : s.getMem 232 = 0
  z1 : s.getMem 240 = 0
  z2 : s.getMem 248 = 0
  link : (s.getReg .x3).toNat % 2 = 0

def iterSteps (pos e : ℕ) : ℕ := if pos / 2 ^ e % 2 = 1 then 28 else 23
def iterCycles (pos e : ℕ) : ℕ := if pos / 2 ^ e % 2 = 1 then 157 else 152

def steps (s : MachineState) : ℕ := 9 + ∑ e ∈ Finset.range (hgt s), iterSteps (pos s) e
def cycles (s : MachineState) : ℕ := 9 + ∑ e ∈ Finset.range (hgt s), iterCycles (pos s) e

/-- The registers CLIMB may change. -/
def clobbers : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x17, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x31]

structure Post (H : Hash) (nw : ℕ → ℕ → ℕ) (P : List (BitVec 128)) (s t : MachineState) : Prop where
  node : read128 t 0xc8 = Spec.eval H (Spec.climb nw (pos s) P 0 (read128 s 0xc8) (hgt s))
  frame : Frame s t (NB.sub 0 40)
  regs : RegsPreserved s t clobbers

section
variable {image : Image} (B : Blocks image)

structure Head (s : MachineState) (i : ℕ) (t : MachineState) : Prop where
  pc : t.pc = B.entry + 28
  e : t.getReg .x17 = BitVec.ofNat 64 (i + 1)
  base : t.getReg .x22 = s.getReg .x10
  idx : t.getReg .x23 = BitVec.ofNat 64 (pos s / 2 ^ i)
  h : t.getReg .x24 = s.getReg .x12
  se : t.getReg .x25 = s.getReg .x13
  sy : t.getReg .x26 = s.getReg .x14
  path : t.getReg .x27 = pathAddr s i

theorem pathAddr_toNat {nw P} {s : MachineState} (hs : Pre nw P s) {i : ℕ} (hi : i ≤ hgt s) :
    (pathAddr s i).toNat = (s.getReg .x15).toNat + 16 * i := by
  have := hs.hi; simp only [MEMORY_BYTES] at this
  rw [pathAddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * i < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem pathAddr_succ (s : MachineState) (i : ℕ) : pathAddr s (i + 1) = pathAddr s i + 16 := by
  rw [pathAddr, pathAddr, show 16 * (i + 1) = 16 * i + 16 by ring, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem ne_lit {a : Word} {n : ℕ} (h : a.toNat ≠ n) (hn : n < 2 ^ 64) : a ≠ BitVec.ofNat 64 n := by
  intro e; apply h; rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- One iteration from the loop head back to the loop head. -/
theorem iteration (H : Hash) (nw : ℕ → ℕ → ℕ) (P : List (BitVec 128)) (s : MachineState) (hs : Pre nw P s)
    (i : ℕ) (hi : i < hgt s) (t : MachineState) (ht : Head B s i t) (hfr : Frame s t (NB.sub 0 40)) :
    ∃ u, Reaches H image t u (iterSteps (pos s) i) (iterCycles (pos s) i)
        [query nw (pos s) P i (read128 t 0xc8)] ∧ Head B s (i + 1) u ∧
      read128 u 0xc8 = Spec.T128 (H (query nw (pos s) P i (read128 t 0xc8))) ∧ Frame t u (NB.sub 0 40) ∧
      RegsPreserved t u clobbers := by
  have hh := hs.height
  have hposlt : pos s < 2 ^ 64 := (s.getReg .x11).isLt
  have hpd : pos s / 2 ^ i < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hposlt
  -- head: no exit
  have r₁ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.head t ht.pc)
    (show classify (.base (.BLTU .x24 .x17 0x70)) = some (.branch .ltu .x24 .x17 112) from rfl) rfl)
  have hc₁ : CmpOp.eval .ltu (t.getReg .x24) (t.getReg .x17) = false := by
    rw [ht.h, ht.e]
    simp only [CmpOp.eval, BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, not_lt]
    rw [Nat.mod_eq_of_lt (by omega)]; unfold hgt at hi; omega
  rw [hc₁, if_neg (by simp), ht.pc, B.pcBody] at r₁
  obtain ⟨t₂, hst₂, hpc₂, h6, hreg₂, hmem₂⟩ := B.test (t.setPC (B.entry + 32)) rfl
  have r₂ := Reaches.of_steps (H := H) hst₂
  have hreg₂' : ∀ r, r ≠ .x6 → t₂.getReg r = t.getReg r := fun r hr => by
    rw [hreg₂ r (by simp [hr])]; rfl
  have r₃ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.par t₂ hpc₂)
    (show classify (.base (.BEQ .x6 .x0 0x28)) = some (.branch .eq .x6 .x0 40) from rfl) rfl)
  rw [hpc₂, h6, show (t.setPC (B.entry + 32)).getReg .x23 = t.getReg .x23 from rfl, ht.idx, and_one,
    show t₂.getReg .x0 = 0 from rfl] at r₃
  -- registers at the start of the load block equal those at the head (but t1)
  set w := cword t with hw
  have hw' : w = word (s.getReg .x10) (s.getReg .x13) (s.getReg .x14) (i + 1) (pos s / 2 ^ (i + 1)) := by
    rw [hw, cword, ht.e, ht.idx, ht.se, ht.sy, ht.base, srl_one _ hpd, Nat.div_div_eq_div_mul, ← pow_succ]
    rfl
  have hwn : w.toNat = nw (i + 1) (pos s / 2 ^ (i + 1)) := by rw [hw']; exact hs.words _ (by omega) (by omega)
  have hpa := pathAddr_toNat hs (Nat.le_of_lt hi)
  have hlo := hs.lo
  have hhi := hs.hi
  simp only [MEMORY_BYTES] at hhi
  have h8n : (8 : Word).toNat = 8 := rfl
  have h0n : (0 : Word).toNat = 0 := rfl
  have hobl : ∀ v : MachineState, v.getReg .x27 = pathAddr s i → Obl v := by
    intro v hv
    rw [Obl, hv]
    have := hs.align
    constructor <;> simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
      BitVec.toNat_add, hpa, h8n, h0n] <;> omega
  have hnb : ∀ a : Word, 256 ≤ a.toNat → ¬ (NB.sub 0 40).contains a := by
    intro a ha hc; simp [Region.contains, Region.sub, NB] at hc; omega
  have hpath := hs.path i hi
  rw [ShrincsGolfCandidate.BigRung.Rv.read128] at hpath
  have hp0 : t.getMem (pathAddr s i) = s.getMem (pathAddr s i) := hfr _ (hnb _ (by omega))
  have hp8 : t.getMem (pathAddr s i + 8) = s.getMem (pathAddr s i + 8) := hfr _ (hnb _ (by
    rw [BitVec.toNat_add, hpa, h8n]; omega))
  have hz : ∀ a : Word, 232 ≤ a.toNat → t.getMem a = s.getMem a := fun a ha => hfr _ (by
    intro hc; simp [Region.contains, Region.sub, NB] at hc; omega)
  -- the state at the HN entry
  obtain ⟨t₅, r₅, hpc₅, h10, h11, h31, h23, h27, hreg₅, hm192, hL, hR, hfr₅⟩ :
      ∃ t₅, Reaches H image t t₅ (iterSteps (pos s) i - 6) (iterSteps (pos s) i - 6) [] ∧
        t₅.pc = B.hn.entry ∧ t₅.getReg .x10 = 192 ∧ t₅.getReg .x11 = 64 ∧ t₅.getReg .x31 = B.entry + 132 ∧
        t₅.getReg .x23 = BitVec.ofNat 64 (pos s / 2 ^ (i + 1)) ∧ t₅.getReg .x27 = pathAddr s (i + 1) ∧
        RegsPreserved t t₅ [.x6, .x7, .x10, .x11, .x23, .x27, .x28, .x31] ∧ t₅.getMem 192 = w ∧
        (read128 t₅ 0xc8 = if pos s / 2 ^ i % 2 = 1 then P.getD i 0 else read128 t 0xc8) ∧
        (read128 t₅ 0xd8 = if pos s / 2 ^ i % 2 = 1 then read128 t 0xc8 else P.getD i 0) ∧
        Frame t t₅ (NB.sub 0 40) := by
    rcases Nat.mod_two_eq_zero_or_one (pos s / 2 ^ i) with hb | hb
    · -- even
      rw [hb, if_pos (by decide)] at r₃
      have hpc₃ : (t₂.setPC (B.entry + 36 + 40)).pc = B.entry + 76 := by
        rw [← B.pcEven]; rfl
      have h27 : (t₂.setPC (B.entry + 36 + 40)).getReg .x27 = pathAddr s i := by
        show t₂.getReg .x27 = _; rw [hreg₂' _ (by decide)]; exact ht.path
      obtain ⟨t₅, hst₅, hpc₅, h10, h11, h31, h23, h27', hreg₅, hmem₅⟩ := B.even _ hpc₃ (hobl _ h27)
      have r₅ := Reaches.of_steps (H := H) hst₅
      have hregs : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x23, .x27, .x28, .x31] →
          t₅.getReg r = t.getReg r := fun r hr => by
        rw [hreg₅ r hr]; exact hreg₂' r (fun e => hr (by simp [e]))
      have hmem : ∀ a, t₂.getMem a = t.getMem a := fun a => by rw [hmem₂]; rfl
      refine ⟨t₅, ((r₁.trans r₂).trans r₃).trans r₅ |>.of_eq (by simp [iterSteps, hb]) (by simp [iterSteps, hb]) rfl,
        hpc₅, h10, h11, h31, ?_, ?_, hregs, ?_, ?_, ?_, ?_⟩
      · rw [h23]; show BinOp.eval .srl (t₂.getReg .x23) 1 = _
        rw [hreg₂' _ (by decide), ht.idx, srl_one _ hpd, Nat.div_div_eq_div_mul, ← pow_succ]
      · rw [h27', h27, pathAddr_succ]
      · rw [hmem₅, if_pos rfl, hw]
        simp only [cword, h27, show (t₂.setPC (B.entry + 36 + 40)).getReg = t₂.getReg from rfl]
        rw [hreg₂' _ (by decide), hreg₂' _ (by decide), hreg₂' _ (by decide), hreg₂' _ (by decide),
          hreg₂' _ (by decide)]
      · simp only [hb, show ¬ (0 = 1) from by decide, if_false, ShrincsGolfCandidate.BigRung.Rv.read128]
        rw [hmem₅, hmem₅]
        simp only [show (0xc8 : Word) + 8 = 0xd0 from rfl]
        simp (config := { decide := true }) only [ite_true, ite_false, if_true, if_false]
        rw [show (t₂.setPC (B.entry + 36 + 40)).getMem = t₂.getMem from rfl, hmem, hmem]
      · simp only [hb, show ¬ (0 = 1) from by decide, if_false, ShrincsGolfCandidate.BigRung.Rv.read128]
        rw [hmem₅, hmem₅]
        simp only [show (0xd8 : Word) + 8 = 0xe0 from rfl]
        simp (config := { decide := true }) only [ite_true, ite_false, if_true, if_false]
        rw [h27]
        rw [show (t₂.setPC (B.entry + 36 + 40)).getMem = t₂.getMem from rfl, hmem, hmem, hp0, hp8]
        exact hpath
      · intro a ha
        rw [hmem₅]
        have h192 : a ≠ 192 := fun e => ha (by subst e; decide)
        have h224 : a ≠ 224 := fun e => ha (by subst e; decide)
        have h216 : a ≠ 216 := fun e => ha (by subst e; decide)
        rw [if_neg h192, if_neg h224, if_neg h216]; exact hmem a
    · -- odd
      rw [hb, if_neg (by decide)] at r₃
      have hpc₃ : (t₂.setPC (B.entry + 36 + 4)).pc = B.entry + 40 := by
        rw [← B.pcOdd]; rfl
      obtain ⟨t₄, hst₄, hpc₄, hreg₄, hmem₄⟩ := B.odd _ hpc₃
      have r₄ := Reaches.of_steps (H := H) hst₄
      have hreg₄' : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → t₄.getReg r = t.getReg r := fun r h6 h7 h28 => by
        rw [hreg₄ r (by simp [h7, h28])]; exact hreg₂' r h6
      have h27 : t₄.getReg .x27 = pathAddr s i := by rw [hreg₄' _ (by decide) (by decide) (by decide)]; exact ht.path
      obtain ⟨t₅, hst₅, hpc₅, h10, h11, h31, h23, h27', hreg₅, hmem₅⟩ := B.oddLoad _ hpc₄ (hobl _ h27)
      have r₅ := Reaches.of_steps (H := H) hst₅
      have hregs : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x23, .x27, .x28, .x31] →
          t₅.getReg r = t.getReg r := fun r hr => by
        rw [hreg₅ r hr]; exact hreg₄' r (fun e => hr (by simp [e])) (fun e => hr (by simp [e]))
          (fun e => hr (by simp [e]))
      have hmem : ∀ a, t₂.getMem a = t.getMem a := fun a => by rw [hmem₂]; rfl
      have hm4 : ∀ a, t₄.getMem a = if a = 224 then t.getMem 208 else if a = 216 then t.getMem 200
          else t.getMem a := fun a => by
        rw [hmem₄]; simp only [show (t₂.setPC (B.entry + 36 + 4)).getMem = t₂.getMem from rfl, hmem]
      refine ⟨t₅, (((r₁.trans r₂).trans r₃).trans r₄).trans r₅ |>.of_eq (by simp [iterSteps, hb])
        (by simp [iterSteps, hb]) rfl, hpc₅, h10, h11, h31, ?_, ?_, hregs, ?_, ?_, ?_, ?_⟩
      · rw [h23, hreg₄' _ (by decide) (by decide) (by decide), ht.idx, srl_one _ hpd, Nat.div_div_eq_div_mul,
          ← pow_succ]
      · rw [h27', h27, pathAddr_succ]
      · rw [hmem₅, if_pos rfl, hw]
        simp only [cword]
        rw [hreg₄' _ (by decide) (by decide) (by decide), hreg₄' _ (by decide) (by decide) (by decide),
          hreg₄' _ (by decide) (by decide) (by decide), hreg₄' _ (by decide) (by decide) (by decide),
          hreg₄' _ (by decide) (by decide) (by decide)]
      · simp only [hb, if_true, ShrincsGolfCandidate.BigRung.Rv.read128]
        rw [hmem₅, hmem₅]
        simp only [show (0xc8 : Word) + 8 = 0xd0 from rfl]
        simp (config := { decide := true }) only [ite_true, ite_false, if_true, if_false]
        rw [h27, hm4, hm4]
        have hn224 : pathAddr s i ≠ 224 := ne_lit (n := 224) (by omega) (by norm_num)
        have hn216 : pathAddr s i ≠ 216 := ne_lit (n := 216) (by omega) (by norm_num)
        have h8 : (pathAddr s i + 8).toNat = (s.getReg .x15).toNat + 16 * i + 8 := by
          rw [BitVec.toNat_add, hpa, h8n]; omega
        have hn224' : pathAddr s i + 8 ≠ 224 := ne_lit (n := 224) (by omega) (by norm_num)
        have hn216' : pathAddr s i + 8 ≠ 216 := ne_lit (n := 216) (by omega) (by norm_num)
        rw [if_neg hn224, if_neg hn216, if_neg hn224', if_neg hn216', hp0, hp8]
        exact hpath
      · simp only [hb, if_true, ShrincsGolfCandidate.BigRung.Rv.read128]
        rw [hmem₅, hmem₅]
        simp only [show (0xd8 : Word) + 8 = 0xe0 from rfl]
        simp (config := { decide := true }) only [ite_true, ite_false, if_true, if_false]
        rw [hm4, hm4]
        simp (config := { decide := true }) only [ite_true, ite_false, if_true, if_false]
        rfl
      · intro a ha
        rw [hmem₅]
        have h192 : a ≠ 192 := fun e => ha (by subst e; decide)
        have h208 : a ≠ 208 := fun e => ha (by subst e; decide)
        have h200 : a ≠ 200 := fun e => ha (by subst e; decide)
        have h224 : a ≠ 224 := fun e => ha (by subst e; decide)
        have h216 : a ≠ 216 := fun e => ha (by subst e; decide)
        rw [if_neg h192, if_neg h208, if_neg h200, hm4, if_neg h224, if_neg h216]
  -- HN
  have hpre : Lib.HN.Pre t₅ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [h10, h11, h31] <;> first | decide | exact B.link_even
  obtain ⟨t₆, r₆, hpc₆, hpost⟩ := (Lib.HN.contract B.hn H).call r₅ hpc₅ hpre
  have hb0 : Lib.HN.blocks t₅ = 0 := by simp [Lib.HN.blocks, h11]
  have hq : Lib.HN.query t₅ = query nw (pos s) P i (read128 t 0xc8) := by
    have hz0 : t₅.getMem 232 = 0 := by
      rw [hfr₅ _ (by decide), hz _ (by decide)]; exact hs.z0
    have hz1 : t₅.getMem 240 = 0 := by
      rw [hfr₅ _ (by decide), hz _ (by decide)]; exact hs.z1
    have hz2 : t₅.getMem 248 = 0 := by
      rw [hfr₅ _ (by decide), hz _ (by decide)]; exact hs.z2
    rw [Lib.HN.query, hb0, h10]
    change queryOfWords 0 [t₅.getMem 192, t₅.getMem 200, t₅.getMem 208, t₅.getMem 216, t₅.getMem 224,
      t₅.getMem 232, t₅.getMem 240, t₅.getMem 248] = _
    rw [hz0, hz1, hz2, node_words, hm192, hwn]
    have e1 : t₅.getMem 208 ++ t₅.getMem 200 = read128 t₅ 0xc8 := rfl
    have e2 : t₅.getMem 224 ++ t₅.getMem 216 = read128 t₅ 0xd8 := rfl
    rw [e1, e2, hL, hR, query]
    split <;> rfl
  rw [h31] at hpc₆
  obtain ⟨u, hst₇, hpc₇, h17, hreg₇, hmem₇⟩ := B.back t₆ hpc₆
  have r₇ := Reaches.of_steps (H := H) hst₇
  have hreg₆ : ∀ r, r ∉ [.x5, .x12] → t₆.getReg r = t₅.getReg r := hpost.regs
  have hu : ∀ r, r ∉ clobbers → u.getReg r = t.getReg r := by
    intro r hr
    cases r <;> first | exact absurd (by decide) hr |
      rw [hreg₇ _ (by decide), hreg₆ _ (by decide), hreg₅ _ (by decide)]
  have hu' : ∀ r, r ≠ .x17 → r ∉ [.x5, .x12] → u.getReg r = t₅.getReg r := fun r h1 h2 => by
    rw [hreg₇ r (by simp [h1]), hreg₆ r h2]
  have hregs' : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x23, .x27, .x28, .x31] → t₅.getReg r = t.getReg r := hreg₅
  refine ⟨u, (r₆.trans r₇).of_eq ?_ ?_ ?_, ⟨hpc₇, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hu⟩
  · simp only [iterSteps]; split <;> rfl
  · simp only [iterSteps, iterCycles, hb0]; split <;> rfl
  · rw [hq]; rfl
  · rw [h17, hreg₆ _ (by decide), hregs' .x17 (by decide), ht.e]; exact (BitVec.ofNat_add (n := 64) (i + 1) 1).symm
  · rw [hu' _ (by decide) (by decide), hregs' .x22 (by decide), ht.base]
  · rw [hu' _ (by decide) (by decide), h23]
  · rw [hu' _ (by decide) (by decide), hregs' .x24 (by decide), ht.h]
  · rw [hu' _ (by decide) (by decide), hregs' .x25 (by decide), ht.se]
  · rw [hu' _ (by decide) (by decide), hregs' .x26 (by decide), ht.sy]
  · rw [hu' _ (by decide) (by decide), h27]
  · have : read128 u 0xc8 = read128 t₆ 0xc8 := by
      simp only [ShrincsGolfCandidate.BigRung.Rv.read128, hmem₇]
    rw [this, hpost.node, hq]; rfl
  · intro a ha
    rw [hmem₇, hpost.frame a (fun h => ha (Region.contains_of_subset (by decide) h)), hfr₅ a ha]


/-- The loop invariant at the head: `i` heights done, costs and trace accumulated, the remaining climb from
the current node gives the whole climb. -/
def Inv (H : Hash) (nw : ℕ → ℕ → ℕ) (P : List (BitVec 128)) (s t : MachineState) (k c : ℕ)
    (qs : List Query) : Prop :=
  ∃ i, i ≤ hgt s ∧ Head B s i t ∧ k = ∑ e ∈ Finset.range i, iterSteps (pos s) e ∧
    c = ∑ e ∈ Finset.range i, iterCycles (pos s) e ∧
    qs ++ Spec.qtrace H (Spec.climb nw (pos s) P i (read128 t 0xc8) (hgt s - i)) =
      Spec.qtrace H (Spec.climb nw (pos s) P 0 (read128 s 0xc8) (hgt s)) ∧
    Spec.eval H (Spec.climb nw (pos s) P i (read128 t 0xc8) (hgt s - i)) =
      Spec.eval H (Spec.climb nw (pos s) P 0 (read128 s 0xc8) (hgt s)) ∧
    Frame s t (NB.sub 0 40) ∧ RegsPreserved s t clobbers

/-- **CLIMB**: the inputs of `Spec.climb` in order, its value in NB[8..23], exact costs. -/
theorem contract (H : Hash) (nw : ℕ → ℕ → ℕ) (P : List (BitVec 128)) :
    Routine H image B.entry .x3 (Pre nw P) steps cycles
      (fun s => Spec.qtrace H (Spec.climb nw (pos s) P 0 (read128 s 0xc8) (hgt s))) (Post H nw P) := by
  intro s hpc hs
  have hh := hs.height
  obtain ⟨s₀, hst₀, hpc₀, h22, h23, h24, h25, h26, h27, h17, hreg₀, hmem₀⟩ := B.init s hpc
  have r₀ := Reaches.of_steps (H := H) hst₀
  have hnode₀ : read128 s₀ 0xc8 = read128 s 0xc8 := by
    simp only [ShrincsGolfCandidate.BigRung.Rv.read128, hmem₀]
  have hinit : Inv B H nw P s s₀ 0 0 [] := by
    refine ⟨0, Nat.zero_le _, ⟨hpc₀, by rw [h17]; rfl, h22, ?_, h24, h25, h26, ?_⟩, by simp, by simp,
      by rw [List.nil_append, Nat.sub_zero, hnode₀], by rw [Nat.sub_zero, hnode₀], fun a _ => hmem₀ a, regs_mono hreg₀ (by decide)⟩
    · rw [h23, pos, pow_zero, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [h27, pathAddr, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  obtain ⟨t, k, c, qs, rl, ⟨i, hi, ht, hk, hc, hqs, hev, hfr, hrg⟩, hdone⟩ :=
    Reaches.loop (Inv B H nw P s) (fun t => hgt s < (t.getReg .x17).toNat)
      (fun t => hgt s + 1 - (t.getReg .x17).toNat) hinit (by
        intro t k c qs _ ⟨i, hi, ht, hk, hc, hqs, hev, hfr, hrg⟩ hnd
        have he : (t.getReg .x17).toNat = i + 1 := by
          rw [ht.e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hi' : i < hgt s := by simp only [he] at hnd; omega
        obtain ⟨u, ru, hu, hnode, hfru, hrgu⟩ := iteration B H nw P s hs i hi' t ht hfr
        have hue : (u.getReg .x17).toNat = i + 2 := by
          rw [hu.e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hsplit : hgt s - i = (hgt s - (i + 1)) + 1 := by omega
        refine ⟨u, _, _, _, ru, ⟨i + 1, hi', hu, by rw [hk, Finset.sum_range_succ],
          by rw [hc, Finset.sum_range_succ], ?_, ?_, hfr.trans hfru, ?_⟩, ?_⟩
        · rw [← hqs, hsplit, climb_succ, Spec.qtrace_ask_bind, hnode, List.append_assoc]; rfl
        · rw [← hev, hsplit, climb_succ, Spec.eval_ask_bind, hnode]
        · intro r hr; rw [hrgu r hr, hrg r hr]
        · rw [he, hue]; omega)
  have he : (t.getReg .x17).toNat = i + 1 := by
    rw [ht.e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hin : i = hgt s := by simp only [he] at hdone; omega
  subst hin
  have r₁ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.head t ht.pc)
    (show classify (.base (.BLTU .x24 .x17 0x70)) = some (.branch .ltu .x24 .x17 112) from rfl) rfl)
  have hc₁ : CmpOp.eval .ltu (t.getReg .x24) (t.getReg .x17) = true := by
    rw [ht.h, ht.e]
    simp only [CmpOp.eval, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; unfold hgt; omega
  rw [hc₁, if_pos rfl, ht.pc, B.pcExit] at r₁
  have r₂ := Reaches.of_steps (H := H)
    (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret (t.setPC (B.entry + 140)) rfl))
  have hend : hgt s - hgt s = 0 := Nat.sub_self _
  rw [hend] at hqs hev
  refine ⟨_, (((r₀.trans rl).trans r₁).trans r₂).of_eq ?_ ?_ ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk, steps]; omega
  · rw [hc, cycles]; omega
  · beta_reduce; rw [← hqs]; simp [Spec.climb]
  · show ((t.setPC (B.entry + 140)).getReg .x3 &&& ~~~1#64) = _
    rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hrg .x3 (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hs.link
  · rw [← hev]; rfl
  · intro a ha; exact hfr a ha
  · intro r hr; exact hrg r hr

/-! ### Cost bounds -/

theorem steps_le (s : MachineState) : steps s ≤ 9 + 28 * hgt s := by
  unfold steps
  have : ∑ e ∈ Finset.range (hgt s), iterSteps (pos s) e ≤ ∑ _e ∈ Finset.range (hgt s), 28 :=
    Finset.sum_le_sum fun e _ => by unfold iterSteps; split <;> omega
  simp at this; omega

theorem cycles_le (s : MachineState) : cycles s ≤ 9 + 157 * hgt s := by
  unfold cycles
  have : ∑ e ∈ Finset.range (hgt s), iterCycles (pos s) e ≤ ∑ _e ∈ Finset.range (hgt s), 157 :=
    Finset.sum_le_sum fun e _ => by unfold iterCycles; split <;> omega
  simp at this; omega

end

end ShrincsGolfCandidate.BigRung.M.Ver.CLIMB

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.CLIMB.contract
