/-
M.Ver.VLAYERChains (VERIFY-M). VLAYER's chain loop (+152 .. exit at +256): `l` chains, each `Spec.walk` from
the LOADV value, ends in PB slots, extra bits in the bitmap word.
-/
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYERLoop

namespace ShrincsGolfCandidate.BigRung.M.Ver.VLAYER

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved Frame Region CB PB read128 read129 tailDw tailBit DATA)
open ShrincsGolfCandidate.BigRung.Spec (LAYERS layer frozen)

/-- Chain `j`'s walk, from the values in the state `t₀`. -/
def walkJ (i : Fin LAYERS) (w0 : Word) (xs : ℕ → ℕ) (t₀ : MachineState) (j : ℕ) : Spec.Prog (BitVec 129) :=
  Spec.walk w0.toNat j ((layer i).radix - 1 - xs j) (valAt t₀ ((le i).slot + 16 * j) ((le i).extraBit + j)) (xs j)

/-- The bitmap after `c` chains. -/
def bits (H : Hash) (i : Fin LAYERS) (w0 : Word) (xs : ℕ → ℕ) (t₀ : MachineState) (c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range c, (Spec.xbit (Spec.eval H (walkJ i w0 xs t₀ j))).toNat * 2 ^ j

theorem bits_lt (H : Hash) (i : Fin LAYERS) (w0 : Word) (xs : ℕ → ℕ) (t₀ : MachineState) (c : ℕ) :
    bits H i w0 xs t₀ c < 2 ^ c := by
  induction c with
  | zero => simp [bits]
  | succ c ih =>
    rw [bits, Finset.sum_range_succ, ← bits, pow_succ]
    have : (Spec.xbit (Spec.eval H (walkJ i w0 xs t₀ c))).toNat ≤ 1 := by cases Spec.xbit _ <;> simp
    nlinarith

/-- Outside the chain buffer and below the PB slots/bitmap. -/
def Out (i : Fin LAYERS) (a : Word) : Prop :=
  ¬ CB.contains a ∧ (a.toNat < 840 ∨ 840 + 16 * (layer i).chains + 8 ≤ a.toNat)

section
variable {image : Image} (B : Blocks image)

structure LoopInv (H : Hash) (i : Fin LAYERS) (xs : ℕ → ℕ) (w0 : Word) (t₀ : MachineState) (c : ℕ)
    (t : MachineState) : Prop where
  x16 : t.getReg .x16 = BitVec.ofNat 64 c
  x14 : t.getReg .x14 = BitVec.ofNat 64 ((le i).slot + 16 * c)
  x15 : t.getReg .x15 = BitVec.ofNat 64 ((le i).extraBit + c)
  regs : RegsPreserved t₀ t iterClob
  slots : ∀ j < c, t.getMem (BitVec.ofNat 64 (840 + 16 * j)) =
      (Spec.lo (Spec.eval H (walkJ i w0 xs t₀ j))).extractLsb' 0 64 ∧
    t.getMem (BitVec.ofNat 64 (848 + 16 * j)) = (Spec.lo (Spec.eval H (walkJ i w0 xs t₀ j))).extractLsb' 64 64
  bm : t.getMem (BitVec.ofNat 64 (840 + 16 * (layer i).chains)) = BitVec.ofNat 64 (bits H i w0 xs t₀ c)
  w0 : t.getMem 0x80 = w0
  z176 : t.getMem 176 = 0
  z184 : t.getMem 184 = 0
  frame : ∀ a, Out i a → t.getMem a = t₀.getMem a

/-- Hypotheses on the loop's start state. -/
structure Start (i : Fin LAYERS) (xs : ℕ → ℕ) (t₀ : MachineState) : Prop where
  x18 : t₀.getReg .x18 = E i
  loaded : Image.Loaded t₀
  xd : ∀ j < (layer i).chains, t₀.getByte (Dig.DECODE.xdAddr j) = BitVec.ofNat 8 (xs j)
  x_lt : ∀ j < (layer i).chains, xs j < (layer i).radix

theorem out_of_ge (i : Fin LAYERS) (a : Word) (h : 1232 ≤ a.toNat) : Out i a := by
  obtain ⟨-, -, -, -, -, hl24, -⟩ := consts i
  refine ⟨?_, Or.inr (by omega)⟩
  simp only [Region.contains, CB]; omega

theorem out_of_lt (i : Fin LAYERS) (a : Word) (h1 : 192 ≤ a.toNat) (h : a.toNat < 840) : Out i a :=
  ⟨by simp only [Region.contains, CB]; omega, Or.inl h⟩

theorem valAt_congr (t t₀ : MachineState) (slot bit : ℕ) (hs : 2048 ≤ slot) (hs2 : slot + 16 ≤ 5328)
    (hb : bit < 256) (h : ∀ a : Word, 2048 ≤ a.toNat → t.getMem a = t₀.getMem a) :
    valAt t slot bit = valAt t₀ slot bit := by
  have h0 : t.getMem (BitVec.ofNat 64 slot) = t₀.getMem (BitVec.ofNat 64 slot) :=
    h _ (by rw [toNat_ofNat_lt (by omega)]; omega)
  have h8 : t.getMem (BitVec.ofNat 64 slot + 8) = t₀.getMem (BitVec.ofNat 64 slot + 8) :=
    h _ (by rw [show BitVec.ofNat 64 slot + 8 = BitVec.ofNat 64 (slot + 8) from ofNat_add _ 8 (by omega),
      toNat_ofNat_lt (by omega)]; omega)
  have ht : tailDw t (bit / 64) = tailDw t₀ (bit / 64) :=
    h _ (by rw [toNat_ofNat_lt (by simp only [Rv.TAIL]; omega)]; simp only [Rv.TAIL]; omega)
  simp only [valAt, read128, tailBit, h0, h8, ht]



theorem step_inv (H : Hash) (i : Fin LAYERS) (xs : ℕ → ℕ) (w0 : Word) (t₀ : MachineState) (c : ℕ)
    (t u : MachineState) (hc : c < (layer i).chains) (hI : LoopInv H i xs w0 t₀ c t)
    (h16 : u.getReg .x16 = BitVec.ofNat 64 (c + 1))
    (h14 : u.getReg .x14 = BitVec.ofNat 64 ((le i).slot + 16 * (c + 1)))
    (h15 : u.getReg .x15 = BitVec.ofNat 64 ((le i).extraBit + (c + 1))) (hregu : RegsPreserved t u iterClob)
    (hsl0 : u.getMem (BitVec.ofNat 64 (840 + 16 * c)) = (Spec.lo (Spec.eval H (walkJ i w0 xs t₀ c))).extractLsb' 0 64)
    (hsl8 : u.getMem (BitVec.ofNat 64 (848 + 16 * c)) = (Spec.lo (Spec.eval H (walkJ i w0 xs t₀ c))).extractLsb' 64 64)
    (hbm : u.getMem (BitVec.ofNat 64 (840 + 16 * (layer i).chains)) =
      t.getMem (BitVec.ofNat 64 (840 + 16 * (layer i).chains)) |||
        (Lib.W (Spec.xbit (Spec.eval H (walkJ i w0 xs t₀ c))) <<< c))
    (hu80 : u.getMem 0x80 = w0) (hu176 : u.getMem 176 = 0) (hu184 : u.getMem 184 = 0)
    (hfr : ∀ a, ¬ CB.contains a → a ≠ BitVec.ofNat 64 (840 + 16 * c) →
        a ≠ BitVec.ofNat 64 (848 + 16 * c) → a ≠ BitVec.ofNat 64 (840 + 16 * (layer i).chains) →
        u.getMem a = t.getMem a) :
    LoopInv H i xs w0 t₀ (c + 1) u := by
  obtain ⟨hh, hl', hw, ho, hl1, hl24, hh10, hw2, hw37, ho30, ho10, hs1, hs2, hs16, heb, hcb1, hcb2, hop1,
    hop2, hop3, hop4⟩ := consts i
  refine ⟨h16, h14, h15, ?_, ?_, ?_, hu80, hu176, hu184, ?_⟩
  · intro r hr; rw [hregu r hr, hI.regs r hr]
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [hfr _ (by simp only [Region.contains, CB]; rw [toNat_ofNat_lt (by omega)]; omega)
        (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))
        (ofNat_ne (by omega) (by omega) (by omega)),
        hfr _ (by simp only [Region.contains, CB]; rw [toNat_ofNat_lt (by omega)]; omega)
        (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))
        (ofNat_ne (by omega) (by omega) (by omega))]
      exact hI.slots j hj
    · exact ⟨hsl0, hsl8⟩
  · rw [hbm, hI.bm]
    apply BitVec.eq_of_toNat_eq
    have hb := bits_lt H i w0 xs t₀ c
    have hx : (Lib.W (Spec.xbit (Spec.eval H (walkJ i w0 xs t₀ c)))).toNat =
        (Spec.xbit (Spec.eval H (walkJ i w0 xs t₀ c))).toNat := by
      simp only [Lib.W, BitVec.toNat_setWidth, BitVec.toNat_ofBool]
      cases Spec.xbit _ <;> rfl
    have hx1 : (Spec.xbit (Spec.eval H (walkJ i w0 xs t₀ c))).toNat ≤ 1 := by cases Spec.xbit _ <;> simp
    have hc2 : 2 ^ c ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb1 : bits H i w0 xs t₀ (c + 1) < 2 ^ 64 := by
      have := bits_lt H i w0 xs t₀ (c + 1)
      have : 2 ^ (c + 1) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [or_shl _ _ _ (by rw [toNat_ofNat_lt (by omega)]; exact hb) (by rw [hx]; nlinarith),
      toNat_ofNat_lt (by omega), hx, toNat_ofNat_lt hb1]
    simp only [bits, Finset.sum_range_succ]
  · intro a ha
    have h1 : a ≠ BitVec.ofNat 64 (840 + 16 * c) := by
      rintro rfl; rcases ha.2 with h | h <;> rw [toNat_ofNat_lt (by omega)] at h <;> omega
    have h2 : a ≠ BitVec.ofNat 64 (848 + 16 * c) := by
      rintro rfl; rcases ha.2 with h | h <;> rw [toNat_ofNat_lt (by omega)] at h <;> omega
    have h3 : a ≠ BitVec.ofNat 64 (840 + 16 * (layer i).chains) := by
      rintro rfl; rcases ha.2 with h | h <;> rw [toNat_ofNat_lt (by omega)] at h <;> omega
    rw [hfr a ha.1 h1 h2 h3, hI.frame a ha]

/-- Cost of chains `c .. l-1`. -/
def loopSteps (xs : ℕ → ℕ) (c n : ℕ) : ℕ := ((List.range' c n).map fun j => 45 + 15 * xs j).sum
def loopCycles (xs : ℕ → ℕ) (c n : ℕ) : ℕ := ((List.range' c n).map fun j => 45 + 144 * xs j).sum

/-- **The chain loop** from chain `c` to the exit. -/
theorem loop (H : Hash) (i : Fin LAYERS) (xs : ℕ → ℕ) (w0 : Word) (t₀ : MachineState)
    (hst : Start i xs t₀) : ∀ n c t, c + n = (layer i).chains → c < (layer i).chains →
      t.pc = B.entry + 152 → LoopInv H i xs w0 t₀ c t →
      ∃ u, Reaches H image t u (loopSteps xs c n) (loopCycles xs c n)
          ((List.range' c n).flatMap fun j => Spec.qtrace H (walkJ i w0 xs t₀ j)) ∧
        u.pc = B.entry + 256 ∧ LoopInv H i xs w0 t₀ (layer i).chains u := by
  obtain ⟨hh, hl', hw, ho, hl1, hl24, hh10, hw2, hw37, ho30, ho10, hs1, hs2, hs16, heb, hcb1, hcb2, hop1,
    hop2, hop3, hop4⟩ := consts i
  intro n
  induction n with
  | zero => intro c t h hc; omega
  | succ n ih =>
  intro c t hn hc hpc hI
  have hx18 : t.getReg .x18 = E i := by rw [hI.regs .x18 (by decide)]; exact hst.x18
  have hge : ∀ a : Word, 1232 ≤ a.toNat → t.getMem a = t₀.getMem a := fun a ha => hI.frame a (out_of_ge i a ha)
  have hhead : HeadAt B i c (xs c) w0 t := by
    refine ⟨hpc, hc, hst.x_lt c hc, hI.x16, hI.x14, hI.x15, hx18, ?_, ?_, hI.w0, hI.z176, hI.z184⟩
    · intro j hj
      rw [hge _ (by rw [toNat_ofNat_lt (by simp only [DATA]; omega)]; simp only [DATA]; omega)]
      exact hst.loaded j hj
    · rw [← hst.xd c hc]
      simp only [MachineState.getByte]
      rw [hge _ (by rw [Lib.align_eq, Dig.DECODE.xdAddr_toNat c (by omega), toNat_ofNat_lt (by omega)]; omega)]
  obtain ⟨u, ru, hpcu, h16, h14, h15, h6, hregu, hsl0, hsl8, hbm, hu80, hu176, hu184, hfr⟩ :=
    chain B H i c (xs c) w0 t hhead
  have hval : valAt t ((le i).slot + 16 * c) ((le i).extraBit + c) =
      valAt t₀ ((le i).slot + 16 * c) ((le i).extraBit + c) :=
    valAt_congr _ _ _ _ (by omega) (by omega) (by omega) (fun a ha => hge a (by omega))
  rw [hval] at ru hsl0 hsl8 hbm
  change _ = (Spec.lo (Spec.eval H (walkJ i w0 xs t₀ c))).extractLsb' 0 64 at hsl0
  change _ = (Spec.lo (Spec.eval H (walkJ i w0 xs t₀ c))).extractLsb' 64 64 at hsl8
  change _ = _ ||| (Lib.W (Spec.xbit (Spec.eval H (walkJ i w0 xs t₀ c))) <<< c) at hbm
  -- the branch
  have hbr := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.next u hpcu)
    (show classify (.base (.BNE .x16 .x6 0x1f9c)) = some (.branch .ne .x16 .x6 18446744073709551516) from rfl) rfl
  have hI' := step_inv H i xs w0 t₀ c t u hc hI h16 h14 h15 hregu hsl0 hsl8 hbm hu80 hu176 hu184 hfr
  have hcost_s : loopSteps xs c (n + 1) = 45 + 15 * xs c + loopSteps xs (c + 1) n := by
    simp only [loopSteps, List.range'_succ, List.map_cons, List.sum_cons]
  have hcost_c : loopCycles xs c (n + 1) = 45 + 144 * xs c + loopCycles xs (c + 1) n := by
    simp only [loopCycles, List.range'_succ, List.map_cons, List.sum_cons]
  have htr : (List.range' c (n + 1)).flatMap (fun j => Spec.qtrace H (walkJ i w0 xs t₀ j)) =
      Spec.qtrace H (walkJ i w0 xs t₀ c) ++
        (List.range' (c + 1) n).flatMap (fun j => Spec.qtrace H (walkJ i w0 xs t₀ j)) := by
    simp [List.range'_succ]
  by_cases hlast : c + 1 = (layer i).chains
  · have hn0 : n = 0 := by omega
    subst hn0
    have hcond : CmpOp.eval .ne (u.getReg .x16) (u.getReg .x6) = false := by
      rw [h16, h6, hlast]; simp [CmpOp.eval]
    rw [hcond, if_neg (by simp), hpcu, B.pcExit] at hbr
    refine ⟨_, (ru.trans (Reaches.of_steps hbr)).of_eq (by rw [hcost_s]; simp [loopSteps]; omega)
      (by rw [hcost_c]; simp [loopCycles]; omega) (by rw [htr]; simp [walkJ]), rfl, ?_⟩
    rw [← hlast]
    exact ⟨hI'.x16, hI'.x14, hI'.x15, hI'.regs, hI'.slots, hI'.bm, hI'.w0, hI'.z176, hI'.z184, hI'.frame⟩
  · have hcond : CmpOp.eval .ne (u.getReg .x16) (u.getReg .x6) = true := by
      rw [h16, h6]; simp only [CmpOp.eval, bne_iff_ne, ne_eq]
      exact ofNat_ne (by omega) (by omega) hlast
    rw [hcond, if_pos rfl, hpcu, B.pcLoop] at hbr
    have hI'' : LoopInv H i xs w0 t₀ (c + 1) (u.setPC (B.entry + 152)) :=
      ⟨hI'.x16, hI'.x14, hI'.x15, hI'.regs, hI'.slots, hI'.bm, hI'.w0, hI'.z176, hI'.z184, hI'.frame⟩
    obtain ⟨v, rv, hpcv, hIv⟩ := ih (c + 1) (u.setPC (B.entry + 152)) (by omega) (by omega) rfl hI''
    refine ⟨v, ((ru.trans (Reaches.of_steps hbr)).trans rv).of_eq (by rw [hcost_s]; simp [walkJ]; omega)
      (by rw [hcost_c]; omega) (by rw [htr]; simp [walkJ]), hpcv, hIv⟩

end

end ShrincsGolfCandidate.BigRung.M.Ver.VLAYER
