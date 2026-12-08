import ShrincsGolfCandidate.S2795.Machine.SignTopSig

/-! # Lane S0: what the attempt loop keeps, and the search for a digest -/

namespace ShrincsGolfCandidate.S2795.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Correct
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Runs -/

/-- Straight-line steps, then a run. -/
theorem srun {image : Image} {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t)
    (hr : SimRun image t ideal m (fun u a c => Q u a ((ExecCost.mk k cyc 0 0).add c))) (hm : k + m ≤ m') : SimRun image s ideal m' Q :=
  (SimRun.steps_then hs hr).conseq hm (by rintro _ _ _ ⟨_, h, _, rfl⟩ _; exact h)

/-- Straight-line steps that end the computation. -/
theorem sdone {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t) (hq : Q t v ⟨k, cyc, 0, 0⟩) (hm : k ≤ m) : SimRun image s (pure v) m Q :=
  (SimRun.of_steps_val v hs).conseq hm (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact hq)

/-- A run, then the rest of the ideal computation. -/
theorem sbind {image : Image} {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {m₁ m₂ m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop} (h : SimRun image s p m₁ P)
    (hf : ∀ t a c, P t a c → SimRun image t (f a) m₂ (fun u b c' => Q u b (c.add c'))) (hm : m₁ + m₂ ≤ m) : SimRun image s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

/-! ### Blocks of the main program -/

/-- Address of instruction `i`. -/
abbrev mP (i : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * i)
abbrev mC (i n : Nat) : List (BitVec 32) := (CODE_sg_start.drop i).take n

theorem m_steps (i n : Nat) {r : Result} (h : symRun {} (mC i n) (mP i) 60 = some r) (hin : i + n ≤ CODE_sg_start.length) (s : MachineState)
    (hpc : s.pc = mP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_sg_start i n hin) s hpc ho

/-! ### Memory that the loop keeps -/

def TA (lv3 : List (List Node)) (i : Nat) : Node := (lv3.getD 8 []).getD i 0

/-- Residues and quotients of the two top nodes. -/
def TopAt (s : MachineState) (lv3 : List (List Node)) : Prop :=
  s.getMem 0x1380#64 = BitVec.ofNat 64 ((TA lv3 0).toNat % HMSG_T) ∧ s.getMem 0x1388#64 = BitVec.ofNat 64 ((TA lv3 1).toNat % HMSG_T) ∧
  W2At s 0x1390#64 ((TA lv3 0).toNat / (2 * HMSG_T)) ∧ W2At s 0x13a0#64 ((TA lv3 1).toNat / (2 * HMSG_T))

structure Fixed (s : MachineState) (seed : BitVec 128) (msg : Message) (lv3 : List (List Node)) : Prop where
  sd : SkSeedInMem s seed
  ms : MsgInMem s msg
  ro : RodataAt s
  lv : HeapAt s ADDR_L3_HEAP 3 lv3
  dp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)
  top : TopAt s lv3

/-- Addresses behind `Fixed`. -/
def Prot (n : Nat) : Prop := n < 80 ∨ 0x1380 ≤ n ∧ n < 0x13b0 ∨ 0x10000 ≤ n ∧ n < 0x40000 ∨ 0x50000 ≤ n ∧ n < 0x58000 ∨ RODATA_LO ≤ n
instance (n : Nat) : Decidable (Prot n) := by unfold Prot; infer_instance

theorem Fixed.frame {s t : MachineState} {seed : BitVec 128} {msg : Message} {lv3 : List (List Node)} (h : Fixed s seed msg lv3)
    (hm : ∀ a : Word, Prot a.toNat → t.getMem a = s.getMem a) : Fixed t seed msg lv3 := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have e : ∀ n, n < 2 ^ 64 → Prot n → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => hm _ (by rwa [bv_ofNat_toNat_of_lt h1])
  refine ⟨⟨(hm _ (by decide)).trans h.sd.1, (hm _ (by decide)).trans h.sd.2⟩, fun i hi => (e _ (by omega) (Or.inl (by omega))).trans (h.ms i hi),
    fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.ro i hi), ⟨h.lv.deep, h.lv.len, h.lv.lt, fun k hk i hi => ?_⟩, fun l hl k hk x hx => ?_, ?_⟩
  · have h9 : htHeight 3 = 9 := rfl
    have hb : 2 ^ (htHeight 3 - k) + i < 1024 := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · rw [h.lv.deep] at hi; have : htDeep 3 = 334 := rfl
        have : (2 : Nat) ^ (htHeight 3 - 0) = 512 := rfl
        omega
      · rw [h.lv.len k h0 hk] at hi
        have : 2 ^ (htHeight 3 - k) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have := h.lv.mem k hk i hi
    unfold NodeAt at this ⊢
    simp only [ADDR_L3_HEAP, show (0x50000#64 : Word) = BitVec.ofNat 64 0x50000 from rfl, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
      show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at this ⊢
    rwa [e _ (by omega) (by unfold Prot; omega), e _ (by omega) (by unfold Prot; omega), e _ (by omega) (by unfold Prot; omega)]
  · have h1 : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split <;> simp
    have h2 : htV l ≤ 430 := by interval_cases l <;> decide
    exact (e _ (by omega) (by unfold Prot; omega)).trans (h.dp l hl k hk x hx)
  · obtain ⟨a, b, c, d⟩ := h.top
    exact ⟨(hm _ (by decide)).trans a, (hm _ (by decide)).trans b, ⟨(hm _ (by decide)).trans c.1, (hm _ (by decide)).trans c.2⟩,
      ⟨(hm _ (by decide)).trans d.1, (hm _ (by decide)).trans d.2⟩⟩

/-- A bitmap. -/
def Bits (s : MachineState) (base n : Nat) (f : Nat → Bool) : Prop := ∀ i < n, (s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64)))).getLsbD (i % 64) = f i

def f3 (b3 : List Nat) (i : Nat) : Bool := b3.contains i
def f2 (b2 : List (Nat × Nat)) (i : Nat) : Bool := b2.contains (i / 512, i % 512)

structure Regs (s : MachineState) (lv3 : List (List Node)) (r0 : RVal) (trial rej : Nat) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO
  x8 : s.getReg .x8 = BitVec.ofNat 64 (r0.toNat % 2 ^ 64)
  x9 : s.getReg .x9 = BitVec.ofNat 64 (r0.toNat / 2 ^ 64)
  x18 : s.getReg .x18 = BitVec.ofNat 64 trial
  x19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ 26)
  x20 : s.getReg .x20 = BitVec.ofNat 64 rej
  x21 : s.getReg .x21 = 0x1380#64
  x22 : s.getReg .x22 = BitVec.ofNat 64 ((TA lv3 0).toNat % HMSG_T)
  x23 : s.getReg .x23 = BitVec.ofNat 64 ((TA lv3 1).toNat % HMSG_T)

/-- Everything that holds at the head of the loop, apart from the hash input. -/
structure Env (s : MachineState) (seed : BitVec 128) (msg : Message) (lv3 : List (List Node)) (r0 : RVal) (trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    Prop where
  fx : Fixed s seed msg lv3
  m3 : Bits s 0x60000 512 (f3 b3)
  m2 : Bits s 0x61000 (2 ^ 18) (f2 b2)
  rg : Regs s lv3 r0 trial rej

theorem Bits.frame {s t : MachineState} {base n : Nat} {f : Nat → Bool} (h : Bits s base n f) (hb : base + n < 2 ^ 40)
    (hm : ∀ a : Word, base ≤ a.toNat → a.toNat < base + n / 8 + 8 → t.getMem a = s.getMem a) : Bits t base n f := fun i hi => by
  have e : (BitVec.ofNat 64 (base + 8 * (i / 64))).toNat = base + 8 * (i / 64) := bv_ofNat_toNat_of_lt (by omega)
  rw [hm _ (by rw [e]; omega) (by rw [e]; omega)]; exact h i hi

/-- Registers that the loop body may change. -/
def bClob : List Reg := callerClob ++ [.x24, .x25]

theorem Env.frame {s t : MachineState} {seed : BitVec 128} {msg : Message} {lv3 : List (List Node)} {r0 : RVal} {trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : Env s seed msg lv3 r0 trial rej b3 b2) (hr : RegsPreserved bClob s t)
    (hm : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → t.getMem a = s.getMem a) : Env t seed msg lv3 r0 trial rej b3 b2 where
  fx := h.fx.frame fun a ha => hm a (Or.inl ha)
  m3 := h.m3.frame (by decide) fun a h1 h2 => hm a (Or.inr (by omega))
  m2 := h.m2.frame (by decide) fun a h1 h2 => hm a (Or.inr (by omega))
  rg := ⟨(hr _ (by decide)).trans h.rg.x2, (hr _ (by decide)).trans h.rg.x8, (hr _ (by decide)).trans h.rg.x9, (hr _ (by decide)).trans h.rg.x18,
    (hr _ (by decide)).trans h.rg.x19, (hr _ (by decide)).trans h.rg.x20, (hr _ (by decide)).trans h.rg.x21, (hr _ (by decide)).trans h.rg.x22, (hr _ (by decide)).trans h.rg.x23⟩

/-- The fixed words of the hash input. -/
def BufAt (s : MachineState) (msg : Message) : Prop := s.getMem 0x1000#64 = 3#64 ∧ (∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1018 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
  s.getMem 0x1038#64 = 0#64

theorem BufAt.frame {s t : MachineState} {msg : Message} (h : BufAt s msg) (hm : ∀ a : Word, 0x1000 ≤ a.toNat ∧ a.toNat < 0x1008 ∨ 0x1018 ≤ a.toNat ∧ a.toNat < 0x1040 → t.getMem a = s.getMem a) :
    BufAt t msg := ⟨(hm _ (by decide)).trans h.1, fun i hi => (hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.1 i hi), (hm _ (by decide)).trans h.2.2⟩

/-! ### Numbers -/

/-- Salt number `i`. -/
theorem rAt_words (r0 : RVal) (i : Nat) (hi : i < 2 ^ 64) :
    let lo : Word := BitVec.ofNat 64 (r0.toNat % 2 ^ 64) + BitVec.ofNat 64 i
    lo = (rAt r0 i).extractLsb' 0 64 ∧ ((BitVec.ofNat 64 (r0.toNat / 2 ^ 64) + (if lo.ult (BitVec.ofNat 64 (r0.toNat % 2 ^ 64)) then 1#64 else 0#64)) <<< 32) >>> 32 =
      ((rAt r0 i).extractLsb' 64 32).setWidth 64 := by
  intro lo
  have h0 : r0.toNat < 2 ^ 96 := r0.isLt
  have hr : (rAt r0 i).toNat = (r0.toNat + i) % 2 ^ 96 := by
    unfold rAt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ R_BITS by unfold R_BITS; omega)]
  have hl : lo.toNat = (r0.toNat + i) % 2 ^ 64 := by
    simp only [lo, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hc : (if lo.ult (BitVec.ofNat 64 (r0.toNat % 2 ^ 64)) then 1#64 else 0#64) = BitVec.ofNat 64 ((r0.toNat % 2 ^ 64 + i) / 2 ^ 64) := by
    rw [bv_ult_eq, hl, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
    by_cases h : r0.toNat % 2 ^ 64 + i < 2 ^ 64
    · rw [if_neg (by rw [decide_eq_true_eq]; omega), Nat.div_eq_of_lt h]
    · rw [if_pos (by rw [decide_eq_true_eq]; omega), show (r0.toNat % 2 ^ 64 + i) / 2 ^ 64 = 1 by omega]
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [hl, BitVec.extractLsb'_toNat, hr, Nat.shiftRight_zero]; omega
  · rw [hc, bv_ofNat_add, show r0.toNat / 2 ^ 64 + (r0.toNat % 2 ^ 64 + i) / 2 ^ 64 = (r0.toNat + i) / 2 ^ 64 by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, hr, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    omega

/-- Testing a bit. -/
theorem bit_test (w : Word) (i : Nat) : ((w >>> ((BitVec.ofNat 64 i).toNat % 64)) &&& 1#64 != 0#64) = w.getLsbD (i % 64) := by
  rw [show (BitVec.ofNat 64 i).toNat % 64 = i % 64 by rw [BitVec.toNat_ofNat]; omega, BitVec.getLsbD, Nat.testBit]
  generalize i % 64 = k
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_comm]; rfl

/-- Setting a bit. -/
theorem bit_set (w : Word) (i j : Nat) (hj : j < 64) : (w ||| (1#64 <<< ((BitVec.ofNat 64 i).toNat % 64))).getLsbD j = (w.getLsbD j || decide (j = i % 64)) := by
  rw [show (BitVec.ofNat 64 i).toNat % 64 = i % 64 by rw [BitVec.toNat_ofNat]; omega, BitVec.getLsbD_or]
  congr 1
  have hk : i % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize i % 64 = k at hk
  rw [← BitVec.twoPow_eq, BitVec.getLsbD_twoPow]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- The bitmap after one more bit. -/
theorem Bits.set {s t : MachineState} {base n i : Nat} {f g : Nat → Bool} (h : Bits s base n f) (hi : i < n) (hb : base + n < 2 ^ 40)
    (hw : t.getMem (BitVec.ofNat 64 (base + 8 * (i / 64))) = s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64))) ||| (1#64 <<< ((BitVec.ofNat 64 i).toNat % 64)))
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (base + 8 * (i / 64)) → t.getMem a = s.getMem a) (hg : ∀ j < n, g j = (f j || decide (j = i))) : Bits t base n g := fun j hj => by
  rw [hg j hj]
  by_cases he : j / 64 = i / 64
  · rw [he, hw, bit_set _ _ _ (Nat.mod_lt _ (by decide)), ← he, h j hj]
    congr 1; rw [decide_eq_decide]; omega
  · rw [hm _ fun h' => he (by have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega), h j hj,
      decide_eq_false (by rintro rfl; exact he rfl), Bool.or_false]

/-- The top sibling of a leaf. -/
theorem topSib_val (lv3 : List (List Node)) {lf : Nat} (h : lf < 423) : topSib lv3 lf = if lf / 256 = 0 then TA lv3 1 else TA lv3 0 := by
  unfold topSib authPath
  have hd : htDeep 3 = 334 := rfl
  have h9 : htHeight 3 = 9 := rfl
  unfold shallow leafIdx
  rw [hd, h9]
  by_cases h1 : 334 ≤ lf
  · rw [if_pos h1, if_pos h1, show (9 : Nat) - 1 = 7 + 1 from rfl, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat, if_neg (by omega)]
    rw [show (334 / 2 + (lf - 334)) / 2 ^ 7 = 1 by omega]; rfl
  · rw [if_neg h1, if_neg h1, show (9 : Nat) - 0 = 8 + 1 from rfl, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
    by_cases h2 : lf / 256 = 0
    · rw [if_pos h2, show lf / 2 ^ 8 = 0 from h2]; rfl
    · rw [if_neg h2, show lf / 2 ^ 8 = 1 by omega]; rfl

end ShrincsGolfCandidate.S2795.Machine.SgTop
