import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.HybridSafe

section E1HtSignNum

/-! # `ht_sign`: tools and arithmetic that do not depend on the image -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Costs and runs -/

theorem cost_add {a b : ExecCost} {K K' B B' : Nat} (h : Cost a K B) (h' : Cost b K' B') : Cost (a.add b) (K + K') (B + B') := by
  unfold Cost ExecCost.add at *; constructor <;> simp only [Nat.mul_add] <;> omega
theorem cost_mono {a : ExecCost} {K K' B B' : Nat} (h : Cost a K B) (hK : K ≤ K') (hB : B ≤ B') : Cost a K' B' :=
  ⟨h.1.trans (by omega), h.2.trans hB⟩
theorem cost_pre {c : ExecCost} {K B k cyc : Nat} (h : Cost c K B) : Cost ((ExecCost.mk k cyc 0 0).add c) (cyc + K) B :=
  ⟨by have := h.1; simp only [ExecCost.add, Nat.zero_add]; omega, by simpa [ExecCost.add] using h.2⟩

/-- Straight-line steps, then a run. -/
theorem srun {image : Image} {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t)
    (hr : SimRun image t ideal m (fun u a c => Q u a ((ExecCost.mk k cyc 0 0).add c))) (hm : k + m ≤ m') : SimRun image s ideal m' Q :=
  (SimRun.steps_then hs hr).conseq hm (by rintro _ _ _ ⟨_, h, _, rfl⟩ _; exact h)

/-- Straight-line steps that end the computation. -/
theorem sdone {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t) (hq : Q t v ⟨k, cyc, 0, 0⟩) (hm : k ≤ m) : SimRun image s (pure v) m Q :=
  (SimRun.of_steps_val v hs).conseq hm (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact hq)

theorem acc8 {a : Word} {k : Nat} (h8 : a.toNat % 8 = 0) (hk : k % 8 = 0) (hhi : a.toNat + k + 8 ≤ 2 ^ 24) : accessValid (a + BitVec.ofNat 64 k) 8 = true := by
  have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact accessValid_of_nat _ 8 (by rw [e]; exact hhi) (by rw [e]; omega)

theorem addN {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt h]

/-! ### The metadata row of a layer -/

structure MetaV (s : MachineState) (m : Word) (l : Nat) : Prop where
  h : s.getMem m = BitVec.ofNat 64 (htHeight l)
  n : s.getMem (m + 8#64) = BitVec.ofNat 64 (htN l)
  off : s.getMem (m + 16#64) = BitVec.ofNat 64 (htBitOffset l)
  L : s.getMem (m + 24#64) = BitVec.ofNat 64 (htL l)
  w : s.getMem (m + 32#64) = BitVec.ofNat 64 (htW l)
  T : s.getMem (m + 48#64) = BitVec.ofNat 64 (htCarryT l)
  cap : s.getMem (m + 56#64) = BitVec.ofNat 64 (if l = 0 then mTop 4 else mTop (l - 1))
  lim : s.getMem (m + 64#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  N0 : s.getMem (m + 72#64) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64)
  N1 : s.getMem (m + 80#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64)
  ba : s.getMem (m + 88#64) = BitVec.ofNat 64 (htBarrettM l)
  deep : s.getMem (m + 104#64) = BitVec.ofNat 64 (htDeep l)
  chn : s.getMem (m + 112#64) = BitVec.ofNat 64 (slotA (1 + htChainOff l))

theorem metaV {s : MachineState} {m : Word} {l : Nat} (hl : l < 4) (h : MetaAt s m l) : MetaV s m l :=
  ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (h.get hl (i := 0) (by decide)), h.get hl (i := 1) (by decide), h.get hl (i := 2) (by decide), h.get hl (i := 3) (by decide),
    h.get hl (i := 4) (by decide), h.get hl (i := 6) (by decide), h.get hl (i := 7) (by decide), h.get hl (i := 8) (by decide),
    h.get hl (i := 9) (by decide), h.get hl (i := 10) (by decide), h.get hl (i := 11) (by decide), h.get hl (i := 13) (by decide), h.get hl (i := 14) (by decide)⟩

/-! ### Numbers of a layer -/

theorem nums {l : Nat} (hl : l < 4) : 1 ≤ htL l ∧ htL l ≤ 22 ∧ 43 ≤ htW l ∧ htW l ≤ 54 ∧ 0 < htCarryT l ∧ htCarryT l < 2 ^ 17 ∧ htMaxCtr l < 2 ^ 24 ∧
    K_HIT_144 * htCarryT l < 2 ^ 64 ∧ 2 ^ 80 ≤ N_HTX l ∧ N_HTX l < 2 ^ 128 ∧ htN l ≤ 992 := by
  interval_cases l <;> decide +kernel

/-! ### Header and answer of a counter hash -/

theorem hib_lt (x : Node) : nodeHiBit x < 2 := by unfold nodeHiBit; split <;> decide

def wHdr (l lf : Nat) (a b : Node) : Nat := TAG_H_WOTS + l * 2 ^ 8 + lf * 2 ^ 12 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49

theorem wHdr_or (l lf ctr : Nat) (a b : Node) (hl : l < 4) (hlf : lf < 1024) (hc : ctr < 2 ^ 24) :
    BitVec.ofNat 64 (wHdr l lf a b) ||| (BitVec.ofNat 64 ctr <<< 24) = BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 +
      (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  have ha := hib_lt a
  have hb := hib_lt b
  obtain ⟨x, hx⟩ : ∃ x, x = TAG_H_WOTS + l * 2 ^ 8 + lf * 2 ^ 12 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = nodeHiBit a + nodeHiBit b * 2 := ⟨_, rfl⟩
  have hxl : x < 2 ^ 24 := by rw [hx]; unfold TAG_H_WOTS; omega
  have e1 : wHdr l lf a b = x + y * 2 ^ 48 := by rw [wHdr, hx, hy]; ring
  have e2 : TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49 =
      x + ctr * 2 ^ 24 + y * 2 ^ 48 := by
    rw [hx, hy, Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt (by omega : lf < 4096), Nat.mod_eq_of_lt hc]; ring
  rw [e1, e2]
  have hy4 : y < 4 := by omega
  clear e1 e2 hx hy ha hb
  have ex : BitVec.ofNat 64 (x + y * 2 ^ 48) = BitVec.ofNat 64 x ||| BitVec.ofNat 64 y <<< 48 := (bv_or_shift_eq_add (by omega) (by omega) (by omega)).symm
  have ey : BitVec.ofNat 64 (x + ctr * 2 ^ 24 + y * 2 ^ 48) = BitVec.ofNat 64 x ||| BitVec.ofNat 64 ctr <<< 24 ||| BitVec.ofNat 64 y <<< 48 := by
    rw [← bv_or_shift_eq_add (by omega) (by omega) (by omega), ← bv_or_shift_eq_add hxl (by omega) (by omega)]
  rw [ex, ey, BitVec.or_assoc, BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 y <<< 48)]

theorem hWotsX_words (ans : BitVec 256) : hWotsX ans =
    (ans.extractLsb' 0 64).toNat + (ans.extractLsb' 64 64).toNat * 2 ^ 64 + ((ans.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 := by
  unfold hWotsX
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- What the code tests. -/
theorem decode_eq {l : Nat} (hl : l < 4) (tgt : Nat) (ans : BitVec 256) : decodeHWotsTarget l tgt ans =
    if hWotsX ans / N_HTX l < K_HIT_144 * htCarryT l ∧ hWotsX ans / N_HTX l % htCarryT l = tgt then some (unrankWots l (hWotsX ans % N_HTX l)) else none := by
  have hN : 0 < N_HTX l := by have := nums hl; omega
  unfold decodeHWotsTarget decodeHWots
  by_cases h : hWotsX ans / N_HTX l < K_HIT_144 * htCarryT l
  · simp only [if_pos ((Nat.div_lt_iff_lt_mul hN).mp h), h, true_and]
  · simp only [if_neg (fun h' => h ((Nat.div_lt_iff_lt_mul hN).mpr h')), h, false_and, if_false]

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignNum

section E1HtSignBase

/-! # Code blocks of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Blocks of `ht_sign` at their place in the sign program -/

/-- Address of instruction `i` of `ht_sign`. -/
abbrev hsP (i : Nat) : Word := SG_PC_ht_sign + BitVec.ofNat 64 (4 * i)
abbrev hsC (i n : Nat) : List (BitVec 32) := (CODE_ht_sign.drop i).take n

theorem hs_steps (i n : Nat) {r : Result} (h : symRun {} (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho

theorem hs_steps_cold (i n : Nat) {r : Result} (h : symRun {} (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligsSafe s)
    (hcs : VmSafe.symRunConstSafe {} (hsC i n) (hsP i) 60 SymState.init = true := by decide)
    (hcold : HybridSafe.coldRangeBool (hsP i) (hsC i n).length = true := by decide) :
    HybridSafe.ColdSteps s r.steps r.cycles (r.toState s) :=
  HybridSafe.symRun_cold_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho hcs hcold

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignBase

section E1HtSignGrind

/-! # `ht_sign`: what the old counter search kept (2,760: no counter search; the frame lemmas stay) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false


theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

theorem ofNat_dec {n : Nat} (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

/-! ### What the search keeps -/

/-- Layer, frame and metadata row. -/
structure Geo (l : Nat) (sp m : Word) : Prop where
  l4 : l < 4
  m : m.toNat = RODATA_LO + 128 * l
  sp8 : sp.toNat % 8 = 0
  lo : 0x200000 + 272 ≤ sp.toNat
  hi : sp.toNat + 192 ≤ RODATA_LO

def gClob : List Reg := .x18 :: .x26 :: callerClob
def gR (sp : Word) : List (Nat × Nat) := [(0x1000, 0x1008), (0x1040, 0x1060), (0x1260, 0x1310), (sp.toNat - 48, sp.toNat)]

/-- The fixed words of the hash input. -/
def TailAt (s : MachineState) (tree : Nat) (a b : Node) : Prop :=
  s.getMem 0x1008#64 = BitVec.ofNat 64 tree ∧ s.getMem 0x1010#64 = nodeLo0 a ∧ s.getMem 0x1018#64 = nodeLo1 a ∧ s.getMem 0x1020#64 = nodeLo0 b ∧
    s.getMem 0x1028#64 = nodeLo1 b ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

structure GI (s : MachineState) (l tree lf tgt : Nat) (a b : Node) (sp m : Word) : Prop where
  x2 : s.getReg .x2 = sp
  x8 : s.getReg .x8 = BitVec.ofNat 64 tgt
  x9 : s.getReg .x9 = BitVec.ofNat 64 (wHdr l lf a b)
  x19 : s.getReg .x19 = BitVec.ofNat 64 (htMaxCtr l)
  x20 : s.getReg .x20 = BitVec.ofNat 64 l
  x27 : s.getReg .x27 = m
  lim : s.getMem (sp + 152#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  tl : TailAt s tree a b
  dp : DpInMem s (dpA l) (htW l) (htV l)
  mt : MetaAt s m l

theorem meta_frame {rs : List (Nat × Nat)} {s t : MachineState} {m : Word} {l : Nat} (hl : l < 4) (hm : m.toNat = RODATA_LO + 128 * l) (h : MetaAt s m l)
    (hf : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ RODATA_LO) : MetaAt t m l := fun i hi => by
  have hR : RODATA_LO = 0xfffa70 := rfl
  rw [hf _ fun rng hrng => Or.inr ((hr rng hrng).trans ?_), h i hi]
  rw [addN (by omega)]; omega

theorem dp_addr {l k x : Nat} (hl : l < 4) (hk : k ≤ 11) (hx : x ≤ htV l) : 0x10000 ≤ dpA l + 8192 * k + 512 + 8 * x ∧ dpA l + 8192 * k + 512 + 8 * x < 0x50000 := by
  have h1 : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split <;> simp
  have h2 : htV l ≤ 445 := by interval_cases l <;> decide
  omega

theorem dp_frame {rs : List (Nat × Nat)} {s t : MachineState} {l : Nat} (hl : l < 4) (h : DpInMem s (dpA l) (htW l) (htV l))
    (hf : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ 0x10000 ∨ 0x50000 ≤ rng.1) : DpInMem t (dpA l) (htW l) (htV l) := fun k hk x hx => by
  have := dp_addr hl hk hx
  rw [hf _ fun rng hrng => ?_, h k hk x hx]
  rw [bv_ofNat_toNat_of_lt (by omega)]; have := hr rng hrng; omega

theorem GI.frame {s t : MachineState} {l tree lf tgt : Nat} {a b : Node} {sp m : Word} (g : Geo l sp m) (h : GI s l tree lf tgt a b sp m)
    (hr : RegsPreserved gClob s t) (hm : MemEqOutside (gR sp) s t) : GI t l tree lf tgt a b sp m := by
  have := g.lo; have := g.hi
  have hR : RODATA_LO = 0xfffa70 := rfl
  have e : ∀ n : Nat, 0x1008 ≤ n → n < 0x1040 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => hm _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(hr _ (by decide)).trans h.x2, (hr _ (by decide)).trans h.x8, (hr _ (by decide)).trans h.x9, (hr _ (by decide)).trans h.x19, (hr _ (by decide)).trans h.x20,
    (hr _ (by decide)).trans h.x27, (hm _ ?_).trans h.lim, ?_, dp_frame g.l4 h.dp hm ?_, meta_frame g.l4 g.m h.mt hm ?_⟩
  · rw [show (152#64 : Word) = BitVec.ofNat 64 152 from rfl, addN (by omega)]; simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.tl
    exact ⟨(e 0x1008 (by decide) (by decide)).trans h1, (e 0x1010 (by decide) (by decide)).trans h2, (e 0x1018 (by decide) (by decide)).trans h3,
      (e 0x1020 (by decide) (by decide)).trans h4, (e 0x1028 (by decide) (by decide)).trans h5, (e 0x1030 (by decide) (by decide)).trans h6,
      (e 0x1038 (by decide) (by decide)).trans h7⟩
  · simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignGrind

section E1HtSignSearch

/-! # `ht_sign`: costs of straight-line steps (2,760: the counter search of 2,762 is gone) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem cost_st (k cyc : Nat) : Cost ⟨k, cyc, 0, 0⟩ cyc 0 := ⟨by simp, le_rfl⟩

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignSearch
